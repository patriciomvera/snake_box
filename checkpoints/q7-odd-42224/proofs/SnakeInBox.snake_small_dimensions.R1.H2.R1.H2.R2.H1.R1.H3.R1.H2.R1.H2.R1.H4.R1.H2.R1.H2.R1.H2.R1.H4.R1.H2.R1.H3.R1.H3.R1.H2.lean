import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3473751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 15302574166) (lf 11476967587) (lf 11476967587)) (lf 140200551866551) (lf 123710025179297)) (node (node (lf 42334217707533) (lf 1105987) (lf 42334217707533) (lf 42334217707533)) (lf 128104984289447) (lf 99135754527523827993837576) (lf 16040960235)) (node (node (lf 117108525703317) (lf 13087604776) (lf 117108525703317) (lf 117108525703317)) (lf 3288703017) (lf 941365585509941392) (lf 1693423835615526968)) (node (node (lf 120407060603027) (lf 126456320278586) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703129) (lf 14967087323) (lf 3326217))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 106115557171377) (lf 128108474425541)) (node (node (lf 1695889) (lf 15436144742) (lf 1695889) (lf 1695889)) (lf 10994736881380318601250) (lf 745551) (lf 1067481769849749676)) (node (node (lf 47832446984211) (lf 13087637548) (lf 47832446984211) (lf 47832446984211)) (lf 12282388627) (lf 990910679573217476) (lf 141304224653501)) (node (node (lf 8117414157133615939732) (lf 13423370312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227824150620029082) (lf 139103053766869) (lf 3195163))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (lf 56627600613411) (lf 565315) (lf 1612349146718330950)) (node (node (lf 10805715085) (lf 13892780056) (lf 10805715085) (lf 10805715085)) (lf 90671650296583557193433100) (lf 7315497029) (lf 8657952877)) (node (node (lf 18143619768341) (lf 13423247432) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163456660) (lf 9076770979996205891734) (lf 9445881521099734106334)) (node (node (lf 14966595743) (lf 17046683715) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 53332690034775) (lf 3506473))) (node (node (node (lf 84122371432581) (lf 10201653272) (lf 84122371432581) (lf 84122371432581)) (lf 6715398561535624495238) (lf 7822338331541218279556) (lf 57731273269289)) (node (node (lf 12013723795) (lf 109961632350236) (lf 12013723795) (lf 12013723795)) (lf 11879702699) (lf 1712335) (lf 2023603)) (node (node (lf 101715094446217) (lf 14228570166) (lf 101715094446217) (lf 101715094446217)) (lf 9076653869361651925158) (lf 119311441764553) (lf 141304291655872)) (node (node (lf 106113677910173) (lf 15034081376) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705591) (lf 8265145767599913156766) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 126458870415456) (lf 12013854883) (lf 12013854883)) (lf 140200551833759) (lf 8302034753247350751392)) (node (node (lf 95118293049477) (lf 1695751) (lf 95118293049477) (lf 95118293049477)) (lf 128104447385737) (lf 119310502125765) (lf 16846250155)) (node (node (lf 99516339626117) (lf 14228455464) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783081) (lf 14295916691) (lf 16980598971)) (node (node (lf 837756402579759250) (lf 1597632) (lf 837756402579759250) (lf 837756402579759250)) (lf 833265998702641304) (lf 14967070931) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3441003) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 141300197728433) (lf 130307766132933)) (node (node (lf 1695903) (lf 17046757502) (lf 1695903) (lf 1695903)) (lf 129205167038635) (lf 1679555) (lf 8523735147)) (node (node (lf 118207768879251) (lf 14228488236) (lf 118207768879251) (lf 118207768879251)) (lf 101716973740197) (lf 990910679573102740) (lf 1153060609606910140)) (node (node (lf 2214846487) (lf 1736771) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 139103322218709) (lf 3440927))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 1728707) (lf 9076870068535266394310)) (node (node (lf 11879587985) (lf 15302066200) (lf 11879587985) (lf 11879587985)) (lf 130303739125925) (lf 15906513101) (lf 7449747505)) (node (node (lf 18143619751945) (lf 14362771542) (lf 18143619751945) (lf 18143619751945)) (lf 31339772698647) (lf 53332287348809) (lf 9445881518900173848766)) (node (node (lf 12819095703) (lf 14228717640) (lf 12819095703) (lf 12819095703)) (lf 139101174472885) (lf 53332690001951) (lf 3375405))) (node (node (node (lf 110512261111941) (lf 11275395112) (lf 110512261111941) (lf 110512261111941)) (lf 1384489) (lf 98530627489893313900199942) (lf 7047028777)) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 1712209) (lf 1859795)) (node (node (lf 7969714099905612644488) (lf 16912924726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 119311441666201) (lf 3195139)) (node (node (lf 106113677893777) (lf 15436734566) (lf 106113677893777) (lf 106113677893777)) (lf 69823216672799) (lf 1843297) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 2064612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9371806279240076607646) (lf 9445746396616225063072)) (node (node (lf 918828892453707908) (lf 1736839) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118005452542083208) (lf 8560262142083443769540) (lf 7315497005)) (node (node (lf 6641530511650192507012) (lf 126455112319016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 797232803100295312) (lf 121510599237843) (lf 16846250171)) (node (node (lf 1286173) (lf 1736896) (lf 1286173) (lf 1286173)) (lf 1414164371881811994) (lf 16846119067) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 141300197630113) (lf 1062977070778040516)) (node (node (lf 2214731785) (lf 12080840728) (lf 2214731785) (lf 2214731785)) (lf 837765199746654370) (lf 1925327) (lf 8523735087)) (node (node (lf 100615985488019) (lf 126455380754476) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447589) (lf 1540282755513507910) (lf 2089087)) (node (node (lf 6375596059) (lf 15033172035) (lf 6375596059) (lf 6375596059)) (lf 106115557187765) (lf 139103053717709) (lf 3326241))) (node (node (node (lf 40133852209157) (lf 3416479) (lf 40133852209157) (lf 40133852209157)) (lf 100616656707747) (lf 117111747322053) (lf 9076870068535266164902)) (node (node (lf 1204243) (lf 92369446043676) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 15906611405) (lf 13577380159482921549904)) (node (node (lf 84628054252200188107210760) (lf 2064564) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501730326) (lf 48934106505241) (lf 8658083937)) (node (node (lf 53328528793629) (lf 126457259802696) (lf 53328528793629) (lf 53328528793629)) (lf 103915996946589) (lf 105785658223678075989245982) (lf 3473719))) (node (node (node (lf 110512261243017) (lf 1474695) (lf 110512261243017) (lf 110512261243017)) (lf 89464347826477860678582308) (lf 7896134315035445444742) (lf 128108474212521)) (node (node (lf 86321931657363) (lf 16912711708) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 53331750363153) (lf 17114783975)) (node (node (lf 7969822190145161560200) (lf 13087752250) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825541145) (lf 123709622395033) (lf 3293443)) (node (node (lf 123708011454617) (lf 17047347326) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117051) (lf 106390194929471084095537184) (lf 3490121)))) (node (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 1315075282931302404) (lf 17047715966) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 141300197744829) (lf 15772475619)) (node (node (lf 9961593105864873607174) (lf 15033491552) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438747504683) (lf 8560262142083443769480) (lf 139104127590605)) (node (node (lf 47830433718291) (lf 100067101294636) (lf 47830433718291) (lf 47830433718291)) (lf 12148170915) (lf 117112149942421) (lf 141304224768189)) (node (node (lf 121506572230805) (lf 15436611686) (lf 121506572230805) (lf 121506572230805)) (lf 105016045559979) (lf 53332555702301) (lf 3375385))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 6641602578041397330052) (lf 9445602264933595480224) (lf 1062977070777794724)) (node (node (lf 5436088337) (lf 10201096216) (lf 5436088337) (lf 5436088337)) (lf 1053944579064422562) (lf 1053962173398220994) (lf 140203773452463)) (node (node (lf 7895918115861830975622) (lf 12483723322) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163571364) (lf 122610110881943) (lf 14093889002892771967038)) (node (node (lf 86441664369572614550798358) (lf 15435874371) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399665325) (lf 8265136760400524181660) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 40134926016521) (lf 40134926016521)) (lf 127005875314855) (lf 125907571875973) (lf 7047274569)) (node (node (lf 10403094675) (lf 102265050841116) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 663631) (lf 13577380158383141290032)) (node (node (lf 119307280507029) (lf 12214362166) (lf 119307280507029) (lf 119307280507029)) (lf 105015642742935) (lf 6510288921) (lf 141304359002305)) (node (node (lf 53328528777233) (lf 1736911) (lf 53328528777233) (lf 53328528777233)) (lf 7084401006900703232156) (lf 140202833862815) (lf 3522875))) (node (node (node (lf 7379454317793297612932) (lf 12483354682) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318121824421) (lf 57729796874311) (lf 1925227)) (node (node (lf 117108525670547) (lf 100066832859176) (lf 117108525670547) (lf 117108525670547)) (lf 26941189365801) (lf 123709085556937) (lf 16577781943)) (node (node (lf 50031738724379) (lf 14228602938) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719529) (lf 1008925627771322520) (lf 3547567)) (node (node (lf 1335331) (lf 15436775526) (lf 1335331) (lf 1335331)) (lf 140200686117039) (lf 123710025212113) (lf 3260747))))) (node (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 16913186902) (lf 12013838499) (lf 12013838499)) (lf 140200551866543) (lf 141302345441489)) (node (node (lf 24740957888517) (lf 1597575) (lf 24740957888517) (lf 24740957888517)) (lf 128104447402121) (lf 99135754527527676485877768) (lf 15906726115)) (node (node (lf 99516071190661) (lf 109962437656616) (lf 99516071190661) (lf 99516071190661)) (lf 3288702993) (lf 1008921229322190992) (lf 17114833147)) (node (node (lf 120409073885339) (lf 16912957498) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 14832853203) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3506535) (lf 4630814725) (lf 4630814725)) (lf 125906229436579) (lf 106115557171361) (lf 130307497681093)) (node (node (lf 1302663) (lf 2064391) (lf 1302663) (lf 1302663)) (lf 102816082665643) (lf 876623) (lf 1135037413930401964)) (node (node (lf 47832447049751) (lf 109962706092076) (lf 47832447049751) (lf 47832447049751)) (lf 12550824099) (lf 990910679573217428) (lf 141304224522429)) (node (node (lf 8117414157133615939724) (lf 1695811) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9224227824150619963546) (lf 121510733455517) (lf 3244315))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (lf 30239724216359) (lf 581699) (lf 1612349146718330918)) (node (node (lf 10805715081) (lf 14228324376) (lf 10805715081) (lf 10805715081)) (lf 90673421238059478307651620) (lf 7315628109) (lf 7449976913)) (node (node (lf 13745439023113) (lf 1474639) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 9076798002144061472918) (lf 9445881521099734106302)) (node (node (lf 10671579287) (lf 17047249022) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 69825498701915) (lf 3522857))) (node (node (node (lf 92918464454789) (lf 10469212167) (lf 92918464454789) (lf 92918464454789)) (lf 8486285992611741450374) (lf 8412634141899923931268) (lf 860233)) (node (node (lf 12013756563) (lf 10469629980) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 1695943) (lf 2056419)) (node (node (lf 119309428007061) (lf 123157516910646) (lf 119309428007061) (lf 119309428007061)) (lf 9076653869361651925142) (lf 119311441764505) (lf 141304157438144)) (node (node (lf 106113677910169) (lf 1867855) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705583) (lf 9371954918371161129118) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 16913268832) (lf 15235080355) (lf 15235080355)) (lf 7084410014100092207262) (lf 9445746397716005191840)) (node (node (lf 112711552966797) (lf 1105999) (lf 112711552966797) (lf 112711552966797)) (lf 6789194545579406164104) (lf 110514274869385) (lf 9224444023324234498218)) (node (node (lf 117108525670533) (lf 117659019165736) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766697) (lf 14698602707) (lf 17114816747)) (node (node (lf 981871590655615122) (lf 13423345736) (lf 981871590655615122) (lf 981871590655615122)) (lf 864792845495894168) (lf 16846151899) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3457387) (lf 10000375941) (lf 10000375941)) (lf 99517145063557) (lf 141300197728417) (lf 130307766132901)) (node (node (lf 1695919) (lf 85772107743256) (lf 1695919) (lf 1695919)) (lf 102816082649251) (lf 1794253) (lf 7449960495)) (node (node (lf 100615985504407) (lf 117659287601196) (lf 100615985504407) (lf 100615985504407)) (lf 101716973740181) (lf 1761367) (lf 1153060609606779068)) (node (node (lf 4228128799) (lf 1736899) (lf 4228128799) (lf 4228128799)) (lf 33539064438813) (lf 123709890928797) (lf 3490079))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 1859779) (lf 9076870068535266394278)) (node (node (lf 14027071633) (lf 126454038577176) (lf 14027071633) (lf 14027071633)) (lf 103915460010125) (lf 14832738501) (lf 7315726417)) (node (node (lf 31338296188937) (lf 15033860192) (lf 31338296188937) (lf 31338296188937)) (lf 34638307581975) (lf 6510288983) (lf 9408965512754617893054)) (node (node (lf 14966579351) (lf 117661166649416) (lf 14966579351) (lf 14966579351)) (lf 106115557073053) (lf 69825498701855) (lf 3522861))) (node (node (node (lf 92919001391241) (lf 11543085063) (lf 92919001391241) (lf 92919001391241)) (lf 31339370061863) (lf 98531217785703672605851654) (lf 128108608659657)) (node (node (lf 15944596496403) (lf 123155772080156) (lf 15944596496403) (lf 15944596496403)) (lf 12819226795) (lf 5436448841) (lf 1859763)) (node (node (lf 7969822190145161576596) (lf 139650191573046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772715033) (lf 123709622493385) (lf 3227907)) (node (node (lf 123708011454621) (lf 2064463) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405495) (lf 53332690051153) (lf 3375433)))) (node (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 17047519358) (lf 1351717) (lf 1351717)) (lf 106115691421881) (lf 15504023779)) (node (node (lf 647185) (lf 14362001415) (lf 647185) (lf 647185)) (lf 8560118009301034123400) (lf 7969930299079227113608) (lf 139104127639781)) (node (node (lf 7822122132367603810436) (lf 16912810024) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 864788446912544912) (lf 119311307530437) (lf 16846119099)) (node (node (lf 18143888236557) (lf 14362869846) (lf 18143888236557) (lf 18143888236557)) (lf 1414163272302936090) (lf 9224371956933029675162) (lf 3490065))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (lf 125906229502117) (lf 7121298999747529801888) (lf 1062977070778040484)) (node (node (lf 3288473609) (lf 100065759117336) (lf 3288473609) (lf 3288473609)) (lf 1053937981860438178) (lf 1794243) (lf 110621361574202983892762670)) (node (node (lf 118209782145171) (lf 16912842796) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447573) (lf 1540282755513507862) (lf 1720445434923434078)) (node (node (lf 4228112407) (lf 15033983072) (lf 4228112407) (lf 4228112407)) (lf 106115557187757) (lf 121510330736797) (lf 3359011))) (node (node (node (lf 40134925950981) (lf 3359103) (lf 40134925950981) (lf 40134925950981)) (lf 127004935774371) (lf 125907840344261) (lf 9076870067985174806694)) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488437388) (lf 14832738445) (lf 13577380159482921549872)) (node (node (lf 84628054252200188107194376) (lf 17047126142) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11437260579666835849238) (lf 5973401625) (lf 8658083937)) (node (node (lf 53328528793625) (lf 16913072200) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971885) (lf 123710025195735) (lf 3506487))) (node (node (node (lf 6198790635083801870468) (lf 12214255623) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 89464347826474012186542088) (lf 8486430125394151096454) (lf 128108541542600)) (node (node (lf 99516071190675) (lf 139648446742556) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 5436416017) (lf 17114783959)) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (lf 106115288719541) (lf 1008925627905638600) (lf 3350935)) (node (node (lf 123708011454609) (lf 14363033686) (lf 123708011454609) (lf 123708011454609)) (lf 106115691372719) (lf 106390194929471083827036192) (lf 3162443)))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (lf 99517145063587) (lf 141300197744825) (lf 15504007331)) (node (node (lf 1187975) (lf 1867783) (lf 1187975) (lf 1187975)) (lf 32438613270563) (lf 8560262142083443753096) (lf 139104127590573)) (node (node (lf 30238650343447) (lf 102266124582956) (lf 30238650343447) (lf 30238650343447)) (lf 12148170899) (lf 121510599237829) (lf 139105067180253)) (node (node (lf 121506572230797) (lf 2064576) (lf 121506572230797) (lf 121506572230797)) (lf 138001528627387) (lf 1567303803656044572) (lf 3473689))) (node (node (node (lf 73735) (lf 3506545) (lf 73735) (lf 73735)) (lf 8412490009117514285188) (lf 9445602264933327044768) (lf 1892455)) (node (node (lf 5436219409) (lf 13087473688) (lf 5436219409) (lf 5436219409)) (lf 1417261) (lf 1679437) (lf 1144045712696983758)) (node (node (lf 7896026205551489900678) (lf 1573044) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 846777897163571348) (lf 9076798002144061571270) (lf 1720444884026638398)) (node (node (lf 10805829787) (lf 15436636262) (lf 10805829787) (lf 10805829787)) (lf 103916399665309) (lf 9298167940976811278492) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (lf 100617059360931) (lf 125908377247941) (lf 7047274537)) (node (node (lf 12013707411) (lf 12886179868) (lf 12013707411) (lf 12013707411)) (lf 3154468903) (lf 647239) (lf 2056439)) (node (node (lf 88520954929289) (lf 13087719478) (lf 88520954929289) (lf 88520954929289)) (lf 135802505322663) (lf 5973286937) (lf 141304358772929)) (node (node (lf 53328528744465) (lf 14362001487) (lf 53328528744465) (lf 53328528744465)) (lf 1564735) (lf 140202699612375) (lf 3195197))) (node (node (node (lf 7379454317793767399558) (lf 1572871) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 92919941079177) (lf 44535120453641) (lf 7449976939)) (node (node (lf 117110136283283) (lf 102265856147496) (lf 117110136283283) (lf 117110136283283)) (lf 3288719405) (lf 123709085556881) (lf 16577650871)) (node (node (lf 10404368998033204142098) (lf 117660227125306) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719513) (lf 1794139) (lf 3383707)) (node (node (lf 2886000675) (lf 2064596) (lf 2886000675) (lf 2886000675)) (lf 140200686117023) (lf 141302345490653) (lf 3342673))))) (node (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 139652339056726) (lf 15235063971) (lf 15235063971)) (lf 140200551866527) (lf 141302345441441)) (node (node (lf 9887797112474236461060) (lf 13422362631) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128104984289445) (lf 99135754527527676485861384) (lf 15906726059)) (node (node (lf 117108257235077) (lf 11274936360) (lf 117108257235077) (lf 117108257235077)) (lf 3288670225) (lf 14430150867) (lf 16980599019)) (node (node (lf 120409073901723) (lf 139650460008506) (lf 120409073901723) (lf 120409073901723)) (lf 106115288604825) (lf 16846135515) (lf 3195149))) (node (node (node (lf 10000343173) (lf 3539303) (lf 10000343173) (lf 10000343173)) (lf 99517413531813) (lf 141300197728441) (lf 130307497681061)) (node (node (lf 1433735) (lf 2064519) (lf 1433735) (lf 1433735)) (lf 102815948431523) (lf 12175328519692063703106) (lf 1957999)) (node (node (lf 84023517438318590189256710) (lf 11543371820) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824083) (lf 972894631594852500) (lf 139104127525053)) (node (node (lf 8117414155484147122316) (lf 1597519) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9224218816401005428890) (lf 139103053766813) (lf 3277083))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (lf 56628003282983) (lf 1614019) (lf 1612345848116068390)) (node (node (lf 11879456905) (lf 117657945423896) (lf 11879456905) (lf 11879456905)) (lf 90673421238059478307651596) (lf 14027432133) (lf 7449944145)) (node (node (lf 18143619768329) (lf 1695924) (lf 18143619768329) (lf 18143619768329)) (lf 34638441930791) (lf 9076798001593970114710) (lf 9445881521099733975230)) (node (node (lf 12819095707) (lf 13422420040) (lf 12819095707) (lf 12819095707)) (lf 106115557138605) (lf 53332690034719) (lf 3195179))) (node (node (node (lf 92919001325701) (lf 10470088732) (lf 92919001325701) (lf 92919001325701)) (lf 8486322024707362447494) (lf 1630279) (lf 860201)) (node (node (lf 14161240211) (lf 13892812828) (lf 14161240211) (lf 14161240211)) (lf 12819243183) (lf 1827023) (lf 2056403)) (node (node (lf 119309428072601) (lf 15302311990) (lf 119309428072601) (lf 119309428072601)) (lf 9076626847213796245654) (lf 123709622509769) (lf 3162371)) (node (node (lf 123708011454623) (lf 1867983) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705567) (lf 9371954918370892693662) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3244383) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 139653010145376) (lf 12013887651) (lf 12013887651)) (lf 9371810785588751483038) (lf 9445746397716005126304)) (node (node (lf 918820095555379332) (lf 1695879) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123428) (lf 128107668906183) (lf 1941613)) (node (node (lf 117110136348821) (lf 123156577386536) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766673) (lf 14430134419) (lf 17114816731)) (node (node (lf 981886983952629915) (lf 1572943) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 14967070875) (lf 3260687))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 141300197695665) (lf 128108474179749)) (node (node (lf 927837191354318982) (lf 92369177608216) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167055019) (lf 1925325) (lf 8523735143)) (node (node (lf 118208171548823) (lf 123156845821996) (lf 118208171548823) (lf 118208171548823)) (lf 103915996995749) (lf 52232775720983) (lf 1139548160517701820)) (node (node (lf 6375612447) (lf 14362001475) (lf 6375612447) (lf 6375612447)) (lf 173726931304476) (lf 139103322218701) (lf 3522847))) (node (node (node (lf 22541129293829) (lf 3187075) (lf 22541129293829) (lf 22541129293829)) (lf 88859811084653856798556166) (lf 1613893) (lf 8781695141208057757862)) (node (node (lf 14027202705) (lf 16912678936) (lf 14027202705) (lf 14027202705)) (lf 130303739076749) (lf 15906480325) (lf 7315529777)) (node (node (lf 84628054252200188107210772) (lf 1867956) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396149973103861798) (lf 53332287348761) (lf 2105473)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 69825364451415) (lf 3359031))) (node (node (node (lf 110511187435657) (lf 11543830572) (lf 110511187435657) (lf 110511187435657)) (lf 31339370061861) (lf 98531217821735768159698950) (lf 128108608659625)) (node (node (lf 15944596496389) (lf 15302098972) (lf 15944596496389) (lf 15944596496389)) (lf 16040452267) (lf 6510223437) (lf 1728691)) (node (node (lf 7969822186296669536392) (lf 12886425658) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655849) (lf 123709622493337) (lf 3252619)) (node (node (lf 106113677861009) (lf 2064591) (lf 106113677861009) (lf 106113677861009)) (lf 106115691405487) (lf 53332555735073) (lf 3424585)))) (node (node (node (node (lf 873787397950718084) (lf 3440993) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 24741763391523) (lf 16913317990) (lf 24741763391523) (lf 24741763391523)) (lf 106115691421873) (lf 15772459235)) (node (node (lf 647199) (lf 14362402902) (lf 647199) (lf 647199)) (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 130307900350637)) (node (node (lf 1237015) (lf 139649252048936) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 121510330785989) (lf 141304224768237)) (node (node (lf 85837127663781805736280084) (lf 15033958496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414164371814563866) (lf 1810525) (lf 3178773))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (lf 125905692565637) (lf 9445602264933595545776) (lf 1044961022799544484)) (node (node (lf 5435957257) (lf 102264782405656) (lf 5435957257) (lf 5435957257)) (lf 1053944579064430763) (lf 1925315) (lf 140203773485287)) (node (node (lf 118209782210711) (lf 139649520484396) (lf 118209782210711) (lf 118209782210711)) (lf 101716973625493) (lf 1540279456911376406) (lf 1720445434923434046)) (node (node (lf 6375596055) (lf 1867843) (lf 6375596055) (lf 6375596055)) (lf 106115557187741) (lf 139103053717661) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 125908377215173) (lf 1908841)) (node (node (lf 1812127763) (lf 12080873500) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 15906480269) (lf 13577380159482921353264)) (node (node (lf 88520954929301) (lf 102266795671606) (lf 88520954929301) (lf 88520954929301)) (lf 105015642841255) (lf 6510288969) (lf 1056865)) (node (node (lf 18143888220177) (lf 139651399532616) (lf 18143888220177) (lf 18143888220177)) (lf 139100905971869) (lf 140202833862875) (lf 3522871))) (node (node (node (lf 7379382255801213173892) (lf 12214919222) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 89464347826477860678582280) (lf 8486466157489704943750) (lf 128108541313192)) (node (node (lf 117108257235091) (lf 94569274638376) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 6510223377) (lf 17114783927)) (node (node (lf 32437673631771) (lf 12482895930) (lf 32437673631771) (lf 32437673631771)) (lf 101717107974313) (lf 1008925627905638552) (lf 3449251)) (node (node (lf 8264866511433774596240) (lf 15034122336) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691372703) (lf 106390194929469984315408416) (lf 3195211)))) (node (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (lf 125905424130211) (lf 141300197744817) (lf 15772442787)) (node (node (lf 1302673) (lf 1867911) (lf 1302673) (lf 1302673)) (lf 58827831877675) (lf 647245) (lf 130307497500845)) (node (node (lf 47830836387863) (lf 12886310956) (lf 47830836387863) (lf 47830836387863)) (lf 12550856883) (lf 119311307415701) (lf 139105067180221)) (node (node (lf 103914386137229) (lf 17047224446) (lf 103914386137229) (lf 103914386137229)) (lf 7010609527555859234970) (lf 123709890978005) (lf 3490073))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (lf 1368103) (lf 9445602263833815416992) (lf 61029942616103)) (node (node (lf 82209907429036952849055752) (lf 109961363914776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26941055131685) (lf 6241787981) (lf 1076488969238724782)) (node (node (lf 7896026205551422750854) (lf 1474627) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 828761849185206420) (lf 8191327264458147414166) (lf 141304358756543)) (node (node (lf 10805829783) (lf 2064451) (lf 10805829783) (lf 10805829783)) (lf 139100906021045) (lf 9298154428528259072156) (lf 3375401))) (node (node (node (lf 79790579942186610048679940) (lf 3506559) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875298467) (lf 117111747289221) (lf 7047274569)) (node (node (lf 14161191059) (lf 10469531676) (lf 14161191059) (lf 14161191059)) (lf 7449468971) (lf 778319) (lf 2023651)) (node (node (lf 119307817394327) (lf 109963377180726) (lf 119307817394327) (lf 119307817394327)) (lf 135801968320663) (lf 12691792317210438467608) (lf 141304224555201)) (node (node (lf 10625473221738958618640) (lf 14362992726) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 34638576148527) (lf 140202699612319) (lf 3350935))) (node (node (node (lf 1155085) (lf 1572999) (lf 1155085) (lf 1155085)) (lf 128104447402149) (lf 48933703852041) (lf 7315742763)) (node (node (lf 86321931657349) (lf 12886278184) (lf 86321931657349) (lf 86321931657349)) (lf 3288719401) (lf 123709085524113) (lf 1144050110474928310)) (node (node (lf 102815008792731) (lf 123157785346106) (lf 102815008792731) (lf 102815008792731)) (lf 101717107875993) (lf 6376104027) (lf 3178761)) (node (node (lf 1306066984232058915) (lf 17047388286) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 105015911309487) (lf 123710025212065) (lf 3359063))))) (node (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 15302656096) (lf 11476983971) (lf 11476983971)) (lf 140200551833775) (lf 9445746397716005191888)) (node (node (lf 95118293082253) (lf 13422878792) (lf 95118293082253) (lf 95118293082253)) (lf 128105521160357) (lf 114912455614661) (lf 16040943787)) (node (node (lf 117110136316053) (lf 13892911144) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783085) (lf 14698586323) (lf 16980599003)) (node (node (lf 120409073868947) (lf 1572931) (lf 120409073868947) (lf 120409073868947)) (lf 864792845495992488) (lf 14832853147) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3359083) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 106115557105825) (lf 125909316706469)) (node (node (lf 1433759) (lf 17046683655) (lf 1433759) (lf 1433759)) (lf 129204227498147) (lf 1695949) (lf 7449960551)) (node (node (lf 100615582834835) (lf 13892943916) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 990909030104334484) (lf 1153060609606910172)) (node (node (lf 8117414157133615890572) (lf 1695939) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9224227823600260169882) (lf 123709890928845) (lf 3522845))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (lf 56628540153895) (lf 1630403) (lf 13208364209916567142438)) (node (node (lf 14026940553) (lf 123155503644696) (lf 14026940553) (lf 14026940553)) (lf 90673421238059478307602444) (lf 14832771277) (lf 8657952849)) (node (node (lf 48929945346057) (lf 1736884) (lf 48929945346057) (lf 48929945346057)) (lf 34638441930775) (lf 1777753) (lf 9445881521099197104318)) (node (node (lf 14966579355) (lf 13893173320) (lf 14966579355) (lf 14966579355)) (lf 106115557138589) (lf 69825498701911) (lf 3309867))) (node (node (node (lf 110511187370117) (lf 11274616839) (lf 110511187370117) (lf 110511187370117)) (lf 8486322024707295297670) (lf 56630687899719) (lf 7047028777)) (node (node (lf 7748434236364146507923) (lf 14228357148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 1958095) (lf 2056371)) (node (node (lf 6789122479188201341064) (lf 126456051843126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653869361651826838) (lf 123709622509721) (lf 3187075)) (node (node (lf 106113677893785) (lf 15435874383) (lf 106113677893785) (lf 106113677893785)) (lf 69823216672815) (lf 9371950412022486253726) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 15436906598) (lf 15235113123) (lf 15235113123)) (lf 9371810785588483047582) (lf 9445746397715736690848)) (node (node (lf 918828891648401540) (lf 1736711) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560081976655523119240) (lf 128107668971721) (lf 7315742765)) (node (node (lf 117110136283269) (lf 15302197288) (lf 117110136283269) (lf 117110136283269)) (lf 106114751733905) (lf 14698569875) (lf 17114816699)) (node (node (lf 981886983952621714) (lf 1695936) (lf 981886983952621714) (lf 981886983952621714)) (lf 1414164371881812010) (lf 14698569883) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 141300197695649) (lf 130307497435301)) (node (node (lf 1187857) (lf 94568200896536) (lf 1187857) (lf 1187857)) (lf 129205167022243) (lf 1794255) (lf 7449927727)) (node (node (lf 118209782161559) (lf 15302230060) (lf 118209782161559) (lf 118209782161559)) (lf 103915996995733) (lf 52232641372183) (lf 1153060608667254972)) (node (node (lf 2080595991) (lf 14362894422) (lf 2080595991) (lf 2080595991)) (lf 173726931189788) (lf 139103322218653) (lf 3178785))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 22541666164741) (lf 22541666164741)) (lf 88859811120685952352403462) (lf 1459208065340948484) (lf 9076843046387410583718)) (node (node (lf 7674638256168252833928) (lf 139648178307096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 6936768500368374268044) (lf 13758931085) (lf 8657707057)) (node (node (lf 84628054252196339615170568) (lf 15436513382) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1396149973103861782) (lf 5973401673) (lf 1056895)) (node (node (lf 18144022470681) (lf 15302459464) (lf 18144022470681) (lf 18144022470681)) (lf 139101174472861) (lf 69825364418591) (lf 3424567))) (node (node (node (lf 110512261177481) (lf 1474567) (lf 110512261177481) (lf 110512261177481)) (lf 26940786647049) (lf 127008023060679) (lf 128108608430249)) (node (node (lf 1243006692703223812) (lf 126454307012636) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 12819226791) (lf 6510223433) (lf 1126035161941164210)) (node (node (lf 7969822190145161576584) (lf 12482797626) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825655833) (lf 119311307448473) (lf 3285391)) (node (node (lf 123705863905425) (lf 17046683727) (lf 123705863905425) (lf 123705863905425)) (lf 106115691405471) (lf 106390194929471084095537232) (lf 3457353)))) (node (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 24741763391493) (lf 139653412798566) (lf 24741763391493) (lf 24741763391493)) (lf 106115691421857) (lf 15369789603)) (node (node (lf 647215) (lf 15033171975) (lf 647215) (lf 647215)) (lf 1400875) (lf 8560262138234951729288) (lf 139104127639725)) (node (node (lf 30238247673875) (lf 12081004588) (lf 30238247673875) (lf 30238247673875)) (lf 12550840499) (lf 121510330785941) (lf 141304224768221)) (node (node (lf 85837127663781805736230924) (lf 1867968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 105016045559987) (lf 53332555816989) (lf 3211543))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436549) (lf 9445602264933595545760) (lf 1062975421309026468)) (node (node (lf 3288604689) (lf 12886147096) (lf 3288604689) (lf 3288604689)) (lf 1053944578930204834) (lf 1925339) (lf 140203773485231)) (node (node (lf 6715326495144419672198) (lf 12215287862) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996881045) (lf 12617996333166656798742) (lf 1720445434923302974)) (node (node (lf 6375858207) (lf 1867971) (lf 6375858207) (lf 6375858207)) (lf 139101174472891) (lf 139103053652125) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 117111478853765) (lf 860263)) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 8707854109071898083468) (lf 13577380159482652917808)) (node (node (lf 84122774184073) (lf 12886392886) (lf 84122774184073) (lf 84122774184073)) (lf 100617327796375) (lf 53332287234073) (lf 141304359002337)) (node (node (lf 53328528777241) (lf 1736783) (lf 53328528777241) (lf 53328528777241)) (lf 139100905906333) (lf 140202833862871) (lf 3359035))) (node (node (node (lf 7379454313395251101828) (lf 12482723847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 89464347826477860678565896) (lf 1646665) (lf 128108407095464)) (node (node (lf 99516339626131) (lf 12080971816) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 101553310987325458780586000) (lf 16577781975)) (node (node (lf 32437539397651) (lf 13893058618) (lf 32437539397651) (lf 32437539397651)) (lf 101717107974297) (lf 1008925627905540248) (lf 3482023)) (node (node (lf 8265006124671624773776) (lf 1867988) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117047) (lf 123710025212121) (lf 3244363)))) (node (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 141300197744801) (lf 130307766132963)) (node (node (lf 1433745) (lf 15435874311) (lf 1433745) (lf 1433745)) (lf 10994736874783114616866) (lf 876621) (lf 139104127393965)) (node (node (lf 47832447000599) (lf 11543273516) (lf 47832447000599) (lf 47832447000599)) (lf 12282388643) (lf 121510330671253) (lf 141304224653533)) (node (node (lf 6936696433977169445004) (lf 13422362691) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227824150620029098) (lf 139103322218715) (lf 3522841))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (lf 30239321546787) (lf 1597507) (lf 57731273252903)) (node (node (lf 9731940489) (lf 10201194520) (lf 9731940489) (lf 9731940489)) (lf 59926672416811) (lf 7315529805) (lf 1144045712696787118)) (node (node (lf 1253401) (lf 1597620) (lf 1253401) (lf 1253401)) (lf 846776247694688404) (lf 9076798002144061571222) (lf 140204310257855)) (node (node (lf 12819112095) (lf 2064579) (lf 12819112095) (lf 12819112095)) (lf 103916399599773) (lf 1826911) (lf 3457321))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875364007) (lf 125908377182341) (lf 7047274537)) (node (node (lf 10403111059) (lf 13087506460) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 909391) (lf 2023635)) (node (node (lf 119307280507017) (lf 13893025846) (lf 119307280507017) (lf 119307280507017)) (lf 7010591510958326464662) (lf 123709622509781) (lf 141304291885280)) (node (node (lf 10625756950164884652048) (lf 15033172047) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 34638576148511) (lf 140202699579551) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 1597447) (lf 24740957921293) (lf 24740957921293)) (lf 97318121824393) (lf 99135754527527676485877828) (lf 1630363545496281130)) (node (node (lf 99516339658901) (lf 11274838056) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 1008921229322191048) (lf 860217)) (node (node (lf 102814874558611) (lf 15302344762) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703145) (lf 1558297154291458074) (lf 3227913)) (node (node (lf 11208532131) (lf 123159664394326) (lf 11208532131) (lf 11208532131)) (lf 105015911309471) (lf 141302345490649) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6425c8a290cae141c38385210a8e2cae380874d16552c961e488da9553239c47688f111aa239446f86131552117c11b810f0c6e1a4c34c84b914522c862838526955323b430988e711e2235447288df10ca29745548a4f0a1203ec59085250a4e151c2d48a2911d61c1434986ef0c621bc432a88f30ea21c02590c8e711aa219447688df149e03ec284822d11a223c422a862f11c219a459087010a8e155429185a911d52c864788b3311a92aa6476861311ce23c446a88e511be2c945548b210e022cbc22d8b350c661a4c5964b3591da23c446a862916671d3c46d88f316630f245814b2f91da184c47388f111aa239446f86370d261a64596c4b914521c1c595c8db16530f243954b278c2611543358634964323b430988e711e2239446f8b210b5228a447586930aaa2c8c31b4aa991da184c59288e711be21943a68b2711d61c042a385550ab22aa2592c8e7164a23b2593c74d11da184c47388f10b522c843808b258caa198c31a8b2388aa2382590c8d510ca237c52e88e711da23c44728547164223a42a9854f155322ac470866b15512c8630986f70a0a1bbc29087050e0e116c25c4b1f845e117c31a4417882e1caa58ec12b01592c6e2838520963308743194b178c2a18c258ac1050a49019e0338457092d1fce06482e701591d9e3b387f309492c4e23a866f08e12c460e28188961f1a0435f82f305da0e7a586c481016a11fa561c3e1069d0ffe0f88ac287fb0ff4056817d07fe0e821fec2a307f92c2e22a863096131ab43684b078dc61cb2582c6fb06c52c0e3ac8a549603185c31947f58fea129257fc3b907410ff61fe839e95fb08b419e44058dea0d8a201c403080a02b257dc3e113392be615283a495ef04042da85050a452ade1f68ab695eb171c39b4af387861caa33ec2c1058e19f41504af18dd2148a577c7050e0e12e2576c5b5079e1caa575c3f907f602b2574c29303fe0a52573c3eb06c52b9612a80ac95c708741484ae18a0a1bcc2a04adf8c2618c256ec3d315b7087c19f4ad984662b5e34d863295ab087c5674ad3899a132c3934ad184b20a42567c3d306712b36381872695971ddc4234ac988de1bdc2a04ac78a121492562c6db07412b0e3ae843c9583115431a4abf84a20c7c1b24abd84a20a2a55dc3f70dea1d0a55cc015088a111c24b4ab787de02b255ac255155b2ab41f98ab38dc20d9a558c2e5155f06fc0564aad87e60d7a555c30904aa0a4a3d3c7790f4d2aa622a8a870c692a9e18480ac954b086c19c4aa38756260a550c3190671205628385228eeb17d43ba8814953f1ca4397870514512a1e3748617150e149254ec6f30a7d1e5e3cb87a1909e1e82542c0fb15092a6e1e4833a95330c6c54bc0f306752a56185822506fe0a2a549c69b0e512a462b780f502d91f1642787c4951f1b9c3964a8d87060e1449d49ab93560052545c941045a273a544c89113b202b2543c0f500292a1628480e692e325c443c801495071d5c4ca4a8187020e0c47e4a7f8ce20e0c116829094fb1bcc3a04a7b8e6629e63bd881294ef28bc3de4a75838e062a539c1070dc20cea538c3e10e6d1f363e688550f3129be35786a714db02642528789109e1fd2535c36106ca072409c4a5f8dc20cf2289c6e90a2618d252bc5b50e552956381872886570cac4e9481990362062529c5050a81292e369873310a71dec419432b910e268419589cf1282262c1e489c913a2293c19c88530681274618d80fb0675214e18c8a4a903f211440f47d58ef21f523bdc85510a51c5e38486ee8657273c4a08a571342271c4a089c90e2e0cac3bd872d0792262a40ec84510851dee4e485a9139a262c4818a5f14a625744a083690e9a1d641c089d5117a2954332855913961c0437b884113a21dec12386ad103a190a52fc94114be0e044c54a5f94be262a534ca290c2a18dc22f851514ba1bba52fc9a1138e25044e487170656294c443842506fe1cb452a8a291396185428286ef06520c6c18c8a5f0c6d2966309866d0c950cae4e489c713421a6434984b90e421c7c4a088870a0e0cac52c80fb0a4e18bc19f4a599342221c4a0871f138e1a6434984b90a0e0cac38a872114a625741b4874d149e0cfc0878107002a22f452c861713161bbc3ac875d06fe1bdc4ea89cd120627442ac8a678cca299612386ad14c71c043218a6194622102195c32b06360c642938a5f88be005252ec31b0632005252dc1c301be04da52cc9cb1282295452bc37f1315295645e855312ba047c1b4874d12060e2c33287590eba1c044ea89cd1082171c3bd87fd0a65294e4a08373131529462e385f08e2f1b8c37287050e0e1c5438b84b908b618dc19a8526949f088c11b8014949b03ec525c10f00292926282853e948f16d439647cf90b221143e74a4590b21ffe42287fe9487091c3214a418aa6272a51fc5050a7528f607a85090a4528ee0e6804b02a128e6086833e8f231fa43b9c0990ee61e4251bc20704cd28d651788409467143c3774a3190aa2072517c8550f9928b600a826301ae0d920cbc005001e08ea0cac197032a020c0bb81751457000404c8769109e1e223b6c0010ed71db43b54a298b4216c425c4a27800212943b5883f0fed28961e487289447080415984b5896a0052510c4ed0b3217d250fc5970b8217c250ec54b0ab2231250dc4550a41) (ReplayFast.packedGroup 6 0x21143f6457f90a215fa3c5c81b0f1502f640d80bc8fe3206c40147ef90361fc23c9c8390f251ece41c88368f5b20e441047ab90721fba3d4c8550f5107f642a81fc8cff20a433f47a9904e19fa3c9c82b0cfd15fe404857e83fb1ecc0fe41b98f5a06e23c7c7a903711e2e3d581b8817b1e4c05e40998f1e02623c3c78701311dc63c5809880031dc40004bfd8d021afa0cac3ab03292a9e0228aa695cb0df45724a2d802228b25c3c03d170d2d0e0048b4287fb0c741fe47758cc61dd2587c4e7161d2d2e1b88b4a950f112c5434b998a0e2e62033c56f00cd2c4e2238b1295bb0c6456e4aab86f22aaa53fc07114fd093e01f824e849b00fc12646b389be1aca2e8c4dd0ba1113e220844e80bf00ec02f405d80760172236c04108d911ae020846a88d3010423444f789b213da092c03d02492f262708bc88fe7139c3f94ad586322b52230c44508c101de021807680e7010c0394075808601d203dc04300f5140627085008a07138428144ff89c213fa09cc045027104f6022813c826f011409b413b808a04ea51bc2e9146d0996023826484c7011c13146bd89ce1af2130c04704c1099e02382668bc713942f14463888a118a35dc4e70d751afe27386be8bcf13942f345e189ca17822f2c4e50bc911d6223847488e3111c2384473888e11ca03cc04300f12eae1768baa965b06645964a5b808a296a5fdc6f708de19225fcc11f0a651e363c6809897ef1b7431b47698ed200025fac24704e52fce36886d90d520c1453642a7854e0b425f8c5bf0e951f663ef87d88ebf17a43af47d790aa1f5a558c0c915612fbe30b821097db04cc1b14beb847a0d425f4c2a5073d2f9e388839e8f470a9c108476b82f600043b587a297cb1dec4204be38df604d41b14be18dce1d125efc5850b021d125eec12f0a792ec64bb8bb097b703f4032816697b31c44340868517b21d0a105c20b04121bba5ecc6e1073d2f5e0c583a097ab173c2e68a6c97a716fc2f74bd18cc61c023d7c7af01312f3e30986f70ca52f3604c81dd0f5f1e1c42687ae97971bdc52c482d8d6a1d0a2a1c4e509c2183a29ec53d0dbe150a3c6c82d0f192f26263850287470e24219439d87461b9c1ce4bc78b0a161c1d04bc592fa26142e3897a8b7b06442de4bc3822a0d425e0c1290a7d2b961b1836102562b925dfc12702cd2ef65db8360977709541b04bb98b06160429d4aa7886e10f40e48aa6976f0fd41f980ac976b0f6c59c4409861e2a9a203c407081202b25d9c7fd10811d2603580ce8e8f1d2436d8746955301a45544bb190f202b25d7c1150b7e14fa5d6c6fb0ddd2eae34382b28b8317042984765909a1d9400047e3907e1f8a5d4c11f029d210e421884510691dfe41f877e974f1bc430d86ee956b0de455a4ba58b6a149c29485050aed2e8e1bf834097430c5c1dc833e973f1b7c2904b9d8b6a148a5cdc5050ac2148a5ccc5a10b252e5e2788482955f0d941b182ef155d2e561af827b06792e4e29286ed067d2e463748652971f0cf45c6c6ed0a491dd63aa84ef0e021dd44214b8b878e0d025c4c6db06c12e060258b80970f046c08b8a2a970b016c2778484970716fc2a24b81847a09d25bfc25114d52df608f834e96c70c3418380ac96bb155c5b14aef878a0ce2527c55716b928a63818a130f3f2a7c38a870313e21c144e189fd14522bbc45486e50dc6116c31b852712a603ec52747798ef21e7a3c4c78901312a7e3818a130e0627c438289c313fa28a457786e50dc61a6422d8a9f0a4e18dc19b895296f70f245bcc10706752dde086833a82c71b9429081630a4d2dd60e3818e959709c438087bf95961efa3bbc7770f7d2dce17082b496e309641b04a2d8dce1b6c00780d7145a0d94177836296df1324263872e96db1b9c5b5c22d06fe0ce25b4c233067d2d9e267863696cb29dc13a4b6389de17d23fbc13306c912963fb84a496c304bc2a04b4d81be2d325afc12f06c52d760eb8b5b80b6054a5acc66d0c652d5e26a81a696ab056c1454b5384a20d825a8c45b0c6d1fe610b82768edf12943b787f8969f090c1ee834c85730ba410382b8969b070c0c74b4b80b6156c59e8b47029d2d26380814d168f21243cec81b0f392d1622c86349633184c3368b1896872c7c11782910c6618d4266802908c12d0633384ef09052cfe0978364967b156c3804b3b8c261bdc237866b0c9d2ce6123834c966f19b41464b35807a00fc1a84b33848e19841394b218b422c823fec8550ff92cbe18e83eb07412cb606c8b2b8b0e062a592c1ed061e0e1421d4b2387620c5c19c4aa9845e0a42534c0c90159297622d8520949b239446f886511aa23c447688e7155223bc526822d149e234428480fb0cbe29742d48a2911d61a4c53487010a8e1554591852494d3239446f874d164a2a7a52ec8e711aa219447688df149a293c07d85090a4e18bc5964a4d955223bc47388ed11e2235447288df149a115422d88e10cba2bbc52e8b2d0d2612e42838a691655297647688e7149a235443288df08be2974478851f164a0cfa596c8df11ca23c447388ed08b62bbc55488ef08aa238432e87270e9a1c042a78a690a0a23a2534c8e711aa151c2ad8523020e22aa526c8e711da23c446a88e511be219459686370dba1b8c374861714d229342934b2d955223bc47388ed11e2235447288df0d26)) (q (ReplayFast.packedGroup 6 0x213a229c8c308a632d4397872b0e0a1c1c480869913ed114e3328453196b251c5c2c3c91321114e4a38979196a32dc39687050e0e240437189fd06e2275c4d4888f12f232e4494830113221d744fa85590e0227dc420884b10921dec3e187ef190231cc2298b070c62084c11b822304e209dc61c8865009e01544e480d10ee219ac3b6824113f1114e2268453170a272265cc72d0e0a1c1c48086e70dc626444fb82330c6e0ce4267842d05a532de65a89fd06e2275c4d4888f0d1a27dc634869b0d3224a448083010af626443ae89f50ab21c0442088470ef61ecc6408c73188924064ec8900996b1d644c84c238e0e1c144608009184532ce1e4896c99631c143838c28995f0bfc13b4cad80aa07540a94cab8e0a1c1c61a489191222472654cc990e55329e180891c994b0fa41f3878899470c541b9833899431c1c3d24c2391821c143838c22993f07642fa4c458db2311427a8788803709c400d82748d571da43b687890d56129264ec05b04e5326e01e803b02a132661e483d511b5325e18a8373067517162e285f0992b0cfc1a0831507152a0e54187590eba2832541ca831339324e26c84df0dad3246224844b0ddd323e1e483d312393236027802304ed322e4f7875913191ede3b487b69913281c18082331259313e37b866b189d321e17b8270990b254c3ac893a8f5f1a6c39640bd83b602f20efc7af03bd320e26f84dd0e6502f602a830509ea02f2639c5cb18e5311636c86d309da3112640c3e318ff1ac439a4b07960e18da63cc90718f131f6352864a98f708c41a04c798012004c008881a98ef0f6c39a4c758d5a1cca639c3e50e6d31c6229866b0c61292e32d86ad149531be0b985bf0b2531b63568c3f18d7214c3694c698e0a1a4c396490180122402633c3d50e5530a64c78c2898cb194c4f44c1f8012307a630c7c30ef23182631c6990d2630d64a28c3498c30c5413b8275042608f419e836501d204540a74c5f8d021af262ec36106ca072462dc0d7027131664af8013001200444224c5785de098a62ac2371689314e18a833898a3192432782f10d7d313e23786131676192417886bf04c21a040ff8632989b0f3c0d34c4b8e662916522853098930b9c35e4c478d1a1a943694c458d521f7a621c6130f561ecc36c86d70d1a1a943188649089a3106232847e987f1ab439a4c218ee21f9c23547c7847a09ca3d2c00918410a7e04c878d0f8e1e9414f817b072930f62e185cb14d930ee02a81db02a530e602d866704ed2e465c88544986f0dac0a9814d00aa2e1a0fec29b03f91e5e0048796986b004c0088009107130a60098011001220fa448c72b0e0e1cbc34f8697131e30a4009889098670c6410f833898630c644274c2f863603dc19d4c2d89d61212615c4ed14d930a6395872f0e0a1c1c34f80088f2f00440098810824b03540bd87970249309e34686d8984b0f841b58ac318320d32611c01300222132610c013002225c260fc013002220a260ec05b0aae2d02480c013120130661218c1898370a645154c19847e2e1a60bc7f10a6930565c3824305f209d2609c23f042a09ca608c4db0f2211b2607c6350c6613342304c0d813a0c424efc6f10d6a19224d8c1c301be04f2147c6e50a45058614781610519225e4d889df112e28aa605c6b50c321a2a604c30b070a10ca603c31d06be0d8c36d86f9073e0a941314c05854a2f9c0094c0393c215644604ac5958a2782600c9c70aaa27825ffc84d0aa620da5ccc0150ab221325a5ca1d13fe154c4634b138e26164a562c54b13b929064ae855b116528de467855b13a928b65168a41117928b62a7855b1189270e4df88c70ab627324dfc5590aaa22f24ddc53d0a7e1bdc23949b78c2a1bba4d9c325064612ca4d7c4cf0a4d26ae26884cd0a4d269e38989210741018e03180ce93430ecc183830d134126963708ac493432adc056817d0739262619183a492b71b94292493f82e2059c2b1813c8ca31bb4293464d8c9a1b743284921830e12ca480c01110c9237e37683231177111429342a385460a9440180ac9123004441f4883801628b21fec3bf07f91dd62aa877490db19a45a5401591320052427c8a5109d2136430884c908b21d4422483f90fa20fa41cc8711071219644889aa906f225441b482b914220aa414c8651051209e44e8826904322a4410481b90d2206a408c86d10212026443880890ff1c1c5cc485589c62c4a25cc88d09711fd644587f48fbb00e43ee44478092111a21fc881087d21460238a3688eb138c23a447189c611c2239c4e308e5200e446880288db136c236446b89b611aa234c4db08d111b6221846c88d7110c2354469888611a225cc8830971004e00984b88013002425c4011802212e200ac9b30029213e4df8014909b22ec00a484592b6005241fc989002920e649f8014906f26bc00a482b93760052414c8df0029209e4db80149043270c00a481b92020052408c921002920264d080149007269c00a47f5934a00523eec87f002912ce2598014888f111c00a443f887e0052224c449002912a62548014888b111400a444b889600523d8c7dd0f611e063ee87808133204404c4001902200023dcc83f0f711f9e41f87e68fbf213c3fa4769909e1da23edc84f0fb51e1642787848f0f21343c341b98fbe06e23e1c7df0f851f2e3ef87ca8fdb) (ReplayFast.packedGroup 6 0x1fde19087f695ff184c117821d088e193a559c31715fd23964728c1e86bf2acc1af4c7f88ce15242e38c7e9b2f1d543a78a0c9b2b098437c826294d306ec5344d938e121c4c65a42ef85d60bbc1084cc38e1a1bcc6614b6789aa2d9a550c22315412a5e18d8381152d36461d583909b17004c6c5450f8a1e03642c94d8f802200240884d8d86e2091c6b24d8b8022002425c8327192136261e88a389b0f19b45938253166e0a4418780749b0b165c2e185f09b0713bc2f74d818d5a190a1b3c385061e0c245db80ad02560d9a6bfc12f0df635f62b18a529af31bc46bc43ff870a0f3418583fe9af7165c2e185ee963b1be458e4d798d720fe43a14ad186fa2b426bbc37d025605ba6bac171037a05b26b9c7b90ee135be0f48d6e9ae309ec24a4d6f83c202b26b6c613167633cc5fd4be187ee1bd421b843517c21fca690c58117be34843a04d0188de3402058c0b5016217ca6b5c1cd087528ae121823f145535a60e581369acf084c31a4d65823e15446b1c4670a6a20143ea83509ac30c6418d897094f31cdc53c85f09abf03a40a94c6b98d61cd26aec6df0a49356e0e5813c97c306f40e08be09ab311342934d578d621aa45364d55804a00c41484d5389de19644c24d51847a191a6a7c505143535362ca80e9175d352e32c846709051cf60978b610a7a1bb439e83629a930f146514be197c20d8a6a3c213067d351639686e30c65350e27785f29a8303a42924d3f8a8214ec0e58d3d81ae04da69dc73910a634a2695c45509352b3e1128ace8f0734ac31840858f0e1e0c0424d39820e148a69bc5050a4134d630c86ee9a670414292802902d934c62d085229a5f115c58a4c2b89ea30aa695c03508c134a627786670dad349638385a10e5534861fc86bc98ff1904584c8230fe214c24c2c75316112556187843c8f9b0d443e6814e90f31c14350487790f221dc4bc893901f6043c4b848799a5e25e443b8939021a236469288fb1a5622d41b8897f0446185c4c18d290caa03a44aa897308aa18dc3498c7f1436151c2b0856b12f625f44b6875503ae0f245a48ca310f125564bf861712720c644c189790446348469786ef1a5622d46948d2511f621dc07484770cea2e9c4c286f90dee1d3c4aa897b023e21b2697c97f1272088c30b8979130621dc2838519194218da694cd29116a34ae43b8979020e24e2694cd2511f621dc0748d2b06e234a44c1897f12f224e44b986170446348408686690c6a236428f896d16521d343ae870112fa212c3bc8a4e9a5b196c12386ad06a2342c3214d2b8ab625cc694c97f12f224e4693c61704462b02692c877130625fc4bc893901f6043c4b8831912da348e1e48b6a9a4325dc383870519422d443d24c7f92ee168463f4d1f83ae053243bc87712f134763f888229a2b088411a84b4994325dc34986990f490ed619e8b8f06360c641da4bf98c26193a4b7c1150b7e26ea43cc11f12a921de4bb898312fe24e443b85b507aa31a443c8237044625c4284896e90ef236443b896c92eb1bb4291487992ee21e419f8d1506360c64349869912e21e9422f8b2092df3464293870708b61e9243bc93912fe260c1e48c9712aa25bc4ba8bc511f62fe41c08877116931fe2d887a497f30cec1a089d1040608dc4b84bc5845a2e8a4bac9770eba16a43978c690e561a64650496f92ee1c0c58187590d261a6439585a10f4921de332897d0eaa0dbc2ac8701109220643f788410ef61ff40eb897f10ee25bc4ba8985178a14145fc8c7f0eea25cc68dc4550ac2149263fc5050b2a17ac29185270ac211344b9805b09092fe651085f30e661cdc2f884f50d520fa42cb8c7e978b25ec5e28bf89a33149c317872c9a2f15bc2924d15867e1bac18d83190c6e0ed622f8444874f0e9c1cf83b5031534461748d1097d30c8c5f44d13864a05fc1d04d11840e0aca687c225062e0ee419c4ae7863a2b9a3c8c6430c8209143c84baf8f3a20640a68baf0be11e463c884689a1b06f409b4d0b8f5a1f42684c5231a0f00cc2314d0581c204f24adc95b09960a3a027c04f01da054a58ec37b176e0d841b1825f1639340e18a837706c9340637d812f14a533fe18f8321088933f608f855306a633ee3e987f10a6533e622a86350dd2149267bc73310a61b4267ac5c70e6533ce1788260861b0f141864a7b94f617ba678c33b06820c6c18c823319a308dc4084ccf99a2333a673c8ef0212339a677c3d101ee0cfa537c6d90da613d42768a6e99db0f8459c87cf187d0f761ef83dd0ee133ae287831b0ddd33a60748c9699cf23bc07b882a861b10dc21e830d15d506a60d481b50be1339608480f710c90b6616f82d904e132de08d8cb699c709dc10cc7650431338611e836099bf218c46e8a6c98ff1f7c6528c7f14d92bbe1198aee99bb0f8439a439587c20e5266dc31b0632219266cc1d30236054266bc05b090133562ad89c899a71aa439a440587ee1012668c3c7078a234a667c373062a325c19c82370466088c40880f711a5333618d884490e72cd44394ccb89b2137c3684cc98c2619ac3194cc793c626d444d8a6c998b114c4844cc38a161bba660ccbf0eda1fe602787f8997f085411f82708f6b0d3460c834e84331ed410c4cbd8c2e18da229c45313f532ee0eb8b4899730b0c1628217010932de1ef834e996b27b400980090022))) (q (q (ReplayFast.packedGroup 6 0x1ac42fa85ef03b63012710c5c30e661b0c2f74e1f8e9a38763a78a9f1651386e3a68cc48f7f199459e87bf1871386622f86509c2f0abc4c44e1584460cfa666c3191999384e0ed83ed80aa0542156c3ed055a0e7a708c37111f1262638889889c1f1c4c0c183a097cf1a145f34bc18a1a2f026edc05b02a110366ed836104220bac2064dbb81fe36ea6bcc6f10c9a1924371861b157635e41304e0d86f60d8a705c21f0462213a63ec23d18f92c4e0c18b129c132a7c2d087269c0f0e1403581669a431c346904cfd86de33f20c3c00b030d3816387870b0e1a1e92701c047009219326abc4e309ce19325f9cccb17e51b3626c86cc988b1d4c6224d3b8ea630fa537cc9314dd33061b58cc08d57137c35547b586d61ed2690c4b71a41337e26f8d56985713646154a2b807e28aa61ec7531a752f5626e8bd4980b137461e4069845e01a2471c8e319bd2d0e1918c04955f374455745e58bca2d0a57fc66d15fd2dfe0068b7e9adb19ac6b648df864a237a441c00511050a9e34a82a6830f1c4c0c34b618df62d82677c31b19dd31c63098c70982301046084ddd8df63772672c37111ed302e0868ce493bf1c2c60549278c32277a3cbc9270f2d1e964bb87a49b271c446c94d61862e358242ac04910a911d6024847488e7012423942a784420a9a670c9f100123382700c20704c537fe2c085e69bfb040c6fdc22b067937e606180769bef031c0394df388aa14926f8c6970e51347e08f854d1a3d37ae277865908fd36be04e806b1b0f04f40b74ce193e2004c00888208f53250463f89488d9b1b343d44bfd898a14024d3c3ed074a08041594187830e0c940078005096e269c6d783a4977b119c5d2c7fd0a6918e636e863280d319c422c80691b8218e258bc2590df22fe2554c69b05a51fb61f5831d06c108162ca85ee826b1bec0e1413186e223dc6f28369127604d44a0894d128e04fc09882048bcb19c4554413192a2115434685e90e62318c2d087070a0e2c8450d8561162e1fb42838a1b0ac219c45608b1f043a20e428781310bca0fd40e0835f04f210ca58bcc630a0e168450d856108aa2c8438386990ce21a3443885e90e621c843f68ac1163e087441c83210a1e04c437785e50df202741fa81c108ea140c21d835f04fe12523f6c9490b8e19c44a288710ea61b743758613129e11d432b86ad19ea33dc42d84e90f5a1254321806f047a2ef2102c87112a21fb44a6867108aa11c458586dd0dc608142d087f78b6230d2102c20508321c9a3f6c94510e22534338845508e22c2c31c86e30c2e08bc396844b0b4216c4008447188aa19c458b414b821603e441c4135927615641b888f71bca17a409f836908ee251c09a81d70296235423887ed0d1a25444a683cf0b6a1cb4655845b174a2c1c08580f9043a20e23f6cc7f12921bec43884770c7611cc356866309de1d4c2f4898519ee20cc41a85bf0ef61fb46ee8c3f090a0f6c2268b5312a220e40858ba488e311dc398894f04b21be44a6866d0c2611c46f58bfd0c9504d62ac813519c111c637c825910e219b43098bf916322d0c23887f7107133864a786f904b211dc438813f19c2253433686131686361c3fb84709b0f19b457f8d87107133864a786f904b22fe44a641358cc613bc23b894510e21d4c31d86ad18fe11cc4a486fb0a0a25344a88df11be630fc39983db0b7e2d4c6ee8545107204d4117845f1bea1a3463189850b421c1c2c98b211066042c51881890c860c746704df588be18dc58386150b4216c40044df38df61d4c42e885b10321ecc2fa85f3130a16542df868d1bba1cb43718cab08b618dc10e822f107137c6356886f127a250c3a983b7079e0f3443b88d5122e37c442e885b10321eb43d985f31442190c4c286d705ae1a3c1818c3c9be3141437d86ad128a21c4437893d12861d4c61f8733190231cc1ed85bf0b862d4c6ee8545107204d4117845f031221fc63186370dd618541b08009047a095425d86431bd228c4057883314da1a3c4c24bf98cda2fe26f7c6930e5137ae5558255061237ac013828c94d737445354ded809211c26f5c09f00ea2aaa6f4cbb717c602b260fcc1f00ea0a426f3c5c71a8537961b7893698ff19643568c7e9bc7001c0128d5500660a5431a82e30c26099a6f0c61b04a6192a5bfc00f16fd04c60e181310bca164a6efc4630a4d377628681330a8913c627885f29bb70d940e483609bb300cc2304db991da04246dc467f8d4e0a7433f4dd78a123754376833c9bab086c11584489b972c7c22f8dcb0c2a16cc2d180089ba7149429184cb08c53746022804706c9373e68e85349b9b0a34013829296ff0c7c5bf4b53863e2d4a6e5cb1f0216372637485269b8f142406b8526840b18c431c86e30dd21bac102822f1922149c06b836280d301a422c84949b8b09641b241c381be070a6e1c22f0529370626485029b7f086c1158820954b0c645524dbd87c22bd26ddc3bb067536e641380f711d936de3848317077a0e826dac3c7192d36ce1f08c3e9b63148c29080fb088936be17582b29b5b0fac21a4dab8d0a0aca6d4cca50f12172c39b4da7863620826d2c2091b470c6c41f4da189ce13943a047a998561b243d441c3838604e2246c64b091a194a6cfc1010ade14a26cec31f04ba0d926cdc16b004a05ba6ccc31f088d307e14680c50521) (ReplayFast.packedGroup 6 0x14f42a282670a1a15940c58e2d100601a44f24b918412268c4af88410ef628bc4f684e309ca139c6018e3311820dbc5be834f13ba04542a28b910dca27a43a589f10e9e30fa719c9451c3f083c1c28e1f13d908264d18841145e27b41078209070a251470fc3c91bb62a5c4018dbb84563992104c23d12be23041b78dbb12ee08244ee8e05823e0d42104c20f09c613942738209074e296c13385450cde1ba45fd4dbb93da300c1a643a793da138c05484e5094e364c1db83a10dda0c9409b854484cf27b427184af015213842728a5b0a7a15142868505031638d42bc4209847a257c27184af015602a427284e704ce21440078209026e1514372874b074e393c4f849a393da39ac4f8820f06f236ec4f486ad0cae210451889a3041e0de41b08315128936ee10784e309ce09641b086eb0ca5365610784e309ce184c33686489ae3083c27184e10ce238e263bc88d041e08b463284e30152139429e8d3d076931962b18e3a920f083c3368d5709c6138422a8d71164d083e107890680eb01d41454b2388ce14c2562c4b1095e129c3d284e509ce38141f8874a87fb28ac1a8420f8cca12bc25884a713da263c107895f06da31dc4a28ac507fa27843aa8701108228bc63287a50e1236545918e6111812c8e18b84af015212c41c08a971b762c8c0c58e47134f269c1d04d95928a12c425784a718ca1e9418b89ed0e1231dc4c780a907b60e846ca88c107022a5c6dd818a9b2b365410784b1095e129c63287a518ee251418b89ed0e120f6c1d0813f14b602ac134839f04c2257c4c784e709ca38cc4f88ac506da19941fe89e10eaa1c0442087fd048e0d2c4f48b9113ba36862e385329b2b083c25884af094e31943d28c77128a0c5c4f6870907b60e8409f8a5b015609a41cf826112be263c27384e51c6627c4562836d0cca0ff44f087550e0221045188a2f06a2047c4ee8b911b0227a25c8c4e309ca139c5c84c6593da263c63b8945158a083c4af836d0cca0ff44f087550e0221043bd8a2f18062ce41a68e4b13d2277457a89f10eb231946d04c0389ca139c1ed83e11c6227c21fec9d913da263c3ae8c77128a2b14107895f06da199427084e50b52181c70f856b0e02271c425877907f92b1627084e50a8e2b144f0875d1c892b162f48ac5180627643708b7987022de263bc98f0a87150c4f6420f931e27b4107854387922512107c98f041e1b9c2a1898f18ee0dcc4a24c77841e263c63b89e91ca209744a28ca3192e00c440189d113b131de4f6820f0e0627c43a788c106e2199471f870110821dec51886db0dce1ab461f83db06c2268e11e8642841f263c3328269015602a410786f50df61be44f889e90e9e268c46083711c7e1c044a2884106e6328c64b877b18b630fc1ed835f03fe36524d1c6e1131e150e1bd89e5128a397c4ec420f895e12c4253820f1182150c4728e6d1289150e10788c113da263c25784b1094e06442a1894519462a5c72d8e470062041c40185b904461a84396488989ea07642f94543931e27b43ae85430ada2762107c9ed131e38a44f8874f041e25dc33284af0962129c1b88e3f0e02210442588490ef61de440c8945062a0dcc64b80e91cde2394656888913c21d74721872a9113268c4448c7303ae36140a68a21022a337c63b83629cdf263c72489d8841f263c4f6820f128904d61b0813506bd35ce1bd82a383ce10ca107c3eb0e120c741db839f0742223405580a9014212c46518c970402036401882a30565081e27184e7041e081c329424f9ae6093a736c0ff1cb539ae27284e70e061bd43a54e598e1202a439587291cb22cb41648ba09cd3088c11b8e678a121122732c10306812e2e07f8b8a9cc70d4453b827284c3081c1304e619c962df44ee4e5f93a22a8419c82371005397618a837706792b1627184e50a8e2b1451f89d89cb70c541bb833a96bf1bec5af4e59862e02ac05484b1073e0e841598b2d04020cfa72bc3bd067539561198ba0844f089c01582d29ca708945d14c658db61b8c27184e7047a091c6324e5189c6139c37186db0ca5393e71289769c9b138c27286f70ac628fa725c4e309ca139c59c834d069e27a411e8115172139260868db49c8f087c11888029c7f138c27285470aa638fa722c6071c8716a44ec43fd8b52138427286070c1a157c2b68547039a27741fe88c08a8707c42a14e418062200a71fc9dd13b238f637d8a3e81a7034c1a84e3b820e0ed271cc4550921314e1ba8c529c6f045c1a84da18de236825c8c6f7172138d63ae81eb0b5e1832719c3f11c631d643a34e2d8786263c6ed89449c531d646d04ddb86fe2a925a8c50513f52d0e27786d095f31ab44a949a185ce1afa045c08b16a22642045cb51077e0034152808b13420b3c10f8946859b11b4060408b801a001c57c83bf01160b345a14b519c620c8c6c489509313088434e8b50881f38a448744038d2a38b21fec11f1bb50b36152800d000e2be41df83230116021c0098ab7080618744c48711038a0ff420782ef05e60b343454e31801a001c57c83bf0e1216d43968e2f8d3e1a5c0094d89843e3622716c69d002538ae61f894e9c53199c4e74e2788a216cc2904b978e5213443954a8f951e0cfa060c059172d023e0d081a50182023a712c3e1069931662d085b118b12be61df81830e2626cc57c4e238d86)) (q (ReplayFast.packedGroup 6 0x86c115883e9cf3086c11588649cef086c11588369a0720644244a4588ce291245dc4491175315e62b8d02905f1c244174e0185d2380273ac443135a171c2984e73807a010429b4e278086389a738c69b197939be1118237107d39b60798103107d39ae19e8a11044608dc4274ac587ae2b12278c1d909e139461e087ae9843136c61045118b4216c42888e510dde12e400480130022112a078c10101e139862f185449b3b1be46ce47958eca1e5272fc09d037e059c72cc02700ed360e384872881fb1d4c6c140f181e203f44324b138a0e2c4a728c7051a6938a630d8e2894d7003c5354e4f81f6043c6484d33825e158c6bf8d33088d39362d88e329c970f345494e338012004c7194e4790961c02722c70b0e1a004a127c03f049d390e34a86369c830dec71d825f155925de1be825912ee2fe46a78364962b117c58a4e3f84b20d9a416c70b105908d622f82350c6d38ee0f681e3015938e638685db0e8138d6094816c95af08a456b4af78ac62bda719c011109938c60b58171025a01ac0564e2f801200440098826905f0f043944001800220ba716c70d193d38a612e864e880f3744203890695c7094457149b7936e327a030c06102e1389e03680ac92ef01941be825906be0d946cc8d5512ee059a70fc6631679215632988550c9537d6331847e9bd31ad430c865295d71d643818aea9bcf1a7c1594dcd8016000c006883e9b971a4c31b4d998dd609643278dcd1a9d365638589b69b1f19b43098b1f1b1e1bba6c9c5b11a09363e12c8d4f17f1362e05080aa9ae3184c22a8b0b16421a4c34c8d069adf14142b08e269ad316c42d08ce09aaf14343774d4f86423662683c0090022004c41b4d0580220024009801499f7002411c4c9f88be116c63bc4b9181300440098444980700440098009105530062d8869915992ebe2ca8bae97c31d645764bdb8c2e1bba5dbc5650b52353a535c25d14d52e463aa870096c7115c2944b1d80262022575cbe115752b96022804706bd2b1654f8a568b5f27d42d788e6956f16944804ab1822a08f4557c3db06bd2a9e226848494d316c461446899ad214ea2e8c5f50afa1742270c6890421022e28284e080d301a4045440980d210224f8c0691c5d100e034840293db01a453449e980d237d21b3c06906cd27960348d8e93c301a46c549dd80d237a24ecc0691b95271e0348d6e861b01a418649b180d22c72004c069001100460348010934701a45b1401380d2004a4c7c069176d25de0348ab0880f01a4203495f80d22baa4a2c069154d241e0348ae4918301a4557488d80d22ada056c0690159200e3878323174d150e29080330a45139e290852315a6341a272c2f70529138e3098c6918a113862b08a1a80e7030c0394417896e168405543a788aa14a2107ca010d3624aa055c9fb11e216cc2d18cb4814316d42d085b111c901a64ec89ed00d202843ae898e80d327843aa8069118202ac2a189c6815702ac1074069815601a4107cd7113c901a610789dd1c9a27a432b84e31afe02ac4f0875500d23004380894506d231dc4f2420f815627843aa8069041e22342a589e51ae2271c331870106d225141168e3a815702ac46089451c3e263a055c9e10eaa01a41d389dd0ac2271c3318b3d06de263c4a280ab12bd0e9e09f854713c21d5403489ed041e14ac2bb89e5074e1c041b784e6814327b427084e50b521834303856d0ad623044e385430e9e27c454f898f082e02822a1c66300d227b41078b3d06de2794273c945131e257c258c3151a4512be2e38cfa894f0f04396406980d2263a1ffc3d51cd90e9e32b89e9120e279205ac4671bd502a605a86d680d3210451789ed00d20f6c05489f10e060fdc714895f0de627741048e331181099e27a8c9e84130dbc5be4207806a118a055c20f13da0f246ed84e309ca377464b8e41194502a63a7806907b621043bd80a912be30fc4f486f91b2a2792054c0a900d21cc405583430822099c4a28543040e083a034c54300d21b841078945040f2dac4f240e1847a037e08a835e814327b427284e71c6101a642387b313da138c05584b109ca129c27389a304122e444bb8ac51b260edc4f880690142037c1d0839d0dd61bb419186530a8a0acc4f480e113b9037e107838513da0edc2538d93095e02a406f839f06460c940c5880303ce2f6a06fc74f13da0edc4248819041e02ac25880df13ba0e9c6ab866f040e271c159854f18120ffc0e68de713c10e9e4f6820f095e02ac05484b113d20384159800f1c5a062a070c6ad0e9e21043bd89ed041e0ffc67a89e081bf27b41db820f09c612bc05580a9096213942a2850d031638b40f38c0905650286107838513da0edc2538d93095e02ac05484b109c2139405089b101be062c71a81e713c2302421982f701c20e7c71682b281c31d3c27184e509ce1bac37686530a7627a42b486570d5a271c27786d6814327b41db84a71b26083c27180ab015212c427283a1073a1bb41918d050a760acc0ae8c0880d327b45c88977076e129c6c989a3015201a452d813701c20e82034c84113462e444bb8ac513e201a446087fd014227742a983a71b4227821d3cb9113da25dc1db84a71b261d74133839f074239644a24267862e2512050c4e309ca151428289d880d323044af89ed041e138c25780a90142139408f89dd074e) (ReplayFast.packedGroup 6 0xe8409981c31dd53d5620186369ea71fac2404f5180f2033a79dc50b0bb63cea7a7c70b18692b4e569869915bd3d3632b8642807f195c33286631222240c487803f11e92d5e5ab872c9e9703a45a442ed8d0e0bb435e4f1589723c527a4c3d315253c560088f148483085412081fc9e8f084c3df489393b6224a53ac58d14e93a9e0848ea69e830424787c237067d224e4d6889314d90a6e14d838e95cb1c447a047838f0618ca528c7051c5d288e005800310990ffe1bb8ae507fe0ef472b8db714463c3c552810312423bac095818a84970c541bb8b5e84930d341a7824b04922e1a2a6c54d14a13d1638483bd0e593d0e22a8671045a18d467c86dd0dc6185c72744af823e15342574c778a8614842288c769e7b1ba430d8f2e877f3cf446a83bf122d3cf61dd83b911a5067664f84d7033a149a257c4af16f93ace7598f3c9e831a141d24f1b8dca1c143838f1a9e7f168461a4f3d8e2e0c942234f3b8a8a296c2c94f39862e0eec51c4f37821e03ec00a4f358e261bba799c6590cb6240a020c10b034d00ee020803b090525be3bd8a2f12de2b0a705ce0b12653cc64e8810f109d3cbe2a18db09e5b043c4144f2b862e0eec5bb4f2986820ce418c8c0a9da711543388ac11da633e2253c709094d39463848e509e4f096c1af4b63820a2d8a792c45f020a14a2791c6ad0cb21902790c03508893c7e29086210ddd3c7637287110e263c6e64f85209da3014c7684061820a018278cc10f01f621326e2c103046e0cf25b8c37516e12c161ba86f91b8904ce1ba8b050df60ce419d8aa515ca04cc0188c909dd71c241de8317073e36dc1ba8eeb06720cec5528ae50062036425a4b0586ea2c12775ceeb06ea34441af4f17945e2df278ac00900263242713ce2709253c4e346872c9c4728bc121834c835f28bc0d7834e95af19b456b43c187860f0446946c18d82388a522c54f148925de37c89768cff1a3c33f44078dea101a535c6f914d539c61108e7097c31c0c5f04e238d52388a710c7531c41103618f840c9e2309a470d47cf87c21f3a72fc1c91cbd363e37c8d8e9a67141469949778cda25da3dfc3710f7d378e1178de28e7b1bec39e4dbb870636ea735ce6b12a1101e1be84069c7f1be471f4a6b863e29aa6ccc6e11b313b861e08ee09e1f0ddc54c4ec98c263b22610c041184134be2b78d2e9bfb0e0c6fe4d018ac23402703c1ed1c0d262630b89889de31bec7784d938b52364a71cc6f31c7120b6378882c9bd31bc46f44e298df238a26edc3c91bb5394e1e28e5297170e045c5440f88ee103a6c4c3191b113a762678e9c84c30ba41304ccd862a333256bc61315ad3c3633288ac9d130ef47444f0b9d721fec4974f0998c61cb2511c3ff14453c1e3328274980f1b4c36b84bf09ed288e18e8709077a36dc1bb8e5b073e2a645728e8502060804259818b014e04ac6038a229e0b040c079884e967f1bec59f4f038d3a1a5461a4f018d321e5a58ec01100122c7277fc7ef09013bf61188ba09d8723c407b8ec29927016c13a4c839906214c6494d559aaa307a5eac4eb17a93bee03581709df30ef47428a991d253bde221864097af12dc3888bd69deb234411588289d2708b47494b718df22dc270bce17044a086c11588109c2f23d4118821f103506660cc8e1698fb28bc3bd8e2518fa1cd2580c22316013bce5528ec39d8623c2742c3171d093bc628681330a7d3b0e084884e8ff716dc3fd47b59d861ed2777c31b10213bb618b839e9dd70c541ba8ace9dd3086c115884c9dcf1a7c61447fb8d321cb23c0c7810ff53b9634d8d4495e71c245794ee381620542770c69705520b4276fc69f0e593b762e187369db715644614ed99542208476bc103046e0d02734c4551cd22c9a5c9c455172639a673485249dab03cc08188209da704145434ed180b228aa767c6eb06793b363bd8c3e9d970c6c079833c9b9718546e54d318a0e34c2764c66d0c693b1e2d08c629a13342469b4ec587062a9454c88651cf239926ddcaa5153236ec41f4ec389be137439c4ec18f661b5a75fc21b0456211275ecdd306813aee2e3854901f925be4b787369d5f0e7c75783a49d731e5c75bcc69125d3ad626686a09d67186c19187169d63337c39a4eaf838a062a63dc10318f51f3e71287cf0e6d28ce1928a329d5b1a3c6154eab848e197c3214ea9848e389202fc01b00bd3a9e118833e9d4b088c11b882a9b2716846c94ea38ef62bd201fc66b0c262b6201ec03d007e0d4a750c1cd1a853a461118e909d3f1b943838c9f0a4d3a7601784629d3723f474cc36d12ad395e18b8e569d2f193c32481ff19e53a563158728905f0c5c38b40bb8d3620ba05bc0b701753a4e11b822310353a4611b88449cdf39bc19f4dd39ba600d42924e8f862a0df47498e8f1d213a4e03880650086041c19e821b045a399c6e947ab8f56211a748c10702da0cf46fe804504363754222852481bf09441ed80de9d1f03cc093816c95232a44082844695a3096437c866d15fe2b42746c07108aa19c424b4b9d808605b2571c10117392306038837d0ce22b8c24c849708b22ae467f812702de032c4604e8b98fe2022744c3c1122d29a62d08a689d0f0a5c1084d718cd635c2742c3bd06713a0e0b6816b01862302740cbe50e0102ee05d85f29cff1bb46a78b609cfb086c11580149cf7)))) (q (q (q (ReplayFast.packedGroup 6 0x166a03ecfbb12ce3a941b4837f12222cb43a6838111963f2450485590cca1c044208a150eb2285c15688491032212c3e1877b0fae28bc4f389b9113e01f42f58981196e0f8453887350b861aa47118c2b0be917ae2f5893100fa3eec4b38ea506d20dfc4888b2d0e9a0e044658fc9141215643328701108228543ac8a17055a211c3d988491032106c21289e71372227c18b8709073e1b0414b88ef03ae36142fa85f10b961b3462245eb80fa3eec4b38ea506d20dfc4888b2d0e9a0e044658fc9141215643328701108228543ac8a17055a211c3d988491032212c3e187cb0ef628bc20d842513ce26e444f83010ff21b6436984f509da1aa46128c050f6a26042f883e9194a0c5c384839f03ae02143ed8297075a0b1203ec5951f76259c752836906fe2444596874d0702232c7e48a090ab219943808841142a1d6450b82ad108e1ecc424881910961f0c3e5877b145e106c21289e71372227c2f6893100fa075c510859713f217ac4c083170e120e7c5f48f4505920cfc5d08fbc8bd732dc53885eb17e501f64988fbb12ce3a941b4837f12222cb43a6838111963f2450485590cca1c044208a150eb2285c156877b0fae28bc424842f13ce227c47786c113023c4465b83e1158638945388e870e6a045c11f85c300fa1aa405e829e8d8328547528b2d0836109418b870917d2344c753882a8bdb0c0465f87f90db21b4c27a84ed0bda1aa46128da90f0a1f143ed87df054236141d68cb883372cb40cd8a170eb228520cdc6791d4a2cb4212874d0702232c7e48a090ab23eec4b3837f12220da44f389b9113e285433287011082212c4248a2f0fae1f0c40c819b0b86172c1568c2b0d82260471185f50b2a31a45074e239c4a08fc561811707c2075c0ed8c25053e339e18087f88d833f24504819b0b9619e44dc8b2d142a170c44f8fbb12ce3a941b4837f12221d341c088cb0ab219943808841055a30ac42387b310922064382841b084a279c18b839f17ce0aa439689310b2a0c0462286d70d221b02156c3e71c45066e596874d1d4a0e044658fc9141215641b4837f12222854332870110922064420877b0e0a10bc216841b084a3eec4b388a114e2260418b8db7073e2f9c15682af0e5a16542f885ef03ae13a44778ce71a2605f40cd833f105602b401380ce965b28545968b2907921ca45cb8a0f0d26300c2d089f8965b0f245968fcb0e5e3f362d889f89f971a645074fc9941e28543ae83c91f922ca4397869916593f262d6859f165a37bc60143ed83aa0fb27e2c11f195a3ee443685351842090c1a84fb98236073c0a64ea59f72283c4fc8aa113a23a947e24fc785ae3042596c7070e0a300a1f7c3171cae3a141f78b2d15ca269a7e2cfbd0681361e04e80c51b0d3f0e18b8b6a9f831bcc3a143ff821e0d02099c31507fe1c246db839f0266380409a4fbf887a10dc1fa84089f773eec4fc4fbd821e20aa7ddc9991f723eec08780fb105626641b98aa1141d3eee4cc8c971f730f2450a4bbf81e62efa7aac5070a323d5262bc377062a003c0938c5706c5010604480409f6f21043804fb586f2094409a4d9f88aa16d46cf4fb38302023a7d8cc6908be2c840044c4d8202313260acc131829100e2018cbc9eab1ba42848f5508913ebe18c821b14713e2e2338f8a9f5b16cc2288d9e9f57091c7ad4d358de234d25acc0710cde0a4255fc61316b12a46038856306fa1bec0978d7f157e2a440b64fa9842a085c5134b758b1a2dd27d3c2fd060a1e327d2c3f704953b3e22f82371d9e18da7d1c43d086a07b44464c1b87220e3c0ba8177183534361e6872882ab055406b8d0c9813115c2288c089f433b4c3388e8d163e08742234f9f9dce24727cec70110861b627cdcb2913393e6625c80130012004422284490a413e5e36f8f149f2b1b9438387050a4e26ac00484629f2726ac71742458d5e09143234f91860a09d27c7c3e112dd3e3602b81db02a11e3e2e481750a6e1ffc3c74ee78d2e3b9a1feccb707f9324e3308c929f17047c5d24adb86322b6a7c4c319107d3e1e37b85050dde0c647974e678c262c9c50d8b1f043a399a2c5c54716961bdc282846f159228fc0e585e30b1616047978f3d06321bba7c2caa11e313a1e1e3810d034d0f963ec87d5069a0e3c11e8e8683630f941c881b10e6d3e0e1e488b09b070edc6c14e4d8b4239327c0c6a70c81372634c8e3295fb372431b482d862a0dd457e43998dc61b943828cb114d21a6429383e30c6d0bae4ef882d04020e6417582b087c73dec49d42dd87c60e3c16e87349eff347c4c94f7d8d3a1a5400849f18e5e1cac38389f09ef700c407d883f0446265a7bcc4ab096e1a827bbc7090e553dd62d485209ee714cc298812318413dc65188f6f8d5a3aaa5d0c0fb17412e760228b9c9ed71bc474b4f69846e3dba7b0cf69062a1bd47b587031ec238b61ea8a39021a1fec6348eeb1a3136562938d951c5a1bba7b7c22308913db60d381bb031d3dae2da8f699c92266a6fdc31506ea37ea7b3cb27044608dc2234f65837a04e27b1c8fd06e222da69ac70b1a693d8672489969ebf1c342c94f5d83fe080c1b04f5b88ce19743224eb1862a0dcc1b044eb89d613cc7584f59963e213a7abc11f14053bae2838f1497db0c845f64b839706350a6f5c4d10d45070e2218441133e37ac4dc4133863a) (ReplayFast.packedGroup 6 0x249e0018926913b000c44e4bcb8006393a5e4c00318c91026001840893db000c4f6436780060d9a5dbc0031ba92ec60018db093bb000c4ee49c78006271a5d3c00319fd2e760018d14861b000c1864851800621421dac00307692e660018c909243000c49049b3800626ca4d1c0031345237e00188de888b000c222444b8006112a259c00309652ae60018ab8896b000c25a444980061122254c003095126ee00189ba931f000c4c7495f8006257a483c003120d1fce00187f2950f000c54340ad800602b25b8c3ab18352d8673f812f06f6366a5acc4690c892cee3e18779195a016c60a814e966f094c2754b338ac214ea078c003096a20a46c580f111752cb61de8f7696332c643804b2b86021b4a593c6fb16c204bc2b38e60955f2ef408a874f155e3b32344c6890a812c660018655088a112c41388390c6a1994749473b80060f84224844b088e28bc3bd8e2515862ce45be823d022a14b441b85450d4a16fc39d4b1780061114224854717323dd4432463b8c763122099c63b02652c1631d8c5685db18ec176407d9cce01f257fcf6b00f92afe55f807c8b17162c03e4adf9f0e01f256bcd3500f92b4e5ac807c95a33d9c03e42eb85d601f2564c63b18bd070e31d81c2957b2b4c03e4a899d6601f2542cbcb00f929d663e807c94d73cf403e4a599bc201f2511cb0500f9285e5b8807c942b2c5c03e4a0f95ae01f2504ce6900f927e6764807c8a23144403e49e795a201f24efce9700f926c6627807c9333340403e49819b3a01f24bbce3f00f9259e535807c929f296403e49319b3201f2493ce4100f922a66f4807c914b363c03e48a19c5201f244ec97700f9215642a807c913335c403e48958c763802401c80300f9138e271807c911735e403e48878c7638aa246c48d00f9220e5fc807c91032bfc03e487d8c76348243acbfb00f921c6628807c90d32b7c03e48619ada01f2428c9b100f91bf6638807c8df3332403e46f793be01f2378c92700f91af6621807c8d772e9c03e46b98c76220a35acb1900f919d6593807c8ce72cdc03e466f967601f2336cac900f9097e12f807c84af095c03e425384a601f212ec25d00f911be237807c8cd71ae403e46538d6a01f230dc61b00f9096612c807c8c9f1bc403e464d8dee01f2325c66d00f91926337807c8c331be403e46138cd601f22e6c63b10a1099631d826484c718ec131452f8c761af2296c65300f913ae326807c8973192c03e44958c9e01f223ac64900f911ce31d86ba8567186403e41f78c2601f20dac63b08e9029631d8672807318ec239400d8c7619d2005c63b0df9000e45280390e9a06d438280a5001a002c00181f7113216a443241f78eaa00e20dac039001a000c00581b51332167c2d684b8836b00e44c080390e9a1c0c052c87d165221c2051c05b17e9026e02d836f18722ccc7e38272809308cc30a8e42808f076c77140458eb22ca2021c36f0236074c5a44039814a028c04d8043008a21c44528a89008e00e40da80490e02151c275810705662e740b485b50b520e040fb4049813602940518a89114a227443880490086002c32a852d08aa125424b856b179237043328e931a8914b6331888689d70034511809b014a028c54488a5113a000c0058b9917fe156c5db88868567151c04d80a501462a2444e8871020e10941d388950a9e221a0dac8a510e20f246e64039808e026c05280a31512229444e8871001a000c0058039107e1e7c0068003001620841e4875916061cac5cb86930b4212e2023c09b014a028c54488a5113a21c443a836f10fa0db443083c910d2041c5e2403990821dec517809b014a028c54488a5113a21c443a887d0792011c45081b50e6a1cdc1a7834d0d4a00e20dac875014a028c04d800d0006002c1ed83e1176235843848db7129e2f5c1cf8b2b0f5e0aca023c77b1462229444e887110ea011c7b78868808f21d40018d231b66358201cc1b510921fbc420877b10ea01240238881111600e45e78e030cda19ac44a865510d2221c2e681210a5a14bc76884eb090521d60068003001620fc43888a910d2229443a84b1113922a64388875008a011c498835f07b6259c37a88a90df201f437080a50146026c3a78c3f10b220744f38a8916f622924f3c87512ce1be403e865f0df60034001800b14462ffc4dcc3710e01259e6e6896710e126663aa801493031d3c454496790ea000c66683731ba1253e052800d0786291c1cf8e0f17ce379c25c493190ea0dcc438488d870a0edc7d18437061e22321cec70f0e861d144988bab073e0e741928a749263003c1918a7507412446688813480fb01f44a748ef8a963682465c51b0a3e05c244fc3eb063a0e7a415c3cd1be1202e6088c1c89e313bc6bd8ebb0b8e16642f984f103a2337c39947b5843a2af23c2ce3b02ba2ad23b3c56f1d191b361e687ae8d8701c41c28294816702cc66f46c1876e3dda2f6c3851f4517ae1db8dac8b3701946e144258a0a158c291407d80fa26620cdc31b150901f60cd8ea5165a106c21283811f9228247dd896706fe244450a807d0d1a166c18b8f45178e3f34601459b86d21d3446585590cca1c044208a150eb2285c15688491032212c3e187790ef61f5c51789e71372227c4c08cb707c22b0c7128a710e6a045c11f85c30cf61b0c71185f50986289c3b3804f1016)) (q (ReplayFast.packedGroup 6 0xff61b583fc833b16cc0ce478f83a21e3a330c5511f15028e33080a298ef16d471649f5870a27d244bc56f112d313e2b58c76989b079c62642458cb609125b1c5571f1924361c2890c962707b4627400386f2000a3b1c56b1981168e2d18b128bd315bc5b145af8b5216ba2b9c5e90ae515e62f485788aeb17a42ba41f58bd207d22ddc5e90b7516e62f485b88aef17a42bb47618bd21d82307c5e90ec5140e2f4850289ff17a427f45e38bd2178a2f0c5e90bc1005630780148c13182400a460d8c1a0052305c60b0029181e30380148c23184400a41ef83de00520f9c1f3002907960f280148ba7174c00a459f8b3e00522cec59d002907c60f880148c03180400a455f8abe0052302c6050029159e2b380148acb159400a45718ae2005227dc4fb0029180e301801489fb13f400a45fd8bfa00522fcc5f9002917662ec80148bab175400a45d78bae00522fdc5fb0029169e2d380148b5b16b400a44f989f200522d5c5ab002917de2fb80148bff17fc00a456d8ada00522d4c5a900291d5e3ab80148eb71d6c00a41eb83d600523aec75d002915ae2b580149a0b1a4c58546fd89ba137c381873313dd192634c86fc80fb192403e4cf98026004400487f499831b94382870718ed3226326846f09292fe63238d0b06a12c265848be989b6137c3204a7587c229d21ccc7070e0a327c1cc4b958e0a3a7a5aac3e107c92a1e22a856f150d2d2e0078007022128361b98315078a0cea505c10f1df9281e1c08c7a93ff119477f49f597ae09545aa8ab4939b19342378d3e932b18643f6497d998209d402a877092c70c541b9833c92b70c6410d837f0679252e1bf83c716ed24b63388b44921b07b477d48eb8ade2822463c31506ee2ad47038bd7131e2e540b3489788aa01c45fc8767043a08bc0da8ab90a0a1e2e07a85248e2b330c64f461b8c2e112a289c45519f2144c29345cf83ee1bba2c5cc030a490fb628e833c85932b4407d8a08855329dc5614015802a27d20a4c3811e210056505894b132a0f2468a890d002a1b9c38387050cca052419f8f3705521c545038c9f19790aa600a894b141626541e487050e0e34146c9872f0d32281a0a4cd15121a26544a58a0b002a1b9c5bd88c706e21c244be87051b261c1c6828703141a1b6c37286e30792365c0a482a9192e3a7c4ad852712c6151c22883e10e0219dc53a88408553282c4ca894b07923cdc19a8d788293282c00a87031b2e3454486899512961b9c5bd88c706e21c244be8a0d079233b44b18373192e35e479b40159416252c4ca83c91a2a24342c58c9712c60db430d874d150619945f488c7002a091c676897d062e0cfc0a48d710e0227342a38b93140d0526109884b0f8632241384015802a07dc5034015932a186c4a5858b14160f24696833b08360cfc1098be9118e3454486866515061d3464b896306da31244ff8b4b023e1c04420884b109228bc3fe82ad0ef21f0c561897d073e0e841008173002a034468988eb1f8a0fb40768149125a0aa41648d930e59052608f8301197e09dc44b814907d2173c3c54d2d9296162c18c831b002b00546b68a0697d32654505861b15061d3468a890d12960f242c58c9712c60db41c08a9716f629cc72b83410dd61bb418c897d180600546768525046e2fa230dc94b141626541e4861a97d334bc4e1c5631bda19dc4ef458b9416252c4ca83c90b16186e39587291b261a4c503458b97d224b468a890d1296041c4638371132a282c3a68a830eb219941808d8512c6186c6b88701139a162c7b882471a5a1ef40a382748c3736144b18d15121a26545058a830eb21d344a58107118e3cdc18c810d11d603a4420884b0ef2186c4e18f710b1536164ca8a0b12963cdc1e483731af32a84503461b86e21ff45178f710c3631247e289fe97d33454486894b020e231c1b88f370632282c4ca83c915aa0dcc33289631af21d34541841b17d225f467683e10c3631244ff8b4b16fa28d43804d799056364c4f84d718cd22cf26b6ca0b129608dc22f8b211b96364c68285270d321ba431b4d518dea2c126a2c1031e1d34d61bb83151b89345668a89949a4315843364d159296282c1e4837f1bb627d44e880151cfa0ffa4f6cba70ddd17ae1bc8709076e17ac1f58b2f086e0c244f64c779b2631da680c69308e133fe035816e97ff10cc391843a8e93263c48343678ade2ffa05fc38504a22d4c1b383f3131e2ba45eb80bf018e1d2266fcbd702dd07560a9814f03aa2e1a664c61b19911ede7128ac3049a045c3db4cc98c320c7c3774a91952200e46bf43c38786291a03ec56f00f932e617089ec8bdb0edc2f64c91931e10ea566c693159931f61c2841d081231c6095835e955f28c4356865708ce3544557417d88660e840be840898cb04ac0564c5f8232053a62bc43705c606f4628c0c90159313e187874880d3003c15280691d5d2dee1c08b7a9893141432686ee8007000c7df488d800622323c2c0030f0917b600185ec9887000c7aa407d800601f260dc0031ed1162e001858a95bf000c56f4c098006302260ac0031f1d300e0018f2097ff000c7d04bfb80063d0a4b7c00312dd29ae0018a6a97f3000c7694bf580063cba504c00314112e4e0018b9297e7000c6eb48c18006230245dc00311752bae0018aea92ef000c4bb4bd7800638ea5e7c0031c61) (ReplayFast.packedGroup 6 0x30a4631833916f63c646518369108a1d3c380873b1081058e14387050e0e327c37284d709c616c4293890511ee10fc31584e30b620cdc397874d0e0a1c1c64f84d70dca149c48280e9033a1e7c1cc875d02c612a40a580f511aa22c4098879c82c71c143838c9f09ae138c37285b10a4e24141438399087e18ac19b872f11261c2449c875d0e9a3c6c109819d08ee1e7c36d86e31ce207fc48b83010f7e22c40b1856302b237b44a489810a5a171c49b86a507c230f2482c22301f612a21ccc4e30b621c143838c9f0dca0f8c293433787321c143838c9f0dca138c2d88527066e3c6c2a384d7087e1954143879f0e121b6c37383cf079a250c49c82390ea207fc5a581630ac605644a483650b8e24dc538836d1d01138e3828707193e135c21f862b04260674143879f0e121b6c373801100261e9463c883f186a08cc1e48b7b0f2e308c271872f014216a43a883710cce2104425873b0ef23a446748a4e89c71d34247c3010f7d10fe0ce82870e0a1c1c64f879f0dca1b8c3188635120a1a6438e869b0e36084c63c8eb90602149c0838c2305971d3c3df419d850e1c143838c9f0e061b6c37286e3033a18c431a89050d321c7438d84d70446004463c84471012138c627865b087d06763828707193e1b9437189c50c6e135c0ce82cb101200442d8852701f62502165c9c5033a1b8c3828707193e18dc1118940833b1c143838c9f0dc618dc26b82870e061b943098c4f0596003c11180130b623c6c293856f091e04440ce89d689af1c1c38286e5006200242d8852685971c1c3728705189e184c3718c9f0c6e19541438703087e16c42548f1b0a4e123c07d84d704720b2c4ebc72f11261d8221fc79f050e1c1c38287090dce00443d28c790fba10fc3568753107e30d45bd823318462c5c3cb837106022c6442088470ef61ecc63a8c8118e61b4c36b85c31d592716143879f0e0e1c14372868d0d321a6c38d80110026002463c87971e3620241808613189e15843a888370b8e292a143c7050e0e327c37386e3050e27143388a8b128218dc6918699185127163828707193e1b8c4e242878e0a1c1c64f86e3050e27163188635045a318a4c6c19102210a1e3828707193e1b8c14386370d321c740088013001220fc5b68c62850f192c117821d04fa0a1c11689c513ae26324e2c9c513af16c465549c58caa1c143838c9f0f3e1c2436d86e50dce149c49c883911621ab43a780d706ca24dc6f28cdd17ca2cf24c6c7050e0e327c3cf86e51e36149c2b6856301ea31fc41b49438b52250c2b68f1a92871c143838c9f0dca1b8c2d4875d0a4e27945a586990c6e1cbc01883cd04711e76527879d1092199a492c68d1aa5241638387050dc618c431a86990d3622fe0098cfa91271e7c38387050caa30d44a385b11e361cbc2a3874d0eba0034356808b0ade25244588cf519ca3a022c8c437087a0fd44d1458f8b1e164437746af8d5e0bec36b483b9a0617c2049c09313d51fd62b38bdc8e2b13f40f98014851b0c54325822d16d6285c12c841505191bf61168eca8ccf0dc46b845898a0a2b5c0fb871489bf07c40b544dd8b02162429044db86e22d6a26cc5051a110b26309856b0592115433a8a09092e12441168237020e37da251c61303ee2c2a102c46f1665032e30580cb0c0d024e049898c812f1cac39789f10e0a3c6c75a4093812608143a7809709ba136c63a449d8b5a1cba102c2050eba250c1e4849d13de2a7c59885d71ada1a0453e4205928608144c6837f1bb60f2425187f513a2275a251c943131a0f24102822b1746043c4eb44a18456040c5d142058126250c4c68893120a128426e84d90eaa136c63a84a30dfa322c41d8b291032081226dc09310b61eb45f444a38126250c26e84df09b231d436889ef0d1a2cc2250c65f012512764ed849d0a96024c26e84db012e2c2224ec9db131a275c3ae8943079216a470e85a90126137468a872b138a291437e40978cae024a04ac7fd1645024e4a18095012627bc38189d7012e2e5c394872b0b4233e434989e2812f024c645409587922632049c09314f627144a180950d1a263438383c90e5a16844eb409589ba137c26c874f0cc633da049c4a30126025c24e84a1012a331c0fb89430cce2414325822d0c6a2afc266869319f1199e53d84a30126025c24e84a1012a331c4e2894309b613644c6892506d20e0433388bf0e9e342a492ca7b138a250c26e84df09b20f2455086670e9e33dc641868d06022494577823313ae0c6c4f487f49a17016c2ad8b3d0f56120a665c3c903ee0dfc5b58bc50c96376c25886e10636378c25a887094f726344a183c914f61d343aa8d2c94f7342c4a183c914f634fc6bc8d850e56137426c85950bde205c3d987290d1a332a6c2c7050e0e33e432489e29af329ec4a183c91a5935b63958b970b3e33e269fca7b12860f244498d2d93ae34563b18cc18b521caa449c5470792128c250849d012e0254049889294f7250c1e484a30942127404b809501261d7453d8547112715642a588bf1126275c0838b7b07022a5c28283410a4a080c6014a7b99161d7426e84df09b229ec2ca8cc09a17250c1e484a30942127404b8095012619944828cc716d608b46ed81f7063624b43fa4cc18eba322c25184a1093a025c04a809309ba137c26d89d7198e022c4ed854b1895))) (q (q (ReplayFast.packedGroup 6 0xa1a148c96111861c942c1833f139a03a468f89f284af169463340e781ce2724611822d03ee24b460c8ad30c9618d455f8755067a095c148848b110613ac3278681134219ca12bc0e91db6230c12c825312c22194605836f01ba239c4e681d71799039e1168abf0d1a07dc32586350eaa11dc2778c0f006600a4416896101ce230c1b78b3d108e26443d9837f09ca1b62073c1f70c9608b431a802900660e0c2cd85e502e235d41718c5080db27dc03680e708de15e44c8838113f60f240a4caa119f1039e0fb8ded0aea184c2448635044608dc4328991152e0f244fd406d93ee01b448480e70aea2b4c2b940e793ee01b4484822d157e07dc3258635099a2854612864d110611d412b868110e21a8c48081630a16176c661882f0a8a1d1460c81c9081629fc2bc406d8a8e1d544fb8c2512520c04332899100da25841b68701108e1ecc073866f0ad2272427786d90d1a27ec0a48a2481cf19942a3875513ee30944948301132201b44b0836d0e02211c3d988410ef609a40fb89f30aea15cc5c3861312f236f44fe8aff1116311c37c406d862a0dcc07385750ae6214469a861303da01b44508bbf10c9039e1b983150cde214469a8fa5167e04bc04e825d10ca03cc2868ddd135e039a337c6650a8e1d540fb88c30af20dc4309866f10ea1c0411e86a51096211c3e187b304e21b4c109868d0df133e654c8ed710c933a61e38db51542302a569c1f7045a0e0c4968ad31d96094c4324cdd8b3e16b44804249815e0922663c60b098e0052655c6fb0b3e16042858bb90a8a04bc2bc4ca58b5a1c9a645c23d08ca14b2429c753130a214c61f4c83984a27ec3848d8307de2ca2630c98f03e6000a627cf29185e39e2622c17702f2279261ec37f086a10dc0f28408986f175c29d4a5587a62952612c9fb184a0f4c394816313ed30964fd869b13ed308e1bf899098331bac18d8319125a2192606c64d08de2ee25f4c1e503e602b241dc83b0e012f7654f8f48979b2d2408f89f294ff27ec1e48ec48bcb07dc116864b14fe17946074b87862e0ec41c08a991a8a2dc6550886494ef091c1b580a314ee0d325b6c6f30bae1d1238ec6190e392d862d7872a96b7167c2d68c28966704bc1bd81f102de2d84036898f16bd2c26083838102d526be2c685e292df141c2ce8a1a8aaf0f1c617448f862a18643774329811e26bc0d2409b82c631a43fd8010804308b4194833506622da410987551676198c2ab83690eaa1c0442487ef10961f0c3bc84ef045a08dc1118329066a0cc45b4821306e62ccc2478811123e23d4068805b0f7e307466c8273090a0c1404d89db023e00840a7448f8eaa084c247821306520cd41988b69045a1d541b98b330cc6155c1b487011092206442084ef08ee04fc11b822310362d6c3ba85ef03ae2344489816316121fec2da85a5002215e434987291662106c48a8d130b8e23ec48583e10a1a25ba5adc59512262c262ab8163161231a43fd8fb300212cee48e848f11f92cce48c848f11f12c2610980d10cc61d54380884b0ef21f0c58488d3123e23d40eb805b0f7e013c66c8273060a276a584c75504262c2424788d096131d543318701108e1ecc277816303ae1dd42ca872d1e2631a434c862f0db200441808b2112112b9622a8d051642004256fc5470ab2155476d8b9311792b5e0c58eaf014e36aa4d3c3170e120f2457289a70742106c74242058c9a14141024a6b87922e8a3f1c7e30949011638180448e23041c56d43bb94d62b7a0ccc94712020eec38883171e82066419f822310ca05fc6898ae50676264420d872913f506661dd819918152b3660085a9159a181c2ea8f9894fb058c60085a914f72b3478a4a6d88ce305a515c76d0ee1289e352847492fb084c16541638292058c4c84093812625f20eac09303a928260498b3a849f024c12749f181263e9a1fec09307f927be0498b7093d7024c7d449e58126289a124c0930491278e0498bcc93b7024c5154085812602123c8c0930f21275e0498c4487bb024c1ee41df8126077a4e2c0931949253e0498a6c8edf024c3b747df81261f7a3b9c0930ee51e36049878c8f13024c3c44099812602623c3c0930f0d250e0498c18894b024c252477181261dc2449c093186d1e7e0498c24853f024c14f479d81262e1a0cac09303290fce1bd83651c1a0fcc131c1ff04c505260b18149128d1d26002800f04711cee53a88408e3b09644a7471b8cc6240a24ec75d09391ae6630884a8c5707cc4c744e38e9e0db4676414989c60f240a48223046e08b40b1879f0e1225e44848865152e230c1b8862b1392184c3a78ced12c20dcc35c8c968c570524116816312120f2411b822310ca2a5c46182331252084c3cf82cb86020b2a271c3c90292088c11684e302c61c1c38287090dc618c46018011152e132c70d872e89c7058c38387050d32240226bc3c9194505260b18149128d10fe6408c7309de11fc242805918210e661b68ea8866f1b6c3738748833b029c60641498292067437186990c6e132c5478163170905260a481630dce2424143cd23132105260ce86e30d3218dc2658163050e1c24199872f02922642143c6e7170a0ce20cec1630e0e1c1448041638f3e1c1c38287090db61b9437386e3193e0a1c21f865502c618dc34c871d19421c6c0088013001231e478d85270a8e) (ReplayFast.packedGroup 6 0xa66456890916f623f20c9c877032623dc45688fd121e0e0477c41938a5606d40c98c7f0531064e162819306fe2a0445b4193862e1c247428e57154a08b45e589f6816f171c2a58751016e064c37f8af510ba216c3f887ad0a660d246c042c5877a32ca14cc947116223dc4a087671299064e05b836f06da064a0eec0f50a1200142da81e715c6313429381a10ade133c0c0809b08c5064e1b485c70a961d4437f8af510ba216c3f787f110321ecc2998531022a11940c98913119a27ec5088951098607dc325835304a63d620c9c731032625344a388b111ee07dc3258767163e25040ee88390a1203d44a085c71a863aec27781cd0b2a059c293804b154d07764a6864b0d6a2cdc34686a51685064e0c9899711fa22dc4c881f70c960d4c1168107163e122441f41938792064c4568909121e2a640838e930681064e1e48ccb154a23244fb8a99020e209c1158a6a816f171c2a58751095e26bc409883310821c0432a8af510be21743ea87f1069a14c411e866508ca18fc2618193134202dc2ca8889149a279c03e84c309d61a940ee81630e5a1a3427a86d483271d4425789af1082152c57a885f0faa0d3411e87010cca171c42e87f10a62119431f84c30caa13ac3988299032616542cb8a4d13ce01f444181dd921e23244fb838301fe27447d789dd0681064e14c8751095e26bc420854b15ea217c3ea834d047a1c0433285c710ba1fc429884650c7e130c32a84eb069e048c3ec885710261f243988a790bde15fc23c8f7308d60b5416d82d70fd21ec436586bf0e0a0acc34384950dc207741d489e7071e293443b8193058a3a220eec173074a21dc0bc81dc85331d442a589af10822bd442f87d5069a08f438086550b8e21743f885310c7e119427586a50a5639d442d8813053217bc23c8f7308d60b6c3f286cb09da1e4c3ef42998ea212bc4d788410a962bd442f87d5069a08f438086650b8e21743f8853108ca18fc261865509d60d3c091852b1cea20cc3988595097a0a6403e8883121e23244fb8383020e27441a08aa513bb08ac45d48838a9631a435f82d50cc63dca14cc7d5007a0a6403ec94d128e22c447b807d053b198c4a0429987521f641e983c9077a21dc1c7891d053a0a644a744c3922623344fd8a1112a2220c1c1810714bd12f62a587010a62130c25e866313b9297e1168a5e93cf0f3c1ea893a93bb08f432a863f08ca13ac3528f7305ae1b524d7c7511d45268653c80b9817217ba496c9e31a8502de3a885c7016d228607d810f0951222e619888a913b0de43ae800318c2079420484348edf1dbc407488b93a220a411883fe8dfb0de412c89948d9f0c6c6ab448392d6047c502811b1116254c4ea805b027e28dc33282fd060a30442418a13113a21243f786fd1431120e3e087770fde211c24186cf0e01222e4a989d5027e28dc12388a110961f0c4458c92914319943808a190e9a1d544fe85a9153e3e6a445c953060224d44458a12913b19943808a190eaa27f40b1855f0b520eec4a9488b943201244fe487d823e046c3b887e716b11bf6502848b122a26c44ea805b04ea0bf41808c11126a2d045418bdc839f08fc0ea894301d605440e789da8ce70d3c1a68117047e1da2337c9db04e5033e06780ac8bcb2a6463d8c331041012611981630d360f4c4f4872d1ad2012428f8b6915b6369a2cdc1f70971160e02a8f908aeb1bb418d86888ad301c44ea44e587d62cbc6b98134893719c456044998df6263c5dd89dc891727f44ce837f09160f2450c448b93a22a946df83ff1041122618c833c88b303cc09388c686a70e0c37e42578b521c9a0dfc6ad14622e947668ab10c8d0136182804d04ed06de44e812713cd06a64c8806d80da195c4fb8c251252223c4d489fb02c60f245948b970e521654346869319ba24043aa857b04ae239c20588c31db6075c0df836906fe0dcc380890912c2210442488470602091c51788190f6617c453781a9036e0d4a0dfc9f713f60f24205816316522e5c39486931202161c2c0825719ba1d54346806d0cae30940df8db7086a10dc4bc82f70c7603243a381f513fa06742588c6d07c225820dfc9f713f6058c59483c90e521a4c66e8b971202095c473840b1186075c76d87550d1a01b432b8c251252320c244843d037e07d404f852f09162aec43e8e3912c21b844f9836f08b1122e1ed89fd082212c46368301121112264fd83c907b627dc0b18b290e521a4c66e87550d1a01b432b82f7091231b44fe448993f627dc0b183c90e521a4c036863b165233745cb890104ae239c20588c303ae3b6c3aa865712be2aec43e8e39061e258437089f312120db422cc11f1e960cea205c38102910a465c3899080db27ec03682910b5a27dc0b182910b3e24043498b850e510a464fb816316522642036c06d13f5039e1b98ce880db102c07389090cca3094494830100da1d544fb81f702c62e143958b970e52240434682570b06239c247896106da264414889c909de15547ce429182c607dc2c1848f12c20db434686650eaa184c60689f30a961c0442588470ef21f0c3d986d90da613a435284890916126c317845919b60a441c083388917012c2458d6704ed12262758b810931102e4fb84ad096e27ec0b186930e4e1ca41ea85b8850f0f1c2ab8b7081cf01b44fb80e70cc627244fd822d1832)) (q (ReplayFast.packedGroup 6 0x119c2a78dcf1eb5107614a8255050605641ad835d024e101c12881b7083a040c36a441d8a5606d440488c1104d0a0e14a825517ae0df40ac816f00e2101c29581b7083a0a0c4a8441d852a09545eb837d02b2366c128845909ae213a203c159052a09541ad8bd704a20d541be840702de366c0358499106e03d44f9440782b20a5412a835b04a2049c0978837020a27ca1adcbd706fa2434632816a852b0d540db837d18fa2cfc145807100d6101c4c7835f024e055c19e8953067a39ac141c7a90eb905663c28355036e0df40ac82830ae21d741ad8433131e01ac14a80a516d625421adc2830eba0d541be8409025615fa141c1590f0a0d541be828306b610241878c7d083a04ac24c8907050209fc0b385730dba29cc28e876686b706dc141803902b21e141aa837d0866263c1fa83f700d61d7c145829504a20d641ad80a502ce058c2148b9901ba1bbc30f8621160e03d42b98cab164d10a6019802b00c613fc26484c7160d0a0e2b7835505060c3c203875f09ae251a141c1590f0a0df421986c307ee19c43af84d71299056621481590ae21b0c33882830b371d6450842838ebe0f244a6415986fa10a40db81590506057c0528294850705641aa837d08322d7c14185730eba15fa141c283020e2532141c8c71299056620c842906aa0df40ac829500d6057c48386390e4215fa0acc35506fa10645af87850b3605641b1835f0afe2fdc141875d02ce14742b941598b360d541be841916be10a43c281b7024e04ac0af815905161ed412a835d0f6215cc3ae8e6a8f6315b431e88cb0c6e1e4c5ff86e30c2a1d7c297874a8f2716042f0463d89da22ea2cdc35506fa1c842bf812702b239aa2bfc4050ebe0d5e2b689fa86ab0df43758321063e18f42cd828b13ea0d5c1aa843b0866059c37f857f0c6e1c844fd8105109d1d9e31a894c8dff00cc5d3459b8812078c31e837d0256059c18a859b0dab04144a3463d862a0c8418f8065107106de1be825912ee06dc145806500d621442cdc31506420c7c41c41b792ee0df40db806b051224c442841b784b218641be859b013e06dc18a8a1708b2086c1158b3f07ee18f20dbc1b712991b2e2b689468d8b1d3c50c463f8e9e284a31ec4b508961afc42a459b836e21442bfc315129914c61be828b13ea01ac64845138abe14143798c3689fb19c428944ed845e117c57e44af898212fc23f44798a1211221a3cf150b6e2d5a157c2bb07b107be0f784fd00290aae2b680b90a02181a151c50908ae112214ec23d0caa1a9431e864d0b350a663848b60830b235447881851156047c1b78a4d108228bc56188d9008e0ef438488db0eba2d820c2c18511b5064e2b685a91479061646a88f1008e1cc41a183c9070207c43ae8437087a0b940a58269030a041c47341859cae0d0420881c91cbe15c40b5414b87020f2454c88d11bb620a477a810314d502de2d4875d051e1caa023c047016e0f842e3854b0ea2026443b8a1113360c5c1d88b6b12260db40a581851199052e4fd83811532041c73540bb87020a8a04cc04712a101f61848bd6808f02dc1f383e907c20f6c2e3854b0ea21cc40c988770e1212bc1db80bb10de25344a381f700fa0dbc08f8533100a1ff43ff87790faa204c4208859008e0d443808cf5013208f432a86650cc61a9436287bb097225042f785f3049a1b7c33a859503ae07e468c814b149901f605d8947129a21bc49e80b707c221dc39883db0ea2152c0c984af076e1c241f383e90b8e14ac458807d0b2a1cb47848e510d1a15ec2838187122e02e46f689410cc613bc67b86a5053223dc1b683010e02210c4eb429983ee192c58f8b37096502e62b78a1a80fb02ec4588947129a02dc3a8854b03260f9c1f485c7053223dc32580b900fa1c041a385330ffa204c2f780fd09d22504038856f1a5501f603e829c8173171c42088490ffa206429880b901fa308214cc7510a9602dc0c983e707d2171c1b6866508f102ee05b83e110ee1cc41ed87510a9612bc1db87090b8e0c5c1cf82ab16f602ec1e18f450b2a13b472682af1e320a645e288c885331d442e380b707c221dc384854b07b6064c39884af076e0c5c15580bb07863d142ca84ed16f60f9c1f482991e1a0db423cc70108f2212440c80b889db152c1b7811f0a661ff440988410be2075c52642ab93ee102c69188c312120dbc0c2c11f0cca14cc5d98700817702dc1f088770e620f6c3a8854b032612bc1db80bb1eee0c5c2e38b7b030a23241b7811f0a661ff43ff8813108221643808cf50cca1b1448785f31296075c4764185862e2dec1db8be70e120e7c6db8d230d361a6426181851a263ce40868c1b1a31061618b84bd030e061425980911542088c155842d085e19d405684ff1ea1130e0878fb0897b00440098ad681770edc18b8be71b6e1c245e3871f09a2004448080131c5e2bb405d8ad6895f1c244c8893b0ec20b1418b8f770e522f9c5344489950222dc1bf88ac80fb25340fb8655128e01f47638b0a817302e42f844798b8e21043fe8f730b8e21043fe8e730a5639d442488190ef613c4496446b91fa192c4cb419383260dbc08f85c70a961d4429988050ffa1ffc3ea884110b20d44380863d19e9064e2a5875103260db453342db929a27dc18b8b7a85ab0edc18b8b7b0815064e39883430a56002c05b83e10325) (ReplayFast.packedGroup 6 0x1a3442385071642061c2d187b30a42042c2ff89b31022354c2bb8617189102ce0598e89126502ce48e84c5115e16241ac891906de0aac48f886b1266058c3a7872d0b36188434682890eba212c42488470cc615ec27781d700861de440c87b30da21b640a98a210165162607486510a4e245c28484e685bf07dc351863683f7327c49981fb0db61b842c48935098a22bc23b83590e9e18844208847145e1ecc16f891b1d121cb43468629161e19b436ac50708ee002c6a9855f0ba621fc361ca5b137519b61ac891906de19344958ded023e2fac27542df898a22bc3a7862110821dec1ac891907c2180c4958c3f0c9907ee2c489350a0e117c22684c5115e0aac16f893302c61bbc311872d1d1207ea16fc6e7136607ee0fd891a853b0c6477741fb8e9e0d6448c83e10c0624ac1b7891f0c4221044248a2f0fae1dec3f7834f1c4a1cd439b8115053a0b7c2df85930a8a05cc2328395161a12040fd80510f3918861ac891906de387a301c35912320dbc5be8a2f1082198c3a78b3c8b13141c22f84c5115e1c342c4851d0c0619b437780db0c4119b6283861717ea245a301c35912321b8432786f30cb224aa2c4c45f06b2246426288af102a16242af892b0c061b8432786599b1a23d449989171a462472301c3591232131445788150abe24ac08f870d0a0e17542c982ab0c0620440718d950cb207dc53687d28c07185c3018d948cb30d6448c820907b624743ad87448b131c34283845f06b2131423b85770bb61bcc2c98f3b0072162407186219022180e18c8916898b131449945e9889a11fc23388a90de2193c304864b04c21bda273cc1b067d131649784c512560d6448c86030b3617a402384e71269182634686290c46289c3684603922e0f2448e44e78eb22472262c425020e245a155c4770a8e153c2ad8555125622bc28286030c1224cc57184251a6e041c15584d909ce133426287090e5e18440f883d8855734dc282816308b6095c14485d301960aaa304c5550b5224ca301c555126617a63ae891c803f169c2ce87968033006400f82728bcf0bdc13a459b82c61caa2c5c66906e232722bfc3c9192d07be0b185ce819b07c42b88b33086e10f41fb83f5131e03340f78dff0c2115ce62b843489cb2cbc65c889e89c3227c18e8431138e0ba427244df96f624ca260c5050df62fb42c543599266245c48e892906e60f2426b89d106b224ba19bc5050ac20cda254c4c1097e121220ec31f17b510562938fb10c4627b2203c75d198110163ac83b7172d0df62af8d3686ef084c3e3435b8a0a142436f831506ea2edc19e810716fe2f2a151c2a30a510d661118cd086ab185c24d433788de19b451f81cb0bc50a566018650852703e408584a885131a4c780427d8b422c6a041c56d09bd01fe041807f06a909ee3ad8be9087506fe37686df0a1214147b28362836f0f3455441798cb2119c0df8f5282bf187427086ee82b3157c1dd41578b1e164a095c6990d26004205fcded0a5902962b681930b52300c294407186ee0c54741406782f205d44a7406380c6000c49d812f00060c545118a911321018e4c9800380c601c413d81570006019c10e8289017e1b7c0af8dd313ed019e001806304f6055c0af8127004e300c22485250529018e052833700ce018c20a886480c702940338aab17ae000c0db837d045e00c4016840506b604ac0978409015a0a4c0318359164a180c13e857280cf0cdc00181b706fa2a440338159045600c4202811502561024149823d129210a44a0433780060df40ff8ae9081209e61fa8c7082b3101c2b68067083a06dc5488003096a20dc2bf830f04f218ec19b8c7d157605622bfc06706fa0a4c11e841d036e2a4441b88090852045420281071071101e033841d036e2a445558bd706fa101c6bb811508122ba41498809106e14c611e842880cf06dc54881b5083a2aac5eb837d0ade019c6bb8ab908122ba2052c0a50ce214c42b78e8f1299101e1be84068a63029433889f688b3179c304427d836a00d401889f70ade17a42b4890d0926131c28140a5800606dc13e84150afe000c0db80a510c9105622c894684fb000c13e841d0b361054298882107ee1bd47588838882b166c20e81b7007235fc20a80030c42029441b4621883a187c2b68e8f0a6220e2052c21d0149187e63f81b68b3706dc001857f845e02922b4c1f10ada05c220ac003139210742988809045e1052298c003043a105220ec12701ea101220ac0a5036d101e55a8cde880b0df455a8bd702cd09ee001837d04f601ac4c7835e86bb122c4a94355853627ba141c06d128d09fe038857102dd0566745882080070a0c0ac837d000614c421d8251131e0d647038295020a041c07a883880070564141800306aa0df4204830f082a04ac483835f0dba0a0413f8d7702ce0a5428e81070ecd0a5653f8946850701f44fa4159836e0d540ac829504aa2f5c20381b505060d742028a04880f0df40978cff093110161be87590e7a280a1aec28302b20a5412a835b17ae09441aa8407080a049c1ae8809020a27221aec159052a09541ad835517ae0a0c203840506ba049c0db852b036a0944460859b104204144fe440586fa10142b4816e880f0a0c0db8159052a09541ad8251047a0d541be8429022a101476a8952850706dc14a823d080e0a0c08a841d0853))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c07381a5021a0a1e3a68949190a195c356870117ca33d20d2c4ad095616d429386510dbe1b941a3842f083e2ddc0df80999292321404c893681cf0a0c5f08451095a12ac2da864901ce14a429386510dd21b7c3728509068e291c0f0841f09aa06940c78b0f073e344424642838b6a2bb42cd872f0dca26ac073c10d129900d64c88035132200bc00f828313ee26441e789c9053226441e780e7128e3ca411b828681e327cc023896081cf1d644fe875d01ce1a94356861303ee21d407889f281cf1d343ae89090332211c3d986650602039c36941998cca1c044a383811db5039e0b183cf0d1a1cb42d289090ff61d644fe875d01e227cc07389611362138c0cc897881e3011c4b080e781ce251a017c01f005e26444d4888f079e03c41ac89090cd227dc0b183d50e9a1d643ae89fd0aaa13bc180870110822124423877b0fde20643d98d290db21aa435886ad0d1a1a4439685951c423aec07e84a5180a1f9c16643d582c6166c3fd8187156d0d664c883cf0533251c1bf8c4e82fb0de427083eb063a05f20c3c7051bdd03c64c88035806a24241e7836d06e2251c4b088c301fe325a01ac36913220f3c6278946805f00bc01a83cf05322f842da80f1030e254c09888b100062bdc103c937008e2522078c477079e0a641b485b503ba03c459085270ca214a4372850516ee291c2bb8c63081d077608681010303339445840f188ee0f3c14c8be106d216d40788b7712a623dc672836d116224dc57b81e7081e1ea40d081631e1207dc30c858e81e311dc1e7829906d216d437086e70dda291c30180f111ee33941b688b1126e105420740f1811e081c7944035805e0da42da8477127604341ea8b77185e3ca43288e7b006900be4f385b508ee06441ac802f17c2060457b810103ba103c0b187fb011e3ec44a98f090f5225240788507008e332449b440f88ee2bdc6f6810103ce16d46268be11d3a2c8429386510dd21b7c3728b7b068e291c4a987a912921a040238475126e187c33b4181805e2f841ac85b5003e1d542aa840f02c6291c346808f12a63c2427786630e0221044238a2f0f661b646a986d1060207dc35288f70e3a192c49b89d9013225245428c49047a26cc7128938811f058c52385b518d21fec08684c30136023c64f862f030228e418c88ba881f2f843108a130eaa16d44a68e49021a23242078701109621044b28047023619643468a8f12fa243a32cc8470f6621243f784ef1aa61b4436c86b106020c0c4858c110a0a356423f46218b6a061c4a643378a4e0cdc2944187830e17fa302c6fb0839026e2da8fb118d22c84293809b00261122301c5b5099a13544d58529189a0cda267c47f0fde212438044638b6a166c3978f9515d90ca6384816312fd00be017893a82cb1fec6348c28805f16d4086802f0a4e194436f86e518ee265a017c10d0b6a11dc30180351e5228e44ba8319063622ec0178c9502ca069a01ac0350652291c266862f08c50ca601a85b50dca1c2465881630e0e0ca426781971ed9180e3018a39045a265a301c10d1f5e16d437386ed062e0c6c52389ab1176130c01781a7034a06ec7bc818e86b316d414c835918d2265a2ffc10d0a4e19442848bb714710d661ac85658aca24ea2d1c4f30db1159652b8a470b6a04342b286a11852130c2838d31065234642b68181192a3ebc41f4565899a13542948605034d0d660b18996853316d40c8875d03d6101c2cd82990dca1c143838e2f0b6a1cbc5b789ab09aa183407c8b7503450cde2828576853b09a41bf8a6b06760c6c70b428993b60d4203ec07d1119007e00f892883a715942eb8b6d0e2a257a08dc1d307d2046a059c3e1072231bc538401f923a0d6448c8917053a248c00f8933079202cc2ca85b50b42234c14485c5166222bc49a85a3066d17161b781d70ee9168e2828381020e158c6788ebc8167245c14e8923126624741e48eb70165007e14e8923122e247400f89330b1b0f243ae85a90e0a1caa00fc01f0165155e51783508787013c449429d86b224642ab8935053a15ac2b08337808e24aa14ec29d0aae245c2c68933126a0d6448c8047125614142c488af0ab20dbc3a783c30e02210419b85a31ee223d22d1c91d0792376c1bf89d110210cde28289cd1a620cda2c6c917123a24cc1e484df8eba345214ec917123a15bc26f86ed0b120a722abc9170aae24ca2c4c457021e14920e3c58d038e17822abc91d166201142d08289851224ba262c0a707f23f043c987468787195432b892f06b2246422a8869051206bc2d08047011624aa19bc64d066d06e6282855f0a4506be2b5896e80bf017c783411b823606bc2e581b8878316545e941fb8d0e14b20e7c1d30b89061e0868faf06fe2e8c2ab8c0281db212c3bc8151029e21045178cb7169e0d440ef80ed039d02ce49783591232131445781fb0166246c0c3893507c2180c495850506fa149c48b875106b224641b789330c42212c3bc80e9021a043c07d88d31022293c18c891d1a4623d20c3c9171266011448e40b383f602cc49a81870dd214242838917183618dc144893285571d5c60041878a4e061c495891706b2246426288af062e03ec08788110cb2200a0c3c5270e1e1bcc0a98917062e2f2a0a9c61706461bba059c1fb126602cc46984c5115e11dc0b1874f078618841e08af31e16) (ReplayFast.packedGroup 6 0xc741f58b2f02fa3b845e38433037600440c5416988821f8c22741338abe28fa07cc3bd0265029605285f48173170c39940a58afa17ca04dc55f182900ce1d58d9105363112017c02f0172026c2da87230066029204dc02f02c6026a05cc02f08aa02e437485090c6e306c49d40b9805e128c22a81630cae026c2d48a690eaa11c46e588fd04260f8c12385250a8e15bc49d83d3194e3d8c565409b8e4e00d4019c3d3127500be34d87250d261a640078c2911b6141c0b6802f08aa022c33a81af01722c844c98a1d0cae1d5445b80e9023e0dbc65d402f92761c9434986991852141c019852102da00bc074898b0d36003c390868d02c60ea416283bd020e03ec087832f116e20fc1b786170c6a1bbc04d864d198603e204dc8b706de262c1a189930aee047c04d899d00161d3c436846a8137193c2ea8d651ebe08f45888bef05da1d1a019c7250d261a64614850702da00bc4c5868d02c60ea428e80330c52188c04d893b058a2ec41998107065e22dc377836f01f21bcc4c98d8d1aca23f411e8d5481f30d0c4ce86d516aa20f204dc5071276262c33183a9058a2ec41dd8107065e1aec45b8a2d133a0dbc3a78b551c8d00be34986991852141c34d800f02c6149c40a845f0c52188c04d802f02d20f6407c864d18921b3c7c440f9932637b402380f90c9e26720b4c8df0e2e31243278168805f262c331855f1bda24ec2b688b706de157c4c9811f058a03e4327899d0e9e2b0c51a802e81f31bbc6d28494813720542a385070a4e11344c586630136157c2b68993116e047c23386610fd6210423f802f0d8e02ce6e786408137198c3aa84ef127620542a385070a4e11341d482c501360cf437783690e02210442487d70ef61fbc059847f133a119c07c416d87c618bc29340a582c6236c12b872714d2185405286370c6224ec116832d001a0bac6248169933a011c4c940a582c61c9c53486150b42262c12b85550a36145428f80a502d20bac4ce804713263124196893a82d3084c22f834302c624ec162822d04460cc419688fd096a26dc74c88fd131605a445b8d8d14ee264c1f086f3133905a647e82471316059408a81291ac6264a0b2c16b1bf205b2052c1630e4e147c28d844d14d2185433c859504ae18cc49d82c5076a1d5405240f98de6264a052c3691316155432a8701108e1ecc42487ef108228bc43d84ef0b8a1dd424288b7091207340e881d900960e0c6538b4f02d21dcc00686d7022a20c456186b2806b003c46d899712761c8438c87230e9a0ea416283bd006a03a4199810701f6043c7bd832f116e20fc5808617197a1954226851d08aa14644c58f1f0ab602944ab848f0dea1bec4ce899308ce1d840068aaf02f209443f5804b17de0a2c23f82e1062603245b984e9013a12dc22c40a58e9a0dbc59e884b0ef22d544ce8a830de63dfa04dc319063622ea01ac74d130e21ec00f803504d21994653809b12ae0c5407385230a4e151c226845508be262c05286dd0c2e189c0fb844b136e0cf40688b050af60da445b87011676016c424881d042e08543f7867f185a2792052c98b04d2039c18a874d091e1bbc00686f5160218e43b08213014a1efc45b40e7862a1ba436f85050a12141c60d86330c6e327c22a845f096a37b4006825d03f62fba04dc0350cca1d341a1836d01361ba437685050a12141c60d86371326327c22a845f096a262c6f6854f0e02212c42488470fde1ecc5aa899d150613bc2f4409b86da0d0c332874d0a46151c38088411092211c51787ef0f66026c541856d0abe0f8445b82091325026e29384551316117c22685230a8e1d343b084ef1a5211fc352846501ce264c23381f70c9e14b46d28d94806b1d3447e882d045a13b44ab84fd157e262c01c8035133a2a0c04d852301ce15dc5468353067a0c6431e40e78a4e1bcc2128f3b136e327c18c831b0969026e2aa865711fa14145f9899306d21224380811f14da212201ac6570e9a1cc41f08761187e217c42c881d005e148c4ba8af1076a1424224836907c900be2a3856d0e020dbc45b400f93ce00d4017800f13160cac231810d1281003e01a85b5001e026c52b859b10f21cba04dc0350136137c4cb876309be16d40d781648137039c49d80e7001e00d407c809a84b71b9438287071812149a04dc94d08aa026c08585b50116367c50e8c6917c224dc12d88b1190a04c4143425b82c6186430981f710e2353c77585ce83bb08741aa40f9806a039c2da834301f2022c04c40f9929a039e01a85b5021a023c5cd80e717c203e45098047140106fe46781a5808e231207cce4912c9039e01a808f132d003e01a85b51ade3eb4228800f1326039c0df81a512ae011c64285ff071603e20dfc4ad0ec615920d2c93b1ec21d82073c5b514ae1cbc37289ab021a24ea007c4511f5a35bc2da84df01ce0da407c800f15da06fc0c7cde51161003e2da836901f212b40d2800f013103e6086865116ed003e1b48be1095616d40df8a4709aa003c20f83f5034e068c07c818e837f0da437386e50db6149c62e829304a20772007c4ad095606fc149831f001d06fe29381bf034d003e141800f12ce11cc12d81a30866063c7da819c84b7271c218825b05e90a0e5b982b5056e10cc793800f1ec906961b487091e560264597889f063a0fac48840e79f5a35bc26f8a1d08a2)) (q (ReplayFast.packedGroup 6 0x25c0df8357133625441c081f102d60c3608389fa84f7029c1fd819d04f5083e04b81bf00be266c0f8874f14321d3410740a980be1d3c3a681bf012e0c0400f80a9133628640f8820f92a20e0418640a9803e2a7c10780a91339083e1e6840707fd02a649d83d314aa1cac2cf8ee680bf06fc04b82470cbe0db420a805f04ea0c04107801f090e122449d89911316266c4cb83d30e2239b42b68b9280bf10540df8097027e091c32f836d091a11f4420884714621ecc32380a90dae11ec02f8781180d11f620a81bf012e04fc123865f06da1c045218a31106602a436986d7097e11f423f448d837e0c0400f848d1336265c34d8163094a0bac4c844a5805e2642246c301003e122624483cd078a2542244c097037e07c417b846307b610e4219875d07022542107c01f140628044c9820f02c61d7468644878cbe0db42a78a4314c21c0223fc4f70f02017a054c305015111ce2398947078a102a239c57108aa06bc31b8f7d05b63c0a238c6e91a5e2a1a0dfc755037d0ffe0d48946837f0ffc0df445993222b844ce44038806007a16dc381020e2e3c60d8524837f118c1ed845101de152c2aa8547012e091c32f836d0f7a20cc1a8811508d60b6c0df899313e6272c4a483c908b10b6e1b6894d132e0b6c0a3887719da284a0dfc26908e2251c4a08505162a0ef404584551be62a1c2d085b10c6e03d461a8213173a06fc138447188e226441e4840a88e3141458a81071be6262c1c0816488d728444a88a0313a627ec08385051be5118e228836d167111660838b9288a3197c3e887ad148502c650189d3011627ea00dc01b04ea1db40588770886317442f9442f82ce10cc02585e6881f0c0413843bd8d1a1a6c0df86d281df10bc07740bb878e2e2c05d8213190d0cae1de8317165a2e5c3948bc717ce38ba0a3c7030eb20f240228381086e10d45eb81e30fe61312077c65f06da2e42051c5630a0a1bcc5298df30071025e32f836d01de028c04b8559085e2e42051c2470cbe0db42078642812f03bc051855b012e051c1438991128e0aae3ae81a8850f058c2a385a9065628b41438455035e0d1c5028b9f0dda1d5c1558a7a865716a404580390a2628dc271898b12e60cac360414781de028c2ad8097048e197c1b68a0313a627ec22a81af0116169c65a8147104a290a0a3c6150faa1f0c1a8814704ea09cc18082131c86007a051c2470cbe0db40518a03085e1c0420f86c5148614142af85d7104a2a743ea8bc281470db432f80ef082a025c051841f085f0ffc420441f8e02251c3a681a8814716a4051841f08aa06bc2b58a1b01162e7c3768287140a1d5c53e428789c6264c143897a883f197c1b680391396144c4ea874f14c9028e0b1824706da09a423b8c93014600341808213003e1b340178ee4882b197c3de8a311485025e07782470cbe0db404b85590eaa298a04bc24706da28444cb875d1d5627dc2d4840f140214142af837d129a0f2404b8bf4881f20943ea8e0481df22c445b840f1199034e18c8e1480330064069879501dd103e1ac83c90332101476d88c9064f0d642aa88bd0a8e1b7c56f8a1b064e115478c871f04462fda202c65f06da0f2446188c9064e1d343ac8701119e3dc442043ff94623aaa1ecc755165506fe180801e83330ffc0cc85b1118506660cc88c907aa22cc1e483d906b238cc3498615166206fc36788c30a0a1bbc18c884d046e27a21ffc19907920f6439688c90d2637220ccc3d511660f241ec835909560ffc0228b290e5a233c3a688c90d3606fc2858405116a0c5c41789a702a6348c2e78625124222b43568e8509860db47558a61033110161ac83d5116606fc46784050116230a202c3d511660f84285872d0d1a12ac1ac88bd0cc613bc42981f70b9e33ac18c884d0986230a1ffc5a11185016627780c1060a016436c43e5915a0f241bf8ddb13a23c647748a6a87b3058c46443d59186232445b8f8307aa22c47c2857e87ab0dcc45843bb8d9a007a1d9c9250e590e761db80f886b30e7445888b707920d64464439d8eba22da1aec3030b450d662cd81870b3e16b471942338466007a1aac2370c262d121a3c56b14350cce56a801e86631ebc00f432f8a0a142423c8ded11020d52193c59b030e3932189c3b716061c241f88759080a0e745ec8f770dc226942d084bc81cb15ac2d48dde81b3039406c852685eb0ce41f1833a85d716a439642e98d5a1d4c518877b0e66196c35684ef09ea171c2e5879080b311b460887e500b212a43ef42e181b60c9a088c0db02210b362838a1a8443088400f42b7802600240088446845308a400f42b18eaa30ac36842998ab2154c4a489470ab625044a885a901162532149c5a91a6e1bcc2eb8757147e121c3034287876e137a065c703180216a456681fb0a0217540654283823e29b20fdcc6304ad076617b830108720ecc00f41bb87920e040f8875d086d05f65d582b105d212e20b6c269154a05b20bcc3cd003d05b64e88ef507fe20a20a5c36f1156052c46a409b8a0a026a09ac37915d60d7207cc89d06f22bac001831d0bd60fac37e870901f2227c597817d026a06ec0b68d11095a12dc3498c690c2a16e40bc84710f52254a0ddc37907d61bf407c894c82f30de41f5831d0e122cbc2f5817d0df62f8c5f6858f031505b6366830b045206dc2698a9306f2) (ReplayFast.packedGroup 6 0x3cfc39540a38082091c4208a3106da28bc1a881151c4a24ec4c8810707a6028c2b78b93132d028e4c8803913163eac4c9856308b1006e420884b0f8621240498041003202ec32f8247146206fc1b68a2f16720f7c1ed834310e60d445a78819003e051449d8991003e1c0c08a805f0d4a091c32f836d020e0c041388cbf0426265c051802f13260cfc2a581210dc22fc400d414580321c0c020865f048e210451881bf01260db45178b3907b60d0c4398351169e212440c884b0f86017c35281470eb21d1c7e085bf1292152c090840f07be085c10a876d00360bfc1ee40bb86da197c1238a31145e0d4408a8951133627ec1c08107012e007c05d82131422028c1da8a030ade3eac4e940bb848e103a04bc381078a31ec388806d952e213a00cc0410cbe091c420836d145e389442587c30f4e286403688f3048e28bc71289fd16722bec09f8a31037e0d4408a83db068621cc5a7895307022dec1e485e5020e2a5c3768319003e10bc1a08c03039a084c293827103fa165417f8019032901b6123836d108228bc7128b3915f6010432f83db10961f0c05d89528083024c123836d108228bc7128041119e15641a8811f0cbe28c459c83df068621cc5a788491032212c3e185830f1a203c0368431028a09d4241847710f901b6123858309de21f2020c0411186025c02088b711562f844664041812e197c12388411462024c1b68a2f16720f6c1a1887306a238945a788491032212c3e1838d00be1a94134855903661d1c2df816f028a09d43648301008217bc00f87030b2a33147e08ac500d905be3e1816e8367091c1b68841145e0d4408f865f1462045459c83db00be1a940d985bf03b21bcc3a586e50a8a119432241d993261d6450141b3812615641b68247108228bc04b865f14622ce41ed834310e60d445a788491032212c3e1838d036601040b741bf88861912020c99b0ab2017c123865f06da0d0c0e6814504ea09cc10982f704d20c04364801f0bde165422988f107960e8c020810d1b1233bc45d41b3848e09a41a187590716236c0b7814504ea09cc653821307ae3ca449d416f848e160c6a1887c812f024c1b68841145e2ce41ef834310e6091c1a88b4f1092206442587c31462017c32f816f116e261c04b416f86da197c0498841145e2ce41ef834310e6091c1a88b4f1092206442587c31462017c0b788cd137a025a0b7c16f01260db44208a2f16720f6c12383511092206402f86a50e061d647e08747143a16fc0d9811f03ae25242f88595008906ce50e826906863e0c202872b07121e4c0e0843682df0db432f8093108228bc59c83df068621cc12383511c4a2d3c424881910961f0c518805f119e270404bc55903ae091c3538583144221f44a784ef0149024e1b68841145e2ce41ef83db048e0d44712884b0f86017c352865f012e05bc0498a190eba2a7c4a980f3879233040d4409386da0d4471280cb0e8e175c07985d50bae0db41a1887306a22d3c1ac87031c6e047c4d6894907922cc45948b970bfa341c21c869705ee024c00f416f87b622dc57d899b023e032c3818b6d132503ce7ab88cc812f0db44208a2f16720f6c1238e25012e2bec50c81bb12a5025e1b68841145e2ce41ed805f0d4a091c71280cb0e8e0d4408a85d5012d032e541875b1335025e04b899113361c0c3ab820e812f07c43ad83ff0ada2c244a8870303f62532036c8ab023e23a202fc24706da06fc079845102de017c7128a831431017e07981bf019617ec02f806d012e06cc4bc829113ed06ce08381b8819703cc3a6841508c6114404b81bf00be159c295813f048e197c1b683431d5628c4420870106a221cc08a81b30a7a00e423b855d100e27c4065416f81e6025c0df805f0ace091c32f836d0bae1d5c5a8816e81e706fc02f80f30bae025c2b382470cbe0db40b786e516da11445da416f8de62a7429d811508ca2fe2079c06d037e03cc0b78997133625b41628b2d030e2d6a0b7c0f315f6118a079c451012e01b41c081bf03e2017c2b382470cbe0db4231841507b610ec17b827500962f0c0b7406d88a224ec0368097037e07c402f856706da03cc0ec874f12a507662eb860b002a131c5da86f316da2f7c7a740f380da025c0df81f100be159c23183db01e6254c2eb8b6d0c160054385870d098e30d2079c06d073224e423183db082a025c0df81f1048e197c1b68f7103b22104065c47d04e901b60df875d12a1017e036805f0e9a1d3c0798a9f037e025c23d838106ae11fc2d48257129a254c63182cd019511fe04b806d08f60e044a3447b80be1d343a780f3153e06fc23d406d80be1d343a780f3153e06fc04b806d03e211ee4c8820f998202a6017899680db083c02f874d0e9e03cc54f80a9037e025c123865f06da0d0c20a8275009601b44ce847b02de15b44c8447b827a029c0e485d90e8e2b2412b899080db02a432f824706da105413a804b041e03cc02f874d012e09a41a1806d02de04f40e4843b086e0f340ce406d80be1d340df80970ada01b41ab420f8cbe0db405481bf012e091c107841504ea012c1ab827b03e224ea1abc1bf0d96025a13dc16f01ae05c2107c0f3037e025c54c8193170903ce054805f0e9e06fc04b82470cbe0db41348343133628640f8820f12a20e0413d835708f6045409e80f302e2012c5b2835088f7))) (q (q (ReplayFast.packedGroup 6 0x235c0c288e9011623842aa8d5309d90356473805911e2058c05088db076e1cb434c88e50a0e1a3415382bb11e6101c0b68a4d108e1ecc180866507b21b6435684ef0a02173c47089b30cea00c47d84059854e23c4473816d149a212c3e186930ba21a1c02c88e108aa34042518dcb11a2195c109830104e212e42e540598ba20a5c47388db11e2058c34984830cf20a9c0b68a4d109220643f7884b0f8621043bd87d7145e237443185550b22198c02c88d911aa0f24598842d18d223cc46b85951d7631cc356814b14e22b0c7128395047e0c0421f85c301aa1dac646812480b3198c47388f102c60a9c33c86930b22236c241855502da293442387b3109220643f788dd10c60edc15d8c6911e6165475d86b10d5a1dd407e88e9035a170c27688d100b213da2e8c8f102c61a4c30a8679054e1a2c35285d10b2223822e8c61511e2058c349868b0d4a239c68084a311a2017c2e5c8d7085a23522c8c8e711b6120c0b68a4d108e1ecc424881910821dec46e88630cc6155427786d10dae1a4418182fb0b221d6447980b9180a238c6a181ab0e711646394855d99322352241c75d04ad10b646d8373079215fc550855c854f23c446d88e7003e05e4153842d09062352153c8f1041e239c0b188db0776362c30a823502f20a9c41484d311a915f64be833e897308f4123850103ee184c25c456586322f6a16dc4550ade041c56382da8abb239c07d8f2c8a7b258c292851d8a12306a0b6c8db11ce23540b688d106e20db445588d7020e15fc478416d91aa239c1b4816d193223c2289c3c9080d0a4e289855f052600e2100c5070401146e27785550909143611b89048a03186428088d68a17141469045018c9e1934479818511d113de6088c1d13c513b6326870909da08bc10e8829064a14342e744ed8c9607dc32689f9157e1134349887108ca11bc47084ef1be903760fb816309ae325c24780dd1835052e0c288e90c9a1d3c468814b11da29340fb864b0e75138e398875e89c303ac62f44038442100a26fc10f046a1bac1e844d3863603ec1e8411982321336075814c898f15fc4b5417b82f61e843c444c5894a244a1f6c3ed0c6912fe2228634897b1cac5cb81870b3e30a2255c233041e18da254c755003111ce32884730a4d0806372820108f601a423c4473881e11cc19f44a592d2129446644a7820e3c62151c2a30a4512965018d8d13a511ce0fd847888731c1421c40cb899a1344290401f8196007a04bc097003d0c4e239801e85770aec189417d857605f2246cf03003d122615d8f78806b0aec01a400f8576003a16fc2bb05bd06de0db801e811f0aec04744879dbe007a241c88b003d08d611a801e8093012400f419d8576067223fca0d003d11f6503801e88f7282c00f406980d2007a235c591003d118e15d88be88b30aec3a444539886007a228cc33003d0fbe15d83ee887320ac00f442f857637aa0cbc2bb032d05160a2801e882b2e8400f440f95b6007a202c4a7003d0f7e507801e87bb39c400f43d79ca6007a1e9ce55003d0f465b4801e844f089c00f42a7854e007a1e6c989003d0f2e559801e878b352400f43b9959e007a1d1cd0f003d0e66577801e87132b6400f43578576329a1a8c9a3003d0c9e15d8baa86230aec5b9430b95ba007a183ca95003d021e043801e85e70c1c00f409185760242169c2bb0d450b4634b801e859f1a5400f42cd85761a82044c089003d0a96152801e856b0f5c00f42998616007a11dc2bb047508e615d823885230aec188428785760ad2139c69d003d08c634f801e844b0b4400f421f85a6007a107c69b003d08061dc801e83fb087c00f41fb8462007a0ecc225003d074e1e8801e837f0f1400f41b387d61fb457383b10ae5065602a8cae81cb16a419f8523135608b411580e482e708b41da416f8ace182a0a4c2f30a5d051e0b9887e828b18743d1412187ba1e3c3b840cb82c6392a05dc385014e078c5e740b78ac6141469b8a3d0a86111203ec07d0bd902c6338889681470b3c00f4041888a1492017c6ad00bd0066020899b0082264405180410cbe0db400c87010a8e02c42d48193016e041c4ba8997005e39ba05bc041127502c6020893b0cbe0db400c87010aaa028c0208547020e265c4c5802f1725028e02088b70cbe0db400c8701012601042ac86670aa6265c4cd805f0d5a0a1c4fe8757035101061b6865f00321c0402080930146232450889f70ab2199c1e484df139d028e32f836d0e02024c05188c3119a0f24193819881470db432f870100be156433385530d5a028c4fd89d3140602c450c81af0b4e032c65a870b03a5028e3ae828707fd024e14c88b08083151c02f804103e2028c05b801b012502de4a68a1113ee041c05b40a3814625341e48a10814707c402f82470cbe0db40498381079227ec0838b090ad20ed408a804b0426398a049c951128e1d740b185a903f6182c2ea8af88083151c35285550a9611ac02083c9128e25344a0894902c6022c22a84710a0a16c42d087251be62c5461a863701ea1a2c10084b4808311ac020894d13ee28044e78a9716f2141418c8589104d010600d89471282252404586ad0b42254c6318b0280370e040a48a9715420b6c22f844480330064020809306da21045178b3907b6212c3e180bb0e06006c05181470eb20f344a3882b172e) (ReplayFast.packedGroup 6 0x6860d0804483a7074c02242b5856a01120f0c1e10089021e043804481130224022410b82160112084c109008907a60f4804483cf079c02245b58b6a01121e7c3cf00890f1e1e3804481ef03dc02240ff81fe01122d9c5b3008916de2db80448307060c022417f82fe01122ffc7310ec11046398841080171cc400545e38e62178a2fdc7310d7d01263a580488beb1d0402445ef8e8a01222f6c743009117ae3a380488bb3176402445e98eb601222f3c653009117762ee80488bcb1adc02443fb87f601221fcc3f90091176e2ed80488bbf177c02445d78cd601221f8c3f100910fde1fb80488bab1cfc0244401880201222e9c7590091174632780488b9f1c3402445cb8e1601222e1c6f3009116b637a804889ef1c3c024436b8ac229220efc4f703bd09be1b58a0884db09b413745ab8e9e3b3201ec03d0ce50fbe1db83ee8b4b153c55742a7800a0a9a25ec16309790f6633283d887e7000c1f940c98192361a021c5590085166e5ca8d1880c3058c030451b8cc6146a06ec3c901b903361bd80cc89cf1bb427345758dc215d226dc55b09b5164e1b88c388b2309ec44c45738e2628ca272c74f190106ce1b981b280d30c8c034435583ee0d52213c42709c9157653f89908817102c4c845578c2a3412146c379051915260878ece8a7311e45d842cf8c2a0b3a150c59f0541080618b820088fb0ec47e143bb82c60eea13cc37b04f110360878dfa86b71b941ad43e3837e11f21cdc6fb17d902d62ad80b485df0da437382f50db61b9437183e3020e03ec08788b7107e14841288b53081a057c10882ef0736391414383cd132d14861b78956881b1b6c371825116a60e6c206450f914226aa05fc1f7059202fa280c11f0aad13d63708a81067913b636f8d38823b11c408e406380c628542958dec854f03d415344d988f21e2a24fc5d50091121e2ce8cb4858716c424342c186e60c54758857306c50a863ae8707165102163c487c50cfa0b04042849f05410b0616182c10d220212137c21304de357c19f44c78bae0122163c38509420b1c5d1821b1532209a163c10713ed08c63738b8881970f241a040338b5227da007c997079200cc007804480ff142c50040338eba19941b6889b136a131c3728703153e1c1438383290c7e38bc1f084bb093a1a34118830118d61aa4019870113ee151c065403387c2210442587d70f9601fc0198217058d131e20389f6872308ac5d1417b85ba05ec1c844b98a0e15b42ce852289331b9c19f41a7834e01121b3cd5100910c767248044860f0ec45f342cf859e08d2130c2610d150ae6083856d07020ed2094c12902c90a76501804712d105c62d280448147141c383848e80570c7479a402583f60f2414e802500560c1c14c82b90145018612b86990d260d9a014c619000600a45eb81ed04be214437586ed092a2c5433b4029820a0dec030817110a200a45c640b5816a274a149c5d30d86164a05ac499027e28b466a85050ab2151c2d484d90372150c2908163016a257437d8ba70c0a26dc58b81118ba6143a05ac55919aa04fc5168547093216a426c80b502c614142a181b902222c5c06b89bb0ba604ac241898a8223058c2d481b9027e185c5a581110526012401789031bb6262a05accd5001e02d224cc54719aa04fc51685050ab205644e7448b86f2126221fcc15108105662d38a5c8223056428281b90a86044462441bd81f6043c41b416f8ba605ba0aac3e1041104ee0de8155037204ea216c76304ad0e5617b8d6a86cf16a42b68f9886631b5c27789d280cb0e14032817102ce14e46ad410d821a0112197c303129d0aee0b18e94856323f41e48912854f049c0b2427b8a0a346a12cc047121507ae44885ad0b3e32c47cf8728835b01ac13d8dae830b240c63f890a82db274c63f8a028203040402240498092254a0a5c16306610496118849c823b11541b380f50a12345a07eca150c9609640fb8619114a2c7c19740f98b56011205ac2b502c616d4198408f8a9202d2024ca19133a012450983c907022a5c76c404981f21d342458915119e19941b8899d0eba156438088470f66212440c87ef10961f0c1e48a1313fa01240478301008a1fe40eb8a2101fa275402d877509de34a428d85970db219ec0b440fd919e122c48a8a1300920c0407c874d0cca0dc44ce875d0ab21c0442587c308aa03f438f8d690946372c1098223046e09c4410824701f6131a07eca1308aa26741e48049011e011446780f90e9a122c48a866506e21d742ac8701109220640eb8a2110961f0c18087f9108e1ecc3bc81631382229c634872d1e26022c34c83bd0db228142618ce109ea046450f8b2101d203ec5a48821023a07e435540f9933a284c0b183c91652061c6b489fc81ab07ac0224059919a2df4501404591da23c402c88db0e9e1d5447985af008a235202cc8f10aba0162050c44d108e1ecc42487ef1882182202cc0d511b223c4473805901420a9c0b1816d149a211c3d988410ef6207446d88dd10c6101c2cd872d0eb21a3434c88f311ca31cc640857b01fa03e4180866513ad03f632b86ad0cfe0ac207cc8d111ce0164478816301421cb434c88e50a0e236c2cd875911e6035446c814b114a235a06ac8f111ce016405082a702c605b452688470f6621243f788db076e0aec203872d11e61a3406a88d101f2)) (q (ReplayFast.packedGroup 6 0xc6c4b2824501de099c487821b084e27da133c66506da1c02122c31b0632209c37685590aaa27dc4648d2f139d05365088997029a1564102c9f7039f2dec464414d80861d544cb8a11079227dc5bd88c901de2744213821b121e19944dc40ef932e0da41bf848d0e01010e4fb8043108e1ecc424881910961f0c3bc88410ef628c43aa899714220f240e789d1084e086c487866501de23245bd81071cb629cc37586ed06320c5c4b2823b180625fc69785250032270a077c99714220f244e884270436243c18082130ab2075c1b8859304e208f407789650afe03a4018814d104e04541af40ef86e21d540eb855904c20c044da8cbf048603bc0758892839f010c42387b31092206442587c30ef22104518899706d20e041b9837f11922594487855903ae17143328301009e32fc0778117099903be2ac875503ae17c42df89cf1442099c4da889b0eda1da43f280ef039e287c3b88a0108d2091410240ef8b7e26d444d89e50d1e0f6435586a70b921362021c84b0f861de44cb8a11079226d444d85950b32165c4fb84e906d20e041b9837f11922594487855903ae1994180804f197e096c02180e901d62a3c19f89e509121bb433c8f92808715640eb804f0eaa26d444d84db1876053468f8043139e045408b8a010d5603bc285425b932e0dfc487837312ca0e044648a1104260cd42c989cf04b62e6c5948a01008e174a274c9f70b2a212c3e1877910821dec3aa899714220f244da89d1084e084c10d890f0cca0c0427488c90ab2075c1b8826104e2065411e84f306322a6c074814d022a250c4b2835f86be26041ed8d3b07ed13ce1e489d10476300c0188651153513a65bd810706320a52062c0c51cb1138628589ce89b3081450044c589ee17ac2f685c3038d0a2602a82888977160c182823f19c51236332890e85830fdc2d682c085e710d421b82f317d1109e4e883410672043c18c882683e707cc4aa43eb87d636b40d984370db6109a238c30f0c4508ae08780ca8347035407b860d16ea068a10dc22b0436209a1dfca1119320cea189c7290e562e5c16881711c5d09e62838c3484d72544135874f0d5a1cd442d87ad0cae25344a3816312761904241846718c606bc4a0426b84d6152c3a885c715ea291442c8941103a12ec1df88b084d7197c4a6831304d622c41b8895108e21d447408af484d72544189894d0cbe14ac0da8471008e1d442e3893715ea291442e885b10b225043f887ad0f66207438083691276251c299856f08aa04543568f4d047a09ac13c8aad0dae13a4713447182c6197c356874f0e6a251c42d87b3077a10b6241893a862725342a380930a96153c4a0893b128e1d3c356865f06260c0463589510d1a1d742164313928e115423881af06260884246823509b220e225dc94d11ee02c44a344978b9617ba242c3f70b5a17b222bc51508be2e9c4db444f8eaa075c41d434b8ea2152c1b881d7092e1c0216fc6eb18aa0302130c04f168e1c02060c31b186100f608f8115137a0d2c123803d0fca280c285846d0182274a0dcc5d90811068626385ee8337042c22b865081db0c94191883881b3016c3aa851b0f56199a061c5d10bce172c130852c80f707dc226866900b6156c13482130c5a164c4ef89ff0f8100de1e380d501f2043406981a10372213c6f684c5063603642e881f7067e18b44ef400792a2066c0878017000e0014508805b08ee0d0c1b8813f0a8e09a44de80ed0cce1d343aa855f1406131408f81f705be18dc5b385a70a1e132401b84e700f6030c1d880af0c1a260c2df8533100a1de43ea84e107f903b618089510336043c00b8007000a284402d866106e226f4451884b10921f0c13787ef197e09d40758765048e1f840fb82df0c6e12ec287844f0a0a139c242851b14060ec4279811f01da260a0cdc2371421063633d809d0c320dec4a88315020e325c1e38a111cd607dc093819b0b1e063233dc851062a2542148c5ed0876175c148467387ee17a421d466d8b4a280a335c5ad0df605b2330c66313a6195c3328913142227ec33a822d12a1196e5528f308cb305fc42746538632086c19f464f981a12420e4c51f1bb104de00882b7098e170c29d85450ace17ac0e48c2907ee04da323c4c70b8617d2099c4c70b8604ca183c31707e20c1a322c315175918fe2e885ec8c7b157c32686888c7316742b681070012004c00884490081189e02f8c788c4b244c02f8968876b15b408383b48c470fec1fc80ac8c43148445b448f83ee123a304c5ad07ee17ba2dbc54d1c2222ca2a6c36d06de22b2281c8f706da24da0e5c5610395125e681854c832f0ce454d81970062044a248c50b0b6e0812212c38503ce10f21dfc7510cae04c4380436b8a0a157c2e184c706d626ea1d2c10108490bb624f81488307100430482ed073d01be24b849100de140a034c3bf054a01a40c183a48c3f03a42a8c55117511876340842e8c1313dc2008048839714142858205139a072c303cd310bc5180e35285bf0be915062a085b78396178a278c5b709e116ee35285ea85670acc2f385f50a5a131c6f641498bea05242f744f182e230a2157c75309e106460c882ae83eb06440fa45b9832216e20cfc1910b75044e0c8811281230644048408d832202320c5c191031506360c8818c831306440c44045833e01120d1c1a30089) (ReplayFast.packedGroup 6 0x3d1418b82c5067e03942848e7a852328bc0aa809b1325096e1bf825a84ff0dfc1e4875d03e6376c0f88a970942251413f880884570dfc6ed83c912c2274475f822b10890a3e0cc86fb11650a26602894f0e6e17cc6bd83db039a0f3c2194267833a10ea12dc9d30792376c4e88809021e0e42021c75d0702096c02181ba84b71d741e481f1070206ec21e819d05ca1042022c875008a322417885fa84ab0ec41e482b10032260a0ffc2690792376c1f284a113a2129c23c81ff088a2e8c02385250ac639da124c46f13bd09162d8801282d7151c2a5816b025e252211dc7df138908c608685b308ba11ca113c5c30b9e176c2f7422586fe244a0ffc1ff199a2de210fc0f5020a20e2036c3e3070206fc228806c84370fdc5a94141822a05045c142198b020522102c3db0492188a0f5ca2903d5080608a811f0a16280a0ffc90900062582002c005020a24fa0f4c67f103e3e020f0c3c706fe07a418784090c46078421b41e9878e10d421e81e90c4503fe1e380fe83fb2a5c1c080cb0672040c18c84b283d716d439541d98b8628a42e9830f0812188c0ec41e783ce0e142e983cf086e11c421241e5863211120ecc5df0bdd022659086511f2e149a043c4ef1a86180c3684075843e089404380890b9a01d20e7c6531b460cfa026c04d1b6d06e62f48609037219ca0d6c5e903e6188c0d641c78bae18fa0d6ca290bd210dc0d685eb0bfa1caa0d0c5c3034104ee2af85a7027506b621b843503ca1fca0d3c3850359068e15882c0833717442e585e70bd9065e2e785cb1969013e0df85e903e20e04027418b8abe13020c1c5e9076213dc18b85ef0dde0e842ec849f0a12062a0bfc3b109ee3bb20bdc5d10c460a42092c1070ada172c092828e8277131c1b5813b0c1505762f385f4829b03ec41f40ff81fe2a041a04143862e351a09ccdc7027104962d386388227323c0f540d586b22332042c5e70d1501fe2e885cb056501561fb85e906f2000c2d681e517d2095455a836104620c8430484c70271013e21e843707f60d42026c1c70305003e007894c808b1a0c3408874807f057449340338b3e07c40b74025893e1822007c99714220f2401282a10eba003c512849d14a1003e4cb8a11004a0a840078e2f0b1a27da007c033001e243c4cb8a11004a1d741e48ddb172e1b9428789f6806728444cb80250eba0a841e48439024a38ba007c03f12ca28444cb80250eba0f24019800f0e562cb4397870506520b341d58b6f09aa03540d181a680672844012803280871c2459683ef1b0500fe5088997062a08144cb8a11079200943ae8373005a0b043a784d704260fac18a8269027e0b2c4e78d15032e16bc662402d88d618ac17940259422265c0128755007e243c332802d12ca15fc1b984d701d203fc0868db90666084c0ff88c91db607e418083710e02210442588470ef61de43e187b3187609c40a68619132a3d744bf83f709ca31cc127402d804a00b408689f6805b009401f890f039e212c3e1899714220f24016831906160efc19f830113ee00940218a10805b009401f890f039e212c3e188410ef61f5c517836d0cca1d544cb8a11079226d444d802d07022324022882701a20c6c19f82130476013c5a78cb7009a1e243ed83af00aa0f8476e817a80ab265c50883c90ba628a4189404d80aa013425d404f932e28441e4897f065205fc189841b079501164cb83811192009401f890f039e212c3e187cb10820db43328a110792226c00b8045071a0c5c100833f055a046c10981fb0602065465f80850f121f6c1d64045932e0e04012803f121e073c420875514220f244bf8045067e126402785b513ed013e37086eb00320db439585d31e2229d40cd8676808b009401f890f039e212c3e18a1103f60c044fb80438b6a096a016c025007e243c3aa899714220f240658a9b1cae084c18d882703f6009c0168301008623243df89cf13ee16d40cd404383ce069c0b3804502e22d3201fc99714220f241bf8ddb1b720e4454d831b104d00960218a11132e07640fe81fb104e00944b2821b0afd00960218113119215645088025007e1d5448783710e02212c3e18841145e07640fe81fb104e034410981d704c226d444d804f00fe080408d8143097619ba100ca11065225fc4cb85d307e20caa03fc04303b207f40fd8827022623243aa8a11004a00fc4fb80fb009e25fc1008559121e0dc4380884b0ef221240eb84db1a3e01fc4e78a01005e15845cd85c3175d07660218a11004a00fc4878755022623240eb8559132e26d444d84d712ca073c42587790f8627dc0ec804f12fe11ec20a8826809f226c4da875500862844012803f022623244fb890f039e212c3bc855906da075c02788490fde1f0c4208a2f003232dc5a7807f01d6050c0a884bb022a047c6088a01183a13820a1c143051101fe4fb836d03ae156426d8b491a3e273c08a807e83b30db402781f9061603a41e18b4905fa090c08b821904e1044e4cb8a1107920e0454b83e30666209a012c99714220f241bf82c707ae07641d182990772109c18d8113044e0b44012421b81f627da0e7c7551422265c13389f70ab209140e7414d860219943aa899714220f240a685d314520b043948b9712ca12247178019060e25fa0a6c75511361ab4077c2e90dad010e4cb8a1107921d54021814d062a)))) (q (q (q (ReplayFast.packedGroup 6 0x3a1e9c82d001d0f36568800e879712c400743c5936e003a1e1ccbd001d0efe5fd800e87731e0c00743af9e4a003a1d6ce93001d0e8e580800e87232e4c007438d9d22003a1b5cc0f001d0d7e6e5800e86a30f740074339962a003a19acc9f001d0cc62c8800e8117022c007432b9792003a189c3cd001d0b965b3800e85b327a400742cf9542003a154cde3001d0a962cd800e853f32840074277978a003a139cd23001d09be634800e847f318c0074237999e003a118cbf7001d08be5b5800e845b2c7c00742238d26003a10ec635001d0806314800e83cb087400741d5845e003a0e4c237001d071e111800e832f1a6400741838c5e003a0aec45f001d04ee318800e825318cc00740d18c6e003a067c617001d02fe30a800e815708b4007409788aa003a041c671001d01e61b982b1194600ae00782b113a23a4a012c5e90b9e0092003c5070055000600388cd0002266a029c00f03ee18dc0618c9e8003003c4a8807f13a601ec489810712d207dc04b83810602020c2e88001024a15b403c82b88003003c180866906da228c2aa84ef0eaa1c0442588470f861ecc65f8d290db21a34347854901820cf4109822304ee0b6442780530d6603440004083801e0e0403d891300fe274c334836d020e02ac2b682b90ad2020c00d8213009604541d882770552260a055c00f0e9e01ec489807f13a619a41b681070aaa13bc02387011406211c28285630c9a2f24292862d0d7901fe007810711d501ee007810703ee192c58f8383045a0d4c31a81e5067901e611b8223003611e419686ee806f158c0944023801e0e040838a990036034c1a08563046e20da010c00f020e07dc3258b1f045a0d4c4ad84be800f266c007895112d204fc0fb8023004200dc48981c90ba20c0405582c90bd2274c0038237044601ec060884f08f2055c03c80fb054a32d2003c00f0bd217440fb80070dce1bb4060845f021e18dc328815d0a49001e007896903ee17440c1813f006e244c16489d300b602d42f4836f02ae001c074810f01f6213c03c8cb50276280c08f87cd047a02fa03cc00f0ba207dc2e5807f0bce066c624823d0bea0f6c50185bf19f9001e00781f70ba2055c16489d30bd204fc01b8913067e0cf421084130846066c65a8c9f16ce169c31b85290a4e132400386e50c1a01e40e385d9019d055e2e7849f0b3a141c0ab40ab801e19942e8836f03ee15643aa87011096212442387c30fde1ecc05586131a4e0d5416f8479032e1bbc27b89828393003c09f80371226072416489d312fa003c09f803703920b244e980b512261994010896906de0754074874f05961c0410b826f1095075600782c9016a04fc01b89130cca25a41b7874f0e022104172831707620cfa0e4c91312d20dbc3a88047140619340e489d30cd2199c4258849108e1f0c3f787b3015507260ea800e806f003c0fb864b163e08b41bf8635018219d460f845b067a0fb4129851903922fd2010c00f12d204fc0fb83c7021a0ccc0698913004217441898983032e03e4164803d1e1e00da0cbc00f0cca0dbc2ac87550e0221044258849108e28bc3bc87c30fde1ecc67380ab06aa08044278e1301a20ff2055c00f060207dc4e9833100b630743528c8b04e90086007833312260f1c0868969004203e416489d30afa00f60078e1901810086007810d06de15643a8804714060cac4e9866900b6199c420884b109228bc3e187ef182600f419f8021067500f618b80c11306005c5618e25169e00f43ce4023801e25444b481f7046606fc163867509a6244c4e980230ba201640558231021e114c42780c10dde0f340cb4231801e134c20783d1109e0b3c26f8e1904e6121a055c66506de1d541188b471679016600784d3021a103c1e8884f059e02ac70c4023801e2544119867513a6016c33284d312d20dbc09f874f167a21044258849055a1de43e187ef00b208c4172838d07a6187c011423186de03642e28a4f089a1654074847280b3003c1b7866513a61d3c59e884b0f862104156877b0fae28bc02d895109a6228c09f810d04620f4c20783e11586389465b8059109e3b746698117047e005c25d829e817f02fc10885d7050d0a962d3852682bb17dc0ae842e83ab184c69388608047003c09f82f3059202d40748fb9195a08cc08784531ac20cd400780b51f7232b40fb897b139620dc60882a500b607e410881d5090208f4011858a866b003c09f852b0abe18f46088159088e0cd42ce81c908050cd61be8335089a335c4b94313801e0c5c27b833f0a3a1bba118c00f021a0f441e984d301a625c41678e1904620c4a17ec46d18221f9c0ed880d0861090e12182fd1e0d060e1f88182866b003c0fb855f1e3a3122199c00f021a0f1c5e2432b801e124420b808a854f000c1bd8563133204bc15389811a650ca62b1821f1c6a20e204bc09712a109b6649858b062e09b2115c22b11f10c4e20b87a483f707ec084833e861f2c1441f42a38a72043c1514307860a168a179c37106da22ca016c1bf08fe0dcc1e280fb005a1d74705424d81ea049c04140579f72075402b824c85cb01644b442d192ea1bfc69b42cd92ae0a444b642c7837e0f5c1bf865a85672ee404dc5410a7501664c18a2f119a0dbc1f0809b00b107fe1e48381027e07fc762424d8f121dc43b487b9049a38da072c5a912da) (ReplayFast.packedGroup 6 0x4447b847b06023d1a008c1630ba207dc207822d0102079423c883903de321407680db07de05f400880a1164208fa008c16303ee3824042801083f307dc1f583e503f20d5423480ab08f2277c0f7831b079907e61f2842f012e08fc2838b2103de00c410180ed05c106f62e9801e831b083c21783df031607dc0a7818f051a1d54380884910321fbc42587c30ef208d449b894111ee0b4c277805b183a113466c824305fa0d44295855108f215dc6a0414f841e08d418584388103103c0fb818c80a3000404085a902aa015c02881c7039211e40a6840505490146000808102aa015c4ab80010102055402b862105ae0a4c0de8359016a01440c5838b1d0a1d3c1bb405782c6144a028c36f052602d40fb8269081e0f74116874f0696262c3318b3d1082212c5178779132621ec14880e5023e3c5c074810d029a0f9c0a781f900a2015a0aac2d7052606f41ac818f126e0554149c5a9085e06bc2b584150473088c7cc41bd8b52058c1be80bd066a088c1378727090600d20aac74f016a25043318701108228bc4a48155032b058c49c893b076e101a05ec5070abe0a4a040c001060a02040ca80bd116e06943268198817b02f410982d708fa07240e3821302c6011c0de82390596242a11cc21302c607dc32686cf05960eb20dec1f71012272c18d8c48832b00041828081017a084c16b819508fa22ca0cac8b1008e058c0fb8195189225220cac459040608e460180310ca216542da85c5128102f60fb83eb082a072c05e81c7032a011c1c680fb084106560de8330817b072c1034081860a0a343a8800105ae07dc1f2818b010222cc45b854d008e1c0446288470c9a1ecc0cc847a81030c141f2800103160a343a882d703ee11fc04088f912ba199c421811681030f940c5875102c607dc2a680470e0221044258849108e28bc3eb877b0f861fbc3d9808109de00ec08b890b017a19342828c490d9e20bc22888fb10360eac08785b508d5045e27780d90602113422b40bd82c607dc485864d0a0a1b3c417845111f6206c1f082dd0536005c3db408183ee221448189cb19ce1934282882f12e60f84561879f1dba334c08b8195017a02044f5447f860a0f94000818b051a1d4416b81f7031e1c0442387b308f511f647c82cb12b911ee0c582d3128223dc226830109de115e61380d0860b0a3400083050156063c22b80ab126e1d4402381e5015607dc207822d02c62a2c41c89490c9a3124192893914ea21045e844578396115a0d2c1a51165115e0558206860b00041ee840f03ee04a41f2828d060a0f7420781f70252088c19a85a1045a058c1a585ff0e561016054895686970f241bf8ddb13a21112182c751031e24dc4a080470cc613bc4a487010c9a028216bc34b0466063c107842f07be058c16b85a906b2095c2418405016a062c22b42d7869608cc0c782131162083c21783df0ea224dc47b8941008e199c420884b1092046c3e187ef0b16164c16b830510150d2e0fb820f046a0344185818f025219542178163069616a41ac82570906101405a84578e9a0dde38082cd10810d2e0fb820f01a20f7c107842f089a07dc11a82d30617083c0b18c8f08b61cb4222851f06150b4e47b88b101b22502146c547143a26fc28289cd04f5097e327808a831b100c050821c82a71c4c0a9418b8cca1c6a09cc45108890006000899a808b043c0a640018002254418a861906e601141fb8eb106c6097409c8417024e213a09cc31506e60e64022861907ee3ac412e82d313a6097c1468079060219841b188cd05921d343aa819b004a2fa465a83350ce622842d3819d12c6062c09c4045851a01e418e831506e60e6430c866106021d3c02289d30592063446642c986e202d402d86b90ccd011633081f705b6025c21783eb059211a41aa88cd008a213c23c8a0301f6149c2ca834a831b2de41d8818c86cb016c1b8866906e60c543a881d70cce212c3bc87c302a2293c08a80e906ca0ddc4b142d3885e0d5423c84710a1e172c169400f88ae003a239c61b001d0b7e16f800e88e3123c00743b5876a003a15cc2b9001d05660ac800e80c30184007446d8c0a003a235ce19001d018e031800e88d3349c00740a18142003a22fc47d001d034e069800e88bb137c007445b89a6003a07ec0fd001d047608e800e81bb03740074455897a003a229c53d001d0aee15d800e84f709ec00742db85b6003a228c565001d10e6255800e82e705cc00742298452003a21bcd01001d0f461e8800e8037006c00743bd877a003a1c4c389001d083e107800e846708cc00743df87be003a00fc01f001d08d611a800e844308840074347868e003a1ddc3bb001d052e0a5800e87330e6400744359be6003a1aac355001d04ae095800e883b1074007415382a6003a219c4e7001d07760ee800e836f06dc00741ef83de003a217c4a3001d061e0c3800e81cf039c00742d585aa003a213c4c3001d058e0b1800e8817102c00741af835e003a212c49b001d108e27e800e86a70d4c007442195ca003a20dc557001d02c6058800e85930b2400744179a6a003a20ac649001d0a36146800e88231434007440f8c96003a201cabf001d07de0fb800e87fb1ad400743ef957a003a1f6c6f9001d0fae309800e87cb19d400743a7874e003a1f1cbef001d0f764fc800e87b3152400743d79836)) (q (ReplayFast.packedGroup 6 0x58c0158619006e003c2da85b1000e0dec15380290dda0c7c1908839020a0ce40048547007e0d7c0138167022a0212014c041000e00841538ded06f6004400081630c3200dc2da88510a2207bc0f680290a2e059408a816b010900de0108007006e0c7c1908099107100de003800100421864015804102c600dc6f6807b00a60dec0f780b700fe1c9c20c83611c1a097408a84790052151c042c949127a21bc4a088ef0ffa1ffc4098859055d01fe0b180e680a704041e7805280f7058c031808480a709bc05b83350ca100de00381f70ac60b44624402b8c32058c00385070b4233240f78321013212ca010c02b004200040038037015a01fc03d8ded017629a4003807b017617440618335020e058c29380890a120f5c0cb80528187001c083816303ee141c2d08ceb03de114423584b2817707dc11180c2816f058c396826f032e3c5204cc10508d50106003811d017500de01585d10002058c00381f70ac6141419c8037020e1b3c2288040806f001c000811703ee00ac2e88099016e158c282833902c63124010808101c6064409685b113c2088c2f3868b0272030c1068387088e03d401b413983ee103c1fe817c825b34dc1378334822f16d41d240e386460c9441f40998a0a158c2d085db01c60e9451e809910fd02de003811d016d00ae01080810002001c01585a90ada0ebc05681070a7212e4069803500c1042e03180fd806a0baa056c0211275026629f812d031100ae010800102c617fc0158063080a1ca2031c197044630a2015c4051a49008600080070132174c010856d03e2008e03180608043000404c85d30ba2001c0118021015a01fc08383c916f60e0418c8ded06820aec01540bb8102000400380970ade0fac1f28415083609f423140ad8132008c01085030002174c2e8808102c607dc4a481f9128223dc3aa854b031637b427783010e02211c3d986d90d1a1c9c70480c30fed02462e982d5076e360c692823e804300042e985d10102058c00381f700420474207822d00fa079c6f683ef092a024423a84ff05e22c4c2f38623015a27842ee85ee816f07dc1f5824907c9008e00385630a0a0ce4000852b004602642e985d10102058c0fc8755128215542778663016e140c47b87010602212442388190f661b64694868d0d4a1c9c1e085f4816f174c0b1840f03ce0fbc04884ff1626188c113819b186902660008163000e02642d4856d05261d7402b848303e20184305861102de088c13e85bf17fa37b4100809f034e17ec28184eb047a065449b874f0f9d026600080070132081c08383c916f60e0418d80230682011c1c64099800e158c12f80b70002062c04c80070a56158c28280230a061d4449b8939128230542aa8fb680470f2401140b78002103c0038021040e158c32680bb044608fc2d08d3104fa02dc0c18a5904a617ec1738160817719340038563081e00840fb840307fa04ec601821f178202ec30340998002058c00382d5076e101c04c82068137096447c4099800e07dc2b1864d0a0a038c19c809a810300040408001013207dc0a7893a81db16d415a814a81330264000409b800e07dc2b1864d1512026a04cc01f0e9a0eec2d081f7029e06f41078163090608d421783df000e24dc4a080990a06062c2aa85630c9a141404d8701151210fc43b40e38a0e15cc0a983390965028e2aa898a80c7127c2ce860a805707dc24a8cf308e90046003811d00c5001e00880070002038c0b1861903ee2a0c0158257062a028c073c19704463c52071c011000e00041ea81f701ce038c0cb822301d9038e008800700020f5407180e78ab202040b180fd01ba174c47b8ce5090a1d5418086650d4a1c0442387b31a520ef42178940800326f40004007800e24f40738007002203744c340e7937a001a050c1630b6a0f3c3964007802200041ea808103ee001c05081970446039c076cc29014624ea073c0e706e21a340b180fd0526062c1a180dd080e06544a083a90e9e0c0402d8667059621044258847042a1f5c3bd87c30f660b740d88f07060e093a050c16301b610b2003c011000218641ea808102c607dc2ac80a1032e088c0738371000e0c540518f14800f1a343a8886f047e0c04332857b000e1c0449c8841108e1dec3d98c8118e6275a073c223032e058c07e81f711ee028c63c40a1802202040b180fd085e0284071c93b01b7058c07e80e708e102861ea81f701ba23dc4a082d3089a0b2c10980d0810b17fc393408183ee053c0b1808106260c7c12e8221028a09e4664408183ee083c11a814f0c3211e441c832103dd01460ae810b066d004602889bd002201444de808102aa015c4c3408180a222e44ac836f137a11042218751051a011c4d681cb133e198c27784ce80a3014400080118022058c5418cc10ba207dc0158057080900ae0b18a8304ae330411f849f02ae17bc43f8397038a038c49d8189079d004600885d11162066445b40118eaa063414685d103ee07e400880810316036c380808501420e2c109802b06021efc4c540db86de1484179822a8143062c3aa88470f66021447e81171315021642387b3109220640b185d3079228940f58187172e349434681d7010e2c72040c16303ee103c11680ab08060f7411183350a0e33ac09c40118ba207e43aa818d051a07dc0c7894109de198c38088470f66) (ReplayFast.packedGroup 6 0x22cc370802f04e622b203ccedb005a0f2403c836906de16dc041827304ee0aa466640798002195c3a8870110821dec08d4073801e00ac01683c90206012c03983730afe01e416784a701330dc4045c301011101ce00085b70d5a01cc04d8301034a022600086570d5a1d440eb85590e02210442588470ef21ecc64d80ee80e7025c282808b04f615842c480c301f60d7c0e384b48097083c0a7845b08ba11ca015c02d0792012c4618001005a0f2402586570d5a3b6c3a8802b06e615fc0718237059e0024084837106021f7458c8841108e0ba4760402b805a0f24025802b01b9012e04b85b5021a02dc293400f928e22c4000802d00e603dc04b85d302c6012c295800f07ee121430485bf01120da40c084370c7614bc21d809f014e07d2044c0010d4a15643aa865702c61c0422788470b2a1ecc393819704460ef45648089014e316c55a88f6801f00040258559005a01cc07b87550cae063c380884110961de42958097126e026468f843701d22c843fb800e80970004016807301ee1d5432b85d302c6042c30485bf129200042ac86570116012c2ca8181089d042e2ac81d7031e1c044248949020b1414045827b0b8615846a640f78ba600a207ac2e906021b5a039c073128d03760008909005e2582039c02d00e6037401880010ea6195c50e81810e022104424884710321ecc00087530d5a21bc458894911ee0ba42e383bd0be6075c0504031812e058c282808b04f61bec2b085a10b620acc03882b70dde0d7c0188d4e81bb01cc06040c3800216c42d0862718b1030606e800080e700b40258073026222c2039c001143a195c3a986ad0e0221043bd8cf5129101be2d08070809710dc0418097011615842d085b1056e01ba016c0f513f60004061802d0bd225444668097035e15ac07b8103036a280c48980730aa60dc42d38cb5017e172c08280e9021e03ec28b80c1109e1bbc0e385ad01a225a43428681048e047c1f182650f9a0fe4025810a805b27ec0008951119a030c04b856b0206244c35686570e9e0dc4312802d08a60c0408780fb109e071c1e1868d0da620cc41a8a4b146220742df87010aa6190450184651c79015602a83790371046e00086ad12c2017c06d890908be25e2085c5eb0bf2124a082c0bf012e10d41c88d5d0dda14241eb80d1067a1a0420985ec80e717a4081856b035e025c1a38b9f074e0a8c37486ed0dca14241eb810f0786041403984f9002501ce24980730c21041600086850d02084424285ed07f20992081c37f01f103de2b5850502b206bc2f48133098e170c38a82b70c46125a061c0c301eb254416d89fa81d71d5412a40c38002030c07a8951114626f44668a03143a075c081891306e2197c0828373062a0e6407b85ad07ee0d841b1823d112a04540bf89830eaa0c043808b491096212440e80eb0f86206433f8271143e28844f540f780020dc432f81d70ea21c044208849103203da082c913140625a43aa8001048e0dc432f87010a022102081c95106fe03e44fd4101862e0ec427b83f1073e0e8419384c481f302ac0ee80f10dba1b8c3758bcb067903de00088a30b8e0ba42f940f58186254407b891313f6000404b8505011609ec07a810f01f625a442781c7078613440cf802f0b0a170c22840f781060b7c4fd8561077d03d604b8505011609ec2b0858901f611cc3228585033e22842688411078503c6055842481cf0e6c77883f507ee13742f140dd91ee00bc49b40c38186254406e89fa81c70f1c1b98ca300120eb2015c3c7005503762b580f9021a0e9a06dcdb3000100ae04180ab005608bc375821c8083010437580cf03f6112a061c9fb12a2000404b810d078e02dc293827b06660c744b48913053a362c2e580bb0952260a05dc3c701a60c5c1f8833f0742072432c40b78a1210ca056c6dd00e10276000893711ee006449c4099800224dc45888f71292091c28040718dc61bac05f8f14801f077404b84230a4e075423c4009863603dc19d40079cba01c409383d68003001c004800f000203744c840279932058c0138ca8810b0c541b983c706760b3c7614007800e0004007800913220004155408182c6065c652407b8eba0edc6c18f770b3e08fa029c75d02c616bc1e7872a803f1d7400f403787022a5c1678f05006d010618d80f707a100fe40482cb109900ae1e3802a800f00044c880070002002400785d3035100de1a081c9109d00ae1bf822f04ee0b3c18d82a9088900a60b183cf172e058c1e781870e5605c461a40078002001c4c84027830e13c2003c00f000e0da400483c9004e0b3c2db8011152e00841b68844800f003c00483c9000e000420540218702072408180ca800f003c004800112c2009c1e4804700023b6c3a889a9111e03c446189090cca107c420884b1092211c156811b0fde20643d980070d1a065c111820f12020c042bd89d6800f0004484888f02c61cb4003859513922d742e28020804f0f24207837f04e6376c13b80ab06360aa422283dc8043076c0ef401185620b3c54b881b075a3992007c00113f500260008946800f19340fb83eb08de277c1f64001810200040b18007004200ac007800900c21d74085400f800200ac30c831500fe036a004c021001224ec000802b002202040b1800706f60a9c2e986090bc2070404e817a801324ec02080210002))) (q (q (ReplayFast.packedGroup 6 0x8a00ec003003a000400280250b5a17a4007895102c6020411f805500e2120c00683b8803b000449b800512a2058c00789410cae063c06a8003002617a401c89470266120c4a4823f08ce047c24f8535100a20043ea87ad16fa19041ed85ba8027000401c8a2d026600a2001c0050006004c000874f0d5a197c134800f007225044a880c102c61d741bd801d10660ef424183fe803b00043a7877b0b4a31d44a485bf0fe9004e00080030cbe09a4002800f0302035405a86ad0e9e003438088470f66007418086d30d1a25440b1875d09061c9c01d80810b3e02b2001c0050026007c47b80030002254449b807b12720f84135401f8026001400f80010e9e195c356800f0a5628b449e886f12822544019846702c61d7403d883312720ffc0f4848318961a3436986d106ba0bec5ea40338002003c2958a2d128223dc4588bbd023e24dc1bc85a4805302d44614013800a2524009802912a21d74019806107fd00a64a4800512a2251c0b1855f0b52120c28285430a4608fc088898c803f001400ec01f12a1004e0298950800b004c007800507ee16b44a881630ba606f42f784850b7e1a9400e80030002195c3aa8039128223dc2aa84ef06021b5c419806f129235fc1ff401d80020014009895102c6174c24286a50b5a0fdc2f785bf0cae1d5400789bf01ee0f540eb801d03021c042278849108e165440c87b30e4e350c1de8902803b0f540eb81630ba6121435285ad07ee17bc2df81bd001e04d41ce83a90002195c3aa893d10de250449c84ef1a86204c40b87d70f661abc36886d70d221a3c18182bf00ce0e4a002c7550026254403c800104d2004c4a881bd0ba6195c3aa800f10de250449b80290aaa13bc021813f070a01f449c8087128e02341fd8623081202bc03581ed000a024c4a4846701221fac419808f1a961abc00e805d0efa1dfc3c381230241024e0b185c30a0a0ca40f2820b0515023600085d300fa24e41c2800f128213bc2aa8029037a195c3aa808d1292119c0f480910fd6204c419808f1a96113400e80930876073451080a502d1024e0b182f70dae1b64352868d0bda1b7411882850275024600084670ffa28c429a83491eb5023600083850ba6058c00780390b86076411385630a0a17b46be843b047e0ce40ad8bd70e4e0ca42f28244810f000449b801312a2174c00789410052010c03e8939070a15540de86570eaa1c04420881d145e19fc4a3808707b60fec311834d069e1024035823d022a0a2c70381e5043d021e000884910321fbc42087fd001e250427785550ba600a43aa80871292023c6a58467003a17040b48001108e1ecc42488190fde13bc2aa86570eaa12bc51083950db1021e2e981630b8607642f7843b0b7e3a82021c0010aaa24dc0b186570eaa063c4588b3d0b8a075c42488470b2a206414187b30e4e252434685c3010d00ee1dc84cb027500ae00086ad017213bc6a9803b0dae1abc348868f060634ec4a78c050356350a009c947002600ac02140739a3a2c8a037c0950001010e0008751001e26fc009895100863ccc0c08701108e1ecc420816310de250445888f70d5a03643d48073001a0ef422686fb02f20eec09d82c300dd010e000839d06f21d440b1800f007224f44378941116224e432e86ad09de1ea409885050df611b4380884110962124423881d0ef61de440c87b3110e32046398c75130a1b5c1ed85bf0d1a0bdc1cd8545014220e408a81d703aa0b645b18a2102f219fc144402b8002003c01c8d7f0f51004e4a8802b002500b600087530d5a3ccc02f8031120500ae000800f127a21bc4a389371282081c06087510aaa197408b86ad09de00ac0168043102620cc6bd8d530dae1abc348868f060630144a781d11a85010e00086ad0cba1d44518877b110e0d14321403180021ab405c84ef1aa61b5c348868f060608ec69d402d800213bc356865d0aaa1d443808841108e1dec2d587b301720fa41f38d530dae1a44347832e8057000428285630672045c0b1800f0072083c0bc83bb05860a6411482b3036e08c4046851f1219004e4a8818f002600040b1800f126e250445880930ea219743808841108e1dec3d985c501b6354c2ca8939076e3c4a009c0010ea625441e7818f001e26fc32b8701108e1ecc0008163128e25042da83b2801f00040168477001e004c00f875d0ae207c4040802b07920a841c08021037609fc54b80cd030e10f41678449008618ec09b80c90c4500ae0158013801e00b400982db0792102a009c00f005a058c009800306f600c42e981bd07ee182404d8947005a025c2b784dd0122178204dc1e304cd02461bd81630a0a039c2368d328063003c0098947005a00c400086ad0eaa195c1bd89490b8e31d4135885d10b60f6c3f887ad11de038432140138026251a03cc5d302c6027403c83b707e23ddc2c389a50117000425b821880e7000435680f48027003c009807280f308fc6c1809c80e7000401687550162024404e40138002003c05880c0801f00b4007875d002606a4007802b928e004e016875d0102058c0d7856b0b5208e4241400f805a003c01585d30352000401683c90ba6061c0b18b9705822ca40de81031a4a31643aa8c790026006408087a4805700b4007802b00e601e41b983cb062a0e6448488c301070dc4045890880f3000401680790332) (ReplayFast.packedGroup 6 0x8c0d183d30436035c427840d13f5008e000865d00b60dc40a887990f361f5c12087770b1609d410b82bd05f20bfc1c9817702ea28aa00fc001001200142d68003062a0dcc1fb8363022a3ac411e800f0e9a174c46689d30852280c00d8913004227ea00dc0010cae000c002831506e60e640078301059100560028003078e00542e982c0801300040048017003e000400d8005001e00e400480031afe06a200dc0010012005c00d801f98fe004a00dc0010006001418a824b0df604bc20c83f31945005e0028003082e0dcc00789d307922a5c1678808802b000c0428004801300040018005062a0dcc1cc800f137e007c0048023002e31fc01284d7002a084c00d890a804b000400b8009000a000c00788cd0cd60d94489402380020014001800f079605b433581a90043000c00283150916027c1e9845f01560f2c1b983990a0a103407d884f04a2057c14383e2803f00040078003000a0c541b983990012138c13984d70426005400b818518fe006e16588c4802f00240018005062a0dcc1cc800f1206026445e4015800600142bf837307920b3c18a827302c60e641a1828f0df62f2c04189088013000c002831506e60e6400780e3078e002465182cf0426072401f401380060e0450183c900422a5c16788368023000425b82ec800b009400885e90006004c0028269035217a40f880030702003c0928107057215b42b484b9038e072400d80c500ee031c23c832d0876005429285d507890046001801307020044016896880230004002800300260e04012801102c6174c0de83c90042289454b82cf09661d540808019053d0046000800504d2004c00180eb006d00160018013070200441a9845f01560094007801703e217a40278029076a0f2400286e30dce172c2e78dfd196a213c1b582e5003e10ec31184fb1625007e1888281042100160008017001e00e401285e90026000c1c08011015603fc01483c903e20ed40028353003e0fec311813d061a381a00fc00100060e0400880ab076a17a40f8800f0876102418485d90bd617bc564852f09ea08c42568dd8802f004c0018381002202ac07f8025002e007c0b183c916522e5c06581fd020e16e200fc003070200442ae80030702004405580ff06a6041c4ad84f517e60cf442786e7007a0f64045850f033d005e0098003070200442ae8003004a174c01b8419085601b41c0801106a602ac083895b09ea0cf442786e7007a0f64032861d0091004e0128003002625a40b185d307922ca40c38c5912c1004e0128003003e17a4009816301e5004e000800f0026009400f85e9000600e425281330351004e012801f0bd2000c00981630792061c5cb82a1005231e2009c001004a007c011865701aa0dbc00780130bd2000c01c89bd122602ac1bf80310266131c2e1841f108228bc019803b0342052410280bf095a1a0400b846101a100ee00080250b86000c00780390dce1b942e5833d0a8a14bc0538d3c8067000401285c3098e17a4001800f0072191c2f586e70dca0fec19e8d3d0a8900c6000865706de280c233811f1aca08f401983db00621a940594033823e082460b87d28063000c1bf80ab0bd217ac2df85d90a6e1024402828b08761de451d402980060dfc2f48c3d03e6188a011c003001e274c48183c906fe06b200fc001004a000c00789bf004609a4179865f048e1d5400c82550e02211c3d9801f02c6174c0de8a251652061c5cb83010d1a1b642778973163a0c5c1f88bc6803f000400789bf0cbe1d54380884b0f861de400189d3119a260c00f8c93062e13dc05d830100d23b0a011c0030046233445681990dc209ca011c029004a000c01181630ba60f2459485950b8a07ac0f08908804700043aa800f137e195c1b78701109200a427787ef03860a0c40c8841145e2074012800312260894501845f130632dc011867f0062075c0528a210ede10c2018c003078e0024779827680470004001800f00720b1c01183988053000c007890304b62722012c001000600941c086ad005209a402f8625005b0f240108a97059e2112014c02500060e0400880ab00520ed42ae402980060e0400881ff0002000c1c080110156003c0b6832b0ab9009600086ad0006003c3a78657004a29044ae8959116625a40b183c9005209a41b88667001a210442488470ef61fbc40c87b3077a1cb451285950eba1dd401581d7007500a6001822b12d1009600086570e9e000c007802f004a035405a836f0e0221043bd80db005200cc0b183c90eba02041508a25030e31e422f829e8053000c007890308be25ca012c001005e195c3a78003001e011c0128029006600c4139886711fe22b42db8b3d1082211c3bd87b3005900c600086570e9e1ab400186e103320dbc59e8841108e28bc518877b0f662cd477b80308067000401786570e9e000c48988cd08be0dbc59e898310821dec06d4029800200bc02380250006003c0df80290776165401988ad001a171401dc041071100ce00083bb0b2a083c00181bf0466003c1bf8273053201d437085c5033100a60008003037e003c01c8913058e05b4011822e804b0004001800f0072274c48189cb04e6096c011c5790ae9007e00088cd1306075c136401d8002119c0398640800b131c2e185670c16331c5dc85bc80070014001801d03e217a44a889470ada)) (q (ReplayFast.packedGroup 5 0xc54206835b01f611cc37740178002000c010898b0156058c2ac86570eaa1c044248957080a0a0c3968993032e170c282842708a205340e7400f8006003c4cd85b50026043464c8017192a034c18d8294801f000c0078013003e009c4cd401f80060434055860f006a16d40108051039d005600183d306b60114177841c8017000c00f8015116e002c7b188fd06ae266c04489910002000c32b874f0d5a00741de8063106a06bc40e866713150076001816301fa095a005c0031322000400188b7003e004c05586570d5a002c1b4852101f20c541e98c5306b602d44c5804505de0ea4067825108da08444c9829718fe119c00e8641133616fc4128035058a1f6412b8393028e018a005c0010006195c3a788b70026266c01080b50e0200040018013133600844c581631082002c1ba83d306b61694022846d1325002e0018001003e266c3a7884910321fbc420877b108e1ecc4c38657116e004c01080b5131600ac2d4816312ae101416680db05d6039403180450a0e054c05e800a8043000c05580f903ba03c41ba80450dd6101419f401b8006006c009401f8006004c4c88003003700244cd4015802a004c000800311fa00bc4ab83151336264400bcc9902c604342da833f0e5a02dc0c18526802b000c0098991000602ac086899b193216d419f846b039d004e001893a801f03b400781d300b1003e07689508013323c02540059336000e0018005002e06a4002801700121d744fd40058012000c00785e90352002400785e9000a16b4011800306e6005400983d3043603ec427400f8012035400f80210006001418a83730732003c00d816307921d7404082a109ae1ca4167818718f2084c0e4812b007d008e0048003000a0c540b18a25054201fa00dc01b122500860018005079627ea00fc001001203540018005062a0dcc1cc800f00ae0c744e980b50026006c48980ab08be0f4c4c18aa301f611cc427825104220a5c00f8a0308ce3c8c41288230fb21fc41c780df0a69007e00286fb0041006e000874f001e274c001800506e6006c33386fb0cda2102009c0050026000a00bc009000600141b98107057215b41268453038e300a00ac0010012003c01c8133000a16b4001831506e60fdc1b18399002a03ec62d8f65033a19ca00ac001000600141b983150b5a0fdc1b080090bd2258c0e381c904c611e417182f10ce617ac2fe86010a45004e0e4810f12c500260008015000a00241fb80030496004c00b85ad062a0dcc1b181150a623ac200ac009002a00142d68003062a0dcc1fb8363022a3ac411e8399001e26fc00f81b305820ea41e488cd13a6228c4de898303ae) (q (ReplayFast.packedGroup 4 0x4a2004c00b020e001c2b6838302e5001e00180010016004c0838015000e00e44c580091d36105c72e8d7f038e264c41f8c7f06cd002600180010016001c4c584ef002a00340078013000a002447e8301130e1d5432b870110822124423877b0fde20643d9802b0db21a341d1801712ae105c2d6830e802f002c00080030cae001c00787550e02212c3e18013000a002400a88fd0602041c0548019048e25b40a18270800f002c00180050026041c04b856f086a0e446ae8007080900560058003000a004c0838dbb07a61012008c00b0ade0e9a007c0030145002e001800b116e003c7b18521127616b400a8990801f000c4c88003002e003c008899a802f000c009800f0016266c54181128023000c0058a830102058c22a801d080a088c2d680111851003e00189910002000c45b85590cae1d5438088491032212c3bc800b001e075c00b88fd0036266c49d801f0b5a008428281050072262c527805b02820542010c003000224ec18a85ad0ab2195c3aa87011336058c0eb826110922064510884b0ef221ec4c38993143e0464010896d058a1004026402180022074420867f0482279200fc001000623f44ab838b080a006417a831712d9005e000800303ae156432b87550e02212440c899b02c624ec010898b16ba165400b85ad07a6) (ReplayFast.packedGroup 1 0x8003132100060058001000e15b400981070972002400281930b520044276852312ea2bc400683d700fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h60
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3721,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z843 65),(R Z4141 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1592,Z2468⟩,⟨⟨Z263,Z3913,Z263,Z263⟩,Z1003,Z1842,(R u101 Z2729 101)⟩,⟨⟨Z479,Z3986,Z479,Z479⟩,(R u56 Z1195 56),(R Z2060 u120 120),(R u60 (R Z3077 u59 59) 60)⟩,⟨⟨Z632,Z4060,Z632,Z632⟩,Z1432,(R u101 Z2304 101),Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,Z1643,Z2570⟩,⟨⟨(R u71 Z322 71),Z3930,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1049 u5 5),(R u37 Z1879 37),(R Z2802 u120 120)⟩,⟨⟨Z509,Z4004,Z509,Z509⟩,(R u121 Z1277 121),(R Z2164 u122 122),Z3199⟩,⟨⟨Z701,Z4080,Z701,Z701⟩,Z1496,Z2361,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z921,(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z362 71),Z3950,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1097,(R u37 Z1911 37),(R u56 Z2861 56)⟩,⟨⟨Z547,(R Z4022 u26 26),Z547,Z547⟩,(R Z1340 u122 122),Z2220,Z3258⟩,⟨⟨(R u71 Z740 71),Z4101,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1535,Z2383,Z3514⟩⟩,⟨⟨⟨Z178,Z3896,Z178,Z178⟩,Z964,Z1760,Z2657⟩,⟨⟨(R u65 Z427 65),Z3968,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1158 71),(R u101 (R u71 Z1988 71) 101),(R u121 Z2938 121)⟩,⟨⟨Z586,(R Z4041 u42 42),Z586,Z586⟩,Z1389,Z2251,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z787,Z4119,Z787,Z787⟩,Z1566,Z2430,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4148,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1598,Z2483⟩,⟨⟨Z290,Z3918,Z290,Z290⟩,Z1012,Z1846,(R u101 Z2746 101)⟩,⟨⟨Z483,(R Z3990 u42 42),Z483,Z483⟩,Z1213,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨⟨(R Z646 u69 69),(R Z4066 u32 32),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1444 u124 124),(R u101 Z2313 101),Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R u65 Z65 65),(R u65 Z65 65)⟩,Z903,Z1647,Z2579⟩,⟨⟨(R u71 Z331 71),Z3938,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1058,(R u101 Z1890 101),(R u56 Z2808 56)⟩,⟨⟨Z523,(R Z4008 u42 42),Z523,Z523⟩,Z1316,(R Z2169 u122 122),(R Z3206 u122 122)⟩,⟨⟨(R u7 Z710 7),(R Z4085 u42 42),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1500,Z2367,Z3463⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,(R u101 (R u65 Z1703 65) 101),Z2641⟩,⟨⟨(R u71 Z368 71),(R Z3954 u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1109,(R u101 Z1934 101),(R u56 Z2869 56)⟩,⟨⟨Z557,(R Z4026 u26 26),Z557,Z557⟩,Z1349,Z2228,Z3262⟩,⟨⟨(R u71 Z748 71),(R Z4105 u42 42),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1539,Z2389,Z3527⟩⟩,⟨⟨⟨Z183,Z3900,Z183,Z183⟩,Z970,Z1787,(R u60 Z2667 60)⟩,⟨⟨Z440,Z3972,Z440,Z440⟩,(R u71 Z1167 71),Z2011,(R u121 Z2942 121)⟩,⟨⟨Z594,(R Z4048 u62 62),Z594,Z594⟩,Z1394,Z2258,Z3319⟩,⟨⟨Z798,Z4123,Z798,Z798⟩,Z1572,Z2435,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,(R (R Z4156 u50 50) u62 62),Z859,Z859⟩,Z1605,Z2487⟩,⟨⟨(R Z298 u69 69),(R Z3922 u42 42),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1020,Z1865,(R u56 Z2769 56)⟩,⟨⟨Z487,Z3994,Z487,Z487⟩,(R Z1231 u120 120),Z2144,(R u121 Z3149 121)⟩,⟨⟨Z652,(R (R Z4070 u32 32) u42 42),Z652,Z652⟩,(R (R Z1470 u25 25) u61 61),(R u101 Z2322 101),Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,Z907,Z1652,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z339 7),(R Z3942 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1070 u69 69),(R u101 Z1896 101),(R u56 Z2815 56)⟩,⟨⟨Z531,Z4012,Z531,Z531⟩,Z1325,(R (R Z2191 u41 41) u59 59),Z3211⟩,⟨⟨(R u7 Z720 7),Z4089,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1527,Z2372,Z3475⟩⟩,⟨⟨⟨Z156,Z3875,Z156,Z156⟩,Z945,Z1749,Z2645⟩,⟨⟨Z387,Z3960,Z387,Z387⟩,Z1124,(R u101 Z1939 101),(R u56 Z2880 56)⟩,⟨⟨Z571,(R (R Z4032 u26 26) u62 62),Z571,Z571⟩,(R (R Z1365 u25 25) u59 59),Z2232,(R u60 Z3270 60)⟩,⟨⟨Z762,Z4109,Z762,Z762⟩,Z1543,Z2408,Z3577⟩⟩,⟨⟨⟨Z187,(R Z3904 u26 26),Z187,Z187⟩,Z992,Z1813,Z2689⟩,⟨⟨Z467,(R Z3978 u62 62),Z467,Z467⟩,(R u71 Z1174 71),Z2029,(R u121 Z3036 121)⟩,⟨⟨Z598,Z4052,Z598,Z598⟩,(R u60 Z1414 60),Z2267,Z3325⟩,⟨⟨Z803,Z4131,Z803,Z803⟩,Z1583,Z2458,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z889 u26 26) u50 50),(R Z4167 u62 62),(R (R Z889 u26 26) u50 50),(R (R Z889 u26 26) u50 50)⟩,Z1636,(R u121 Z2525 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3926,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1025,Z1869,Z2796⟩,⟨⟨Z497,Z4000,Z497,Z497⟩,(R u121 Z1270 121),Z2152,Z3188⟩,⟨⟨Z685,(R Z4074 u32 32),Z685,Z685⟩,Z1475,Z2344,Z3432⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z911,Z1656,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z343 7),Z3946,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1075 u69 69),(R u101 (R Z1904 u69 69) 101),Z2850⟩,⟨⟨Z541,(R Z4018 u26 26),Z541,Z541⟩,(R Z1336 u122 122),Z2203,(R Z3236 u59 59)⟩,⟨⟨Z728,Z4093,Z728,Z728⟩,Z1531,Z2377,Z3501⟩⟩,⟨⟨⟨Z160,Z3883,Z160,Z160⟩,Z952,Z1754,(R u56 Z2653 56)⟩,⟨⟨(R u65 Z418 65),Z3964,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1962 7) 37),(R u56 Z2885 56)⟩,⟨⟨Z576,Z4036,Z576,Z576⟩,Z1384,(R u60 Z2242 60),Z3294⟩,⟨⟨Z773,(R Z4115 u42 42),Z773,Z773⟩,Z1547,Z2418,Z3596⟩⟩,⟨⟨⟨Z191,Z3908,Z191,Z191⟩,Z997,Z1824,Z2700⟩,⟨⟨Z473,Z3982,Z473,Z473⟩,Z1183,Z2048,(R u121 Z3040 121)⟩,⟨⟨Z609,(R Z4056 u42 42),Z609,Z609⟩,Z1425,(R Z2275 u124 124),Z3339⟩,⟨⟨Z811,(R Z4135 u42 42),Z811,Z811⟩,Z1588,Z2463,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4145 u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1594,Z2478⟩,⟨⟨Z264,Z3914,Z264,Z264⟩,Z1006,Z1843,(R u101 Z2732 101)⟩,⟨⟨Z480,Z3987,Z480,Z480⟩,(R u56 Z1198 56),(R Z2061 u120 120),(R u121 Z3132 121)⟩,⟨⟨Z635,(R Z4063 u62 62),Z635,Z635⟩,Z1434,(R u101 Z2307 101),Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3791,(R u1 Z45 1),(R u1 Z45 1)⟩,Z899,Z1644,Z2573⟩,⟨⟨(R u71 Z327 71),(R Z3935 u62 62),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1051,(R u37 Z1880 37),(R Z2803 u120 120)⟩,⟨⟨Z512,Z4005,Z512,Z512⟩,(R u121 Z1279 121),(R Z2166 u122 122),Z3200⟩,⟨⟨Z702,Z4082,Z702,Z702⟩,Z1497,Z2362,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z922,(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z365 71),(R Z3951 u42 42),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1098,(R u37 Z1913 37),(R u56 Z2862 56)⟩,⟨⟨Z548,(R Z4023 u26 26),Z548,Z548⟩,Z1341,Z2221,Z3259⟩,⟨⟨(R u71 Z742 71),Z4102,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1536,Z2385,Z3515⟩⟩,⟨⟨⟨Z179,Z3897,Z179,Z179⟩,Z966,Z1761,(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R u65 Z430 65),Z3969,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121)⟩,⟨⟨Z588,Z4043,Z588,Z588⟩,Z1390,Z2253,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z790,(R Z4120 u50 50),Z790,Z790⟩,Z1568,Z2432,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z4151 u62 62),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1600,Z2484⟩,⟨⟨Z293,Z3919,Z293,Z293⟩,Z1017,Z1848,Z2748⟩,⟨⟨Z484,Z3991,Z484,Z484⟩,Z1219,(R u121 Z2102 121),(R u121 Z3142 121)⟩,⟨⟨(R Z647 u69 69),(R Z4067 u32 32),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1445 u124 124),(R u101 Z2316 101),Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R u65 Z66 65),(R u65 Z66 65)⟩,Z904,Z1648,Z2580⟩,⟨⟨(R u71 Z332 71),Z3939,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1060,(R u101 Z1891 101),(R u56 Z2810 56)⟩,⟨⟨Z525,Z4009,Z525,Z525⟩,Z1317,Z2170,(R Z3207 u122 122)⟩,⟨⟨(R u7 Z713 7),(R Z4086 u42 42),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1508,Z2368,Z3465⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,Z935,(R u101 (R u65 Z1704 65) 101),Z2642⟩,⟨⟨(R u71 Z369 71),Z3955,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1119,(R u101 Z1936 101),(R u56 Z2871 56)⟩,⟨⟨Z563,(R Z4027 u26 26),Z563,Z563⟩,Z1358,(R u60 Z2229 60),Z3263⟩,⟨⟨(R u71 Z749 71),Z4106,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1540,Z2392,Z3534⟩⟩,⟨⟨⟨Z184,Z3901,Z184,Z184⟩,Z975,Z1788,Z2676⟩,⟨⟨Z441,Z3973,Z441,Z441⟩,(R u71 Z1169 71),(R u56 Z2023 56),(R u121 Z2943 121)⟩,⟨⟨Z595,Z4049,Z595,Z595⟩,Z1402,Z2260,Z3321⟩,⟨⟨Z800,(R Z4128 u62 62),Z800,Z800⟩,Z1580,Z2437,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R Z4157 u50 50),Z864,Z864⟩,Z1633,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z306 7),Z3923,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1021,Z1866,Z2784⟩,⟨⟨Z488,(R Z3997 u62 62),Z488,Z488⟩,(R Z1232 u120 120),Z2145,(R u121 Z3150 121)⟩,⟨⟨Z654,(R Z4071 u32 32),Z654,Z654⟩,(R (R Z1472 u25 25) u61 61),Z2325,Z3397⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,Z908,Z1653,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z340 7),Z3943,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1072 u69 69),(R u101 Z1898 101),Z2832⟩,⟨⟨Z535,(R Z4015 u62 62),Z535,Z535⟩,Z1326,(R (R Z2193 u41 41) u59 59),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u7 Z722 7),Z4090,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1528,Z2373,Z3477⟩⟩,⟨⟨⟨Z157,Z3880,Z157,Z157⟩,Z947,Z1750,Z2646⟩,⟨⟨(R u1 Z389 1),Z3961,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1128,(R u101 Z1940 101),(R u56 Z2881 56)⟩,⟨⟨Z572,(R Z4033 u26 26),Z572,Z572⟩,(R Z1366 u59 59),(R u60 Z2233 60),(R u56 Z3272 56)⟩,⟨⟨Z765,(R Z4112 u62 62),Z765,Z765⟩,Z1544,Z2409,Z3578⟩⟩,⟨⟨⟨Z188,Z3905,Z188,Z188⟩,Z994,Z1814,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z469,Z3979,Z469,Z469⟩,(R u71 Z1175 71),(R u56 Z2030 56),(R u121 Z3037 121)⟩,⟨⟨Z599,Z4053,Z599,Z599⟩,Z1421,(R Z2270 u124 124),Z3328⟩,⟨⟨Z804,(R Z4132 u42 42),Z804,Z804⟩,Z1584,Z2460,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,Z892,Z1639,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z319 71),(R Z3927 u50 50),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1028,Z1870,Z2797⟩,⟨⟨Z499,Z4001,Z499,Z499⟩,(R u121 Z1271 121),Z2154,Z3192⟩,⟨⟨Z687,(R (R Z4077 u32 32) u62 62),Z687,Z687⟩,Z1477,(R (R Z2354 u42 42) u62 62),Z3436⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z913,Z1657,Z2594⟩,⟨⟨(R u7 Z344 7),Z3947,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1076,Z1905,(R Z2853 u120 120)⟩,⟨⟨Z544,(R (R Z4019 u26 26) u32 32),Z544,Z544⟩,(R Z1337 u122 122),Z2217,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z733 71),Z4094,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1532,Z2379,Z3505⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,Z954,Z1755,(R u56 Z2654 56)⟩,⟨⟨(R u65 Z421 65),(R Z3965 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1141 7),(R u37 (R u7 Z1971 7) 37),(R u121 Z2935 121)⟩,⟨⟨Z577,Z4037,Z577,Z577⟩,Z1385,(R u60 Z2243 60),Z3300⟩,⟨⟨Z776,Z4116,Z776,Z776⟩,Z1553,Z2420,Z3599⟩⟩,⟨⟨⟨Z192,(R Z3909 u32 32),Z192,Z192⟩,Z999,Z1825,(R u37 Z2703 37)⟩,⟨⟨Z476,Z3983,Z476,Z476⟩,(R u56 Z1186 56),Z2052,(R u121 Z3041 121)⟩,⟨⟨(R Z621 u5 5),Z4057,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1426,Z2276,Z3341⟩,⟨⟨(R u1 Z823 1),(R (R Z4138 u42 42) u62 62),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1589,Z2464,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z4146,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1595,Z2480⟩,⟨⟨(R Z269 u5 5),Z3915,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1009,Z1844,(R u101 Z2736 101)⟩,⟨⟨Z481,Z3988,Z481,Z481⟩,(R u56 Z1201 56),(R u121 Z2093 121),(R u121 Z3136 121)⟩,⟨⟨Z641,Z4064,Z641,Z641⟩,Z1437,(R u101 Z2310 101),Z3373⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,(R u65 Z63 65),(R u65 Z63 65)⟩,Z901,Z1645,Z2574⟩,⟨⟨(R u71 Z328 71),(R Z3936 u62 62),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1054,(R u37 (R Z1888 u5 5) 37),Z2806⟩,⟨⟨Z515,Z4006,Z515,Z515⟩,(R u121 Z1280 121),(R Z2167 u122 122),Z3204⟩,⟨⟨Z703,Z4083,Z703,Z703⟩,Z1498,Z2365,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z924,(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 Z366 71),Z3952,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1100,(R u101 Z1932 101),(R u56 Z2865 56)⟩,⟨⟨Z551,(R Z4024 u26 26),Z551,Z551⟩,Z1346,Z2222,Z3260⟩,⟨⟨(R u71 Z745 71),Z4103,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1537,Z2386,Z3519⟩⟩,⟨⟨⟨Z181,Z3898,Z181,Z181⟩,Z968,Z1765,(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u65 Z431 65),Z3970,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1163 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z591,(R Z4044 u50 50),Z591,Z591⟩,Z1391,Z2254,Z3317⟩,⟨⟨Z794,(R Z4121 u50 50),Z794,Z794⟩,Z1569,Z2433,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3753,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4152,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1603,Z2485⟩,⟨⟨(R Z295 u69 69),Z3920,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1018,Z1852,Z2753⟩,⟨⟨Z485,Z3992,Z485,Z485⟩,Z1222,(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨⟨(R Z649 u69 69),(R Z4068 u32 32),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1447,(R u101 Z2317 101),Z3386⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,Z905,Z1650,Z2583⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3940,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1064,(R u101 Z1892 101),(R u56 Z2811 56)⟩,⟨⟨Z526,Z4010,Z526,Z526⟩,Z1319,Z2177,(R Z3209 u122 122)⟩,⟨⟨(R u7 Z714 7),Z4087,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z1523 u26 26) u32 32) u62 62),Z2369,Z3467⟩⟩,⟨⟨⟨Z153,Z3866,Z153,Z153⟩,Z940,Z1712,Z2643⟩,⟨⟨(R u71 Z370 71),(R Z3958 u62 62),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1121,(R u101 Z1937 101),(R u56 Z2875 56)⟩,⟨⟨Z569,(R (R Z4028 u26 26) u50 50),Z569,Z569⟩,(R (R Z1363 u25 25) u59 59),Z2230,Z3264⟩,⟨⟨Z758,Z4107,Z758,Z758⟩,Z1541,Z2394,Z3572⟩⟩,⟨⟨⟨Z185,Z3902,Z185,Z185⟩,Z981,Z1791,Z2677⟩,⟨⟨Z451,(R Z3974 u50 50),Z451,Z451⟩,(R u71 Z1171 71),(R u56 Z2025 56),(R u121 Z2944 121)⟩,⟨⟨Z596,(R Z4050 u32 32),Z596,Z596⟩,(R u60 Z1403 60),Z2262,Z3322⟩,⟨⟨Z801,(R Z4129 u62 62),Z801,Z801⟩,Z1581,Z2450,Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3760,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z865,(R Z4160 u62 62),Z865,Z865⟩,Z1634,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z315 7),Z3924,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1022,Z1867,Z2786⟩,⟨⟨Z493,Z3998,Z493,Z493⟩,(R u121 Z1265 121),Z2148,Z3186⟩,⟨⟨Z675,(R Z4072 u32 32),Z675,Z675⟩,(R (R Z1473 u25 25) u61 61),Z2329,Z3412⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,Z909,Z1654,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z341 7),Z3944,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1073 u69 69),(R u101 Z1899 101),Z2843⟩,⟨⟨Z538,Z4016,Z538,Z538⟩,Z1328,(R (R Z2194 u41 41) u59 59),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u7 Z723 7),(R Z4091 u50 50),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1529,Z2374,Z3488⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,Z948,Z1752,Z2647⟩,⟨⟨(R u1 Z398 1),(R Z3962 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1129,(R u101 Z1941 101),(R u56 Z2883 56)⟩,⟨⟨Z573,Z4034,Z573,Z573⟩,Z1378,(R u60 Z2240 60),(R u60 (R u56 Z3281 56) 60)⟩,⟨⟨Z769,Z4113,Z769,Z769⟩,Z1545,Z2411,Z3579⟩⟩,⟨⟨⟨Z189,Z3906,Z189,Z189⟩,Z995,Z1817,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z470,Z3980,Z470,Z470⟩,Z1177,(R u56 Z2031 56),(R u121 Z3038 121)⟩,⟨⟨Z602,Z4054,Z602,Z602⟩,Z1422,(R Z2272 u124 124),Z3333⟩,⟨⟨Z806,(R Z4133 u42 42),Z806,Z806⟩,Z1585,Z2461,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,Z894,Z1641,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z320 71),(R Z3928 u50 50),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1032,(R u37 Z1873 37),Z2798⟩,⟨⟨Z500,(R Z4002 u32 32),Z500,Z500⟩,(R u121 Z1274 121),Z2158,Z3193⟩,⟨⟨Z695,(R Z4078 u32 32),Z695,Z695⟩,Z1494,Z2356,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z917,Z1658,Z2601⟩,⟨⟨Z360,Z3948,Z360,Z360⟩,Z1077,(R u37 Z1907 37),(R Z2855 u120 120)⟩,⟨⟨Z545,(R Z4020 u26 26),Z545,Z545⟩,(R Z1338 u122 122),Z2218,Z3247⟩,⟨⟨(R u71 Z736 71),(R Z4099 u62 62),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1533,Z2380,Z3508⟩⟩,⟨⟨⟨Z162,Z3885,Z162,Z162⟩,Z958,Z1756,(R u60 Z2655 60)⟩,⟨⟨(R u65 Z422 65),Z3966,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121)⟩,⟨⟨Z579,Z4038,Z579,Z579⟩,Z1387,(R Z2245 u42 42),Z3306⟩,⟨⟨(R Z779 u32 32),Z4117,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1564,Z2424,Z3613⟩⟩,⟨⟨⟨Z247,(R Z3910 u32 32),Z247,Z247⟩,Z1000,Z1836,(R u37 Z2710 37)⟩,⟨⟨Z477,(R Z3984 u32 32),Z477,Z477⟩,(R u56 Z1189 56),Z2055,(R Z3050 u124 124)⟩,⟨⟨Z628,Z4058,Z628,Z628⟩,Z1428,(R u37 Z2278 37),Z3351⟩,⟨⟨(R (R Z833 u25 25) u49 49),(R Z4139 u42 42),(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1590,Z2465,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z4147 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1597,Z2482⟩,⟨⟨Z287,Z3916,Z287,Z287⟩,Z1011,Z1845,(R u101 Z2742 101)⟩,⟨⟨Z482,Z3989,Z482,Z482⟩,Z1210,(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨⟨Z644,(R Z4065 u32 32),Z644,Z644⟩,(R Z1442 u124 124),(R u101 Z2311 101),Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,(R u65 Z64 65),(R u65 Z64 65)⟩,Z902,Z1646,Z2577⟩,⟨⟨(R u71 Z330 71),Z3937,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1056,(R u101 Z1889 101),(R u56 Z2807 56)⟩,⟨⟨Z522,Z4007,Z522,Z522⟩,Z1282,(R Z2168 u122 122),(R Z3205 u122 122)⟩,⟨⟨Z704,Z4084,Z704,Z704⟩,Z1499,Z2366,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z926,(R u101 (R u65 Z1698 65) 101),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z367 71),Z3953,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1102,(R u101 Z1933 101),(R u56 Z2867 56)⟩,⟨⟨Z555,(R (R Z4025 u26 26) u42 42),Z555,Z555⟩,Z1347,Z2223,Z3261⟩,⟨⟨(R u71 Z746 71),Z4104,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1538,Z2388,Z3524⟩⟩,⟨⟨⟨Z182,Z3899,Z182,Z182⟩,Z969,Z1773,(R u56 Z2666 56)⟩,⟨⟨Z436,(R Z3971 u42 42),Z436,Z436⟩,(R u71 Z1165 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z2941 121)⟩,⟨⟨Z593,Z4045,Z593,Z593⟩,Z1392,Z2256,Z3318⟩,⟨⟨Z796,Z4122,Z796,Z796⟩,Z1571,Z2434,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4153 u50 50),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1604,Z2486⟩,⟨⟨(R Z296 u69 69),(R Z3921 u42 42),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1019,Z1861,(R u56 Z2757 56)⟩,⟨⟨Z486,(R Z3993 u50 50),Z486,Z486⟩,Z1225,(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨⟨(R Z651 u69 69),(R Z4069 u32 32),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1469 u25 25) u61 61),(R u101 Z2320 101),Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,Z1651,Z2586⟩,⟨⟨Z334,Z3941,Z334,Z334⟩,Z1067,(R u101 Z1895 101),(R u56 Z2813 56)⟩,⟨⟨Z529,(R Z4011 u50 50),Z529,Z529⟩,Z1320,Z2188,(R Z3210 u122 122)⟩,⟨⟨(R u7 Z716 7),Z4088,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1526 u26 26) u32 32) u62 62),Z2371,Z3469⟩⟩,⟨⟨⟨Z155,Z3868,Z155,Z155⟩,Z943,(R (R Z1737 u42 42) u50 50),Z2644⟩,⟨⟨Z386,Z3959,Z386,Z386⟩,Z1123,(R u101 Z1938 101),(R u56 Z2879 56)⟩,⟨⟨Z570,(R Z4029 u26 26),Z570,Z570⟩,(R (R Z1364 u25 25) u59 59),(R u60 Z2231 60),(R u60 (R u56 Z3269 56) 60)⟩,⟨⟨Z759,(R Z4108 u50 50),Z759,Z759⟩,Z1542,Z2401,Z3575⟩⟩,⟨⟨⟨Z186,(R Z3903 u26 26),Z186,Z186⟩,Z982,Z1799,Z2683⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z3975,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,(R u71 Z1172 71),(R u56 Z2028 56),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z597,Z4051,Z597,Z597⟩,(R u60 Z1404 60),Z2264,Z3324⟩,⟨⟨Z802,Z4130,Z802,Z802⟩,Z1582,Z2456,Z3656⟩⟩⟩,⟨⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z876,Z4161,Z876,Z876⟩,Z1635,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z316 7),Z3925,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1023,Z1868,Z2788⟩,⟨⟨Z496,(R Z3999 u26 26),Z496,Z496⟩,(R u121 Z1268 121),Z2150,Z3187⟩,⟨⟨Z678,(R (R Z4073 u32 32) u50 50),Z678,Z678⟩,Z1474,Z2333,Z3424⟩⟩,⟨⟨⟨Z87,Z3829,Z87,Z87⟩,Z910,Z1655,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z342 7),(R Z3945 u32 32),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1074 u69 69),(R u101 Z1901 101),Z2847⟩,⟨⟨Z540,(R Z4017 u26 26),Z540,Z540⟩,Z1331,(R Z2195 u59 59),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u7 Z725 7),(R Z4092 u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1530,Z2375,Z3500⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,Z950,Z1753,(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨(R u65 Z415 65),Z3963,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1135 7),Z1957,(R u56 Z2884 56)⟩,⟨⟨Z574,(R Z4035 u32 32),Z574,Z574⟩,Z1381,Z2241,Z3293⟩,⟨⟨Z771,(R Z4114 u42 42),Z771,Z771⟩,Z1546,Z2414,Z3589⟩⟩,⟨⟨⟨Z190,Z3907,Z190,Z190⟩,Z996,Z1818,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z472,(R Z3981 u26 26),Z472,Z472⟩,Z1182,Z2033,(R u121 Z3039 121)⟩,⟨⟨Z605,Z4055,Z605,Z605⟩,Z1423,(R Z2274 u124 124),Z3335⟩,⟨⟨Z808,(R (R Z4134 u42 42) u50 50),Z808,Z808⟩,Z1586,Z2462,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,Z1642,Z2568⟩,⟨⟨(R u71 Z321 71),Z3929,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1046 u5 5),(R u37 Z1876 37),Z2799⟩,⟨⟨Z503,Z4003,Z503,Z503⟩,(R u121 Z1276 121),Z2161,Z3198⟩,⟨⟨Z699,Z4079,Z699,Z699⟩,Z1495,Z2358,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z919,Z1659,Z2604⟩,⟨⟨(R u71 Z361 71),Z3949,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1080,(R u37 Z1908 37),(R Z2856 u120 120)⟩,⟨⟨Z546,(R Z4021 u26 26),Z546,Z546⟩,(R Z1339 u122 122),Z2219,Z3256⟩,⟨⟨(R u71 Z739 71),(R Z4100 u62 62),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1534,Z2382,Z3512⟩⟩,⟨⟨⟨Z163,Z3886,Z163,Z163⟩,Z961,Z1758,(R u60 Z2656 60)⟩,⟨⟨(R u65 Z424 65),Z3967,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121)⟩,⟨⟨Z581,Z4040,Z581,Z581⟩,Z1388,Z2250,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R Z782 u32 32),Z4118,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1565,Z2427,Z3620⟩⟩,⟨⟨⟨Z261,Z3912,Z261,Z261⟩,Z1002,Z1839,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z478,Z3985,Z478,Z478⟩,Z1194,(R Z2058 u120 120),(R u60 (R u58 Z3067 58) 60)⟩,⟨⟨Z631,(R Z4059 u50 50),Z631,Z631⟩,Z1431,(R (R Z2299 u41 41) u61 61),Z3353⟩,⟨⟨(R u65 Z840 65),Z4140,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1591,Z2467,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
