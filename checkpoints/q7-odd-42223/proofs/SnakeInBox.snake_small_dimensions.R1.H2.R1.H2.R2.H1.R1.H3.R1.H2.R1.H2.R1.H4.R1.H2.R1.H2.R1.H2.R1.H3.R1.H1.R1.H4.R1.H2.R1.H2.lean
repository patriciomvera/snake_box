import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2261709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126454038577176) (lf 57349) (lf 57349)) (lf 11611185315) (lf 5167947789) (lf 68727732019293)) (node (node (lf 42334217805837) (lf 1835075) (lf 42334217805837) (lf 42334217805837)) (lf 90671650296583557193433100) (lf 14832853147) (lf 3260687)) (node (lf 86321931657349) (lf 103366442385556) (lf 130857387475110) (lf 3473729)) (node (lf 121508719730843) (lf 4228358193) (lf 110620845065368920025317422) (lf 3375481))) (node (node (node (lf 1597603) (lf 131951865233436) (lf 1597603) (lf 1597603)) (lf 11745435815) (lf 909391) (lf 141304358887615)) (node (node (lf 385041) (lf 1835087) (lf 385041) (lf 385041)) (lf 8707709974640019669132) (lf 1826911) (lf 3195163)) (node (lf 18143619768329) (lf 12416524441) (lf 15638257833) (lf 3211601)) (node (lf 6375596055) (lf 581699) (lf 62129856946257) (lf 3359103))) (node (node (node (lf 10000375941) (lf 11275305000) (lf 10000375941) (lf 10000375941)) (lf 89464347826477860678582308) (lf 5704933395) (lf 8658067569)) (node (node (lf 1140957193) (lf 16107044948) (lf 1140957193) (lf 1140957193)) (lf 12819226791) (lf 9445746397716005191888) (lf 3326247)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 62129722712109) (lf 3424613)) (node (lf 2214830097) (lf 15638143175) (lf 9445818464107209818288) (lf 1597447))) (node (node (node (lf 22541666230281) (lf 13087752250) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609451) (lf 14497136790) (lf 3416479)) (node (node (lf 1204243) (lf 15436021862) (lf 1204243) (lf 1204243)) (lf 97318524526761) (lf 13134568226422340206628) (lf 3309875)) (node (lf 120409073901723) (lf 4228341791) (lf 110016824881924623630434348) (lf 3342701)) (node (lf 11208532131) (lf 876635) (lf 8523800679) (lf 1106040)))) (node (node (node (node (lf 155655) (lf 139648178307096) (lf 155655) (lf 155655)) (lf 11611185285) (lf 15906513101) (lf 14020102025499227553884)) (node (node (lf 95117487743109) (lf 15435874371) (lf 95117487743109) (lf 95117487743109)) (lf 90673421238059478307602444) (lf 68725718605909) (lf 3391763)) (node (lf 702645114753925252) (lf 104465954029718) (lf 57731273498665) (lf 3195205)) (node (lf 8117414157133615939732) (lf 4228325409) (lf 132507192090855) (lf 3473785))) (node (node (node (lf 1409359877) (lf 94569274638376) (lf 1409359877) (lf 1409359877)) (lf 15503515811) (lf 1958095) (lf 140754602934462)) (node (node (lf 647199) (lf 15435874383) (lf 647199) (lf 647199)) (lf 4228259887) (lf 17114603743) (lf 3440925)) (node (lf 48932092911641) (lf 94905178124558541550665754) (lf 7315742819) (lf 3424597)) (node (lf 12819112095) (lf 1630403) (lf 62129722695729) (lf 3539327))) (node (node (node (lf 7231862348606289805445) (lf 13087637548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121824393) (lf 51132995624981) (lf 17249059040)) (node (node (lf 5435957257) (lf 1835108) (lf 5435957257) (lf 5435957257)) (lf 3288719405) (lf 9445746397715736690848) (lf 3522857)) (node (lf 32437539397651) (lf 4094009373) (lf 68727060930661) (lf 3408231)) (node (lf 123705863954585) (lf 15638143113) (lf 974947) (lf 1695879))) (node (node (node (lf 9731907717) (lf 15033909306) (lf 9731907717) (lf 9731907717)) (lf 129204361732267) (lf 66526426865689) (lf 3383707)) (node (node (lf 10134659219) (lf 16107143280) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 61029942616135) (lf 3522875)) (node (lf 1286173) (lf 69823216705583) (lf 131957302050988) (lf 3309935)) (node (lf 1351717) (lf 1925325) (lf 13872528070710259286072) (lf 17046757502)))) (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 56627600613411) (lf 15906611405) (lf 14020102025498287898684)) (node (node (lf 112711552868493) (lf 983107) (lf 112711552868493) (lf 112711552868493)) (lf 95119232770189) (lf 51132995575837) (lf 3277079)) (node (lf 10268893331) (lf 12752044182) (lf 66528037642341) (lf 3342663)) (node (lf 1302559) (lf 11806195463340117327904) (lf 132507192058031) (lf 3219847))) (node (node (node (lf 4630618117) (lf 11274936360) (lf 4630618117) (lf 4630618117)) (lf 26940786663461) (lf 132506252353741) (lf 70927023841401)) (node (node (lf 1302673) (lf 1695864) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 17114587295) (lf 3359011)) (node (lf 84628054252196339615170568) (lf 105015911211163) (lf 109412288176133265261609002) (lf 3178845)) (node (lf 14966579355) (lf 11953868503918561476612) (lf 111225898279995991730552880) (lf 10470088732))) (node (node (node (lf 319495) (lf 15033794604) (lf 319495) (lf 319495)) (lf 8560118009301034123400) (lf 51132995510293) (lf 3227907)) (node (node (lf 11879456909) (lf 1835132) (lf 11879456909) (lf 11879456909)) (lf 3288703017) (lf 6778806307) (lf 3391789)) (node (lf 10404369013426501148690) (lf 11658900734477227884572) (lf 68727060930605) (lf 3228009)) (node (lf 123705863905425) (lf 1044953874766020744) (lf 1007699) (lf 1835143))) (node (node (node (lf 92919001391241) (lf 12483231802) (lf 92919001391241) (lf 92919001391241)) (lf 102816082649251) (lf 15101272217) (lf 3326217)) (node (node (lf 1220629) (lf 17046683772) (lf 1220629) (lf 1220629)) (lf 1080961229026295952) (lf 108203214755541699262988326) (lf 3244351)) (node (lf 85837127663781805736280084) (lf 12819325087) (lf 69826572574827) (lf 3441009)) (node (lf 24741763391493) (lf 1053962173398220994) (lf 8389615723) (lf 102264782405656)))) (node (node (node (node (lf 1204359) (lf 10469670940) (lf 1204359) (lf 1204359)) (lf 10847144907794593103878) (lf 1695823) (lf 115457138711704186634747966)) (node (node (lf 112711552966797) (lf 17046683715) (lf 112711552966797) (lf 112711552966797)) (lf 6936768500368374268044) (lf 123709890977949) (lf 3424537)) (node (lf 1237139) (lf 8120639513) (lf 13282160193960349040680) (lf 3260747)) (node (lf 2080595991) (lf 11806492702015035408416) (lf 8855513644349823500462) (lf 3441021))) (node (node (node (lf 78582687194285503361908741) (lf 11275108392) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26940786647049) (lf 15101206673) (lf 8658083961)) (node (node (lf 1433759) (lf 17047347326) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 141302345474257) (lf 3227941)) (node (lf 6789122479188201341064) (lf 103366643761306) (lf 130857723322538) (lf 3318163)) (node (lf 18144022470681) (lf 1630279) (lf 141303419347177) (lf 11543830572))) (node (node (node (lf 1368199) (lf 11543707692) (lf 1368199) (lf 1368199)) (lf 58827831877675) (lf 12544200348022960848916) (lf 3318163)) (node (node (lf 11879587985) (lf 983140) (lf 11879587985) (lf 11879587985)) (lf 3288670225) (lf 55531981545509) (lf 3309873)) (node (lf 102814874558611) (lf 12684992669) (lf 59930162339885) (lf 3457387)) (node (lf 3422855203) (lf 876621) (lf 679987) (lf 15436144742))) (node (node (node (lf 6198790635083801870468) (lf 1597519) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064422562) (lf 6241869851) (lf 3326221)) (node (lf 10182981046450943836164) (lf 1378133375235407890) (lf 130857454854342) (lf 3350935)) (node (lf 121506840682651) (lf 17114325167) (lf 69826572574767) (lf 3359091)) (node (lf 10773096719422698307588) (lf 7315529805) (lf 8523833435) (lf 13892780056))))) (node (node (node (node (node (lf 155653) (lf 131951596797976) (lf 155653) (lf 155653)) (lf 11611218085) (lf 7315628109) (lf 68727732019261)) (node (node (lf 9887797112474236461060) (lf 1835203) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 90673421238059478307651620) (lf 14967070875) (lf 3293455)) (node (lf 10537345173) (lf 12819308711) (lf 1908841) (lf 3522881)) (node (lf 88521223348365) (lf 4228358177) (lf 110621361578709332567638062) (lf 3408249))) (node (node (node (lf 873787397950718084) (lf 10469965852) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 1712335) (lf 140203773386943)) (node (node (lf 647185) (lf 1835215) (lf 647185) (lf 647185)) (lf 8707709976289488437388) (lf 69825364451359) (lf 3277083)) (node (lf 18143619751945) (lf 12416524441) (lf 16175145129) (lf 3244369)) (node (lf 6375858207) (lf 680003) (lf 62129856946225) (lf 3383707))) (node (node (node (lf 13221601413) (lf 139649252048936) (lf 13221601413) (lf 13221601413)) (lf 89464347826474012186542088) (lf 51133264076883) (lf 8658034801)) (node (node (lf 3288473613) (lf 983124) (lf 3288473613) (lf 3288473613)) (lf 16040583343) (lf 8302034753247350751392) (lf 3408169)) (node (lf 7969822190145161560200) (lf 8389107771) (lf 68726792478821) (lf 3457381)) (node (lf 2214797329) (lf 14564253833) (lf 9445818464106941382832) (lf 1105987))) (node (node (node (lf 9739988966106397196292) (lf 12482895930) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10994736881380318601250) (lf 122060287819926) (lf 3482023)) (node (node (lf 1812127763) (lf 15436054630) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 13134550210374361710628) (lf 3359035)) (node (lf 120409073868947) (lf 8523341883) (lf 132507057873069) (lf 3211631)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 66527500640313) (lf 1015815)))) (node (node (node (node (lf 286727) (lf 92369446043676) (lf 286727) (lf 286727)) (lf 774711505958748292) (lf 14832738501) (lf 14020102025499227553852)) (node (node (lf 112709673787525) (lf 15436636262) (lf 112709673787525) (lf 112709673787525)) (lf 97318390292645) (lf 51133398294557) (lf 3227925)) (node (lf 1237015) (lf 12752191654) (lf 66528037642343) (lf 3227973)) (node (lf 8117414157133615939724) (lf 4228259873) (lf 140203907735787) (lf 3506553))) (node (node (node (lf 2483101701) (lf 102265856147496) (lf 2483101701) (lf 2483101701)) (lf 15503581351) (lf 1712209) (lf 1153061708313116862)) (node (node (lf 647215) (lf 16107044943) (lf 647215) (lf 647215)) (lf 7449485359) (lf 15101321375) (lf 3490077)) (node (lf 84626873552489231146975240) (lf 94905178124558541550600218) (lf 7315742763) (lf 3473749)) (node (lf 14966595743) (lf 1613893) (lf 111225898279995991999184976) (lf 10200743943))) (node (node (node (lf 1105927) (lf 11543371820) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 46734814781461) (lf 17248944352)) (node (node (lf 3288604689) (lf 15436873830) (lf 3288604689) (lf 3288604689)) (lf 3288719401) (lf 9445746396616225063072) (lf 3195179)) (node (lf 50031738724379) (lf 8389107757) (lf 62129722662989) (lf 3424615)) (node (lf 88521223381137) (lf 1044953874766020804) (lf 974931) (lf 688135))) (node (node (node (lf 92919001325701) (lf 12483067962) (lf 92919001325701) (lf 92919001325701)) (lf 102815948431523) (lf 1843417) (lf 3178761)) (node (node (lf 10403094675) (lf 139654083887216) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 61029808365607) (lf 3195197)) (node (lf 33537319477269) (lf 69823216705567) (lf 130307833036972) (lf 3342703)) (node (lf 24741763391523) (lf 1794243) (lf 13872496543862660726840) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 14832738445) (lf 2089087)) (node (node (lf 95118293049477) (lf 1597560) (lf 95118293049477) (lf 95118293049477)) (lf 130303739125925) (lf 68725718556701) (lf 3293463)) (node (lf 10671562903) (lf 1515577) (lf 62129454227497) (lf 3162443)) (node (lf 2214846491) (lf 11806492702015303909424) (lf 140203907735727) (lf 3375485))) (node (node (node (lf 2483200005) (lf 13892911144) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 123709085556881) (lf 70927023841393)) (node (node (lf 1433745) (lf 1015887) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 9371954918371161129118) (lf 3391779)) (node (lf 84628054252200188107210760) (lf 855787295844155546) (lf 16040960235) (lf 3277149)) (node (lf 12819095703) (lf 11953940561512599404548) (lf 111225898279994892218925104) (lf 11274616839))) (node (node (node (lf 581639) (lf 11543543852) (lf 581639) (lf 581639)) (lf 8560118009301034107016) (lf 12544200349672429731908) (lf 3252619)) (node (node (lf 10805715081) (lf 17047486590) (lf 10805715081) (lf 10805715081)) (lf 62125695672361) (lf 7181492323) (lf 3522861)) (node (lf 87421711769747) (lf 12685107373) (lf 62129722466349) (lf 3309929)) (node (lf 1008894837821472912) (lf 1044953874766004360) (lf 1007667) (lf 819207))) (node (node (node (lf 10268844169) (lf 12483264570) (lf 10268844169) (lf 10268844169)) (lf 129205167055019) (lf 1794139) (lf 3178765)) (node (lf 46730922074131) (lf 1080961228892078224) (lf 108203214782563847118569510) (lf 3277119)) (node (lf 85837127663781805736230924) (lf 17114325179) (lf 62129856929839) (lf 3457393)) (node (lf 55528357437477) (lf 1679437) (lf 8389615707) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 15033663516) (lf 1335431) (lf 1335431)) (lf 96218610196643) (lf 663631) (lf 115457138711704186634616894)) (node (node (lf 918820095555379332) (lf 17047249022) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709976289488486564) (lf 123709890863261) (lf 3490073)) (node (lf 1302679) (lf 66524279021593) (lf 13282196226605860044840) (lf 3293515)) (node (lf 4228112411) (lf 11806492700915523780640) (lf 9372022478413690945710) (lf 3473789))) (node (node (node (lf 10000343173) (lf 126455112319016) (lf 10000343173) (lf 10000343173)) (lf 57727112224777) (lf 16174948497) (lf 8658083953)) (node (node (lf 1695903) (lf 1835092) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 123709890896033) (lf 3211559)) (node (lf 7969714099905612644488) (lf 104466155389082) (lf 1941613) (lf 3342687)) (node (lf 2214846493) (lf 1468216364241534982) (lf 9445818464107210014928) (lf 12482723847))) (node (node (node (lf 1630343) (lf 11543740460) (lf 1630343) (lf 1630343)) (lf 58827831861283) (lf 12544200349672429617172) (lf 3326211)) (node (node (lf 14027071633) (lf 1015908) (lf 14027071633) (lf 14027071633)) (lf 7583703081) (lf 59930430971973) (lf 3326257)) (node (lf 120407060603027) (lf 103916332482716) (lf 68726792233005) (lf 3178861)) (node (lf 2886000675) (lf 745551) (lf 13651140118577370775602) (lf 16107044871))) (node (node (node (lf 1155085) (lf 1695939) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 6376087579) (lf 3162383)) (node (lf 86321931657363) (lf 1515685) (lf 130857454854310) (lf 3375425)) (node (lf 86322065875085) (lf 17114325151) (lf 69826438324327) (lf 3391859)) (node (lf 10773348923200854310916) (lf 5436448781) (lf 8523833403) (lf 10201235480))))) (node (node (node (node (node (lf 286725) (lf 10201530392) (lf 286725) (lf 286725)) (lf 95119098552453) (lf 7315496973) (lf 68727731888189)) (node (node (lf 9887797121270329483268) (lf 819267) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 90673421238059478307651596) (lf 122060556427418) (lf 3326223)) (node (lf 10268876933) (lf 12819308695) (lf 62129454243941) (lf 3547567)) (node (lf 121506572181645) (lf 8657559613) (lf 110621361578709332299202606) (lf 3424633))) (node (node (node (lf 1089541) (lf 10469998620) (lf 1089541) (lf 1089541)) (lf 15503532199) (lf 1695943) (lf 140754603065566)) (node (node (lf 253959) (lf 819279) (lf 253959) (lf 253959)) (lf 1433647) (lf 1576312102422429726) (lf 3375389)) (node (lf 48930482233365) (lf 1531963) (lf 1925227) (lf 3342673)) (node (lf 10805829787) (lf 811075) (lf 62129856913489) (lf 3408255))) (node (node (node (lf 13221666949) (lf 102266124582956) (lf 13221666949) (lf 13221666949)) (lf 89464347826477860678582280) (lf 48933972369477) (lf 141304358904033)) (node (node (lf 2214731785) (lf 1015892) (lf 2214731785) (lf 2214731785)) (lf 8781505959783715651750) (lf 9445746397716005191840) (lf 3424553)) (node (lf 1269787) (lf 68723570860077) (lf 59930565189677) (lf 3539301)) (node (lf 10625473221738958618640) (lf 15637995657) (lf 9445818463007429755056) (lf 1597575))) (node (node (node (lf 9740061023700435124228) (lf 13893058618) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 96218878664867) (lf 14899789974) (lf 3514795)) (node (node (lf 3422740499) (lf 139653412798566) (lf 3422740499) (lf 3422740499)) (lf 132503030849705) (lf 13134568226422339960868) (lf 3440955)) (node (lf 981871590655615122) (lf 8523341871) (lf 132507057627309) (lf 3244399)) (node (lf 11476983971) (lf 1679555) (lf 13872528070710259417176) (lf 1106044)))) (node (node (node (node (lf 548883) (lf 94568469331996) (lf 548883) (lf 548883)) (lf 1368103) (lf 15906480325) (lf 14020102025499227422780)) (node (node (lf 95118293082253) (lf 16107044931) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292621) (lf 68725718605853) (lf 3211543)) (node (lf 17044108140563) (lf 12752191638) (lf 62129454243881) (lf 3211591)) (node (lf 8117414155484147122316) (lf 4094107697) (lf 132507192090799) (lf 3539321))) (node (node (node (lf 4630585349) (lf 11274838056) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 1513254010252525584) (lf 140203706269886)) (node (node (lf 9961593105864873607174) (lf 16107823216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 140202833862815) (lf 3522845)) (node (lf 84628054144109948558278664) (lf 94905178115550791936065562) (lf 7449960547) (lf 3391835)) (node (lf 10671579287) (lf 55531042086981) (lf 111225898279995991999184944) (lf 10201653272))) (node (node (node (lf 73735) (lf 13892943916) (lf 73735) (lf 73735)) (lf 8560118009301034123428) (lf 51133264076869) (lf 3187075)) (node (node (lf 5436088337) (lf 16107962480) (lf 5436088337) (lf 5436088337)) (lf 62125695688745) (lf 6913040483) (lf 3309867)) (node (lf 50031738707987) (lf 8389107741) (lf 62129722662957) (lf 3539303)) (node (lf 123705863938201) (lf 972891882010476680) (lf 974899) (lf 1106004))) (node (node (node (lf 10268778629) (lf 126456320278586) (lf 10268778629) (lf 10268778629)) (lf 129204227498147) (lf 15101272217) (lf 3211529)) (node (node (lf 10403111059) (lf 1015928) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 108203214782563847118798918) (lf 3326269)) (node (lf 51131384602653) (lf 11732696719070832476190) (lf 131957301805228) (lf 3375473)) (node (lf 55528088969251) (lf 1925315) (lf 13872528070709319761976) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 10469629980) (lf 1335429) (lf 1335429)) (lf 10846892702916925472774) (lf 15906480269) (lf 69827243663455)) (node (node (lf 112710479093893) (lf 1015875) (lf 112710479093893) (lf 112710479093893)) (lf 103915460059277) (lf 12839352759550854397980) (lf 3375385)) (node (lf 1253527) (lf 3825541145) (lf 66527500738601) (lf 3195211)) (node (lf 4228128799) (lf 11806492702015303909408) (lf 140203773485287) (lf 3391869))) (node (node (node (lf 4630683653) (lf 11274977320) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 132505178579089) (lf 8658083965)) (node (node (lf 1302663) (lf 1695868) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 141302345474265) (lf 3424547)) (node (lf 84628054252200188107194376) (lf 104466222637226) (lf 15906726059) (lf 3211615)) (node (lf 14966841503) (lf 13758931077) (lf 141303419363565) (lf 11275395112))) (node (node (node (lf 1122439) (lf 126455380754476) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 12544200349672429731860) (lf 3285391)) (node (node (lf 11879456905) (lf 15435874404) (lf 11879456905) (lf 11879456905)) (lf 3288702993) (lf 6913024035) (lf 3178801)) (node (lf 102815008792731) (lf 12685107357) (lf 68726792429645) (lf 3359083)) (node (lf 1335331) (lf 647245) (lf 811091) (lf 1106020))) (node (node (node (lf 11342585993) (lf 139650460008506) (lf 11342585993) (lf 11342585993)) (lf 129205167022243) (lf 6376104027) (lf 3195149)) (node (lf 46731190542357) (lf 3959840803) (lf 108203214782563297027211302) (lf 3309887)) (node (lf 88521223397525) (lf 140200551866543) (lf 69826572574823) (lf 3482023)) (node (lf 55528088969221) (lf 5436448837) (lf 8389615675) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 10469802012) (lf 1335443) (lf 1335443)) (lf 11342766243) (lf 647239) (lf 115457138711704186097745982)) (node (node (lf 918828891648401540) (lf 688207) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707655931444491223180) (lf 123160135155916) (lf 3522841)) (node (lf 1253401) (lf 1515689) (lf 16175145191) (lf 3342667)) (node (lf 6375596059) (lf 1597507) (lf 1974385) (lf 3506557))) (node (node (node (lf 11074084997) (lf 131952670539816) (lf 11074084997) (lf 11074084997)) (lf 57727649128457) (lf 132506252353681) (lf 70926889590897)) (node (node (lf 927837191354318982) (lf 819284) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 141302345474209) (lf 3227943)) (node (lf 7969822190145161576596) (lf 1548349) (lf 62129722712165) (lf 3514795)) (node (lf 2214846489) (lf 1892551) (lf 9445818464107210014896) (lf 12483354682))) (node (node (node (lf 1122313) (lf 139649520484396) (lf 1122313) (lf 1122313)) (lf 10994520702001000833058) (lf 14899937478) (lf 3350935)) (node (node (lf 14027202705) (lf 17046683748) (lf 14027202705) (lf 14027202705)) (lf 7583703057) (lf 59930162274341) (lf 3195187)) (node (lf 120409073885339) (lf 1564735) (lf 110016824881924623630630988) (lf 3195245)) (node (lf 3422871587) (lf 876623) (lf 8523817079) (lf 16107233392))) (node (node (node (lf 24740957921293) (lf 688195) (lf 24740957921293) (lf 24740957921293)) (lf 59926672416805) (lf 6107586587) (lf 3211535)) (node (lf 10268876947) (lf 1515669) (lf 127558852591782) (lf 3408193)) (node (lf 121506572230805) (lf 1144019321196232862) (lf 69826438324271) (lf 3424627)) (node (lf 95119098552483) (lf 6241755205) (lf 8255266875) (lf 15033630744))))) (node (node (node (node (node (lf 548869) (lf 10201563160) (lf 548869) (lf 548869)) (lf 11342749829) (lf 14832771277) (lf 68726792364093)) (node (node (lf 86321394720901) (lf 1597540) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238057828838834188) (lf 1810525) (lf 3358995)) (node (lf 10537312389) (lf 12819161239) (lf 66527500755045) (lf 3178821)) (node (lf 6936696433977169445004) (lf 4228325425) (lf 110621361574202983892762670) (lf 3449251))) (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (lf 11745419427) (lf 1827023) (lf 140754603065534)) (node (node (lf 385031) (lf 1695844) (lf 385031) (lf 385031)) (lf 3288719399) (lf 140202833862875) (lf 3391773)) (node (lf 48930482233353) (lf 94905178124558541550665770) (lf 7449976939) (lf 3391829)) (node (lf 10805829783) (lf 1614019) (lf 62129856913457) (lf 3441023))) (node (node (node (lf 13221798021) (lf 11543273516) (lf 13221798021) (lf 13221798021)) (lf 89464347826477860678565896) (lf 51132995625029) (lf 17249059056)) (node (node (lf 3288473609) (lf 17046683732) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 9445746397716005126304) (lf 3457321)) (node (lf 32437673631771) (lf 68723570860061) (lf 68726792478765) (lf 3359079)) (node (lf 123705863954589) (lf 14564237449) (lf 1007735) (lf 1105999))) (node (node (node (lf 92918464454789) (lf 12482936890) (lf 92918464454789) (lf 92918464454789)) (lf 102816082665643) (lf 1777753) (lf 3547567)) (node (node (lf 82814444134824463330082835) (lf 16107110512) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390276241) (lf 1892455) (lf 3506491)) (node (lf 981886983952621714) (lf 8523341855) (lf 131957302051020) (lf 3285391)) (node (lf 93469629776035) (lf 1794253) (lf 13872528070710259417144) (lf 17046683655)))) (node (node (node (node (lf 9518817198302440767492) (lf 102265050841116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 25841275035683) (lf 13758931085) (lf 14020088513050138345532)) (node (node (lf 112710479126669) (lf 16107724912) (lf 112710479126669) (lf 112710479126669)) (lf 103915460059301) (lf 68725718556749) (lf 3227927)) (node (lf 1252017190627065862) (lf 12349390998) (lf 66527500754985) (lf 3227975)) (node (lf 8117414157133615890572) (lf 4094042145) (lf 140203907735783) (lf 3187075))) (node (node (node (lf 2483134469) (lf 13087604776) (lf 2483134469) (lf 2483134469)) (lf 1384489) (lf 14027432081) (lf 2105473)) (node (node (lf 1187975) (lf 983119) (lf 1187975) (lf 1187975)) (lf 7449468971) (lf 17114587355) (lf 3178785)) (node (lf 84628054252200188107210772) (lf 94905178124557991190806554) (lf 7449960491) (lf 3490139)) (node (lf 12819095707) (lf 55531042021381) (lf 111225898279995991998988336) (lf 10469212167))) (node (node (node (lf 188423) (lf 11543412780) (lf 188423) (lf 188423)) (lf 8560118005452542083208) (lf 48933972254741) (lf 3195139)) (node (node (lf 10805715085) (lf 1835128) (lf 10805715085) (lf 10805715085)) (lf 7583703087) (lf 7181475939) (lf 3326251)) (node (lf 10404368998033204142098) (lf 68723570745373) (lf 68727060930637) (lf 3211625)) (node (lf 123705863938193) (lf 1044949476048404616) (lf 1007715) (lf 1835015))) (node (node (node (lf 11342520453) (lf 131953878499386) (lf 11342520453) (lf 11342520453)) (lf 129205167038635) (lf 1777817) (lf 3227913)) (node (node (lf 84672462880915) (lf 17046683768) (lf 84672462880915) (lf 84672462880915)) (lf 1080961229026328744) (lf 108203214782563847118798886) (lf 3211583)) (node (lf 85835946946058649289785356) (lf 12819325103) (lf 1957999) (lf 3408241)) (node (lf 55528357404707) (lf 1925339) (lf 8523849851) (lf 94568200896536)))) (node (node (node (node (lf 1597573) (lf 13892812828) (lf 1597573) (lf 1597573)) (lf 10847144907794660253702) (lf 8707854109071898083468) (lf 115457138711704186634747998)) (node (node (lf 112711552835717) (lf 1597564) (lf 112711552835717) (lf 112711552835717)) (lf 130303739125901) (lf 12839492372788972978204) (lf 3408153)) (node (lf 10671546515) (lf 8120639529) (lf 66528037642281) (lf 3244363)) (node (lf 6375612447) (lf 11806492702015303843872) (lf 140203773452463) (lf 3416479))) (node (node (node (lf 4630814725) (lf 15033761832) (lf 4630814725) (lf 4630814725)) (lf 57727112241161) (lf 16175079633) (lf 70927023808625)) (node (node (lf 1433735) (lf 17046683727) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 123709890961569) (lf 3522851)) (node (lf 101715094462601) (lf 104466222637210) (lf 16040943787) (lf 3277151)) (node (lf 1318945) (lf 112163408068740) (lf 141303419363505) (lf 11543085063))) (node (node (node (lf 1237127) (lf 131952938975276) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 12544182333624451366932) (lf 3293443)) (node (node (lf 14026940553) (lf 16107044964) (lf 14026940553) (lf 14026940553)) (lf 7583703085) (lf 59930162520133) (lf 3260721)) (node (lf 120407194837147) (lf 103916399599773) (lf 68726792429613) (lf 3391851)) (node (lf 2617548835) (lf 745549) (lf 811059) (lf 15435874311))) (node (node (node (lf 11342651529) (lf 1695811) (lf 11342651529) (lf 11342651529)) (lf 1053937981860438178) (lf 6241869907) (lf 3244301)) (node (lf 46730922074117) (lf 3959840787) (lf 131407277777063) (lf 3326271)) (node (lf 88521223397517) (lf 140200551866527) (lf 62129856897071) (lf 3539313)) (node (lf 55528357404677) (lf 6241787981) (lf 8523833451) (lf 10201194520)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 778319) (lf 115457138711701987074490430)) (node (node (lf 253969) (lf 1695828) (lf 253969) (lf 253969)) (lf 8707709976289488486540) (lf 121510666272924) (lf 3162395)) (node (lf 13745439023113) (lf 1515673) (lf 132506789404841) (lf 3178833)) (node (lf 4228112407) (lf 565315) (lf 62129856946281) (lf 3539325))) (node (node (node (lf 13221568645) (lf 11275272232) (lf 13221568645) (lf 13221568645)) (lf 89462576903014139050622984) (lf 6107603027) (lf 8658067577)) (node (node (lf 1187857) (lf 15435874388) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 141302345441441) (lf 3309863)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 68727060930667) (lf 3391845)) (node (lf 2214830105) (lf 14564335815) (lf 8892402629997261095088) (lf 548871))) (node (node (node (lf 22541666164741) (lf 12482797626) (lf 22541666164741) (lf 22541666164741)) (lf 10994736874783114616866) (lf 14899937430) (lf 3391749)) (node (node (lf 7674638256168252833928) (lf 131956831289446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494582086001678942224) (lf 13134568226422340206660) (lf 3227955)) (node (lf 102815008776339) (lf 4228341807) (lf 110016382146554406048989228) (lf 3309933)) (node (lf 87650737709102135901454371) (lf 876611) (lf 8121147495) (lf 983047))) (node (node (node (lf 24740957888517) (lf 1597524) (lf 24740957888517) (lf 24740957888517)) (lf 59926672416781) (lf 104576584825608357357961242) (lf 3244303)) (node (lf 10537312403) (lf 1351829) (lf 1071984270166769830) (lf 3440961)) (node (lf 121506572230797) (lf 4228358201) (lf 69826438291503) (lf 3252619)) (node (lf 11342749859) (lf 7315497029) (lf 8255135803) (lf 10201366552))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ce288850711bd 0x23cc46a850b11ad 0xfb61f6802291e7 0x23d60e781c70179) (w 0x23de1ab8331053d 0x1b5633d878f0da9 0x1e5447cc7970f05 0x23f630585e711f7)) (q (w 0x1c5a47fc5f50c15 0x3c1f186510efe 0x1c9a481c3ad1203 0x199c38149058f2e) (w 0x1d0a484c391120f 0x194c328490b8eea 0x52433b8651801e 0x5260b98171010a))) (q (q (w 0x2b432787910cf9 0x1e1c37f4653801e 0xe54486c7850cef 0x24463d18746921f) (w 0x1e52489c43d098d 0x245e37e89158f2e 0x78c13c4919872a 0x37a48dc2a3053e)) (q (w 0x115a48ec13500ba 0x199c3c6491f8756 0x248e24c84c69243 0x1a12492c08d01bd) (w 0x1c4432ec0ad0cba 0x249e04682a28d0b 0x19433d878f0cd5 0x1de42ed4929815a)))) (q (q (q (w 0x24b60e880bc9257 0x1e4a497c4930c19 0x176c30687790f46 0x24c63cb86968ef3) (w 0x24ce24d849907e1 0x13f249ac7a30df5 0x6fc1cd4937844a 0x24ee3c387849273)) (q (w 0x1d2c49ec7870f4d 0x24fe3d187a08e97 0x1db249ac9350f41 0x24543b74941927e) (w 0x251648b839a9287 0x19f44a3c7910e29 0x1db24a4c0ad07c6 0x6c40b2494b8f46))) (q (q (w 0x21843de8022929b 0x1d063c38740929f 0x2f24a8c4370995 0x179a4a9c7cd113e) (w 0x21fc01149558a16 0x1b2e3c886ca90ff 0x1a82368c7970da1 0x24842f346a18f22)) (q (w 0x24341cc47038e06 0x144432185e71243 0x196632c869292af 0x1dbc349c7970e7d) (w 0x1cfe47c873e92b3 0x2f2356c6670d59 0xae615c895b8352 0x1caa4aec73d0f39))))) (q (q (q (q (w 0x138a395c7430eea 0xc3a4afc4cd0a0e 0x1dd43cd4961843a 0x25962fa860c92c7) (w 0x1e0a4b3c7030735 0x155c30549698da2 0x24341cd496b8bde 0x25be1de846092db)) (q (w 0x25c633087830bc9 0x179c4b9c6630f11 0x164c05e49758e86 0x177c1de880092ef) (w 0x80c174825292f3 0x1a9e3cb86a692f7 0x5024bec2bd0179 0xa6a4bfc471039a))) (q (q (w 0x88405e498184d6 0x1d1e4a587469307 0x252e30d893f0f25 0x257a4c2c6431199) (w 0x14ac131498792ea 0x186a4c4c2810512 0xc32334c6690f42 0xb8405e47a186e6)) (q (w 0xce40d4897c9317 0x18e441341a9866e 0x26360d281a892fb 0xce209dc1cd0275) (w 0x7f4125498f84d6 0x264e0fe81e69323 0x17a24cac4a90c51 0x1c9c22b499792da)))) (q (q (q (w 0x265c37e85cb0cc2 0xd2c42846618736 0xcfc439499991a2 0x199633286aa9337) (w 0xcda355c36f0669 0x1c541f1499d86a6 0x10fc2448458933f 0x268e13386aa9343)) (q (w 0x26960aa8371066d 0x18324d3c9a3017a 0x11c409d49a98ba6 0x1ca63c387288277) (w 0xb942e149ab8f32 0x2344d349ad8b26 0x187c2e3861c935f 0x187e2ec84568c3b))) (q (q (w 0x12ce0d884830965 0x14b6293852d09bd 0x26c606380c50731 0x18b24d9c5ef0c15) (w 0x193a4dac3370906 0x133427049b78f22 0x26ee08a896e9373 0x26f6326871307c5)) (q (w 0xecc389878f0e0d 0x18dc2ee85e68e27 0x27062348818937f 0x4544e1c3bd08c5) (w 0x270623389c10fd6 0x12a44e086430bd9 0x26fc41385df103e 0x271631f88249383)))))) (q (q (q (q (q (w 0x163c31249c78bce 0x270425488210c8a 0x177c40f85dd104e 0x13e24e0c81b138e) (w 0x207c2c789c7877a 0x140c2ee85df104e 0xb9617280bc9393 0x272e40f85071039)) (q (w 0x20724e6c4a70c49 0x1dc40549cf8a22 0x207423485150fd6 0x208421b83d11032) (w 0x119c4e583bd139e 0x17a24e8c81b0a06 0x208441386370bba 0x140c27c85890b2a))) (q (q (w 0x272e4e089cb1382 0x272a4e7c9cf1041 0x27024e5c9c113a2 0x163c4be49cf939e) (w 0x18e44e6882692fb 0x25f42dd840d07e2 0x27241e585e90c5e 0x205c40989cf086e)) (q (w 0x27044e8881b0a06 0x27142f4497d9396 0x25f440f85df138b 0x27124bec9c113a2) (w 0x27164e089d11392 0x208428583bd103d 0x11ac4e0897d138a 0x18e42f4497d9036)))) (q (q (q (w 0x36405e49c18bba 0x182a0d5c1ab138b 0x15242f289c991f6 0x1d9c37949cb8a22) (w 0x2736056836d0d02 0x19ec326871f0859 0x12040b2464d815a 0x173c30549cf81d6)) (q (w 0x245c1c949d189c2 0x252e4a5860a93a7 0x24b24eac115061d 0xd74188492d8392) (w 0x276613782a093af 0x1a6a33bc6770d31 0x4bc3c589db8e7a 0x6b40b349dd8bda))) (q (q (w 0xaec0f2827893bf 0x278e04c82a293c3 0x1c624f2c20d09e1 0x1ccc32ac3e30caa) (w 0x279e19f83928e33 0xc2a4f4c1f1048d 0x148c2e249eb843a 0x27be04c818e93db)) (q (w 0x27c608a83210619 0xc324f9c5df11c9 0x175422b49f5822a 0x3b44ef49f789c6) (w 0x27e602e824693bf 0x1c9a230c11508c1 0x6fc1ca49319262 0x1c5e38b83e293f7))))) (q (q (q (q (w 0x1b124fec119061d 0x25b42f646c58f0e 0x27fe112830a92db 0x190c4b64a01863a) (w 0x1c7c3c7867a9407 0x8341854a05815a 0x282618f89d4940f 0x132a331c6630d8d)) (q (w 0xd744fa4a0b88d6 0x1b1e4b986c6941b 0x280a33ec67d0159 0x1a724b9c2d70632) (w 0x1e3409a86678cce 0x1a663c386988d3b 0x1a6a501c5490c15 0x258c3a1469b92ba))) (q (q (w 0x1b5636a80ac8e87 0x182c4aec9430b65 0x283e10884f092c7 0x11524d5c9ab08a9) (w 0xd0c47f4a118ba2 0x117c1e184649427 0x28561a1860c8787 0x14442a489c90bd9)) (q (w 0x1e5447c85e8942f 0xc34160895a91f3 0x19dc1cd495b861e 0x1c741f14a198266) (w 0x19be3bf866e8e3b 0x286e3c287870ee1 0x63a385c77f0e15 0x13ea50ec08d0396)))) (q (q (q (w 0xc1c1284a1f8a3a 0xbb403a82509443 0x88c2c884fa9447 0x28960ac81888447) (w 0xa62513c26b03cd 0x9da514c1fd04d6 0x1ef405e4a2b8a6e 0x177447c860c945b)) (q (w 0x179a517c5ef0c62 0x28ce31e8a318a2e 0x28d62ab855111ad 0x28de30685d108a5) (w 0x1e1c3cb87990e4e 0x170a393c7850f06 0x502211c4290846 0x10e42644a39822a))) (q (q (w 0xde41bd80bc9477 0xe9c1d483ca947b 0x20bc499880a947f 0x16402d84fe9483) (w 0x29161d583ca9487 0x291e20584070795 0xfc24f9c5dd13e5 0x170c2e284110a66)) (q (w 0x29161dc8a449493 0xc3418581131305 0x1e564b887949307 0x25c62ea844b09c5) (w 0x1702525c3bd08b9 0x1eb2526c58b0ac6 0x15c02a87b10276 0x2184499880e8277))))))) (q (q (q (q (q (q (w 0xede1d383b690c3 0x186a499ca3f1491 0x15942e04a3f8bde 0x293e04681869493) (w 0x127221dc43b1249 0x11a43fe49258822 0x294e29d860894a3 0xf8a340c7670d01)) (q (w 0x17bc30647138e26 0x10ac2b785b094ab 0x19ec3c786ae94af 0x1b5e3b386d68d5f) (w 0x1792357c6af0159 0x17023b3c5df0a16 0x182252cc4070822 0x17bc4df8a5b91f6))) (q (q (w 0x9bc19a4a5d8c7a 0x16fa530c35714bf 0x26fa25cc5bd0972 0x21945164a638a2e) (w 0x15c02c8308945b 0x299608a84628613 0x18b2533c9ab0c19 0x18c44754a698952)) (q (w 0x1641884a6b8c7a 0x46c1864a6d80ae 0x29c649f878094df 0x29ce23884370985) (w 0x160438a87910ec5 0x1cc21d471587c6 0x29d613583348877 0xcb253bc53704f1)))) (q (q (q (w 0xb8c05e4a79829e 0x1e8c4954a7b85d6 0x19a625086689257 0xc3253ec4710279) (w 0x23e43044a7f8232 0xae247cc5ef0bba 0x1e8c37142b981b2 0x1ba638286e88dc7)) (q (w 0xa6a540c56f09dd 0x145c46b4a8384da 0x24f430c4a858a2a 0x19c12547858f0a) (w 0x193e327800e927b 0x12941f189470e69 0x3c4db868c928f 0x1a0634080ac8d1b))) (q (q (w 0x18324dbc4a90989 0x13342774a879422 0x295c2634a898aea 0x109c2594a578c56) (w 0x273e0be89ce8967 0x166a515c2bf1455 0x10a42cc459b8852 0x8b602c822c8853)) (q (w 0x6aa03cc05500f1 0xdcc31641ab884e 0x88e28f82228b33 0x10b2087c04f021d) (w 0x14c1dd442d8836 0x18e02680628777 0xec2032c04d00c9 0x107c25243b1873e))))) (q (q (q (q (w 0x161e2108586894b 0xeca2c0c4210b01 0x10842c143b3873e 0x85e02882168b07) (w 0x86210ac0510429 0x10842c2421980a2 0x26e628389b88b0b 0x2902430c86510c1)) (q (w 0x148c5114a419066 0x24a602689289447 0x26ba05dc0bb1319 0x18f450b498d86ae) (w 0x1c562108714935f 0x260a211c4231265 0x196c00749338642 0x3e32b800e8cb7))) (q (q (w 0x2b201cc65f0071 0x19ec05646578cfe 0x2b634180ac8cbf 0x39a33dc68901cd) (w 0x1acc0ef40e78d0e 0x1a0e35a81de8cff 0x77a343c6b103bd 0x1b7417c41df8d6e)) (q (w 0x1ac636f82f88d13 0xf8a17cc6e105f1 0x1cb423f43e38e36 0x11fe397847e8d67) (w 0x14c235ac7570a61 0x1d5429846b78eb2 0x1b763bd85da8a63 0x39a2edc77d0bb5)))) (q (q (q (w 0x1e8c34340e78f46 0x14c63d185308d0f 0x1ada36fc7750ee5 0x1cf423f46b78eea) (w 0xe63cb803888ff 0x19fa33dc7970cf5 0x1e5c359467f8f2e 0x1ad63cb86b48d67)) (q (w 0x1a0a36ec7970db9 0x1e1c2ed46838f0e 0x1b4e38286d28bb7 0x77a364c7050d91) (w 0x1e3c34f41df8e0a 0x197e3c7865e8d3f 0x1baa33ac7910ce9 0x1e4438446e18f22))) (q (q (w 0x1c163c8875c8dd7 0x267a327c7910c9d 0x1e4434447098f22 0x1c3e3bf870e8d13) (w 0x1a3a345c77f0d15 0x1dfc35c468f8efe 0x1af63bf86bc8d73 0x1ac238dc77f0ea1)) (q (w 0x1ce400746b18efe 0x2b639c80ac801f 0x19c21f1c73907c5 0x1be433c46718df2) (w 0x1b0637c86c08cf3 0x1b6a367c6f90d9d 0x1be437646db8df2 0x1bde37c86f68ddb)))))) (q (q (q (q (q (w 0x8a32dc6f90cb5 0xf9401143a7874e 0xe761ce802287cb 0x8a1d4c3a90045) (w 0x1f0401143eb87d6 0x1cb643c80228df3 0x8a397c87b0045 0x20bc01147399092)) (q (w 0x1d4644d80228e7b 0x8a3aac8870045 0x222c01147579026 0x1d7644980228eb3) (w 0x8a3b9c7f50045 0x220c0114775912e 0x8e44780228ef7 0xfc200fc01f07e1))) (q (q (w 0x841f84017802e 0xfc63e283f08043 0xeee20e83a10775 0xe72397c7c90e5d) (w 0x16c1d4439d8f86 0x1be602586f88753 0xfc2396c7c70e59 0x1ee439c43f18f92)) (q (w 0x1cf63da873c8e73 0x1d523a8c7e90ea1 0x1ec43ab47558faa 0x1d663ec87588eaf) (w 0x1d723bec7cd10fd 0x1eb43b9475d8fc2 0x1dd63f287748ee7 0x8a3bdc7d10ef5)))) (q (q (q (w 0x2d405d40238fba 0x1dfe31888f88177 0x272a3c3c357134d 0x1cbc05e478f8c7a) (w 0x1df2397c26704d6 0x9bc00b8791803e 0xfaa3cbc89f04d6 0x120419c47a382c6)) (q (w 0x20e42a4883c8f63 0x1f0603380de8f73 0xcca3e2c3730669 0xcda3e4c15506e2) (w 0x8a43a847a38f46 0x1223ecc5dd13e6 0x191a3eec2970526 0x1fd626284c3086e))) (q (q (w 0x7a409c3730675 0x1cb4329482f94be 0x197439d4849873a 0x65c23a84a50196) (w 0x28fc1ca83930c1a 0x1e0c49f8907122a 0x21e62f787810f1a 0x252243dc357124d)) (q (w 0x132a43fc2cf0a7e 0x194a441c43d0c8a 0x194e44088a10f9e 0x221e4648515106d) (w 0x1d72445c53b09c1 0x1292447c021003e 0x843c848938e6e 0x8400f87568f23))))) (q (q (q (q (w 0x8400f894e912f 0x23e649f86189137 0x1ce2493c2d113cd 0x59a4c1c01f0042) (w 0x267e0c7818b01fe 0x16024d3c107031d 0x1d724e5c0ad0ed2 0x53a4f3c10701fe)) (q (w 0x110422a4a1788f6 0x260e00b89829517 0x1a8c12f814f065d 0x2a3605686810d9a) (w 0x226a447c017111d 0x3d4412489b802e 0x2a4626684f0951f 0x2a4e2f085750c31))) (q (q (w 0x2a4a54ac42b098d 0xd8c49ac393126a 0x15bc2d64a978bf6 0x2a6e1d584e29533) (w 0x8b254ec5fb1525 0x25642d64a9f8582 0x2a860df881a92b3 0x1382551c5330851)) (q (w 0xd9c32b4aa583e6 0x1340984aa786ca 0x5c44b4aa9809e 0x2aae0858310912f) (w 0x15bc3134aad841a 0x1e4600b8790955f 0x1e2558c9410b59 0x11ac22e4ab3811a)))) (q (q (q (w 0x2ade2578624956b 0x186a55cc3ab082d 0x14f42d6436b86d6 0x133c2704abb8ae2) (w 0x178430b4abd8a7a 0x1af410c4abf8aea 0x2a761b18a9c9583 0x5c010801f0e79)) (q (w 0x2b161b1861a9587 0x2b0a563c2090601 0xeac02448339066 0x13941d687089587) (w 0x136422b4ac9957a 0x7d432784411256 0x15e430c44d983da 0x24aa1b4c5fb06d2))) (q (q (w 0x2b2e0f684d112e2 0x2b2a566c1eb048d 0xe944954acf85ea 0x107c30b4ad18746) (w 0x65c30d4ad38842 0xff41d94ad5832a 0x193c220845508ae 0x2b5e32f867d0e0e)) (q (w 0xdae2fd81a106d5 0x1a36220868d021d 0x2b6621f847508a9 0x2b6e0de81a1025d) (w 0x2b7616c81c30731 0x17ec56a836b025d 0x2b7e39a84a486d7 0x2b86165835f0725)))))))) (q (q (q (q (q (q (q (w 0xc02f810f0261 0x1a0438386910766 0xe52571caa90cbe 0x115a572c1bd06c2) (w 0x1292573c3a3073e 0x1a044494ae995b2 0x1ccc24b489395b2 0xff422b4aeb8caa)) (q (w 0xdc12343fd88aa 0xacc2d84aed80be 0x2bc61af839895df 0x145c16d89210bd9) (w 0x2bce38583b29243 0x1ccc34085730ca9 0xfd422d4497892e 0x2bd62d9873387ee))) (q (q (w 0xc6c1b081bd1241 0x106c21085b095ef 0x13c026813295f3 0x2bf61b1892695f7) (w 0x2bfe12381230731 0x194433e85730e2d 0x41c3b94b018c9e 0xac1224b0381fe)) (q (w 0xff45754b058482 0x2c1e56c845515d7 0x2c2610089e30041 0x2c2e03081c30269) (w 0x2c3607f8107129d 0x131a587c1ed09c1 0x7c0114b11886e 0x22b64568021002e)))) (q (q (q (w 0x25b2589c431098d 0xef42804b15837e 0x26dc5284b17841a 0x227c3c849b788ce) (w 0x119c4a888ba8f23 0x2c5258cc5ed12a3 0x7c3ba4b158682 0x2c6e45a8021002e)) (q (w 0x1ccc24b8a8b1601 0x19f224bc5ad0b66 0x2b262d68ac90566 0x1c8433e842d15dd) (w 0x2b26564854b0e12 0x2af4120824700c2 0x16cc159864c95df 0xbdc3284b018b5a))) (q (q (w 0x13ac108892b163b 0x195c3b485870bbe 0x19ea275c2b3015a 0x194409082f7029a) (w 0xd7c107839915fe 0x10b4391871f0cbe 0x17c03084eb0b62 0xb6c18d8241048e)) (q (w 0x4862ff83e107ae 0x194412282b30cad 0xe6424b80f30246 0x15bc316835d15ba) (w 0x115a107c2db0b5a 0x1c7432d844101e6 0x125e2a5853d09ba 0x83e0fa81ed041e))))) (q (q (q (q (w 0xb6c23984a715de 0x1f8c254820e8a7b 0x1b2448388b3112a 0x1b7c3c189050f1a) (w 0xc6c23485ed0f12 0x19ee2ce864b0c8e 0x5341af82af065d 0x1c7c328865f05ee)) (q (w 0xf5c030842d0e46 0x2aac099414d8bfe 0x13ac56e81c306ba 0x16cc0a68245041a) (w 0x22cc44a87e30b5a 0x1b2448387810dc6 0x1e2436f878d0cce 0x2bdc16d831b0bda))) (q (q (w 0x2bc432b414d8bfe 0x83412280610246 0x2344ef8a3d0622 0x3cc0c781890ca2) (w 0x53426e845701e2 0x7d40f6867b087e 0x209430987e5116a 0x191c16d8b150a7a)) (q (w 0x21cc57b859d0c96 0x241434987890dbe 0x1e3448386c90f06 0x201c234831b0bda) (w 0x5363f188951166 0x184564843f0241 0x1f8c0a68241048e 0x241c3c088b3112a)))) (q (q (q (w 0x1e0c349878d0d92 0xc6c2f687890dbe 0x201c2348af705b6 0x1674323861310e6) (w 0x264256899e829b 0xf8455e8b1b041e 0x1f8c29e814d0a4a 0x1b2448388b3112a)) (q (w 0x1e0c34989050f1a 0x2bdc2f687890dbe 0x20942ce864b0c8e 0x11a418d82db162a) (w 0x23b44038873118a 0x4344ee414d91b6 0x2402107c46901e6 0x2af42c342af81e6))) (q (q (w 0x15340f985ad1372 0x7c404143d785a6 0x150412c8283050a 0x2bd212cc2d307b2) (w 0x2ab412243e18aa6 0x115c0f883b289d7 0xf8438e843f0242 0x197448286c90f02)) (q (w 0x2b43b483d70e0e 0x1a4c3c486df15fa 0x197c33982590f06 0x70c4838ae115ee) (w 0xcfc1698b1512da 0x11a42f6878d0da6 0xf5c46d41218636 0x2b840e180ad0ed2)))))) (q (q (q (q (q (w 0x2bf419f8af712da 0x1e3448388b30fc6 0x1e2436f87830d26 0x201c18d84690bda) (w 0xeb458041f185a6 0x90412384e500c2 0x966169854d03e6 0x216a1ebc5730b59)) (q (w 0x2314439814d03e2 0x26420b414d91da 0x176426c873483e3 0x15f41208b07094a) (w 0x186456c88930566 0x17742fd83630c36 0x19144788b151616 0x22cc44a87e311a2))) (q (q (w 0x199c3648781127e 0x17b43c189050f1a 0xf86474831b08d2 0x1dd410680ed0621) (w 0x13660ea81ed0cfe 0x14f603082190489 0x17f42ff83ad0e39 0x13440f68acf09c6)) (q (w 0x150632e86570ca2 0x9122a9c9d715b9 0x18642a081230566 0x17ec1b18add0732) (w 0x234432288f10bba 0x1f8c1f080f301ee 0x1e0449f88b3112a 0x1a4c3c686c9120e)))) (q (q (q (w 0xc6c23485ed0f06 0xf8646d88e9100e 0x15f61b188930c35 0x2c2c16585dd0bf6) (w 0x1f8c468864511e2 0x24fc18d84691166 0x24143c686670f02 0x11a42f685fd8f06)) (q (w 0x15822ffc8e90636 0x1384271825b075a 0x194451e81ed09b2 0x195c04680930eb6) (w 0xb64165885b0cbe 0x17242ee88f105a2 0x22cc44a87e30b9a 0x96e34987e5116a))) (q (q (w 0x96c16c82cb0a81 0x1a4c45988950fc6 0x6240c788db104a 0x3d407980f7104a) (w 0x1e0c1f085ff01e2 0xc6c23485ed0f02 0x6f41cc425b900e 0x17741b543e186c2)) (q (w 0x1e343338781127e 0x136632288d086d7 0x17b41b585ff91e2 0xdae474831b08d2) (w 0x28f42c9822b0589 0xcbc47888e304aa 0x17342e385dd0bbe 0x23a2162c7e5116a))))) (q (q (q (q (w 0x11ac3fa44d989b2 0x19242fd861b0942 0x2f416284d911e2 0x249c163885b011a) (w 0x1f9445a836107c2 0x241c3c0893f0dc6 0xc6c23485ed0f1a 0x5140c7819111d2)) (q (w 0x3c407a88250312 0x534403825b06d6 0x53647688c510e6 0x96e12381d70489) (w 0x3cc07b81230ca2 0xd6432b885b0242 0x2c544b688250386 0x22543f182db15c2))) (q (q (w 0xcf436489071166 0xc6c23485ed0f1a 0xe4c1b185fe858b 0xdae2f6878d120e) (w 0xd6454785fd11d1 0xcf41b582d110b6 0x23a418d84690bda 0x53419e8ae5058a)) (q (w 0x21cc2f6878d120e 0x201c18d88c508d2 0x24344e0414d91da 0x145446d42c595fa) (w 0x536476814d06d7 0x2344254846b0989 0x7d412343e191e2 0x1f8c09044d980be)))) (q (q (q (w 0x15f2090c8b3112a 0xf842ee85fb06d2 0x24fc45987e31616 0x24143c686670f02) (w 0x23a457b85ed0f06 0x201c43984690636 0xf862ee83e08afb 0x17f625681af14ad)) (q (w 0x4cc106810b0aa5 0x150403081c3048a 0x1f8c2fe80bd054a 0x1f9445a88b3112a) (w 0x201c07b80f305b6 0xd8c56e85408aa7 0x23442a988f106d2 0x9641f0885b011a))) (q (q (w 0x3dc0c4818f11b6 0x1f8c2be80f101e6 0x1e0449f88b3112a 0x1a4c33386c9120e) (w 0x1e343c486df0f06 0x2c544128af70bda 0x11a418d88e905b6 0x194212cc80710e6)) (q (w 0x3cc07b8123159a 0x216c0e186570242 0xcf41ac8ae10736 0xb6c58a882504b2) (w 0x22543f188e915ee 0x21cc36489071166 0xc6c23485ed0f1a 0x12a44684121900e))))))) (q (q (q (q (q (q (w 0x163c28e89c684b3 0x18aa1f0c8f106d3 0x15062548913147a 0x17742ef83e111c5) (w 0x2f4046899e87c3 0x131a2a9c4ad094e 0x23c42bec4370952 0x23140a6812111a2)) (q (w 0x2c4446845fd91da 0x17ec1b1861b0942 0x24fc43983e10bfa 0xc6c23485ed0f02) (w 0x23140a68121100e 0xeec278412191da 0xf862758132829b 0x27a22fec1c30cad))) (q (q (w 0xdac09045ff80be 0x24341c9412191da 0x19ee09088408c57 0x229444287d31291) (w 0x1edc42389488cff 0x2b9c4a447079096 0x1ae40fd47359552 0x91c02881d70cae)) (q (w 0x1cd407b8123048a 0x153c29f848915f2 0x2b84305860d0aa2 0x199c48289150dbe) (w 0x1e240e189070d92 0x2bdc4b6878d0f06 0x17d423485ed135e 0x7ee1a182db0636)))) (q (q (q (w 0xc6c2fa89af1179 0x22f23fac1fb0686 0x10ac4b188b58a92 0x1fd423384a90986) (w 0xd0c325864703f6 0x1fd62ce85f505b6 0x1c2408685730cbd 0x1c8c390871f0ca2)) (q (w 0x4362d985ad085a 0x24024ebc4d1161d 0x10842d549e9899e 0x2bb41d94a578836) (w 0xe8c1cf8452951f 0x123c2a786089557 0x27a64f484de955b 0x206c07f81070ef5))) (q (q (w 0x1c6638c8494957b 0x18623fac7f50cf5 0x2372564c5dd06c6 0x2b3646b88c90c8a) (w 0xc9c22b836115c5 0xc6c58585cd0b96 0xd644284acf88d2 0xd6442b4ae39036)) (q (w 0x2b245664aef9042 0x2bc62fa85270a86 0x22ac5648645116d 0xe6a57ac4211142) (w 0x2c3e16c8af78386 0x2c463e788811291 0x2c563ed888d1291 0x2c7e3f388991291))))) (q (q (q (q (w 0x186c43c87bf128d 0x191458f85dd06c6 0x2bd45878b11162a 0x100c2448af115ca) (w 0xd0c570860b0c1a 0x1e0449f831b0bea 0x1e0c48a878d120e 0x2bc621f8452928f)) (q (w 0xc6c23489470bd9 0x1d7e1f1875e95eb 0x19144634b218abe 0x179c2ee8b239176) (w 0x149c5648b22964b 0x24543058781127e 0xd0c2fa8b250f06 0x17741b18a3e9647))) (q (q (w 0x11d445d8645118e 0x19742018b230e3a 0x2b94587860b0c1a 0x1f2c2fa834315c2) (w 0x1e0449f889d10fa 0x1e0c48a878d120e 0x2bd4460831b164a 0x14e23fac67b0fea)) (q (w 0x15243ff4af584d2 0x17d43c189150c16 0xb644a44b238686 0xe541c9852715aa) (w 0x20242ee83631592 0x1ff459188030c8a 0x182c30684030912 0x24fc483891515c2)))) (q (q (q (w 0x17d43c0878d0f06 0xc5c3fb87ab0fe6 0x12a422e4b238686 0x29442ee880912f2) (w 0x25e62f685e708ce 0x27da591c3171646 0x1a4c48283af03ea 0x1fd459187fa964b)) (q (w 0x15cc32e47f58cf6 0x1c8439281bd0e12 0x2c2c086842d13ba 0x1b7c2d685b30cce) (w 0x1b2416d84d90f12 0x1e0c34989d70f1a 0x436234831b0bda 0x114432d852d0e39))) (q (q (w 0x13644eb810d01e6 0x1e0c349878d0d92 0x1e2436f82db0b5a 0x436234831b0bda) (w 0x15ce38487210859 0x1eec086c10d10d5 0x12243f8886310be 0x1e0c48a8609155a)) (q (w 0x1fc4234831b0bda 0x1c2c4eb83b29647 0x3cc38e87170cb6 0x114c22a803507ea) (w 0x174430285f10be6 0x218c42f87bb1646 0x16cc3c18693120a 0x17b43c486df05b6)))))) (q (q (q (q (q (w 0x2c8e3f884690636 0x123c0de82b51291 0xe6c1c985f10be6 0x2c9e587860b0c22) (w 0x1eec16d85ad1646 0x1e34483886310be 0x1e2436f8783122a 0x1fc4234831b0bda)) (q (w 0x2ca611484fa9647 0x2644a7815b1135 0x2c340c781890126 0x14745944b2b90ca) (w 0x15ec597c86d165b 0x1b2c33e4b318ade 0xab456d825d1667 0x2cc435a86170c32))) (q (q (w 0x1eec29284cf1656 0x63a35ac84510c6 0x2cc6586894f0126 0x2cba59ac1bd041d) (w 0xd9430c856f0afe 0x3845988b350cfa 0x1ad438e87090cb6 0x217c3dd8b0b164a)) (q (w 0x199c3c0893f10c6 0x275c2ee88450f1a 0xc6c2f687830d26 0x11444f446b588d2) (w 0x275c35a80f301ee 0x1a4c431885f0f76 0x11a418d85ed0f06 0x21a432286b590ea)))) (q (q (q (w 0x24543048489091e 0x17b43c18b2310de 0x27a63f884690636 0x115401a83ad055d) (w 0x18142f885f309be 0x275c4f485cf0ba2 0xd341a5880f10d6 0x2414431885f0f76)) (q (w 0xc6c2f687830d26 0x19ec43387f108d2 0x191443442af8fea 0x26cc597c87513d3) (w 0x2cd419e82ae966b 0x245433d8b2310de 0x11a418d85ed0f06 0xabe3fa87f110ce))) (q (q (w 0x4bc11a819f0731 0x9840de8687026a 0x23451682a50e6a 0x2cc40c7818902a6) (w 0x1b3c32d81d5161a 0x10fc22084dd0e3a 0x116c59285d90baa 0x217c3dd8b0b08aa)) (q (w 0x986422890510c6 0x21d42c58a3d0c59 0x135c250892b0bba 0x10fc44d84530d66) (w 0x3c38e82f908e6 0x1eec43287bd0cb6 0x3e482886310be 0xbe638b870f0775))))) (q (q (q (q (w 0xee4359c46b0799 0x77428e886d09e2 0x177421b8acb0b7e 0x16344f488750c92) (w 0x2cc40a98a7b145a 0x3c0ea84d11656 0x1e0448888650f7a 0xc6c2f687830d26)) (q (w 0x3cc435853b08d2 0x514046886701ee 0x24c04c83b70312 0x24c03c80f1031e) (w 0x984078818f011a 0x15242a1855510de 0x181c407884510d6 0x19ec1a6834b0c06))) (q (q (w 0x1e3433389070f02 0x11a418d85ed0f06 0xabc3fa87f110ce 0xb2c1b2839293d3) (w 0x6f41b383949597 0x2cd65658b239292 0x1224434864510ea 0x2c3c431885f0f76)) (q (w 0x2cbe5178b2e966f 0x150c2aa886f166e 0x17b43c689070a92 0x211259cc31b08d2) (w 0x2ce44354b3b8a8e 0x1fc4433867b13d2 0x203a4f4c2af0fea 0xe6c42281bf06b2)))) (q (q (q (w 0x2ce619e82db0aa2 0x203c59b83591675 0x21bc19e84930806 0x2ce44378b2f1672) (w 0x19ec15789e9067a 0xc6c2f6878d120e 0x1fd43f8886708d2 0x2454509867a855f)) (q (w 0xc6c23485ed0f06 0x17642208a788feb 0x2c442a188c893d3 0x29e624784891142) (w 0xcac597c38b0269 0x19440a7805f15da 0x115c49582f505ee 0x195c34086a313d2))) (q (q (w 0x11a418d8aa9159e 0xbd419649e98dc6 0x195c3288145159f 0x3dc40e87d30312) (w 0x150c4f480f101e6 0xf741ef85290a56 0x124c30386e30bea 0x1502576c48f0912)) (q (w 0x15f44554b378b1e 0x24143c686670e6a 0xc6c23485ed0f06 0x97c1c5832a8afb) (w 0x2c57d86cf048a 0x252438e804d00a2 0x189c2c985529673 0x63c0468a3d0c52))))))))) (q (q (q (q (q (q (q (q (w 0x2ce443b87c30aa7 0x252243bc189028a 0x21dc59dc7af1022 0x154c40a4877962a) (w 0x21dc20c87c71156 0x17d4576857d01e2 0x124c0fd86670d92 0x2b9453c848f0912)) (q (w 0x1e344838b0f15c2 0x1b8c3c189050c0e 0x11a418d85ed0f02 0x19440a78ace83f7) (w 0x1a8c4f480f301ee 0x1a04294852b0a86 0x211c38384198cae 0x1b8c2fa884b0f6e))) (q (q (w 0x123c24484930c0e 0x204420c8b3a8aa7 0x7ec1ac88150f5e 0x2c3c5708ae50aa6) (w 0x241c3c086e30bea 0x24143c686670d92 0xc6c23485ed0f06 0x123c24484930c0e)) (q (w 0x1c5c268865083f7 0x1fd415781fa8833 0x1efc43c41fb8cf6 0xd8c0c481451672) (w 0x1cd458f80f10bba 0x1e0437185f51676 0x1e0c48286670d92 0x2c3c24784890926)))) (q (q (q (w 0x1e344838ae515c2 0x15f618d84690bda 0x212e2108ac9116d 0x2b845728aed0af9) (w 0x24143038907161e 0x1e3436486670f06 0x17b43c0893f1096 0x15f62fa831b08d2)) (q (w 0x2cec43bc5271591 0x212c2be8359104e 0x2c3c5708ae50aa6 0x241c3c0893f0bea) (w 0x24143c686670d92 0xc6c23485ed0f06 0x123c24484930c0e 0x7ee33d87f503f6))) (q (q (w 0x154e07f81070e59 0x19fa2beca070481 0x241c5878ae115ca 0xc6c23485ed0f1a) (w 0x123c0fd85570a8e 0x19ec3fa86070912 0x1fd62c5862483f7 0x19ec2fa81fb1429)) (q (w 0x11a42f68783122a 0xb341eb41fb8636 0xf5e26784de859b 0xca24f4c2ab0e29) (w 0xd1c4974a078326 0xaac1204a158bea 0x110436e4a798566 0x10ac2654acf85ee))))) (q (q (q (q (w 0x26bc4b184671176 0x17d416d88bd0a92 0x22fa576c3430636 0x17742ef88c7166e) (w 0x13623e6c7cd113e 0xbdc328805f165e 0x227e12f832b065a 0x2cbe17a84d10db9)) (q (w 0x3e401a803309c5 0x227c19685d705ee 0x22ec3e68b2f04be 0x2524246847708f2) (w 0xc6c2fa85430aae 0x100c349834310fa 0x2b436686570d16 0x1df2019c7cb113a))) (q (q (w 0x22f201ac10701fe 0x1b243c086e30066 0x2454305860d0cce 0x2c3c57085f50f06) (w 0x2c643c6890715ca 0x254418d83431182 0xabc33d8aed1182 0x26bc3ff403383f6)) (q (w 0x3e618b83430bea 0xe520fdc5430ffd 0x25da196c361140e 0x1eb418885410236) (w 0x914404820d0ff2 0xe4c062835d06c6 0x252405f82d90736 0x1ff418b8ae10f56)))) (q (q (q (w 0xcaa23bc7f70fe6 0xe5417a825f0326 0x11dc1b0832d124e 0x1fdc3f9871d0d9e) (w 0x200c0fd831715c2 0x241c3c086e301f2 0x1224305878d0d92 0x1e0c48a860d091e)) (q (w 0xd0c2fa831712f2 0x177456240f98ff6 0x26dc26288090942 0x24fc3fe80f908ce) (w 0x17d418b89790f02 0x19ec15780330ff6 0x3e62a4886a8067 0x2ab430484890219))) (q (q (w 0x218c42f87bb0cf6 0x11a42f68783122a 0xcc3f8831b10ce 0x21ac4eb865a821b) (w 0x3cc07b83f50e3a 0x17c42f9845508a6 0x16cc08685d10c0a 0x217c3dd82db01f2)) (q (w 0x1e0c349890510c6 0x11a42f687890dbe 0x19ec3f8831b10ce 0x754007410d8066) (w 0x18a2007c7f108d2 0x1ef42548913147a 0x7ee01982af10ca 0x1824244848f0d6a)))))) (q (q (q (q (q (w 0x1e0c407886b122a 0x219c234831b0bda 0xcb6019867b0fe2 0x29ec2c684370b81) (w 0x2cac5988153145a 0x2640468145001e 0x3cc07b818f0312 0x14ec303826101e2)) (q (w 0x21ac19685430aaa 0x21943de82af10d2 0x1e3433389070f02 0x219c23485ed0f06) (w 0x203c19e87f10636 0x19ec1a58845069a 0x3e019810d10de 0x3dc43589d71205))) (q (q (w 0x180c22a845301e6 0x174430285f10be6 0x217c3dd867b001e 0x1e0c349890510c6) (w 0xc6c43384690bda 0x63a007c0330fe2 0x133c552410d811a 0xabe2a1886a84c3)) (q (w 0x21aa196cb0f1669 0x21d40fd886f135e 0x217c3dd82af065a 0x182c3c6890710c6) (w 0x1834434848f0912 0x17b43c18915001e 0x219c3f8831b08d2 0x21aa157c0330cf6)))) (q (q (q (w 0x16b2196c8450aae 0x21ba23bc2db164e 0x1eec434847703f6 0x1e0c48a886310be) (w 0x1e3448387890dbe 0x3c43384690bda 0x17bc43a87f10636 0x3e019867b055e)) (q (w 0x152443781fb10d1 0x3c2f7887510d6 0x3e019867b055e 0x163c44386450a81) (w 0x229c3ea88d511ba 0x24ec2f485dd11ae 0x145428785170f32 0x2b32019c4690636))) (q (q (w 0x11a418d89471382 0x10dc2c785ba83f7 0xabe28188d5110e 0x11de40f80ff0eb1) (w 0x149c4e08a711591 0x22141578b2111ba 0x14ec46b81fb114a 0x18343058489091e)) (q (w 0xd0c2fa827b0066 0xc6c28a850f0a2e 0x145c0fd403388d2 0x7ee33d800f0a2a) (w 0x23544438b3711b9 0x11e62ee88a70faa 0x1e6449d85418bd2 0x143c1a185f50c16))))) (q (q (q (q (w 0x2c42301c31b0a2a 0x145415746059142 0x2172157c53b0a1e 0x2c7a345c70710ee) (w 0x212c34582c50a8e 0x17d45878ae115ca 0x24fc48382af0636 0x180c2a087810f1a)) (q (w 0xc6c1a18489091e 0x143c28b88d708d2 0x11e446b42af8a2a 0x11a43cc893b0bd2) (w 0x145c1a1860d0636 0xabc2fa85150a1e 0x19ec007803303f6 0x22f400785150ffe))) (q (q (w 0x1c72019c00f0a2a 0x19742ad85470912 0xabe2498a2e83f7 0x3c28a803310d5) (w 0xce4a2860c801f 0x51e0a381b902e1 0x25ba0dcc2db1271 0x41c23b42c58232)) (q (w 0x155c5524477903e 0x182c4a185aa88f3 0x242c3cd860a8a83 0x1a2e23c85570c07) (w 0x26cc35ac9430b59 0x185c4a085aa8d9b 0x1eb64a286108d9f 0x1ef617584351491)))) (q (q (q (w 0xc3a3e6c27503cd 0x151413047f9863e 0xf4e21b83d284c3 0x13b410986850775) (w 0x19d433e454589de 0x5c40b9819b010a 0xb9617682e48d0b 0xcda425c1e504ed)) (q (w 0xaec425487782b2 0xe5c48b860a9097 0x285244fc2d70aa2 0x229e07a84931356) (w 0x242e10381ff129d 0x6fc22a8931025d 0x1d1e3a384ec9263 0x4d249cc54d0b59))) (q (q (w 0xb1c12549458472 0x17e44a4494780ba 0x9764eb825c92a3 0x20a4a8c5f712a1) (w 0x13b24bbc65f0ce6 0xe4a4bcca930b9e 0xeac26f49ab8696 0x1792503c3cd136f)) (q (w 0x29262e485cf14b6 0x13ca52dc5051511 0xdf2279ca930e96 0x2522310c6210586) (w 0x15c44a4474b8a86 0x17c43054a898af2 0xb3c43f8949158b 0x2b1629f8ac49593))))))) (q (q (q (q (q (q (w 0x2bb61b283671291 0x13ca4aec95d0c21 0x17cc30644f38aea 0x2a4c2ba8ab09623) (w 0x2c7e24489489633 0x2c9e07980f70c9d 0x16b2558cab10c31 0x2cc64358b2b8a92)) (q (w 0x2cd62a181ed1201 0x21fe16e854f10fd 0x2c6259bc7431365 0x151c3054b398a0a) (w 0x143c2f34b3d8be2 0x19143124b3f8bbe 0x3242d94b418952 0x104c04e4b43818e))) (q (q (w 0x21b2209c189030e 0x2c34435821f0a0e 0xcf4438824d0602 0x80c1a6880f0a06) (w 0xba418e834b108a 0x21aa5a2c34b108a 0x21c45a2882b0a2a 0x21c4288886a968b)) (q (w 0x2d165a2886f168f 0x21ca5a4c2e913c5 0x16244e34b45968a 0x2d362c78b409697) (w 0x21c42f6863f10e5 0xaac15384ee969f 0x2d4635e8656854f 0x50c09f81a705c9)))) (q (q (q (w 0x2d4e190822504a2 0x13825aac51105bd 0x23ec4d9473f8e7e 0x90436385ea96af) (w 0x12362468b108d8f 0x17aa20cc4cf0831 0x1cfe2e685d70e7e 0x2c4622b85d509bd)) (q (w 0x2d662f885430c15 0x2a0a5adca110c11 0xb040f34a838ac6 0xef427f4b5d857a) (w 0x6944e24b5f8a42 0x2a5e31d8a96938b 0x27f240bc817112d 0x3541274897844a))) (q (q (w 0xfc1db424f849a 0x1e4c1c388f896c3 0x17842ba89b30d9a 0xec0a048f98bde) (w 0x8a41874b63827a 0x2d9e253862896cb 0x13ba5b4c07504a5 0x25aa5b5c4cd0a0a)) (q (w 0xd641804b6d922a 0x133428284e096df 0x9da5b9c54916e3 0x1b6c38e4277857a) (w 0x152459b8b728db7 0x2dd616b884e966f 0x20725bbc34b12d5 0x18b25bcc75501fe))))) (q (q (q (q (w 0x15243664b7b9456 0x17bc2a48b388d9b 0xd942bf86189673 0x76c10a457f8bc2) (w 0x15ec29886bd09ea 0x17bc4a486570a86 0x2df626685e11222 0xc2c488820d16d5)) (q (w 0x2ce42d6835d0eda 0x17842ba85490a0a 0xc3c0d9862096ff 0x188611284fb0616) (w 0xc3a5c0c5511365 0x8141294b83844a 0x2dca5c2c2e700ce 0xc2a301c5490c06))) (q (q (w 0xc3a5b9c22106f2 0x28da5c3c05700b2 0x16aa51bc905122a 0xdcc31347478e8e) (w 0x20740838b789713 0xc3c0d9830a9717 0x2db65b688068367 0x2e361ab81590319)) (q (w 0x18425c7c11908c9 0xdbc1854b91922a 0x154446d4b938442 0x24f6102893c972b) (w 0xfbc3d182770671 0x9de0b1801d0026 0x37c20b817902c9 0xa3c1458293066e)))) (q (q (q (w 0x2240098047007a 0x6e618a81b88027 0x22e4010801f0ea1 0xa3e13783388517) (w 0x24c2149c2670669 0xb6c12047a38926 0x79411649318a1a 0x22e400b828a972f)) (q (w 0x24c0ac87508517 0x22e61ab818f0312 0x95e2fa8257065d 0x5fc1978255053d) (w 0x22c44474b99828a 0x2196432889a911f 0x2c0a426c84d1305 0x14745a5489b8206))) (q (q (w 0x2ee05880ba9163 0x24f24c1c63b1539 0xc54585493d85ce 0x2c0e18a8b0e953b) (w 0x2ce2585c5651691 0x18cc59b4b0f8c66 0x2ce623789ba966f 0x256a12bc2f504ad)) (q (w 0x205459d495b970e 0x248618b89209677 0x1a3258ac8ab1629 0x18cc366468d809e) (w 0x212637c88488d9b 0x227a584c3591611 0x1084544489f8c82 0x2d2628f8b529513)))))) (q (q (q (q (q (w 0xbe247cc63311f1 0x107c58342f9883e 0x2d2e20f8892960f 0x2b5a580caf91601) (w 0xb745644ad795ce 0xbbc05982f29593 0x15a41f4856c85df 0x9de00c827685e7)) (q (w 0x1a321f4c6431241 0xd2c44f43a38746 0x15b607a87a28ad3 0x2c1a17cc3a105f1) (w 0x14458043a195ce 0x1e8e3208ac88d1b 0x14e244fc15d0909 0x162613785630b12))) (q (q (w 0x24862b285631635 0x1dd2513c1fd144d 0x712564c2010412 0xaf41be41c58d5e) (w 0x1abe0d9830b03ce 0x43a580c63f0bcd 0x2892348c6810d22 0x289607e8355039a)) (q (w 0xa7a583c15d066d 0x24545ad4b5384d2 0x2b43b44b5b920a 0x186c15a86169737) (w 0x2e7e04982a2973b 0xce25d0c155030d 0x99414c4ba384ea 0x25662ba8958974b)))) (q (q (q (w 0x2c92545c0f31515 0x5744c74b2581ee 0x19144734ba786ae 0x182a5d4c8ef119e) (w 0x15242724bab8b8e 0x20f4282883a975b 0x144c46f4baf9072 0x143446b4bb18a12)) (q (w 0x2ebe5d78bb111aa 0x23325d8c01b1319 0x20ea5d9c83705b6 0x20e441e8843161e) (w 0x239c2a488ec976b 0x7a42704bb791b2 0x2ee614f82990a76 0x6c51482e71315))) (q (q (w 0x28a65ab89be9317 0x37a513c21f144d 0x8a40f349f993f2 0x1b7c2d6857511c6) (w 0x144418b85e70f12 0x1f244c54b578bba 0x236c4788b571082 0x9ac5d882a10a76)) (q (w 0x2d5e163820106ae 0xa62560cac1154d 0x9ac5d88b570402 0x119c0a14b5786ae) (w 0x9ac3e28b569777 0x8041504b5786ae 0xd5c1358bb1177b 0x2efc49088e8977f))))) (q (q (q (q (w 0x2ef25abcba716ae 0x9ac5d383571242 0x190c4744bbf9762 0x23b45ab8bbf1783) (w 0x22f428a88c296af 0x79a5e1c835177f 0x2f1613582290402 0xbc25e3c4890cfd)) (q (w 0xade14c81e7056e 0x144c0fa83af1759 0xfdc23a860485e3 0x297430d857915aa) (w 0x282c29288d30bde 0x1b7c1cc85b30b5a 0x1e343c4893f120e 0xc5c3ec8b010f02))) (q (q (w 0xb6c3208015003a 0x23bc5bf88e087ef 0xc044e783f711b2 0x2fc3e283030c8e) (w 0x79c15b80d901ba 0x5541ae82010532 0x14ec13583570672 0x158c5d782db0c82)) (q (w 0x5544c58a7516ae 0xd5c5d8826b0672 0xfde5e28ba70042 0xa6416387c51769) (w 0x2eb6100835d04d6 0x2eb25e4c1030601 0x29d45ab83f7178a 0x9ac19c81551316)))) (q (q (q (w 0x842b183571762 0x19a426343f7974e 0x273c59f88cd0f02 0x239c2f786350bba) (w 0x23ac32388df0602 0xd743e282290606 0x79c1fb8b57107a 0x262c2b182b701ba)) (q (w 0xae4010833902aa 0x9ac5d881e90532 0x6c1ab8ba714ea 0x19a618b88e6856f) (w 0x262c1fb883d056e 0x2ec4135833902aa 0x2e9c010856306ae 0x13842e48b00856f))) (q (q (w 0x1b0c33186930f12 0x79c163820d0482 0x239c54282010532 0x235c41e82b70cd2) (w 0x5544c58b5707ee 0xd5c5d8826b0672 0x2e9c01085630a76 0xd5c1358bb1177a)) (q (w 0xb1c53d8bb4856f 0x6dc50588ca87ef 0x238418b89f312ae 0x198e2f78b1911aa) (w 0x255c0db8a0b11a5 0x2374477831713e6 0x6dc1cc46638cc6 0x1e3446689071416)))))))) (q (q (q (q (q (q (q (w 0x23ac47385e11602 0x198e331866911be 0x29ac334c64111cd 0x104420486470cc6) (w 0xa8416383f70a76 0x6c5d782010532 0x262c3e282b716ae 0xd5c5d8826b0f92)) (q (w 0x29ec2b2829e87ef 0x255e4ac8b708cc7 0x26fc4acca1b0b59 0x20ec41e883f0aea) (w 0xd7453a498b9086 0xadc3e4866307ee 0xd5c00d826b1762 0x20f454288e6856f))) (q (q (w 0xade5e282b687ef 0xd2c4d5891712d5 0x2f40aa84128f93 0x104e15b801b002a) (w 0x282e0d98b930179 0xc5c31f89c9167d 0x29ae18c83929393 0x25d628389751371)) (q (w 0x26aa5abc2d51291 0x8145cf4ba7922e 0x149c2528616973f 0x21dc18280ee975b) (w 0x109c55a4bb182b2 0x179a212c8a3084a 0xd2c34544279276 0x228e26886868d17)))) (q (q (q (w 0x86255ac9d70431 0x11ac2614b5196a2 0x2ef62a8860a976b 0x6325e5c2db0725) (w 0x18425e6c1070126 0x177c47e4bcf8a9e 0x2f4e2d4839297a3 0x2a9a5eac31d0601)) (q (w 0x144c5524bd78d7a 0x144c2704bd98a9a 0x2f662e48bd897b7 0x35e06b80dd04a1) (w 0x37629083bd09f9 0x264c3ae4251844a 0x12cc22f4993927a 0x23d621288f497bb))) (q (q (w 0x1e1a05ec4250179 0x10940d44787884a 0x24b6212892c8353 0x256a4c6c4251319) (w 0x109453d495b884a 0x24ce212893294f7 0xae251ec4251479 0x109401042b9884a)) (q (w 0x20be212882e8043 0x5a00fc425003d 0x10945844017884a 0xb9621282e49613) (w 0x27125a4c4251691 0x109433149c5884a 0xade21282b68cc7 0x282a209c4250825))))) (q (q (q (q (w 0x163c27d4425884a 0x282e32088cc89f7 0x280a5efc35d0c51 0x2f25f0c5c70c82) (w 0x189c2588be38b26 0x25b2258ca3d0c52 0x1e0c2f64be58a2e 0x2fa6085813297cf)) (q (w 0x16ea5f2c2db17c9 0x23a25f5c58f0a3a 0x11ac5254bed8c8a 0x2fbe07881309497) (w 0x7c01080170eb1 0x5c010877a97e3 0x33c0e94bf3803e 0x69e0c4818d034e))) (q (q (w 0x14025fac3731329 0x163c27f4bf78b2a 0x29fc3ae4bf98a3e 0x2ff650e878697f7) (w 0x182a5ffc52713d1 0x1cc05e46b58d6a 0x8ac08980bc9803 0x2e1c51e830b061a)) (q (w 0x2e1c51e89329807 0x2f451e8a6e9267 0x301e11484fc980b 0x10ea5fec35717f9) (w 0x1d7221dc2eb0396 0x24f649e82e71322 0x172426f872b08b1 0x126458d472b8b96)))) (q (q (q (w 0x7c01087549323 0x7c3b94c09802e 0x3036205849c9817 0x2d42607c4af0c59) (w 0x55405e4b5180a2 0x304619a833704ce 0x18b25e0c63f1781 0x2732609c59706f2)) (q (w 0x18fc4684c15856a 0x5c0108c0a982f 0x30660ac80ee9817 0x306e01e8047079d) (w 0xc7411281ff0d5d 0x4645ee80ee983b 0x7fc103875c97bb 0x3bc2598b8e983f))) (q (q (w 0x5640c344b38232 0x1e1c3ae81cb011a 0x1e1a610c7e1056e 0x1c5430b4c23970e) (w 0x8246104b9d973a 0xd0c180885910e2 0x40c18f833d0696 0x4143ae4c2191da)) (q (w 0x8945044c2581fa 0x83416386c69413 0x30a64f48398984f 0x1df2615c90d0bd9) (w 0x7b43284c2d8126 0x133c29384e0985f 0x6ec0e086569863 0x30ce16c8aa68caf)))))) (q (q (q (q (q (w 0x214212fcb3304bd 0xb441cd4b3396ee 0xaec1164c35862e 0xcd261bc311066a) (w 0x2f261cc31103ca 0x293e00c8159149e 0x1cf2600c0551801 0x29c44e04c3b8022)) (q (w 0x30fe61c8c36987b 0x712062c0c50389 0x31061c9839505b2 0xc2c5cbc2bb172d) (w 0x2a7c1864c43866a 0x29ec1514a9f861e 0x2a7e0888a9e988b 0x18562e7861509dd))) (q (q (w 0x4e603881cb0271 0x311e0ff82070ef9 0x3ee08080fb0ef5 0xd4c4688b331191) (w 0x25843bd4b338602 0xb9c05e4c49820a 0x7f60fe824b05c2 0x2e42625c7950c19)) (q (w 0x23625c8c7830a92 0xd2461a4c4d899a 0x4f4069895a989f 0x314e08a8c51827e) (w 0x11e6266850908f1 0xe6a62ac1110eb9 0x2b2c32b83951866 0x30ce18f8c528caf)))) (q (q (q (w 0x17bc1a6857f10f1 0x45418688d106ba 0x1e0449f87cf1142 0xc7c081881b167e) (w 0x30cc31c8837062e 0x216a619c46f119e 0x2d946124c5786a6 0x316618f811518a6)) (q (w 0x3f462dc1050751 0xabe1a682ae98bb 0x11bc61989bb1195 0x2a5e16d8a969377) (w 0x2f2619c2db16fd 0xd7430d4c5f86de 0x44409f4c618942 0x258462d4c6381fa))) (q (q (w 0xc8408a8c5308c2 0x13bc2e78abe98b7 0x316a632c911127e 0x11bc4dd832118c6) (w 0x26ee46989bb00ee 0x61c02484811819 0x138a240c093031e 0x3340e24c0d875e)) (q (w 0x319e16889aa98b7 0x31a62f78aad1511 0x2952635c1550311 0xe4a636c34d1232) (w 0xe62637c2d10692 0x1582638c2d90382 0x257c1d6875f8ebe 0x8243aa4c7392ea))))) (q (q (q (q (w 0x914582806298eb 0x7d60fa8c0c960b 0x1cf24c0c2011301 0x138a606c0fd020a) (w 0x7a63bc4510832 0x2b1a63cc159051e 0x6bc0b24ac7820a 0x31f6036804898f7)) (q (w 0x187430d85f91511 0x31962ba8c6498ff 0x320642d83431089 0x31ee19a8c7b0671) (w 0x2b4644a85ef15a1 0x26414887b10939 0x187224ec1870312 0x2f22641c421083e))) (q (q (w 0x80c1804bc98406 0xc8c5e48822990b 0x321e07883009793 0x15d4488893f12f1) (w 0xcf4642899892f3 0x3224081881a9913 0x322619188d1069a 0x2dba645c2690179)) (q (w 0xe042be4b6f8206 0x24c3b9457d86ba 0xe62646ca4f031e 0xe824a3c135128e) (w 0x192647c5d10bee 0xb7a648c64f0cda 0x17c09a46d58daa 0x1e1c175887a9927)))) (q (q (q (w 0x31b62498c6c992b 0x325e31a881b1542 0x149c302c4890c09 0x2cf45ab4c998806) (w 0x7fc103877296af 0x166e15f859a9937 0x17e41a886ed0e39 0x24aa376c5fb0bee)) (q (w 0x9c4bb40e581ca 0x3fc083873c92ef 0x32764058829056e 0x327e07f81070045) (w 0x8a650c07d02e5 0x16fa651c20703fe 0x12cc5ee83c1077e 0x29e40918b4a877f))) (q (q (w 0x26c45a543c1848e 0x145c28789ca8967 0x272e11f82470566 0x48c575caeb1421) (w 0x17442fb85f91396 0x226a5eec61b0c3a 0x1dd2652c301056e 0x8743574ca7820e)) (q (w 0x32ae15b89e69953 0x324a656c11908bd 0xadc5bc4c9381ee 0x1a425bcc81d10a6) (w 0x32ac4114691809e 0x4464a4cab90b2 0xadc29d87b90e7a 0x202c414877f10ee))))))) (q (q (q (q (q (q (w 0x32be189831d107e 0x2012658c9e71045 0x23b2659c315062e 0x210265ac8070632) (w 0x329c4124cb7863a 0x32e63358064994f 0x1840ee86b1154d 0x135c36382471256)) (q (w 0x18343bf84530702 0x17bc1b187cf1142 0x24143c686c90f02 0x23244b880f3122a) (w 0x1e0c349822f110e 0x18d43fe83150bd2 0x184c4dd8a5111a2 0x123c2448c768d63))) (q (q (w 0x1f3c45080f30d62 0x221c59286931102 0x17a43c188c9045e 0x234431a87fd062a) (w 0x1ac630989bb14a2 0x1834348838313b9 0x150c27049719516 0x25c42448949099e)) (q (w 0x1ac454e89f7075a 0x1f3c45088871192 0xd9c1b2822f1102 0x24143c686670bde) (w 0x17a43c189150d26 0x234431a87fd062a 0x1ac630989bb14a2 0x2c0c59e848f0c09)))) (q (q (q (w 0xc544cc8851145e 0x234431a836706ca 0xb4424980328c0b 0x1ac635888ce8067) (w 0xeac0c780d30091 0x11045458457090e 0x2fc33e8653164e 0x7b443b87870ef6)) (q (w 0x221c464898d164a 0x228440d82b7157a 0x1ff444087cf0fa2 0x233c52881e9045e) (w 0xabc4684653920a 0x1ac41b383650ca6 0x1ff418a85e90f06 0x21a44678a510c72))) (q (q (w 0x184c4dd835d06c6 0x1e0c48389150c0a 0x294431c85e90f1a 0x26ec3fe8315119e) (w 0x17bc01946058c26 0x214440d8aa10c6a 0xcf41a9835511a2 0xc541b188690c0a)) (q (w 0xce30989bb0ffa 0x69e0ac81a701dd 0x6dc1cc82c7077d 0x8243bd8159093a) (w 0x14ec2a488cd192a 0x1ff418a87d10c26 0x233c15b856f0c72 0x158c5f943bf9192))))) (q (q (q (q (w 0x3645d982a30f7a 0x5740db81d30732 0x24c5e6818f02aa 0xadc0d3877b0412) (w 0x121c1df877e81b3 0x8bc15b8abd01b2 0x233c31c87fd062a 0x3662b786130c92)) (q (w 0x2b2c5818c990c15 0x21a41a18a2f15ca 0x325c157861901b2 0x1e0449f80330bde) (w 0x1e0c48a878d120e 0x18e43fe83150bd2 0x184c4dd88cf14a2 0x234206cc85111a2))) (q (q (w 0x1e3448380d918ce 0x233c52886390bd2 0x184c4dd87fd062a 0x325c46840d98066) (w 0x70c33e41a786b2 0x18e431585e883a7 0x214416888cf14a2 0xcc06c833d034e)) (q (w 0x184c4dd87fd062a 0xabc4f58abc8067 0x21a418e8b3311a2 0x18e4101835d06c6) (w 0xadc55e8bd481b3 0x1e0c48a80d9192e 0xc6415786390bd2 0x233c4dd8a510ffa)))) (q (q (q (w 0x20dc30988510406 0xaac36a43bf8066 0x122443f80cb093b 0x28bc3058393072a) (w 0xefc434834315ca 0x1f3c45085ef0c32 0x241c3c0893f1102 0x1e0c48a80d90f1a)) (q (w 0x1ff418c86390bd2 0x214446789bb14a2 0x23443098033106e 0x18e45bb88c881b3) (w 0x17a43c1891511a2 0x233c52883190c72 0x36430989bb0ffa 0x1ff418c88ce81b3))) (q (q (w 0x69c1b18868877f 0x24a409541a786a6 0xb5403f830d0216 0x199c356839b02e6) (w 0x3d4306879f120e 0x2a8431a85ef0926 0xd5418e88d11036 0xd8c1b2836710d2)) (q (w 0xcf441b88a106ba 0x2d5a302c1a710a2 0x24544d58ae50592 0x12243c68783120e) (w 0x294451785e9091e 0x325c1aa8869119e 0x22043e788a10c6a 0x18140d38851067a)))))) (q (q (q (q (w 0x1ff401980d9077e 0xce46886131376 0x2e145bf85231005 0x6b43b98801017a) (w 0x26743ff80e9044a 0xc341858b9313d6 0xc243f682030602 0xe1c3f887ef1966)) (q (w 0x366189835d06c6 0x1d740d3c1110619 0xe1e42c82090402 0x44c0f283eb02c9) (w 0xc341858337066a 0xc241808103020a 0x80439e43bf834e 0x1ce2302c8290412))) (q (q (w 0x181410181ff040e 0x69c1c383170c0b 0x87441543878626 0x21c44a7830b062e) (w 0xe1c18083bf020a 0x3641c3c313034e 0x1fba06cc36306ba 0x27d2324c7f106a6)) (q (w 0x364324835d0626 0x315c43940d986c6 0xd7406c8807070e 0xfbc0b240d986c6) (w 0x6b410e884b1136 0xcdc19a87ed01d2 0xc04659830d0616 0x27fc40043878626)))) (q (q (q (w 0x155c3cc87411372 0x20143f687ff12d6 0xc4c1c381e91966 0x1fc413d837f06ba) (w 0x11040a8438786c6 0x1141e9447d88fa 0x2a4440043d38076 0xeec185820d044a)) (q (w 0x115422c85e30766 0x1c2c38786a108fa 0x20403e8aa70cfa 0xc4c0b9817100fe) (w 0xd9c1b2836306ba 0x1fdc3d5837f0712 0x1f665987ed100a 0x13342f2844f09bd))) (q (q (w 0x8942ab88010a0e 0x1fb403e830b0ffe 0xd741898cb3100a 0x1e7c35687931222) (w 0x1e6449d87410e52 0xd543f584930c1a 0xd8c3f880d9070e 0xd744fa837f0bde)) (w 0x7d8626 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(7,544749838535006069490501754921),(9,296760788041313190439944448717391366594693),(11,128657491853445),(15,128657491853459),(16,128657491853475),(17,1080952980809744496),(25,123153826103381),(26,89070979162196),(28,126033025614159698469126149),(49,1188963496839159812),(50,1188972292932182020),(60,756688309946753156),(62,316951038064047604767362850840),(86,14942214005766452543494),(93,103366643687583),(94,95668115996806),(98,193132549993065123368197496838),(107,8560230603689764896913),(110,15503532198),(114,124826092412243085021601811),(115,124824616366432827151122451),(124,837738257751842874),(125,1008895387510186133),(134,66497856833787026402869393),(135,152834129715218),(144,66497782988259536415981609),(156,55616823408919120069165201),(157,1013391289078743064),(163,703177749821822150881258446868),(164,212522434562944746281378621978594027842483066687766532),(166,108210888664127307311235110),(211,104465953923219),(212,6936818033366131671174),(213,1004400035360940166),(217,12349391007),(220,96718788444592949615108121),(226,193132549993065123368197554182),(233,118477608221492884625629190),(239,130869835760325128897200163),(248,71334740861516989100040349),(250,107598235323386772274356229),(253,170159296078386367733228142054230097788934),(254,455614226734465457947457683590),(263,2596448042192128384983836318179347),(266,1324083581899038754),(267,1324114368627277863),(268,1324114368627269666),(273,132506654728361),(278,1035923583082487970),(295,8560118005452542083217),(296,1892521),(299,94905288805022433112514586),(300,17114587260),(301,89464347826477860678557704),(302,59156690237917128825461407159549255721),(303,2150128550537476016981492537360390),(304,13134563722822712401961),(315,986391685037916307),(325,1144042962843959422),(327,1058449279075852442),(329,855787295844196525),(339,108203214755541699262816303),(343,38388007003766842812989469),(347,102815948365981),(348,105015240040582),(354,15503917203),(358,911162558709718158708312498217),(370,1085464828318040198),(375,131953275011240),(376,107599010140682712871411717),(377,16108069036),(380,477433793344012359),(388,12752191623),(406,837764097080401978),(436,17114734823),(437,68177841954857),(462,89070240825411),(464,6896326306411350215975420320514068),(465,3136320309993406652420),(467,887298196832829572),(468,109412279795844),(472,1459212463857246212),(473,1459221259950268420),(475,13691822212),(477,2670663),(479,7010609527556261839001),(480,17075531278041718762879359477869297551474222129845705099051014),(481,14899396745),(489,8892375602351108694149),(491,13134568228071808999492),(496,402940849268158955616610191146901699764232),(497,14942340130748496445506),(498,923326993851793540),(500,4464621020978277064736),(501,986377388634980484),(502,1058434982672908420),(504,128657491853447),(507,131952670539881),(510,12544182333624451440660),(521,465521978473571079637641101456),(524,2048768509300306193827614299308036),(529,633898146455031147736273125552),(530,6899911038818682273926),(531,15532735037344119062584),(532,1080995317913796782),(534,184723389906960),(541,1085462628489437329),(560,14497136793),(571,1035916984737120284),(572,13134644787066249257001),(574,10404346509174138716187),(575,129661795582611912733114394),(576,4543725268964838428998696873033861),(582,14020102025497146785821),(587,254428528097405331854512304655125540310407590812106756),(590,2271904721873569903487988042694662),(594,192420910940190),(600,1153061708513804422),(601,31060478086753810142563901247825128118611194486790),(604,72846562344937564032180400),(620,732891939054749633958316810245),(629,732917931070551812927830286344),(633,21270224100671354795348764550591135782),(637,1148550411701772454),(662,13134581738870691110980),(664,124826092376219787239112746),(670,402943173672859391873485260999282112274449),(672,2596457951153642117196160751501372),(674,487303957775044286251988642946269130653702),(681,89070979162191),(692,4612235519708495192096),(694,309511609325692409054964686870),(697,32039854998555396720312336),(702,732916117681853923329292181540),(703,14093889002893577347119),(704,13503521126143666995246),(705,13503584177088541573166),(706,13503584177088541540398),(707,13503584176538450182190),(708,1085496718316232877),(716,140203706269883),(717,1144045712696983723),(749,15532708014095745040434),(766,119686534041107513800335366),(767,732891937394506636878170759173),(769,316950433490434824910536146980),(770,90719507546152),(778,886403456061535565374166917158),(782,14093889002892771967038),(783,12544182333623511703572),(784,9482671416006336250025),(789,13909421526418192793648),(804,851263896349409304),(806,24483625881570601938845702),(807,14499438098204019703812),(808,14647012050793696116740),(810,14794766178158820032578),(811,65803276479377540573066549720170864646),(812,3318039),(813,15089733908562725355524),(814,15089787958356128956422),(815,14351918195407746891782),(816,21270102322023834915503390625787805716),(817,596749063320563530166000779398),(818,3514653),(819,3547417),(820,131950053400696),(823,3252489),(824,3350793),(826,3219725),(827,2629913),(828,3350797),(829,66497783024292733092102268),(830,14462598659850004201478),(831,32040223973968166032490512),(832,14794640053176776130566),(833,127243058301481241373081635),(834,212522434585259103273066868442397856799337966311882756),(835,124825206662251983023669283),(836,1769946542816641042),(837,316950433490394291414176735273),(838,61147084234342491280279994430143053840),(839,3252503),(840,2877899257575767162896),(841,3416421),(844,3449113),(845,3121433),(846,113944505377854945593819144),(847,3186971),(848,3219739),(851,3416349),(853,103366643802282),(854,3547421),(855,9371783760141354303651),(857,1013424278656811144),(858,2596457951153642117196160751337520),(859,128452869835063674763231274),(860,3252517),(862,3252519),(864,3350823),(866,3449129),(867,2454463747326441660207795185958948),(868,3547433),(869,3219755),(870,314474553079809160784839671856),(871,21270224100671354795375788899416391760),(872,3416365),(873,3547437),(874,2271823009066154195719340926566406),(875,3285297),(877,11252991316006586122306),(878,15385134061506068627506),(879,3481969),(880,3219773),(881,3383611),(884,3547451),(885,3219781),(886,2576173065970851905684681366274076),(891,3350847),(892,89070240825351),(897,11843386222602208739384),(898,3219821),(899,425883413369146834369548369936),(900,14499618272979467206722),(901,3252549),(903,3252551),(905,262473514794756239832709087236),(906,277332120402588647808542720046),(907,14610298737421724516418),(908,262471399174598936929398964252),(909,3252585),(910,15053020595190753755202),(915,933445479859504793384852684860),(916,3449173),(917,294662374184427781890899476500),(918,89070240825423),(919,463041867043928677747883294852),(921,12544182333624384331796),(922,254443782487278882599412736104065745586019662980874256),(924,774708206148550700),(926,756693807639068712),(927,299614134341569300789526421540),(928,3449189),(929,3121509),(931,21270041536699583187071434083579592774),(933,170159296240658023963203384202573593575430),(936,1144003375592931454),(938,89070240825444),(939,729668911339962396),(940,1035916984536039526),(942,89070240825464),(943,2515296122368746757360160516620332),(947,13872528070709923864664),(953,729666712316706840),(954,89070240825468),(956,2596457951153826530584904748990514),(957,123156175143044),(958,89070240825428),(959,38388007003777838399291448),(962,113945981437185900166365246),(963,842268248611356806),(967,309521886523486867637536489532),(968,128657491853396),(970,14056995511447354933336),(971,8043699253277296517204),(976,140200283406486),(977,517249969199395741771411336492162601959430),(982,316950432973831391611973926944),(984,995415926790119594),(988,1080956277935153192),(992,62870636635070970534658181),(994,140200350539946),(996,316951038063971030928843997229),(998,1058448727910678691),(1004,9371698170855431282807),(1006,71636086715060426458071173),(1018,1153061708514549982),(1020,11141324950),(1033,140200283291802),(1035,1053962173263609884),(1047,65893984296366659362726035),(1049,1053962173263708200),(1060,3286111874179291240596150509764612),(1061,128654404575399),(1062,1053962173263740972),(1072,8634089657920746111004),(1074,1053962173263855674),(1083,855787295844049043),(1084,513167079540883301896508507793321990930438),(1085,71333523232275341860118673),(1089,77077913344507014825640081),(1091,123156577591401),(1093,13135149190774271000612),(1095,128657491853432),(1097,56494116867674410972895071878561005574),(1099,127005942423699),(1101,89070979162136),(1103,999920078253678749),(1105,124825317342716425280978979),(1107,316950432235930115561029345305),(1110,1080992568060772464),(1112,16175161575),(1114,68727060930644),(1116,5152276789468475225108085965226110),(1145,131956831363177),(1146,1013405584475791494),(1147,584365431650461100515561529484),(1148,314474553079800153585719148601),(1149,3121529),(1150,2596457951153937301130137123127352),(1151,14020102025498287636539),(1152,2150158270771006118228631549427716),(1153,144296506903552030783294527340900364894212),(1154,3416405),(1155,3547457),(1156,15975159623998475993120),(1157,837762450497617978),(1158,3088705),(1159,13909421526418192793632),(1160,3383655),(1161,77380144799411771899379857),(1162,3416445),(1163,3121473),(1164,14056995479007869206560),(1165,584378427639960483573290868876),(1166,381150814449441761775666821328333571301396),(1167,12544673227633303633940),(1168,1085497816955330684),(1169,77379554490088964238868637),(1170,130307162087642),(1171,96718788214908819870162985),(1172,23575750763100529028571140),(1173,15237560108916392214578),(1174,1013405584475758726),(1175,114852675792889670577651741),(1176,89464680079544767983435812),(1177,1148519071391883408),(1178,2596462902913799227166771235979312),(1179,127558852591785),(1180,911162558709727164258098479149),(1181,3449209),(1182,455614226734465448600736432248),(1183,3383679),(1184,3137905),(1185,3121521),(1186,5679292583396151385825572422885396),(1187,29233155101421758013821254339678664142141782171668),(1188,2150158270771006118235229424582662),(1189,2596462903820825700850355348684860),(1190,1004422574141300882),(1191,837758600931737658),(1192,2576170576490284032236265043787782),(1193,95668115996756),(1194,113643749955258445749608504),(1195,2596462900193531670119260864512036),(1196,113945981374128907642273840),(1197,101165875511440),(1198,2596457948433374528592112544874544),(1199,13134626772667739963428),(1200,101166412488854),(1201,2596457951153642108186760862728240),(1202,14020102025497213894715),(1203,316949224417000701652518699040),(1204,3088685),(1205,114852675801898520173576237),(1206,316949223900419809994613325856),(1207,15503917206),(1209,299615645498785256886937845785),(1210,316949224417018739693548142628),(1211,1582216129874555527191914881294342),(1212,8376952117345945655770400118325310),(1213,8892375579808234807432),(1214,1693439229918904348),(1215,8301863581822666064008),(1216,8707709982337003790499),(1217,1720444884228038715),(1218,131956428775545),(1219,2596448046424069941616957513465892),(1220,49852094148566569341403767552728121356),(1221,42207857213979153044149291190908747816),(1222,842268248611332230),(1223,846779545894019226),(1224,8634089657921954881660),(1225,455614226771372458542221107320),(1226,140754602959038),(1227,316949224416928644058480771104),(1228,15033794621),(1229,102262903382061),(1230,104466155413658),(1231,544759510679549847462653173900),(1232,12544348970109400285204),(1233,103366643802285),(1234,103366643671197),(1235,8117414157133615825029),(1236,14020102025497213894707),(1237,96718788498637245661970477),(1238,77380661380308926557708457),(1239,309521886523464343041457225784),(1240,11806492702015035154441),(1241,14020102026598940508220),(1242,9408911454712460968123),(1243,13134969048988400787554),(1244,13134626775416653520932),(1245,139653010366582),(1246,14352044320389790793794),(1247,13872523567110296502328),(1248,1693423287000563768),(1249,127008492945558),(1250,797232802361991302),(1251,15973810407),(1252,37783433413506082292596777),(1253,27039129636809199855475673107113918427108579803142),(1254,311984466277949301900057903110),(1255,121506639339669),(1256,7708197101385844351988185782779940),(1257,14056995479007869206576),(1258,12349391001),(1259,13134568226422339739683),(1260,71335294173757310690951308),(1261,3514649),(1262,2596448042192239065448278172811284),(1263,119859250946199),(1264,128655344099495),(1265,71334187369106840803901597),(1266,108205022599511867673821254),(1267,89070979162232),(1268,277332120402588647808542720049),(1269,104465954054307),(1270,9445818463005818880169),(1271,66498484090646673965162644),(1272,12752068761),(1273,139653412757623),(1274,12752191641),(1275,7221379649562506678158901750562836),(1276,402928885932381823437322868261561848635428),(1277,96718788214909369625845785),(1278,12349390995),(1279,127006345199785),(1280,15503704233),(1281,114852675792889672457035836),(1282,12433456811741953523718),(1283,7221072671868414098366813877084258),(1284,15503532185),(1285,131956428775549),(1286,12349284415),(1287,886400735277397600362400391203),(1288,12544339963460102823956),(1289,1711438235534458939),(1290,14020102025496744124445),(1291,10404391516031340994578),(1292,2596366324850281586939699478577160),(1293,3088753),(1294,66497856833785376866992273),(1295,132507124949158),(1296,70124745022643748983726216),(1297,1085468676608802961),(1298,8302025727902194278547),(1299,1040434329870999715),(1300,2596462903820788784844210463801400),(1301,131403183644834),(1302,837765198806908986),(1303,38388007003769042037604408),(1304,113643749955258445749223465),(1305,113643639274794003491913769),(1306,131949784834093),(1307,1032480683002335215376782622780),(1308,972878685320454280),(1309,9445746397715736297617),(1310,140200551514246),(1311,115457138711705835902058558),(1312,8634089657919538003996),(1313,130857454854279),(1314,1044953874764980293),(1315,1044956624082018502),(1316,316950433453518819314602049624),(1317,15503991006),(1318,77380661380310575825158317),(1319,3813556047655863219273580453986451),(1321,14020592919508079820892),(1322,14020102026598940377148),(1323,13577380161132188991567),(1324,9445818464106203160752),(1325,108203546859990918712041510),(1326,314474553374970578962299453496),(1327,1058450378654703789),(1328,1058450378587480221),(1329,13872523567110296109097),(1330,122060287819929),(1331,2596457951152867254853227287904276),(1332,140203706294462),(1333,96718788480622847420923929),(1334,1556615),(1335,12752191647),(1336,3137913),(1337,8892344075504718184601),(1338,855787295844180131),(1339,1076462577201275042),(1340,89464606297072073175277604),(1341,1085464828586475654),(1342,8301863583471933505684),(1343,12752191635),(1344,108207678930658481849253926),(1345,72846451448269549845381283),(1346,131949516365865),(1347,7708157487304587147752997806112788),(1348,2576145827663652890332513010057222),(1349,12544200349672429264915),(1350,15768827496442123310264593983873584913044992463107832351424518),(1351,53839737680053527868115015603807658009),(1353,115457138711704186299146302),(1354,9445746397716004733009),(1355,38387564200828885583462441),(1356,111229993524735999197642800),(1357,13134969046789176180772),(1358,10330573020586223763473),(1359,8486331028607679537299),(1360,123155771564057),(1361,1080995318115123374),(1362,107598382910851810972770345),(1363,14610393306415822405638),(1364,10330573028832560971783),(1365,1531274456747122755),(1366,114852675792889672456904781),(1367,140754602672239),(1368,21270224100671354795375788899416129584),(1369,52292240511490192059736196),(1370,7221265760287928986311871863005223),(1371,140754603065563),(1372,8707854109071897624645),(1373,911162559226249510770317238320),(1374,123156175167516),(1375,115457138711704186299146334),(1376,2576118583008154340842962262556678),(1377,6051198665896525602885),(1378,14020102025498623565884),(1379,846777896626495621),(1380,95118829961340),(1381,96718788507643345405075497),(1382,141295700803684),(1383,126035018231857714397929491),(1384,1860056473011773490),(1385,14093889002893577470031),(1386,115457138711704186634117151),(1387,3791262811320206461029392480079714459777548292),(1388,12544213862120780636180),(1389,84628312650745602659000340),(1390,96718788214907169595924497),(1391,215510655123486),(1392,96718788205901620615438377),(1393,123157986246684),(1394,96718788205901620615307289),(1395,1531272257522393108),(1396,105793553430140524098207764),(1397,3791295484243229313005825138832281482633117716),(1398,2576128490155799620174094440464390),(1399,1080967821934297116),(1400,12544200351321898524740),(1401,1787984032748314628),(1402,1071986469458272429),(1403,96718788205899970810945553),(1404,13577380161131920351280),(1405,10330573028833030774791),(1406,96718788507642795649245225),(1407,435610613691051214656418567294653061865493),(1408,13872514559911377305656),(1409,11806492700914516959249),(1410,6004246906455774687785471782879248),(1411,986392784616775837),(1412,71335257415371104779002013),(1413,72845344643623477736407197),(1414,837758601670074426),(1415,38388006967746293205024816),(1416,7221379650771543236786418746949652),(1417,77380144799411771899748512),(1418,594245072691046850945888796688),(1419,15973802023),(1420,2596462902913799249707862002745392),(1421,128657491853436),(1422,119988322832710093093519364),(1423,170158797617887948390144828080598986915846),(1424,2271899778577775274351287710793772),(1425,239464121689635396127503568583147983075163455180898310),(1426,1032473428561955796012945842181),(1427,118780098020886115820675078),(1428,130857454854307),(1429,911162559152462536124746473520),(1430,132507124949155),(1431,126035018231859363464044579),(1432,7464387286528667300128649938157616),(1434,1393944954803470532306562123364968728857985028),(1435,38388006967746293205008420),(1436,1892505),(1437,386269332112014665571836854288),(1438,14020102025498220527661),(1439,13872528070709252390953),(1440,140203907727585),(1441,111225898279994892218408969),(1442,102261628313658),(1443,102262165545018),(1444,596756922371390669638341820550),(1445,6896254500448536351590745613926406),(1446,140203907670241),(1447,13872789270140784427064),(1448,30830486299435568262791184),(1449,71335294173751263511289996),(1450,6166152132737644098795068606185488),(1451,34712091304457789124856521018530167258847365021702),(1452,14020102025498220863548),(1453,1032480683002407275170045272084),(1454,105015105847459),(1455,130857387237542),(1456,13691822217),(1457,7969822190145161576581),(1458,127005942374550),(1459,1153061707440677054),(1460,8560118009301034107025),(1461,108203214796077944535818278),(1462,1032487936668091000726193807384),(1463,828757450199113881),(1464,13134590746619634556964),(1465,140200082006185),(1466,94565583978545),(1467,14020102026598940450861),(1468,6899753392486329188380),(1469,9408839381174296338594),(1470,2531777677612044366153777574040806832224430381732617912326),(1472,114852675801898520978882605),(1473,127005942423702),(1475,1507463),(1476,140754603065531),(1477,89070441889820),(1478,66497819940297229112336524),(1479,14899789971),(1480,113945981428173751968301116),(1481,102816686661801),(1482,62129722654765),(1483,126455314186407),(1484,3501538259447418111501590360570534106826760242),(1485,13540261456164526620678),(1486,4259616578595181719771503529482617724162637890),(1487,71333560125763489614766213),(1488,56826413324834500674486412),(1489,1058449279075770522),(1490,56826007564026570526187660),(1491,115154907247760340576239661),(1492,141295700869232),(1493,14020102025499026227260),(1494,63477735959042048969172322188534693918),(1495,131956831748201),(1496,6936818046560472563859),(1497,131956429094961),(1498,1013431976714698912),(1499,16107110509),(1500,7221003337553885376090680167538786),(1501,6789122479188067024985),(1502,114852675792889672456699949),(1503,7047118889),(1504,16107184249),(1505,11275149396),(1506,127006143783075),(1507,2535563673971364271222877224943632),(1508,6936754987369327689756),(1509,96718788444594050402025513),(1510,8117414164280441520261),(1511,114852675792884723245228092),(1512,2596457951153937256091941759057976),(1513,792320314938326154815293849656),(1514,103365435752596),(1515,10884151003526492979206),(1516,13134617770966043172905),(1517,107598567396306946577735716),(1518,389116148447640658537902393089931068797985602821148905167323329266774229899638684053770731526),(1519,140754602934335),(1520,14020088511401206521916),(1521,9408924976504311513222),(1522,316949224232461203321385197600),(1523,15348267596606083891256),(1524,84630378686081858195890184),(1525,9445881516151260635344),(1526,1157565307067269232),(1527,84630304899105562887897096),(1528,1053968771273293926),(1529,128657894621388),(1530,140754602959035),(1531,1148547113099509926),(1532,9408924972108949561510),(1533,855785095142867064),(1534,66497819940297229447889030),(1535,277332120513269112250800029745),(1536,95668116070537),(1537,1148544910921769104),(1538,1148519071727353990),(1539,127558852591779),(1540,128657491853412),(1541,1053962173263577112),(1542,756693808108970024),(1543,140203706245310),(1544,57430913249734849201307782),(1545,140203236507823),(1546,311994440469385969397242396678),(1547,15033442425),(1548,842259452048605331),(1549,1044949476048150661),(1550,1144041311428747427),(1551,92919806705784),(1552,86321931419709),(1553,842274296999157904),(1554,89070710726776),(1555,3590400008393826925417151290744868),(1556,3568293474948206774067954985150134345112420384),(1557,11843386222601269084216),(1558,6383303118964600709204),(1559,982954919004692093313122091012),(1560,13134581738870691110948),(1561,455600624769283616101435744297),(1562,96718788480621746902605856),(1563,69520245237368732733685910),(1564,855787295844098198),(1565,756693807639093288),(1566,1724948484392157240),(1567,8486358061202237882518),(1568,3568293469297993840007095708806503130489618438),(1569,8486358061202238013608),(1570,596758432495665540243569868934),(1571,92919806705748),(1572,67706635061430818631229586),(1573,2596457951153937301127937294794812),(1574,8053907555),(1575,96718788480613500296888349),(1576,972878684850667668),(1577,118759605084308),(1578,729667262408065144),(1579,103916399198252),(1580,127008089776248),(1581,200569862114963179866100531206),(1582,109412279853205),(1583,860290343769342086),(1584,115460643881311866740228214),(1585,972878684850643080),(1586,8376952117345945655770400118521894),(1587,96718788498637245661945897),(1588,4237315833396711931479075551540147848564834310),(1589,66497856896837421320347796),(1590,316951038063898973334805938205),(1591,96718788214907169864491037),(1592,96718788214907169595957265),(1593,17877970472897060023392918003255421150042625167963273438789668),(1594,779213456117219428),(1596,65893984287358909412515987),(1597,8043627195683057139858),(1598,7231862351355605778565),(1599,4259616578595100577748247256792061749508571142),(1600,102266124607532),(1601,1720445434923180094),(1602,846777896626626708),(1603,103366442385429),(1604,123156644962365),(1605,8670748931397872910470),(1606,2453337895252527060413118379582091557847859224),(1607,6896333739492785165717875596689428),(1608,163420175698326013180670689284),(1609,693273021504043192437245681669),(1610,72846488337252447765635206),(1613,761199056936648728),(1614,6899838970221339934748),(1615,1080952981548081264),(1616,703177749821759101036231032849),(1617,1080956830375624816),(1618,56826413432928588782608408),(1619,729665063049199644),(1620,9371783760141555630243),(1621,842255051987976220),(1622,14899937427),(1623,2118826717274790797502222674239195926084517916),(1624,89070442053660),(1625,10201014313),(1626,10201563193),(1627,12416155688),(1628,1747418646726123524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261709,get4 s2261709 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261709 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36641583551015 0x21021c3cc1f107d 0xd74476831713e2 0x1dd203ec07d100e) (w 0x297c520444f83fe 0x15d428286cc8bc7 0x1ac6244860c8ca7 0x2c3c2a4838d1365)) (q (w 0x2a4c3d289150ffe 0x137a3d2c5ef00fa 0x24443a084f1148a 0x13344d987930f32) (w 0x2f42558cac8f7b 0xb9464d824c90ff 0x1dca4b8c1b313fa 0x11ac037807510fe))) (q (q (w 0xd2c2ab87bc90ff 0x88443f897b0fde 0x10dc4b8820d043a 0x1ffc283846b0a46) (w 0xcc3d28803170e 0x201465987ed0626 0x1e9412888008f4b 0x1e964038cb30fda)) (q (w 0x17bc47c838d1631 0x21fe1a6892e871b 0x2dba497c34b1701 0x20744298a458406) (w 0x14142a4838c94a3 0x20e418b88d8871b 0x1fe41dc89e49523 0x2796238811514ca)))) (q (q (q (w 0x4f4104820118a9 0x2c660e6810316de 0x28fc599c4a113c9 0xcc3c98911127e) (w 0x11c458c4b7f899a 0x181258cc8591046 0x40c5b7813d0222 0x20a44058471039a)) (q (w 0x21fc5bb8b19062e 0x17bc189803316fe 0x142441f4b199522 0x1e945488b190a0e) (w 0xd645e44a9180fa 0x11c408a845e9633 0x1e4c49f8a3f0942 0x25fc082875696ff))) (q (q (w 0x318c08a8c5312c2 0x2dfc43f847100ee 0xc4c54885ef0066 0x30924bfc7a500fa) (w 0x11b408a8c5312c2 0x2dfe16a83969523 0x21025c0c46d08c1 0x2dfa5c2c8ed062e)) (q (w 0x31725bfc3490382 0x4546298b8112c2 0x15344dc4c2588da 0x31560f486051946) (w 0xcc1898c251709 0x2a4c5388766970b 0x1e944bf8b8498bb 0x2e16115837c92ff))))) (q (q (q (q (w 0x4546298b651819 0x44c6004c0d88da 0x11c4496813d0286 0x824100875c98ef) (w 0x11b462c88e0992f 0x32663d2897f0066 0x326418b8c0d1075 0x1e944bf83130066)) (q (w 0x326621583cc92ff 0x28ea651cc250065 0x30944bf4a3b88e2 0x1e963d283130066) (w 0x5024bfca1d1845 0xb5c49c4a1d925a 0x308e2388c529273 0x1e9431c863511d9))) (q (q (w 0x32ee48a887e8f4b 0x32f631a863b11d1 0x14141c6837f11f1 0x944470438d8c6a) (w 0x20fc46c8bb7071a 0x167408e8cb5062a 0x24a21c6c7a50632 0x208c01284931942)) (q (w 0x3a44f3812d0eba 0xe2418689eb0216 0x22bc189835d06ce 0x3c418c8315107e) (w 0x85423587bc825b 0x7bc1d687090d76 0x22bc44884e109be 0x2df23dec557099a)))) (q (q (q (w 0x5cc0b88081033a 0x241c0df849316fe 0x24fc2bf879f0d5a 0x17bc31a8b770f26) (w 0x6cc172824c8103 0x208c4f3821d03fe 0x2b643de84e90102 0x4b430c861b0af6)) (q (w 0x1f7c44887e10626 0xc5441f8523115e 0xc641c688e7086e 0x1ab433380f10066) (w 0x1e643a087290f3e 0x2ddc3c9893f0afe 0x47465a85ef0c6a 0x1e9418c88590f4a))) (q (q (w 0x4b64f58bfa8103 0x307c3ae821d0499 0xe5c25082c7195a 0xf4c096835d0c36) (w 0x241c04084670252 0x2ddc3c9879f127e 0x18d4189803310b2 0x148c08e8cb50bde)) (q (w 0xe344738315107e 0x21641a587a50632 0x1e9408e8cb50632 0xc340da83c28103) (w 0x8843ae80bd01d2 0x9340378075043a 0xbfc04082e912f6 0x20fc29187e10626)))))) (q (q (q (q (q (w 0xc641c688e7062a 0x11ac65640818f4a 0x186c094c4a101d3 0x24fc2f78bfb06ba) (w 0x6760ff8387040e 0x28ac17285350b7d 0x51419d8a6f1096 0x1f8407a849302e2)) (q (w 0x13a643b838687a7 0xf4c41183550602 0xe2418589eb10e2 0x20fc189835d06c6) (w 0xc6442c834b062a 0xb945b480bc87a7 0x54c07747bd8a46 0x88412648f9822e))) (q (q (w 0x2da629182e50f7a 0x2da4235811b08bd 0x186c250819d0fc2 0x1e7c49f86ad07a6) (w 0xc4c42c8b770f26 0x47465a85ef0c6a 0x10dc18a883f0a46 0x204019838d11ce)) (q (w 0x6763d2831911c2 0x45c07781af0619 0x934037821d0eba 0x80c174897b16d2) (w 0x23842918081033a 0xc5441f87e10626 0xc6446c838d11ce 0x27f41c3406f8f4a)))) (q (q (q (w 0x8940d982e5049a 0x1f84189806f0a3e 0xe344738315107e 0x1ffa037c7a50632) (w 0x201c40188011866 0xb6c49a4081997a 0x6765eb8214822f 0x5c1c6c49b031d)) (q (w 0x245e48b887e87a7 0x1a2a49ac34d0372 0x2ebc46b8b7d899a 0x2fee0df8c6c97af) (w 0x310234dc69b025d 0x30ce5658395032e 0x310624c849b18f1 0x2be2636c08d0351))) (q (q (w 0x4d24a0cad31282 0x1824119844d08a2 0x184326423389be 0x24c412382130c9b) (w 0x16ba286c50d05b6 0x2c1c58d4931885a 0x1e7c3648b0495f3 0x972582c5490c12)) (q (w 0x1db43b785310d26 0x2bb45448abb099e 0x19f4365836305b6 0x62212ec36506ce) (w 0x712544c1591882 0xe542bc819705ba 0x241c30c8a3f0726 0x17bc3c9879f127e))))) (q (q (q (q (w 0x48c399864c9943 0x2b02399c04d024e 0x258c399824500a2 0xd9c1b2851313ae) (w 0x1e643a087290d92 0x1e7c483839b1606 0x152416d85ef0c16 0x330647a818a997f)) (q (w 0x110422c4cc384ce 0x123c1d68b270c9e 0x16cc030864d0cfa 0x1b7c26c824513ae) (w 0x1e6c36487290e82 0x1366289879f0f32 0x2c9c05680610255 0x86408586bb0d7e))) (q (q (w 0x1d0410689d70622 0x1e7c3cc84d90cce 0xe9426f44d98a26 0x2d4412246bb873e) (w 0x16cc0de81c30e66 0x1d0436f839913ae 0x1e6c48386c90e52 0xb6c037879f0f32)) (q (w 0x14f421646bf8a26 0x1c7438486c10e42 0x1224556857100de 0x2ac42bc86bf0c12) (w 0x275c37f86c50bde 0x1b7c2d986fd0d26 0x14f616d85130e02 0x1afc63484890c11)))) (q (q (q (w 0xe642bc81bd0386 0x168c1c946bf9562 0x25fe1ab897e8d8b 0x564558c0930045) (w 0x329a5a8c189031e 0x17f2653c82501fe 0x65c0e245fd837a 0x3d434d887e832f)) (q (w 0xcc40c3469b837e 0x7640ee8242998b 0x2c0c565867d0d12 0x8a121c9070d92) (w 0x75c0ce46898412 0x24fc52d861900a2 0xb74167841b1222 0x2cdc32985410f26))) (q (q (w 0x15d42a485ef1366 0x6f40e9419d8a0a 0x1b3416d819c83a7 0xc7c50641d78aea) (w 0x20e43ff81170a83 0x208259bc5ef03ae 0x1e0c081891510fe 0x2cfc236831f18a6)) (q (w 0x2cdc41e88e71006 0x2ebc65e806f0066 0x1fb259bc5ef09ce 0x15244ac40818102) (w 0x256640287ff0bce 0xee4106835d09e5 0x454230830f061a 0x2ebc65e808108da))))))) (q (q (q (q (q (q (w 0x2562040c5ef09ce 0x202230c7ed05b6 0x32f42ba8461063e 0x4f2040c4e7175e) (w 0x11b408a81cd0206 0x2044018821063e 0x1bc0198b37069a 0x296c10689d48103)) (q (w 0x179c18f87811222 0x23b446d88e9100e 0x2ebc65e806f0102 0x109c3d3408189ce) (w 0x11860e1867e884f 0x153c1b283670912 0x45c5178be50a7e 0x236441c846917a2))) (q (q (w 0x45e2f7806f03ae 0x1a4c48a823314b5 0x1ddc3b789110cce 0x16b44ab83830eda) (w 0x17bc03782db161e 0x75e2a484cd0aea 0x262c234838118b9 0x184c2a481d7107e)) (q (w 0x75e2f784e700de 0x16c4085864d0265 0x245436f8c3f155a 0xd941b383830cce) (w 0x1e343c1878906ba 0x11a42f382db18ba 0x20e43e988a510d6 0xcf41a181d711b2)))) (q (q (q (w 0x2ebc0378575022e 0x2c8a08bc5ef09ce 0x2c0c5ac85550912 0x11a42f789c9145e) (w 0x123c2aa860883af 0x13ce47a83d28467 0x21dc02b8023131a 0xadc5308b07186e)) (q (w 0x13744e5453f9346 0x2b6430484530246 0x70c58a8489087e 0x22ac3ed8399037a) (w 0x13c23b6c23308d2 0x8c424482f985f2 0x244426689750efe 0x1e0c48a82330f02))) (q (q (w 0x1a223bbc5ef0bce 0xa8a344c30113fa 0x1a2417d8bb11562 0x1db416387770a76) (w 0xd7430c861b0af6 0x327c4d1822d0a7e 0x75c1a1886f056e 0x1b2448289150afe)) (q (w 0x2bbc410893f120e 0xabc3c0878d0f06 0x2f5c42b84690bce 0x22ac44688e711ae) (w 0x17bc08b883d0fb6 0x139c5d7806f0066 0x10fc23a8452822f 0xd9c28684dd092e))))) (q (q (q (q (w 0xfe42348c5d157e 0x74c107850c83af 0x1c5c38484970ca2 0x8441fc81d70bf2) (w 0x2aec2d885ad0426 0x241459286df14b6 0x1e24488893f0d92 0x15d43c0878d0f06)) (q (w 0x23a416d84690bce 0x225445988ed11b6 0x32f403788410fc6 0x20408b84e7175e) (w 0xd0c54b4081997a 0x2c0c58f8a54822f 0x124c3378b0483af 0xc2c62d8aa7041a))) (q (q (w 0xe6c1ae8367019a 0x1e7c18f89070726 0x1b344d989630af2 0x22bc3ef82db0bde) (w 0x208a107c513100a 0x2014107834d1842 0x32f403788d9176e 0x21ac081897e841f)) (q (w 0x1ffc40e8853063e 0xe4c2a4848706c6 0x24bc2f788fd14aa 0x134064825c845b) (w 0x1c743608219048a 0x1aec4eb85b30912 0xb6c2f7854914ba 0x7a42be449786ca)))) (q (q (q (w 0xd7419e831f077e 0x14fe3ff886b0a1b 0x14fc24bcabb092d 0x2a5229fc34305b6) (w 0x15f652e85b3090e 0x7144d88b170489 0x15f42a487d311aa 0x15e425081b715aa)) (q (w 0x186430d83990ade 0x184c32380330a7e 0x24fc16d8a851282 0x1e3436489070f02) (w 0x21fc3c486df0d26 0x1e0c48a8aad125e 0x32f42f7806f1466 0x241c48a887f045a))) (q (q (w 0x2a14519878d0f06 0x20465e806f041e 0x312107c2db0bde 0xc7c60640c5809a) (w 0xcc10787ed1076 0x2fc3c3420f8102 0x1824244825d0a7f 0xe0c42c84d9155a)) (q (w 0xd9c65f88710696 0xb6c1ae836306ca 0x22bc3ef88910fc2 0x144c2f789351046) (w 0x97429e86be84bb 0x22bc46c8bb70a26 0x32f403788910fbe 0x2f1a26cc2db0bde)))))) (q (q (q (q (q (w 0x2c0c4d78a2f158a 0xd942f78aad08d2 0xb6c24b453d86ce 0x4447a44978a2e) (w 0x21dc4d1818f0eaa 0x2c1c604849b0132 0x21ac5e28a611716 0x125c46a881d10a6)) (q (w 0xd741b1853d067a 0x17bc556892f126a 0x1c2c5478452892f 0x1f4c33f85fd087e) (w 0x12842be85490c0e 0x6f40e185710af2 0x186430d8393036e 0x2504234803307d2))) (q (q (w 0x1e0449f82db0a2e 0x24143c686c9120e 0x245455687890dbe 0x17bc0378a330f06) (w 0x1a4c48a86df092e 0x1e244a089070d92 0x28cc28b878d0f06 0x32f4037803309b2)) (q (w 0xb6c2f786130c8e 0x1e1a24bc20f0102 0x2bb405f88771876 0x1ecc1ae83811576) (w 0xadc1ac8831105a 0x4ca26cc80b1052 0x68407b853d80ca 0xe6416e865d15b6)))) (q (q (q (w 0x1c74384867103a6 0x186430d85710af2 0xd0c244882b09b2 0x1ee4288878f14ba) (w 0x20c441687b31072 0x241c3c0893f055e 0x1e2436f878d0cce 0x1e0c48a8aad125e)) (q (w 0x20fc03784690bd2 0x32f410784970bde 0x2954243897e8343 0xd8c437850d063e) (w 0x2ac40c7420f8206 0xadc08181cd144a 0x24c4ec8016892f 0x1824011853b0412))) (q (q (w 0x121c24c849b1882 0x21bc15b849709b3 0x83c30d8c330686 0x2ddc410885715de) (w 0x241c364891510fe 0x1e043c68783127e 0xcc54288d70bce 0x22ac3ed85ef00de)) (q (w 0x27d2107c80311ce 0x30cc30d4497863e 0x1e043c6893f120e 0x83e107883c8a1b) (w 0x8c008809309e5 0x297c64f88771346 0xd8c43782b7160e 0x122438a44f386ba))))) (q (q (q (q (w 0x8cc5ac8a2f1596 0xadc5a8457d8bde 0x136615b84d88d13 0xf5c27084511289) (w 0x182424489e9099e 0x128c5cd46bf8466 0x1afc2a187150b02 0x6dc1cc82cb05b2)) (q (w 0xadc64f84d90d12 0x186c2be834310de 0x215c57784f30c32 0x2a1446b8b770466) (w 0x22ac3ed85ef0066 0x24fc1578821111a 0x1e3433389070f02 0x17a43c189150d26))) (q (q (w 0x83c473806f08d2 0x20465e81a1107a 0x11cc203849e8343 0x11b425284c50992) (w 0x5a4638865d0e76 0x12840db88b30fc6 0x7a418f8300841f 0x20940628103048e)) (q (w 0x186c56a8579041e 0x24fc45980330c32 0xcf440386c90f02 0x241c16d83990726) (w 0x1bc28b85e70f1a 0x2b7c63f420f91da 0x6ec22c83ad0e12 0x24fc0b5816d18e2)))) (q (q (q (w 0xe4c3c189050f02 0x2aec3c689070732 0x179c3c486df05b6 0x1bb20b5c51700de) (w 0x2a942d984df07ea 0x1534376416d8b9e 0x5ac0b6c16d0a96 0x1f8c10785d10bf2)) (q (w 0x1e0c34988b3112a 0xb6c1c987890dbe 0x145c2f3878d120e 0x150446d88ed00de) (w 0x23a43098647100e 0x5ae0d08cbd1082 0x16cc10c87330489 0x126c4f7420f93ae))) (q (q (w 0xadc52f8ca715f2 0x83a251c82506aa 0x128c42d88db0a9a 0xe6c55381b70d7a) (w 0x1f8c01981b91606 0x1b2448382db1166 0x1e0c34989050f1a 0x145c2f387890dbe)) (q (w 0xd941ae88ed00de 0x83e1b1887306ce 0x2a2c1fe848b15d9 0x9040f686510746) (w 0x27740858311041a 0xd9c1ae846901ea 0x2ad436343a3954e 0xe8c1a881f30a9a)))))))) (q (q (q (q (q (q (q (w 0x1e0c34989051576 0x324c1b187890dbe 0x19f43708aa70d7a 0xd741c183e100c2) (w 0x179c3c686670d92 0x1bc16d84690a2e 0x83c46d836706ca 0x23b445988950fc6)) (q (w 0x74c0f68b26841f 0x186c2bc8b4b0782 0x1e0449f816d0c32 0x1e0c34989050d92) (w 0xe4c23487890dbe 0xe640e181bd037e 0x179c3c6890705b6 0x83c46d806f0a2e))) (q (q (w 0x1f8c44a88b311da 0x684474816b1082 0x179a040ccbd0102 0x24fc49d86190b3e) (w 0x2b520b5c6fb0dfe 0xe543d185a9084e 0x5b6244816b0726 0x2baa0d0c4690bd1)) (q (w 0x83e2fb85f90ba2 0xcc402831d1521 0x14444f887fe86a3 0x1e6449d85e70747) (w 0xd742f7806f10fe 0xf0665e808106a2 0x1e34483806f0459 0x19fa116c783122a)))) (q (q (q (w 0x17bc556822d05ba 0x8b63c18915158a 0x1fbc18e82031949 0x69c30244278fd6) (w 0x8bc2138321077e 0x136618e8a44898b 0x1fc42a5c80f1902 0x8b22bec33d098a)) (q (w 0x295424489b30a92 0x1bc2f38783122a 0x1e0c48a892f0afa 0xf041d1806f0bce) (w 0xd8c1b2836706a2 0x8b60408cbd06ba 0xd421d1c3231945 0x18641c985a70bce))) (q (q (w 0x1e6449f89071276 0xd3443f87930f3e 0x1f221a8c5ef00de 0x2f2446c885905ae) (w 0x208a1e0c82306aa 0x24bc42c46bd9632 0x21c41a18ca10d7a 0x1f7c45788050782)) (q (w 0x1af66358c8c8783 0x1e0c48a892f084d 0xd5403783c10bce 0x1ffa366c3510fd6) (w 0xf0436686e18a22 0x204116835100de 0x5b430546cd997a 0xd0c6508a55155a))))) (q (q (q (q (w 0x1fcc3fb86cd0fe2 0xd441e085ef0f56 0x1bc65e8081045a 0x241c36288fc82db) (w 0x2f2362c5e70f1a 0x2e1c1b8892d1476 0xc94019857d1726 0x1e0c48a892f0646)) (q (w 0x18643628a3f0942 0xf042f38781127e 0x15f603785ef06a2 0x1b3616b89d3125d) (w 0x1b32376c32314a1 0x144437646cd8696 0x1b341a883c10afa 0xd0c2a5457d80de))) (q (q (w 0x179c36287848a97 0x169c1c946c58bde 0x1e7c49f89070c32 0x5ac5e9476d8f26) (w 0x152c362876d0c16 0xf040b686cd0afa 0x32f4037822d06a2 0x17bc04086130c8e)) (q (w 0x5144ce885882d7 0xe6c0b882d702db 0x21fc3cf89070d5a 0x6fc07a834d0926) (w 0x21646558c84845b 0x23621a8c82306aa 0x23841a8834b033a 0x21c418e822d13fe)))) (q (q (q (w 0xd742f7822f00de 0x70c4cb419d86c6 0x1edc42387070f46 0x17a43c18915158a) (w 0xc044f58b8a845b 0xf061a98203063a 0x1e3c5178489045a 0xabc1b3836506ba)) (q (w 0x24bc3c0893f15a6 0x17a43c18915155a 0x8b62f7806f08d2 0x3b44ee8605190d) (w 0xc7418683370216 0xe322bec33d045e 0xe0c2be438d8126 0x2454497835d045a))) (q (q (w 0x1bc23485e90f06 0x265c0e18aec845b 0x5ac116819c8edb 0x2152116ccbd0102) (w 0x1dde18e83c113fe 0xd74116850b0a22 0x1e0c48a892f055e 0x67403784690bd2)) (q (w 0x8b665e808102d6 0x80c18089eb1619 0x203c422831d06b2 0x1e0c48a892f045a) (w 0x67423482af0bd2 0x32f4037835d06c6 0x223a0cec16b0102 0x9bc3ae88f5071a)))))) (q (q (q (q (q (w 0x2c1c19a887704ce 0x4ba116c2b70fc2 0xc741a8438d88a2 0x1b340b58bfb0102) (w 0x1e160378cbd033a 0xc741808ca913cd 0x208c10183590f0a 0x1b34040861310b2)) (q (w 0x5ac65e819d17f6 0xb741cc478580de 0x2b6439a492f8386 0x1e3c429494195b6) (w 0x1e3e180833d06a6 0x80c302889710a9 0x17bc117831d0f1e 0x3c462e86cd0102))) (q (q (w 0x15e4483892f1282 0x245455686190ae2 0x24fc569819d147e 0x1e0c48285ef0f02) (w 0x32f42f4878d0cce 0x1bc0b5878508d2 0x1b142cf89b28f1f 0x225e1018bd48b3f)) (q (w 0x1b34040878f1902 0x241c497894101e2 0x28fc55685710af2 0x1e34333890515a6) (w 0x24fc30c859f067a 0x1e0c48a85ef0f02 0x1e140b584690bd2 0x5ae0378cbd033a)))) (q (q (q (w 0x2020cec2e10179 0x25ac46b45718746 0x245427988570696 0x17a4410878306aa) (w 0x15c44018469055e 0x1bc019836310de 0x13ce0b588e7197a 0x21e22bcc3231849)) (q (w 0x241c03783930556 0x1e0449f86190f1a 0x2b6c56f459f8bde 0x137c24484510e12) (w 0x23d23c2c2330c12 0x278c133826f07e2 0x327c5ea478f8536 0x215c4378203056e))) (q (q (w 0x167c19e834b0686 0x11a45fd85e91042 0x1bc27985711006 0x22ac3ed8081197a) (w 0x201a0b5c16b11ce 0x13ce040816b0746 0x135439b8b2715d1 0x13bc63286810cfa)) (q (w 0xc2c05e820d017e 0x22543f18a6f1726 0x15d448887e51166 0x238c28589ff11c6) (w 0xd9c4398cb713fe 0x8bc1ae836306ca 0x17a43c189050f02 0x1356476806f08d2))))) (q (q (q (q (w 0x315c6478203190d 0xe5416b81bf10b6 0x3d409744ef8726 0x315446d4571837e) (w 0x15c464780f10602 0x8bc5c7830f0216 0xcf4250831d08d2 0x18541dc820d09de)) (q (w 0x260c30e897910e6 0x24442ba850b18ba 0x199c4838781127e 0x1e0c34989050f1a) (w 0x23b403784690bd2 0x5ac47484f309aa 0xc3e040831d197a 0x238c11280dd11c5))) (q (q (w 0x206040816b061e 0xe6a06ec43301bd 0xfe4216416b8382 0x2f2187c5ad0b62) (w 0x91208dc0570236 0x1443d982db0a2e 0x297c40b44d5809a 0x15d6038824a89df)) (q (w 0x2f3230ac63516ed 0xd5c63c461d86b2 0x24be1a9898090f3 0x69a4a2c31f18c5) (w 0xd5c62041a7863e 0x25662ef897492af 0x7f2499c3211265 0xc7c1df41fd8036)))) (q (q (q (w 0x258e1ab8a88877f 0x22e2007c22f001d 0x18d43e448b9856e 0x10965c384248f93) (w 0x293a4bac64317c9 0xe9420c497986ae 0x3060608976874b 0x1a2220cc63517f5)) (q (w 0xd342a5468986ae 0x1936026864c8a97 0x1af23c7c3570f1d 0xd5c11646bd86ae) (w 0x6060c08b98845b 0x83a4bbc63318d1 0x2c4009420f8bde 0x25fe1a58b568027))) (q (q (w 0x3024bac31712e9 0xd2c2a540c1809a 0x260631b8a288a97 0x1af2326c41b0c99) (w 0xf9c00946bd856e 0x25fe164897e8027 0xe541c980cb032d 0x262e2ce8080832f)) (q (w 0x186a4e5c1110ead 0x1f5c43685fb032e 0x10fc23f41979906 0x274e302830088ff) (w 0x2766470846f18b1 0x27a64c585dd1009 0x262c2ee85e113b1 0x2edc12e498b93d2))))))) (q (q (q (q (q (q (w 0x23b42f0863b11b2 0xc542ce80810bba 0x46460c425d9316 0x6f4244897693d3) (w 0x1dc41cc86090b5a 0x1d143a089070f32 0x1a402483ab09be 0x325c0498787017e)) (q (w 0x2edc28989e90eba 0x216465582b711b2 0x1f7c2e4825d0d9a 0xc5416d88910fc2) (w 0x171c47689351046 0x2042ee863b1316 0x2edc5d5425d8b3a 0xd0c1c986fd122a))) (q (q (w 0xc5412e887106c6 0x23b44c5863b05b6 0x9762ce80810bba 0x8942128521049d) (w 0xb0c5af463b863a 0x6cc60f863b06fa 0x89418e89fd0616 0x184c470825d107e)) (q (w 0x167404085dd0bc2 0x18ee47a810c84bb 0x270a49ac31d0619 0xc745c1497788d6) (w 0x66407186909317 0x140c62684ec8333 0x11b4039814093df 0x2f418f8033022a)))) (q (q (q (w 0x125c1b7892d06e2 0x28963f088050066 0xdf40a084ab0785 0x11b43fc82c1125a) (w 0xcc309811513ea 0x2894402831f0fc2 0x11b624c888e8787 0x29f2255c6c10ed5)) (q (w 0x2764402476b8222 0x2bb21e1c3c30bc2 0x11e45ac87ef0a7e 0xc243f987f70f56) (w 0x1ffc1b187f106ba 0x1834286848f0912 0x1a4c3fb87ab00de 0x1e0c48a887f0fd6))) (q (q (w 0x226c66243098bde 0x133453d88f51772 0x268c621898d056e 0x1fbc3ff8b87134a) (w 0xcf41a1834b0fe2 0x245443f87eb0612 0x143c59f87830d26 0xcc0378639045e)) (q (w 0xc262f784e70bba 0x192443f84c50fe1 0x155c48a835d06c6 0x179c5e887830b3e) (w 0x177403786390a0e 0x17bc3fb87ab0786 0x109c3f844c58fda 0xcf41a683430696))))) (q (q (q (q (w 0xc243f687ff098a 0xf0c2ee84f3100e 0x91c0e080628613 0x241c0f982d1189e) (w 0x13340fa878d0d92 0x2cfc3c186930a1e 0xefc0d38ac880c7 0x31ec3d88a72877f)) (q (w 0x3f4082877504d6 0x24b42508c77098b 0xefc1ae836f0c36 0x216c3f285dd18ae) (w 0x7b421f8c728a7f 0x1864328857b165e 0x14fc4398363159e 0x133433781f500c6))) (q (q (w 0x22543f188db0cae 0xcc12e8ad310fe 0x1e0449f850f09e6 0x2454349878d120e) (w 0x17740378b3f0f06 0x532324c1690c72 0xefc1ae83930462 0x18c42d8c5718e6)) (q (w 0x236c32b870f0cde 0x2b4443987e31166 0x17ec2fb85f90bde 0x97432485d30b9e) (w 0x1a4c3c089110a1e 0x2cfc3c689070f06 0x18e2ee806f0c72 0x14e029805109e1)))) (q (q (q (w 0x13340298a0d0a19 0x24fc56989110a1e 0x17740378b3f0f02 0xd74621414d8c72) (w 0x1f4c40e850d06aa 0x18c11784e7029a 0x2cfc3c0893f15a6 0x53631c85dd00de)) (q (w 0x804118c1a7129d 0x1a2c4228b6f0412 0xd741b18873101e 0x244426680530a1a) (w 0x19263c0893f15a6 0x21ac3d8c3630a19 0x2b4c0a686490fa6 0x2cfc3c0893f0a1e))) (q (q (w 0x18c31c85dd00de 0x310c1b78c76829b 0x21cc08183550c93 0x17ec2f787e5104a) (w 0x139c0198063029a 0xce2031c5dd045e 0x1dd41358c7b0906 0xc0407e8105098a)) (q (w 0x17dc2fc8c7303d2 0x236c1b7853f125a 0x22cc439885b077e 0xd041a488950fca) (w 0x18e412e8169069a 0xcf42ee803300de 0x177426689e4829b 0x258c63a43bf8942)))))) (q (q (q (q (q (w 0x214c0818b6f056e 0x186c49683bf103a 0x2e1c621835d06de 0x139c2ee80330696) (w 0x19221dfc639067a 0x1f9441284c58206 0x139c2ee8033077e 0x1dac4a743bf867a)) (q (w 0x7345b782090402 0xd2c40788450206 0x2ccc30d453f8686 0x21cc46d8363099a) (w 0x8bc01983bf0a7e 0x1e0c349814d1222 0x1bc59f8781127e 0x1774279850f0c72))) (q (q (w 0x20942628872877f 0xefc2fd85ef0fca 0x1a4c031833d029a 0x2cfc3c08783127e) (w 0xcc0378639045e 0x18e27385dd09e6 0x2c0428385791071 0x18e443f87991276)) (q (w 0x5362ee803300de 0x113a1d1c5dd0745 0xe8c42043bf840e 0xdc46008a1c8747) (w 0x4544fa8b8706de 0x15e4420444f88ce 0x5360a683a2898b 0x18121d1c5ef0989)))) (q (q (q (w 0x1854180882912c6 0x202c41c8103039a 0x15e429fc32501b2 0x113c2f48783122a) (w 0x18e42ee806f0066 0xcc1d1814d0786 0xf0c18480630bba 0x141c2cf85e6829b)) (q (w 0x20ac41c83630686 0x1bc31c88310f66 0x177401985790bba 0x119c09e43a380c6) (w 0xc240a683a2827b 0xc2403184c50786 0x18e1e185dd0066 0x24ec58085150ffd))) (q (q (w 0x1bc31c887f0f32 0x25e20a6c5ef0bba 0x1e1c4d18773039e 0x226c1808209134a) (w 0x1432184c359056e 0x113e1b183a38686 0x18543f783090fe2 0x14542f38783122a)) (q (w 0x1fdc3d585dd0c72 0x5343ff87eb0bde 0x2e1c2ee803300de 0x147c11289708613) (w 0x201c5c383090fda 0xc262ee84f31002 0x31ba324cb3911a9 0x1454324497186ba))))) (q (q (q (q (w 0x21fc3cc893b1602 0x17bc2ee806f0c72 0x8244b1875892f3 0x2dbc15b8103039a) (w 0x1d5a4ecc855103e 0x3f4082880d178a 0x18544ec8c230206 0x14542f38783122a)) (q (w 0x1774019806f0c72 0x65a4ecc64912f2 0x21b41b1834315c2 0x1e344838781127e) (w 0x8a410086ae832f 0x3f4082880d0eae 0x1edc3d846af8206 0x24fc5698c81108a))) (q (q (w 0x113c40747b18f02 0x1e0449f8ad30f5e 0xd8c118444f8bde 0xe8c4a7423186ba) (w 0x1e0449f8ad30df2 0x2e143fc43a38bde 0xe8c0d3811111f2 0x2dbc10082090462)) (q (w 0x65c35787b1089e 0x179c3c189150c2a 0x177431c86130a2a 0x1bc4ec86490bde) (w 0x65e2ee830912f2 0x25f4233810318a5 0x2ce447142318bd2 0x20ea0cbc309032e)))) (q (q (q (w 0x2e021d1c5dd1946 0x18642b78b290752 0x3f408289f506ba 0x2c0428183a318a6) (w 0x1e64233893f1276 0x18e443f82af0f26 0x17bc2ee803300de 0x7fc1278424889f)) (q (w 0x1d5c28f8225183a 0x40c07e81051016 0x2d2403884248c93 0x14fc212c471044a) (w 0x1abe3098649170e 0x2d240358c1d1395 0x1ec640584711316 0x1ecc06c83630b3d))) (q (q (w 0x17743c0893f15a6 0x36619e86390bde 0x307449b81110751 0x11c44c58b4900d6) (w 0x8c418080d90a3e 0x17740378033170e 0x1ae30986490c72 0x230a06cc50916f9)) (q (w 0xb443e443c38786 0x29845838c0a9077 0xb6412f493786ae 0x126c00b425f85a2) (w 0x272e1b28ac092f3 0x5024ecc047074d 0x24b405e80711442 0xc841b8836f05ca))))))))) (q (q (q (q (q (q (q (q (w 0x5ae16c816a925b 0xd24f2c37118bd 0x15940f84a0d856e 0x155457641f18862) (w 0x2be449089e2943b 0x90c4954a21960e 0x208c655822c8487 0xd2c1a6822d90b2)) (q (w 0x122421f8a66944b 0x1b2427581309453 0x151c38e44eb8cce 0x3cc32d4a3b8ab6) (w 0x100c23a8bfe948b 0x252a23ac9b314aa 0x197439b8a3b094a 0x6f40e182c90d02))) (q (q (w 0x17bc31a83950726 0x293e29a83389297 0x29461aa83531019 0x75a52dc25d1175) (w 0x1f7c44883c30466 0x29ce2f78635115e 0x299c3bc82f5164d 0x258c034875c94fb)) (q (w 0x1e1c0e782eb01be 0x1f844c68cab056e 0x2a1642c8823086e 0x56443b830701dd) (w 0xc0405e8c1f1446 0x1f845c98355134a 0xed45b04a89863a 0x301c1e583d10eba)))) (q (q (q (w 0x2a461de82c50a3a 0xeec095823509e1 0x195c0b8870f0332 0x199c3568b030736) (w 0x1e4c3cf8911120e 0x6fc43f80f50926 0xc5428480d9045a 0x18d445787df0786)) (q (w 0x13342f08a250bde 0x29bc1038b6881b3 0x36441f831d025a 0xd944388a9111c2) (w 0x23643f0835d06c6 0x230c12e88e7086e 0x11ec19540d988d6 0x15ec10884a504be))) (q (q (w 0x24fc2a284f1147e 0x17bc31a86e31222 0xeec39d83430bc2 0x1f7c457865d0e22) (w 0x1e4c5ac8a728333 0x2b2c1c98ae50332 0x133431a83c31606 0xd0c28485e100de)) (q (w 0x97e1dd8a0e8333 0x122438b870f0ca2 0x7d41198a5516b2 0x24443498915159e) (w 0xd0c0cc86fb0dfa 0x20ec2848a8510e2 0x18d445787df1122 0x133412e88e70bde))))) (q (q (q (q (w 0xf0c2f0806f0832 0x2a2417f8b688333 0xc743f08355134a 0xebc4d044a5907e) (w 0x95c17b81250c9e 0x10fc23d877914fa 0xe544a581d30912 0x24fc4838729147e)) (q (w 0x1e4c3cf87990dc6 0xf0c4b587c90592 0x18d445787df1122 0x4961a1806f0bde) (w 0x934180821d13cd 0x216410182e906b2 0xc742528871024a 0x208c0cc883f0a46))) (q (q (w 0x1784266806f0832 0x23641e18a9111c2 0x230c12e88e7086e 0x233c47680d908d6) (w 0x4962478b2081b3 0x1f43fd89f11069 0xd742ee8639062e 0x2db43c1407d81b2)) (q (w 0x141c03185e7063e 0x66606c85dd0c72 0x364403814d0fd9 0x21b4500882a829b) (w 0x1c2456f8b9c84af 0xc743f643c395a6 0x23f420cc3090a2a 0x177431c85570332)))) (q (q (q (w 0x11ee40385ef01b2 0x141c184831d0299 0x21fc3cc893b0bce 0x17bc06c85dd0c72) (w 0xed43b9414d900e 0x2640f8889b171a 0xc263f58937056e 0xd7423d87ef029a)) (q (w 0x177427983630fe2 0x1fba252c7fb01b2 0x12941a5834d0612 0x1fec3f8880709e6) (w 0xd8c1ae80d90bba 0x129603b897a8613 0xc2603e85410611 0x36418f8063032d))) (q (q (w 0x22f44f88839032f 0xc261ae83090ffe 0x184c4dd80330ff5 0x6622a2c0d90bba) (w 0x22c43f788010696 0x126424d8c0b126e 0x1774279814d0fd6 0xd741b187f1100e)) (q (w 0xc243fd87ff01b2 0xe8a03ec54500fa 0x150403e41998d5e 0x17743d2814c80fb) (w 0x14342f3414d81b2 0x11ec21387ed0a2a 0x3642ee87a50c72 0x201c2f787f70f56)))))) (q (q (q (q (q (w 0xc260a687eb06aa 0x2e341da813b07c9 0x24dc04c849b03e2 0x1fac3f782b71136) (w 0x6400887728277 0x61c52988f687cb 0x2f435e808d090e 0x24541f28a7b11ea)) (q (w 0x4ec3c1836f06e2 0x1fb444d85150bce 0xd2c3f78427056e 0x151431c83550612) (w 0x177427987a500fa 0x1fac40385ef01b2 0x167a09dc7ff029a 0x53606c85dd0c72))) (q (q (w 0x5342f385070831 0x18e409d87f10686 0x3642ee87a500fa 0x1ffc40387f70f56) (w 0x11c44968a008277 0x1f9442088e30a3e 0xc7c0cb8063089e 0x53606c85dd09e6)) (q (w 0x2804089822306f9 0x113c47188411316 0x184c18f819700c6 0x53406c85dd09e6) (w 0x21020a6c13b0a8a 0x66406c42238a7e 0x40c2124199863e 0x6643f2882511c6)))) (q (q (q (w 0x3642ee84f30446 0x8c20ccc197063e 0x18c0cc87991276 0x1e942a28639063e) (w 0x53409d80d90bba 0x88e18f82308333 0x1ec430281cd0ed5 0xe8c324806b170e)) (q (w 0xc7c06c86130c2a 0xc7c0cb8063098a 0x18e41118783122a 0x177427987a50a8a) (w 0x53409d819901b2 0x20e42a5859e80c7 0xc7c0cb81990462 0x17743d2807d0c72))) (q (q (w 0x1f4c0a6813b01b2 0x18e03188db114a 0x137a035c48915e1 0x173c4a883ad0ab2) (w 0x53624d8c088277 0x12342aa81bb1291 0x23f45ac83951596 0x1e0c48a85ef069a)) (q (w 0x179c3c6890718e2 0xc5c31c85dd0a2a 0x227403e88c501b2 0x18c45e887d0f96) (w 0x10dc29185be832f 0x88e2bc88348333 0x177431c85110d89 0x148c252423181b2))))) (q (q (q (q (w 0x18ac2f343098646 0x177431c851105ae 0x65c111437d81b2 0x65e03187fb0a8a) (w 0x824111c31f16dd 0x40c15b89630efa 0x1434427834310ce 0x1f446285ef1076)) (q (w 0x20640e687cb113a 0x179c2a287fb032e 0x22f418b85dd0a2a 0x1f606c863900c6) (w 0x20d43fd85790a89 0x1c2203ec06300fa 0x15fc5a541978f7e 0xd0c30d88e315b6))) (q (q (w 0x1e0449f83630bf6 0x199c5548783120a 0xc6423485e90f1a 0xe8e06c86390bba) (w 0x1066640834b1335 0x199c54e8adb1125 0x2b4c3c189050f1a 0x17a43c0893f0bde)) (q (w 0x18e42ee831908d2 0x71c0c3442581b2 0x28fc2bf8424884f 0x17a43c0893f0bde) (w 0x18e42ee831908d2 0xaf4660444f81b2 0x24c1048c4488f7 0x18ec39744a58022)))) (q (q (q (w 0x263414f44c584ce 0x5542528a7b098a 0x138a279c159067a 0x14b41d28717185e) (w 0x10dc359450d80d6 0x15428683ab0a5b 0x1a4c482803309e6 0x1e0449f861915a6)) (q (w 0xea407b80f301e2 0x1d541198515073a 0xadc19e8155094a 0x1e0c48a85ef02b2) (w 0x177418c84690bd2 0x129437c80d90c72 0xadc19e815502b2 0xf3425f85c080ab))) (q (q (w 0xe641d482c7086e 0x6dc43c83b700f2 0x18740c48099011a 0xcc08e8055031a) (w 0xadc19e878d120e 0x17bc30c856f045e 0x11a42f48781127e 0x36431c85dd0632)) (q (w 0x28fc250889f01e2 0x11a42f48781127e 0x36431c85dd0632 0x16fc1e484c280ab) (w 0xa7c397843d01be 0x29ec279817502f6 0x18642b78a3f0942 0x17a43c0893f0bde))))))) (q (q (q (q (q (q (w 0x56406c86390bba 0xf2619e8155094a 0x1d641e4851d1485 0xcc0aa8159094a) (w 0x18642b782b7067a 0x17a43c0893f0bde 0xf2606c86390bba 0xea425fc51d09f1)) (q (w 0xadc3ac861d056e 0x26443c44f38c3a 0x13cc07f84f9971a 0x2aa422783c9113e) (w 0x1864250856f00aa 0x199c3c0893f147e 0xc6423485e90f1a 0x17bc06c86390bba))) (q (q (w 0xe9c28e83ce80ab 0xc4421b8059172e 0xadc30e83330752 0x247c1e643c990ee) (w 0x10dc348846b0882 0xf240aa84a50752 0x4d4085805d10ee 0x24140198a9d025e)) (q (w 0x8bc15b833d0f06 0x1e0449f85ef15a6 0x11a42f4878d0cce 0x36431c85dd0632) (w 0xa44146878e8793 0xa36199818d0312 0xa7c04680790a59 0x4741d38a7b098a)))) (q (q (q (w 0x5641d48155045e 0x29b415b8b07051a 0x3c41468155094a 0xd941c18b070792) (w 0xcc02a835d06ce 0x15619e80d90bba 0xa360c68c6d0311 0x5540ac84a50ee9)) (q (w 0xadc3f28ca7051a 0xe9e1ae899c8523 0xf2639e82e90331 0x3fc5c68c6d12c5) (w 0x15bc1e484f38032 0x18e430e83a70c32 0xcf406c85dd0066 0x1cba1e4c5ef056e))) (q (q (w 0xa6c43d826f07e2 0x181439e8b0b05d2 0x5740aa8159094a 0x24fc14880550792) (w 0xc6423485e90f02 0x1774040833d0c72 0x15615b827b01b2 0x147436382110eb1)) (q (w 0x212421b83cf03da 0xe0c1f0805d00c2 0xd741b383650702 0x1e3436486670066) (w 0xea448284871516 0x1e0c3aa8515164a 0x177418c84690bd2 0xf32148c0d90c72))))) (q (q (q (q (w 0x12f425a81871566 0x3c457f82c70b82 0x137453c8425086e 0x28fc30c856f0a1a) (w 0x145459282330522 0xedc37c83a90eaa 0x1e343648907023a 0xadc19e89150d26)) (q (w 0x2aac01989570936 0x8bc3c189051516 0x17bc56984870efe 0x11a42f48781127e) (w 0x36431c85dd0632 0x24c21384a48523 0xcc14883c9820e 0xa4619e80d90bba))) (q (q (w 0x1cbc0f4843d13f1 0xfc453d829f0546 0x1b241ae838114c2 0xcf431c85e90f1a) (w 0xcc4ab849b0932 0x2fa21e7c0d90bba 0x12d41e6846300ba 0x2bfc163838f0b82)) (q (w 0x137453c8425086e 0x1864250856f0a1a 0x2c9411983cf147e 0x1be41d487550a2a) (w 0x5fc0aa84a5076e 0x1dfc569829102f2 0x241c3c0893f0bde 0x1a4c3c686c90cce)))) (q (q (q (w 0x126c15b833d122a 0x2a2c555803312ae 0x17a43c18905090e 0x11a431c85dd0632) (w 0x24c150429181b2 0x2c6c564877504de 0x6145ea43cf856e 0xcf439e82e90546)) (q (w 0x255c13d8605056e 0xf2406c85dd0066 0xcf406c85dd0066 0xc041988cae8793) (w 0xf240bf817d0542 0x255c1e782910c0a 0x15424384990936 0x20419e803308d2))) (q (q (w 0x15613d80d90bba 0xccc1f882971985 0xa5c19c417d960e 0xe6422786be8523) (w 0x6340db80f1052f 0xd7430c82910316 0x1d541ce851502fa 0x97430e84f30df2)) (q (w 0x241c3c0893f0066 0x2454349878d0cce 0x18e42ee85e90f06 0x121c2f782b7067a) (w 0xc6429d84690efe 0x13341e143c981b2 0x10f448e4427899e 0x99c397845111ea)))))) (q (q (q (q (q (w 0x26342138bb909be 0xcc12e83670706 0x1e343338781127e 0x11a42f487830d26) (w 0x36431c85dd0632 0xe74604853b067a 0x29ec0ac82b7002e 0x158c2b2815d07e2)) (q (w 0x1334614452d82aa 0x63c5dc81b7099e 0x14fe15b839d098a 0x3c422784bf0eb1) (w 0x18642b7898d0a7e 0xea428a8a7b0a5a 0x5c60483f10df2 0xf240ae815502b2))) (q (q (w 0x1dfc2438489091e 0x24fc019825d0bde 0x1a4c3c689070f02 0xc6423485e90f06) (w 0xcf406c86390bba 0x15942b1853b056e 0x12640ae828c8753 0xadc3f28ca71636)) (q (w 0xa4619e8290851b 0x2b6c15580c70da9 0x6dc0788399026a 0x1864148818b031a) (w 0x5f437c835d147e 0xcc12e861d09e6 0xcf43c68667120e 0x17bc56982b704f6)))) (q (q (q (w 0x17742f48781127e 0x11a43bf84870c72 0x5f606c83190a76 0xa460ae83f11319) (w 0xf2621e807501bd 0xa64133872f11ea 0x20cc53d86050522 0x5540ac801707e2)) (q (w 0xa341d4817d02ba 0xcc02a85630aca 0x3642ee8081067a 0x263c3ab405584f6) (w 0xa464f2899c82fb 0x26721d4c0110112 0xfc61518a7b06e2 0xcf400882090752))) (q (q (w 0x1c5410882f88753 0x137438b8a790ca2 0x121424386090a86 0x5f407083a50a1a) (w 0x28fc30c84a10752 0x205c239899d06ba 0x1e0449f891104ba 0x1a4c482878d0d92)) (q (w 0x8cc3d78811102a 0x145459289150bde 0x11a42f48783103a 0x36431c85dd0632) (w 0xf0a17cc33d051e 0x25c1f843a9889e 0xf0e19e80110412 0x4ba148c0190521))))) (q (q (q (q (w 0xd9c1b283830d22 0x17a43c68667153a 0x11a431c85dd0632 0x24414843f181b2) (w 0xcf417c83c302fa 0x138c59a84de8523 0x194225fc06b074a 0x1844958aa703ba)) (q (w 0xfc412386c70896 0x1e3436487810702 0x8cc28a8b25097e 0x241434989150bde) (w 0x177418c85e90f06 0x112e06c84690c72 0xb1c2e084b51959 0x15bc53c842515fe))) (q (q (w 0x112c51f86190942 0x121c30484dd09ae 0xa4425f83ab082e 0x10c41e1817d01c2) (w 0x1e0449f803305f2 0x24143c686c9120e 0x204440a833d0d26 0x24542f782330f5e)) (q (w 0x1e0c40e8515164a 0x177418c84690bd2 0x30e20bec0d90c72 0x24bc53d81ad035e) (w 0x13ba148c7570036 0x268c05e81af02c2 0xbe60088089012e 0xf0e02e83b50091)))) (q (q (q (w 0x824188820d048a 0x150c21f83a889df 0x2a2c304845507e2 0x3c40228417090e) (w 0x58440b843109de 0xb1c53d8191035a 0xa84151826f0662 0x974008820905f2)) (q (w 0x1b243c0893f0066 0x205419e89050f1a 0x17bc11987af1022 0x11a42f48783122a) (w 0x145431c85dd0632 0x1160be80d9103a 0xd7451f84a11769 0x26c24f882f019e))) (q (q (w 0x209406c85dd0c72 0x4a451f409b886e 0xc4410686c70702 0x17742f48781127e) (w 0xdbc06c85150c72 0x2f4133829b03d2 0x1e0449f809b0122 0x36431c85dd0bd2)) (q (w 0x6453d8825067a 0x37c1e284628137 0x16fc25e8129896a 0x1864250856f14b2) (w 0x182426b844b147e 0x2f440b8417090e 0xa7c0f4826704de 0xeac21b809b0546)))))))) (q (q (q (w 0x57c0b184bf14f6 0xa4400c80e101da 0x1454592817d008a 0x24143c0893f0066) (w 0x2054040833d0d26 0x207411987af1022 0x245402a88250bde 0xc6423485e90f06)) (q (w 0x11606c86390bba 0xd7430c856f0331 0x1e0449f8033133a 0xc6423485e90bde) (w 0xba406c86390bba 0x58440b409b9016 0x440448097017a 0x2f40488816812f))) (q (w 0xa4400c815f02c6 0x99c137809b012e 0x80c17482a30536 0x20419e80451016) (w 0x15441280d90bba 0x8b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(7,66497782988259536415957033),(9,4219248810406530747288944932692101),(11,128657491853445),(15,128657491853459),(16,128657491853475),(17,1080952980809744496),(25,123153826103381),(26,89070979162196),(28,126033025614159698469126149),(34,584364222207911927055823110169),(41,13208400238713586335751),(42,463041866527280198554891812889),(49,8523522072),(50,1188972292932182020),(53,12544348970109601751108),(55,69826907906105),(60,756688309946753156),(62,1040408),(64,131949919125589),(86,14942214005766452543494),(93,103366643687583),(94,95668115996806),(96,23576857594766550171230217),(98,23575750731575332442406921),(107,8560230603689764896913),(108,1040504),(110,68009641311114617072746632),(114,124826092412243085021601811),(115,124824616366432827151122451),(116,15101313171),(124,837738257751842874),(125,1008895387510186133),(134,66497856833787026402869393),(135,152834129715218),(139,38388006967746290386403369),(141,11678179472),(144,66497782988259536415981609),(146,170159794863455340866845523977397321875500),(148,349848991524193849115042146015105627857036),(150,855785095612629112),(156,55616823408919120069165201),(157,32519827695368903162382246328361554065241416007686),(158,6789122479188201341017),(163,703177749821822150881258446868),(164,212522434562944746281378621978594027842483066687766532),(166,8634089657922894405732),(181,96718788205899970341216273),(182,855786741591015451),(192,427433869561422694720931460888559387893810),(203,14499618272979467206663),(204,8892402629996791070889),(206,6530926617748053295238),(208,113643749955258443870175257),(211,12751937683),(212,6936818033366131671174),(213,1004400035360940166),(217,12349391007),(220,96718788444592949615108121),(226,193132549993065123368197554182),(233,14462598659850205601798),(235,19084350965660391227104734976424084851102505997898475012038662),(239,130869835760325128897200163),(248,72846082657519208192385181),(250,107598235323386772274356229),(253,170159296078386367733228142054230097788934),(254,55616971036922052972101768),(263,6896333739189262393687563527487508),(266,1324083581899038754),(267,1324114368627277863),(268,1324114368627269666),(273,95118762942617),(278,8301890619910889242652),(280,38388006967745191076134968),(281,114852675792889671651598413),(289,11955216532550472249204274581060983976722094450910298155317227706824851462),(295,8560118005452542083217),(296,1892521),(299,855786190627356712),(300,17114587260),(301,89464347826477860678557704),(302,8523751509),(303,886463599936530901493638045731),(304,13134563722822712401961),(315,986391685037916307),(325,1144042962843959422),(326,4746640981934322918713412719443996),(327,1058449279075852442),(329,855787295844196525),(331,47251111099705058041722556328686271144244941313579520921575455025528137044871257778192390),(339,108203214755541699262816303),(343,38388007003766842812989469),(347,102815948365981),(348,105015240040582),(354,15503917203),(358,911162558709718158708312498217),(370,1085464828318040198),(375,131953275011240),(376,107599010140682712871411717),(377,16108069036),(380,465521978436646063542977470492),(388,132502762365081),(391,911225423405762961284088070160),(406,837764097080401978),(424,6899911038815594446876),(436,17114734823),(437,68177841954857),(446,38387564191822785907458093),(451,90719508168744),(454,5679304972469279088229896826331158),(462,89070240825411),(464,6896326306411350215975420320514068),(465,569490804602268935475058343952),(466,250093812170447533423001124868),(467,102815948292159),(472,1459212463857246212),(473,1459221259950268420),(475,13691822212),(477,2670663),(479,92919806705788),(480,7010605016259045916700),(481,7563903741933061709833),(484,72846082459341030962634892),(487,4787188469981076264237458634457212),(489,4746640986165563165758628195041413),(491,13134568228071808999492),(496,402940849268158955616610191146901699764232),(497,14942340130748496445506),(498,89070643503128),(500,4464621020978277064736),(501,986377388634980484),(502,1058434982672908420),(504,2576076493046818705468709010571282),(507,131952670539881),(510,12544182333624451440660),(521,465521978473571079637641101456),(524,12483657789),(529,633898146455031147736273125552),(530,2576175533388707858438123742724102),(531,4259616578595181719771503345001663988222148638),(532,1080995317913796782),(534,184723389906960),(541,1085462628489437329),(549,95044101573667316370583991966474596558642896278011910),(551,2576175535806559569724976130064390),(560,262473514794747216138363715609),(566,8634089657921954881656),(570,517250467943934561645897938932651497324593),(571,1035916984737120284),(572,13134644787066249257001),(573,4564086912172056045281203316686982),(574,10404346509174138716187),(575,129661795582611912733138970),(576,4543725268964838428998696873033861),(582,14020102025497146785821),(587,1556633),(590,2271904721873569903487988042694662),(593,68009087958339149519355932),(594,72846488341756046990352517),(597,3006759),(600,1153061708513804422),(601,31060478086753810142563901247825128118611194486790),(604,72846562344937564032180400),(607,2182528079817193615768989173198098383392700791180299911172),(610,2509133314558236669190962952344598997718057092),(618,10921229162901490040839),(620,95119098486937),(628,57430913249730451154599976),(629,71948319187201392043941257715529187336),(633,557139515535317968272617586835),(636,66498963701488990584733843),(637,1148550411701772454),(646,17879270029863089540814704556343839822018087855953677570326532),(664,124826092376219787239112746),(670,46528334626501792944210357205055176708),(672,1253439),(674,15033425944),(681,89070979162191),(692,4612235519708495192096),(694,309511609325692409054964686870),(696,84628054382817771708948502),(697,32039854998555396720312336),(698,55617081717386495296479377),(702,2118825353153403919415103894288856925836935193),(703,14093889002893577347119),(704,13503521126143666995246),(705,13503584177088541573166),(706,13503584177088541540398),(707,13503584176538450182190),(708,1085496718316232877),(716,140203706269883),(717,1144045712696983723),(749,15532708014095745040434),(753,4564089387749903233204486890913820),(766,14610172612439882014726),(767,732891937394506636878170759173),(769,316950433490434824910536146980),(770,90719507546152),(778,1711437685778587693),(782,990887036314665093),(783,12544182333623511703572),(784,9482671416006336250025),(806,24483551959483569500528649),(807,14499438098204019703812),(808,14647012050793696116740),(809,38388006967746293205008432),(810,14794766178158820032578),(812,3318039),(813,15089733908562725355524),(814,15089787958356128956422),(815,14351918195407746891782),(816,21270102322023834915503390625787805716),(817,596749063320563530166000779398),(818,3514653),(819,3547417),(820,131950053400696),(823,3252489),(824,3350793),(826,3219725),(827,2629913),(828,3350797),(829,66497783024292733092102268),(830,14462598659850004201478),(831,32040223973968166032490512),(832,14794640053176776130566),(833,127243058301481241373081635),(834,212522434585259103273066868442397856799337966311882756),(835,124825206662251983023669283),(836,594277716676922830830563393648),(837,316950433490394291414176735273),(838,61147084234342491280279994430143053840),(839,3252503),(840,2877899257575767162896),(841,3416421),(844,3449113),(845,2596457951152719667373892253720598),(846,113944505377854945593819144),(847,3186971),(848,3219739),(851,3416349),(853,103366643802282),(854,3547421),(856,114852675792889670980509756),(858,2596457951153642117196160751337520),(859,128452869835063674763231274),(860,3252517),(861,1603340847951945795),(863,85949270261269239327721245964291506846385527939170431398345782461269759229977),(864,3350823),(867,2454463747326441660207795185958948),(868,3547433),(869,3219755),(870,38690312263674935806197805),(871,21270224100671354795375788899416391760),(872,3416365),(873,3547437),(874,2271823009066154195719340926566406),(875,3285297),(877,11252991316006586122306),(878,15385134061506068627506),(879,3481969),(880,684613671397957656),(881,3383611),(884,3547451),(885,3219781),(886,761192456376385564),(891,3350847),(892,89070240825351),(897,11843386222602208739384),(898,3219821),(899,425883413369146834369548369936),(900,14499618272979467206722),(901,3252549),(903,3252551),(905,262473514794756239832709087236),(907,14610298737421724516418),(908,262471399174598936929398964252),(909,3252585),(910,15053020595190753755202),(915,933445479859504793384852684860),(916,3449173),(917,294662374184427781890899476500),(918,89070240825423),(921,56493914026245097105397045890795118601),(922,254443782487278882599412736104065745586019662980874256),(924,774708206148550700),(926,756693807639068712),(927,299614134341569300789526421540),(928,3449189),(929,3121509),(931,21270041536699583187071434083579592774),(933,170159296240658023963203384202573593575430),(936,1144003375592931454),(938,89070240825444),(939,729668911339962396),(942,89070240825464),(943,2515296122368746757360160516620332),(947,13872528070709923864664),(950,6428530775324450166269319204535611817469426021026901715525638),(953,729666712316706840),(954,89070240825468),(955,57430876275142872000725020),(957,123156175143044),(958,89070240825428),(959,38388007003777838399291448),(962,1280743930656749596114773198525300468883752734900941666555010849636377),(963,842268248611356806),(968,128657491853396),(970,14056995511447354933336),(971,8043699253277296517204),(976,140200283406486),(977,517249969199395741771411336492162601959430),(982,316950432973831391611973926944),(988,1080956277935153192),(990,72844569817319787793203334),(992,62870636635070970534658181),(994,140200350539946),(998,1058448727910678691),(1004,9371698170855431282807),(1006,71636086715060426458071173),(1018,1153061708514549982),(1020,11141324950),(1033,140200283291802),(1035,1053962173263609884),(1049,1053962173263708200),(1060,3286111874179291240596150509764612),(1061,128654404575399),(1062,1053962173263740972),(1072,8634089657920746111004),(1074,1053962173263855674),(1083,855787295844049043),(1084,8043699253277296402579),(1085,71333523232275341860118673),(1087,14020102025499227365405),(1089,77077913344507014825640081),(1091,123156577591401),(1093,13135149190774271000612),(1095,128657491853432),(1099,103365704229012),(1105,124825317342716425280978979),(1107,316950432235930115561029345305),(1110,1080992568060772464),(1114,68727060930644),(1116,628940037776913478527738871934),(1145,131956831363177),(1146,1013405584475791494),(1147,584365431650461100515561529484),(1148,87421711712403),(1149,3121529),(1150,2596457951153937301130137123127352),(1151,14020102025498287636539),(1152,2150158270771006118228631549427716),(1153,144296506903552030783294527340900364894212),(1154,3416405),(1155,3547457),(1156,15975159623998475993120),(1157,837762450497617978),(1158,3088705),(1159,13909421526418192793632),(1160,3383655),(1161,77380144799411771899379857),(1162,3416445),(1163,11843386224801500274717),(1164,14056995479007869206560),(1165,584378427639960483573290868876),(1168,1085497816955330684),(1169,77379554490088964238868637),(1170,130307162087642),(1171,96718788214908819870162985),(1172,23575750763100529028571140),(1173,15237560108916392214578),(1175,1062952328209211555),(1176,7464758668540010178841450373316624),(1177,140199075192976),(1178,12752068758),(1180,111225898279995991730724909),(1181,3449209),(1182,455614226734465448600736432248),(1183,3383679),(1184,31060032041904991241058490585123902963643255521296),(1185,3121521),(1186,118757524660360),(1187,29233155101421758013821254339678664142141782171668),(1188,2150158270771006118235229424582662),(1190,1004422574141300882),(1191,837758600931737658),(1193,95668115996756),(1194,113643749955258445749608504),(1195,8302030231502895423635),(1196,38690090826179362685386788),(1197,101165875511440),(1198,2596457948433374528592112544874544),(1199,13134626772667739963428),(1200,101166412488854),(1201,68008977214817165452148883),(1202,14020102025497213894715),(1203,316949224417000701652518699040),(1204,3088685),(1206,316949223900419809994613325856),(1207,15503917206),(1208,96721112801898032674447389),(1209,299615645498785256886937845785),(1210,4464621020978142847008),(1211,127008694321302),(1212,8634089657922894405765),(1214,1693439229918904348),(1215,517250467903283076358683720501129640132614),(1216,314474553374970578962299191352),(1217,1720444884228038715),(1218,131956428775545),(1219,2596448046424069941616957513465892),(1220,49852094148566569341403767552728121356),(1222,842268248611332230),(1224,8634089657921954881660),(1225,455614226771372458542221107320),(1226,140754602959038),(1227,316949224416928644058480771104),(1228,15033794621),(1230,104466155413658),(1231,544759510679549847462653173900),(1233,103366643802285),(1234,103366643671197),(1235,8117414157133615825029),(1236,14020102025497213894707),(1237,96718788498637245661970477),(1238,77380661380308926557708457),(1239,309521886523464343041457225784),(1240,11806492702015035154441),(1241,14020102026598940508220),(1242,9408911454712460968123),(1243,13134969048988400787554),(1244,13134626775416653520932),(1245,139653010366582),(1246,14352044320389790793794),(1247,13872523567110296502328),(1248,1693423287000563768),(1249,127008492945558),(1250,797232802361991302),(1251,15973810407),(1252,37783433413506082292596777),(1253,314467600464862586586305527814),(1254,311984466277949301900057903110),(1255,121506639339669),(1256,7708197101385844351988185782779940),(1257,6936804515419886288936),(1258,12349391001),(1259,13134568226422339739683),(1260,887299847174111366),(1261,3514649),(1262,2596448042192239065448278172811284),(1263,119859250946199),(1264,128655344099495),(1265,71334187369106840803901597),(1267,89070979162232),(1268,102814874501267),(1269,104465954054307),(1270,9445818463005818880169),(1271,108207457578744493640572998),(1273,139653412757623),(1274,12752191641),(1275,7221379649562506678158901750562836),(1277,96718788214909369625845785),(1278,12349390995),(1279,127006345199785),(1280,15503704233),(1281,114852675792889672457035836),(1282,12433456811741953523718),(1283,7221072671868414098366813877084258),(1284,15503532185),(1285,131956428775549),(1286,842268248611397716),(1288,12544339963460102823956),(1289,1711438235534458939),(1290,14020102025496744124445),(1291,10404391516031340994578),(1292,2596366324850281586939699478577160),(1293,3088753),(1294,172884213794315999364966709908897563541510),(1295,132507124949158),(1296,40047739927341886503947795601177157756),(1297,1085468676608802961),(1299,1040434329870999715),(1300,316950433490335737471323045908),(1301,131403183644834),(1302,837765198806908986),(1303,38388007003769042037604408),(1304,113643749955258445749223465),(1305,113643639274794003491913769),(1306,131949784834093),(1307,1032480683002335215376782622780),(1308,972878685320454280),(1309,123315045777652445849600045),(1310,140200551514246),(1311,115457138711705835902058558),(1312,8634089657919538003996),(1314,1012660644244231229599742214148),(1315,1044956624082018502),(1316,316950433453518819314602049624),(1317,15503991006),(1318,77380661380310575825158317),(1319,1067482316921069722),(1320,103916398542876),(1322,14020102026598940377148),(1323,13577380161132188991567),(1325,15033426033),(1326,314474553374970578962299453496),(1327,1058450378654703789),(1328,1058450378587480221),(1329,13872523567110296109097),(1330,122060287819929),(1331,2596457951152867254853227287904276),(1332,140203706294462),(1333,96718788480622847420923929),(1334,1556615),(1335,12752191647),(1336,3137913),(1338,855787295844180131),(1339,1076462577201275042),(1340,89464606297072073175277604),(1341,1085464828586475654),(1343,12752191635),(1344,108207678930658481849253926),(1345,72846451448269549845381283),(1347,7708157487304587147752997806112788),(1349,12544200349672429264915),(1350,15768827496442123310264593983873584913044992463107832351424518),(1351,53839737680053527868115015603807658009),(1353,115457138711704186299146302),(1356,111229993524735999197642800),(1357,13134969046789176180772),(1358,10330573020586223763473),(1359,8486331028607679537299),(1360,123155771564057),(1361,1080995318115123374),(1363,14610393306415822405638),(1364,10330573028832560971783),(1365,1531274456747122755),(1367,140754602672239),(1371,140754603065563),(1372,8707854109071897624645),(1374,123156175167516),(1377,6051198665896525602885),(1378,14020102025498623565884),(1379,846777896626495621),(1380,95118829961340),(1381,96718788507643345405075497),(1382,141295700803684),(1383,126035018231857714397929491),(1385,14093889002893577470031),(1386,115457138711704186634117151),(1387,3791262811320206461029392480079714459777548292),(1389,84628312650745602659000340),(1390,96718788214907169595924497),(1392,96718788205901620615438377),(1393,123157986246684),(1394,96718788205901620615307289),(1395,1531272257522393108),(1396,105793553430140524098207764),(1398,2576128490155799620174094440464390),(1399,1080967821934297116),(1401,1787984032748314628),(1402,1071986469458272429),(1403,96718788205899970810945553),(1404,70729687574825176061419644),(1405,10330573028833030774791),(1406,96718788507642795649245225),(1407,435610613691051214656418567294653061865493),(1408,13872514559911377305656),(1409,11806492700914516959249),(1411,986392784616775837),(1412,71335257415371104779002013),(1413,72845344643623477736407197),(1414,837758601670074426),(1416,7221379650771543236786418746949652),(1417,77380144799411771899748512),(1421,128657491853436),(1422,119988322832710093093519364),(1426,1032473428561955796012945842181),(1427,118780098020886115820675078),(1428,130857454854307),(1429,911162559152462536124746473520),(1430,132507124949155),(1431,126035018231859363464044579),(1432,7464387286528667300128649938157616),(1437,386269332112014665571836854288),(1438,14020102025498220527661),(1439,13872528070709252390953),(1440,140203907727585),(1441,111225898279994892218408969),(1442,102261628313658),(1443,102262165545018),(1445,6896254500448536351590745613926406),(1446,140203907670241),(1447,13872789270140784427064),(1449,71335294173751263511289996),(1450,6166152132737644098795068606185488),(1452,14020102025498220863548),(1453,1032480683002407275170045272084),(1454,105015105847459),(1456,13691822217),(1457,7969822190145161576581),(1458,127005942374550),(1459,1153061707440677054),(1460,8892159398779179745414),(1461,108203214796077944535818278),(1464,13134590746619634556964),(1465,140200082006185),(1466,94565583978545),(1468,6899753392486329188380),(1469,9408839381174296338594),(1471,11806492702014297055249),(1475,1507463),(1476,140754603065531),(1477,89070441889820),(1480,113945981428173751968301116),(1482,62129722654765),(1487,71333560125763489614766213),(1488,56826413324834500674486412),(1489,1058449279075770522),(1490,56826007564026570526187660),(1491,115154907247760340576239661),(1492,141295700869232),(1493,14020102025499026227260),(1494,63477735959042048969172322188534693918),(1496,6936818046560472563859),(1497,131956429094961),(1498,1013431976714698912),(1499,16107110509),(1501,6789122479188067024985),(1502,114852675792889672456699949),(1503,7047118889),(1504,16107184249),(1505,11275149396),(1509,96718788444594050402025513),(1511,114852675792884723245228092),(1512,2596457951153937256091941759057976),(1514,103365435752596),(1516,13134617770966043172905),(1517,107598567396306946577735716),(1518,389116148447640658537902393089931068797985602821148905167323329266774229899638684053770731526),(1519,140754602934335),(1520,14020088511401206521916),(1521,9408924976504311513222),(1523,15348267596606083891256),(1525,9445881516151260635344),(1526,1157565307067269232),(1527,84630304899105562887897096),(1528,1053968771273293926),(1529,128657894621388),(1530,140754602959035),(1531,1148547113099509926),(1532,9408924972108949561510),(1534,66497819940297229447889030),(1536,95668116070537),(1537,1148544910921769104),(1538,1148519071727353990),(1540,128657491853412),(1541,1053962173263577112),(1543,140203706245310),(1544,57430913249734849201307782),(1545,140203236507823),(1546,311994440469385969397242396678),(1547,15033442425),(1549,1044949476048150661),(1551,92919806705784),(1555,3590400008393826925417151290744868),(1557,11843386222601269084216),(1558,6383303118964600709204),(1560,13134581738870691110948),(1562,96718788480621746902605856),(1566,1724948484392157240),(1567,8486358061202237882518),(1569,8486358061202238013608),(1571,92919806705748),(1572,67706635061430818631229586),(1573,2596457951153937301127937294794812),(1575,96718788480613500296888349),(1576,972878684850667668),(1577,118759605084308),(1579,103916399198252),(1583,860290343769342086),(1584,115460643881311866740228214),(1587,96718788498637245661945897),(1597,8043627195683057139858),(1598,7231862351355605778565),(1601,1720445434923180094),(1604,123156644962365),(1605,8670748931397872910470),(1608,163420175698326013180670689284),(1609,693273021504043192437245681669),(1610,72846488337252447765635206),(1611,95118829961336),(1612,972886384317628497),(1613,761199056936648728),(1614,6899838970221339934748),(1615,1080952981548081264),(1619,89070442086428),(1621,842255051987976220),(1622,14899937427),(1624,89070442053660),(1625,10201014313),(1626,10201563193),(1627,12416155688),(1628,1747418646726123524),(1629,15385161086953734184989),(1632,557139515535259412681167306886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261709 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7451f84a10909 0x17a43c0893f133a 0x1dfc24386390bba 0x36418c84690a76) (w 0x2462b18565102e 0x29d4180830303cd 0x1d5c084826b0402 0x1741d587dc812f)) (q (w 0xe0c57683e107ae 0x1e3436486670702 0xc642f487830d26 0x145429d86390bba) (w 0x3cc588409b81b2 0x1a4024415f8a1a 0x26c30c815f0756 0x1a4c4828781127e))) (q (q (w 0x8cc3d78811102a 0x1dfc24489150bde 0x145459282090a76 0x11a42f48783103a) (w 0x36431c85dd0632 0x109c072409b817e 0x24fc12e836707e2 0x24542f782330f02)) (q (w 0xc6423485e90f06 0x57e06c86390bba 0x4bc0af82970c31 0x2c4406f8447036e) (w 0x10f404d80f10076 0xa641338331017a 0xcc12e851505f2 0x199c4838781127e)))) (q (q (q (w 0x245434989050f1a 0x18e42ee85e90f06 0x1ebc408881d102a 0x14ec3bf84890bde) (w 0x82406c831908d2 0x58c04b801114f6 0x2440b0811d067a 0x26e2b18565102e)) (q (w 0x58c04b820917a9 0x205c048811d067a 0x26c40585630aca 0xd9c1b2892882fb) (w 0x2b6c24e4291902a 0x28fc30c8399052f 0x1f040db81350522 0x99c05e80bf087a))) (q (q (w 0x5f407880410532 0x29ec04d80251016 0x58404b80110412 0x159440b809102c6) (w 0x1ebc2f780450ac6 0x9ec02a8825102a 0x24fc019825d023a 0x1e3433389070f02)) (q (w 0x18e418c84690bd2 0x3642ee8081067a 0x23c24c884c8083 0x6c47a80bd0312) (w 0xdbc18187390f9a 0xc0419b8bb1134a 0x82c0f18338808b 0x1161a5833d008a))))) (q (q (q (q (w 0x1e40d4805b0799 0x12ec0e784b7076e 0x1140c681870936 0x8bc19e8033023a) (w 0xc42022c0d90bba 0x212c138808f0236 0x2e8c58383330042 0xcf41a580ff0e72)) (q (w 0xdc405e4055808a 0x15bc596885480b7 0xd7403cc619089e 0x1e0449f85ef00aa) (w 0xc642f480f10f6e 0x36423486390bba 0x1141a580ff0e72 0x15bc50f885480ab))) (q (q (w 0xccc1ae8619089e 0x1e0449f81e103c6 0x177418c84690bd2 0x1edc2f7833d0c72) (w 0x3302048c0d90696 0xccc01082710936 0x25e5d1801b160e 0x62c24c849b0041)) (q (w 0x15404b8b5d11ea 0x1ce400d8ba30122 0xcc02280f101fe 0xd2c19e80d90bba) (w 0xcdc4d28c5e808b 0x6a202ac011010e 0x154048c187039e 0xcc0228011020e)))) (q (q (q (w 0x11619e80d90bba 0x62204dc2ed0331 0x27424d81618352 0xd7430c856f0136) (w 0x2f543028019066e 0x8204dc8290bba 0xdc41724163890a 0xd7430c856f0332)) (q (w 0x3fc39c801b066e 0x1e0449f80330136 0x18e418c84690bd2 0x11441485ef067a) (w 0x10406c85dd0102 0x6439c409b8696 0x73c4268ba30352 0x6340c384990936))) (q (q (w 0x126424d884c82fb 0x15bc0cc82b90316 0x2e8c04b835d0c32 0x5f407f87390036) (w 0x1e0449f80330136 0x18e418c84690bd2 0x11441485ef067a 0x10406c85dd0102)) (q (w 0x81c5ea409b8696 0x20a404d810703c3 0xd2c040833d008a 0x11606c85dd0082) (w 0x3fc39c801b0351 0x73c1a5833d02fa 0x26e06c85dd0066 0x62c04d81070319)))))) (q (q (q (q (q (w 0x121c527856b082a 0x11a4022853b0efe 0x10406c833d0632 0x2e8c4f483ec808b) (w 0x73c0c484991636 0x3642ee8033013a 0x23c0b0409b8fca 0xcc04d81618936)) (q (w 0x1f9419e80d90bba 0xce429b81988137 0x58404e8b1b01a2 0x1dd413b87e50102) (w 0x17740198bd503fe 0x10542b540d181b2 0x31840b14161949e 0xcda0b1cba315f2))) (q (q (w 0xaf402d417d867a 0x58c047817d0672 0x3c46538185041e 0x24143c0893f0136) (w 0xc6423485e90f06 0x22cc06c85dd0c72 0x10402287e5112a 0x32dc180405b867a)) (q (w 0x16a0b1c22f0137 0x11ea02ac33d00aa 0x1f9458d83390932 0x4d415284b280b7) (w 0x126c0c581b711ea 0xd7430d8adb00b6 0x329c1078ba3012e 0x1f9402a809101e2)))) (q (q (q (w 0x11445988950fc6 0x241c3c0893f0066 0x1e0c482878d0cce 0x177418c84690bd2) (w 0x11619e80d90c72 0x215426685070f09 0x14e42dc853b1652 0x1864250856f1226)) (q (w 0x9d419a835d147e 0x199c0198739013a 0x24fc56986930f1a 0x24542f788470f02) (w 0xc6423485e90f06 0x149406c86390bba 0x2f413986aa80ab 0x213402a8011010e))) (q (q (w 0x1561a58853067a 0x9c41b7833d0669 0x25439c841300b7 0x5fc0bb8055011e) (w 0x5640aa815d067a 0x7a44ac40558696 0x1d8c1528b5d0b02 0x12240c7870911ea)) (q (w 0x14e429d877f090e 0xcd41ae86190ade 0x24fc569801b04ea 0x24542f782330f02) (w 0x14942ee85e90f06 0x112c2be8828812b 0x1ac26884db09ba 0xe0c5538aed0ca2))))) (q (q (q (q (w 0x1edc3c0893f15a6 0xd2c4298233108e 0x121c30489051516 0x11a42f48783122a) (w 0x18e42f785dd0632 0xb1c57f406b81b2 0x1a453c80df1282 0x241c28a84bf09ba)) (q (w 0x24143c686c90cce 0x211c3db8ad30d26 0x1e0c48a88530466 0x186451f80bf004a) (w 0x17a43c0893f0bde 0x18e42ee831908d2 0xb943e0409781b2 0x182403580971052))) (q (q (w 0x2fc21e84871516 0x9cc47a80bd031e 0x24544828033066a 0xc6423485e90f06) (w 0xcf406c86390bba 0x44292834b0bde 0xdbc47a406b804a 0x25439c806b0022)) (q (w 0xcc19e884710a6 0x1541a5815904ba 0x177418c846902aa 0x14e204bc0d90c72) (w 0x63c24386090a76 0xcc430c856f012e 0x25439c806b06ba 0x1e0449f803304ba)))) (q (q (q (w 0x11a42f48783122a 0x36431c85dd0632 0x17bc0ac8155067a 0x1541a58853108e) (w 0x6c02d88f480d7 0x16e06c85dd0066 0x272a04ac3c307c1 0x18429d89d712b2)) (q (w 0x11c3638247082e 0x199c1c0809503d2 0x1e0c349878d0d92 0x18e42ee83190bd2) (w 0x25e06c85150f6e 0x3cc02e8ac3097d 0xc44085812f0266 0x256435f409d804a))) (q (q (w 0x7a402384170a76 0x272023c51508d2 0xe6402383351096 0x20a428a80970c32) (w 0x1e34333890704ba 0x2b4c19e8693120a 0x211c3db8781127e 0x17bc1a588530466)) (q (w 0x11a42f48783122a 0x36431c85dd0632 0xcc218833d03c2 0xdbc0db80d90bba) (w 0x16c39c801111ea 0x1ac426849b031e 0x57419e803300aa 0xd2c06c85dd02b2))))))) (q (q (q (q (q (q (w 0x2a2c244815e808f 0xe0c1f8812f0882 0x1e0c482878d0cce 0x1e0449f85ef15a6) (w 0x177418c84690bd2 0x24fc03c80d90c72 0x214c42387b70f02 0xc642f4834b0bde)) (q (w 0x3642ee84690c72 0x16e18e8b6880ab 0x6c02a88290c0a 0x11c07881070e72) (w 0x11e0ac81550696 0x4bc266844101c9 0x1e0459389cb0ca2 0x11a42f4878d0cce))) (q (q (w 0x36431c85dd0632 0xd9c1b2867d154e 0x1b7421f894880ab 0x13444eb81dd0ab2) (w 0xd941c1813b00aa 0x1a4c1308b2506ce 0x91c03086c70f06 0x1e34364851503e6)) (q (w 0x18e42ee84690bd2 0x15606c831905a2 0x2f7430c8a791695 0x2bfc1cc820f037a) (w 0x7cc123806100aa 0x1e0449f851505a2 0x24143c686c9120e 0xc6423485e90f06)))) (q (q (q (w 0x15606c86390bba 0x21041df833d0135 0xc2c19881e680d7 0x1ac653831d043a) (w 0x216c02a8841077e 0x22cc44a87e311b6 0x2040228159008e 0x11602080d90bba)) (q (w 0x114412834b1019 0x163457a40418082 0x61c43088f50ac6 0x11600880930c3a) (w 0x1144a7811901dd 0x1064040833d0066 0xd0c58680d90bba 0x309c0f340458082))) (q (q (w 0x9b454184bf09ba 0x121c4308a8b0c12 0x217c3dd8693120a 0x1e0c59289150466) (w 0x79a023c4690bd2 0x15647a8265044e 0x80400d80470312 0x29ec5d2406b9056)) (q (w 0x71c0c1807991ea 0x20ac0358047001e 0x11e100801b023a 0xc7410e85230499) (w 0x80404082e900d7 0x25e06c85dd0832 0x11a072cba511e9 0xcf40198045012e))))) (q (q (q (q (w 0x17bc56984190102 0x17742f48781127e 0xd0c5a2886b0c72 0x36418c84690082) (w 0x2bfc53c8424808b 0x112c1638a3f0c32 0x12fc26b82a309ba 0x5fc54586090ac6)) (q (w 0x241c019848710c2 0x1a4c482878d0d92 0x2b4c20c8081067a 0x217c3dd8781127e) (w 0x11448a85ef0466 0xd0c5a2886b164a 0x11a42f487830082 0x36431c85dd0632))) (q (q (w 0x2740ad83ea808f 0x159415d82bd10ca 0xb8c15182990ac6 0x71c0bb8a2d016e) (w 0x11c00781b7039e 0x1e343338033023a 0x20419e8693120a 0x1e0449f8ad30832)) (q (w 0x8cc42f8b450f76 0x1e0c48a85ef10d6 0x177418c84690bd2 0x20ac02280d90c72) (w 0x25e0208343161a 0x12e42e084a10251 0x9a429b8a3f145a 0x158c26b829f0896)))) (q (q (q (w 0x121c430817f0c12 0x106419e811d001e 0x2c9425f8437008a 0x1eec48a8233168a) (w 0x24fc2f78ad310be 0x1e0c48286930f02 0x11a431c83190bd2 0x2041a1804110d6)) (q (w 0x27606c85dd0066 0x7c4432856316a5 0x2740bc817711ea 0x54c53d84bf0756) (w 0x6407080ed02b6 0x25c0f48209129e 0xcf434989050066 0x24fc56984190102))) (q (q (w 0x8cc42f87bb0f02 0x2c9402289150bde 0xd0c5a2886b1056 0x11a42f487830082) (w 0x36431c85dd0632 0x71c0bb8078812f 0x6c1008047001e 0x18e408e882b012e)) (q (w 0x1774040833d0066 0xd0c020841901b2 0x2c345ea4047808a 0xcf402382030686) (w 0x79a03cc0410832 0x23405e82650436 0x25e00d8203031e 0xa6413283c91459)))))) (q (q (q (q (q (w 0x840ab809702f6 0x80c58582e91506 0x2740bb80e4813b 0x1e400d8a8310c2) (w 0x114023820305d2 0x20419e80330686 0x10420c80d90bba 0x14e447c8c8a808b)) (q (w 0x2344908b1b0eea 0x61c24c849b0126 0x7a023c7e50cf6 0x1dd404c892115ea) (w 0x1e630e818d090a 0x12f425d89210b81 0x23d453d80790932 0x329c3f28047038e))) (q (q (w 0x20419e8033023a 0x128430c856f0832 0x1e0449f83630c36 0x11402088730bf6) (w 0x177418c84690bd2 0x14e2023c0d90c72 0x126c490802104da 0x15400740798932)) (q (w 0x2104023820100f2 0x10640408033023a 0xd8c30c856f0fca 0x10402288730bf6) (w 0x11a42f48781127e 0x36431c85dd0632 0x1ac653809a808f 0x80c174822f008a)))) (q (q (q (w 0x3642ee8081008e 0x11e0208419067a 0xe8410681230489 0xe640d785d90622) (w 0x9541638a7b065e 0x2c6c15082a30a4a 0x126c0bf892113be 0x241c37180330932)) (q (w 0x1e0c482878d0d92 0x1f9420c8081067a 0x1e0449f83630c36 0x18e418c84690bd2) (w 0x10443985fb0bba 0x210428a8047028a 0x15606c804511b6 0x1cfc08582390265))) (q (q (w 0xaec15e832f0622 0xa8c14c853b04aa 0x5dc47a839914f6 0x15400781b7038e) (w 0xcc08e88410a2a 0x199c48387810dc6 0xc6423485e90f1a 0x1774040833d0c72)) (q (w 0x1f9446d841901b2 0x11443985fb06c6 0x15602381450082 0x1882035cca702c5) (w 0x244c65b83a30b72 0xa6413280bd017e 0x25c078817b0546 0x126411784a10fca))))) (q (q (q (q (w 0x1ac5418b1b02ae 0xd8c2fd893f0c36 0x11a42f4878110e6 0xba418c80330c72) (w 0x20402a8b0b008a 0x106419e80d90bba 0x58a035c0470082 0xcf402a806b02ea)) (q (w 0x158202ac047008a 0x138c32d83ad0ec2 0x175c17a873f0a4a 0x9ec24d8181003e) (w 0x105a035c15b01c2 0x2c6c2eb84311536 0xa7c12a8269065e 0x1ac007817711ea))) (q (q (w 0x248453d8515164a 0x80c0ad81531082 0x51402a81e91592 0x21cc1b185fb008e) (w 0x22543f188db0fca 0x4740408419008a 0x1e04371803304ba 0x11a42f487830d26)) (q (w 0x36431c85dd0632 0x2092022c041067a 0x104022880f0686 0x186c61889408083) (w 0x2a743c0893f0c32 0x27dc1d6878d0cce 0x1e0c48286930a2a 0x177418c84690bd2)))) (q (q (q (w 0x1382022c0d90c72 0x173c2fb85f90ebe 0xb2c4fb83ad008a 0x241c12e83990472) (w 0x6fc09a83490d26 0x3d4573878d0cce 0x11a42f48783120a 0x22cc31c85dd0632)) (q (w 0x1041a688db0a2a 0x11ac4b7404581b2 0x42c19e8033187e 0x199c1a088730ae2) (w 0xc6423485e90f1a 0xd7406c86390bba 0x1041a68841008a 0x11e65b830c808b))) (q (q (w 0x186a02ac22f06ba 0x177431c8619052e 0x32e2035c0d90632 0x115c1fe89bd075e) (w 0x1ac2e885f70bf2 0x8bc02a83991362 0x241c3c0893f04ba 0x2b9c0df813515f6)) (q (w 0x42c3c1890501ea 0x17a43c686670ae2 0x11a418c86390bba 0xd2446d88b301b2) (w 0x1060228041069a 0x17741078b4b0c35 0x542022cc8315ce 0x214245816f01c6)))))))) (q (q (q (q (q (q (q (w 0x19cc34086a30d0a 0x11f40b840558cbe 0x152035c49107fa 0x1ac2b88c351926) (w 0x4d406386810d46 0xabc45983650736 0xe541b3866715f6 0x1040df80f5120e)) (q (w 0x1e343568783120a 0x18e42ee83190bd2 0xd7402380d908d2 0xabc2b883950216) (w 0x1e343338907037e 0x177418c84690bd2 0x11e02080d90c72 0x21dc5308ac91441))) (q (q (w 0x156528882510b6 0x2b5c1d9861f03bd 0x1cd45ac85290a56 0x8e411a870b1452) (w 0x83c36a8aa71926 0x2bec1b2836704ba 0x4d4063890515ce 0x1e34483839b0cce)) (q (w 0x17a43c189151366 0x28bc24786390bba 0x36423480410632 0x1ac2f78ad280d7) (w 0x2043c0893f00aa 0xb1c1ae8325008e 0x17a43c689070736 0x10418c85dd08d2)))) (q (q (q (w 0x4a03cc0d90c72 0xcd43c38c950862 0x2c1c43b8c090eaa 0x294452f881d0faa) (w 0x14541d28242810b 0x36418c85dd0c72 0x24bc042409786ce 0x47c04b885306ba)) (q (w 0xe942714085864a 0x26c5d6855e8137 0x2140998239047a 0x1a0432f87370eb6) (w 0x1e0449f825d0daa 0x2bec1b283670d26 0x17bc07b80f30cce 0x1124228848f0912))) (q (q (w 0x1544d9853b145e 0x241c1cd82c700f2 0xc94023835d0f1a 0x1e0c48a80330102) (w 0x177418c84690bd2 0x21602080d90c72 0x1ed440587871051 0x38e05f8b03013b)) (q (w 0x1542f78ad30109 0x1e0449f839b058e 0x11c1ae80e30102 0x1e344838041064a) (w 0x177418c84690bd2 0x216a02ac0d90c72 0x2ba430b40858946 0x1cd434085270e6e))))) (q (q (q (q (w 0x199c3c0893f1552 0x38c1b28367120a 0x26cc2f7878d120e 0x18e42f48783122a) (w 0xc64517848f0912 0x6dc04284690082 0xc94023835d00aa 0x38e06c85dd0066)) (q (w 0x24ac0ee81d9047d 0x157c1ef85290ca2 0x36418c85dd012e 0x26441940978d92) (w 0x20a45838a61031e 0x1c1404b40e59016 0xe2c1b285fd03a6 0x3be28a87d2812f))) (q (q (w 0x39404b8051048a 0x3cc07b81230892 0x1e0412e80e301e2 0xe2c528878d0d92) (w 0x1e0c48a89b30bde 0x122424386390bd2 0x10418c8a2f091e 0x1540db808508d2)) (q (w 0xcc192804706ba 0x17bc56980d90bba 0xcc02a81b7010a 0x11a42f48781127e) (w 0x36431c85dd0632 0x1461ae8325008e 0x20b451781fb1365 0x30d416a88411062)))) (q (q (q (w 0x199c483839b15f6 0x17a43c189150f1a 0x18e42ee831908d2 0xd941b3804101b2) (w 0x7ac297826280ab 0x262204bc289050a 0x7cc14086c703b6 0x25c293855d0a2a)) (q (w 0xc3488130812f 0x11a404b80830182 0x17fc12f864e8007 0x16042ea84410a1e) (w 0x185c00183d907fa 0x24fc488820f1696 0x1b2436986670f02 0x17a43c189050f1a))) (q (q (w 0x1c1433a85dd08d2 0xe05687690d96 0x48c593836b04b5 0x17f40e9870f0006) (w 0x9743f188951082 0x11a42f4878d0d92 0x177402086390632 0xd9c192804701b2)) (q (w 0x1541c581c306ca 0x123c33f400380a2 0x28bc59e86150912 0x17a43c189150006) (w 0x18e42ee831908d2 0xd941b3804101b2 0xe02880550386 0x14656985ef1165)))))) (q (q (q (q (q (w 0x203443b831d13a5 0xd7403c80f1112e 0x24fc0288003045e 0xc6423485e90f02) (w 0x294406c86390bba 0x214a02ac325008e 0xf0203cc70716b2 0x225c078873516b2)) (q (w 0x28bc244848f00f2 0x1540db81c3010a 0x1e34333803314a2 0x1043c18915120a) (w 0xc1b2836706ba 0x17a43c0893f00a2 0x18e42ee831908d2 0x156192804701b2))) (q (q (w 0x2cf41cd82d50cfd 0x1854244848f08c2 0x1e344838a2f167a 0xd9c0208783122a) (w 0xc6423485e906ca 0x15406c86390bba 0xc0443b83be80ab 0x27ac653407986aa)) (q (w 0x1544128cb700f2 0x1440018047045e 0x11a42f48781127e 0x36431c85dd0632) (w 0xa6a001c35d064a 0x18140258b9f098a 0xd5416386d50e0e 0x185433f4047845e)))) (q (q (q (w 0x12fa023c04700ab 0x1cf41ce86f90a2a 0x1e649780930cfe 0x11c03c80550e0d) (w 0x63c0c4815502b2 0x3cc07b845106aa 0x149c39a8b3b01e2 0x1224247853b0556)) (q (w 0x28bc4d98619090e 0x199c019825d0bde 0x1e0c48a8693120a 0xb1c3c0893f00a2) (w 0x6fc0db83930196 0x241c0018395037a 0xc6423485e90f1a 0x10406c86390bba))) (q (q (w 0xfbc2b183ce808f 0x2c2c653828d12c6 0x20941aa8203056e 0x2440b080d080f3) (w 0xc0410383bf02b2 0xb2402280f1196e 0xcc117807910b6 0x24fc0408783120a)) (q (w 0x6dc1c980cb0f02 0xd543f287e3037a 0xe540df8047104a 0x17a43c689070006) (w 0x18e42ee831908d2 0x129203cc04101b2 0x14540f684d11116 0x21446d877506e2))))) (q (q (q (q (w 0x3dc32882b712c6 0x17f442d80f101e6 0x210456582d1008a 0x209444a835500f2) (w 0x241401980470fc6 0x14404087830d26 0xe4c0658781127e 0xe540de81bf036e)) (q (w 0x17a43c689070006 0x18e42ee831908d2 0x21b2001c04101b2 0x196c0ec8a0112be) (w 0x75c38e892b1056 0x11244358b59074a 0x241c07980f708a2 0x1e0c48a86930f1a))) (q (q (w 0x17a43c0893f00a2 0xd9c1ae86390bba 0x17bc42f87bb06ca 0x104517848f0912) (w 0x364234831910e6 0x21aa019c00306c6 0x1ac0e1894916b2 0x1443c189150066)) (q (w 0x17742f48781127e 0x1eec1b283670c72 0x123c24482af10be 0x11a40208319145e) (w 0xc1b1887301b2 0x2cf44bf876c8067 0xc642f48783122a 0xd9c06c86390bba)))) (q (q (q (w 0x28bc244848f0066 0xd8c3dd885f10e6 0x1e0449f80510082 0x177418c84690bd2) (w 0xce00180d90c72 0x1b5416f87bf0db5 0xaac293800f00aa 0x18642438489091e)) (q (w 0x4742f78a2f1366 0x1443c1891504ba 0x32c0018781127e 0xe540de81b70726) (w 0x17a43c689070066 0x18e42ee831908d2 0xca2023c04101b2 0x194435082f5142e))) (q (q (w 0x17f40e980f301ee 0x186430d82ab008a 0x1f8c43988950bf6 0x1443c189050dc6) (w 0x32c0018781127e 0xe540de81bf0726 0x17a43c689070066 0x18e42ee831908d2)) (q (w 0xe023804101b2 0xc9438486ef06d9 0x2d6444b88528067 0x10648a80f114a2) (w 0x189c19a82bf0179 0x22644ce864502aa 0x22044468811108e 0xd7424780330f86))))))) (q (q (q (q (q (q (w 0x11605f804114a2 0x2aac30883ff0065 0x24142348045146e 0x1ac2019c041122a) (w 0x245401980418be6 0x265c2f482dd0f06 0x2152019c4690006 0x177c022c8971402)) (q (w 0x3c4528835d0066 0x43c32c86f48067 0xb6450c836d008f 0x2fc019809d00c2) (w 0x11a407983250006 0x1562478bce8067 0x1e343338afb1399 0x11a419280030bd2))) (q (q (w 0x14542f6406b8066 0x28043e9878b0f66 0x273457d87d713b6 0xc019806b0bbe) (w 0xce234832506ba 0x215c035c6451329 0x225c03cc85d10a2 0x144426f408194a2)) (q (w 0x214a048c3a50a92 0x114430840978782 0x10404080910a92 0x28da040c0f1012e) (w 0x25c040848f075a 0x392040c9150d26 0x202c04e8837039e 0x2654464409194a2)))) (q (q (q (w 0x25d404bc8dd159a 0x24411c823d0136 0x26e078848708a2 0xb7c26e82351145) (w 0xb6c3dc40ad812e 0x194412a80ad0b3a 0xf8c38b83350db2 0x26a455586110be2)) (q (w 0x294404d8a370c1a 0x24540208693120a 0xeb404b40818102 0x2042478055146e) (w 0x1e0c33389150266 0x265c2f487810f1a 0x11a407b80f30006 0x177c52880448137))) (q (q (w 0x199c0408132808b 0x17b43c0878d0f06 0x2444ba80970a2a 0x3c40018487091e) (w 0x20623480f701e6 0x20a441b85e30121 0x24ec09985ed047a 0x18343cf87990cce)) (q (w 0x1142e38a510102 0x20607884690136 0x2444ba8515012d 0x245430684870123) (w 0x2041cd896d0dfa 0x67c04d85c7008a 0x11a401980a5013e 0xce078835d0006))))) (q (q (q (q (w 0x1f8442c8c111045 0xffc32a408194a2 0x184451b8aab0be2 0x245402089050c1a) (w 0x1542aa80968137 0x1f74206888e815b 0x1d7443d826f00ce 0xbec15b8b07066a)) (q (w 0x216441182e710ee 0x19e528808106a2 0x2402040c22d119d 0x30602089a90d0e) (w 0xce1ae80330101 0x265c2f480c70d39 0x27605f809d008a 0x277450c8b550781))) (q (q (w 0x13c02687b70f66 0x13636b809d0d02 0x19542ef8b590eed 0x2b9c020848f0bd2) (w 0x241448a809b0f16 0x31c09a869713b6 0x2b1428c409d88d2 0x123c5d5871d09b6)) (q (w 0xe7c5148a67122a 0x171c2e585df0dfa 0x265c1cd866112da 0x27664e8469013a) (w 0x3fc08382b71091 0x2400587b70f5e 0x13404e86810002 0x1bc437986f70e36)))) (q (q (q (w 0xc941ae800306da 0x2c0a000c4690066 0x2772004ca9d0cee 0x244e6804f01de) (w 0xcc19280030002 0x136c04b400188d2 0x172c5d584570b52 0x1bfc3c5839b0bd2)) (q (w 0x1a644ed8905122a 0x67c09789dd0d2e 0xd7400184690002 0x32ac03340018066) (w 0x17cc244847e8017 0x123c2aa86108067 0x1360208b591292 0x61ae80010101))) (q (q (w 0x2de2022c0450121 0x3c4083866109b6 0x2eac3068487008a 0x265c4b6897d0b8e) (w 0x1bf448a800308d2 0x2041cd86ff1276 0x61ae80010552 0xc5418c800b107d)) (q (w 0x1a02000c35d0002 0x1a5c57d8135018e 0x3d41b686f30136 0x17442b6400b8926) (w 0x26c37e40458d36 0xdb400586f30736 0x1140cf84930006 0x32ea027c4690632)))))) (q (q (q (q (q (w 0xe6c4cb86fd0b8e 0x11a418c804f0552 0x19e508887e809f 0x124c353816d02e1) (w 0x25e01680648123 0xdb404f819f0256 0x195438b86f30cde 0x1aa43948459073e)) (q (w 0x2674056814502e2 0x3d4192835d10b2 0x26e24986110082 0x1ca406083ff08b1) (w 0x8d402f825501ce 0xcd435286a90472 0x67c1a981710256 0x273444880790336))) (q (q (w 0x17c404d82d905b6 0x26a430885cf0ba2 0x1a5c3ef849310fe 0x13c04886fd0736) (w 0xd7400080f5064a 0x30c4e6405f8006 0x1ab40b881730336 0x1bf41cd805f0f3e)) (q (w 0xd7400187df0122 0x4027849301ea 0x3d4048405f864a 0x17c154839a80f3) (w 0xc9402780790dfa 0x1ef202fc35d0002 0x12a45378cad183e 0x1f8441f88cf176e)))) (q (q (q (w 0x1ca4508846711de 0x51413381710d52 0x21fc308899d066a 0xd4c24980f50006) (w 0x5c40a2899c80f3 0x216403c879f0d5a 0x13c02f8313062a 0xd7400080f50926)) (q (w 0x65c3774001864a 0x20e2027c36d139a 0x7a40f78301063a 0x17e19a8255050e) (w 0x209c410806b1035 0x20c02f407986aa 0x26f432886730123 0x1ac446409b8e2e))) (q (q (w 0x26a04ec8811132 0x171c30085e912d2 0x28d45a088c8815b 0x155c46e80c18aae) (w 0x75451580ad0c16 0xcd404e87170ca2 0x3dc59e827b00f2 0x10423480f101e6)) (q (w 0x155c28c40ad891e 0x1e2c2f485df1756 0x2b409789dd13b6 0x11a404e83e30ea6) (w 0x67c2478b3d0082 0xd74247804f014a 0x29659e8041064a 0x4bc38b802915e5))))) (q (q (q (q (w 0x67c333839f0266 0x17a4027878d0e4e 0x18442e3855b0aae 0x10459e80a50c1a) (w 0x242027c469064a 0x1d943b186510cea 0x95404d85310b0a 0x1b0410b4091866a)) (q (w 0x9f451d89010d06 0xcd412a80910a8e 0x100402f8c908123 0x244247855b08a6) (w 0xa407880f3013a 0x68c0198133025e 0x172c2ef819b033e 0xd542e685c70b92))) (q (q (w 0x2bec4be85e9139a 0x199c36987291276 0x1e4c3cf87990f3a 0xb5c16a82d1009e) (w 0x4192835d0006 0x2b4097402988d2 0x1bdc1b6809f033e 0xc941ae809d1476)) (q (w 0x15442348afb0082 0x3cc0238a188067 0x27c004806106da 0x1a0c48040098006) (w 0x3cc19a809d04aa 0x2864097823b046e 0x324c00489cd033e 0x15442ad83550066)))) (q (q (q (w 0x10459e8afb12fa 0x1a6449d860b0c1a 0x17342e385c9122a 0x265c4b686fd0dfe) (w 0xd7400180290736 0x262348001064a 0x115c38b802d15e5 0x11a4056809d026a)) (q (w 0x2912014cb3d0082 0xecc140866103d6 0x1c5c33c870b0106 0x2cf402086d11476) (w 0x171c30585570ab6 0x324c37e8915132e 0xe6c37f869908d2 0x156c2ab8029013a))) (q (q (w 0x1a64305860d0aa2 0x171c2e58905122a 0xe6c4cb86fd0dfe 0x29c05082a9055a) (w 0xd7400184690012 0x1f7c4bf40098002 0x2ea431340299122 0x11e26788d88067)) (q (w 0x208a015c02b050d 0x156c308404f86aa 0xa6020802900bf 0xca030c4e91045) (w 0x24602783351456 0x78c180831d107d 0x24602783350122 0xca04dc42f01bd))))))))) (q (q (q (q (q (q (q (w 0x17c402386b70ade 0x23bc032866d0e12 0x13c19a8255013a 0xcc013802a8067) (w 0x9e027833504aa 0x5ec0ba809b0041 0x6c05e8109160e 0x28ac15f8537002a)) (q (w 0x4ac02e80270182 0x1e7c3cd86670da6 0x3ac0788335023a 0xcdc13d88ef0122) (w 0x7546584027809e 0xdc143402b9202 0x39c22b802b0062 0x3c430585d30ba2))) (q (q (w 0x11044804031967a 0xeac02e84570072 0x84219841701be 0x424583817b02ea) (w 0x5400d81d5017a 0x30451582bf0a6e 0xc429d827d04fe 0x1a5434b86d1120a)) (q (w 0xb1c13d811d025e 0x3c419a8255028a 0x233c59e833701d6 0x1a54073802a8063) (w 0x19c407880650256 0x37405e402b8e3a 0x6c13882750042 0x2362019c05d1962)))) (q (q (q (w 0x1a4c27a851b09be 0x4ac34a86971222 0x2c1c0bd81750066 0x940028109042a) (w 0x182c2e985cf0056 0x3c40a2811d1756 0x1d3c38e86c101d6 0x1c2438683bb119e)) (q (w 0x220c4734005967a 0x6c05e8109039e 0x30451582bf002a 0x119c2268443000a) (w 0x1d8c2c188cf0062 0x3ac0138b3d0e12 0x27340c8819f0122 0x23bc04e8337066a))) (q (q (w 0x121c244848f0fbe 0x9ec192835d023a 0x1602782a9058e 0x174429d8ab908b1) (w 0x241448a860d0c22 0x37c02e812b0d2e 0x5ec0ba80210866 0x9d408480bd02ba)) (q (w 0x32c400a801b04e2 0x67c07889cf01d6 0xcd44e680910322 0x1f7c47788cf066e) (w 0x13c192835d023a 0x2413d8003000a 0xaa416a82d7058e 0x2652002c00105a2))))) (q (q (q (q (w 0x9e46780259752 0x241ae800311de 0x28404f836c8057 0x123c2ad87ac8063) (w 0xde53488ce8067 0xc4041403991de 0x224438e86790dee 0xa14141802f064a)) (q (w 0xd74027833504aa 0xc1cd86fd0da2 0x2cf4019802b0aa2 0xe6c37e89150082) (w 0x160008009000a 0x1ab40b8819b1399 0xaa424980f50f3e 0x4ac04b84588013))) (q (q (w 0x19c435486990e52 0x9fc51d819f02e6 0x21fc30880290ba2 0x1f7c44880090082) (w 0x124c07a83250006 0x416882d5000a 0x1140cf800a8013 0xc154800908d2)) (q (w 0x1162004c005064a 0x1fc2e8809d0e26 0x24540b9804110fe 0x155c2a386a7120a) (w 0xcc3d686fd0aa2 0xd7400180090736 0x1424980f50002 0x260308300800b)))) (q (q (q (w 0x2e05082b51261 0x2418581e51961 0x26189804f066a 0x18a2014c5371095) (w 0x3b40b284831752 0xdc014833b035a 0xae47787a10616 0xe441f89eb1455)) (q (w 0x1ab40b881450676 0xac2a886110f3e 0x3d40b4827b06ba 0xc6400483130926) (w 0xd740008005062a 0xbc04140018006 0x2a002c2850506 0x19cc00286d10ede))) (q (q (w 0x15438489bd0e42 0x1c92005c041167a 0xfec21680050cf2 0x1b4c14280270b5e) (w 0x2c3cd86df0f3e 0x233c47780250aa2 0xab415a835d1122 0xc19287df139a)) (q (w 0xe2c0e181bd037e 0x2644d3400b8002 0xa2c3a880278936 0x29d41378b0710ee) (w 0xae469885d104e 0x6fc1ae800b0101 0x123c02f400b8002 0x126c2198bb4805f)))))) (q (q (q (q (q (w 0x6c01080bd0063 0x18b415f85371456 0x2c1c19a827b0952 0x221a019c33702aa) (w 0x17b42ef88cb1402 0x155c46440398bd2 0x1c7433c8005008f 0x24540208b3d005e)) (q (w 0xe43c687830da6 0x95423480331102 0x12019c35d066a 0x1544027c71d0cf2) (w 0x20840208b3d005e 0x1e0c32286d3122a 0x20444be89950f1a 0x6fc0db80331542))) (q (q (w 0x41c4838b0386 0xd7419a82550016 0x210c28a88dc8067 0x17a42f689f31402) (w 0x142ab88dc80bf 0x2cf4017871d0cf2 0x1e0c36989150082 0xcc44c805f0f1a)) (q (w 0xd74001833504aa 0xe241c581c3037e 0x1600584690002 0x10459e802f009d) (w 0x1e0c15686d3122a 0x25f42a889cd0f1a 0xd5403c88110f5e 0xc941ae8003000a)))) (q (q (q (w 0xe2c0e181bd037e 0x1600580010712 0x1be4046810707a5 0x9bc3c38b0710ee) (w 0x1edc3d787cf14ea 0xbe52883350096 0x2f429b80311099 0x21442548a6d0c5a)) (q (w 0x3274072403182aa 0x28041fb85171482 0x26542cc86450852 0x1a22019ca510952) (w 0x12e64f802312f2 0x15245c5814d031d 0x1e2436f804b0b5a 0x265401986450bda))) (q (q (w 0x9bc5368787011a 0x2c1c43b8a75066a 0x35443d403394a2 0x63c10489250902) (w 0x2340198abd0ef6 0xc453a8a6d0f0e 0xcd419b8b0710ee 0x145c187403394a2)) (q (w 0x2804384880b0e42 0x10a40208ac500aa 0x191448a86df1042 0x26543c187890b32) (w 0x20344be826f0952 0x70c0198aa11022 0x6fc528833508d2 0x26d44a6404b836e))))) (q (q (q (q (w 0xad4025404f8b32 0xc9401789cd054a 0xe241c581c3037a 0x6dc0df80050016) (w 0xac1ae80030002 0x6fc0028a51066a 0xd740018001036e 0x28ac00d88f48003)) (q (w 0x2664254862d057e 0x12a415f8598800b 0xcd419b80050062 0x1662002c33d160e) (w 0x23d401984a90ade 0x204234800b94da 0xd2c1a6800504ce 0x252002c33d066a))) (q (q (w 0x17b43c686670d92 0xc0418e8837110e 0x1dec5f9808d0412 0x99c05e8469157a) (w 0x1f444678a7504de 0x21dc0aa800510a2 0xcdc1a5834d160e 0x2072002c33d066a)) (q (w 0x202c28b85ad0a92 0x15bc21488211402 0x12a44ca85990c8a 0x2044be87890dbe) (w 0x203440d826f04ce 0xe0c1c0837f000a 0xcf419a834b069a 0x9a002c35d0002)))) (q (q (q (w 0x21dc3a8828b11ea 0x29d41378267160e 0x1fa4469885d104e 0xd740018335000a) (w 0x41a5834d067a 0x1cf402d8c9e8003 0x42c4ee85150a22 0xbf45c587a105fe)) (q (w 0x16078810714da 0x9e3028bd50e79 0xd74015c995119d 0xc6241894c805f) (w 0x23bc31f862f005d 0x4017c63f0006 0x24ec5d585e88003 0x16bc3b78771122a))) (q (q (w 0xce1a582d70aa2 0x2342a983d30e59 0x14dc05e88f514ea 0xcdc19a8155057e) (w 0x1f1c1aa8b0710ee 0x1ca43ce80668097 0x124c0b886a90cca 0x5140df834d01ea)) (q (w 0x1c1c025899d102a 0x18b432288ab0066 0x108420d84a9132a 0xf5405580a90146) (w 0x11a418c83dd07b6 0xd744508003116e 0x44578001005e 0xc04083812c8003))))))) (q (q (q (q (q (q (w 0xbe41f8387063a 0x20fc01781191269 0xce28988d8805f 0xdc2b785ad005e) (w 0x238428288d88097 0xcc41f40619402 0x1e6c36f85ad00c2 0x15bc2a882d70c16)) (q (w 0xce42c8037004a 0x1962fa83430006 0x2edc30589430095 0xbc012864505b6) (w 0x1941ac8003132a 0x233c43885f50686 0x14cc29b829c805f 0x2dcc602842905ce))) (q (q (w 0x20fc1018a01063a 0xcc01b859d0372 0x1ec46787e1004a 0x1e7c48386ad02e6) (w 0x6fc07a8a150926 0xd0c001802f1046 0x41ae88710bea 0x94317802a804b)) (q (w 0x9600188ef06ba 0x1544a487a315ed 0x241c48a8041158a 0x18fc18c878d0f06) (w 0x25fc57b89488057 0xbe31f8319167a 0x18a431384ad17c5 0x1d9c12b40338c8a)))) (q (q (q (w 0x18fc234802b12ea 0x12e42f88630f76 0x181c0998a8b021d 0x15bc2d885ad0192) (w 0x241436f84a90c5a 0x1e343c187890cce 0xb740258b45169e 0x1bc4347803310de)) (q (w 0x27341b680bf0386 0x9431f831908d2 0x1eec1ae800314da 0x2112025c00110c6) (w 0x14dc04382c7053a 0x253c4cb89730a66 0x142c08d84291216 0x21b45b981190bbe))) (q (q (w 0x280418e89eb126a 0x21bc18c89751056 0x1e2436f8b3080cb 0x1941c08b45169e) (w 0x1914316886f0ade 0x11440789950952 0x41ae8195033e 0x9431f831908d2)) (q (w 0x1542b985b080cb 0x245436f8041158a 0x2d1c5a787830f12 0x218c31f831908d2) (w 0x19e035886f10be 0x162c48d856510c9 0x189c5b3808d05d6 0x21ba03cc6450066))))) (q (q (q (q (w 0x1e2436f80791662 0x2d1420c880f169e 0xaa4033833d069a 0x12c05082a5056a) (w 0xc64234800100ca 0xd7453680250c7e 0xfda025c00110d2 0x23ca032c8df1402)) (q (w 0x144441c80679402 0x17b42ef806512ea 0x18fc18c84690bd2 0x46401340658686) (w 0x24d45cf8c9f004f 0x215c117831d13d6 0xb640268acc80f3 0x25fc5778079107a))) (q (q (w 0x104163888d1042 0x1a4429e40798c7e 0x197c003800d0cd6 0x1e416e802b12ea) (w 0x199c18c84690006 0x14ec3c189150f1a 0x22ac4d788a4800f 0x182c2478afb000e)) (q (w 0x199c48a8a150c1a 0x2654032878d0f06 0xd0c31f831908d2 0xc02003c06b0bea) (w 0xc744f58203193e 0x20f447a800e801b 0x19646f8a011826 0x1944ba80670f71)))) (q (q (q (w 0x1834305897d090e 0x245449d88a70952 0x1bf437f85cb0bbe 0x1c1cd896d132e) (w 0x18fc18c8469023a 0x1ac2fa834314da 0x126424d88ac800f 0x18b446f80650b2a)) (q (w 0x2bbc006883c80cb 0x121c51d800f10ae 0x2454020860d0c16 0x1942ef85e90f06) (w 0x1f6c44688210cba 0x19c2f6400d9156 0x20e431f84690632 0x26bc31f85ed0a2e))) (q (q (w 0x11a418c85f50686 0x2b1402a867e80cb 0x1943c189150082 0x474254800d135e) (w 0x29b431f831908d2 0x6dc03585f50686 0x1e00381c3037e 0x18fc18c84690071)) (q (w 0x2e7c55e8026801b 0x8bc18e89eb126a 0x9e57188511036 0x20dc16c804d1191) (w 0x228431f82c7004e 0x9a032c7cf1102 0x6dc007883705d2 0xbc42880650736)))))) (q (q (q (q (w 0x14ec45088810f9e 0x18343058487091e 0x241c48a8a150082 0x474006878d0f06) (w 0x17d41a1863f0632 0x80c55e8300801b 0xe2013c31d13d6 0x22043e788cd0056)) (q (w 0xd84003800d1142 0xd74025834306be 0x18fc18c84690002 0x4643a84007804a) (w 0xc744f58935173e 0x13446e400d86b2 0xb1c006884305b2 0x14ec44c88b70fce))) (q (q (w 0x209c2fa83430c16 0xe631f8875142a 0x3c42182e90019 0x209c01c839b036e) (w 0x14ec3068487142a 0x17d41a1863f0c16 0x123c017885d10ea 0x245447580410c1a)) (q (w 0x1e343c1802b120e 0x1f9c31f8319023a 0x17d41a18899116e 0xd8402f800310ea) (w 0x18fc003887506be 0xc01284690632 0x244a000c00106ba 0x117a003c8f50936)))) (q (q (q (w 0xfcc4a4400d88d6 0x22443ef88af111e 0x278c009877a804b 0xbac331856510ee) (w 0x10d43e882b706ae 0x2fb44ca4013811e 0xbe00088d08057 0xe61ae80010056)) (q (w 0x21436f893911b5 0x17b40db81bf0f12 0x2804420851712ea 0xcd429b82bf0852) (w 0x238a025c56f0b3a 0x265c42085df1402 0xb5c41281bf12ea 0x23b40258c5706aa))) (w 0x2654254862f0c5a 0xe4017800106ba 0x17c00110e6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,68725181505561),(1,8523522073),(2,1563287643645593147511950675024808891374357743629232209945),(3,5192893613644031812848207485083782),(4,7010604987114471096348),(5,190834208255523004807719955074088825227279979954667548),(6,15101313174),(7,66497782988259536415957033),(9,4888615373582111282800445879459985),(11,128657491853445),(15,128657491853459),(16,128657491853475),(17,1080952980809744496),(18,579421829270422974674715787280),(19,8264997132316783747100),(20,131403183644839),(21,1148541612789301360),(23,631376019539805714336786612249),(24,122606016749714),(25,9408924968809877602438),(26,89070979162196),(27,140203706007672),(32,14020102025497146990652),(34,316950432235930101265364885526),(35,123153691811885),(38,4237315833063918085367742219674588740562583558),(39,631421358132420538188831088786),(40,1720445434923499599),(41,13208400238713586335751),(42,114852675792884722775466044),(45,1085460429935984774),(48,855776845986930793),(49,8523522072),(53,140203907621054),(55,69826907906105),(62,1040408),(64,855786741591015452),(93,103366643687583),(94,95668115996806),(98,23575750731575332442406921),(107,8560230603689764896913),(108,1040504),(116,15101313171),(124,837738257751842874),(125,1008895387510186133),(134,66497856833787026402869393),(139,38388006967746290386403369),(141,11678179472),(144,66497782988259536415981609),(146,170159794863455340866845523977397321875500),(150,855785095612629112),(156,55616823408919120069165201),(158,6789122479188201341017),(163,703177749821822150881258446868),(164,212522434562944746281378621978594027842483066687766532),(181,96718788205899970341216273),(206,6530926617748053295238),(208,113643749955258443870175257),(211,12751937683),(212,6936818033366131671174),(213,1004400035360940166),(217,12349391007),(220,96718788444592949615108121),(226,193132549993065123368197554182),(233,14462598659850205601798),(250,107598235323386772274356229),(254,55616971036922052972101768),(268,1324114368627269666),(273,95118762942617),(280,38388006967745191076134968),(295,8560118005452542083217),(296,1892521),(300,17114587260),(301,89464347826477860678557704),(304,13134563722822712401961),(325,1144042962843959422),(327,1058449279075852442),(329,855787295844196525),(339,108203214755541699262816303),(347,102815948365981),(348,105015240040582),(354,15503917203),(358,911162558709718158708312498217),(375,131953275011240),(376,107599010140682712871411717),(377,16108069036),(388,132502762365081),(391,911225423405762961284088070160),(406,837764097080401978),(436,17114734823),(446,38387564191822785907458093),(454,5679304972469279088229896826331158),(467,102815948292159),(472,1459212463857246212),(475,13691822212),(479,92919806705788),(480,7010605016259045916700),(496,402940849268158955616610191146901699764232),(498,89070643503128),(500,4464621020978277064736),(524,12483657789),(529,633898146455031147736273125552),(532,1080995317913796782),(534,184723389906960),(541,1085462628489437329),(566,8634089657921954881656),(570,517250467943934561645897938932651497324593),(571,1035916984737120284),(572,13134644787066249257001),(582,14020102025497146785821),(587,1556633),(593,68009087958339149519355932),(594,72846488341756046990352517),(597,3006759),(600,1153061708513804422),(618,10921229162901490040839),(620,95119098486937),(629,71948319187201392043941257715529187336),(633,557139515535317968272617586835),(636,66498963701488990584733843),(637,1148550411701772454),(672,1253439),(674,15033425944),(692,4612235519708495192096),(694,309511609325692409054964686870),(696,84628054382817771708948502),(697,32039854998555396720312336),(698,55617081717386495296479377),(703,14093889002893577347119),(707,13503584176538450182190),(708,1085496718316232877),(716,140203706269883),(717,1144045712696983723),(749,15532708014095745040434),(766,14610172612439882014726),(769,316950433490434824910536146980),(778,1711437685778587693),(782,990887036314665093),(806,24483551959483569500528649),(808,14647012050793696116740),(809,38388006967746293205008432),(814,15089787958356128956422),(815,14351918195407746891782),(818,3514653),(819,3547417),(820,131950053400696),(830,14462598659850004201478),(831,32040223973968166032490512),(837,316950433490394291414176735273),(838,61147084234342491280279994430143053840),(841,3416421),(844,3449113),(847,3186971),(854,3547421),(858,2596457951153642117196160751337520),(860,3252517),(861,1603340847951945795),(868,3547433),(870,38690312263674935806197805),(871,21270224100671354795375788899416391760),(874,2271823009066154195719340926566406),(879,3481969),(880,684613671397957656),(881,3383611),(884,3547451),(885,3219781),(886,761192456376385564),(897,11843386222602208739384),(901,3252549),(907,14610298737421724516418),(908,262471399174598936929398964252),(910,15053020595190753755202),(917,294662374184427781890899476500),(918,89070240825423),(921,56493914026245097105397045890795118601),(924,774708206148550700),(926,756693807639068712),(928,3449189),(929,3121509),(931,21270041536699583187071434083579592774),(933,170159296240658023963203384202573593575430),(936,1144003375592931454),(938,89070240825444),(947,13872528070709923864664),(953,729666712316706840),(954,89070240825468),(957,123156175143044),(958,89070240825428),(963,842268248611356806),(968,128657491853396),(970,14056995511447354933336),(971,8043699253277296517204),(976,140200283406486),(977,517249969199395741771411336492162601959430),(982,316950432973831391611973926944),(990,72844569817319787793203334),(994,140200350539946),(1004,9371698170855431282807),(1006,71636086715060426458071173),(1018,1153061708514549982),(1020,11141324950),(1033,140200283291802),(1072,8634089657920746111004),(1083,855787295844049043),(1084,8043699253277296402579),(1091,123156577591401),(1095,128657491853432),(1099,103365704229012),(1114,68727060930644),(1116,628940037776913478527738871934),(1145,131956831363177),(1146,1013405584475791494),(1147,584365431650461100515561529484),(1148,87421711712403),(1149,3121529),(1150,2596457951153937301130137123127352),(1151,14020102025498287636539),(1152,2150158270771006118228631549427716),(1153,144296506903552030783294527340900364894212),(1154,3416405),(1155,3547457),(1156,15975159623998475993120),(1158,3088705),(1159,13909421526418192793632),(1160,3383655),(1161,77380144799411771899379857),(1162,3416445),(1163,11843386224801500274717),(1164,14056995479007869206560),(1165,584378427639960483573290868876),(1169,77379554490088964238868637),(1171,96718788214908819870162985),(1172,23575750763100529028571140),(1177,140199075192976),(1178,12752068758),(1180,111225898279995991730724909),(1181,3449209),(1182,455614226734465448600736432248),(1183,3383679),(1186,118757524660360),(1187,29233155101421758013821254339678664142141782171668),(1188,2150158270771006118235229424582662),(1193,95668115996756),(1194,113643749955258445749608504),(1195,8302030231502895423635),(1196,38690090826179362685386788),(1197,101165875511440),(1198,2596457948433374528592112544874544),(1200,101166412488854),(1202,14020102025497213894715),(1203,316949224417000701652518699040),(1206,316949223900419809994613325856),(1208,96721112801898032674447389),(1209,299615645498785256886937845785),(1210,4464621020978142847008),(1211,127008694321302),(1214,1693439229918904348),(1216,314474553374970578962299191352),(1217,1720444884228038715),(1218,131956428775545),(1219,2596448046424069941616957513465892),(1222,842268248611332230),(1224,8634089657921954881660),(1225,455614226771372458542221107320),(1226,140754602959038),(1228,15033794621),(1230,104466155413658),(1231,544759510679549847462653173900),(1233,103366643802285),(1234,103366643671197),(1237,96718788498637245661970477),(1238,77380661380308926557708457),(1239,309521886523464343041457225784),(1241,14020102026598940508220),(1243,13134969048988400787554),(1244,13134626775416653520932),(1245,139653010366582),(1247,13872523567110296502328),(1248,1693423287000563768),(1249,127008492945558),(1250,797232802361991302),(1251,15973810407),(1252,37783433413506082292596777),(1254,311984466277949301900057903110),(1255,121506639339669),(1256,7708197101385844351988185782779940),(1258,12349391001),(1259,13134568226422339739683),(1260,887299847174111366),(1262,2596448042192239065448278172811284),(1264,128655344099495),(1267,89070979162232),(1269,104465954054307),(1270,9445818463005818880169),(1271,108207457578744493640572998),(1274,12752191641),(1277,96718788214909369625845785),(1278,12349390995),(1279,127006345199785),(1280,15503704233),(1281,114852675792889672457035836),(1282,12433456811741953523718),(1283,7221072671868414098366813877084258),(1284,15503532185),(1285,131956428775549),(1286,842268248611397716),(1288,12544339963460102823956),(1289,1711438235534458939),(1290,14020102025496744124445),(1293,3088753),(1294,172884213794315999364966709908897563541510),(1297,1085468676608802961),(1299,1040434329870999715),(1301,131403183644834),(1302,837765198806908986),(1304,113643749955258445749223465),(1305,113643639274794003491913769),(1308,972878685320454280),(1310,140200551514246),(1311,115457138711705835902058558),(1312,8634089657919538003996),(1315,1044956624082018502),(1316,316950433453518819314602049624),(1317,15503991006),(1318,77380661380310575825158317),(1320,103916398542876),(1322,14020102026598940377148),(1323,13577380161132188991567),(1325,15033426033),(1326,314474553374970578962299453496),(1327,1058450378654703789),(1328,1058450378587480221),(1329,13872523567110296109097),(1330,122060287819929),(1333,96718788480622847420923929),(1334,1556615),(1335,12752191647),(1336,3137913),(1338,855787295844180131),(1339,1076462577201275042),(1340,89464606297072073175277604),(1341,1085464828586475654),(1343,12752191635),(1344,108207678930658481849253926),(1345,72846451448269549845381283),(1347,7708157487304587147752997806112788),(1349,12544200349672429264915),(1350,15768827496442123310264593983873584913044992463107832351424518),(1351,53839737680053527868115015603807658009),(1353,115457138711704186299146302),(1356,111229993524735999197642800),(1359,8486331028607679537299),(1361,1080995318115123374),(1367,140754602672239),(1371,140754603065563),(1379,846777896626495621),(1383,126035018231857714397929491),(1386,115457138711704186634117151),(1390,96718788214907169595924497),(1392,96718788205901620615438377),(1394,96718788205901620615307289),(1404,70729687574825176061419644),(1406,96718788507642795649245225),(1408,13872514559911377305656),(1409,11806492700914516959249),(1411,986392784616775837),(1412,71335257415371104779002013),(1413,72845344643623477736407197),(1414,837758601670074426),(1417,77380144799411771899748512),(1421,128657491853436),(1422,119988322832710093093519364),(1427,118780098020886115820675078),(1428,130857454854307),(1429,911162559152462536124746473520),(1431,126035018231859363464044579),(1439,13872528070709252390953),(1440,140203907727585),(1441,111225898279994892218408969),(1442,102261628313658),(1446,140203907670241),(1452,14020102025498220863548),(1453,1032480683002407275170045272084),(1456,13691822217),(1457,7969822190145161576581),(1458,127005942374550),(1461,108203214796077944535818278),(1464,13134590746619634556964),(1465,140200082006185),(1466,94565583978545),(1469,9408839381174296338594),(1471,11806492702014297055249),(1475,1507463),(1476,140754603065531),(1480,113945981428173751968301116),(1482,62129722654765),(1487,71333560125763489614766213),(1488,56826413324834500674486412),(1491,115154907247760340576239661),(1492,141295700869232),(1493,14020102025499026227260),(1497,131956429094961),(1499,16107110509),(1501,6789122479188067024985),(1502,114852675792889672456699949),(1503,7047118889),(1504,16107184249),(1505,11275149396),(1509,96718788444594050402025513),(1512,2596457951153937256091941759057976),(1516,13134617770966043172905),(1517,107598567396306946577735716),(1519,140754602934335),(1520,14020088511401206521916),(1523,15348267596606083891256),(1525,9445881516151260635344),(1526,1157565307067269232),(1527,84630304899105562887897096),(1528,1053968771273293926),(1529,128657894621388),(1530,140754602959035),(1531,1148547113099509926),(1532,9408924972108949561510),(1534,66497819940297229447889030),(1536,95668116070537),(1537,1148544910921769104),(1538,1148519071727353990),(1540,128657491853412),(1541,1053962173263577112),(1543,140203706245310),(1546,311994440469385969397242396678),(1547,15033442425),(1549,1044949476048150661),(1557,11843386222601269084216),(1558,6383303118964600709204),(1562,96718788480621746902605856),(1566,1724948484392157240),(1567,8486358061202237882518),(1569,8486358061202238013608),(1571,92919806705748),(1572,67706635061430818631229586),(1573,2596457951153937301127937294794812),(1575,96718788480613500296888349),(1576,972878684850667668),(1577,118759605084308),(1587,96718788498637245661945897),(1597,8043627195683057139858),(1598,7231862351355605778565),(1604,123156644962365),(1611,95118829961336),(1612,972886384317628497),(1613,761199056936648728),(1619,89070442086428),(1622,14899937427),(1625,10201014313),(1626,10201563193),(1627,12416155688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261709 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc01cc46911d9 0x4476402f8002 0x1e2436f830e8097 0x17e42085170bda) (w 0xb1c032c0890539 0x14cc4b9896d10b6 0x1dd41df850b0a6e 0x301408c88e30852)) (q (w 0x24d450089eb16e6 0x1f944ba8841196e 0x24445b588da80cf 0x1d9c2ef820d0f02) (w 0x280418e88e30616 0x197c38f805f00f3 0x15bc03381c30716 0x18bc5f686450c5a))) (q (q (w 0xd7446889950952 0x17e00088b30fc6 0xa8c14c856313c1 0xa6c2da8c0e80cf) (w 0x1dd454181e51636 0x19e03380930132 0xd841af805f0095 0x7cc120402f805e)) (q (w 0xe4017405f8a26 0xafc214402f8002 0x265446840398a6e 0x18b203fc00106ba) (w 0x20e000835d04b2 0x128c17e80290615 0x1f9447a849b031e 0x14dc57c82bf02d2)))) (q (q (q (w 0x2be405e808f11a2 0xcd44d28537057e 0x21600087e506ba 0x16c42d683f90c99) (w 0x199c36486df07c2 0x21042f6878d0f12 0x1e65f680790a22 0xbec18888f900cd)) (q (w 0x301408d80bd05fa 0x164c2c5891b011a 0x1e432585b50b6e 0x21cc20c835f06c2) (w 0x236c041856f010a 0xe1419e835d00fe 0x1f9401783830702 0x19e02584690002))) (q (q (w 0x10a44ee810b12ed 0x12a432285110c5a 0x3d423483830056 0xd7419a826704de) (w 0x216c1a08873067a 0x19c412807f0692 0x236c01783850096 0xae00088d10002)) (q (w 0xaa017c7711271 0xae08e8001196a 0x12e3178995182d 0x19e0df80f502e1) (w 0xc000802b11e1 0x216416b8ba88003 0x15402087a28057 0x1fe24d8b1280f3))))) (q (q (q (q (w 0x1e2041c469119d 0x2161ca8393037a 0x21e24d808f133d 0x2265c3831d0f69) (w 0xb6c28b8c2b0725 0x21e1f380868123 0x25624c8a4d1635 0x182a04bc4991225)) (q (w 0xbdc0a7409b9232 0x27e3208bca813b 0x2860ac895709e5 0x182a052c63f0cd1) (w 0x1334269860d024a 0x212053c0410b9e 0x1e343c18907122a 0x1fd45f840ad8002))) (q (q (w 0x245c1ca407f80fe 0xe5448681a08183 0x150c01240c38002 0x19c30782cb0296) (w 0x1ab448a8391028e 0x27bc3a68749120e 0x148c1dc883f11b2 0xf9c2058423079a)) (q (w 0x124c07a81bf0002 0x7d40a440258bea 0x1b9437387410cca 0x95413c832703aa) (w 0x171c0604067853a 0x6fc000863f0186 0xce51e80328183 0x1eb2063c9090e89)))) (q (q (q (w 0x11b448940c98a92 0x3463f088f5000e 0x20fc488850909d9 0x15b451186950b96) (w 0x42c18283070ae2 0x11ac22e845f0772 0x2384266856f132a 0x12c40688823169a)) (q (w 0x1fd45a085930fc2 0x1d2a06ec6450952 0x51c30782cb080a 0x1ab448a839102e6) (w 0x1d343a48473120e 0x401284ed111e 0x133444888af0fbe 0x124c07a81bf0bea))) (q (q (w 0x275c0a440258a12 0xeb41d786ad0e82 0x183c395879f0f32 0x19a071c4930bea) (w 0x325c071853b0aaa 0x17d444887df10b2 0x19e2e6849310e2 0x19c16880c708f1)) (q (w 0x288c41f8509004a 0xc1c15c80d3019e 0x132426083b9060a 0x119c656845d08be) (w 0x208c0df80f501ba 0x133405f843d01a2 0x236447088710962 0x1fd45a680010fc2)))))) (q (q (q (q (q (w 0x2d042c9856f0952 0x96322899506e6 0x2454243896510c1 0x6840db87831226) (w 0x19e060863f0186 0x207c47a809700fd 0x15c08d80670bbe 0x164c25487f5169a)) (q (w 0x19144ca83731682 0x12a4012800d0182 0x132033c8cf004b 0x241c48a8393054e) (w 0x1e043c687831222 0x30c0d081bd0386 0x42ef84cd0a0e 0x1fc1b488ca80ff))) (q (q (w 0x220445087cf1192 0x960128067182e 0x1d0448387990109 0x1842033c0010e8a) (w 0x1bfc48a8699071a 0x21600083950dfa 0xd643338bef0601 0x24a442c879f063a)) (q (w 0xb5c1678079107e 0x1f7c0008393013e 0x1144118891115e 0x1e434684f0808b) (w 0x244448a86df17c2 0x11437d86fd0e02 0x7a404281bd0386 0x137c1d783ad16e2)))) (q (q (q (w 0x1f7c457889100ce 0x279a022c505099a 0x1ae418081f903aa 0x21642fe831d06b2) (w 0xb5c167883f1046 0xe541c9809f037e 0x1134308879f120e 0x117c1dc810b008a)) (q (w 0x7a41d7846b08ba 0x13342828b7109be 0x2edc46c84a90002 0x22bc44888e700ce) (w 0x11601280a50fbe 0x114033ca4b11c1 0x292c46a40458952 0x221445280ad0ece))) (q (q (w 0x1e623488d70fa6 0x14c44688ab00fd 0x13340d087811222 0x1e8a042c5df0a0e) (w 0x152402a8a570d76 0x14c1c98041010a 0x241c34989150dbe 0x1e343c187891222)) (q (w 0x30c0d081bd0f02 0x42ef84cd0a0e 0x15605685ec80a7 0x23cc45487d71112) (w 0x14c525846911be 0x294254804500f2 0x144402a4045804a 0x220445087cf1192))))) (q (q (q (q (w 0x11404188cf119a 0x131a012c025014a 0x20940e780071322 0xee4232810b0ae2) (w 0x1e34488866709da 0x133428385eb0f02 0x15bc2c9843d0bbe 0x2d0401987f511c6)) (q (w 0x1f9432284a9169a 0x236c468804588d2 0x21a029c02511da 0x329c29a856704d6) (w 0x80c18082990546 0x234442d8359011a 0x6fc16382d7104a 0x241c1ca8393036e))) (q (q (w 0x2dcc602878d0162 0x14444208cb70bda 0x14c4748bc10122 0x23b43f288db08d2) (w 0x288a012c001004a 0x1ac254800d060e 0xc6441f8b870066 0xc644678313062a)) (q (w 0x264c42c4053804a 0x24e429b8119060e 0x139c2828429001a 0x15bc473883f0626) (w 0x280c3cd86df00ce 0x18941b988710bea 0x23b405288d9132a 0x2e1c602805311ce)))) (q (q (q (w 0xc5418c883f16e6 0x15625480250626 0x204c19a835502c9 0xb1c032802a80cf) (w 0x19c43885f50d6a 0x2a8c10383ef0a6e 0x4642b780610852 0x24d401b8a01025a)) (q (w 0x2c447380a516e6 0x6f42bb8a04806f 0x15a449c85b3085a 0x137c42c802b075a) (w 0xc1c2668505127a 0x1d422f8cad11c2 0x1d0436f846b04a2 0x17d450187990f36))) (q (q (w 0x15401b837310e2 0xc60284a9017e 0x1f7c46c8b870002 0xc5441f8b73115e) (w 0x23b45db80a50626 0x9418c805311ce 0x960128319119e 0x132015c00311de)) (q (w 0xe4c58181bd0596 0x1e0c4838915072a 0x428a85ed0f1a 0x9444c88b70fce) (w 0xac31f84690006 0x1fc12888e4806f 0x226445b87e70c7e 0x9401b88430056))))))) (q (q (q (q (q (q (w 0x9400188dd0006 0xae012800311e2 0xac01bc31911dd 0x202012c003004a) (w 0xd2c1a1887106e6 0xae01288ed069a 0x6c3f2834b0e71 0x18b2008c0190022)) (q (w 0x661ba8335057e 0x14e0c680cf0311 0xcd202ac9990049 0x27ac254806196f6) (w 0x9419e831d06e6 0x36254800c80f3 0x2774005c38f0015 0x3c4653804b0a0e))) (q (q (w 0xc0408583c108ee 0x1e845b9837313fe 0x9ec15b8203063a 0x11a4012833d00f2) (w 0x105a03cc1690056 0x10cc26180df078e 0xbbc179849b011e 0x5543228021017a)) (q (w 0xcdc030862904ea 0x6447a8335160e 0xcf400883730952 0x12008c079004a) (w 0xdcc0b484690016 0x18fc012833d134a 0xb6c59540058056 0x18a42b786450046)))) (q (q (q (w 0x1e2436f84a90b32 0x5c60485150bda 0x140c7849b1482 0x23d44c684a30c7e) (w 0xdcc5308a6d160e 0x9ec15b80a11346 0x9419e80790022 0x160b4802b08d2)) (q (w 0x5a4012833d004d 0x152454c400b86e6 0x2ecc46686df0c4e 0x17b400987890c96) (w 0x305c464888717e6 0x1e1c53089a508d2 0x29b458380550016 0x9419e802b06e6))) (q (q (w 0x251a002c00511a2 0xc040788b0d043a 0xcf40008203063a 0x73c007400b804a) (w 0x164c1bd8861145a 0x12a45a089950fea 0x46437864502d2 0x474005882b07d2)) (q (w 0x199c48384190002 0xd0c5a285ed0f1a 0x11a431f8025000a 0x174098400b8056) (w 0x25840d9810b03fa 0xc040788b0d043a 0x21aa009c203063a 0x17cc12d84531206))))) (q (q (q (q (w 0x182407b81230ba2 0x218c42f87bb16b6 0x664828a8b122a 0x149400c80f90021) (w 0xe3c007848710c2 0x5a408e800b036e 0x4c41587830d92 0x2d142f6878d0cce)) (q (w 0xac23484190c7e 0x941a18005067a 0x94002834310d2 0xb9c2b3891a8017) (w 0x1141368087011a 0x8740f381b3180a 0x2dcc18088f5194e 0xcf4101831d11b6))) (q (q (w 0x1420c81690056 0x4600587e5004a 0x10f409080870129 0xcc05881cf05d6) (w 0x4e3f288e917da 0x13c410982111519 0x11741dc83bd11c6 0x172c2ea843f08d6)) (q (w 0x22cc22a8a110bb2 0x1e0448886e30fc6 0x17b43c189051516 0xacc187401988d2) (w 0x91459387210cfa 0x12a400c812304b6 0x1f8c44a88b304f6 0xfa40e181bd05b6)))) (q (q (q (w 0x1b7c3c686c90002 0x11a428b85ed0f12 0x126458d85250056 0x6dc09084870936) (w 0x44420801307d2 0x11a419e8001023a 0x9420c81690056 0x2344002800b10e6)) (q (w 0x129c49140118016 0x10f40438a4d1636 0xcc05881cf05d6 0x443178c171782) (w 0x1420c800b0fca 0x160158025067a 0x141c2668a81009d 0x207c076820d0bbe))) (q (q (w 0x28041e087a10616 0x1aa005c373063a 0x2a3c22d401186e6 0x16cc30385490a9e) (w 0x940e987330dd6 0x15ca009c1bd05b6 0xb342d9848f0912 0x4c40e854916b6)) (q (w 0x20543d7881109d6 0x1b7c3c189050d92 0x18fc4838add0f12 0x20841f4851705b6) (w 0x2444005880b0002 0xcf41a5880d0f02 0xd344be878d06e6 0x4e0158469004a)))))) (q (q (q (q (q (w 0x152433e82b30b59 0x91412d881d164e 0xb6c0de80130246 0x4441083e90a2e) (w 0x20543d7881108d2 0x2b743c486df0d92 0xdcc4ce800b1016 0xd2c40687811222)) (q (w 0x25f43c68907067a 0xac31f8025069a 0x941a6881b0002 0x141c02589dc8017) (w 0x236c3d088e30216 0x4e1b9831d1402 0xfa4474801111a1 0x6fc07a80131082))) (q (q (w 0x11a4000800b104a 0x203a000c0050056 0x2092005c34d0686 0x400588730682) (w 0x22000c025000a 0xd0c65a400586e6 0x32d2002c00510e2 0xc5418c8005069a)) (q (w 0x6012811d0002 0x122002c00311de 0x14ec06a8a49136e 0x1a4c13782a10532) (w 0x121c24d87830516 0x61c45c85ed02ba 0x1e1c42181cf0a2a 0x41c18088dd063a)))) (q (q (q (w 0x2843a882090126 0x217446982b70fd2 0x9419e863f0696 0x1423480030002) (w 0x16000800311e2 0x14413834d11e1 0x160018001004a 0x1443a834311e1)) (q (w 0xdc0018001004a 0x16b2000c0030002 0xe16b8939172a 0x2fe2002c0011185) (w 0x6741264009844a 0x814032400b849e 0x244c24c87908023 0x32003c1cf000e))) (q (q (w 0xec4ca824b060e 0x3a462383010212 0xbb45fa800706b6 0x2dcc2548c050fea) (w 0x1e000811d063a 0xc2c257802900cd 0xdcc314862714fe 0xd745d3860a8027)) (q (w 0x23043148b750aa2 0xd2c31f84a9000e 0x4c43385f5109e 0xc745b98c050162) (w 0x22445d8001118a 0x2552003c0050002 0xd7450088bf0bbe 0x1e64483893b1356))))) (q (q (q (q (w 0x19a009c63f0f3e 0x27ac2148a2b07de 0x219c1b985991402 0x2c4009860b0bea) (w 0x2240748b73180a 0x2dd41a5863f063a 0x12a442788c10aa2 0x22ec3228001000a)) (q (w 0x1e00088c5000e 0x1fb2009c1d11375 0xcb200cc319062e 0x8e30686110bea) (w 0x2742012c3590219 0x287447e40278aae 0x17bc1a6816b091a 0x1e0c48a878d120e))) (q (q (w 0xae28a85dd0bce 0xce19d8295066d 0x179a01bc2d300bd 0x2f642f340459756) (w 0x12e28987411276 0x63a027c51f09f5 0x1294049861d034a 0x141c4c3405586b2)) (q (w 0x17e50d85e480bb 0xe4c4d985a308e9 0x241c48a8a3f0c32 0x1e043c68783127e) (w 0x17bc06c86390bba 0x1961b1834300c3 0x19e19a80390c4d 0x1ae4828915150d)))) (q (q (q (w 0x182203cc70b0e45 0x184203fc5f10a86 0xeda040c551069e 0x1842021c043081e) (w 0x2454013408391f6 0x7cc62786fd0d26 0x2161a685150c7e 0x245434981f3004d)) (q (w 0x65415880c4810f 0x241c1c98241048e 0x4e449940898d92 0x24ca047c3210222) (w 0x256190821d0aea 0x25e18f801d153d 0x28628a808717cd 0x22fc031c00100c5))) (q (q (w 0xdcc24b40a591ca 0x2c62338c52815b 0x440081150019 0x3646580a5117e) (w 0x2962ab863111f9 0x28e2060c3451779 0x89c18540c388de 0x31e2f98716818b)) (q (w 0x161a060c5f50181 0x1d0c50140cf8956 0x142c31e8bd081a3 0xf94000895281ab) (w 0x16400d80570ff2 0x6e05b80b5015e 0x3202bc58f0019 0x13fc006405989fa)))))))) (q (q (q (q (q (q (q (w 0x2d6280800c815f 0x3205bc51d0019 0x147c00640dd8a42 0x396112800c81c7) (w 0x32073c5970019 0x164400640e989ee 0x3ce1de800c81df 0x3207ac2290019)) (q (w 0x8ac00640f7843e 0x426594800c81f3 0x32085c2c50019 0x289c006410d938e) (w 0x4662c4800c821f 0x3208fc9c30019 0x2fac006412197ee 0x496601800c8247))) (q (q (w 0x30fa094cb650019 0x139c621412b89ce 0x4be500800c825b 0x32098ca090019) (w 0x13c00640098012 0x13e2738066801b 0x25a01cc4e70071 0x139c2cd406789ce)) (q (w 0x4ce2ee80d8812f 0x4d62ee86310bcd 0x1df209cc63f0bd1 0x22d4460413b8002) (w 0x2f600d80bc828f 0x6a20a4c01b0f0d 0x6c0d5414b8036 0x53e00d8a7a829b)))) (q (q (q (w 0xae20a8c01b1479 0x6c4e241538036 0x56e00d8bfc82af 0x16a0afc01b0f79) (w 0x6c005405b8036 0x6e00d89d88017 0x7413582b718f5 0x5865388954803b)) (q (w 0x179a0b1c6431461 0x232446689850a22 0xd840dd839482db 0x5ce00088ba82e3) (w 0x11bc62941758ffa 0x4a608a812882ef 0x21a20bcc63114a9 0x17d44dd80ad815a))) (q (q (w 0x319a0bdc8d10b8e 0x182c3cf89070a82 0x234460b88510696 0x11c467831702f6) (w 0x11e41b885111a2 0x119c1e680db0185 0x137c2f283b90756 0x177c038831f09e2)) (q (w 0x24ec28384cd119e 0x1e4c3cc89110e82 0x24cc46485570c16 0xd2c106804701ca) (w 0x233c4688c1710a2 0x11e18f89d502f6 0x11c46985dd1375 0x1e640224047919e))))) (q (q (q (q (w 0xc6c043804b0f06 0x116288863d0aa2 0x16607b80f300b1 0x10b2023c04702e9) (w 0x1e61fa83b100f2 0x292006c0f70019 0x36e2f785df0a0e 0x24ca07bc5df0261)) (q (w 0x4443d0417b80e2 0x1ff4184804682fb 0x2e440b6418182e6 0x206c07b84931192) (w 0x136464488cf1176 0x23340b987fd008e 0x5b646881811416 0x622027c373009d))) (q (q (w 0x314a029c0530296 0xc4c4a281151892 0x52e03b846702da 0x233c0a583190ff9) (w 0xc640b6414b82da 0x60646781738ffa 0x3c443483530601 0x1e0c625806b0bea)) (q (w 0x140c45d85e50926 0x24cc173807104a6 0x26ec1a68c170406 0x52c0b68313008e) (w 0x1ae0c080f711a2 0x3de17382e10179 0x11a035c06b119d 0x5cc035881b09b2)))) (q (q (q (w 0xc5c467406b919e 0x233a0a5c06b106e 0x15c086416d982e 0x20dc59f8173816e) (w 0x5b4467814b00d6 0x245450a80ac8303 0x1ff40b681810f06 0x2b645d88d10002)) (q (w 0x1e6449d88870269 0x1ac05688d302f2 0x234445d84930296 0x2b6468834d119e) (w 0x4dc5f9840701bd 0x2c1c0e582eb011a 0x5240958a5f025a 0xd5c035837302b6))) (q (q (w 0x26ec02382b701f6 0x111c02e412b8bbe 0x7d448081ed165e 0x123c56788c916b2) (w 0xd0c30680a70082 0x245409588690bea 0x305c58087830d26 0x9ec45088810f9e)) (q (w 0x1674468814b008e 0x1ac41b850f0bbe 0x5d4056881b1176 0x10ec0924041919e) (w 0x1042a288d3063e 0x2b440d8175023a 0x40c0bb4041808e 0x43fe805d863e)))))) (q (q (q (q (q (w 0x241c2a0809e814f 0x206c50a80ad8f3e 0x41a187fd014e 0x234431e88bb0296) (w 0x20dc02088cd119e 0x296c46640a780d6 0x1944063412b8082 0x275c178807f0c12)) (q (w 0x1fe2a48693122a 0x1b7c1c98c150b59 0x6ec3cf879b120e 0x25743d68611019a) (w 0x152446440c7869a 0x52c45087cf018e 0x2344320812b014e 0x10446685171766))) (q (q (w 0x31f2063c06b106e 0x1fc070877b0126 0x137c0f483ab075a 0x245430485cf17b6) (w 0x228444087cf0d26 0x3ec320806b106e 0x11c0538869056e 0x152445d80010ffa)) (q (w 0x1fe4688041119a 0x1dbc2d6856f1711 0x206c464854900fe 0x234c0538869018e) (w 0x145c5d986410256 0x192c0358837119a 0x56a020c8d10082 0x124c40d82b701f6)))) (q (q (q (w 0x21a40238041090e 0x43fe88d1014e 0x298a020c8cf1176 0xd8c08b80d900c2) (w 0x2dd446040478686 0x107421084ec80d7 0x22cc318805080ff 0x29e266874680a3)) (q (w 0x106c2f786330d9d 0x2272063c41f0842 0x73c02040cd80c6 0x3ee0e6804081c3) (w 0x10208bc6450081 0x12a4020412b8936 0x4de2538040825b 0x1020a4c4370081))) (q (q (w 0x10f4020414b8872 0x5b6238804082b7 0x1020bac46b0081 0x72402041778932) (w 0x60e0e380408303 0x1020c2c1d10081 0x1304020418d8996 0x65626180408323)) (q (w 0x1ba020c4c90081 0xd040b8406f8266 0x65e31a86cc82e3 0xaa052c5ef0149) (w 0x4b4312402b8c6a 0x66e00087f68333 0x29a0cec1490b89 0x108420e841b0a92))))) (q (q (q (q (w 0x4b445b40a79166 0x67a0d0c5dd033f 0x133403f40c7818e 0x170c12480ae80ff) (w 0x152428885aa815f 0x67e45984210836 0x67a03fc50700fd 0x14202fc51100be)) (q (w 0x45c45b806f187a 0x1cb2028c8af113a 0x29940cd419f820a 0x3cc44e81750342) (w 0x69645785df0347 0x2a4457805f0cfd 0x28c05583d507b6 0x69402888ab07ba))) (q (q (w 0x33445b40518c5e 0x29c0798a64819b 0x1fdc233862f0a22 0x22ac09681a508d2) (w 0x227402880cd022e 0x2a4051867f115e 0xf741ed83d50156 0x5d40a483ca80a3)) (q (w 0xf2a053c0b701e6 0x6420d2c0f302ea 0x3bc0ba818d029a 0x102c20685bb0b8a) (w 0x5d422e405180a2 0x5d407983d081df 0x642028c05116c2 0x2dc028414d825a)))) (q (q (q (w 0x31a028c149014e 0x144445985490342 0x22bc45280511156 0x11a43fb80f314ca) (w 0x2de457889d08ce 0x18f405b81a300bd 0x22cc45280511156 0xc5c5804051915e)) (q (w 0x143c2ef88b300bf 0x24443c088af00a2 0x14445785df00fe 0x2ac05480a30cfe) (w 0x1461ee83db07aa 0x4546298961033d 0x144418819b063a 0x1460ba889d195a))) (q (q (w 0x146028812d0199 0x3a03fc0010fdd 0x2a0c58440a38c7e 0xf32054c20106b2) (w 0x1444e640ab8296 0x31e028865c816f 0x1c62066c0510e39 0x1444a4418d80a2)) (q (w 0x67e02881c48337 0x1320d0c0510da9 0x144015404d80a2 0x14602880888057) (w 0x1f12044c1110ff1 0x231a0d1c3590f2e 0xd643cb807d0f8a 0x24ec05885ec8353))))))) (q (q (q (q (q (q (w 0xc5c31f860d0f32 0xd0c18f88c31786 0x8bc0d488670bea 0x2c63fd8103090e) (w 0x231c0cf80bf0249 0x2b8457e8b3f06c2 0x241c49d89ab186a 0xc5c306879f0f32)) (q (w 0x17d41a582d10f96 0x230c31f87fb063e 0x1443cf4125918a 0xd2c2ab87ad0c22) (w 0x2f0c058884f05a2 0x8bc18081e9117a 0x4ac0bb848702d2 0x231418b87fb0206))) (q (q (w 0x67e3fd831f06aa 0x5a409280b1109d 0x23140958177090e 0x230c31f819e8163) (w 0x2c646280b110ce 0x158c4638a5d1181 0xa845e181a30a76 0xa3c09d817f0412)) (q (w 0x121c15b88790f2e 0x4d2092c3550f22 0x1f620b4c8c71786 0x4546298b6301fa) (w 0x17b207ec31f13aa 0x3f20cfc63f062e 0x4544ad40fd82da 0x3f607e8185063e)))) (q (q (q (w 0x49609581770249 0xaa029c15d00a5 0xc5c31c834d16b2 0x264092818e8057) (w 0xd4583879100fa 0x6dc52f8819056e 0xe4c1cc833d069a 0x65c3c6884f120e)) (q (w 0x8bc18b82db1466 0x26606c86390266 0x1e0449f8a93025d 0x68e2f780d90c72) (w 0x179c0d4c5111179 0x36431c81330346 0x6ae18c807c8347 0x36404c88350346))) (q (q (w 0x68e0d580d88133 0x5862f781611525 0xd3440c8035112d 0x43c45e8231067a) (w 0x68c0cb884f02c2 0x230406c86390266 0x94092807c821f 0x20640db82b7006a)) (q (w 0x213c483834d0732 0x65c0b0878d00c2 0x20d418b82db1466 0xdbc1b880bd021e) (w 0x18e4099887d0132 0x30b2012c8c101b2 0xadc0c4818f02b2 0x29840a982988133))))) (q (q (q (q (w 0x43e1ab87910f2e 0x54e0a9829302ad 0x99c3ee80d30179 0x54c1518299081a) (w 0x18740498155021e 0x26427c877d0412 0xadc1ab803500a6 0xc840bd825280a7)) (q (w 0x43e291819c81a7 0x54e2b285630f21 0x55e43383431189 0x23401a80e1030d) (w 0xcf41b8836f017a 0x56443b8157056e 0x169c0d04157867a 0x2b5406582ab177e))) (q (q (w 0x18641ca83931602 0x1e6449f89071276 0x18fc3e587930f3e 0x2720acc5ef0bba) (w 0x1a7c19583270326 0x12540c687310a56 0x27620187a90dd2 0x2b5429382ab0335)) (q (w 0xe4c065809d0c32 0x18fc3e5887d072a 0x27620185ef0bba 0x24fc30c85270319) (w 0x1834201809d0df6 0x18fc43e81591366 0x1fea04ec5ef0bba 0xc5c18c883509b2)))) (q (q (q (w 0x3ac02981648197 0x4940294161939e 0x245451f802b1032 0x179c3c08783127e) (w 0x21f441a8bc3062e 0x22f42ee807d0f96 0xd4c44b88c30c72 0x23140b084a1118e)) (q (w 0x58609681b10906 0x17a0b2c133147d 0x5ee09980d9177e 0x6d418e815f0049) (w 0x80c19c899d04ce 0x1e9c49d817b106a 0xd4c463863502ca 0x12840b088c5074e))) (q (q (w 0xdcc3144161825a 0x243c02f416182c2 0x26ca0b2c63f069a 0x18e429d88c5069a) (w 0xd344fd418981b2 0x2e7c15b877c831b 0x5e430481570a76 0x18e41a98053090e)) (q (w 0x5ba0c9c5ef01b2 0xcc0a2889701e2 0x634151835d00f6 0x20641a681bf0312) (w 0xd4c10182e90326 0xce06c83190c72 0xc6431c802b0319 0x2ec5d0402b81b2)))))) (q (q (q (q (q (w 0x14ec3be84a50126 0x121c0bc860902ae 0x206415b8053141a 0x245401988350056) (w 0x1e343c189070d5a 0x1f42838319026a 0x1f2c43e85ef117a 0x231c06c863906a6)) (q (w 0x206203dc8c502c2 0x121c1a6809380a6 0x51c18c8a5d1302 0x2ee46080d900fa) (w 0x1ec460850b118a 0x1ee0b088c701b2 0x36446085110175 0xd7409740bb917a))) (q (q (w 0x6fc087853b0136 0xc642f78639069a 0x5dc3c8409b81b2 0x26c40c80531616) (w 0xd4c5e1820305d2 0x231c05d811900fa 0x49204dc07b02c2 0x1ab448380530066)) (q (w 0x4d43c189150f1a 0x20d2019c0d90632 0x634015835d025e 0x241c48a80331032) (w 0x26c09a878d0f06 0x22f403e83190176 0x36431c87cb10fa 0x231403d8161118e)))) (q (q (q (w 0xc641b1809c8067 0x219c13d834300fa 0xd8c0c6407b8066 0x1e7c483807d0632) (w 0x18c403d83471366 0x2f7a03dc03310ce 0x26e31f818d026e 0x34c2818bd101c5)) (q (w 0x26e31f809b0ff6 0xc6404ec3090ff5 0x17d410182e90136 0xcc433834702a6) (w 0x272402b8ab68137 0x241c04d88350177 0x17d431f860b0f3e 0x54c239807b118e))) (q (q (w 0x26e0198867068e 0xd4006850717a1 0x32c05d8835112e 0xd0c04d881906b2) (w 0x17d403d88c70c7e 0x11cc45e803310ce 0x159a006c8c302a6 0x275203dc3e707de)) (q (w 0xc6441a87fb01ca 0x26bc0cf809b8626 0x2ee28886410ece 0x1ec3c885330331) (w 0x119c0a640cb801a 0x102446188c10176 0x24ec45e80cb0822 0x2304320860b0f32))))) (q (q (q (q (w 0x219c1a185f5001a 0xc6447e40bb8066 0x364099807d0a22 0x19041a180bb118e) (w 0x22f401988670bea 0x2aba006c00d1182 0x27c46386b506ba 0x21f418b804705b6)) (q (w 0xd0c305879f120e 0x2312023c63d0bea 0x374005400d801a 0x80c18e80e50366) (w 0x231c02b81988017 0x1e6449d89c902f6 0x17d431f83430c16 0x15e0198867118a))) (q (q (w 0x56205dc2e9021d 0x2ea065c34306c6 0x15e02b8835001a 0x4fc01c83070c4d) (w 0x25143be81050022 0xb9c03880950496 0x260c23388c71266 0x1fec101800b0ece)) (q (w 0xc4c18b8319106a 0x18fc460803310ce 0x2c02388348023 0x23040d4801101aa) (w 0x1e6449f893b00ae 0xd0c31f860b0f26 0xcc43388c50bea 0x1232005c8c3001a)))) (q (q (q (w 0x22d4005400d868e 0xc6404e88348023 0x4446088c3062e 0x15e17489ec808f) (w 0x33404acb591179 0x3430680c70806 0x24540b88ae102d6 0x17c3c68783120e)) (q (w 0x21f402b88350a1e 0x17d4005853b0f96 0xcc43383430c7e 0xd6440c88c30bbe) (w 0x52402380111182 0x29da008c0111182 0x16f412680b903ca 0xba4291805b0536))) (q (q (w 0xcc101831d028e 0x2a2023c00b0a76 0x66c1cd8473058e 0x3c5728b03036e) (w 0x21f410082230ff6 0x219c18b8ae10f96 0x17042c980bc80af 0xb1c0708183118e)) (q (w 0x6dc1ca839b06c6 0xd0c31f8317001e 0x1df4033848710ce 0x150c02b803500aa) (w 0x1e34483853b117a 0x100c0a38149090e 0x17c3c189150c1a 0x2c1a1863f0bea))))))))) (q (q (q (q (q (q (q (q (w 0x4402388350a1e 0xcc43388c30bbe 0x3404a819a806b 0xd440c817102d6) (w 0x2454570860d0806 0xc5c3c68783120e 0x11c41a850f00be 0x17d400587cb10fa)) (q (w 0xcc43383430c7e 0x3600888c30bbe 0x39407182e90499 0x5a2008c203063a) (w 0xc5c43e88c700ca 0x5240914035906a 0xd6461822f006a 0x51c01a80111069))) (q (q (w 0x2c29d803310ce 0x311a005c8c5001a 0x40c1918301011e 0x125c1ae8926801b) (w 0x20d418b804b0dfe 0x662006c819001a 0x231c2fa86b50ade 0x153408e807d118a)) (q (w 0xcfc32188bd0a22 0x2312019c00b109e 0x1bf448a80358182 0x190c18c81bf0736) (w 0xcc3fd4047867e 0xce005884f008e 0x474006807d118d 0xdf2006c643117a)))) (q (q (q (w 0x20d2023c33f06c6 0x190c37f804b000e 0x213c18c8047118e 0x177c09740558016) (w 0x24ec02585e7106a 0x1e6401a40578a22 0x29ac1ae8057006b 0x343fd831900aa)) (q (w 0x1ac321833f0066 0x22f4460800b109e 0x2d0c0168078801b 0xb4c12384e50b66) (w 0x1b24349854d03e6 0x12c3c687830ee2 0xb62888637137e 0xce03e831906f9))) (q (q (w 0x2c02ac319000d 0x7dc03c4057906a 0x1b7c4dc84df0b66 0x15343c187890d26) (w 0x19626680bf0a22 0x1943b384671471 0x5440c280710262 0x231c02b87fb0646)) (q (w 0xd7403586430066 0x230445e800b109e 0x3641a800d067a 0x1df43b381051775) (w 0x61403880650222 0x231c499830d13d6 0xc643fd807d025e 0x230432188bd0626))))) (q (q (q (q (w 0x177c03289548067 0x15c3fd812f1266 0x190c0198047118e 0x22f4005884f00d6) (w 0x3600688351182 0x190c18b804b0069 0x22f4005884f001a 0xad405b400d9182)) (q (w 0x6ec0e08c670b5a 0xc5c03e86fd0ede 0x15340228087010a 0xc2019c63d0a22) (w 0x18a401c881301da 0x194c4638b890f42 0xd618e88c1025e 0xd741b98025118d))) (q (q (w 0x1ac0198835006a 0xcf41aa88c51032 0x22f4005884f0f96 0x9600688671182) (w 0xce1b9804f025d 0x1e0c48a86151189 0x1f418c89bf006b 0x14444278033118e)) (q (w 0x940068867117a 0x231a012c8c10016 0x16b42b78b89005a 0x20d418b804b0ee2) (w 0x15340358643004a 0x22f4288800b109e 0x230c00688671182 0x961a288fe801b)))) (q (q (q (w 0x5240b6812d0081 0x47403e88c7001a 0xce29189ac805b 0xcc41a80851189) (w 0x61407d80bd1032 0x231c01681b70302 0x2c427814900fa 0x474461800d117a)) (q (w 0xc6401a85e6805b 0x177c005884f0c72 0x1fec46188bd0a0e 0xd64638033805a) (w 0x2c41a80551185 0xd601a802d0ff6 0x155c1a5863f0f59 0x6440db8487118a))) (q (q (w 0x5240ba812d0082 0x3401988c7008b 0x1fec461831b117a 0x213c01a82d1005a) (w 0xc5c04d40338016 0x185c2508190806b 0x2bc5b0856f148e 0x119c07981a507a2)) (q (w 0x24fc49d89c10292 0x1e4c3cc85031786 0x177430a85ef014a 0x230c31f834b117a) (w 0x1e1178006808f 0x1c41a82d10089 0x11c463802d0ff6 0x230c01988c5006a)))))) (q (q (q (q (q (w 0x2c42788bd001a 0x3607080bc8017 0x30c08a801312b5 0x10ac2d08a068027) (w 0x6140c080bc805b 0x1dc0b681408067 0x1162338c98806b 0x137a01cc0390c59)) (q (w 0x19042a485f501a2 0xe2023c505099a 0xdcc19a83370062 0xe60c281408063) (w 0x256c01a404f80e2 0x454190816d009e 0x13e3818394806b 0x6d4089816d08bd))) (q (q (w 0xc7c6284055892e 0x4c1608c0080af 0x4e18f849713aa 0xb0405e8c010071) (w 0x190c0484039860e 0x3f40094065862e 0x2012009c05511de 0x15401c4005800a)) (q (w 0x5b418f89f513aa 0x162035c07f0073 0x1ac427405981ba 0x360c1800c80d7) (w 0xc2a038c5570049 0x43ff407782a2 0x13648a804c80f3 0x18e42bf836500c1)))) (q (q (q (w 0x1e0449f80d90bde 0x1ffc28a87ec80c3 0x177440485df0012 0x200a004c5df01e6) (w 0x1dca004c0090dc2 0x35c4fe824f1836 0x39402c80dd00ee 0x12203fc0f3063a)) (q (w 0x302c04583b505fa 0x46c0778069095e 0x192024c30b0622 0x117423388070686) (w 0xd741b986230fe2 0x3cc09080e70092 0x1774404807f0fda 0x177c07980b50bbe))) (q (q (w 0x177c0ba810a8093 0x16cc02285ec810b 0x12c34987710f06 0xf40358bd90a9a) (w 0x1dcc024801b0412 0x1ffc00c80f30012 0x1fc3f682db0c86 0x2142ef85dd1012)) (q (w 0x190c025802e8037 0x201c1a18be0805f 0x79c13587f1122a 0x1ffc017806b0402) (w 0x3cc07a80b50ade 0x1fb408587730032 0x177c2ee880900fe 0x1524403403d8012))))) (q (q (q (q (w 0x16b401e876e808b 0x190c16d87ff008a 0x1dcc07a80b50ade 0x1fb407980090216) (w 0x177c2ee880900fe 0x4b4404400982ea 0x3a41e8403d8bba 0x46c31680690296)) (q (w 0x3cc0ba811f060e 0x1774404803d01f2 0x177c00480150036 0x240b988028013) (w 0x262ef85dd1012 0x5607280dd049d 0x6e21680c70e49 0x1aa01ec09300d5))) (q (q (w 0x99c03540458532 0x12e00088c08093 0x230400080351005 0xc5c1a580a080d3) (w 0x12c01c880280ff 0x2161ac806a8097 0x1aa045c35700d5 0xba4035408f8406)) (q (w 0x24e100806a8123 0x1aa04ac35300d5 0xa8c035409b91ee 0x28614d806a813b) (w 0x1aa054c26b00d5 0x23403540af84de 0x2de530806a811b 0x1aa05cca5f00d5)))) (q (q (q (w 0x1e5c03540bb829e 0x30e53a806a8183 0x1aa014c27b0051 0x225c03540c7851e) (w 0x8e13d8022819b 0x1aa068c0f700d5 0x2b1c035401d803a 0x1e13d800681a7)) (q (w 0x1aa008c01100d5 0x14c03540998132 0x1ae09d877280a7 0x1aa064c2db0191) (w 0x22f200bc01f002e 0x2ec04d401f80f2 0x31c05b817f02aa 0x1444008804a80f3))) (q (q (w 0x8400b409b8a0e 0x201c00088c4802f 0x18fc1a58c348043 0x21e1a58086816f) (w 0x206400080390fd5 0x1c631f8070818f 0x155c28387950049 0xd1c4b240258bbe)) (q (w 0x275c067821881af 0x1a4c01b8a7904c2 0x7cc3c687830d92 0x4c40440378a9a) (w 0x31a009c8c70002 0x41462940cf81f6 0x1cf206ec0190626 0x6418989450252))))))) (q (q (q (q (q (q (w 0xf1405a40e381ba 0xc2c39e82c30212 0x38c60080f90112 0x6402a831301ba) (w 0x6418989d48113 0x3004113873c816b 0x6402a80b500da 0x641898c52816b)) (q (w 0x2f4113807681bb 0x454019814080ef 0x1bc00980770166 0x37408288350e7a) (w 0xc4c0448067016a 0x62033c01900aa 0x31a00cc06702da 0x441a405d80ba))) (q (q (w 0x1be03188bc80cf 0x50a03bc1110ea9 0x31a039c073030a 0x5b40394089831e) (w 0x2ce096801280e7 0x22e433808b0131 0x28204cc1170025 0x4405c85bf012e)) (q (w 0xd741638523011e 0xac0c6839b106a 0x181c02980c7037e 0x241c43e87cb090e) (w 0x4c3c189150f1a 0x1e400b4011812a 0x25402981770256 0x182c008860c8057)))) (q (q (q (w 0xc6401580c7069a 0x52445e807d023a 0x17bc3c189150c7e 0x231400581170026) (w 0x10c05340118096 0x27405080af012e 0x524048808f0b7e 0x2c040bd8503106a)) (q (w 0x177446283190022 0x12c00581170026 0x45c009807d012a 0xf2008c04b0016) (w 0x182c304834d090e 0x2c04283810c8057 0xc6401587991276 0x16d42dc88bd00fa))) (q (q (w 0x17bc31f80110a76 0x45c00985dd118a 0x29aa008c04b0016 0x70c0de89070342) (w 0x2c04027878d00c2 0x21f43e588350136 0xd0c1b185dd0c5e 0x184c323859d10ce)) (q (w 0x13a015c07d0016 0xac28a800f036e 0x121c03e811d117a 0xd0c0d580cb0c1a) (w 0x17ec2ee800b0c5e 0x1674008886706c6 0x364309800b0c8e 0x42c3be400f918a))))) (q (q (q (q (w 0x3cc02c83d1007e 0x4e40a48467034a 0x1e642818bc31276 0xd2c30a80a501b6) (w 0x2c32383190bba 0x364309807d117a 0x264007c00f118a 0xdcc009400b8016)) (q (w 0x14a015c00f0023 0x3ac018403d8256 0x25419b80cd025e 0x1bf448a8be08063) (w 0x20d416d81b912ce 0x31c1a681bf0062 0x18fc18c800f0026 0x302018c04b0a22))) (q (q (w 0xcd40188b07007a 0x1172015c0950056 0x26bc23380f3025a 0x219c2fa834301aa) (w 0x2c02581470056 0xc6445e800f0026 0x1fea015c8c3118a 0xf60158031806a)) (q (w 0x190c18b80ad1425 0x30c069877c807f 0x219c04a837302fa 0x51c1a6831f007e) (w 0x1fec0078013118a 0x12c01e88350056 0xfa021c8c30016 0x3ec058808b0686)))) (q (q (q (w 0x31c46281470206 0x20d4005804b0086 0xac3fd88c3007a 0x172434588c48057) (w 0x256401b81630b8e 0x3c18b802f03e6 0x22f42a685110c86 0x1c018402f8056)) (q (w 0xc2003c00f0026 0xbc41a80070632 0x2c02540078056 0x31a003c8c3000e) (w 0x18fc46d400b86aa 0x3600680c6801f 0x1a00dc3ad0035 0xc5c00c402b80c6))) (q (q (w 0x11a017c4d50033 0x18fc03f40318686 0xf618b8164806f 0xb201fc6410191) (w 0x162c009402d8b4a 0x11e1bd80128087 0x4a025c3790025 0xdd4009405386ee)) (q (w 0x186314801280b3 0x4a031c6250025 0x55406340138c5a 0x1f60ae80c680f3) (w 0x31a03fc103018d 0x72c063408b81fe 0x25e08380c68123 0x31a04dc101018d)))))) (q (q (q (q (q (w 0x5dc063408d811a 0x29609580c68143 0x31a053c0e1018d 0x21406340ad8306) (w 0x2be0c580c6810b 0x50a058c187018d 0x312036c06d0136 0x44009409b8096)) (q (w 0x7403e8338816b 0x2ba00eca510152 0x2cc031407d811a 0x2a604185e480c7) (w 0x179a057c0011009 0x2cc02040838106 0x12602483348183 0x1e65288079066d))) (q (q (w 0x12203fc07f003d 0x14c03c404980b2 0x30c0d3875480a7 0x25418f801101a6) (w 0x7a02cc06f003e 0x27c41c4079892e 0x1e7c48380350032 0x1c007849301ae)) (q (w 0x2561ae8343003e 0x1d5403280ed0279 0x24406988390162 0x21403f86ed011a) (w 0x11c02580bd012a 0x1bc46c807906ba 0x236c02c886b0686 0xc02032c01f063e)))) (q (q (q (w 0x125a03cc08500fe 0x1940498079012a 0x7c46c88db063e 0x30202cc05910d6) (w 0x264019815b02da 0x15424b804b017a 0x7c037805911ae 0x15c03680768067)) (q (w 0xc2a02bc16d063e 0x4405a83350052 0x33c02b400b8016 0x12e025830a8053) (w 0x1cc014809b0179 0xac03f8055063e 0x4424b4029803e 0x25c202ac06f003e))) (q (q (w 0xd424b88390032 0x8c3cf8907003e 0x236c02a84930692 0xcc014800f000e) (w 0x4405c400f91b2 0x241c028839a8023 0x12402980bc803f 0x1e7c0134023810a)) (q (w 0x7cc168801f0e8a 0xe4002401f8696 0x1454004805e804f 0x29400880168053) (w 0x284c3f880850142 0x15240148783122a 0x4600080210c7e 0x224075809700d5))))) (q (q (q (q (w 0x29c008801d00fa 0x284c3f88023011a 0x2140148783122a 0x4010863f0a92) (w 0x5c02180628023 0x200c04c80a1014a 0x1aa00bc0010022 0x37c04480eb0076)) (q (w 0x2ec046815b00fa 0x28c00e80530046 0xb640264023810a 0x13c4b3878306c2) (w 0x1fc41a180091602 0x29c05e82a50092 0x21401181b7015a 0x18fc0088803002e))) (q (q (w 0x43f987ab0042 0xe401380070a2a 0x49c1234011801e 0x21c37e86c3016e) (w 0x7cc01b863f003e 0x9c01082d10a2a 0x4601c800f0022 0x4400bc0670fd9)) (q (w 0x17465940118072 0x6441f401f8022 0x6a008c011003e 0x27c01784df056a) (w 0x1ad448386c90e82 0x171c2e4879f0f32 0x18444ae81c10376 0xb6c2a4803f0106)))) (q (q (q (w 0xd3431f84930a2a 0x440380af1966 0xf41ae80608033 0x5d402081b70012) (w 0x14540a480990166 0x644018805100e 0x401c800f0022 0xe400b4011800e)) (q (w 0x88402540118022 0x660238a6e802f 0x6e28885490151 0x2aa00fc0350021) (w 0x8341d584f10772 0x1d0412584cd09be 0x1e6403a80151222 0x6c30884670f26))) (q (q (w 0x144431f834d0926 0x201c004831d0a92 0x59c03e401b8002 0x1dcc605801d014a) (w 0x25c045807b0a6a 0x234066809d008a 0x2f400d8085001a 0xc7400c801701a2)) (q (w 0x44002859d011e 0x7c0038001001e 0x6400b815e800b 0x14034808f063a) (w 0x6ec34640058022 0xd74278839716fe 0x15bc01680130772 0x1b7c26f8003075a)))))))) (q (q (q (w 0x1e6c48889070e82 0x25743c9879f0f32 0xb5c32085050102 0x3c266834b0aae) (w 0x2c7439140038926 0x111421681ef0bb6 0x1e6430183ad075e 0x17d4012803112ba)) (q (w 0x6543f8848700e2 0x1eac3f9800d0016 0x201c31f834b0aae 0x133428380010012) (w 0x1d4034800305ae 0x16c05f814b002a 0x5c00c8c9b017a 0x5d4004831d195a))) (w 0x7c40380af0166 0x4008800f000a 0x2b000e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h48 h90 h91 h100 h107 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2261709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3955,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u90 Z895 90),(R u37 Z1912 37),Z3166⟩,⟨⟨Z267,(R Z4089 u48 48),Z267,Z267⟩,Z1097,(R u101 Z2311 101),Z3386⟩,⟨Z477,(R u90 (R Z1335 u89 89) 90),(R (R Z2646 u113 113) u123 123),Z3617⟩,⟨Z688,(R u32 Z1608 32),Z2829,Z3858⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3976,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z948 91),(R u37 (R u7 Z1974 7) 37),Z3246⟩,⟨⟨(R u7 Z305 7),(R Z4118 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1127,Z2382,Z3443⟩,⟨Z551,(R u91 Z1428 91),(R u100 Z2683 100),Z3690⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1672 1) 37),Z2862,Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3997 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,Z992,(R u57 Z2074 57),(R u32 Z3279 32)⟩,⟨⟨(R u7 Z335 7),(R Z4136 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1172 71),Z2482,Z3506⟩,⟨Z597,(R u32 Z1503 32),Z2757,Z3778⟩,⟨(R u32 Z772 32),(R u100 Z1852 100),Z2909,Z3912⟩⟩,⟨⟨⟨Z158,Z4052,Z158,Z158⟩,(R Z1047 u5 5),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3331⟩,⟨⟨Z387,(R Z4159 u124 124),Z387,Z387⟩,Z1209,(R Z2563 u58 58),Z3560⟩,⟨Z641,(R u32 Z1556 32),Z2777,Z3817⟩,⟨(R u65 Z840 65),(R u37 Z1885 37),(R u57 Z3010 57),(R Z3934 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3959,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u90 Z907 90),(R u101 Z1934 101),(R Z3179 u58 58)⟩,⟨⟨Z285,Z4093,Z285,Z285⟩,Z1102,Z2335,Z3403⟩,⟨(R Z488 u106 106),(R u91 (R Z1388 u89 89) 91),Z2651,Z3633⟩,⟨Z701,(R u32 Z1612 32),Z2833,Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3980,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z958 91),(R u101 (R u71 Z2000 71) 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z315 7),Z4122,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1137 7),(R u107 Z2414 107),Z3454⟩,⟨Z565,Z1470,(R u37 Z2706 37),Z3710⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1698 65) 101),Z2872,Z3886⟩⟩,⟨⟨⟨Z87,Z4004,Z87,Z87⟩,Z1002,Z2124,(R (R (R Z3313 u96 96) u124 124) u126 126)⟩,⟨⟨(R u7 Z341 7),(R (R Z4147 u48 48) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u32 Z1184 32),Z2486,Z3515⟩,⟨Z605,(R u32 Z1514 32),Z2764,Z3786⟩,⟨Z791,(R u100 Z1864 100),(R u57 Z2920 57),Z3920⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4058 u48 48),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1053,Z2239,Z3341⟩,⟨⟨(R u65 Z415 65),(R Z4163 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1221,Z2600,Z3596⟩,⟨Z652,Z1568,(R (R Z2801 u114 114) u126 126),Z3824⟩,⟨Z864,(R u101 Z1892 101),(R Z3075 u58 58),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3966,(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,(R u101 Z1939 101),(R Z3184 u58 58)⟩,⟨⟨Z289,(R Z4097 u124 124),Z289,Z289⟩,Z1108,Z2347,Z3427⟩,⟨(R u91 Z522 91),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2658,Z3651⟩,⟨Z705,(R u32 Z1627 32),Z2839,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3988,(R u1 Z42 1),(R u1 Z42 1)⟩,Z971,Z2051,Z3265⟩,⟨⟨(R u71 Z320 71),(R Z4127 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1146 7),(R u107 Z2427 107),Z3477⟩,⟨Z570,Z1487,Z2722,Z3742⟩,⟨(R u71 Z746 71),(R Z1734 u36 36),Z2884,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4010 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1021,Z2135,Z3321⟩,⟨⟨(R u71 Z363 71),(R (R Z4151 u48 48) u126 126),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u32 Z1193 32),(R u57 Z2497 57),Z3528⟩,⟨(R Z625 u5 5),(R Z1525 u26 26),Z2768,Z3795⟩,⟨Z802,(R u100 Z1869 100),(R u57 Z2924 57),(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z184,(R Z4062 u124 124),Z184,Z184⟩,Z1060,(R u100 Z2267 100),Z3359⟩,⟨⟨Z440,(R Z4167 u126 126),Z440,Z440⟩,(R Z1233 u96 96),Z2618,Z3609⟩,⟨Z675,(R u91 Z1591 91),Z2808,Z3828⟩,⟨Z876,(R u101 (R Z1904 u69 69) 101),(R u57 Z3110 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3971 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z943 u27 27),Z1958,Z3233⟩,⟨⟨Z293,Z4101,Z293,Z293⟩,Z1123,Z2359,Z3434⟩,⟨(R u107 (R u91 Z535 91) 107),(R u32 Z1413 32),(R Z2670 u36 36),Z3666⟩,⟨(R u7 Z716 7),(R u32 Z1631 32),Z2855,Z3876⟩⟩,⟨⟨⟨Z61,(R Z3993 u114 114),Z61,Z61⟩,Z982,(R u100 Z2055 100),(R u32 Z3271 32)⟩,⟨⟨(R u71 Z330 71),Z4131,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),Z2475,Z3491⟩,⟨Z593,(R (R Z1498 u89 89) u125 125),(R (R Z2748 u113 113) u125 125),Z3756⟩,⟨Z759,Z1765,Z2896,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4014 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,(R Z2142 u58 58),Z3326⟩,⟨⟨(R u71 Z368 71),(R (R Z4155 u114 114) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u32 Z1199 32),Z2551,Z3550⟩,⟨Z631,(R u90 Z1543 90),Z2772,Z3806⟩,⟨(R u1 Z819 1),(R u37 Z1876 37),(R u57 Z2928 57),Z3930⟩⟩,⟨⟨⟨Z188,Z4083,Z188,Z188⟩,(R Z1075 u69 69),(R u37 Z2285 37),Z3380⟩,⟨(R Z465 u26 26),(R (R Z1256 u26 26) u27 27),(R (R Z2641 u113 113) u123 123),Z3613⟩,⟨Z682,(R u91 Z1597 91),Z2815,Z3833⟩,⟨(R Z885 u26 26),(R u37 Z1908 37),(R u57 Z3117 57),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3956,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 Z901 90),(R u37 Z1913 37),Z3167⟩,⟨⟨(R Z269 u5 5),(R Z4090 u48 48),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1098,(R u101 Z2317 101),Z3388⟩,⟨(R u90 Z478 90),(R u91 Z1372 91),Z2647,Z3619⟩,⟨Z689,(R u32 Z1609 32),Z2830,Z3859⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3977 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z950,(R u101 (R u71 Z1988 71) 101),Z3257⟩,⟨⟨(R u7 Z306 7),(R Z4119 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1128,Z2398,Z3446⟩,⟨Z557,(R u90 Z1434 90),(R u100 Z2692 100),Z3691⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1677 1) 37),Z2863,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,Z994,Z2118,(R u32 Z3282 32)⟩,⟨⟨(R u7 Z337 7),(R (R Z4137 u106 106) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1175 71),Z2483,Z3509⟩,⟨Z598,(R u32 Z1504 32),Z2758,Z3780⟩,⟨(R u32 Z775 32),(R u100 Z1853 100),Z2910,Z3913⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4054,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1049 u5 5),(R (R u107 Z2221 107) u123 123),Z3335⟩,⟨⟨(R u1 Z398 1),(R Z4160 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1212,(R Z2565 u58 58),Z3589⟩,⟨Z644,(R u32 Z1557 32),Z2783,Z3820⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),Z3072,(R Z3935 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3960,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z913 u114 114),(R u101 Z1936 101),(R Z3180 u58 58)⟩,⟨⟨Z286,Z4094,Z286,Z286⟩,Z1103,Z2336,Z3415⟩,⟨Z493,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2652,Z3635⟩,⟨Z702,(R u32 Z1614 32),Z2834,Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z961 91),Z2011,(R Z3262 u123 123)⟩,⟨⟨(R u7 Z316 7),Z4124,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1139 7),(R u107 Z2415 107),Z3456⟩,⟨Z567,Z1471,(R u37 Z2710 37),Z3712⟩,⟨(R u71 Z740 71),Z1712,Z2880,Z3895⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,Z1017,Z2126,(R (R (R Z3316 u96 96) u124 124) u126 126)⟩,⟨⟨(R u7 Z342 7),(R Z4148 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u32 Z1187 32),Z2487,Z3519⟩,⟨Z609,(R u32 Z1515 32),Z2765,Z3787⟩,⟨Z795,(R u100 Z1865 100),(R u57 Z2921 57),(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z181,(R Z4059 u114 114),Z181,Z181⟩,Z1054,(R u107 (R u100 Z2254 100) 107),Z3351⟩,⟨⟨(R u65 Z418 65),Z4164,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1224,Z2607,Z3599⟩,⟨Z664,Z1569,(R (R Z2804 u114 114) u126 126),Z3825⟩,⟨Z865,(R u101 Z1898 101),(R Z3076 u58 58),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R u101 Z1940 101),Z3211⟩,⟨⟨Z290,(R Z4098 u124 124),Z290,Z290⟩,Z1109,Z2348,Z3428⟩,⟨(R u91 Z525 91),Z1394,Z2660,Z3661⟩,⟨(R u7 Z707 7),(R u32 Z1628 32),Z2841,Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3989,(R u1 Z43 1),(R u1 Z43 1)⟩,Z973,Z2052,Z3266⟩,⟨⟨(R u71 Z321 71),(R Z4128 u126 126),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),Z2432,Z3479⟩,⟨Z571,(R Z1494 u89 89),(R u101 Z2729 101),Z3746⟩,⟨(R u71 Z748 71),(R Z1735 u36 36),Z2885,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4011 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1022,(R Z2138 u58 58),Z3322⟩,⟨⟨(R u71 Z365 71),(R Z4152 u48 48),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1195,(R u57 Z2499 57),Z3534⟩,⟨Z626,(R u90 Z1531 90),Z2769,Z3799⟩,⟨(R Z809 u96 96),(R u100 Z1870 100),(R u57 Z2925 57),(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4063 u126 126),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1064,Z2276,Z3372⟩,⟨Z444,(R Z1234 u96 96),Z2619,Z3610⟩,⟨Z678,(R u91 Z1592 91),Z2810,Z3829⟩,⟨Z877,Z1905,(R u57 Z3111 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3973 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,Z944,(R u37 (R u7 Z1962 7) 37),Z3234⟩,⟨⟨(R Z295 u69 69),Z4102,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1124,Z2370,Z3437⟩,⟨(R u107 (R u91 Z538 91) 107),Z1414,(R Z2672 u36 36),Z3668⟩,⟨(R u7 Z719 7),(R u32 Z1632 32),Z2858,Z3877⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3994,(R u65 Z63 65),(R u65 Z63 65)⟩,Z986,(R u100 Z2056 100),(R u32 Z3273 32)⟩,⟨⟨(R u71 Z331 71),(R (R Z4133 u48 48) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1167 71),Z2476,Z3500⟩,⟨Z594,(R (R Z1499 u89 89) u125 125),Z2753,Z3757⟩,⟨(R u32 Z761 32),(R (R Z1787 u36 36) u43 43),Z2906,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4015 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1041,(R Z2143 u58 58),Z3327⟩,⟨⟨(R u71 Z369 71),(R (R Z4156 u114 114) u126 126),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u32 Z1200 32),Z2553,Z3551⟩,⟨Z632,(R (R Z1550 u96 96) u126 126),Z2773,Z3810⟩,⟨(R u1 Z823 1),(R u37 Z1879 37),(R (R u57 Z2929 57) u58 58),Z3931⟩⟩,⟨⟨⟨Z247,Z4084,Z247,Z247⟩,Z1076,(R u37 Z2291 37),Z3382⟩,⟨Z467,(R u122 (R u90 Z1329 90) 122),(R (R Z2642 u113 113) u123 123),Z3614⟩,⟨Z683,(R u91 Z1598 91),Z2817,Z3835⟩,⟨(R Z889 u26 26),(R u37 Z1909 37),(R u57 Z3118 57),(R Z3951 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3957 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,Z902,(R u37 Z1915 37),Z3168⟩,⟨⟨(R Z270 u5 5),(R Z4091 u114 114),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1100,(R (R Z2325 u105 105) u125 125),Z3390⟩,⟨(R u90 Z480 90),(R u91 Z1373 91),Z2648,Z3620⟩,⟨Z696,(R u32 Z1610 32),Z2831,Z3860⟩⟩,⟨⟨⟨Z35,(R Z3978 u126 126),Z35,Z35⟩,(R u91 Z952 91),(R u101 (R u71 Z1997 71) 101),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z311 7),(R Z4120 u114 114),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1129,(R (R Z2404 u43 43) u48 48),Z3451⟩,⟨Z559,Z1447,Z2700,Z3696⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1678 1) 37),Z2865,Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,Z995,Z2119,Z3298⟩,⟨⟨(R u7 Z339 7),(R (R Z4138 u106 106) u126 126),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1177,Z2484,Z3510⟩,⟨Z599,Z1509,Z2760,Z3783⟩,⟨(R Z780 u48 48),(R u100 Z1854 100),Z2911,Z3914⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4055,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1050,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3337⟩,⟨⟨(R u1 Z401 1),Z4161,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1215,(R Z2567 u58 58),Z3593⟩,⟨(R Z647 u69 69),(R u32 Z1562 32),Z2795,Z3821⟩,⟨(R u65 Z849 65),(R u101 Z1890 101),(R Z3073 u58 58),(R Z3936 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3961,(R u1 Z16 1),(R u1 Z16 1)⟩,Z917,(R u101 Z1937 101),(R Z3181 u58 58)⟩,⟨⟨Z287,Z4095,Z287,Z287⟩,Z1105,Z2339,Z3424⟩,⟨Z494,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2654,Z3644⟩,⟨Z703,(R u32 Z1617 32),Z2836,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3985,(R u1 Z39 1),(R u1 Z39 1)⟩,Z966,(R (R Z2033 u36 36) u48 48),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4125,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1143 7),Z2418,Z3458⟩,⟨Z568,Z1472,(R u37 Z2712 37),Z3735⟩,⟨(R u71 Z742 71),Z1729,Z2881,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4007,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1018,Z2128,Z3318⟩,⟨⟨(R u7 Z343 7),(R Z4149 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1189,(R u57 Z2490 57),Z3524⟩,⟨Z618,(R u32 Z1516 32),Z2766,Z3792⟩,⟨Z797,(R u100 Z1866 100),(R u57 Z2922 57),(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4060,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1056,(R u107 Z2256 107),Z3352⟩,⟨⟨(R u65 Z424 65),(R (R Z4165 u124 124) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1227,Z2615,Z3604⟩,⟨Z668,(R Z1579 u27 27),(R (R Z2805 u114 114) u126 126),Z3826⟩,⟨Z868,(R u101 Z1899 101),(R Z3078 u58 58),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3969,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z938 u27 27),(R u101 Z1941 101),Z3225⟩,⟨⟨Z291,(R Z4099 u126 126),Z291,Z291⟩,Z1110,(R Z2351 u48 48),Z3432⟩,⟨(R u107 (R u91 Z529 91) 107),(R u32 Z1411 32),Z2662,Z3663⟩,⟨(R u7 Z713 7),(R u32 Z1629 32),Z2843,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3990 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,Z976,Z2053,(R u32 Z3268 32)⟩,⟨⟨(R u71 Z327 71),(R Z4129 u126 126),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1149 7),Z2473,Z3481⟩,⟨Z572,(R (R Z1495 u89 89) u125 125),(R u101 Z2736 101),Z3752⟩,⟨(R u71 Z751 71),(R u100 Z1751 100),Z2887,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4012,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1023,(R Z2140 u58 58),Z3324⟩,⟨⟨(R u71 Z366 71),(R Z4153 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 Z1196 32),(R u57 Z2503 57),Z3545⟩,⟨Z628,(R u90 Z1532 90),Z2770,Z3801⟩,⟨Z811,(R u37 Z1873 37),(R u57 Z2926 57),(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4064,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1067,(R u37 Z2278 37),Z3373⟩,⟨Z453,(R u57 Z1253 57),Z2620,Z3611⟩,⟨Z679,Z1594,Z2811,Z3830⟩,⟨Z880,(R u37 Z1906 37),(R u57 Z3112 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3974 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z945 91),(R u37 (R u7 Z1971 7) 37),Z3235⟩,⟨⟨(R Z296 u69 69),(R Z4114 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1125,(R (R Z2376 u106 106) u126 126),Z3439⟩,⟨Z546,(R u91 (R u90 Z1422 90) 91),(R u100 Z2679 100),Z3670⟩,⟨(R u7 Z720 7),Z1659,Z2859,Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3995,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,Z2057,Z3275⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4134 u106 106) u114 114),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1169 71),Z2477,Z3501⟩,⟨Z595,Z1500,Z2754,Z3763⟩,⟨(R u32 Z764 32),(R u107 (R u100 Z1799 100) 107),Z2907,Z3908⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,(R Z1044 u5 5),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3328⟩,⟨⟨(R u71 Z370 71),(R Z4157 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u32 Z1202 32),Z2560,Z3555⟩,⟨Z635,Z1553,Z2774,Z3811⟩,⟨(R u1 Z825 1),(R u37 Z1880 37),(R u57 Z3000 57),Z3932⟩⟩,⟨⟨⟨Z261,(R Z4085 u106 106),Z261,Z261⟩,Z1089,(R u37 Z2294 37),Z3384⟩,⟨(R u90 Z469 90),(R u122 (R u90 Z1330 90) 122),(R (R Z2644 u113 113) u123 123),Z3615⟩,⟨Z685,(R Z1603 u96 96),Z2821,Z3837⟩,⟨Z891,(R u37 Z1910 37),(R u57 Z3123 57),(R Z3953 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3958 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u90 Z904 90),(R u101 Z1933 101),Z3178⟩,⟨⟨Z284,(R Z4092 u114 114),Z284,Z284⟩,Z1101,Z2329,Z3401⟩,⟨(R u90 Z483 90),(R u91 Z1384 91),Z2649,Z3632⟩,⟨Z699,(R u32 Z1611 32),Z2832,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3979,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z954 91),(R u101 (R u71 Z1999 71) 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z312 7),(R Z4121 u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1135 7),Z2411,Z3452⟩,⟨Z564,Z1469,(R u37 Z2703 37),Z3708⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1692 65) 101),Z2866,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4003,(R u65 Z71 65),(R u65 Z71 65)⟩,Z996,Z2122,(R (R (R Z3312 u96 96) u124 124) u126 126)⟩,⟨⟨(R u7 Z340 7),(R Z4139 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,Z2485,Z3512⟩,⟨Z602,Z1510,Z2762,Z3784⟩,⟨Z788,(R u100 Z1859 100),(R u57 Z2919 57),Z3919⟩⟩,⟨⟨⟨Z179,(R Z4056 u106 106),Z179,Z179⟩,Z1051,Z2223,Z3339⟩,⟨⟨Z410,(R Z4162 u124 124),Z410,Z410⟩,Z1220,Z2594,Z3595⟩,⟨(R Z651 u69 69),(R u32 Z1563 32),(R (R Z2800 u114 114) u126 126),Z3823⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1891 101),(R Z3074 u58 58),Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3964,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z918,(R u101 Z1938 101),(R Z3183 u58 58)⟩,⟨⟨Z288,Z4096,Z288,Z288⟩,Z1107,Z2346,Z3425⟩,⟨(R (R Z519 u27 27) u43 43),(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2656,Z3645⟩,⟨Z704,(R u32 Z1620 32),Z2837,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3986,(R u1 Z41 1),(R u1 Z41 1)⟩,Z970,(R u100 Z2050 100),Z3264⟩,⟨⟨(R u71 Z319 71),(R Z4126 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1145 7),(R u107 Z2420 107),Z3469⟩,⟨Z569,Z1473,(R u37 Z2716 37),Z3739⟩,⟨(R u71 Z745 71),Z1732,Z2883,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4008 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1020,Z2132,Z3319⟩,⟨⟨(R u71 Z362 71),(R (R Z4150 u48 48) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u32 Z1191 32),(R u57 Z2493 57),Z3525⟩,⟨(R Z621 u5 5),Z1520,Z2767,Z3794⟩,⟨Z799,(R u100 Z1867 100),(R u57 Z2923 57),(R Z3925 u48 48)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4061,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1058,(R u107 (R u100 Z2258 100) 107),Z3353⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4166 u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1230 u96 96),Z2616,Z3608⟩,⟨Z673,(R u91 Z1590 91),Z2806,Z3827⟩,⟨Z871,(R u101 Z1901 101),(R u57 Z3106 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z942 u27 27),Z1957,Z3232⟩,⟨⟨Z292,(R Z4100 u126 126),Z292,Z292⟩,Z1112,(R Z2353 u48 48),Z3433⟩,⟨(R u91 Z531 91),(R u32 Z1412 32),Z2665,Z3665⟩,⟨(R u7 Z714 7),(R u32 Z1630 32),Z2850,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3992 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,Z980,(R u100 Z2054 100),Z3269⟩,⟨⟨(R u71 Z328 71),Z4130,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1161 71),Z2474,Z3486⟩,⟨Z580,(R (R Z1496 u89 89) u125 125),(R u101 Z2742 101),Z3754⟩,⟨Z758,(R (R Z1763 u106 106) u114 114),Z2894,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4013,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,(R Z2141 u58 58),Z3325⟩,⟨⟨(R u71 Z367 71),(R Z4154 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u32 Z1197 32),Z2547,Z3548⟩,⟨Z629,Z1534,Z2771,Z3803⟩,⟨(R u1 Z814 1),(R u37 Z1875 37),(R u57 Z2927 57),Z3929⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4082,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1072 u69 69),(R u37 Z2281 37),Z3375⟩,⟨Z455,(R u57 Z1254 57),Z2627,Z3612⟩,⟨Z680,Z1595,Z2813,Z3832⟩,⟨Z883,(R u37 Z1907 37),(R u57 Z3116 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,(R u37 (R u7 Z1973 7) 37),Z3236⟩,⟨⟨(R u7 Z304 7),(R Z4115 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1126,(R (R Z2380 u106 106) u126 126),Z3441⟩,⟨Z548,(R u91 (R u90 Z1423 90) 91),Z2680,Z3689⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1666 1) 37),Z2860,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3996 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z991,(R u57 Z2070 57),(R u32 Z3277 32)⟩,⟨⟨Z334,(R Z4135 u106 106),Z334,Z334⟩,(R u71 Z1171 71),Z2480,Z3505⟩,⟨Z596,(R u32 Z1502 32),Z2755,Z3776⟩,⟨(R u32 Z770 32),(R u100 Z1849 100),Z2908,Z3911⟩⟩,⟨⟨⟨Z155,Z4051,Z155,Z155⟩,(R Z1046 u5 5),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3330⟩,⟨⟨Z386,Z4158,Z386,Z386⟩,Z1205,(R Z2562 u58 58),Z3557⟩,⟨Z637,(R u32 Z1555 32),Z2776,Z3816⟩,⟨Z833,(R u37 Z1883 37),(R u57 Z3001 57),(R Z3933 u124 124)⟩⟩,⟨⟨⟨Z264,(R Z4086 u106 106),Z264,Z264⟩,Z1092,Z2299,Z3385⟩,⟨(R u90 Z472 90),(R u122 (R u90 Z1334 90) 122),(R Z2645 u123 123),Z3616⟩,⟨Z687,(R u32 Z1607 32),Z2824,Z3854⟩,⟨(R u90 Z892 90),(R u37 Z1911 37),(R u57 Z3124 57),(R Z3954 u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
