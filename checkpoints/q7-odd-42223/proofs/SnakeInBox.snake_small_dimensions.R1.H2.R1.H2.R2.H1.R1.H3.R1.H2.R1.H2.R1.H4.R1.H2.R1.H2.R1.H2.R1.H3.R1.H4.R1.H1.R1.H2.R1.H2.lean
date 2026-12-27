import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2267088 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819308695) (lf 1007735) (lf 688207)) (node (lf 46731190509573) (lf 17114325179) (lf 3227943) (lf 46731190509573)) (node (lf 123705863954589) (lf 5704933395) (lf 11543830572) (lf 123705863954589)) (node (lf 32438613270563) (lf 131407277777063) (lf 11543150636) (lf 32438613270563))) (node (node (lf 13221798021) (lf 1515689) (lf 15571026104) (lf 16107044948)) (node (lf 84628054252200188107210772) (lf 1614019) (lf 3408201) (lf 84628054252200188107210772)) (node (lf 87650737709102135901454371) (lf 53332287332377) (lf 1106044) (lf 87650737709102135901454371)) (node (lf 130304812916909) (lf 15638257833) (lf 1695796) (lf 130304812916909))) (node (node (lf 92919001325701) (lf 68723839311931) (lf 8523751521) (lf 139654083887216)) (node (lf 981871590655615122) (lf 1925327) (lf 3408225) (lf 981871590655615122)) (node (lf 95119098552453) (lf 121510666272924) (lf 131951596797976) (lf 95119098552453)) (node (lf 1450033) (lf 68727060930637) (lf 139650460008506) (lf 1450033))) (node (node (lf 5435957257) (lf 103916399599773) (lf 3211529) (lf 5435957257)) (node (lf 10671579287) (lf 663631) (lf 3539315) (lf 10671579287)) (node (lf 1384489) (lf 1013431976446263456) (lf 94569274638376) (lf 1384489)) (node (lf 106114751733905) (lf 140203773452463) (lf 819267) (lf 106114751733905)))) (node (node (node (lf 1597573) (lf 12752191638) (lf 1007715) (lf 819279)) (node (lf 85772108734610) (lf 17114325151) (lf 3440941) (lf 85772108734610)) (node (lf 106113677893785) (lf 12544182333624451366932) (lf 12886007872) (lf 106113677893785)) (node (lf 129205167038635) (lf 127558852591782) (lf 123156845821996) (lf 129205167038635))) (node (node (lf 319495) (lf 12953526425) (lf 8389615725) (lf 126458870415456)) (node (lf 88520954929289) (lf 55531042086981) (lf 3195211) (lf 88520954929289)) (node (lf 1351717) (lf 1777817) (lf 92369177608216) (lf 1351717)) (node (lf 8707655931444491223180) (lf 16040960235) (lf 15435874356) (lf 8707655931444491223180))) (node (node (lf 95117487743109) (lf 33539064438813) (lf 8389533761) (lf 95117487743109)) (node (lf 88521223397525) (lf 7315529805) (lf 3391845) (lf 88521223397525)) (node (lf 1368103) (lf 15101321375) (lf 10469408796) (lf 1368103)) (node (lf 97318524526761) (lf 59930162339885) (lf 13893107776) (lf 97318524526761))) (node (node (lf 11879587985) (lf 1564735) (lf 3162383) (lf 11879587985)) (node (lf 14966841503) (lf 1695943) (lf 3219847) (lf 14966841503)) (node (lf 89464347826474012186542088) (lf 6778806307) (lf 11274838056) (lf 89464347826474012186542088)) (node (lf 3959857203) (lf 9372022478413690945710) (lf 1597564) (lf 3959857203)))) (node (node (node (lf 1597587) (lf 35737953542185) (lf 811059) (lf 16107823216)) (node (lf 10268893331) (lf 869299194305118384) (lf 3473717) (lf 10268893331)) (node (lf 123708011454621) (lf 14967054487) (lf 15033171975) (lf 123708011454621)) (node (lf 90673421238059478307651620) (lf 57731273498665) (lf 11543740460) (lf 90673421238059478307651620))) (node (node (lf 1630343) (lf 105015911211163) (lf 140203773386943) (lf 15435874404)) (node (lf 7969822190145161576584) (lf 99135754527527676485877828) (lf 3178833) (lf 7969822190145161576584)) (node (lf 29140078370853) (lf 14967070875) (lf 105563317338136) (lf 29140078370853)) (node (lf 12819243183) (lf 62129722712165) (lf 105565599039546) (lf 12819243183))) (node (node (lf 112711552966797) (lf 68723839311925) (lf 3227907) (lf 112711552966797)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 3539301) (lf 8117414157133615939732)) (node (lf 11342766243) (lf 9371954918371161129118) (lf 13892812828) (lf 11342766243)) (node (lf 132503030849705) (lf 132507057627309) (lf 126456722931776) (lf 132503030849705))) (node (node (lf 1220629) (lf 140200686117051) (lf 3408153) (lf 1220629)) (node (lf 18143888220177) (lf 62128917192777) (lf 3473789) (lf 18143888220177)) (node (lf 128104447402149) (lf 13134568226422340206628) (lf 13892911144) (lf 128104447402149)) (node (lf 33538930286629) (lf 111225344864161882050265136) (lf 1695816) (lf 33538930286629)))) (node (node (node (lf 11074084997) (lf 12953526441) (lf 1908953) (lf 17047347326)) (node (lf 1237139) (lf 869298094524989600) (lf 3350935) (lf 1237139)) (node (lf 123708011454609) (lf 14497136790) (lf 15436144742) (lf 123708011454609)) (node (lf 130304007577771) (lf 57731139051561) (lf 548916) (lf 130304007577771))) (node (node (lf 40134926082057) (lf 103366643761306) (lf 140203706269886) (lf 131956831289446)) (node (lf 102815008792731) (lf 1679555) (lf 3473749) (lf 102815008792731)) (node (lf 55528894308389) (lf 53332555767837) (lf 10201235480) (lf 55528894308389)) (node (lf 16040452267) (lf 68726792478765) (lf 12483067962) (lf 16040452267))) (node (node (lf 1433745) (lf 68723570810925) (lf 3449251) (lf 1433745)) (node (lf 10805829787) (lf 15906480325) (lf 3211631) (lf 10805829787)) (node (lf 11745419427) (lf 123710025113761) (lf 126454307012636) (lf 11745419427)) (node (lf 132503030833321) (lf 110621361574202983892762670) (lf 589891) (lf 132503030833321))) (node (node (lf 29139004497941) (lf 140200686117039) (lf 3490077) (lf 29139004497941)) (node (lf 53330676293657) (lf 132506252353681) (lf 10201653272) (lf 53330676293657)) (node (lf 8560118009301034123428) (lf 1892455) (lf 126455112319016) (lf 8560118009301034123428)) (node (lf 11363446580124630417428) (lf 1085498367919587504) (lf 15435874376) (lf 11363446580124630417428))))) (node (node (node (node (lf 1106053) (lf 12819161239) (lf 974947) (lf 1695828)) (node (lf 46732801187861) (lf 140200551866543) (lf 3408169) (lf 46732801187861)) (node (lf 106113677910169) (lf 48933972369477) (lf 425991) (lf 106113677910169)) (node (lf 32438747488291) (lf 128108608413863) (lf 105564659515436) (lf 32438747488291))) (node (node (lf 7231862348606289805445) (lf 1515673) (lf 8523849851) (lf 1015892)) (node (lf 84628054252196339615170568) (lf 1630403) (lf 3457353) (lf 84628054252196339615170568)) (node (lf 11208532131) (lf 48933972287513) (lf 17046683655) (lf 11208532131)) (node (lf 130304812884133) (lf 16175145129) (lf 688180) (lf 130304812884133))) (node (node (lf 92919001391241) (lf 33539064504365) (lf 8523751489) (lf 17046683772)) (node (lf 981886983952621714) (lf 1925315) (lf 3440993) (lf 981886983952621714)) (node (lf 94569275629730) (lf 1826911) (lf 10201563160) (lf 94569275629730)) (node (lf 26941055115281) (lf 68727060930605) (lf 13087801408) (lf 26941055115281))) (node (node (lf 10805715085) (lf 106115557073053) (lf 3178765) (lf 10805715085)) (node (lf 12819095707) (lf 647239) (lf 3252619) (lf 12819095707)) (node (lf 57727649128487) (lf 1013430876934635680) (lf 11274715176) (lf 57727649128487)) (node (lf 132504104607913) (lf 9372026984762366017742) (lf 15436636262) (lf 132504104607913)))) (node (node (node (lf 1204359) (lf 12349390998) (lf 1007699) (lf 1695844)) (node (lf 83572884127876) (lf 1581121) (lf 3375413) (lf 83572884127876)) (node (lf 123705863938201) (lf 12544200348022960848916) (lf 589831) (lf 123705863938201)) (node (lf 1053937981860438178) (lf 1908841) (lf 11543543852) (lf 1053937981860438178))) (node (node (lf 1122439) (lf 12416524441) (lf 14020088513050138345532) (lf 131956428636256)) (node (lf 119307817394327) (lf 55531042021381) (lf 3244363) (lf 119307817394327)) (node (lf 29139809902627) (lf 15101272217) (lf 94568200896536) (lf 29139809902627)) (node (lf 8707709976289488486540) (lf 16040943787) (lf 16107044916) (lf 8707709976289488486540))) (node (node (lf 95118293082253) (lf 68723570860077) (lf 8389402689) (lf 95118293082253)) (node (lf 88521223397517) (lf 6241755205) (lf 3424613) (lf 88521223397517)) (node (lf 56627600613411) (lf 140202833862815) (lf 105563585773596) (lf 56627600613411)) (node (lf 106114751783085) (lf 68726792233005) (lf 12885590080) (lf 106114751783085))) (node (node (lf 14027071633) (lf 12953575611) (lf 3211535) (lf 14027071633)) (node (lf 1318945) (lf 1827023) (lf 3375485) (lf 1318945)) (node (lf 89464347826477860678582280) (lf 59930162520101) (lf 13087604776) (lf 89464347826477860678582280)) (node (lf 3557187603) (lf 1974385) (lf 17046683715) (lf 3557187603)))) (node (node (node (lf 1597603) (lf 35737953542169) (lf 679987) (lf 1015887)) (node (lf 10268893331) (lf 869299194305118368) (lf 3506485) (lf 10268893331)) (node (lf 106113677861009) (lf 14564253847) (lf 15033491552) (lf 106113677861009)) (node (lf 90673421238059478307602444) (lf 62129454243881) (lf 139649520484396) (lf 90673421238059478307602444))) (node (node (lf 1122313) (lf 104466222637226) (lf 17114710238) (lf 16107044964)) (node (lf 7969822190145161560200) (lf 99135754527527676485861384) (lf 3375445) (lf 7969822190145161560200)) (node (lf 24741763391493) (lf 1810525) (lf 10201137176) (lf 24741763391493)) (node (lf 16040468655) (lf 68727060930667) (lf 12482838586) (lf 16040468655))) (node (node (lf 385041) (lf 68723839311917) (lf 3252619) (lf 385041)) (node (lf 8117414157133615939724) (lf 14027432133) (lf 3359079) (lf 8117414157133615939724)) (node (lf 127004935774371) (lf 1843297) (lf 10469670940) (lf 127004935774371)) (node (lf 132504104607919) (lf 130307833036972) (lf 131954281152576) (lf 132504104607919))) (node (node (lf 46730922074131) (lf 12953575599) (lf 3490073) (lf 46730922074131)) (node (lf 35736342732825) (lf 101553901283135817486237712) (lf 3359103) (lf 35736342732825)) (node (lf 97318121824393) (lf 13134550210374361710628) (lf 11274977320) (lf 97318121824393)) (node (lf 31339638464533) (lf 132507192107241) (lf 688200) (lf 31339638464533)))) (node (node (node (lf 11074117765) (lf 12953526425) (lf 1908921) (lf 15033172052)) (node (lf 1302679) (lf 565315) (lf 3408193) (lf 1302679)) (node (lf 8264866511433774596240) (lf 14899789974) (lf 16107044871) (lf 8264866511433774596240)) (node (lf 103915460059301) (lf 62129453998121) (lf 1597492) (lf 103915460059301))) (node (node (lf 79791760533807327459983364) (lf 104466155389082) (lf 8523849841) (lf 15436054630)) (node (lf 102814874558611) (lf 1794253) (lf 3490133) (lf 102814874558611)) (node (lf 55528894341157) (lf 68725987057693) (lf 123155503644696) (lf 55528894341157)) (node (lf 12819226791) (lf 68727060930661) (lf 126456320278586) (lf 12819226791))) (node (node (lf 1433759) (lf 68723570810909) (lf 3482023) (lf 1433759)) (node (lf 10805829783) (lf 15906611405) (lf 3441009) (lf 10805829783)) (node (lf 15503515811) (lf 1013431976714764496) (lf 131951865233436) (lf 15503515811)) (node (lf 106114751766673) (lf 140203907735787) (lf 1597524) (lf 106114751766673))) (node (node (lf 46731190542357) (lf 140200686117023) (lf 3178785) (lf 46731190542357)) (node (lf 87046201075363972919820304) (lf 1080987069898670284) (lf 10470088732) (lf 87046201075363972919820304)) (node (lf 8560118009301034123400) (lf 108203214782563847118798918) (lf 131952670539816) (lf 8560118009301034123400)) (node (lf 11363464594523139899412) (lf 1085498367919390896) (lf 16107044936) (lf 11363464594523139899412))))) (node (node (node (node (lf 1204357) (lf 104465954029718) (lf 974931) (lf 15033172047)) (node (lf 86321931657363) (lf 140200551866527) (lf 3457321) (lf 86321931657363)) (node (lf 123708011454623) (lf 12544200349672429731908) (lf 1105972) (lf 123708011454623)) (node (lf 102816082665643) (lf 130857454854342) (lf 11543314476) (lf 102816082665643))) (node (node (lf 73735) (lf 106115288604825) (lf 8389615675) (lf 17046683732)) (node (lf 84628054252200188107210760) (lf 55531042054213) (lf 3490121) (lf 84628054252200188107210760)) (node (lf 11476983971) (lf 53332287234073) (lf 17046757502) (lf 11476983971)) (node (lf 6936768500368374268044) (lf 131957033582760) (lf 15033172020) (lf 6936768500368374268044))) (node (node (lf 684626317392527492) (lf 33539064504349) (lf 8523620417) (lf 684626317392527492)) (node (lf 1286173) (lf 1925339) (lf 3514795) (lf 1286173)) (node (lf 92370051022980) (lf 15101321435) (lf 139648178307096) (lf 92370051022980)) (node (lf 62125695672361) (lf 68726792429645) (lf 12885491776) (lf 62125695672361))) (node (node (lf 10805715081) (lf 105565801365676) (lf 3195149) (lf 10805715081)) (node (lf 14966579355) (lf 909391) (lf 3449251) (lf 14966579355)) (node (lf 31338833158153) (lf 6913040483) (lf 102265856147496) (lf 31338833158153)) (node (lf 132503030800529) (lf 8855513644349823500462) (lf 16107044931) (lf 132503030800529)))) (node (node (node (lf 1335431) (lf 104465954029718) (lf 1007667) (lf 15436734566)) (node (lf 85772108734596) (lf 96716463925156082222497824) (lf 3391797) (lf 85772108734596)) (node (lf 106113677893777) (lf 12544200349672429617172) (lf 1105992) (lf 106113677893777)) (node (lf 1417261) (lf 62129454243941) (lf 126455380754476) (lf 1417261))) (node (node (lf 1237127) (lf 94905178124558541550665770) (lf 2089087) (lf 15033401440)) (node (lf 101715094446217) (lf 13691822274) (lf 3293515) (lf 101715094446217)) (node (lf 55528088969251) (lf 6241869907) (lf 10200973336) (lf 55528088969251)) (node (lf 8707709974640019669132) (lf 130857723322538) (lf 1015860) (lf 8707709974640019669132))) (node (node (lf 112711552868493) (lf 35738221977645) (lf 7584096321) (lf 112711552868493)) (node (lf 121506840682651) (lf 7315497029) (lf 3457381) (lf 121506840682651)) (node (lf 56628003282983) (lf 17114587355) (lf 13087506460) (lf 56628003282983)) (node (lf 132503030849709) (lf 110016382146554406048989228) (lf 123158187999296) (lf 132503030849709))) (node (node (lf 14027202705) (lf 106115691405487) (lf 3326223) (lf 14027202705)) (node (lf 18144022470681) (lf 1958095) (lf 3416479) (lf 18144022470681)) (node (lf 89464347826477860678565896) (lf 59930162274341) (lf 11274879016) (lf 89464347826477860678565896)) (node (lf 3959840803) (lf 7584194665) (lf 17047249022) (lf 3959840803)))) (node (node (node (lf 873787397950718084) (lf 31339638497305) (lf 13651140118577370775602) (lf 1695868)) (node (lf 10671562903) (lf 869299194305052832) (lf 3522869) (lf 10671562903)) (node (lf 123705863905425) (lf 14899937478) (lf 819207) (lf 123705863905425)) (node (lf 97318390292645) (lf 62129454227529) (lf 12482723892) (lf 97318390292645))) (node (node (lf 22541666164741) (lf 104466222637210) (lf 17114710206) (lf 1015908)) (node (lf 32437673631771) (lf 12175328519692063703106) (lf 3391829) (lf 32437673631771)) (node (lf 55528357437477) (lf 68725718605909) (lf 10201194520) (lf 55528357437477)) (node (lf 11745452199) (lf 68726792478821) (lf 12482936890) (lf 11745452199))) (node (node (lf 9961593105864873607174) (lf 68723839311901) (lf 3326211) (lf 9961593105864873607174)) (node (lf 8117414157133615890572) (lf 14832771277) (lf 3408231) (lf 8117414157133615890572)) (node (lf 11745435815) (lf 106389051217826615441096736) (lf 123155772080156) (lf 11745435815)) (node (lf 106114751766697) (lf 1957999) (lf 12885917760) (lf 106114751766697))) (node (node (lf 46731190509587) (lf 12953575583) (lf 3522841) (lf 46731190509587)) (node (lf 53328528777241) (lf 123709085556881) (lf 3383707) (lf 53328528777241)) (node (lf 128104984289447) (lf 13134568224772871192612) (lf 123156577386536) (lf 128104984289447)) (node (lf 11363464596172608782372) (lf 132507192074417) (lf 15033172040) (lf 11363464596172608782372)))) (node (node (node (lf 11074183301) (lf 1581241) (lf 1777849) (lf 819284)) (node (lf 1253401) (lf 680003) (lf 3547567) (lf 1253401)) (node (lf 1335331) (lf 1777753) (lf 16107233392) (lf 1335331)) (node (lf 130303739125925) (lf 16175145191) (lf 589876) (lf 130303739125925))) (node (node (lf 84122371432581) (lf 1548349) (lf 8523849825) (lf 139653412798566)) (node (lf 120409073885339) (lf 1925325) (lf 3539285) (lf 120409073885339)) (node (lf 55528894275589) (lf 68725718556701) (lf 10201366552) (lf 55528894275589)) (node (lf 16040452263) (lf 62129722662989) (lf 131953878499386) (lf 16040452263))) (node (node (lf 927837191354318982) (lf 106115557187757) (lf 3514795) (lf 927837191354318982)) (node (lf 12819112095) (lf 14832738445) (lf 3482023) (lf 12819112095)) (node (lf 15503581351) (lf 1013431976714764448) (lf 10469998620) (lf 15503581351)) (node (lf 132504104607917) (lf 140203907735783) (lf 15033172035) (lf 132504104607917))) (node (node (lf 46730922074117) (lf 12819325103) (lf 3359011) (lf 46730922074117)) (node (lf 88521357631641) (lf 1008921229322190992) (lf 11274616839) (lf 88521357631641)) (node (lf 8560118009301034107016) (lf 108203214782563847118798886) (lf 11275305000) (lf 8560118009301034107016)) (node (lf 11363464596172608667668) (lf 1085498367650955440) (lf 1015880) (lf 11363464596172608667668))))) (node (node (node (node (lf 1335429) (lf 12752191654) (lf 974899) (lf 15034081376)) (node (lf 86321931657349) (lf 17114325167) (lf 3522857) (lf 86321931657349)) (node (lf 88521223381137) (lf 12544200349672429731860) (lf 12483354682) (lf 88521223381137)) (node (lf 102815948431523) (lf 130857454854310) (lf 11543412780) (lf 102815948431523))) (node (node (lf 188423) (lf 12953526441) (lf 8523833403) (lf 15033204832)) (node (lf 84628054252200188107194376) (lf 46734143692805) (lf 3162443) (lf 84628054252200188107194376)) (node (lf 93469629776035) (lf 1843417) (lf 85772107743256) (lf 93469629776035)) (node (lf 8707709976289488486564) (lf 7315742763) (lf 819252) (lf 8707709976289488486564))) (node (node (lf 9887797112474236461060) (lf 68723570860085) (lf 8389533793) (lf 9887797112474236461060)) (node (lf 85837127663781805736280084) (lf 1053962173398220994) (lf 3375461) (lf 85837127663781805736280084)) (node (lf 94569275629700) (lf 17114603743) (lf 92369446043676) (lf 94569275629700)) (node (lf 62126769446953) (lf 68726792429613) (lf 12885549120) (lf 62126769446953))) (node (node (lf 14026940553) (lf 103916332482716) (lf 3244301) (lf 14026940553)) (node (lf 14966579351) (lf 1712335) (lf 3187075) (lf 14966579351)) (node (lf 89464347826477860678582308) (lf 7181475939) (lf 105564391079976) (lf 89464347826477860678582308)) (node (lf 132504104607889) (lf 9372026984762097385646) (lf 1015875) (lf 132504104607889)))) (node (node (node (lf 1335443) (lf 1515577) (lf 811091) (lf 16107044943)) (node (lf 1237015) (lf 7121298999747529801888) (lf 3424565) (lf 1237015)) (node (lf 123705863938193) (lf 14967054535) (lf 1106004) (lf 123705863938193)) (node (lf 59926672416811) (lf 57731273498697) (lf 131952938975276) (lf 59926672416811))) (node (node (lf 1368199) (lf 94905178124558541550665754) (lf 115457101795695841518534718) (lf 139653010145376)) (node (lf 6789122479188201341064) (lf 1035941177349128326) (lf 3342667) (lf 6789122479188201341064)) (node (lf 55528894275619) (lf 14832853147) (lf 102264782405656) (lf 55528894275619)) (node (lf 8707709976289488437388) (lf 1941613) (lf 17046683700) (lf 8707709976289488437388))) (node (node (lf 95118293049477) (lf 35738221977629) (lf 3187075) (lf 95118293049477)) (node (lf 6936696433977169445004) (lf 5167947789) (lf 3506533) (lf 6936696433977169445004)) (node (lf 10847144907794593103878) (lf 17114587295) (lf 10469572636) (lf 10847144907794593103878)) (node (lf 106114751783081) (lf 132507057873069) (lf 12885721152) (lf 106114751783081))) (node (node (lf 7674638256168252833928) (lf 106115691405471) (lf 3375385) (lf 7674638256168252833928)) (node (lf 35736342749209) (lf 1712209) (lf 3441021) (lf 35736342749209)) (node (lf 92919941079177) (lf 13134568226422340206660) (lf 11274936360) (lf 92919941079177)) (node (lf 31339638579221) (lf 7584194609) (lf 647240) (lf 31339638579221)))) (node (node (node (lf 10000343173) (lf 35737953443865) (lf 8523800679) (lf 17046683727)) (node (lf 1253527) (lf 869299194036617376) (lf 3359035) (lf 1253527)) (node (lf 123708011454617) (lf 14899937430) (lf 1106020) (lf 123708011454617)) (node (lf 97318390292621) (lf 62129454227497) (lf 12885426228) (lf 97318390292621))) (node (node (lf 22541666230281) (lf 855787295844155546) (lf 17114579134) (lf 17046683748)) (node (lf 10404368998033204142098) (lf 1695949) (lf 3424597) (lf 10404368998033204142098)) (node (lf 29139809902597) (lf 68725987057749) (lf 13892780056) (lf 29139809902597)) (node (lf 12819226795) (lf 59930565189677) (lf 123157785346106) (lf 12819226795))) (node (node (lf 1302673) (lf 33538661785629) (lf 3350935) (lf 1302673)) (node (lf 2214846487) (lf 15906513101) (lf 3309933) (lf 2214846487)) (node (lf 15503532199) (lf 123710025179297) (lf 10469802012) (lf 15503532199)) (node (lf 97318390276241) (lf 69826572574823) (lf 139650862661696) (lf 97318390276241))) (node (node (lf 46732801122323) (lf 17114341567) (lf 3326235) (lf 46732801122323)) (node (lf 53328528744465) (lf 132505178579089) (lf 3408255) (lf 53328528744465)) (node (lf 6789194545579406164104) (lf 13134568226422339960868) (lf 11275108392) (lf 6789194545579406164104)) (node (lf 11363464596172608782356) (lf 1085498367919587536) (lf 819272) (lf 11363464596172608782356)))) (node (node (node (lf 13221666949) (lf 12416524441) (lf 15638143161) (lf 15435874388)) (node (lf 84628054144109948558278664) (lf 811075) (lf 3375433) (lf 84628054144109948558278664)) (node (lf 2617548835) (lf 53332287332425) (lf 1015815) (lf 2617548835)) (node (lf 130304007577765) (lf 132506789404841) (lf 647220) (lf 130304007577765))) (node (node (lf 92918464454789) (lf 35738222026805) (lf 8523849793) (lf 16107143280)) (node (lf 102815008776339) (lf 1794255) (lf 3318163) (lf 102815008776339)) (node (lf 95119098552483) (lf 123709890863261) (lf 126454038577176) (lf 95119098552483)) (node (lf 8781505959783715651750) (lf 62129722662957) (lf 12483264570) (lf 8781505959783715651750))) (node (node (lf 1140957193) (lf 106115557187741) (lf 3547567) (lf 1140957193)) (node (lf 14966595743) (lf 8707854109071898083468) (lf 3359091) (lf 14966595743)) (node (lf 8486285992611741450374) (lf 1013431976714698912) (lf 139648446742556) (lf 8486285992611741450374)) (node (lf 132503030833297) (lf 140203907735727) (lf 15033983072) (lf 132503030833297))) (node (node (lf 46732801155093) (lf 12819325087) (lf 3457315) (lf 46732801155093)) (node (lf 106113677910173) (lf 6107603027) (lf 11275395112) (lf 106113677910173)) (node (lf 32438747504683) (lf 131407277777095) (lf 139649252048936) (lf 32438747504683)) (node (lf 12819308711) (lf 1085497268139327664) (lf 17046683720) (lf 12819308711))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ea161c2c30029 0xfea1cfc39f02ae 0x40402e46458862 0x8c40d54101821e) (w 0x13b4246410f84c2 0x191e22c848e8463 0x12aa324c2c50681 0x415a845109c6)) (q (w 0x12d627684b48c97 0x1244326c4dd0999 0x1142328c3710c9f 0xffa228c00108a6) (w 0x13d4269445380ce 0x7da329c4c709a7 0x117425d465583d2 0x195e19384208977))) (q (q (w 0x7dc32cc64709dd 0x108232dc1e90856 0x46402e465d8652 0x43402e465f820a) (w 0x198e09d81f48cc3 0x4c40fa466584b2 0x15422b846c8ccf 0x11b602581ae88af)) (q (w 0x1052334c0b90469 0x12ec24944df89be 0x19b613b84368cd7 0x123624684ed08e1) (w 0x13ca24ac45f0929 0x19be26384f389ea 0x10da338c0970631 0x13a4254467381ce)))) (q (q (q (w 0x11ae02a82b508d6 0x132a254c0e50181 0x180c02e44cb89ca 0x176c00a46758a1e) (w 0x160c0f1858e8bb7 0x7540ec85d28cef 0x139424446778cee 0xcf42154679891e)) (q (w 0x9c411a467b84b6 0x132627684c88cfb 0x1242276c1cf00b9 0x5540bd467f88b6) (w 0x5441024681839e 0x554139820c8d07 0x133426e84b88d0b 0x9be137805c8d0f))) (q (q (w 0x10d2344c64f06e5 0x1374278468b84ee 0x1a360ec817c89e3 0x1642347c66b03f5) (w 0x150a126c24d04a2 0x19ac184469184a2 0x1a560aa805c8d27 0x5f234bc26b0411)) (q (w 0x17234cc17b0246 0xa3a34dc27904f6 0xa04104469d84ea 0x1a860e4805c8d3f) (w 0x8e2137c26d04dd 0x4fc0bb46a3830e 0x1a9e1a384368d4b 0xa0e141828500b9))))) (q (q (q (q (w 0x8ca142c45d08f1 0x8d222ec18504fa 0x17423cc0b904fe 0x75435246a988ba) (w 0x12de27284b68d4b 0x42c2e644e589de 0x193c0fa46ab8212 0x1abe02586a88d5b)) (q (w 0xc22358c4270459 0x1fc19181f70826 0x1ad61b283708d67 0x113e22784a70569) (w 0x6ce03481b300b9 0x129e0f381d300b9 0x17235bc1570711 0x1a402e41d183a2))) (q (q (w 0x89414b406981be 0x51a35cc11303c2 0x8d20a1c143000e 0x1fc0fe414784d6) (w 0xa5c1a584a68d77 0xa6413d86608d7b 0x82a330c2630522 0x7a433346bf812e)) (q (w 0x10241b846c18486 0x116c27784cd0856 0x1166247849108b2 0x6ba239c4c508e5) (w 0x4cc0b6448f80a2 0x1b0e0a882068267 0xc22054c0a902ed 0xe405346c580fe)))) (q (q (q (w 0x1b1a364c3230d8f 0xa9418646c781ea 0x1b36193862e8d97 0xc22365c31f0d95) (w 0x1b2a367c373081e 0x1b4e04186d18672 0x1b5619080f90141 0x1b5e152839506ed)) (q (w 0xad236cc36506dd 0x1ec36344ab8956 0x116e22d84848d8f 0x29a36dc64f03f5) (w 0x84c2eb46dd891a 0x117e22f84748dbf 0x17223ac4f10999 0xc1a266c1db0396))) (q (q (w 0x1212272c42b09ca 0x13c635d84858cfe 0x7e433fc413060d 0x1b6615286d88dc3) (w 0x82a371c21303f9 0x91c32a46e58292 0x1b9e20583068cab 0xdba374c337060d)) (q (w 0x11d41b846eb8d0e 0x1bb620684110856 0x1bbe0f4823f03ed 0x1bc6053848d03ed) (w 0x175a257c4af0569 0x19ac18346f384a2 0xc9c18b46f583ee 0x1a1610c8684862f)))))) (q (q (q (q (q (w 0x7ea37bc3dd0709 0x49a37cc1e9048e 0x54e09f8153030e 0x1bee09f81870349) (w 0xc2237ec3ab0315 0x1bd20f7c41303de 0x18ca37fc407080a 0x172380c3c70786)) (q (w 0x97c11a470383c2 0xbb417383fc8e0b 0x192615e86488e0f 0x1c26143828900b9) (w 0x149a385c1e109d9 0xd1c18a470d8106 0x4ec09885768e1f 0x1bb422c81f48e23))) (q (q (w 0x9d4139805c8e27 0x1c5e0aa82068e2b 0x82410380950d29 0xf6c1e783fa8d2b) (w 0x1c6e13882948e33 0x4e42c5471d84ba 0xadc15f83408e3f 0x11a4273847a8683)) (q (w 0x19a4253405580aa 0x97c38d827104be 0x11ee09c863288d3 0x139e29481390a79) (w 0x984334c1890465 0xb401782048e37 0x6aa390c05d040b 0x7da16ec2db05ba)))) (q (q (q (w 0x55432f467f8cfe 0x26c1044723840e 0x1c9e0c382328e4b 0x7360ef81cd00b9) (w 0x82226fc4f509bd 0x10441b847298132 0x125e27a84968e57 0x5da352c0430d49)) (q (w 0xd1c1ae472d807e 0x1cbe13b829686bb 0x1bf2398c36506f9 0xa8c15741b98372) (w 0xabe17683e88547 0xf8a1f3c2ed07cd 0xa8415643e385da 0xab617583508543))) (q (q (w 0x57a1a8c2ed07c9 0xb9c17d415f805e 0xbf617382fc85f7 0x1a2022c02b0089) (w 0xbb40d9406985d6 0xee012803a8367 0xbca1ecc2e507b1 0xa40a742f385c2)) (q (w 0x53e10c86808053 0x1a921f2c26b0e09 0x98435743e9844a 0x1a9618f86c68d03) (w 0x234ac21f0d29 0x11fc090400188aa 0x48623e812088ab 0x105215ac4ad0569))))) (q (q (q (q (w 0x13d4090441589c2 0x11f626e84a28243 0x129222ac4dd08a9 0x1274243447f898a) (w 0x11962748464890f 0xad2240c4e30901 0x126423b42b5897e 0x624c800088ef)) (q (w 0x5215cc2b90029 0x17b400a44998ad6 0x128e2a68014893b 0x52252c5e30029) (w 0x170c00a44ad8b36 0x13162f48014897f 0xb1a00ac5df0029 0x2416340118022))) (q (q (w 0x4e00982c68013 0x1262151c2e90545 0x149424e42c789fe 0x127627d84a28933) (w 0x176a251c5190949 0x141425644a58a1e 0x12fe28484be895b 0x52262c5210989)) (q (w 0x98435440158a26 0x4c004814489bb 0x13860d581a5079e 0x138e2a381390aad) (w 0x9bc02e80b9046d 0x15dc1dd857a89d3 0x72c0ed84e889eb 0xfc03744fb84ba)))) (q (q (q (w 0x1426140823289ff 0x9fe05c827f046d 0x8ea1f2c0bd07c9 0x724390454d8502) (w 0x984236456b83ae 0x170e09a816c8b37 0x1272153c2a70619 0x7da24ec0130022)) (q (w 0x2425645db80fe 0xd722efc0130022 0xe6c0b6435d864e 0x3dc05345e38072) (w 0xa9436740f7806e 0xa941b945e98732 0x1ec19c83068bdb 0x23c05146a98642))) (q (q (w 0x1b1e09a83708d5f 0x1b2a2efc5a10bbd 0xdca37ec471096a 0x1bf435247058c9a) (w 0x12c2352c07b0672 0xdc2179c2f3089e 0x28a258c3650722 0x1c7a012c027004a)) (q (w 0x2424e40278262 0x1aec24686c8893b 0x17a619185e8891b 0x1332364c3130415) (w 0x87414c829304ea 0x7e420986c48dfb 0x134426784950976 0x1204014471f86e6))))))) (q (q (q (q (q (q (w 0x1206193862c8053 0x17a603f81390bd1 0x240098011058d 0x15407d42c78ae2) (w 0x3ee03f86ee80ab 0xa7614e829b0611 0x176a377c12d06e1 0x5241be472183d2)) (q (w 0x5a404786e48e67 0x70e0e1816c8dcb 0x4c00480110989 0x1cc18447358c2a) (w 0xdb425780010602 0x5aa000c3bd0762 0x4ca039c16d023e 0xa742354035806a))) (q (q (w 0xda43774025804a 0x4ce13b8208823f 0x135a0b5c2ff0609 0x165a14ec3cd056a) (w 0x114215ac241048e 0x81a1d8c4ab06d2 0xd9c36343bd8292 0x11ae0ed846c879b)) (q (w 0xa4a236c3210dd1 0xa4a26bc21d0e2a 0xa62374c21d04ee 0x3b406346ef83b6) (w 0x98c2c040b5816a 0x98c2aa40c78a92 0x11dc25740ed8b12 0x8b411783a7016e)))) (q (q (q (w 0xdbc2078304816f 0x11de1e386c6845f 0xf32363c21d0411 0x19b432143cd876e) (w 0xd0c22684410baa 0x16b239bc63f06aa 0x10143544739842a 0x11c426984b506fa)) (q (w 0x5241ea80a108de 0x824103868b011e 0x1754321821d04ee 0xc8403d844d0882) (w 0x1a942fe446f81ea 0x11ba354c6350c5a 0xe8431f863b06ca 0x18d4354857d0746))) (q (q (w 0x1cda237c62d0716 0xbc436584b70986 0x1ec2fe84c387d6 0x18b419c80f50642) (w 0x1ce42be46a98c6a 0x11bc354863f0746 0x1aa609c871e88df 0xc8c03d87390b5a)) (q (w 0x17f431a8365054a 0xe741d1863b0afa 0x193c35d471f8716 0xe9239cc3730e6f) (w 0x1a4c0fc473b86f2 0x4e43548411081e 0xa942d68693842a 0x1ec1c585fd0646))))) (q (q (q (q (w 0x12d435946a98c6a 0x1c3c32146b38462 0xc9c387473d87ae 0x1cfe19383148e1f) (w 0x11c2391c723052d 0x84c12780a10d66 0x1d06191807b01e6 0x9ac21784270b7d)) (q (w 0xdf40a4820704d2 0x13de20b84d509ee 0xcb4097813d0001 0xc2418686cf06de) (w 0x175427b84b50992 0x23c11085ad0e82 0x190c39f83430632 0xa94193873d0e1e))) (q (q (w 0xa8c31a832306ca 0x15f41d085fd0c76 0x11bc38f863f0d52 0x184c2f3851f00f6) (w 0x742000c38b0a42 0x2ec11a41d183ca 0xcb439384c4865b 0x1b2c343837688df)) (q (w 0x10d2262c2a50732 0x16c20ddc1bb037a 0x9042ca42b5856a 0x97c060424184a2) (w 0x178a11dc23b0466 0x122a0e3c217038e 0x1fc34944f789be 0x179e24285e28a3f)))) (q (q (q (w 0x178a349c6870609 0x78414c46a9838a 0x13b414846cf821a 0x1b3c26b871501fe) (w 0x1404644d7844e 0x4e425840898112 0x123603f848c811b 0xac41bd84d3093d)) (q (w 0x127e18983888563 0xa8a231c463008d 0x133414844b182ae 0x1ba413b80ff09db) (w 0xdb421546cf843a 0x12cc27581fb0616 0xdb620a84df092a 0x1cca20ac4f1038d))) (q (q (w 0x10ec2df44eb87aa 0x14bc191851e89e3 0x16cc15182a50ce2 0xe2c1d185650a0e) (w 0x16f2283c5b90842 0x16f2278c50709e2 0x16fc278839d0876 0x111c2de44f18842)) (q (w 0x81c2db83810a0e 0x170413b868b0d4e 0x10842df85b109e2 0x16f422485be89e3) (w 0x16f2283c50709e2 0x13c4283839d0892 0x16ca278c5bf0842 0x124425d864d0bd2)))))) (q (q (q (q (q (w 0x16e409c86bb0926 0x9041108565041e 0x14bc2df821d0b62 0x822278c4f10446) (w 0x9dc283c4370622 0x159621e85c10a5f 0x9dc21b83570d79 0x16e619385b68b67)) (q (w 0x13c42df821d0aca 0x16c422585b88acb 0x13c627885bf0aca 0x1ada2b2c2a50a3d) (w 0x1c5427645b18742 0x822276c10d01fe 0x13c42da45b981b6 0x16f61fa868a89e3))) (q (q (w 0x16fe1dd81390d69 0x81a2f4c72b03e9 0x1ad613b868b0702 0x192a278c4f10b29) (w 0xffa096c3b5025a 0x9e432f46bd85fa 0x1cae11384208e3f 0x10da399c1110531)) (q (w 0x89c34d829300d2 0x10d2034c1e1039e 0x3a61ee843301d2 0x6ca39ec3470865) (w 0x9dc14982910b72 0x43407f805c8e83 0x1d1609c83768e87 0x10d23a3c12f08a1)))) (q (q (q (w 0xec21f0c3e104f2 0x103c1b743b186ce 0x9dc14847498612 0x12762a8849c8e97) (w 0x154612d824f0ba9 0x1d3604180790a71 0x10823a7c6d30bf9 0xe840ab86b70d92)) (q (w 0x1400781448d6f 0x1d46226863e828b 0x10ec31547538896 0x1d5e31787558c5a) (w 0x159619183990ac9 0x1d6610882150a61 0x1d642b382130a51 0x1d6e1d482ae8eb3))) (q (q (w 0x1d761ff83fd037a 0xa5c3afc0df086d 0x10ca3b0c05d0d36 0x12fa3b1c2ed05d6) (w 0x17223b2c4ad0426 0x17523b3c5a10426 0x16ba3b4c5ad0426 0x84c2d546df8dbe)) (q (w 0x1c340fd476b8ba6 0xd941c683708e1b 0x1dbe1ef84348edb 0x5543a1477184f2) (w 0x1dce13b8207052e 0x172a3bac26b0521 0xbc0bd47778426 0x6fc3a1402b8056))))) (q (q (q (q (w 0x1d0c1474779851e 0x1094278477b84be 0x1c2433982088efb 0x7460f281d10ce7) (w 0x173a0f2c1570d91 0x51a364c5a70426 0x1dec0f0805d01c2 0x97c104820702aa)) (q (w 0x84c2e840e184d6 0x1ddc2d141478b52 0x91c12585808eef 0x169410985cc8497) (w 0xfc0a0817c8ef7 0x84c2ce477f83ae 0xa1c10347818b8a 0xbc105478382aa))) (q (q (w 0x343b24785805a 0x1d2a3b2c00b0006 0xa04148478780d2 0x1e2e22385428f13) (w 0x150a0f9c1f30dad 0x1c7c14c478d8892 0x1e3429880690522 0x13e4107878b0a76)) (q (w 0x112c29d471f8a6e 0x1e2e1d18421064e 0x10da339c67300b9 0x1e3e210878d8622) (w 0x14dc3c3878b0a61 0x10c418d478b89f2 0x1e4e03383fd0f23 0x150c38f878b0a81)))) (q (q (q (w 0x1e441fc471f841e 0x9943c9817d0346 0x55c13b82810546 0x19cc0e8820b0412) (w 0x13e429b87830746 0x5ec0d184528f17 0xa04101826502f2 0x19cc3c5878f04ee)) (q (w 0x14dc27c83a303a2 0x112429842658f06 0x10843c6878b84ee 0x111c387853a8f1b) (w 0x13e43c683a10546 0x83c38f82650a82 0x1e2c104478d8a86 0x83c13285410f1a))) (q (q (w 0x13c2132c71f0a86 0xc3c219471f84be 0x1e3637b83dd0f17 0x12dc26581f30e91) (w 0x10ca0f9c395054a 0xc4151874986fe 0xc9c38783470842 0x4041ae478f81da)) (q (w 0x17343b2854b0f06 0x1e463b18265041e 0x1e3c3c9c13b03f5 0x9643c94795847a) (w 0x75428080688f27 0x1e543c985018e96 0xccc19b833d0f22 0x125425d81ef061a)))))))) (q (q (q (q (q (q (q (w 0x1d8c10784d1099e 0x7be132807f0426 0x1e3c3b1820f0a01 0x111c199833d0f22) (w 0x7c409d84090856 0x13bc0f786d706de 0xeec107821303e6 0xa941328323072a)) (q (w 0x1b6435b85a883e3 0xcf418684b90c9a 0x140619182a500f6 0x13bc25b84cb045d) (w 0xccc1ae422f8856 0x97c2788425045e 0x169428085490222 0xa9411e8395041e))) (q (q (w 0xd7622383bb0646 0xd74280c4490b2d 0x14021aec1f104ca 0x14141ae878703e2) (w 0x7c63b1820f03e2 0x78439184470c35 0x10dc10480e70cea 0x143c3bb878304ee)) (q (w 0x1d8c132820f03e2 0x1c8c22385f483e3 0x824073805d03c2 0x1e043c18277086e) (w 0x99410781f10a1a 0x5c401141f18ec6 0xc4404c84210586 0xa8403180650112)))) (q (q (q (w 0x78415e82970ee6 0x39c0ab805d06a2 0x10dc3618209040e 0x1b243c182770d16) (w 0x1d8c132820f0a2e 0x157419c84c280cb 0x1c8c3b980eb0c5a 0x39c02e81e1052e)) (q (w 0x1e0c13b84370412 0x17f4311807f0646 0x7c42d685210ed2 0x994107876300ca) (w 0x6a4133406587d6 0xd2c381872e8113 0x9dc21b82eb06ae 0x4ec36d876c82e3))) (q (q (w 0x9e43a141f1877e 0x1732150c2990522 0x10d2161c4470892 0x194c1bd434b8502) (w 0xd761d1865686af 0x194132820f0ed6 0xac3b185b28987 0x83c1d181e30842)) (q (w 0x5c40ba84208a03 0x9dc3c182070e46 0x83c280851d0c22 0x163a0b8c4c300ca) (w 0x1c0409480630352 0xd9436c8373052e 0xea40f781e1071e 0xa9402e86390756))))) (q (q (q (q (w 0x1884073815706a2 0x824103868b086e 0x16ac13b83250f06 0x147430885fb0c66) (w 0x5c403282650c56 0xc443634175841e 0x10840f0c277086e 0x83c0ba83a306a3)) (q (w 0x7bc225859682eb 0x5c43bd831d06de 0x1e041c78777054a 0x10843c6814706ca) (w 0x9940ba86c90746 0x101418241ef841e 0x133c26984bb06fa 0x4a40a48373098e))) (q (q (w 0xf54033817d02f6 0x7bc1d783f907fe 0xcdc152838f06ca 0x19cc0e88777028e) (w 0x1dec18e878d0f06 0x10843b387810eca 0x5d436481710746 0x5d43b5820f04ca)) (q (w 0x18fa0a3c06504ca 0x1da2032c14700ca 0x1941d1842103c2 0x1961078265028e) (w 0xabc1fc81a307a5 0x1ac162817d0532 0x1d74156806705ee 0x82c2d882750e2a)))) (q (q (q (w 0xc4418786850d8e 0x78c01587070842 0x12c418d41478746 0x1d6c1fe41718416) (w 0xe2403383ff02eb 0x9cc38a820302f6 0x7460f1802b0e0e 0x1d740aa806b00b9)) (q (w 0x26c2d88297040e 0x51c0b8831303a2 0x78c01587070842 0xe8c21083270746) (w 0xb5c03582fc8057 0xaa0a3c3f907fa 0x14ea015c20f00ca 0x5c62a28543087a))) (q (q (w 0x1b7c3b4843d0ef5 0xc9c032802b02e2 0xae1d1820f0842 0x17b20e8c1e50b61) (w 0x1b420f2c38f06ca 0xefc3b641ef80f6 0x8542ce42658276 0x9f410342fd8ada)) (q (w 0x1c9402e427d82aa 0x1140a743138e2a 0x640bc404580b2 0x53c0aa81cf008a) (w 0x27e047809e808b 0x81a0bcc1410e59 0xa94184437d84d6 0xb7c06680c08613)))))) (q (q (q (q (q (w 0x6540ce823500de 0x1401080190336 0xe3c1b840198092 0x4424c402186ca) (w 0x1082024c6190026 0x11d421540c18746 0xe2611484208337 0x122092c12502bd)) (q (w 0x1262024c6190012 0x354068804f0176 0xc415144b184c2 0x11ae131846a8547) (w 0x1ada15ac2410569 0xe3c36c44c38442 0x5e60eb81788a03 0x112144c2890b71))) (q (q (w 0x97c27440458432 0x11be130846e89d3 0x1232286c2630d9d 0xe4c2df448d842a) (w 0x145e10c80e08a1f 0x1052276c26309d9 0x1d8c3b044158426 0x3ee10980fa8a3b)) (q (w 0x2ba2d8c2190ee5 0x15f22d9c2250086 0x88c2a145b98442 0x188c2dc85650b7f) (w 0x18d41ce84210b5a 0xf3c39a45b98bfa 0x16e4151465387a2 0x15942fe45b98632)))) (q (q (q (w 0x15f432bc6230c6a 0x108411085bf0ce7 0x98411a45bf8b5a 0x1ade2b286228ceb) (w 0x17f42dc80970a86 0x16fc31a83a30afa 0xe642e145b98b5a 0x18d42b285ac8b7f)) (q (w 0x1b2610d82088b87 0x4ae09b812b08a1 0x8d209bc2230d7d 0x6140d24451817a) (w 0x1be432c842a8d9f 0x9641e3813b084a 0x1b460f182988cb3 0x8ba36cc4b50dc1))) (q (q (w 0x108236dc3c7054a 0x1b42370c2290656 0x79c34d46d1844e 0x29237cc2990526) (w 0x13c0d740a5806e 0x1c0e19b86588e03 0x8da18dc2a30635 0x9c4119426d84da)) (q (w 0x98405e86a28e47 0x18cc1cc85fa8d47 0xe5c1cd85f68e4b 0xe342bc439b8e4a) (w 0x18e2392c5770af6 0x18ca396c391072e 0x1c9439686310726 0x6ac1e884e08727))))) (q (q (q (q (w 0x1a06006868089c3 0xfac1cd83950aed 0x15ec23d85aa8e4b 0x1bec0eb86a088f7) (w 0x52409346a1801a 0x15942fa472d82ce 0x15042b285fa8eb7 0x15942e2475d826e)) (q (w 0x4da3b2c5310ec3 0x17f42b285430246 0x15f42d686350c46 0x1a040c381ad027e) (w 0x14241f341ad84c2 0x18ec0ad812687cf 0x1cb424184c9011a 0xe5c0c381390422))) (q (q (w 0x70431a863f0b5a 0x9fc350472d8baa 0x13ec0cf872d0afa 0x61c34081ad075e) (w 0x150a0d6c261001a 0x188c2fe8565026e 0x48c37d857d0c6a 0x1a040d681a50b5a)) (q (w 0xdf20d6c18704c2 0x9fc0e646a1843a 0x6b432981ab0df7 0x61c00686a304c2) (w 0x98437d41ad8d02 0x175a37dc187001a 0x16aa396c4490876 0x142439686210eba)))) (q (q (q (w 0x6b40d584fb0df6 0x98400681870d02 0x71c09b852c8df7 0x167436b84d1090e) (w 0x172a3b3c5970b46 0x4dc22487658eca 0x1d9e1d786a10ece 0x1da60d681290df6)) (q (w 0x1dae130826b0e4d 0x1dce2b384490af5 0x14243b5872d0359 0x18823bbc18704c2) (w 0x1dcc3bb86330eba 0x56c27081ad0ed6 0x98435181870d02 0x1d9c2b1475d82a6))) (q (q (w 0x4a40a985a70b56 0x9840d5815b024e 0x13840d6875d030e 0x1a8c0c3868102a6) (w 0x4dc29e44e184c2 0x173c2fb8251082a 0x1dcc37d86330c3a 0x4a43b58153035a)) (q (w 0x7340ad8127033e 0x61c13f800d09c2 0x1da42b1419f84c2 0x54c0cf85a70b56) (w 0x13840e6815b024e 0x9840c3827f001a 0x54e22481ac824f 0x14240adc43f0c81))))))) (q (q (q (q (q (q (w 0x54c1308187035a 0x54e3518013079e 0x984393826b0ba5 0x54c3518013079e) (w 0x49c1f341538eee 0x6ac1d681cd0362 0x1c9c11c80b902a6 0x1a8c0c386810026)) (q (w 0x22a0a9c261001a 0x1d0c03780d5015a 0x3c3bc81bf09d2 0x6ac16b82dd000e) (w 0x13ec0d2812302a6 0x61c1308681001a 0x56c39685d2800f 0x9ac003408b8e5a))) (q (q (w 0xaf40d683e30116 0x9840c3850902a6 0x7341e881aa800f 0x56e225862a815b) (w 0x54c13f80ad000d 0x98400681870d02 0x1ab40464007824e 0xcec24e41278272)) (q (w 0xadc08b81090c0e 0xe1208bc2bf0582 0x8743ba4153873a 0xb0415b83d2830f) (w 0x6b613b8438833f 0x67c0ec83a30e0d 0x14da0cfc6110ae2 0x3ac08b8603091a)))) (q (q (q (w 0x10fc19985c906be 0x4e426584ef0856 0x108c17382eb011a 0x18342f885a1022f) (w 0x10f430383fd073a 0x6c611e82e705da 0x6c40dfc7630c31 0xafc32983af0342)) (q (w 0x6c621e86068343 0x107c1b04117822e 0xb9c17587330222 0x45c12d849d0362) (w 0x17240ee83fd0be2 0xb9c15b82ed087e 0x16840df82bf0582 0x54c3064117875e))) (q (q (w 0xbb432981a1022e 0x67c30882e9057e 0x182c16082b707a6 0xbac17681ac822f) (w 0x67e0a0870082a7 0xd020d0c13103f9 0xcac1b0835b0216 0xbac30185650a6e)) (q (w 0x42e17385f10c16 0x1684085844b0c0d 0xfda085c6150ae2 0xb9c176810b0746) (w 0x1862085c1170c22 0x42c2e48153087a 0xbac39f410b8c2a 0x42c08bc60705d2))))) (q (q (q (q (w 0x54e0a486a08217 0x6b610d8109051d 0x185408b84470215 0x45e1d186388217) (w 0x188a0d8c2a50d89 0x4e431a41bf80fe 0x8e62b2862083b3 0x71a13fc5b90c7d)) (q (w 0x85420381f9090a 0x18fc0ec81bf0bfa 0x10fc22284810b72 0x7662b28630838f) (w 0x17ea15bc39706e1 0x17e211cc6330472 0xafe30f86310aca 0x17d424984bb08d9))) (q (q (w 0x1fc2b281f90bfa 0x4e410a8405080e 0x116c37280a28583 0x7e4249849108e6) (w 0x82a173c215080e 0x8f40fa42e9893e 0x1d0c24182310532 0xb9c03c855302d2)) (q (w 0xb042f980390732 0x1e1410a84070272 0x10f431342e78216 0xc4c0f382e70c6a) (w 0xc9c174814902ba 0xe74210831d0f0a 0xafc11c810b043a 0x1d842e7415d882e)))) (q (q (q (w 0xba633585da857f 0x71c0ae82bf0b95 0x57421d863482bb 0xdc41dd85fc838f) (w 0x15940fc84910c9a 0x101c1cd81c70272 0x5741f582150806 0x19440fc41c780fe)) (q (w 0x101c09c83970776 0x10ec31142bf8806 0x1baa0aec15d038e 0x13d40e3c1b1054a) (w 0x15f42bb83230e4a 0x101420185730ada 0x1b40bd42eb87d6 0x130c175406d80ce))) (q (q (w 0x10f42be42eb82ba 0x17d2176c15d0aea 0x176a1a0c3210646 0x159c25e8251092a) (w 0x15dc107821d0362 0x15b42dc84210646 0x101c2bd8573073a 0x130c175815d080a)) (q (w 0xd6e08b842085d7 0xd7e20b843f0ba1 0x17e41c58323038d 0x18ec1dd835f0e56) (w 0x18c411080c10c72 0x100c17585790c3e 0x5760ae8417080a 0x574176822103a1)))))) (q (q (q (q (q (w 0x18ea0e3c15d064e 0xc9c31481d1887a 0x5760ae8417038e 0x1b520e3c66b0361) (w 0x176a175c07f0426 0x190a0e3c323038e 0x9442a542ed8de6 0x17f21afc5510aba)) (q (w 0x8fc2ea43618b86 0x35211fc4f1056a 0x1440d282dd003a 0xafe03f82be85bb) (w 0x33c06a832f0185 0xcbe12c86428187 0x42c08043ad8b26 0x176085805c8203))) (q (q (w 0x1372137c10b04dd 0x42c33043d38216 0xf9e085865e87c7 0x7321fbc10b094d) (w 0x42c34a41cd8216 0x1056085846887fb 0xa0a20fc10b0d35 0x42c38442838216)) (q (w 0x11a608587148873 0x13ea009c10b0025 0x42c2b544838216 0x127608584cc891b) (w 0x22008c10b0021 0x42c37e40098216 0x129e0858742893f 0x1a2266c10b0a19)))) (q (q (q (w 0x42c27640698216 0x138608585b089bb 0xc4a26bc10b09ad 0x42c28b43138216) (w 0x13b608586f889d3 0x1c2a150c10b0541 0x42c05644fb8216 0x1e0858006815b)) (q (w 0x1582070c10b01c1 0xc5a013c711004e 0x42e1a386a70402 0x14361cc83910bf1) (w 0x14342b6838f0af1 0x145e10e85cc8a1b 0x6c229bc2c10c4d 0xa423341b18646))) (q (q (w 0x119e224862a8053 0xa04237877f07a5 0xd7e290835f047e 0xba430d81b10c4d) (w 0xba620284070c36 0x15fc31b85650c49 0x140434381b08aa3 0x18f431b86250ad7)) (q (w 0x127e26e849e8ae3 0x190c1d6825b0abe 0x149611e85250bae 0x174c2d0c4470ba9) (w 0x1fc19b86fe8b63 0x161a2e1c5d50b96 0x111c31145c984c6 0xafc2e745f18c42))))) (q (q (q (q (w 0x18d215fc5d50b96 0x15442ff46038d6e 0x10d2303c15d0aa3 0x174a305c38703fe) (w 0x14dc30d42bf857e 0x119c31645378aea 0xafc2b3460d8ea6 0x18463a98536857f)) (q (w 0x182c08583dd057e 0x87420d815d0aa2 0x1c3c1a387488217 0x106e15f86070c1a) (w 0x106c21083270c21 0x108215fc10b057e 0xe741ee86f70f16 0xafe0858607057e))) (q (q (w 0x42c20dc6b50841 0x181c29782bf0c0e 0xd42085c10b057e 0x8543ac857f0d6a) (w 0x57404e810b041e 0x188c0e385fc8217 0x71e20284070c6a 0x190215fc2e90be9)) (q (w 0xba632185d70892 0x19436f460b82ba 0x1a4006818a8c1b 0xa4421a83ab03aa) (w 0x91c27882710e46 0x42a034c227047a 0xa8c18a410b8986 0xc62308c327068e)))) (q (q (q (w 0xafa018c02d0062 0x173a30ac2510896 0x18542b385cb0582 0x181c151870f0ce6) (w 0x88406042c18216 0x182e160860b0c0f 0xbaa1afc35f0499 0x18b404784bd08be)) (q (w 0x17f438783190362 0x101431a85d50c46 0xbae305810b0546 0x173411080c10b61) (w 0x1c3c17582c10c2a 0xbae08582a30c16 0x190c2ea835f038d 0x106420e82c102ba))) (q (q (w 0x112c36641c785d6 0x71c175815d0bae 0xd7e19386148583 0xa042e682b50b85) (w 0xb041af85070e1e 0xbac18e841d038e 0x1d620e3c10b0546 0x57404e81c70c1a)) (q (w 0x125429285da838f 0x8742ff81b1097a 0x101420386370c4a 0xad60e3828b02ba) (w 0x16f40a481bb05cd 0xc942108207074a 0x18742f9821d04ee 0xb060e3810b0ae6))))))))) (q (q (q (q (q (q (q (q (w 0x7e427184cd004d 0x1bd425e825b092a 0x1fc190833708da 0x71c20284070582) (w 0x7840188673056a 0x1c3c0e382b50a6e 0x9e15a810b0546 0x78600084e10ab9)) (q (w 0x8f403482790521 0xc840f083370dea 0x101420385f100fe 0xe8c0e38227056a) (w 0x1e0c03441e1804e 0x89c15a862d057e 0x782034c1c7004e 0xc421080e709f6))) (q (q (w 0x9c1138319062a 0x1a408582a3038e 0x9c11382b50a5e 0xad4151870f038e) (w 0x1340d440278216 0xf6c1fa8561058e 0x13941d784f5078e 0xc8419b83130246)) (q (w 0x6ec0af8125047a 0x81c3a08575069a 0x1fc21086a7086e 0x1e1429782770d16) (w 0x15fc2b9857d0aee 0x83c0e384050802 0x5740858027042a 0x17fc1dd85708063)))) (q (q (q (w 0x19432086430c6e 0x42c01380310056 0x9e0ae809d080a 0x128a018c3dd0e79) (w 0x1a600880130012 0x4400480130029 0x4e0aa805c8023 0xdd2008c0bd0021)) (q (w 0xbc1be40e78c9e 0x91c2da410b89d2 0x105c29f415d8c46 0xa8c18c41a98a8a) (w 0x71e19481bb812e 0x1a4429841a98352 0x7e6224854083c3 0x14ec2a284450a61))) (q (q (w 0xad6013822304f3 0xc6213cc02704f1 0x25c09b84210706 0xad413c81c70652) (w 0x1244152870484f3 0x139c1cc81f50a72 0x14a40f085330a7a 0x100c203820f0446)) (q (w 0xe7421041e1804e 0x14c421f8542856b 0x19c215fc0270a8a 0x6ec160c1370706) (w 0xcac210832b058f 0x78613c81e1057e 0x9e620183990bd9 0x9c29d84450a89))))) (q (q (q (q (w 0xb9e1d082a2857f 0xc6409b81570545 0xd7e19482eb812e 0x7e42a142bf857e) (w 0x9c19380c103f3 0x4da1c1c2bf0442 0xcac17543a582ae 0x174215fc2bf0706)) (q (w 0x14c42eb8417074a 0x7860f08027057e 0x1014152831f0609 0x7e601381f8857f) (w 0x9c29d844b0a85 0xbac111865c85d7 0xe9619482c08707 0xe740fc8329058d))) (q (q (w 0x111c2e942c78706 0xca42ea8421073a 0xb1c29885cd0446 0xca433842c7804e) (w 0xbae0e382ea8707 0xb1c17581c70a61 0xf7421941c7804e 0xe0c3a48420858f)) (q (w 0xbae19383470446 0xb1c17581f90a61 0x71c3088347004e 0x10e41fe41c783c2) (w 0x41c02e41e18f0a 0xb1e115865c83f3 0xbae219830f0709 0x150a187c0970d2d)))) (q (q (q (w 0x9c2a285410876 0x874210839d0582 0x14a427382788583 0xc9c194817084f3) (w 0x106a0b8c0270582 0x111c2a042c1843a 0xc9c175853b07ba 0x87435a84210a86)) (q (w 0xaca1c1c171004e 0xb040b8438585de 0x9e20b8c3830652 0x150425c83a30c9a) (w 0x14f42998447057e 0x14e42108543066e 0x14ec2978027043a 0x9c0b8821d0352))) (q (q (w 0x5c40d482770d4e 0x25c3644279804e 0x5c40d482bf84ee 0x9e0e38279004e) (w 0x5c6089810300b9 0x6a621b834f00b9 0x71e120823f0b59 0x8fe2b182510af9)) (q (w 0x9342d682530b01 0x30c07180ce849b 0x38e0da81248187 0x49611884b50cfd) (w 0xd94152869306e5 0x814009820c836b 0x7e607e81f88027 0x41e0218107015d)))))) (q (q (q (q (q (w 0x41c05780fd00b9 0x52129c041010e 0x128a13cc087010a 0x75c02e42c1810a) (w 0x72609f81770392 0xe0e1b2839108ed 0xf6e222843d0ba9 0xf6c316843f0b99)) (q (w 0xfd61d1868c87b7 0x175c1fec44b0c85 0x13c21edc3db0c5e 0xc0437a4401884e) (w 0xb441bb407780ee 0x7ac03b42cb8596 0x7ae11886d880ef 0x166a118c75b0ae9))) (q (q (w 0x189a0efc3d303be 0xdd42f042d18276 0x8a14dc29f0536 0xa2c1ed42d985b2) (w 0x110c31f4403885a 0x114439a4405887e 0x13c05d84ac880f 0x34600380d501a2)) (q (w 0x16e220bc2230841 0x10fc20dc3530902 0xd72201c403080a 0xa2c0e3435d8442) (w 0x3cc03d80a0838f 0xb404d805c81e7 0x109e0218176880b 0xc3a216c1130b65)))) (q (q (q (w 0x87c0f0430f8436 0x72600681c883c3 0x12c2129c00304a5 0xa7c1d8443f800e) (w 0x34613080d0853f 0x621b6c02706d9 0xe3c0da401980ae 0x6615d801880af)) (q (w 0x6d610b82130ac5 0x6ea109c3c506dd 0x7a427841bb856a 0xf2c1dc84ae842f) (w 0xaee36e81fc856b 0x15942d243b180f2 0x1b8a1dcc6270c36 0x10441ba43cb8272))) (q (q (w 0x5ae19a816a86eb 0x1952127c24f0b59 0x93a221c1e909ee 0x4b41b7424f84aa) (w 0x4b60b5829f06e6 0x1a9a0b5c3310951 0x664037429f84d2 0x34400f801705be)) (q (w 0x177c256833f05ea 0x12c19684510202 0x11741e98669000e 0x90412685090a92) (w 0x7e282823d04aa 0x123a068c0650369 0x884246814105b2 0x108201fc04b007e))))) (q (q (q (q (w 0xe8c11081018a0e 0x9061dc85f4836b 0x9a40ad81b50aea 0x13fa0adc29f0896) (w 0x884246819f05ae 0x11240ad404d809a 0x34604e80d082b7 0xc9c20186070aa1)) (q (w 0x18bc145808b033f 0x100c0ad85af0896 0x956353862c82b7 0x59a14fc15b0b59) (w 0xc1a0b3c397026a 0x6424742d985fe 0x114432981cd05ee 0x2e4119818500ba))) (q (q (w 0x6d433942df846a 0xa7c13482550ea6 0x32401f425582b6 0x954321403f809a) (w 0x1bd2026c40302b6 0x3bc05b415b83d2 0x3be1408206816f 0x110a12ac44b08cd)) (q (w 0x4ec36b429f884a 0x8c6118862685eb 0xc1e280864f01f5 0x189a018c0310c21) (w 0x7fc21043318896 0xf741c382eb086a 0xc1c2fa41ff873a 0xbae0da828109e2)))) (q (q (q (w 0x15d4046864f0795 0xfe2175c07f05d6 0x8c41d181b50862 0xebc1e38589039a) (w 0x1694289862905d6 0x7fc198834f0896 0x3cc05b80a0839b 0x125c2398341009a)) (q (w 0x122c24982ff0602 0x10a407d81e9053e 0xa0417584f1078a 0x1fc1b2831b011e) (w 0x17743028629004e 0x73421b844b0b4a 0xc6018833103fe 0xa8c1bf82010841))) (q (q (w 0x1c3c19383170866 0xc412a83470d4e 0x5f409487388063 0xa3405381c10066) (w 0xd941c7849b08e2 0xa9431d857d0d66 0x3e42fe878d0c06 0x18d418e841d0832)) (q (w 0x16b413f807f0c5a 0xfac018804d0836 0x174141876e809b 0x130c301857c8143) (w 0xc42d686110bfa 0x29c3a8862c814f 0xc6068804d0062 0xc4201819f0b5d))))))) (q (q (q (q (q (q (w 0x18bc20183fc809b 0xba40188403009a 0xc620180310516 0xbdc1e8801903bd) (w 0x114419685df095a 0xa0428483d30e36 0x9442828549000e 0x71c127824d047a)) (q (w 0xb7c203404d8062 0x1574140871b08de 0x934127804d0a42 0x136018823d038e) (w 0xa0400f844d0b49 0x71c02682510b56 0x8d401f8734803f 0x11e4228871b08de))) (q (q (w 0x8f4290828107a6 0x9340e3824f0aba 0x7e00f8030807f 0xfe00f803f0061) (w 0x16b401f8657047d 0xbb200fc031003e 0x7c01885af0516 0x4f43a3401f8806)) (q (w 0xfe09d80208063 0x112c30d404d878e 0x1842053c01f06ba 0x113430d40b78986) (w 0x29c00f8621016e 0x15cc053c01f0c46 0x7c2d140b7803e 0x261e7800881a3)))) (q (q (q (w 0x33a079c13902d9 0x50c00e801b04c6 0x4540b883da8037 0x3ee0a881c881f3) (w 0x59a08ac39908ed 0x7c2a24143838a 0x9b20b3c4030c4a 0x5b613084a7030a)) (q (w 0x67e0c484830355 0x7a409d824303e9 0x2c619480b0838f 0x6ee11183290375) (w 0x14c20e4c68903f5 0x2320e6c5650376 0x9c1b2839106ae 0x10dc072823483bf))) (q (q (w 0xffa050c2830142 0x109436d40e5870a 0x1f603e82a683ff 0x4a409d867702f9) (w 0x159c0e685968403 0x17142e985cf0b96 0x19dc01980e4839b 0xdcc1d783c70402)) (q (w 0x19341c783650a02 0x1e3425c85d108fa 0xa9419b83db0d96 0x173c2ea859700fe) (w 0x17142e585310b9a 0x108418e8329064e 0x3962e981cd0746 0x88c3b241cd8442))))) (q (q (q (q (w 0x173c0e6856701ca 0x3d41aa40e58b2e 0x88c04b869e839b 0x64c1678376847f) (w 0xf1c2e4424d8792 0x9461d182c6849f 0x4540cdc3c70335 0x2541fb8296822b)) (q (w 0x81421086c70156 0x6ec31040ab8452 0xa44089826e840b 0x66c1c141138532) (w 0x24e04983188337 0x7140fd86790325 0xe541b7426d8262 0x2dc31e42838776))) (q (q (w 0x5b4069428d8806 0xd3421b429f84c2 0x1a61e783d100d2 0x87c048810703c1) (w 0x54421381e0854f 0x74c14842cf843e 0x29607880a485bf 0x16602c805b0235)) (q (w 0x14fa01ac1c50069 0xec2078c01f0376 0x187a175c3250072 0x32c0d540f181e2) (w 0x6ae253816d030a 0x6b612f826b0359 0x146402184690155 0x174217bc0f10ba2)))) (q (q (q (w 0xb02183c0f10156 0x11a4101842d04a6 0x53c34c817b060e 0x8640f1851905ee) (w 0xfac08b80f10ba2 0xfac08b80aa829f 0x187a055c0f10ba2 0x7ec24984bb0da6)) (q (w 0x5ec10180af00e2 0x78c31883eb0402 0x9dc13980f90432 0x7a428c84690086) (w 0x2ac13585bb048a 0x15642d480f10ba2 0x17e41f58117029e 0x129c08b80448157))) (q (q (w 0xfac08b40458a32 0x3e613b81b4815f 0x1ac1ff83a9055e 0x51c1f5804500b2) (w 0x1af2035c5d103c6 0xa2415782bd0752 0x2bc0a3806b00ba 0xd4c28c804500b2)) (q (w 0x174410c81e307d6 0xc6a022c0ab01e2 0xabc10182c5055a 0x78c1ff83f900da) (w 0x9cc28c84690432 0x1c0a02cc5d104ea 0x163430f863b00fe 0x14fc033817d0346)))))) (q (q (q (q (q (w 0x9ac2dd851908d2 0xa5c14c80590b52 0x8640f180450e5e 0x3c431880ab0ba2) (w 0xd4c02c817506a6 0x11414b82730e5e 0x3c42e8821903c6 0x6a2022c3eb022e)) (q (w 0x1a40d74059883e 0x5ac00781450316 0x10d421b80630756 0x28439182350ee2) (w 0x174413882950a32 0x18f2033c04501e2 0x18f2033c06703a2 0x19c0f381d10142))) (q (q (w 0x19e07885d10a32 0x11640fd80830c3d 0x15e409c850d0dda 0xf1c19d85a9008a) (w 0x97431d858d0c62 0x17442ac8067047a 0x79c137406781e2 0xb7a034c2930532)) (q (w 0x1a408684a704de 0x19c10e806b84be 0x19e28c80f10ba2 0x1b6c31e84cd0b19) (w 0x17e4286831f087a 0x18c407885d10a32 0x10942d48247008a 0x187c19b80670b76)))) (q (q (q (w 0x1a3c369406d8c76 0x4e42fc861f0106 0x7a431880450af2 0x16a40368559048a) (w 0x7d2022c0670b76 0x18ea033c1e9048e 0x1160228639088e 0x9ba036c21d093d)) (q (w 0x28614c829303b6 0x782055c0c902d9 0x121403340af8086 0x12ac325812b00e6) (w 0x326135823280e7 0x18ea078c31f045d 0x19431c863d0876 0x16a410a85790056))) (q (q (w 0x76429f410d8a7e 0x45e30f85f90b52 0x91c2ac80e10b75 0x4ae2d4851904b6) (w 0x1fc18682a50c61 0xd6a0a2c3230b52 0x6c42078283064e 0x12ec3268631054a)) (q (w 0x16a439084930922 0x4ac02286290bf2 0x43414685d1044e 0x18ec08b85790a7e) (w 0x3842dd861f028f 0xa342e882270a32 0x38608b85790a7e 0xeec09d8677052d))))) (q (q (q (q (w 0x9ac13e863107ce 0x176c35d840d0856 0x12f425b849509de 0x51c19e85bb028a) (w 0x4ac07085590c3e 0xa342e882270bf2 0x146431d81170af2 0x14fc02286290b52)) (q (w 0x5ac11a40e1821a 0x6e4119400f801e 0x3e21a8437001e 0xf1c22c86ed0ccd) (w 0x3860dd80e0821b 0x18ec21d86110c79 0x38431c80450c52 0xb410e820a808b))) (q (q (w 0x4dc27c402d805e 0x129401684bf003e 0xbc00680030016 0x2e19a82d88007) (w 0x36331864f04c9 0x112016c2710869 0xe7c022402f873a 0x45e1bc82a281c3)) (q (w 0x112095c379055d 0xde40af413787ba 0x51e1d08044828b 0x1120a7c1570089) (w 0x3a402241578702 0x57e261804481d3 0x1120bac78d0089 0xde41c9417b87c2)))) (q (q (q (w 0x38e1bc80e282fb 0x1392022c3a50089 0x10aa0c5c40d0826 0x191c25d84ef0dce) (w 0x96c0c581fb0926 0x1720d1c33d0106 0x6bc08781850032 0x2e4066849d05ba)) (q (w 0x98416a82db009e 0x95c0d040198006 0x176001805c819b 0xf4a087c00304dd) (w 0xc1f141a18006 0x6d600183f68353 0x10520d9c0030365 0xc20f41b98006))) (q (q (w 0x766001843883a3 0xae20fac00308d1 0xc24142338006 0x9be001849c84c3) (w 0x133213ec003094d 0xc26e42898006 0xa8e00184e0851b 0x1472156c00309ad)) (q (w 0xc18942af8006 0xaf600184ec8573 0x13ea150c0030541 0xc05642c18006) (w 0x5c60018170815b 0x7e2089c0030225 0xc0b641f98006 0x67e001819e82db)))))))) (q (q (q (q (q (q (q (w 0x6aa14fc003053d 0xc02c41ab8006 0x1a6001806880b3 0x1b2035c00300d5) (w 0xc050406d8006 0xe00180aa8143 0x284089810304dd 0x100c05b86408157)) (q (w 0x89c11585d30a82 0xa0c2fa40b782c2 0x85403285748207 0x178c2fa41138a76) (w 0x91612281fa858b 0x8d216ac1f5052d 0xcc3574235821e 0x3860a780e10416))) (q (q (w 0x82e20180a70c5d 0x7ea16fc33d0db5 0x45c33842f788b2 0x65c05c829e860f) (w 0xb120cbc26104de 0xcf437a42c5838a 0x9f40dc43138106 0x186c39b80208373)) (q (w 0x9042ba802b02be 0xb4429d82590bea 0x863168627078e 0x57c08982c50ae9) (w 0x116c3268757007e 0x18b41e1853b0922 0xfe31585f50276 0x186a089c1130ead)))) (q (q (q (w 0x4ec01f81130d76 0x96429d80210c4e 0xb0a010c62d0b12 0xfac3168757057e) (w 0x8fc2db403f8042 0x8fe0dd862a8227 0x3a010c021007e 0x1692007c7710372)) (q (w 0x2bc1fa40218042 0x94429d403f8456 0xeec31340af8416 0x18b405782548373) (w 0x21c02780c2815f 0x98c1564087800a 0x30e01080af0b9a 0x97410c81d50ee9))) (q (q (w 0x82e05785cd0042 0xa94186866b0ca9 0x18b430d833d0106 0x82c2db80c30aaa) (w 0x9062fa86270b4a 0xa94081864f0ca9 0x186c1b2862b0106 0xc7421081470746)) (q (w 0x169431385f50482 0x155410585b7044e 0x18b405785cd0186 0xa0c23a867a815f) (w 0x18ac15283650776 0x51c1d185f50c4e 0x2bc107862d0842 0xc2c34382828187))))) (q (q (q (q (w 0xe8c2fa862b054a 0x30c21084090816 0xcf4057820f0c4e 0x186c18e80830c5a) (w 0x1943ab40c38b4a 0xa0a032c0af0056 0x8bc25c84090c9a 0x17d41528395061a)) (q (w 0xcf412d80c30776 0x30e2d280830c5a 0x5c40aa80a90d09 0x186c061823e8153) (w 0xf6a061c0650c4e 0x840eb81d503c2 0xb3c13a83da8207 0x4fe04a813f0d06))) (q (q (w 0xa9c1ed80ed0d39 0x94c09f801504f2 0x63402d80fd012a 0x155401080af041e) (w 0xf6a02dc1030186 0xa9c02e801304e6 0x4e0488085020e 0x7d400a815107d1)) (q (w 0x4240d6828f010e 0x4c081818d01da 0x30c2aa802100b6 0x5e2042c0af041e) (w 0x3ec00a82530406 0x4c14381d90086 0xf6c057820f00b6 0x30c2aa8021010a)))) (q (q (q (w 0x13fc16982fa810f 0x5dc0aa81f900ba 0x1040278023007e 0x1b0c00a82790282) (w 0x4c04283db010e 0x84057820f00b6 0x19408180c30aaa 0x25413a86c88027)) (q (w 0x85429d802104de 0x15d42d282110b9a 0x1cbc3ab40238026 0x8442e6820f0046) (w 0x8e00985750b4a 0xe5c01fc6ed05ed 0x20c31381390776 0x155412d862b067a))) (q (q (w 0x14ec10880230d56 0x16940098575042a 0x14ec0dd861b0c5a 0x4c2ba85a5042a) (w 0x186c00982308047 0x1062d281bb0a76 0x84067819f0021 0x8a40e882928023)) (q (w 0x6342e686ab01da 0x1bba02dc5550042 0x1aac02d80ed0452 0x1554010818d0b9a) (w 0x13bc0dc842a80b7 0xcf404186550c8e 0x109430d802300b6 0x18ac12a85a5048e)))))) (q (q (q (q (q (w 0x1ca02dc62d0082 0xe403e82d900ee 0xfbc1f685f50682 0xcf433d83c10766) (w 0x15d430285dd0a22 0x10431584250026 0x13bc24984bb00fe 0x16c29d87210c8e)) (q (w 0x169431682470046 0xa242aa405b8c36 0x18ac161802100b6 0x1043ab862d0082) (w 0x196020875480b7 0x42039c19504c1 0x6ac06a801b0032 0x1cc027825d0026))) (q (q (w 0x1422008c021003a 0xcb400a8011033a 0x8412e82710e4e 0x16c2db80650c5e) (w 0x9f413786ce8023 0x69200cc25d01fe 0x1c7200dc25d04c2 0x4400d80190332)) (q (w 0x1c9c1968015009e 0x194317825d04e2 0x6602d85b70042 0x4400c846b0341) (w 0x4602d85b70042 0x76c03280590c5d 0x16c2db8021030a 0xe40c586f08033)))) (q (q (q (w 0x6bc1d785f50682 0x97401180130aea 0x8402d85b7067a 0x20c316825b0032) (w 0x6e00885550c36 0x189c1dd839708b1 0x18c00d81290d76 0x5c429d875f0236)) (q (w 0x4c2ba871d01d6 0x9c4020862b0046 0x186c19e80650c5e 0x16c2db8021030a) (w 0x15542d2825b0032 0x10da009c62d0022 0x14009823702d6 0x18bc138802104ba))) (q (q (w 0x4402d85b700ca 0xa2c28b8290800b 0x5433e80bf04de 0x9741388727000a) (w 0x16c2db80650c5e 0x16c08940058042 0x7c29d80650c5e 0x1600285cd0c36)) (q (w 0x2aa008c1890191 0x2f433a401384ba 0xb8c172837a802b 0xe3c15282b08033) (w 0xb9417182e106ca 0x180430485ef0646 0x183a00dc535004e 0xb8c0ef83bb0376))))) (q (q (q (q (w 0x1824309801b05ca 0x84128856e8043 0x1404300401b8036 0x6426a84c90bde) (w 0x6c30783bb071a 0x1824309802706ca 0x5d421e86168033 0x108400c84470c1e)) (q (w 0x8619380048037 0x640a384210036 0x81a00dc6130442 0x1b84011c68b02ae) (w 0x111c002404184ee 0x171c21d86170082 0x10611180190892 0x183c02dc02f0cb9))) (q (q (w 0x184c11180190082 0x17bc2b286008033 0x15bc30480190a6a 0x44400240198036) (w 0x10619580048037 0x12032c33f0009 0xd240024077868e 0x2161ac800480fb)) (q (w 0x12043c2f90009 0x4140024091868a 0x2be08c80048157 0x1cba002c3630009) (w 0xefc17a40bf843a 0x3e138800e8187 0xc4a054c2250151 0x85417540c984b6)))) (q (q (q (w 0x356098810c819f 0x167a076c0770865 0x7c2c140198032 0x9d413740fb8a56) (w 0xa3407ec2930532 0x4c42f380cc81ff 0x7d2066c215038a 0x48c0a24103815e)) (q (w 0x41e00c84aa820b 0x113a086c01908ad 0x6401241118032 0x44e00c829c804b) (w 0x192a02ac01900a9 0x6415a41198032 0x48e00c812c8237 0xfea00cc01905e5))) (q (q (w 0x88c298412b8256 0x4fe2f185fe825b 0x43a066c0790199 0x9740508291015e) (w 0x5060db805c8143 0x51601582150ae5 0x19b20a8c4250cb5 0x33c29c417780ee)) (q (w 0x4e405f80eb02e2 0x6a42a9823d0b46 0x6260ee874a82f3 0x7740c4877102f1) (w 0x17cc1d1857302ee 0x33c2a941798c3a 0x1cbc075827d0b46 0x161c02c81e7026a))))))) (q (q (q (q (q (q (w 0x15cc2f9861d02f2 0x14e43b881770746 0xa820c4c3eb040a 0x9242a9827d03a6) (w 0x8f400782bd0b6a 0x8740bc85870312 0x16fa007c21d06a2 0x125c22d822d031e)) (q (w 0x1b04093848b0922 0x85407f85870486 0x1b207fc1e90072 0x93c093406d84c6) (w 0x16d40ae81e901fe 0x108c2d1821500d6 0x3fe00786250c46 0xf540fa808707f5))) (q (q (w 0x7041d7842f040e 0x3cc04683430292 0x116c326831502d2 0x122c248802109e6) (w 0x1d3412d843d03fa 0x45c01c80ff0aa6 0x4e41c884230be6 0x189410a861d0c46)) (q (w 0x14e42d18027001e 0x108421e8020811b 0x3c31286230746 0x2ba046c08d0ae6) (w 0x188c0aa805d087a 0xa5c36380db040e 0x9a4007862503c6 0xe41de816881b7)))) (q (q (q (w 0x124422d83910a72 0x1d3409c825b03fa 0x15cc311861d0b46 0x17cc046826901b6) (w 0x49c1e3862281ff 0x7a403685870486 0x3fc2a9806b0b6a 0x36c2b985a30c3a)) (q (w 0x168c29c8145011a 0x10f4311408d8376 0x1084010800f0c4a 0x3e10e808d005e) (w 0x23605580af00b9 0x69c03180dd0281 0xb0414b40db835e 0x3fe22485ca81bb))) (q (q (w 0x5061a584eb0d41 0x51603b80210629 0x5760fa87170571 0x6bc027832d0931) (w 0x6ac14a404f800e 0x1ce135825d00e6 0x774320844700c9 0x974235810f009e)) (q (w 0x13c00a8048809f 0x190c039846b021e 0xb6c1f28048802b 0x111c3214015802a) (w 0x124056804f8c82 0x9f406580bd030a 0x10fc0b6801b01b2 0x172032c01504ba))))) (q (q (q (q (w 0x6bc0c282d700de 0x126400e82dd002e 0x14406980bb0172 0x12c11a4007800e) (w 0x1c02480bd053e 0x540cb80650006 0xe12e801104ba 0x157a003c3d907e1)) (q (w 0x96c1d685c10006 0x53c1be4011848e 0x10421040158432 0x76c12584f0802f) (w 0xa6414981d104e2 0x5ec0b8401d847a 0x12e0e781708093 0x1afa028c24303e1))) (q (q (w 0x12c0544065843e 0x80c35c805c8097 0x1760328155012a 0x87c021817305a9) (w 0x12c05880650096 0x832025c21f00ba 0x87c0b7804303ea 0x5c405840438096)) (q (w 0x87c04b86850086 0x12e0f482448087 0x12028c1e900a1 0x99a02ec1f5010e) (w 0x19614b82910036 0x1be121813b0391 0x91c147826b09e1 0x23414b4073847a)))) (q (q (q (w 0x111c1d1858e812b 0x45c2c88145058e 0x16442238040812f 0x51c02d84210b1e) (w 0x160a04bc22b012e 0x25c2c940a98086 0x14aa04bc0a90806 0x111c054c58f0376)) (q (w 0x1cec21040ad8b22 0x1041f582290163 0x2a42958097015a 0x2e62248590812f) (w 0x8a421082770045 0x10ec2c940bb8082 0x160c04b80bb017b 0x164405480ad0172))) (q (q (w 0x3ec2c340978a56 0x1602054c097013a 0x162c04b85870aca 0x2e611380c0815b) (w 0x158405dc0ad0b09 0x163c05480210172 0x2a610e80a88183 0x158417381450179)) (q (w 0x2a40108421015a 0x2a62c885850182 0x13c2056c591088e 0x2f611e824b0eea) (w 0x2e421e852f0b25 0x3ec05d8561044e 0x274056858f0b0e 0x25e2c880a9012e)))))) (q (q (q (q (w 0x53a018c031020d 0xaca054c1490e62 0x6d2056c2cd0592 0x2ae14982910156) (w 0x48a05dc01b0531 0x4ec1bb40c18426 0x15b409385f68197 0xc0417f811881a7)) (q (w 0x1da07dc30501b3 0x10ec2af866d088e 0x8421041078aba 0x740ff80c68247) (w 0x1ac13e82a10b2a 0x1dc42d385a3018a 0x8a4352852c818b 0x31e2d385a3041e))) (q (q (w 0x12f4099845f013d 0xe407a807b03de 0x191418a407b863e 0x774177809f852e) (w 0xebc0b280970566 0x193428081e508ee 0xd9418684b908fa 0xcdc08b82a5071e)) (q (w 0x1ec2968171063e 0x1dc405c8563018e 0x168c2d384470b56 0x25c0ee809e818f) (w 0x140423b82ef075e 0xa9423e864d0566 0x27e08b83650732 0x1c6408e82330bbd)))) (q (q (w 0x77407d834d007a 0x24c18a805905de 0xacc04b83b5078a 0x102c23f82df01e2) (w 0x12e40608305099e 0x1d40598033013e 0x140c06380710102 0xc7c19b82a50b32)) (q (w 0x1dc40b8801d0732 0x14b402d811706ca 0x169c22385ab00f6 0x14b419485ad0b46) (w 0xce2d185a700f6 0xcc01ec43d0b5d 0x338b5a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1049406888602738713),(1,9371815286988483043454),(2,990910679237263456),(3,500956458844291995273170048441107347800110),(4,8892398116500149739653),(5,12544348970109601751060),(6,279805582444863568485305172013),(7,16174817364),(8,9371815253450156384309),(9,869297544769151129),(10,106115422822502),(11,127555698106464),(12,277330608654923735874344075280),(13,106113677893728),(14,9408708773485762027581),(15,5704785945),(16,1777760),(17,9408888922420672921702),(18,31060032041904160473561124407502513469175244161040),(19,974901),(20,1211524377943007266),(21,132502493790265),(22,140203706032315),(23,16175145062),(24,2150185509078647855449013489909766),(25,477900469330856203465120882717),(26,732894659248524229666949767173),(29,9740205143287027277828),(30,139646366130228),(31,2535568626940742411780187117355028),(32,14563876960),(33,12953395353),(34,15637618790),(36,1148524018657337446),(37,11363460090922572947476),(38,107599010095646715792498733),(39,139654083887201),(40,34155954888288459867660308),(42,237703832053155936910962720774),(43,255046176864330879080394727460),(45,132503500431462),(46,72845898172057475181969504),(50,58337681396924564882423904),(51,11363757331797856657444),(52,8892199941622730260640),(53,1085473625619234973),(54,12953428125),(55,2109620692288900974400001464967188),(57,58337459990946486531104821),(59,17114587232),(62,14966579296),(66,122609573568608),(67,132505178087520),(68,584364827150657803404757401740),(69,139654084427901),(70,106114550341728),(72,14967070816),(74,7121298997547969658976),(75,1409068),(80,7121285486749087539296),(82,693273020434064475570141577233),(83,140199074471961),(84,108205096607172241304387685),(85,8892199942722308997216),(86,99135939067030405934293000),(87,106113677795424),(88,1080982670174126183),(90,703177749821822150881258446868),(91,131953811857520),(92,132505648242857),(93,7121289990348714778720),(94,7121271971551890087997),(95,140200685994144),(97,107598567364772951415496749),(98,2843673077085724032705098893074756271742722100),(100,309511609325692409056575504413),(101,107598382910851808959569965),(102,34154847867463557793947673),(103,1967574488935790530401647559155737),(104,4362502169),(105,415980497997370938700268478514),(106,2535558722513401578516302172364841),(108,262468981064669255242208034820),(109,71333670860272776936456353),(110,7121298997547499782302),(112,46527868368801669032747315702026936340),(113,94019519832167),(114,12885819456),(115,11400574281844173340708),(116,140203907080294),(118,17114710112),(119,140200283406502),(121,732891939054749636707565772808),(123,693275741697817789794676277265),(124,140203907358889),(126,869298094524965024),(127,105561505800276),(128,140203303354552),(129,106115691192416),(130,783718705347731559),(131,106113341988892),(133,869297544769118365),(134,1841997538375368710),(135,106115691405456),(136,1751958535203815490),(137,277331515939669833294700625964),(138,2535603288355037357259617449910313),(139,1630311),(140,262470491963644302907209203716),(141,15053106174029839482925),(143,13134568226422339739683),(144,124825206662251983023669283),(145,15570763872),(146,1032469801304868081667202785300),(149,628946386445522120521266085991),(150,105565531930648),(153,140200686059670),(155,140203907735654),(159,6004222154306183952917482661249049),(160,886442144270618159898031874146),(161,89464680070537568997154854),(162,17114382432),(168,309517654212945821692049399828),(169,12953542695),(171,131407277252710),(173,1866199586675567109018904686927892),(174,106115221495952),(175,1384550),(179,17046896705),(181,122606016749714),(184,106114550341785),(186,1148550411701657702),(187,17114341472),(190,131952670482535),(195,106115490078896),(205,309521885859327508242703425577),(209,37782916756040582982565917),(216,102762421292397422382063641),(217,131403519107230),(218,132504104607902),(221,1974425),(223,68173277896725),(225,732891937394493123879929782280),(227,11363649245406799765549),(228,2109620692288900978903601092263956),(230,871539107576435633693464436761),(242,13134545706773861965860),(245,1032469801304868079467978063892),(247,102762421346442267177754649),(249,8539174250230955512685298392178741),(250,12953575568),(256,4705974641063778455861744703545381),(267,12482682931),(279,20771662155537440301522509057554415676),(284,1080925486777180185),(285,65893578467996486855803026),(294,7221280614359363798183568682098724),(306,13134590743870720876589),(310,2292179698396967274341391570993164),(311,106114751766686),(318,106114550341789),(319,14496530544),(322,3514653),(324,140200685969565),(333,195720318050340),(337,1148524019664101533),(342,106115489931421),(343,9408708773486836170896),(347,107598567396306946577735716),(349,1785000614852978234564148115701768),(352,106114751733918),(357,13134550210374026240036),(371,15637995689),(372,139654084427902),(374,1144019866924589109),(382,92363809038361),(387,14496768103),(388,102762421305909871135760404),(391,12953542809),(407,1143983578678730797),(431,1384601),(432,68175425511449),(438,170161456236170985723697901083265981628436),(442,13134568224770857787428),(452,127557845917849),(461,16106987561),(486,13134563722822712401961),(512,12483289211),(513,1040449),(514,11678179472),(523,15571026073),(553,8892393620595224486025),(554,128451984121095870547787811),(556,765084727195193116863389728804),(557,3481897),(561,14315015690164528848900),(562,3219725),(569,3514649),(573,131952670539813),(576,14563639392),(579,3547433),(586,3547445),(587,3383611),(598,89070240825396),(603,3449173),(605,3514709),(610,2190750330402161762012256058769428),(613,3449189),(617,3383655),(623,15237560108916392214578),(625,756690502862282780),(632,1523770),(640,13134568225872584286281),(647,107599010140683813456879657),(655,257522056795314166893839196185),(663,140202296746168),(678,140200283291802),(690,3726625148993387438105),(693,267426182052122370021991555097),(720,105560700362816),(749,93090424327065744601137177),(756,7221300422609028972433430093930532),(758,107598235323386772274618404),(769,558486489525461017),(803,3449141),(804,15772393628),(806,3481957),(807,2924853),(810,11363757331797856657428),(812,37782658519623655907237908),(818,93091900251239226087456813),(822,17114579137),(823,3137893),(825,92367298666521),(829,114852565098906732856778781),(837,17114710209),(848,12953542822),(850,250093207523047756379608817689),(852,732894658104826097096957657113),(854,13171245515396144840740),(856,94905362591999278646181930),(860,869299193029795985),(861,93090424327065744601022489),(869,102762421346446116274118676),(872,1085473625686220960),(873,102762421346442267177951261),(877,20771662145633012960815346511126167597),(884,140200686092448),(888,1785000614852978297614542898888712),(902,6247368441159288891315079241564184),(904,92362533871653),(905,2535568626940742411780187318820900),(911,106115556941882),(916,12752191635),(919,1148524020201029792),(925,131957033074791),(930,107598382910851808959569961),(933,1148524020469530800),(935,102763269914690654201880605),(937,16106922049),(944,58032165966646245971009561),(950,13134590746619634556964),(952,140203907358895),(958,12483272827),(964,9408708775686597705904),(969,93091900251237576618647572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2267088,get4 s2267088 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2267088 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x16604b80bd0db5 0x1a9201ec03d0b59 0xce2d385a30066 0x7404b819b01d1) (w 0x31413e81dd036a 0xcdc1cc803d0ee2 0x1ac2ca8425063e 0x168c2d384470b56)) (q (w 0xa8c01e40718b5a 0x16ac038856303c6 0xaba038c5ad088e 0xf43b882770d72) (w 0x16b422385ab03c6 0x66c205805680eb 0x2fc0ee8097026a 0x1dc402d8171003a))) (q (q (w 0x111c2d5831f066e 0x158c2d685a30b4e 0x1c42a4405780ea 0xf402b852d0066) (w 0x2e4297803c8067 0x111c2d580330ac6 0xf610e80338b5a 0x15e20e80330041)) (q (w 0x1b41d786490255 0x8f41998059045e 0x2340438299000a 0xa9410e827303ea) (w 0x1941e88008800b 0x56411d83fb095a 0x25404280e3037a 0x6d40028297040e)))) (q (q (q (w 0x24404c873b0846 0xc6421085af00fa 0xcc08b8145062a 0x8742d385ad0646) (w 0x162d1801f0b2e 0x88c004c0450841 0x97404b4033860e 0x16e194803280b3)) (q (w 0x1c600f821d0b2d 0x25a03ac13701d9 0x1c42d1407b83ba 0x7c29640718a5a) (w 0x5d2040c3290b46 0x15c2cb4085805e 0x1c2040c59d0102 0x165a019c0810066))) (q (q (w 0xf40bb807181a2 0x14b201ec59d00e2 0xba01ec03d00b6 0x108421d85ab000a) (w 0xcc01e85af0b5a 0x14b42d3839902c2 0x100c2cb805700b6 0x16b2002c03d0b5e)) (q (w 0xce01e85af0876 0xcc2d580570171 0x100c2cb80050ac6 0x162ce803d0b5e) (w 0x392019c06d012d 0x188201ec6410806 0x7a40374057801e 0x36121800c80b7))))) (q (q (q (q (w 0x1be061864f038d 0xc0417f80310391 0xbb2018c40f0606 0x3d406740118022) (w 0xed41e280d880e3 0x10940f4867b09be 0x12cc097813d004e 0x61a040c4b709de)) (q (w 0x25c04084f104ba 0x1e2432040878276 0x75412e80a1087a 0xd7c2a04091816e) (w 0x25636985fa8127 0x108404cc73b0089 0x254059c041013f 0x17b205ec2290c66))) (q (q (w 0x19340fd85fb0822 0x18cc23d825b092a 0x2f431f84bd0972 0x104210838b0086) (w 0x13c205ec2290106 0x12f424a804b061e 0x4e405e8083012a 0x18cc2e980430af6)) (q (w 0x2041b5867a812b 0x2f602185408103 0xd94152838f00b5 0x57c0368633012e) (w 0x42c27885fb00ae 0x15c03f855b016e 0x13bc040804a80b7 0xc3425e84b7092a)))) (q (q (q (w 0x18fc036c425067a 0x179428d8633054a 0x16c2fd832300fe 0x13400a408180ae) (w 0x12e43268091012e 0xa9431f833d061a 0x16c2fd832300fe 0x18cc04084f100ae)) (q (w 0x24a00ac0bd0b56 0x5401e85d3014e 0xf61738144802b 0x25a01bc0370385) (w 0x75404b405b84c6 0x2460e580968103 0x25a049c26f012d 0x3f404b40b78512))) (q (q (w 0x4e0098096817b 0x25a05fc0db012d 0xc04b40a18142 0x1960c680648007) (w 0x1b6a04bc0150af5 0x2dc12f831f0efa 0x1ba400e85fb0736 0x25c04a80490ab6)) (q (w 0x39410e83370b56 0x8e42a0401d8c66 0x16ac02b8097003a 0x7342ad401d81ca) (w 0xed417f80b70032 0x91c0a8815b0cb2 0x13040a080f709e2 0x7ac15484d508e2)))))) (q (q (q (q (q (w 0x1fc10a85650a3e 0xcdc2f280970642 0x1c7a00cc365004e 0x9640cd86e9084a) (w 0x2542ad80b70212 0x19b41a180190a82 0x18cc23d801d02fa 0xcdc2d58015012e)) (q (w 0x111c32080e500ae 0x157a00ac43d0896 0x1aec02680870066 0x12f425c84950c9a) (w 0x3841b285ff0d96 0x18dc03f812508e2 0x151429185eb0022 0xc74007833701f2))) (q (q (w 0x10c0f180b90056 0x151200cc0e5043a 0x17fc00785650376 0x40200ec57f0c6e) (w 0x222024c277043a 0x81c07181050a9a 0x874394843702d6 0x101413e806304ee)) (q (w 0x1d2c34583df07e6 0x87404d81b50e5e 0x874026c1330092 0x6400e8049005e) (w 0x214210401981ca 0x3e4026401d805e 0x51200ec21d003a 0x188a024c075022e)))) (q (q (q (w 0x112c026c543003e 0x1241f5801d01ca 0x91c002401d8376 0x740dd81668093) (w 0x3d412b80ce80c7 0x3942b2800e80eb 0x17f400283eb00c6 0x150a042c1bb0a86)) (q (w 0x4ec05f40878376 0x14040f283af0252 0x7bc156855c8113 0x57a04dc4cf0976) (w 0x1b44148809b0112 0x15f42d685fd03c6 0xfac03180e5010a 0x114c1004089810e))) (q (q (w 0xfac28081e5075e 0x7dc20981b08137 0x134426784950976 0x8f40af815d0136) (w 0x17f42d6807f0112 0x15f41d1802b03c6 0xfac03180e50376 0x3940078087010a)) (q (w 0x1d2015c3eb00c6 0xac31a40758262 0xae1f5827f0042 0x1ec05082170009) (w 0x2161f5806301ca 0x39403d805b0175 0x34a043c3eb00c6 0x13c403983c703d2))))) (q (q (q (q (w 0xac035801b010e 0xc5403e81b505fa 0x14cc2fb8005022e 0x2e4210802f0376) (w 0xfac03180e50042 0x52c0c1845480e7 0x29405a8119004a 0xc4155830105fe)) (q (w 0xdb423982850976 0xed41e284f10392 0x28404284930922 0x96c06a81fd08b2) (w 0x6d4039854f067a 0x23c03e807f0272 0xc6418a800505fa 0xe2c017811706ca))) (q (q (w 0x2e421085f70ada 0x18c072802100ae 0x142c0dd853307d6 0x742ff84230bb2) (w 0x17fc015843d0056 0x15940024025803a 0x12018c3a30afe 0xfac031802b0032)) (q (w 0x18dc02b80310246 0x3940dd801d0a8a 0x6601283eb00c6 0x13c408780af00d1) (w 0x39411e80490156 0xc601583eb00c6 0xf1c0e484130ad5 0x1fc1b282a50276)))) (q (q (q (w 0x151c03684f08093 0x12403d80870142 0x159403f856909fa 0x18c07282a5000a) (w 0xc8c018802b07d6 0xbc1d1838b004a 0xe9c13486b080d3 0x2b40898497052e)) (q (w 0xbfc250848b01d6 0x4942ed86f102a2 0x854278833d0192 0x14050855700fe) (w 0x39403d8085010e 0xc400c83eb00c6 0x17841c583230056 0xe8c03485770072))) (q (q (w 0x46c0d14073804a 0x35c0a6810d00aa 0x28c0058169006e 0x124423984bb08b6) (w 0x1c4415d86bb0926 0x1cc002807f042a 0x15dc28a85e10072 0xe2c1d1802f00d2)) (q (w 0xc8c015803100c6 0xdd43c9400b804a 0x12f425c84950c9a 0x1e4a01cc13b078e) (w 0x6c4209840f01ce 0xa9403f813b0072 0x2c0914039878e 0xfac03180e5001e))))))) (q (q (q (q (q (q (w 0x2e00c802b087a 0x3e015843d0031 0xc404280870e19 0x4e40f284d1092a) (w 0xbc05c8529000a 0x15c00780210842 0xfac03180e50a7a 0x156012800b0376)) (q (w 0x1ac00d805d00c9 0x45433d83330a4e 0x132c2778055078e 0x1f409c81b503ca) (w 0x45c1b28315000a 0x2e42108529005e 0x14f400780310042 0x64211800b00ae))) (q (q (w 0x18c072802b004a 0x392005c1bb07d6 0x741f58167043a 0x1702005c00b0376) (w 0x7f432a81310006 0x3e1ca856c8007 0x156a00cc371056e 0x762ae800b088e)) (q (w 0x9600581070ab5 0x1082015c0810141 0x29c2938041007a 0x942a584030abe) (w 0x100c2af401d803a 0x89c293854b014e 0x157200ec01d0456 0x152c005855b0892)))) (q (q (q (w 0x152c00f8552804b 0xbe1118527043a 0x2c2ad843b0abd 0x5c39d80228063) (w 0x74005855b088e 0x940188277005e 0x50403384f08047 0x131c26884d3092a)) (q (w 0xe5c013850f06ca 0x154c152854e807b 0x19c248864d06ee 0x8541dd839709e2) (w 0x155c27180230a4e 0x2c2ad801d0a8e 0xb40ab810080ab 0x9dc01e805501de))) (q (q (w 0xc40118527042a 0x156c2ab84e3004a 0xbc00e85470016 0x6c00ec55d000a) (w 0xcf4041803e8037 0x3342ff402384b6 0x9600586410b5e 0xba2016c00b0c81)) (q (w 0x18da017c28b0016 0x5c312838b0046 0x16bc32183c3002a 0x4c41f585d70436) (w 0xbc01285450b5e 0x86c0594017805a 0x58400585d7004b 0x116c09f402d805e))))) (q (q (q (q (w 0x190c19780030922 0x7142d782150262 0x1fc2eb800b0c82 0xbc00b801d0c4a) (w 0xe2d7802d0a8a 0xc00bc00b009d 0x4e41dd803e8007 0x1904210838b0c6e)) (q (w 0x842d780110016 0x743128083067a 0x190c0458033043a 0x5c00185af0016) (w 0x189401c85fe8007 0x10c2a2802b0c6e 0xc2bf85af0432 0x2c045402b8c86))) (q (q (w 0x72015c6430056 0x1fc191803300da 0xe3415285450092 0x18942ff815f0086) (w 0x2c04b808b0c6e 0xac2e086430022 0x15fc2d785eb0a46 0x72001c0170006)) (q (w 0xcc00e401180b6 0x4e1148012802f 0x124c20784bb0611 0xae15281fb0392) (w 0x15f2016c00b012d 0xc604b802f888e 0x1502019c44701c9 0xedc1b8403d8016)))) (q (q (q (w 0x89c06e403f86ce 0x13e005839a8093 0x64202ac465008d 0x7b408f812102c6) (w 0x16e09a83690302 0x188a02ec0770005 0x18e00586210892 0x2c31080ff0c45)) (q (w 0x19e00585fa80cb 0x19200fc01f00c5 0x2c00a405780ae 0x18e11c8096802b) (w 0x542006c1e90019 0xa040014069848e 0x1b613b800280d7 0xa039c2710005))) (q (q (w 0x10d4001407784f6 0xe21b800280f7 0x72040c25f0039 0xc44001401d8212) (w 0xb9c18a40858412 0x884010805d0842 0x21e07285a10043 0x394043843b0ba9)) (q (w 0x159c3b08596810f 0x240968089810e 0x2604485310082 0x104005873b082d) (w 0x21c00480890a62 0x262e785d50066 0xf541eb806b00f5 0x4e435687448067)))))) (q (q (q (q (q (w 0x26004806480d7 0xa032c06d00f5 0x4ec389408780da 0x191c26585e88113) (w 0xa4c048808c8117 0x23605e81030522 0x1ea032c3d500c9 0x1124319407b80e6)) (q (w 0x23e2e786350016 0xa6414980770125 0x46008801d0452 0x18ca00ec0150c69) (w 0x1de31a800b0876 0x23c02ec05d010d 0x27a00ec01d00ee 0x1de020800b0446))) (q (q (w 0x74027800f012d 0x7c224803c801f 0x2402680770012 0x184003401f80ee) (w 0x118426c803b00a6 0x7e010801e800f 0x44401b846304d9 0xe419a82ab0ada)) (q (w 0xfc065845b00fe 0xf1c12c80890596 0x4ec33284910c9a 0x15cc35485f28043) (w 0x116c00780630042 0x1994248864d0536 0x8600e83c70276 0x18c01084110031)))) (q (q (q (w 0x193400e83c70276 0x4ec12c86bb0922 0x6610a800b003a 0x4e41cb83bb0045) (w 0x8404a803c8043 0x7e02e801e8047 0x2400f800b0ea5 0xc600580308073)) (q (w 0x2c31f403b803e 0x136223801e807f 0xe400f8043005d 0x5431f402f805a) (w 0x111c2fe404f8016 0x17603283f080a7 0x132c26d805305e2 0x13c1df8265038a))) (q (q (w 0x74002802f0722 0x6ca017c039003e 0xc149829101be 0xe039808100f6) (w 0x5402881bf0a85 0x89c016800309e2 0xcc0544053800a 0x1e402884f10d42)) (q (w 0x131c26984470a86 0x14c016838d04ca 0x9c0178039003e 0x7c018801d000a) (w 0xce00a85428063 0x340a1815309e1 0x13442438033042a 0x14018804f04ca))))) (q (q (q (q (w 0xbc01c801f003a 0xbe01d815f001b 0xf3402f8055000d 0x116c326819301e6) (w 0x136c24482a90556 0x1bc045806b0922 0xefc09d8243038e 0x172003c397038a)) (q (w 0xc7c0f982f109b6 0x27431185fd000e 0x540e283bf03d2 0xc00784f1009e) (w 0xe400f800b0452 0x58400e8005001a 0xa40234007805e 0x50c01a803702fe))) (q (q (w 0x16c0c98191049a 0x1244244845b0c9a 0x8540e3808b0916 0xefc121813b0a86) (w 0x13c00a8397038a 0x34002802f000e 0xa003c01d003e 0xe400384f1043a)) (q (w 0x2c04a80568007 0x3600a8622800f 0xce404184c50bf9 0x1c1df800d0046) (w 0xe4145801f013a 0x36005801d0276 0x111c2a180750bf9 0xbc001800d009e)))) (q (q (q (w 0xe2001c01f000a 0xe2006c0030022 0x1d3a007c003002e 0x4e402584930976) (w 0x4c27880430afa 0x212008c5ad0106 0x4113842100da 0x150c01c86730a86)) (q (w 0x16b431180110c46 0xe400f801d001e 0xb402680118006 0xe414580068027) (w 0x7c2238005001a 0x8429c400d8022 0x14006803d002e 0x7400880030072))) (q (q (w 0x1c403340038026 0x111c016400d8272 0x96c00f801d001a 0x111c001800f0022) (w 0xe0028011003e 0x2c2006c0630079 0x6410e803d0082 0xfc00a800b02c2)) (q (w 0x100c0728005005a 0x1041c4400f8006 0x6401e80450023 0x100c0728015001e) (w 0xfc01681610006 0x32007c057000a 0xc201800b000e 0x10ba003c00f000a)))))))) (q (q (q (q (w 0xc1eb876d0cde 0x3600e8007077e 0x3e00e83950bf9 0x1c009c4410005) (w 0x204200800c802b 0xb04024829904d2 0x120418a834300fa 0x7409d8027022e)) (q (w 0x100c004801b044e 0x95c015400d8006 0x1fc1918413001a 0x10c0af85430ad6) (w 0x54311857d0bfa 0x3c00e813b077e 0xc2018009000a 0xc003843b000e))) (q (q (w 0x180c0128542801b 0x58400383eb0bfa 0x100c0048015001a 0xc21d80050006) (w 0x10c2be4007800e 0x3e10e808c801b 0x600084810841 0x242a1857d044e)) (q (w 0xb200ac0030806 0x1404180690776 0x5600e8015067a 0x13c400a83610a85) (w 0xf42b280668033 0x5400c80050042 0x3a00ac01d09e2 0x24003801500b2)))) (q (q (q (w 0x2400b80030806 0x3e00380030806 0x7400ac023002d 0x66002800b013a) (w 0xc2018009001e 0x10ec016401b800e 0x6e001801b003f 0x4400581610131)) (q (w 0x4600184030012 0x3c00d800d001e 0x3e00184030012 0xc20180190011) (w 0x66001801f000e 0x2400c80110019 0x52006c0030806 0x2c007801d042a))) (q (q (w 0x1400184030012 0x16001801f000e 0x142a18001002d 0x1c007820f001a) (w 0x600184030012 0x4001843b00ad 0x10f4000c0010c46 0x4c00040038006)) (w 0x1800b0c7e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h91 h100 h107 h122 h124
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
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
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2267088 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 Z1373 91),(R u57 Z2919 57),(R Z4114 u106 106)⟩,⟨Z458,(R u91 Z1592 91),Z3501,Z458⟩,⟨Z788,(R u57 Z2074 57),Z3902,Z788⟩,⟨Z1028,Z2627,(R Z3999 u90 90),Z1028⟩⟩,⟨⟨(R u65 Z71 65),(R u124 (R u91 Z1429 91) 124),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z4136 u106 106)⟩,⟨Z569,(R u101 (R u65 Z1692 65) 101),Z3653,Z569⟩,⟨Z833,Z2236,(R Z3936 u126 126),Z833⟩,⟨Z1117,(R u124 Z2682 124),(R Z4024 u90 90),Z1117⟩⟩,⟨⟨Z181,Z1504,(R u64 Z3272 64),Z4164⟩,⟨(R Z647 u69 69),(R u101 Z1896 101),Z3759,(R Z647 u69 69)⟩,⟨Z902,(R (R Z2380 u106 106) u126 126),Z3956,Z902⟩,⟨Z1182,Z2767,Z4064,Z1182⟩⟩,⟨⟨(R u7 Z341 7),Z1534,Z3352,(R u7 Z341 7)⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1962 7) 37),Z3841,(R u71 Z742 71)⟩,⟨Z970,(R Z2486 u128 128),Z3980,Z970⟩,⟨Z1225,Z2850,(R Z4091 u114 114),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u57 Z2923 57),(R Z4120 u114 114)⟩,⟨(R (R Z489 u90 90) u106 106),(R u91 Z1598 91),Z3530,(R (R Z489 u90 90) u106 106)⟩,⟨Z796,(R Z2141 u58 58),Z3910,Z796⟩,⟨Z1058,(R (R Z2644 u113 113) u123 123),Z4010,Z1058⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u124 Z1439 124),(R u64 Z3160 64),Z4148⟩,⟨Z577,Z1729,Z3663,Z577⟩,⟨Z864,(R u124 (R u107 Z2259 107) 124),Z3940,Z864⟩,⟨Z1125,(R u101 Z2729 101),(R Z4029 u90 90),Z1125⟩⟩,⟨⟨Z285,Z1508,(R u64 Z3279 64),Z285⟩,⟨Z679,(R u37 Z1908 37),Z3776,Z679⟩,⟨Z917,(R u107 Z2415 107),(R Z3962 u90 90),Z917⟩,⟨Z1209,Z2772,Z4069,Z1209⟩⟩,⟨⟨(R u71 Z368 71),Z1553,Z3382,(R u71 Z368 71)⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1997 71) 101),Z3868,(R u71 Z751 71)⟩,⟨Z994,(R u57 Z2497 57),Z3985,Z994⟩,⟨(R u57 Z1242 57),Z2858,(R Z4100 u126 126),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1405,(R u57 Z2927 57),Z4125⟩,⟨(R u91 Z522 91),(R Z1654 u128 128),Z3568,(R u91 Z522 91)⟩,⟨Z800,(R u107 Z2203 107),Z3925,Z800⟩,⟨Z1098,Z2651,(R Z4015 u126 126),Z1098⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1487,Z3257,(R Z4153 u114 114)⟩,⟨Z597,Z1839,Z3689,Z597⟩,⟨Z875,(R u101 Z2317 101),Z3945,Z875⟩,⟨(R u71 Z1163 71),Z2754,Z4050,(R u71 Z1163 71)⟩⟩,⟨⟨Z293,Z1513,Z3321,Z293⟩,⟨Z701,(R u37 Z1913 37),Z3783,Z701⟩,⟨(R u91 Z945 91),Z2432,Z3970,(R u91 Z945 91)⟩,⟨Z1215,Z2795,Z4074,Z1215⟩⟩,⟨⟨Z440,Z1583,Z3433,Z440⟩,⟨Z769,Z2028,Z3877,Z769⟩,⟨Z1000,(R Z2563 u58 58),Z3989,Z1000⟩,⟨Z1299,Z2882,(R Z4104 u100 100),Z1299⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u91 Z1425 91),(R u124 (R u122 Z3092 122) 124),Z4131⟩,⟨(R u107 (R u91 Z535 91) 107),(R Z1658 u128 128),Z3613,(R u107 (R u91 Z535 91) 107)⟩,⟨Z804,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3930,Z804⟩,⟨Z1106,Z2663,(R Z4020 u90 90),Z1106⟩⟩,⟨⟨Z161,(R (R Z1498 u89 89) u125 125),(R (R Z3262 u123 123) u128 128),Z4158⟩,⟨Z628,(R u101 Z1890 101),Z3712,Z628⟩,⟨Z879,Z2342,(R Z3951 u106 106),Z879⟩,⟨(R u71 Z1171 71),Z2762,(R Z4059 u114 114),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1518,Z3333,(R u71 Z321 71)⟩,⟨(R u71 Z733 71),(R u101 Z1937 101),Z3820,(R u71 Z733 71)⟩,⟨(R u91 Z954 91),Z2470,Z3975,(R u91 Z954 91)⟩,⟨Z1221,Z2832,(R Z4079 u100 100),Z1221⟩⟩,⟨⟨Z452,Z1588,Z3456,Z452⟩,⟨Z777,Z2057,Z3896,Z777⟩,⟨Z1018,Z2594,Z3994,Z1018⟩,⟨(R Z1312 u58 58),(R Z2907 u128 128),(R Z4109 u100 100),(R Z1312 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z1384 91),(R u57 Z2920 57),(R Z4115 u106 106)⟩,⟨Z459,Z1594,Z3509,Z459⟩,⟨Z790,Z2119,(R Z3903 u90 90),Z790⟩,⟨Z1034,Z2630,Z4002,Z1034⟩⟩,⟨⟨Z87,(R u124 (R u91 Z1430 91) 124),(R u57 Z3106 57),(R (R Z4138 u106 106) u126 126)⟩,⟨Z570,(R u101 (R u65 Z1698 65) 101),Z3656,Z570⟩,⟨(R u65 Z840 65),Z2238,Z3937,(R u65 Z840 65)⟩,⟨Z1120,(R u124 Z2691 124),(R (R Z4025 u90 90) u106 106),Z1120⟩⟩,⟨⟨Z184,Z1505,(R u64 Z3273 64),(R Z4167 u126 126)⟩,⟨(R Z651 u69 69),(R u101 Z1899 101),Z3760,(R Z651 u69 69)⟩,⟨(R (R Z912 u90 90) u114 114),Z2382,(R Z3958 u126 126),(R (R Z912 u90 90) u114 114)⟩,⟨Z1194,Z2768,Z4066,Z1194⟩⟩,⟨⟨(R u71 Z362 71),Z1540,Z3372,(R u71 Z362 71)⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1971 7) 37),Z3854,(R u71 Z745 71)⟩,⟨Z977,(R Z2487 u128 128),(R Z3981 u90 90),Z977⟩,⟨Z1226,Z2853,Z4094,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u57 Z2924 57),(R Z4121 u114 114)⟩,⟨(R (R Z490 u90 90) u106 106),Z1606,Z3563,(R (R Z490 u90 90) u106 106)⟩,⟨Z797,(R Z2142 u58 58),(R Z3915 u100 100),Z797⟩,⟨(R Z1072 u69 69),Z2647,(R Z4011 u114 114),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u124 Z1440 124),(R Z3183 u58 58),Z4149⟩,⟨Z579,Z1732,Z3665,Z579⟩,⟨Z866,(R u124 Z2268 124),Z3941,Z866⟩,⟨Z1126,(R u101 Z2742 101),(R Z4030 u90 90),Z1126⟩⟩,⟨⟨Z287,Z1509,(R u64 Z3280 64),Z287⟩,⟨Z680,(R u37 Z1910 37),Z3778,Z680⟩,⟨Z921,Z2418,Z3965,Z921⟩,⟨Z1210,Z2773,(R Z4070 u106 106),Z1210⟩⟩,⟨⟨(R u71 Z369 71),(R u91 Z1580 91),Z3384,(R u71 Z369 71)⟩,⟨Z758,(R u101 (R u71 Z1999 71) 101),Z3873,Z758⟩,⟨Z995,Z2548,Z3986,Z995⟩,⟨(R u57 Z1245 57),Z2859,Z4101,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1406,(R u57 Z2928 57),(R Z4128 u126 126)⟩,⟨(R u107 Z523 107),(R Z1655 u128 128),Z3569,(R u107 Z523 107)⟩,⟨Z801,(R u107 Z2205 107),Z3926,Z801⟩,⟨Z1102,Z2654,Z4016,Z1102⟩⟩,⟨⟨Z141,(R (R Z1495 u89 89) u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4154 u114 114)⟩,⟨Z598,Z1844,Z3707,Z598⟩,⟨Z876,Z2329,(R Z3948 u100 100),Z876⟩,⟨(R u71 Z1165 71),Z2755,(R Z4053 u100 100),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z305 7),Z1515,Z3322,(R u7 Z305 7)⟩,⟨Z702,(R u101 Z1932 101),Z3784,Z702⟩,⟨Z947,Z2435,(R Z3971 u106 106),Z947⟩,⟨Z1217,(R (R Z2804 u114 114) u126 126),Z4075,Z1217⟩⟩,⟨⟨Z444,(R u91 Z1584 91),Z3437,Z444⟩,⟨Z770,Z2034,Z3880,Z770⟩,⟨Z1002,(R Z2565 u58 58),(R Z3990 u106 106),Z1002⟩,⟨Z1302,Z2886,(R (R Z4105 u100 100) u106 106),Z1302⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u91 Z1426 91),(R u124 (R u122 Z3093 122) 124),(R Z4133 u106 106)⟩,⟨(R u107 (R u91 Z538 91) 107),(R u37 (R u1 Z1666 1) 37),Z3615,(R u107 (R u91 Z538 91) 107)⟩,⟨Z806,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3931,Z806⟩,⟨Z1107,Z2666,(R Z4021 u90 90),Z1107⟩⟩,⟨⟨Z163,(R (R Z1499 u89 89) u125 125),(R u64 Z3266 64),(R Z4160 u126 126)⟩,⟨Z631,(R u101 Z1891 101),Z3713,Z631⟩,⟨Z882,Z2345,Z3953,Z882⟩,⟨(R u71 Z1172 71),Z2764,Z4060,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1519,Z3335,(R u71 Z330 71)⟩,⟨(R u71 Z736 71),(R u101 Z1939 101),Z3828,(R u71 Z736 71)⟩,⟨(R u91 Z958 91),(R Z2482 u128 128),Z3976,(R u91 Z958 91)⟩,⟨Z1222,Z2834,(R Z4086 u106 106),Z1222⟩⟩,⟨⟨Z453,Z1589,Z3469,Z453⟩,⟨Z782,(R Z2058 u100 100),Z3898,Z782⟩,⟨Z1021,Z2615,Z3995,Z1021⟩,⟨(R Z1313 u58 58),(R Z2909 u128 128),(R Z4110 u100 100),(R Z1313 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u91 (R Z1388 u89 89) 91),(R u57 Z2921 57),Z4118⟩,⟨Z467,Z1595,Z3512,Z467⟩,⟨Z794,(R Z2138 u58 58),(R Z3904 u90 90),Z794⟩,⟨Z1051,(R (R Z2641 u113 113) u123 123),(R Z4005 u100 100),Z1051⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1437,(R u57 Z3112 57),(R Z4139 u106 106)⟩,⟨Z571,Z1726,Z3658,Z571⟩,⟨(R u65 Z849 65),Z2241,Z3938,(R u65 Z849 65)⟩,⟨Z1123,(R (R Z2696 u100 100) u114 114),(R Z4027 u90 90),Z1123⟩⟩,⟨⟨(R Z189 u100 100),Z1506,(R u64 Z3274 64),(R Z189 u100 100)⟩,⟨Z652,(R u101 Z1901 101),Z3763,Z652⟩,⟨(R (R Z914 u90 90) u114 114),(R u107 Z2409 107),Z3959,(R (R Z914 u90 90) u114 114)⟩,⟨Z1195,Z2770,(R Z4067 u100 100),Z1195⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1548 u90 90) u126 126),Z3373,(R u71 Z365 71)⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),Z3861,(R u71 Z746 71)⟩,⟨Z984,(R u57 Z2490 57),Z3983,Z984⟩,⟨Z1227,Z2855,Z4095,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u91 Z1392 91) u123 123),(R u57 Z2925 57),Z4123⟩,⟨(R (R Z492 u90 90) u106 106),Z1627,Z3564,(R (R Z492 u90 90) u106 106)⟩,⟨Z798,(R Z2143 u58 58),(R Z3916 u100 100),Z798⟩,⟨Z1076,Z2648,Z4012,Z1076⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1469,Z3211,(R Z4151 u126 126)⟩,⟨Z586,(R (R (R Z1759 u100 100) u106 106) u114 114),Z3668,Z586⟩,⟨Z868,(R u37 Z2281 37),(R Z3942 u90 90),Z868⟩,⟨Z1127,(R (R Z2748 u113 113) u125 125),(R (R Z4032 u90 90) u126 126),Z1127⟩⟩,⟨⟨Z289,Z1511,(R u64 Z3284 64),Z289⟩,⟨Z682,(R u37 Z1911 37),Z3780,Z682⟩,⟨Z924,(R u107 Z2420 107),Z3967,Z924⟩,⟨Z1212,Z2776,Z4072,Z1212⟩⟩,⟨⟨(R u71 Z370 71),Z1581,Z3390,(R u71 Z370 71)⟩,⟨Z759,(R u101 (R u71 Z2000 71) 101),Z3875,Z759⟩,⟨Z996,Z2560,(R Z3987 u100 100),Z996⟩,⟨(R u57 Z1253 57),(R u64 Z2870 64),Z4102,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1408,(R (R u57 Z2929 57) u58 58),(R Z4129 u126 126)⟩,⟨(R u91 Z525 91),(R Z1656 u128 128),Z3570,(R u91 Z525 91)⟩,⟨Z802,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R Z3927 u114 114),Z802⟩,⟨Z1103,Z2659,(R Z4018 u90 90),Z1103⟩⟩,⟨⟨Z155,(R (R Z1496 u89 89) u125 125),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z4156 u114 114) u126 126)⟩,⟨Z602,(R u37 (R Z1888 u5 5) 37),Z3708,Z602⟩,⟨Z877,Z2335,Z3949,Z877⟩,⟨(R u71 Z1167 71),Z2758,(R Z4056 u106 106),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1516,Z3327,(R u7 (R Z317 u5 5) 7)⟩,⟨Z704,(R u101 Z1933 101),Z3786,Z704⟩,⟨(R u91 Z948 91),Z2457,Z3973,(R u91 Z948 91)⟩,⟨Z1219,Z2806,(R Z4077 u126 126),Z1219⟩⟩,⟨⟨Z447,(R u91 Z1585 91),Z3439,Z447⟩,⟨Z771,Z2052,Z3881,Z771⟩,⟨Z1003,(R Z2566 u58 58),Z3992,Z1003⟩,⟨(R Z1310 u58 58),Z2892,(R Z4107 u100 100),(R Z1310 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 (R u91 Z1427 91) 124),(R u124 (R u122 Z3094 122) 124),(R (R Z4134 u106 106) u114 114)⟩,⟨Z546,(R u37 (R u1 Z1677 1) 37),Z3620,Z546⟩,⟨Z811,Z2223,Z3932,Z811⟩,⟨Z1109,(R u124 Z2678 124),(R (R Z4022 u90 90) u100 100),Z1109⟩⟩,⟨⟨Z178,Z1500,(R u64 Z3267 64),Z4161⟩,⟨Z635,(R u101 Z1892 101),Z3715,Z635⟩,⟨Z884,Z2348,(R Z3954 u114 114),Z884⟩,⟨(R u71 Z1174 71),Z2765,Z4061,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1528,Z3337,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z739 71),(R u101 Z1940 101),Z3830,(R u71 Z739 71)⟩,⟨(R u91 Z961 91),(R Z2484 u128 128),(R Z3978 u126 126),(R u91 Z961 91)⟩,⟨Z1223,Z2837,Z4089,Z1223⟩⟩,⟨⟨Z455,(R u91 Z1590 91),Z3477,Z455⟩,⟨Z785,(R Z2059 u100 100),Z3899,Z785⟩,⟨Z1022,Z2616,(R Z3997 u126 126),Z1022⟩,⟨(R Z1314 u58 58),(R Z2910 u128 128),(R (R Z4112 u100 100) u126 126),(R Z1314 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u57 Z2922 57),Z4119⟩,⟨Z477,(R u91 Z1597 91),Z3515,Z477⟩,⟨Z795,(R Z2140 u58 58),Z3908,Z795⟩,⟨Z1054,(R (R Z2642 u113 113) u123 123),(R Z4008 u106 106),Z1054⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u124 Z1438 124),(R u57 Z3118 57),(R Z4147 u114 114)⟩,⟨Z572,Z1727,Z3661,Z572⟩,⟨(R (R Z859 u89 89) u113 113),(R u124 (R u107 Z2255 107) 124),Z3939,(R (R Z859 u89 89) u113 113)⟩,⟨Z1124,(R u37 Z2710 37),(R (R Z4028 u90 90) u114 114),Z1124⟩⟩,⟨⟨(R Z269 u5 5),Z1507,(R u64 Z3278 64),(R Z269 u5 5)⟩,⟨Z675,(R u101 (R Z1904 u69 69) 101),Z3775,Z675⟩,⟨(R (R Z916 u90 90) u114 114),(R u107 Z2414 107),Z3960,(R (R Z916 u90 90) u114 114)⟩,⟨Z1200,Z2771,Z4068,Z1200⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1551 u90 90) u126 126),Z3375,(R u71 Z367 71)⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1988 71) 101),Z3866,(R u71 Z749 71)⟩,⟨Z992,(R u57 Z2493 57),Z3984,Z992⟩,⟨Z1228,Z2857,(R Z4099 u126 126),Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1394,(R u57 Z2926 57),Z4124⟩,⟨Z493,Z1653,Z3566,Z493⟩,⟨Z799,(R u107 Z2201 107),(R Z3922 u106 106),Z799⟩,⟨Z1080,Z2650,Z4013,Z1080⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1470,Z3237,Z4152⟩,⟨Z593,(R Z1814 u100 100),Z3670,Z593⟩,⟨Z873,(R u101 Z2311 101),Z3944,Z873⟩,⟨Z1128,Z2753,(R Z4033 u90 90),Z1128⟩⟩,⟨⟨Z290,Z1512,Z3318,Z290⟩,⟨Z699,(R u37 Z1912 37),Z3782,Z699⟩,⟨(R Z943 u27 27),(R u107 Z2427 107),(R Z3968 u100 100),(R Z943 u27 27)⟩,⟨Z1213,Z2783,(R Z4073 u114 114),Z1213⟩⟩,⟨⟨Z386,Z1582,Z3432,Z386⟩,⟨Z764,Z2011,Z3876,Z764⟩,⟨Z999,(R Z2562 u58 58),Z3988,Z999⟩,⟨Z1291,(R u64 Z2874 64),(R Z4103 u100 100),Z1291⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1411,(R u57 Z3010 57),Z4130⟩,⟨(R u107 (R u91 Z529 91) 107),(R Z1657 u128 128),Z3589,(R u107 (R u91 Z529 91) 107)⟩,⟨Z803,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R Z3928 u114 114),Z803⟩,⟨Z1105,Z2660,(R Z4019 u90 90),Z1105⟩⟩,⟨⟨Z158,(R Z1497 u125 125),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4157 u114 114)⟩,⟨(R Z621 u5 5),(R u101 Z1889 101),Z3710,(R Z621 u5 5)⟩,⟨Z878,Z2341,Z3950,Z878⟩,⟨(R u71 Z1169 71),Z2760,Z4058,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1517,Z3328,(R u71 Z320 71)⟩,⟨(R u7 Z710 7),(R u101 Z1934 101),Z3816,(R u7 Z710 7)⟩,⟨(R u91 Z952 91),Z2468,(R Z3974 u114 114),(R u91 Z952 91)⟩,⟨Z1220,Z2811,Z4078,Z1220⟩⟩,⟨⟨Z450,(R u91 Z1586 91),Z3449,Z450⟩,⟨Z776,Z2053,Z3882,Z776⟩,⟨Z1017,(R Z2567 u58 58),(R Z3993 u114 114),Z1017⟩,⟨(R Z1311 u58 58),(R Z2906 u128 128),(R (R Z4108 u100 100) u114 114),(R Z1311 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u91 Z1428 91),(R u124 Z3098 124),(R Z4135 u106 106)⟩,⟨Z568,(R u37 (R u1 Z1678 1) 37),Z3652,Z568⟩,⟨(R u1 Z814 1),Z2234,(R Z3935 u126 126),(R u1 Z814 1)⟩,⟨Z1115,Z2680,(R Z4023 u90 90),Z1115⟩⟩,⟨⟨Z179,Z1501,(R u64 Z3268 64),(R Z4163 u126 126)⟩,⟨Z637,(R u101 Z1895 101),Z3756,Z637⟩,⟨Z891,Z2370,Z3955,Z891⟩,⟨Z1177,Z2766,(R Z4063 u126 126),Z1177⟩⟩,⟨⟨(R u7 Z335 7),Z1529,Z3339,(R u7 Z335 7)⟩,⟨(R u71 Z740 71),Z1957,Z3833,(R u71 Z740 71)⟩,⟨Z966,(R Z2485 u128 128),Z3979,Z966⟩,⟨Z1224,Z2841,Z4090,Z1224⟩⟩,⟨⟨Z456,(R u91 Z1591 91),Z3483,Z456⟩,⟨Z787,(R u57 Z2070 57),Z3900,Z787⟩,⟨Z1025,Z2626,Z3998,Z1025⟩,⟨(R u91 Z1372 91),(R Z2911 u128 128),(R Z4113 u100 100),(R u91 Z1372 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
