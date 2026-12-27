import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2471431 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 7449468971) (lf 12913288357382577635358) (lf 1490998)) (node (lf 7748434236364146507923) (lf 106115288604825) (lf 15638012073) (lf 7748434236364146507923)) (node (lf 981886983952629915) (lf 141300197744817) (lf 1720445434923302974) (lf 981886983952629915)) (node (lf 11342749829) (lf 1728659) (lf 3522875) (lf 11342749829))) (node (node (lf 13221798021) (lf 35737416572945) (lf 123710025212065) (lf 13221798021)) (node (lf 1286293) (lf 12953559227) (lf 69826438324327) (lf 1286293)) (node (lf 12819112095) (lf 1679557) (lf 141304358772929) (lf 12819112095)) (node (lf 127005875314855) (lf 8191327264458147414166) (lf 3342667) (lf 127005875314855))) (node (node (lf 24740957921293) (lf 12282388643) (lf 15906414757) (lf 24740957921293)) (node (lf 100615985488019) (lf 69823350956079) (lf 1153052362330144976) (lf 100615985488019)) (node (lf 53328528744465) (lf 8560262142083443769540) (lf 3244303) (lf 53328528744465)) (node (lf 10920940892388331913224) (lf 14564384969) (lf 3359079) (lf 10920940892388331913224))) (node (node (lf 82209907429036952849055752) (lf 170427993604118) (lf 9076870068535266394278) (lf 82209907429036952849055752)) (node (lf 119307280490633) (lf 140200551866551) (lf 1126035161941164210) (lf 119307280490633)) (node (lf 1306066984232058915) (lf 13758931085) (lf 3424553) (lf 1306066984232058915)) (node (lf 129205167038635) (lf 9224371956933029675162) (lf 3219847) (lf 129205167038635)))) (node (node (node (lf 10872832132) (lf 11745452199) (lf 123710025162911) (lf 126457259802696)) (node (lf 1243008891927830546) (lf 1414164371881811994) (lf 1630363545496281130) (lf 1243008891927830546)) (node (lf 51129237069845) (lf 7121298999747529801888) (lf 9445881521099734106302) (lf 51129237069845)) (node (lf 1351813) (lf 14564237461) (lf 3547567) (lf 1351813))) (node (node (lf 22541666230281) (lf 11879702697) (lf 9445746397716005191888) (lf 22541666230281)) (node (lf 47830433718291) (lf 12953559213) (lf 16040943847) (lf 47830433718291)) (node (lf 12819095703) (lf 56630687899719) (lf 3195139) (lf 12819095703)) (node (lf 819750800968704162) (lf 1777753) (lf 3424599) (lf 819750800968704162))) (node (node (lf 918828892453707908) (lf 12685041829) (lf 129757540286628) (lf 918828892453707908)) (node (lf 963857191877664914) (lf 69823216705591) (lf 1153052362061512880) (lf 963857191877664914)) (node (lf 123708011454623) (lf 876635) (lf 3178773) (lf 123708011454623)) (node (lf 8560081976655523119240) (lf 15101272217) (lf 3457387) (lf 8560081976655523119240))) (node (node (lf 11879456905) (lf 9076626847213796245654) (lf 1908841) (lf 11879456905)) (node (lf 7969822190145161576584) (lf 1581121) (lf 16577781975) (lf 7969822190145161576584)) (node (lf 1351717) (lf 53331750395977) (lf 3195179) (lf 1351717)) (node (lf 1053944579064430763) (lf 1567303803656044572) (lf 3441023) (lf 1053944579064430763)))) (node (node (node (lf 2483200005) (lf 16040452263) (lf 1008928926708973726) (lf 1884262)) (node (lf 10537312403) (lf 9224227824150620029082) (lf 200118431744044) (lf 10537312403)) (node (lf 85837127663781805736280084) (lf 9445602264933327044768) (lf 9408965512754617893054) (lf 85837127663781805736280084)) (node (lf 30239724216359) (lf 118761350267028) (lf 3211591) (lf 30239724216359))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 9445746396616225063072) (lf 92918464454789)) (node (lf 47832446984211) (lf 1564735) (lf 16040911023) (lf 47832446984211)) (node (lf 35736342749213) (lf 14362935495) (lf 3375365) (lf 35736342749213)) (node (lf 1384489) (lf 5973401673) (lf 3391835) (lf 1384489))) (node (node (lf 1433759) (lf 103366442500244) (lf 57731273252903) (lf 1433759)) (node (lf 10330573011789929414664) (lf 106115691405487) (lf 2023635) (lf 10330573011789929414664)) (node (lf 106113677861009) (lf 1925339) (lf 3424537) (lf 106113677861009)) (node (lf 32438613270563) (lf 1558297154291458074) (lf 3482023) (lf 32438613270563))) (node (node (lf 7674638256168252833928) (lf 12416639145) (lf 7047028777) (lf 7674638256168252833928)) (node (lf 50031738724379) (lf 11806492703664705601584) (lf 17114816747) (lf 50031738724379)) (node (lf 11342749859) (lf 1513262256791060496) (lf 3408183) (lf 11342749859)) (node (lf 90671650296583557193433100) (lf 15101304989) (lf 109961363914776) (lf 90671650296583557193433100)))) (node (node (node (lf 13221568645) (lf 35737416622121) (lf 106390194929471084095537184) (lf 13221568645)) (node (lf 10537345173) (lf 35738222026797) (lf 1941709) (lf 10537345173)) (node (lf 4228128799) (lf 178125984538628) (lf 70927023611969) (lf 4228128799)) (node (lf 56628540203047) (lf 1540282755513507910) (lf 3424585) (lf 56628540203047))) (node (node (lf 900812294115631236) (lf 1532083) (lf 15772475619) (lf 900812294115631236)) (node (lf 100615582834835) (lf 69823350956091) (lf 16040927409) (lf 100615582834835)) (node (lf 53328528777241) (lf 48933166964745) (lf 3482023) (lf 53328528777241)) (node (lf 26940786647049) (lf 53332287234073) (lf 3375457) (lf 26940786647049))) (node (node (lf 5435957261) (lf 1499191) (lf 13208364209916567142438) (lf 5435957261)) (node (lf 88520954929289) (lf 106115691372703) (lf 2056371) (lf 88520954929289)) (node (lf 8264866511433774596240) (lf 6241755205) (lf 3195163) (lf 8264866511433774596240)) (node (lf 10994736881380318601250) (lf 14967070931) (lf 3449251) (lf 10994736881380318601250))) (node (node (lf 10134659219) (lf 101717107875993) (lf 15638257865) (lf 10134659219)) (node (lf 120407060603027) (lf 106115691421873) (lf 16846119099) (lf 120407060603027)) (node (lf 11611218085) (lf 15101206673) (lf 3522871) (lf 11611218085)) (node (lf 8707709976289488486564) (lf 53332690034775) (lf 109962437656616) (lf 8707709976289488486564))))) (node (node (node (node (lf 1204357) (lf 7449468967) (lf 123710025195735) (lf 1523770)) (node (lf 1220629) (lf 864792845495894168) (lf 7449976939) (lf 1220629)) (node (lf 981886983952621714) (lf 106115557105825) (lf 140204310257855) (lf 981886983952621714)) (node (lf 11611185285) (lf 14698569875) (lf 3375425) (lf 11611185285))) (node (node (lf 1122313) (lf 11215908654132681342992) (lf 141302345474257) (lf 1122313)) (node (lf 1220741) (lf 106115557187757) (lf 69826438291503) (lf 1220741)) (node (lf 14966595743) (lf 13758931077) (lf 17248821441) (lf 14966595743)) (node (lf 100617059360931) (lf 9076798002144061571222) (lf 3178833) (lf 100617059360931))) (node (node (lf 24740957888517) (lf 12282388627) (lf 129757943185604) (lf 24740957888517)) (node (lf 118209782145171) (lf 69823350956063) (lf 1153052362330144944) (lf 118209782145171)) (node (lf 53330676293657) (lf 8560226109437932765320) (lf 3293455) (lf 53330676293657)) (node (lf 92919941079177) (lf 14564384921) (lf 3457383) (lf 92919941079177))) (node (node (lf 10805715085) (lf 7010591510958326464662) (lf 8781695141208057757862) (lf 10805715085)) (node (lf 6789122479188201341064) (lf 140200551833775) (lf 17114783975) (lf 6789122479188201341064)) (node (lf 11208532131) (lf 15906611405) (lf 3457321) (lf 11208532131)) (node (lf 129205167055019) (lf 1810525) (lf 3416479) (lf 129205167055019)))) (node (node (node (lf 1089541) (lf 12819226795) (lf 140202833862815) (lf 1638472)) (node (lf 1243006692703223812) (lf 1414163272302936090) (lf 16040943787) (lf 1243006692703223812)) (node (lf 51129237069837) (lf 9445602264933595545776) (lf 9445881521099733975230) (lf 51129237069837)) (node (lf 1368103) (lf 14832672917) (lf 3195205) (lf 1368103))) (node (node (lf 40133852274697) (lf 12953460911) (lf 9445746397716005191840) (lf 40133852274697)) (node (lf 30238650343447) (lf 12953559197) (lf 17114718443) (lf 30238650343447)) (node (lf 14966579351) (lf 179227241021511) (lf 3227907) (lf 14966579351)) (node (lf 1035923583082487970) (lf 53332287348809) (lf 3473751) (lf 1035923583082487970))) (node (node (lf 148437157003280) (lf 12416491669) (lf 129757942939812) (lf 148437157003280)) (node (lf 1253401) (lf 69823216705583) (lf 1153051262549885104) (lf 1253401)) (node (lf 106113677893785) (lf 181426532859980) (lf 3195157) (lf 106113677893785)) (node (lf 8560118005452542083208) (lf 14564270233) (lf 3195245) (lf 8560118005452542083208))) (node (node (lf 14026940553) (lf 9076653869361651826838) (lf 7047274569) (lf 14026940553)) (node (lf 7969822190145161560200) (lf 70922862583857) (lf 16577781943) (lf 7969822190145161560200)) (node (lf 24741763391523) (lf 53331750395921) (lf 3522861) (lf 24741763391523)) (node (lf 1417261) (lf 15101305051) (lf 3473791) (lf 1417261)))) (node (node (node (lf 78582687194285503361908741) (lf 1450033) (lf 1144037465621479582) (lf 2080894)) (node (lf 10537312403) (lf 9224218816401005428890) (lf 1941739) (lf 10537312403)) (node (lf 85837127663781805736230924) (lf 9445602263833815416992) (lf 2105473) (lf 85837127663781805736230924)) (node (lf 56628003282983) (lf 120960373522580) (lf 3227975) (lf 56628003282983))) (node (node (lf 92919001325701) (lf 12953460905) (lf 1892579) (lf 92919001325701)) (node (lf 47832447049751) (lf 35738356244535) (lf 17114718383) (lf 47832447049751)) (node (lf 35736342749209) (lf 15436677319) (lf 3391749) (lf 35736342749209)) (node (lf 57727112241189) (lf 48934106505241) (lf 3195229) (lf 57727112241189))) (node (node (lf 11678236816) (lf 101167016476820) (lf 1612349146718330950) (lf 11678236816)) (node (lf 10330573015638421454856) (lf 106115691405471) (lf 2023603) (lf 10330573015638421454856)) (node (lf 123705863905425) (lf 15705260236) (lf 3473689) (lf 123705863905425)) (node (lf 58827831877675) (lf 14967087323) (lf 3252619) (lf 58827831877675))) (node (node (lf 1204243) (lf 12416639129) (lf 1908967) (lf 1204243)) (node (lf 10404368998033204142098) (lf 11806492703664705601568) (lf 17114816731) (lf 10404368998033204142098)) (node (lf 11611185315) (lf 15101206733) (lf 3424567) (lf 11611185315)) (node (lf 90673421238057828838834188) (lf 14832738461) (lf 117657945423896) (lf 90673421238057828838834188)))) (node (node (node (lf 10000375941) (lf 35737416605737) (lf 106390194929471083827036192) (lf 10000375941)) (node (lf 10268876933) (lf 35738222026781) (lf 1941677) (lf 10268876933)) (node (lf 4228112407) (lf 1646789) (lf 8657838145) (lf 4228112407)) (node (lf 100616656707747) (lf 1540282755513507862) (lf 3490121) (lf 100616656707747))) (node (node (lf 900812294652502148) (lf 1466531) (lf 15504007331) (lf 900812294652502148)) (node (lf 118207768879251) (lf 35738356211759) (lf 15906709681) (lf 118207768879251)) (node (lf 53328528777233) (lf 99135754527523827993837576) (lf 3547567) (lf 53328528777233)) (node (lf 10920940892388331929636) (lf 6510288921) (lf 3440993) (lf 10920940892388331929636))) (node (node (lf 3288604689) (lf 34638307581975) (lf 135805324288167) (lf 3288604689)) (node (lf 119307817394327) (lf 140200686117047) (lf 1859795) (lf 119307817394327)) (node (lf 1335331) (lf 15906513101) (lf 3522845) (lf 1335331)) (node (lf 102816082665643) (lf 14967070875) (lf 3506553) (lf 102816082665643))) (node (node (lf 10403094675) (lf 12953526441) (lf 1908937) (lf 10403094675)) (node (lf 102815008776339) (lf 106115691421857) (lf 2089087) (lf 102815008776339)) (node (lf 11611218085) (lf 1008921229187940496) (lf 3359035) (lf 11611218085)) (node (lf 8707709976289488437388) (lf 69825498701911) (lf 126455112319016) (lf 8707709976289488437388))))) (node (node (node (node (lf 1335429) (lf 7449600047) (lf 140202833862875) (lf 1572928)) (node (lf 15944596496403) (lf 11584834534455803985946) (lf 7315742763) (lf 15944596496403)) (node (lf 1286173) (lf 141300197728433) (lf 140203773386943) (lf 1286173)) (node (lf 1417381) (lf 14564352197) (lf 3440961) (lf 1417381))) (node (node (lf 22541666164741) (lf 97318524526761) (lf 123709890896033) (lf 22541666164741)) (node (lf 1237015) (lf 12685107373) (lf 1648378493627318318) (lf 1237015)) (node (lf 10671579287) (lf 1613957) (lf 141304291655872) (lf 10671579287)) (node (lf 127005875298467) (lf 9076770979996205891734) (lf 3359063) (lf 127005875298467))) (node (node (lf 86321394720901) (lf 12550824099) (lf 129757943185572) (lf 86321394720901)) (node (lf 118209782210711) (lf 34638576148527) (lf 1071986469257216176) (lf 118209782210711)) (node (lf 106113677910169) (lf 8560262142083443753096) (lf 3326223) (lf 106113677910169)) (node (lf 6789194545579406164104) (lf 123709622509721) (lf 3506535) (lf 6789194545579406164104))) (node (node (lf 14026940557) (lf 9076653869361651925158) (lf 9076843046387410583718) (lf 14026940557)) (node (lf 7969822190145161576596) (lf 140200551833759) (lf 17114783959) (lf 7969822190145161576596)) (node (lf 11476983971) (lf 15906480269) (lf 3506473) (lf 11476983971)) (node (lf 129205167022243) (lf 53332555816989) (lf 3359103) (lf 129205167022243)))) (node (node (node (lf 1409359877) (lf 16040452267) (lf 140202699612375) (lf 1753174)) (node (lf 10268876947) (lf 103916399583387) (lf 9224444023324234498218) (lf 10268876947)) (node (lf 33537319477269) (lf 9445602264933595545760) (lf 9445881521099197104318) (lf 33537319477269)) (node (lf 30239321546787) (lf 120960776290500) (lf 3227973) (lf 30239321546787))) (node (node (lf 40134926016521) (lf 11879686313) (lf 9445746397716005126304) (lf 40134926016521)) (node (lf 47830836387863) (lf 12684992669) (lf 16040943791) (lf 47830836387863)) (node (lf 14966841503) (lf 179227241136199) (lf 3252619) (lf 14966841503)) (node (lf 1035927981531660455) (lf 6510288983) (lf 3490135) (lf 1035927981531660455))) (node (node (lf 1302673) (lf 12684927125) (lf 1892455) (lf 1302673)) (node (lf 18143619768329) (lf 69823216705567) (lf 2056439) (lf 18143619768329)) (node (lf 123705863938193) (lf 1794253) (lf 3227927) (lf 123705863938193)) (node (lf 8560118009301034123400) (lf 1008925627905540248) (lf 3309935) (lf 8560118009301034123400))) (node (node (lf 11879587985) (lf 9076653868811560468630) (lf 7047274537) (lf 11879587985)) (node (lf 32437673631771) (lf 70922862583841) (lf 16577650871) (lf 32437673631771)) (node (lf 24741763391493) (lf 53331750363153) (lf 3309873) (lf 24741763391493)) (node (lf 26941055131685) (lf 14832853149) (lf 3506559) (lf 26941055131685)))) (node (node (node (lf 10000343173) (lf 26941189365801) (lf 1843297) (lf 10000343173)) (node (lf 1220755) (lf 9224227823600260169882) (lf 15906726061) (lf 1220755)) (node (lf 6936696433977169445004) (lf 1613893) (lf 8658083937) (lf 6936696433977169445004)) (node (lf 56628540153895) (lf 120960776175764) (lf 3375433) (lf 56628540153895))) (node (node (lf 92919001391241) (lf 12953460881) (lf 1925347) (lf 92919001391241)) (node (lf 10256777044239291965458) (lf 35738356244527) (lf 1144045712696983726) (lf 10256777044239291965458)) (node (lf 18143888220177) (lf 15436792007) (lf 3449251) (lf 18143888220177)) (node (lf 57727649128487) (lf 5973401625) (lf 3318163) (lf 57727649128487))) (node (node (lf 1187857) (lf 103366039732372) (lf 1612349146718330918) (lf 1187857)) (node (lf 10330573015638421438472) (lf 140200686117051) (lf 2056419) (lf 10330573015638421438472)) (node (lf 123708011454617) (lf 5436448837) (lf 3490073) (lf 123708011454617)) (node (lf 10994520702001000833058) (lf 16846135515) (lf 3375481) (lf 10994520702001000833058))) (node (node (lf 1543675923) (lf 106115288719529) (lf 15638257865) (lf 1543675923)) (node (lf 87421711769747) (lf 11806492703664705503264) (lf 17114816699) (lf 87421711769747)) (node (lf 11611185315) (lf 15101206729) (lf 3473719) (lf 11611185315)) (node (lf 90673421238059478307602444) (lf 1008927827197264028) (lf 1245208) (lf 90673421238059478307602444)))) (node (node (node (lf 11074183301) (lf 26941055115281) (lf 123710025212113) (lf 11074183301)) (node (lf 10268876933) (lf 33539064438813) (lf 15906480301) (lf 10268876933)) (node (lf 6375596055) (lf 13490495621) (lf 17249067233) (lf 6375596055)) (node (lf 127004935774371) (lf 1540279456911376406) (lf 3539273) (lf 127004935774371))) (node (node (lf 15944059559941) (lf 1466515) (lf 15772442787) (lf 15944059559941)) (node (lf 100615985504407) (lf 35738356211743) (lf 17248886993) (lf 100615985504407)) (node (lf 53330676293661) (lf 99135754527527676485877768) (lf 3162383) (lf 53330676293661)) (node (lf 10920940888539839889416) (lf 5973286937) (lf 3490145) (lf 10920940888539839889416))) (node (node (lf 5436088337) (lf 170428463505446) (lf 135805726941351) (lf 5436088337)) (node (lf 119307280507017) (lf 140200686117039) (lf 1859763) (lf 119307280507017)) (node (lf 2617548835) (lf 14027432077) (lf 3359011) (lf 2617548835)) (node (lf 102815948431523) (lf 14698569883) (lf 3539321) (lf 102815948431523))) (node (node (lf 10403111059) (lf 12953526425) (lf 1908905) (lf 10403111059)) (node (lf 120409073868947) (lf 141300197744829) (lf 1720445434923434078) (lf 120409073868947)) (node (lf 11342749829) (lf 1761491) (lf 3391803) (lf 11342749829)) (node (lf 4228259887) (lf 69825498701855) (lf 1376296) (lf 4228259887))))) (node (node (node (node (lf 1335443) (lf 11879702695) (lf 140202833862871) (lf 117661166649416)) (node (lf 15944596496389) (lf 1414164371881812010) (lf 7449960491) (lf 15944596496389)) (node (lf 18143888236565) (lf 106115288670369) (lf 9445881521099734106334) (lf 18143888236565)) (node (lf 11611185285) (lf 14161584277) (lf 3522881) (lf 11611185285))) (node (node (lf 40133852209157) (lf 106114751783081) (lf 123709622460577) (lf 40133852209157)) (node (lf 30238247673875) (lf 12685107357) (lf 1648386740300103726) (lf 30238247673875)) (node (lf 14966579355) (lf 1630279) (lf 3162371) (lf 14966579355)) (node (lf 127005875364007) (lf 9076798002144061472918) (lf 3408215) (lf 127005875364007))) (node (node (lf 918820095555379332) (lf 12550824083) (lf 127558517031076) (lf 918820095555379332)) (node (lf 819742003801809042) (lf 34638576148511) (lf 1153052362329948336) (lf 819742003801809042)) (node (lf 123705863954585) (lf 876621) (lf 3490065) (lf 123705863954585)) (node (lf 8560118009301034123428) (lf 15101272265) (lf 3539303) (lf 8560118009301034123428))) (node (node (lf 10805715081) (lf 9076653869361651925142) (lf 9076870068535266164902) (lf 10805715081)) (node (lf 7969822186296669536392) (lf 9371806279240076607646) (lf 17114783927) (lf 7969822186296669536392)) (node (lf 8338730055520019054755) (lf 1712209) (lf 3522857) (lf 8338730055520019054755)) (node (lf 1053937981860438178) (lf 53332555702301) (lf 3383707) (lf 1053937981860438178)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 140202699579551) (lf 1835104)) (node (lf 10268876947) (lf 9224227824150620029098) (lf 200118431989804) (lf 10268876947)) (node (lf 51131384569877) (lf 9445602264933595480224) (lf 9445881518900173848766) (lf 51131384569877)) (node (lf 56627600613411) (lf 120960776290452) (lf 3293509) (lf 56627600613411))) (node (node (lf 40134926082057) (lf 12953460909) (lf 9445746397715736690848) (lf 40134926082057)) (node (lf 47832447000599) (lf 864795044787617948) (lf 17114718439) (lf 47832447000599)) (node (lf 1318945) (lf 127008023060679) (lf 3350935) (lf 1318945)) (node (lf 1035927981531652258) (lf 53332287348761) (lf 3539287) (lf 1035927981531652258))) (node (node (lf 1433745) (lf 103366442500260) (lf 61029942616103) (lf 1433745)) (node (lf 10330573015638421454868) (lf 106115691405495) (lf 2023651) (lf 10330573015638421454868)) (node (lf 123708011454621) (lf 1925325) (lf 3375385) (lf 123708011454621)) (node (lf 8560118009301034107016) (lf 1794139) (lf 3342703) (lf 8560118009301034107016))) (node (node (lf 14027202705) (lf 12953526455) (lf 57731273269289) (lf 14027202705)) (node (lf 32437539397651) (lf 11806208975238779502624) (lf 206716776808536) (lf 32437539397651)) (node (lf 11342749859) (lf 1513254010118275088) (lf 3359031) (lf 11342749859)) (node (lf 33538393350181) (lf 15101305037) (lf 3539327) (lf 33538393350181)))) (node (node (node (lf 11074084997) (lf 35737416622125) (lf 106390194929471084095537232) (lf 11074084997)) (node (lf 10537345173) (lf 1548349) (lf 15906726061) (lf 10537345173)) (node (lf 8117414157133615939732) (lf 178125984563269) (lf 8658083905) (lf 8117414157133615939732)) (node (lf 56628540137507) (lf 1761367) (lf 3408201) (lf 56628540137507))) (node (node (lf 900803498022609028) (lf 1499315) (lf 1859747) (lf 900803498022609028)) (node (lf 87421443301523) (lf 35738356244511) (lf 16040960177) (lf 87421443301523)) (node (lf 35736342732825) (lf 1646665) (lf 3457285) (lf 35736342732825)) (node (lf 57727112241161) (lf 6510288969) (lf 3342687) (lf 57727112241161))) (node (node (lf 2214731789) (lf 103366442385556) (lf 1612345848116068390) (lf 2214731789)) (node (lf 84122774184073) (lf 106115691372719) (lf 2056403) (lf 84122774184073)) (node (lf 123708011454609) (lf 6241787981) (lf 3522841) (lf 123708011454609)) (node (lf 10994736874783114616866) (lf 14832853147) (lf 3424633) (lf 10994736874783114616866))) (node (node (lf 1812111379) (lf 106115288719513) (lf 15638257833) (lf 1812111379)) (node (lf 102814874558611) (lf 11806492703664571285536) (lf 16846250171) (lf 102814874558611)) (node (lf 1351843) (lf 14027399313) (lf 3506487) (lf 1351843)) (node (lf 103915728511147) (lf 1826911) (lf 1277980) (lf 103915728511147)))) (node (node (node (lf 13221666949) (lf 35737416605713) (lf 141302345490653) (lf 13221666949)) (node (lf 1253525) (lf 35738221912093) (lf 1957999) (lf 1253525)) (node (lf 10805829783) (lf 13490495621) (lf 17249067201) (lf 10805829783)) (node (lf 100617059377319) (lf 9076798002144061571270) (lf 3195211) (lf 100617059377319))) (node (node (lf 42332338626565) (lf 12550856883) (lf 15637979301) (lf 42332338626565)) (node (lf 118209782161559) (lf 69823350956087) (lf 15638077617) (lf 118209782161559)) (node (lf 35736342700049) (lf 99135754527527676485861384) (lf 3211535) (lf 35736342700049)) (node (lf 10920940892388331929608) (lf 15101272279) (lf 3514795) (lf 10920940892388331929608))) (node (node (lf 5436219409) (lf 170428463505430) (lf 9076870068535266394310) (lf 5436219409)) (node (lf 88520954912905) (lf 140200686117023) (lf 1728691) (lf 88520954912905)) (node (lf 2885984291) (lf 14832738501) (lf 3375401) (lf 2885984291)) (node (lf 129204227498147) (lf 16846119067) (lf 3187075) (lf 129204227498147))) (node (node (lf 14161240211) (lf 12416524441) (lf 15638012073) (lf 14161240211)) (node (lf 981871590655615122) (lf 106115691389089) (lf 1720445434923434046) (lf 981871590655615122)) (node (lf 1384613) (lf 1794259) (lf 3506491) (lf 1384613)) (node (lf 7449485359) (lf 69825364418591) (lf 1409068) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ca30ac31b0719 0x106230bc3ad0776 0x161a1fcc3e507f2 0x14b429545878a76) (w 0x178429f452b8002 0x14b6000804b0a52 0x10c077c0ef01da 0x1612088c1130222)) (q (w 0x18662eb81138bb2 0x160c30dc5e70add 0x17062f385c08c3b 0x187e24d81850889) (w 0x14be025852f0a89 0x12dc0dd81690889 0x182225bc2130972 0xdf41cf44b988da))) (q (q (w 0x181e1da86068a8b 0x16a2304c19508a9 0x17642b946218bb2 0x188e1fd84188ae7) (w 0x1896092807d018d 0x17922ebc5d90bad 0x14ec2bc45e58bce 0x189e1be83a48af3)) (q (w 0x111a2dec5bf0b79 0x94a1c2c4db070a 0x4a4064462989a6 0x167a315c26504d2) (w 0x12c1a5853f0bc2 0x15bc2f3854e8c5b 0x3fe09380fe8adf 0x16e2317c61b0abd)))) (q (q (q (w 0xe0404046318bca 0x18ce04780088103 0x9422b4c5e10ad1 0x18de11e8635811a) (w 0x156231cc0950101 0x13941d145598bc2 0x10dc31983908c77 0x14d42dd463389b6)) (q (w 0x16ee1bf838e8a6b 0x180a31ec23b049d 0x89c029463f853a 0x156e29d855a8c83) (w 0x14a321c2d704c5 0x90413146458242 0x134c13546478336 0x67c32182d704d7))) (q (q (w 0xb4e16980528c87 0xe42324c31b088d 0x186417b464b8702 0xcbc27483a48c33) (w 0x193e0b982548c9b 0x99a328c20b00a5 0x58c0e74653859e 0x12140ec4655839a)) (q (w 0x19420ecc1f103ea 0xa4414981218242 0x7d61fd850083e3 0x184a169c2d105a5) (w 0xafc148848589ea 0x5fc12946518562 0x196615282908caf 0x11122cfc59f0695))))) (q (q (q (q (w 0x13b4133465b886e 0x197e18d84428cbb 0x14a330c2c904bd 0xe42331c2350456) (w 0x10d42214665813a 0x113c27f46678926 0x2f4029466984ba 0x60419284468cd7)) (q (w 0xc6c23a84468cdb 0xc841c6466f8866 0x16962f385a48ce3 0x19ce0ca846f0379) (w 0x119233ac19504b9 0x10cc274832f08ea 0x19e61de84ee8cef 0x111a33dc3b709dd))) (q (q (w 0x16fc2aa431f863e 0x33c33ec5db0aab 0xb1412e467f89de 0xa6417842c58322) (w 0x1a0e0b681c08d03 0x712342c19b04c9 0x11dc22240d981b2 0x1a2601780d48d0f)) (q (w 0xac4132468b8272 0x1a3e05f82668d1b 0xa6c348c13705e5 0x1a5606182688d27) (w 0x6fa089c1130ac1 0xacc0ca86750c5e 0x1a6623984448d2f 0x9521b0c3610891)))) (q (q (q (w 0x9ec127469b830a 0x17642b0469d82fe 0x186630c84ee8ac3 0x99234fc51b027a) (w 0x14e42b146a18342 0x40e09381028a73 0x12a2b1c09f04a1 0x14ec2ab453f8a7e)) (q (w 0x15462ec85508a77 0x93a2abc3b90d15 0x2bc12f468b8552 0x1a960cd862a8d47) (w 0x1a9e05580a70a59 0x95a354c4cd04c9 0x137c1c846ab8556 0x20c06a46ad84a6))) (q (q (w 0x98c0e182528d5f 0x99c10786448d63 0xdb419e420f84d2 0x8e415282548c8b) (w 0x1a8c30e82f28d67 0xd2e2d0834a8d6b 0xda2d0c27b04ad 0x37e033801501be)) (q (w 0x16a2321c2750c85 0x174c2c645358a6a 0x177c29380008b1b 0x122e24581e68a4f) (w 0x14322d4c0230379 0x1902286c50f099a 0x12e42fc42318462 0x11c423585fa8973)))))) (q (q (q (q (q (w 0xac433a44b98972 0xb6416b80528a1f 0x17ee00c84468bf3 0xe861d084d1074d) (w 0xe9e24d817b0895 0x142a320c49b0895 0x99a35bc3d507a6 0xa3a35cc4ed018a)) (q (w 0x179c2bd41dd83ba 0x16062c485808af7 0x6f20efc1df03f1 0x14a400046bb832a) (w 0x13a4197845e8003 0x836106848a8a53 0x4a088c29d0221 0x14cc009448b8a62))) (q (q (w 0x4e29b80128a63 0x12a299c5410095 0x150c02545378a7a 0x1862a380608097) (w 0xf420b0c55d02c1 0x172424443d18b62 0x5862f381608913 0x4a29ec5d10b85)) (q (w 0x174424440138ba2 0x15062df859a8913 0x1822a1c5bf0b59 0x178c2be40618b7e) (w 0x14c62f185308a8f 0x16621e8c5e307a1 0x16242b5455d8bb2 0x159e2c485668ad7)))) (q (q (q (w 0x152a29bc5df0a6d 0x17842c5454b8bc2 0x16262f085b28afb 0x22c5c5e10b95) (w 0x17842cf40018bc2 0x164e2e985928b33 0x163a2a6c5d30a99 0x16d4025458f8b6a)) (q (w 0x166e07e80088097 0x118e23184cf08cd 0x1c2233c4df0725 0x166c14840318062) (w 0x10d4270459f89f2 0xe8c27483328b5b 0xedc2f845b18742 0xef42f945b38776))) (q (q (w 0x181c2f845b58762 0x135c1c745b58b6a 0x1041b680608b7f 0x6340b581bc8083) (w 0x64410a81be80c3 0x150c1ce45c38d4e 0x15bc33045c98aee 0x86c340456f81a2)) (q (w 0x174611d80088b97 0x5ce11d8173049d 0x3520b0c1d102c1 0x6f20e8c0290282) (w 0x164c19545d38316 0x1e406445938a66 0x176615c81f480f3 0x177e0c580a504d9))))) (q (q (q (q (w 0x14022f0c2b90d25 0xb6433145e3859a 0x17c615c85008bcf 0x11820c1c18304ad) (w 0xff42f145f3893e 0x86415a82f087fb 0x4cc15b82f28bc7 0x1a0610981ba8c0f)) (q (w 0x95412b82370505 0x8dc13782508d27 0x1afe01781bc8d7b 0x6fa15cc2b90b95) (w 0xbca007c1bb001e 0x93a360c29b027a 0x352361c23704de 0x70209ac029026a))) (q (q (w 0x50c17946c5843a 0x7040ae81be8d8f 0x1b2e09982f28d93 0x14ca366c4370891) (w 0x6340dd46cf827e 0x9434146d182d6 0xc4c2f3830c8d07 0x4fc17b45e784de)) (q (w 0x15b411146d38442 0x1b5e16484fe8dab 0x1182345c1850d15 0x10ee275843b034a) (w 0x6fa36cc5690a7d 0x12b426346db84b6 0x1b76219861e895b 0xe0e1c1823d09c1)))) (q (q (q (w 0x98236fc1890011 0x10dc30f46e18b92 0x1b8e0c286408c3f 0x1a9a372c2110351) (w 0x6fc0b686e7843a 0x654339806104c2 0x13f2339c02f08de 0x6540df44fd87f6)) (q (w 0x1bae26d83908dd3 0x14b2376c31b088e 0x59a377c0ad0152 0x69c33546f183ca) (w 0x9dc2fc826504ce 0x9404380d48de7 0x21e29e8574804b 0x1bd60ca867508b2))) (q (q (w 0x194a346c18b0d19 0x14643634653847e 0x1bde0b281e68d8f 0x1bda0eec24503b9) (w 0xc9400446f78412 0x16860bf85a08df3 0x16c237dc3b70d3d 0x119237ec0a507ee)) (q (w 0x8ec37c46ff8866 0x1c0612986ad047a 0x654370c3290dc1 0xd7e1af844a8e07) (w 0x1a92225c5e503e9 0xe62352c23b04e2 0x114c2e287058a86 0xbd60a182f48e0f))))))) (q (q (q (q (q (q (w 0xe6a384c31d0cc9 0x1c362bb870b8a86 0x1c02387c16904a9 0xe62388c09f030a) (w 0x740e545358a6a 0x14d420b401d802a 0x1c4e26883908a6b 0x1c562198437035d)) (q (w 0x14ec2b386db01a5 0x140431884188db7 0x2bc1d986e08c63 0x31e09580c68dc3) (w 0x10cc33b86e50a51 0x2de05b80e28a53 0x10e6254843908c1 0x19de119827b038d))) (q (q (w 0x1bca36ec4730db9 0xf0c31346e589d6 0xa0a379c0bf09da 0x1c5e12a82530552) (w 0x18d611e827d0c69 0xd8231ec1770c79 0x13e41a9436186ca 0xbc1dc80d486cb)) (q (w 0xeac1fd87068773 0x9ac13147078652 0x9ae11c865884c7 0x19660c081710011) (w 0x72a34ac2430d29 0x3a238cc1c700d2 0x32238dc0e5002a 0x50c1dc4125824a)))) (q (q (q (w 0x14c06082668773 0x1c7e11e80088e3b 0x90e12185f90e39 0x220f3c20b03cd) (w 0x1af2105c38f012a 0x5fc324471d8556 0x6060c081ce8e43 0xb0616084a309fd)) (q (w 0x1a1203ec07d0249 0x5f400441258482 0x9a4094826482fb 0x1a161b6833e8253) (w 0x72a1b6c36d0835 0x14a391c719006e 0x1bfa35cc5f90d72 0x13b403e46ff88ee))) (q (q (w 0xb3c11f826480fb 0x68427586fe8e4b 0x167c0f382928e4f 0x91c003800306a2) (w 0x65437040fd81fa 0xa4e18d839083cf 0x77a1a8c0670071 0x13dc1b241df82ea)) (q (w 0x167e276869486cb 0x1bc228cc5190bb1 0x10cc34c4245848a 0x3f627c80fc8bb3) (w 0x14a20efc49703bd 0x11fc390447588ea 0x10609d80408a53 0x912003c0070d49))))) (q (q (q (q (w 0xd40714245887a 0xf2c37546958502 0x17ca34cc65f0636 0x9dc13345f38316) (w 0x126424983528d4b 0x1c8624984448de3 0xa3a394c4d50a15 0x78e27b82d103c6)) (q (w 0x952168c04b0b99 0xd6c261472b82ee 0xc94233435b8992 0x1cbe11c82508e5b) (w 0x115a398c2c904b9 0x13bc2ea87338b82 0x11bc0ca83290762 0x191601686448e6b))) (q (q (w 0x1cde24b849d06a5 0x93a39cc0a704c1 0x5fc33b424f84e2 0x27c380467788fa) (w 0x1cf603a82608e77 0x1c7239fc4ed0a89 0x614359471d8142 0x1b0615986c08e83)) (q (w 0x1a3a3a1c4cf02cd 0x64c0df468f89da 0x8dc13982508e8b 0x8dc13982528e8f) (w 0x5960b281a88e93 0x1d2e130862f0379 0x2204bc0970d55 0x5dc0c486ab8702)))) (q (q (q (w 0x52e0a583088e9b 0x1f6132807d04c5 0x436087810d0831 0xe62087c27d0ac5) (w 0xf0c39d45638652 0x1c361fd870c8e9f 0xd1e24783470921 0x17dc1f983ed06a5)) (q (w 0x10641ab841a891f 0x124618d839486af 0x18523a8c49b0bfd 0x1bc0e647538782) (w 0x19b439141cd80d6 0xe3a3aac4330cb2 0x1d5200fc38d003e 0xdf43a9475588ee))) (q (q (w 0x31e063839e8ea7 0x34a3abc1630351 0x10dc270411b8236 0x1d6e19083528eb3) (w 0x16b43ad475d888e 0x130403784c28ebf 0x5440a2805280df 0xc940c38448828b)) (q (w 0x13cc20685108ec3 0x199619286648ec7 0x112233dc4710cf5 0x28c0044497892e) (w 0xe23b3c0950ecb 0x149c2a44769802e 0xdb609d836c8a4f 0x1b7a0ebc6d903ad)))))) (q (q (q (q (q (w 0x1b66129854982ee 0x1a7a17bc21b05ed 0x17b234fc29f0436 0x195a382c3290e0a) (w 0x16f42ed476b813e 0x9e411b876a8edb 0x5760ae84568ed7 0x106a03ac0750739)) (q (w 0xa7c17b405f80be 0x1a623b8c13d0edf 0x19c107469988f6 0x13b405f80e701ca) (w 0xc6c23d834080cf 0xd5c1fc862c841f 0xa9615285fe8683 0x17fc14cc2990c05))) (q (q (w 0x16e02d805e87f3 0xbc202fc75b0725 0x9723b9c21b053e 0x65439842038406) (w 0x60e04d81828eeb 0x158a37ec6fd0a01 0x5a42d443ab8756 0x4f414f82f28b53)) (q (w 0x8f404682528eef 0x1dee26e82528ef3 0xe4204ec09d0c65 0xc6c337877d8e9a) (w 0x13e427b805e8eff 0x8c0e4405f89ae 0x1e0624d84ca8393 0x1e0e30082710bf9)))) (q (q (q (w 0x13fa32dc1770cb5 0x186c2f287310be6 0x1e1615286028be7 0x3aa350c4eb0d41) (w 0x743914787806a 0x1e2601781be803b 0x1b3a039c0730a55 0x177c06946cf8266)) (q (w 0x89611280528bbf 0x25a0b2c20902c9 0x13943b1409784fa 0x1d8e0d884b88413) (w 0x19ea34ac1510d29 0xf2c384467b8a36 0x1c161d887048e13 0x1972359c1790d65))) (q (q (w 0x9c4350465d84e2 0x183405f85f48d43 0x26c0c482528f17 0x123410881ac8137) (w 0x75a0d6c1e5048a 0xe320ebc21b0442 0x135c27b84f90eb6 0x860108008848b)) (q (w 0x1bb23c6c1a304c5 0x1c8204ec649013a 0x24c0044721886a 0x7c1054093803e) (w 0x186c37e86608f1f 0x153c06746fd8bca 0x24e049838e8f23 0x1a8a3c9c0a10e81))))) (q (q (q (q (w 0x13e43ad47958c36 0x13e627c84e08f2f 0xdc2221c4990885 0x1a8a1b8c5370b46) (w 0x1c3605783af0e1a 0x111c37684370ecd 0x1e6618d847f02fe 0x188a3cdc1790505)) (q (w 0x9cc34743af875e 0xf6c07f4623846e 0x30e061865c81ff 0x58227ac4f50c05) (w 0x18020b5c16b031e 0x1e6c128465d8566 0x5e4127479b84aa 0x64c3774179846e))) (q (q (w 0x71a127c6c9037e 0x1d6c22146ef82e2 0x1c6411281c68887 0x7260e480d2844b) (w 0x12040bd831b0c81 0x1906057860c8903 0x129a365c2bd0d95 0x46408d42d185a2)) (q (w 0x8dc13782648233 0xca423584568237 0x1e7623e81ce8e33 0x47c064479f82fe) (w 0x1e862a4866e8193 0x19d21fcc3f90c09 0x8dc06147a38566 0x1e0623e87808187)))) (q (q (q (w 0xe6c1cc80b30b25 0xa1c10084fe8b27 0x9c432b42018596 0xc7400442cb846e) (w 0xc761c783950702 0x1e5a27fc3770991 0x8ec32744f789ee 0x195e23787888c9f)) (q (w 0x112237ec2c90df9 0x1dee19281890ef6 0x1a1a081c3db0205 0x65438c46878866) (w 0x1cde39b86cc8f13 0xa222e1c0610b85 0x139428440ed81da 0x1e9611c869c8f2f))) (q (q (w 0x18e2394c4cf0e51 0x11ec32f4639847a 0xc6c1e5809c8f4f 0xdf41e1838e813b) (w 0x1bbe0cd86ee8f53 0xb4a0c0c0330301 0x1eae1868313046a 0x36e0a280db0c85)) (q (w 0x125e0c28435092d 0x132a35dc02f0d75 0x18423d6c23308fa 0x1134199447388e6) (w 0x12d622684b48667 0x184219ac44d0669 0x117430844338866 0x12be257861088bb)))))))) (q (q (q (q (q (q (q (w 0x184222fc45f0c21 0x1184308446588ca 0x118e231861088c3 0x6aa0d7c44d035d) (w 0x11e430841ab889a 0x13ae275861088f3 0x184223bc4770c21 0x138c30844e989d2)) (q (w 0x116e22d861089c7 0x18420d0c1a10c21 0x12c430844a98952 0xcbe19786108963) (w 0x18420d2c1a50c21 0x69c308419d833a 0x19363268610834f 0x12e2337c66f0c21))) (q (q (w 0x10ec30844b9889a 0x1b9637286108877 0x18422ecc5d90c21 0x11d430844398872) (w 0x1b7636e861088eb 0x184237fc6ff0c21 0x11343b147558eaa 0x1dfe3bf86108ec7)) (q (w 0x1842393c7270c21 0x11340d646a18d42 0x11362f98610835b 0x18422f9c7a10c21) (w 0xb7428646118d0e 0x31c1d246878966 0x1e861e0839e818f 0x4d401785c301a1)))) (q (q (q (w 0x6a209ac5670a76 0x13a427041a9840e 0x7bc0df45c386fa 0x1b402941ef837a) (w 0x1b61868207023e 0x98a02ac05500a5 0xc04118811f817a 0x17e418843018502)) (q (w 0x1ec616982908f5f 0x4c615b813105e5 0x1932232c33108c9 0xf0c033464d8782) (w 0x9cc11b809a80cf 0x1ece23886788137 0x1ed62f980950efd 0xe123dbc38904a5))) (q (q (w 0xe4a3dcc3810a92 0xe1618d86ed070a 0x38a376c4370011 0x1a540a285f90d62) (w 0x1a5611b82730c86 0xc42358c3cb0efd 0x1a1c2868145096e 0x5443c344b78e52)) (q (w 0x5bc13d825282a3 0x11ec32446878476 0x8dc13782528e53 0x8dc13882528eff) (w 0x67c06c86428f0f 0xf2c31940d9828a 0xb2422646338636 0x158e1d88562889b))))) (q (q (q (q (w 0x116622c808704c1 0x183a1afc36306bd 0x53c30743c7878e 0x1486290860e829f) (w 0x183a1e4c3c90c1d 0x53430745238a46 0xfc61f8860e829b 0x183a28ec51d0c1d)) (q (w 0xdcc30743ef87de 0x107e20f860e86e7 0x183a203c4070c1d 0x102c3074405880a) (w 0x1026204860e8817 0x183a20ec41d0c1d 0xdd430744218842 0xde61bc860e86eb))) (q (q (w 0x183a213c4270c1d 0x108c3074425884a 0xf161e2860e8847 0x183a1dfc3bf0c1d) (w 0xfac307415582aa 0x100e201860e87d7 0x183a0a4c1490c1d 0x55c3074147828e)) (q (w 0x54e0a9860e82af 0x183a218c4310c1d 0x10ac30744298852 0x10b6216860e8857) (w 0x1042217c42f0c1d 0x10542094411882a 0xdee20a837a8827 0xfd21e6c4150799)))) (q (q (q (w 0x10540ac43f5882a 0x105620a852482b3 0x5421d3c47d074d 0xa6c09841518502) (w 0x36614080d88263 0x1aea1a6c34d0885 0x8640eb444388de 0x198c25884c883af)) (q (w 0x10c4091815700a6 0xcbc3d041238852 0x11e4219865e865f 0x14961e387b48853) (w 0xe361e983d90719 0x1de21ecc15501c9 0xbe40e3460f82fe 0x5fc34e86a10342))) (q (q (w 0x187a0e3c23708ee 0xf7c270461f88fa 0x55c2fc43dd87ba 0x6842cf833087bf) (w 0xdcc21846a18e4e 0x58e0b181aa8863 0x9dc13486a505ae 0x1aee09b876e85af)) (q (w 0xcba393c09f0c9d 0xc3a197c4e906fa 0x13823b7c157046a 0x18523bcc23709d6) (w 0x1d7230ac37f07d6 0x9f4072475d8e42 0x101c28547a1813e 0x18bc12e47b589ca)))))) (q (q (q (q (q (w 0x131a317c1950886 0x109c3d747bb86f2 0x854373442786f2 0x110c32b806102da) (w 0x3fa373c195005e 0x3fe3c9874100f6 0x1e4e0a4815700a5 0x4823d7c0df0625)) (q (w 0x18e0fd81f900c6 0x1732090c407073d 0xa7c348458f8b1e 0x2de01c80b68d23) (w 0x98a3dec3790991 0x198c0b185f90182 0xa3a060c22b046a 0x44c32b47bf85a6))) (q (q (w 0x1e8c30e85ca8227 0x9fc30745cb8566 0x23405c86948c1f 0x72c11481ae811b) (w 0x1401981810136 0x1c82002c17f04fe 0xacc35a403382fe 0x72e29184268303)) (q (w 0x31a114c47f0c91 0x1992213c4df047a 0x3ec029461d8786 0x207dc2470f62) (w 0x97c12e80a7031a 0x91e11086e8814f 0x7be0df81ef0445 0x4ec1ac80890915)))) (q (q (q (w 0xdac1ab803f082e 0x7541a38488807f 0x434084828903b2 0xf61f4803d0916) (w 0x176318805d082d 0x15a42c5803d0b31 0x16420d403d8b12 0xf94044801300ae)) (q (w 0xfc18b805d007a 0x127c2be854b0002 0xc9c19584630b22 0xe6c05885930732) (w 0x16042b585430b7a 0x17bc2f685eb0bca 0x6d40d981b703ea 0xfec1d6846908e2))) (q (q (w 0x6540c585150e1a 0x112a009c18d0322 0x5fc314403d8a2a 0x17d437f827f013e) (w 0x4c19384510bfa 0x150c12e83990316 0x7d42f785ed0af2 0x1c3401e85d509de)) (q (w 0x4e1fd83ad0a2a 0x984277844f09f9 0x18842bc85d50bd2 0x14541cd85af0b4a) (w 0x201ec3fb075a 0x6e4111816d00c2 0xfe11381448003 0xc2202bc27d0295))))) (q (q (q (q (w 0x3f437840598466 0x182c32f85f30936 0x175427787b308d2 0xf41cd84330b4a) (w 0x17f408785f5015e 0x181411c82a10d3a 0xfec1d685150c06 0x4e00982c9057e)) (q (w 0x14a01ec28100b1 0xe1202cc153028e 0x1394090405d88fe 0x1042044c3bf06fa) (w 0x38434a410987a6 0x9e423e81cf01ba 0xd43ce40dd860a 0x8cc01e80e18bf2))) (q (q (w 0xf606e80db04f2 0x17e413180d704a5 0x9e418081c5006a 0x19ac07240db846e) (w 0x3760a2827902a2 0x73c00d84bd0061 0x35c11880530012 0x66c13c80b9017a)) (q (w 0x36c0cf80dd028a 0x234004401b807a 0xf413c801b0e36 0x36c0cf81450336) (w 0xc601f80d88037 0x9e411980e10621 0x98a00dc0310036 0x9e40e180350bf2)))) (q (q (q (w 0x51407140318036 0x2e404782790c86 0x5f40b8801a806b 0x3aa01ac01b006a) (w 0x47a01ec1550792 0x5c004403f85b2 0x6c01a80310172 0x20200dc01b02e2)) (q (w 0xde40384031811e 0x148c3c98310806b 0xd141e0833480e3 0x35e1e483d8811b) (w 0x83a06cc12d0211 0xdd41e38525066a 0x37621b822881b7 0xbc2070c1690ba5))) (q (q (w 0x198a084c20503fe 0x1b4185410d8292 0xc34086830a80db 0x11c435f410d8a46) (w 0x3400881bc823f 0x4861f583528023 0x152412a412d87de 0x51e11d871e8277)) (q (w 0x1a9a0a4c6250b61 0x16c2013c0270056 0x97a0a5c37d0786 0xaec1014151857a) (w 0x5f61e3861482a7 0x6361be83bf071d 0x49e1ed81270821 0xf320c8c4f70ebd))))))) (q (q (q (q (q (q (w 0x67e1c9839506fa 0x39a06ec17101b9 0x1bf2073c0e506a2 0xefc2a24171877e) (w 0x14ac05985328367 0x5c61be8170836b 0x178a0dbc22f0bfd 0x44e10c81930226)) (q (w 0x68635081a10ea9 0x2b4280870b0bd9 0xa1a0e1c3b507fe 0x19540d741c58592) (w 0xdec0e6804f00d6 0x17fa0e6c4c906b6 0xd8c1a9417b82f6 0x756149849106fe))) (q (q (w 0x118a0bac1750bfd 0x10e425484e90662 0x8bc151830e83b3 0x1fc03d839283ff) (w 0x1fe27681b280f7 0xc7a101c4970bfd 0x17fa102c18908f2 0x149c0454223830a)) (q (w 0x1caa008c0110e7a 0x2bc130408b8476 0xd4a113c5c70af2 0x5f43a9866707de) (w 0x182c306847b0636 0x1822118c3bd045f 0x976236855f0b82 0x17fc26680ff04d5)))) (q (q (q (w 0x1b9c30183a50b62 0x98439882b1014a 0x18242e385790cea 0xdf404483bf0c26) (w 0x6542fa825d0c1a 0x8bc19b833308da 0x8be02586d481ff 0x654236822708a9)) (q (w 0x17542e08454844f 0x9ae0ca846d04bf 0xc5422484dd0e2d 0x8bc0e886850106) (w 0xbc0d885ff0ea2 0x110c0fe81690dce 0x2ac0ca82590cae 0x1bc432d87648157))) (q (q (w 0x11ec14986b7012a 0xdf43a984e50782 0x2ac30686130c16 0x150433a82610562) (w 0x171c2e2853b0af2 0x1824289851b0a2a 0xeec12e826b09de 0x11b42fa822701fe)) (q (w 0xa4c19940ab832a 0xf0c1be84e50c4e 0x1a641c686f081ff 0x158c30583cb0636) (w 0x3fc30684b707ee 0x1814309827d013e 0xac4052819508da 0x15e42a1867504c2))))) (q (q (q (q (w 0x146c28a85c70b8a 0x11b427786090a26 0x74612e80ab032a 0x25c02b81690d01) (w 0x97c0e840578556 0x182204bc19508da 0x74623685750a7a 0xdf414942278cea)) (q (w 0x8be306860b013e 0xeb41db83a90156 0x15243564097812e 0x17fa12fc27d013e) (w 0xafc309426b8e6e 0x9e604b851d044e 0x12cc1a980590861 0x16ec26885090956))) (q (q (w 0xc202cc3c9071e 0x2412a80a5051a 0xec40f2843f0e06 0x1bc4305848d0982) (w 0x183404b80db064a 0x107411c80ab013e 0x142428684cf0e26 0xfac1f783530956)) (q (w 0x184c27a860300b2 0x9e415882bf0566 0x2ac04f80970792 0x182c19486f48063) (w 0x25c236803101b6 0x9740de40318c1a 0x1c0401e81690046 0x65423683c9013e)))) (q (q (q (w 0xc430280ab04fa 0x1c243194031812e 0x294130405989b6 0x84c0df802301d2) (w 0x89c12e82b10622 0xc41e2819508da 0x2ac13e809702aa 0xafc30240db83a2)) (q (w 0x36e06d8613044e 0xe7c052832708b1 0x143a074c4e50c76 0x3a426b87b503a2) (w 0x2ac1e2819508da 0x25c01880db080e 0x3a619b822e81b7 0x98405283a10666))) (q (q (w 0xc41e28397032a 0x7460e880ab012e 0x2ac0f2c09f0319 0x25c0e8841f0062) (w 0x1cc4309403181b6 0x2ae10e82d0812f 0x1e8206dc5210c09 0x2941e4860502aa)) (q (w 0x186c3d1819504c2 0x19042fa41d18baa 0x184c06d850d080e 0x1e8c018849f03a2) (w 0xac40ca82610e62 0x36e2ea861b0cea 0x175430d8195012d 0xd9c24c84c6812f)))))) (q (q (q (q (q (w 0x13c420d866306a6 0x14343cb83f7081e 0x4e430682090a3e 0x25c2fa80af0776) (w 0x176c2de8031093e 0x19d4158819504c2 0x181406d85d50c36 0x7462ea861b0f46)) (q (w 0x16e014805b0db5 0x186c3d1851f0c09 0x7bc14542098baa 0x121c1b780f3005e) (w 0x15b42d185590692 0x12c29b853f05a2 0x159c20d835700b6 0x202dc195058e))) (q (q (w 0x14fc0df81bd0ada 0x16c0a080cd0096 0xeec104850d07ee 0x15ec018849f0e72) (w 0x176c2de85dd0ace 0x98439882c50f46 0x186c33a82c70562 0x11b40ca85d501b6)) (q (w 0x1cc430985f503a2 0x60ca85d50c36 0x60c39386350011 0x44202dc27d0552) (w 0xa2c0f9812f0216 0x44243848301c6 0x584055821d0046 0xb142bd81bb037a)))) (q (q (q (w 0x29433a82c70e62 0x32c0ca861b04c2 0x1e243054011853a 0x3fc380860d0796) (w 0x16c2ff801102d2 0xc4302827d013e 0x186c13080a50f46 0x156c23681950b82)) (q (w 0x17542ee85670ad6 0x1812008c0970002 0x16e2ea861b0f46 0xac42ee856700ad) (w 0x6542ea861b0cea 0x4402d846d0bee 0x1be412f40018002 0x4613e86350c7a))) (q (q (w 0xea41db83ad045d 0x8c0b4874a80af 0x1e8401e8701014a 0x654236827d013e) (w 0x16e1d4805702aa 0x13bc1dd83b50461 0x16c2fa846d012f 0x16e236800109de)) (q (w 0x17d42368001012d 0x125c0ea8448812f 0x61404f831b00b2 0xa1c0af81d680b3) (w 0x17dc250829b0262 0x79404483f10c26 0xce43068697037a 0x15c02c860b0762))))) (q (q (q (q (w 0x14f42c18457064e 0x186c2ff85470a72 0xacc2e585710aea 0x16c04b86050f46) (w 0x11b400084ef0752 0x1dca000c031032a 0x5dc01040598b06 0x2260ed85fe80b7)) (q (w 0x1b1204bc17f0e01 0xa8403640298052 0x2ae16787250ca6 0x17fa066c2a90bfd) (w 0x8b42ff40db855a 0x3ce0c385fe81c7 0xaba07fc4950bfd 0x7ec2ff410b83d6))) (q (q (w 0x4c60fc85fe8223 0x7a20a0c49d0bfd 0x7842ff415f83d6 0x1260f5804882c3) (w 0x8320c1c1f70bfd 0x1a2c2ff418583d6 0x74637185fe830f 0x17fa0eac1eb0ded)) (q (w 0x7ac07e41d78e22 0x76e0ee85fe81fb 0x17fa0eec1df0bfd 0x1d042ff41df8d36) (w 0x79624085fe83c3 0x17fa0f4c3a70bfd 0x5e42ff41ef844a 0x7ce3cd85fe82f3)))) (q (q (q (w 0xfe20fbc64f0bfd 0x1e042ff41eb83d6 0x7ee36e85fe83f3 0x17fa0b9c1730bfd) (w 0x18c2ff42098c3e 0x8363b085fe80c7 0x17fa112c6b30bfd 0x2bc2b741ff83fe)) (q (w 0x3ce07986aa844f 0x17d430681e70c15 0x3cc12a422d8c02 0x3ce233839303ee) (w 0x542117c47d0e41 0x55c3d540b38166 0x1edc223415185a6 0xc4c031830a8463))) (q (q (w 0x97611685fc80c7 0x33a13cc0890261 0x77a054c0a9010a 0x77a140c23d012a) (w 0xa36051820d09ba 0x1d120bac17504d5 0xdf4326426b8432 0x1e0038766853b)) (q (w 0x97a151c77d0efd 0xc6c1e5809f0c96 0xaa611d875884bf 0x54629181510219) (w 0x17d4156c6a30c19 0x53e0a785f6855f 0x7cc14181730ecd 0x7ce1f885f682e7))))))))) (q (q (q (q (q (q (q (q (w 0x24e2fb86ab0125 0x5d204cc0990bed 0xa4a0bac31b02fa 0x39a159c37d0782) (w 0x1d3404e42bb8172 0x17da04ec09f0526 0x5c2fd40a18142 0x1094256401789ba)) (q (w 0x12c426142938f26 0xb1e1f78670857b 0xf8200ec19b0039 0x5420a4c4030292) (w 0xfb42fb41518542 0xb46238860a859f 0xe4a11fc23f09f1 0x4c30042d987aa))) (q (q (w 0x2ec07343018c1a 0xf2413e870081cf 0x55c01a4305813e 0x3fe07f820c82af) (w 0x1922184c71d0bed 0xd0a185c43702ee 0xf7c086408d811a 0x43613785230bce)) (q (w 0xe3a186c4d904a9 0xc3e1bf83c907d6 0x2de3318235016d 0x1aa2189c5230edd) (w 0x101c309431789b2 0x42608484a4863f 0xd4c1a684db058d 0xf1c18d847b0cce)))) (q (q (q (w 0x1474309432782fa 0x6e435782548657 0xa9c2fb41b982d2 0xce61a7834c854f) (w 0x8dc08d806d04cd 0x10241d1406d84de 0x184a062c4ed018a 0xd541b84343880a)) (q (w 0x86415a82ee868b 0x3b615b80ec8433 0xaea123c02d048d 0xef430542b5811e) (w 0xfe13b803e856f 0x3fa15dc2a10f49 0x1aac10540ff886a 0x7e607181f88417))) (q (q (w 0x71a1a3c0a30ef5 0x11f401941c784ea 0x81621982048067 0x272055c26f0155) (w 0x145c15c409d8796 0xae628b85e084eb 0x109a1a4c3bd0d11 0x11f4002434d89a6)) (q (w 0x4ee26f813a800b 0xb5a076c29b01d9 0x145c16042d78036 0x6863b581a08583) (w 0x6b2001c0030569 0x11bc37341ad887a 0xd3e2738612856b 0x184a1a8c4e50c25))))) (q (q (q (q (w 0x13cc309435789e2 0xd6e271861286b3 0x184a1b5c51f0c25 0x141430942e185c2) (w 0xdd6257861286df 0x184a1c6c4ab0c25 0x140c30943958966 0xb6e16d8612872f)) (q (w 0x184a16ac2d50c25 0xb943094399881a 0xb8e171861285cb 0x184a16ec2dd0c25) (w 0x148430942df85be 0xe862058612873f 0x184a1d1c50d0c25 0x142c30943a58a12))) (q (q (w 0xef62838612874f 0x12d21e2c5110c25 0x13ec20943cb89f6 0xb9e27d82e687ab) (w 0x17da1ecc4fb0829 0x3e42fb40f781ee 0x3d607a85f681f3 0x17da1edc3f30bed)) (q (w 0xaac2fb40918122 0x11602285f68557 0x17da0a6c14d0bed 0x45c2fb40db81b6) (w 0x45608a85f6822f 0x11a080c1050201 0x4140244047820a 0xf7e08283f48093)))) (q (q (q (w 0x42a0acc10502b1 0xfdc1d34105820a 0xf5609583d48217 0x16ea1f4c2cf0b75) (w 0xecc19d43ed87d6 0x2643d4433b8652 0xfce23c84fe87e3 0x102032c06506f5)) (q (w 0xcba016c02d043a 0xeba020c29d07aa 0x8ac15e432f8eda 0xd641ab8352857b) (w 0x1efc11a87bc875f 0x134c22d845d02ca 0x59629184eb099a 0x13c02682e70625))) (q (q (w 0xd3c16d83a685cf 0xe9e21987788627 0xe8a1eac34f0779 0xc440388421072a) (w 0xda1fac52305b6 0x73e26481cf06f2 0x14a1eac32b07a9 0x1cea16ec2df05ba)) (q (w 0xc430042df8792 0xd8c09043f98bfa 0xd440d943638926 0x108c262431f863e) (w 0xe421ffc3630986 0x2ec04f82df00b6 0x3a4306837d0b62 0x240bb82de81d3)))))) (q (q (q (q (q (w 0x3941c880bb0032 0x10841be809f01d6 0x1dca00cc60d01d2 0x18042ee82bf0b0e) (w 0xb4400183b109de 0x17f40bb80090032 0x25c16f834703ae 0xf240f9851706c6)) (q (w 0x82a00cc09f0c16 0xb7c1a3801902ee 0x27c1f686f1064e 0x3dc08b40198792) (w 0x39615382548177 0x354067815b004d 0xa9a013c0830ece 0x146430187850ee2))) (q (q (w 0x8dc3a380670c1a 0xd22033c09f0a2e 0x3a604180a1026e 0x952075c1db0ecd) (w 0x13ba0adc23b02de 0x186c2f285d70cd2 0xafc28b85830b0a 0x75e075822482df)) (q (w 0x76e04f80e90be9 0x1741148435091d 0x18343c5814a80bb 0xe7c188414b8bea) (w 0xdac1d242df85b6 0x8dc372434986ea 0x18e41ee8100880b 0xaac36c84330172)))) (q (q (q (w 0x9dc11b809f0d7a 0x136202804d09d6 0x40611a836b0621 0x8f400487670e59) (w 0x11f434943dd8476 0x13741928189088e 0x180a202c239020a 0x1d4410644078cba)) (q (w 0x8ec11e800909ba 0x101416786f0841b 0x137419284490ece 0x8ec11e80090312) (w 0x32c10683dd05d2 0xcb4322860a841b 0x29c2c8860d053a 0x2bc052825b032a))) (q (q (w 0x9433e84ee814f 0x11ec18d81d084b7 0x63c0ae81bc83a3 0x2d605a852b0652) (w 0x57624282a503ad 0x9c43c381250ecd 0x5ec0ae8407069e 0x4943b382ca837b)) (q (w 0x133c294412584e2 0x8a43054125824a 0xf120ebc4cf02fe 0xf5c1e98295030a) (w 0xe141af805d07be 0x5fc06e847f0ece 0xafc242815d03ae 0x8340928601080e))))) (q (q (q (q (w 0x17630582b10bea 0xd6c16e83af0691 0x4e419784ee824b 0xe920ebc515075a) (w 0x572114c2db069e 0x4a20aec2b1057e 0x1bbc0f781830e86 0x5e43c387670336)) (q (w 0x4a60bd823704e2 0x5e616d834f00d9 0x49a0c1c0a10e5d 0x12141d183a506a2) (w 0xa761b7842c83df 0xc4a034c0690ed1 0xb541d242e98686 0xcbe15883a2865b))) (q (q (w 0x195a1a1c487094d 0xd2601783b30bbe 0x89404187950f21 0x5761d980af02ba) (w 0xdbe0f980a1071d 0x1e1a0c1c2a70305 0x16fa003c34f000e 0x27c1e48357025a)) (q (w 0x6ac12086a4870b 0x1c3a01fc0bd007e 0x1a3417840bd8142 0x1b043c242418376) (w 0x181428d860102e6 0xbc2ef811e82e7 0x56c38f825485e3 0x194407b865882b7)))) (q (q (q (w 0x96420382a704aa 0xdde1bb82dc875b 0x514080803f00a5 0xfe13b82db069e) (w 0x1a3c2084101872a 0xcb20a2c4d906b2 0x5141d1432d890a 0xfc08080510452)) (q (w 0x40613d85fc807f 0x2841ed832301e5 0x516000860281e7 0xaba114c2a10bfa) (w 0x180c30d82c902e2 0x35a191c60102e3 0x6d2047c08f0172 0x41c06940b18162))) (q (q (w 0x15dc2a385550512 0x2bc11386a30ae2 0x2e6164802f0766 0x2206bc2d303fd) (w 0x46a083c1f101ee 0x8dc2fc86b90346 0xb3c1a941a389da 0x47c11c81b8836b)) (q (w 0xd7403241b98cae 0x104167875280cb 0x28415585a08083 0xefc12285c283e3) (w 0xe643ae41ff8866 0x8d41f987570662 0x118422f83bd009e 0xdd41b58125075e))))))) (q (q (q (q (q (q (w 0x10cc239833906b6 0x1cb407981b4824b 0xa04045800901fe 0x11d2079c0a103be) (w 0x1a4a0dac4790616 0x89e11180a101b6 0x11dc336817f02b5 0x504090415b8866)) (q (w 0x2407f828d0e5a 0x3fe14081f703be 0x1cc416280a70d4d 0x51c301800b0cc2) (w 0xd94301400b8472 0x170c2398339089a 0x159c2a080610016 0x17542ee85db0c36))) (q (q (w 0x182c238802f0f66 0x183427480410017 0x10cc1dd85150026 0x18639681468083) (w 0xb9c02984410579 0x3d403d84730a46 0x9540c4800901ee 0x7cc0a7811700c2)) (q (w 0x28404586010082 0x4940f885fd0556 0xe2c3c7404183e2 0x94c118819d070e) (w 0x111c0a3866f0e46 0x11dc336817f04f6 0x6d400540538866 0x1454009860d09d2)))) (q (q (q (w 0x17f430084330776 0xa8405c86028017 0x1843068255052e 0x11cc390407b831a) (w 0xfac1f78353014f 0x14c2fe860100f6 0x1ee292860b0196 0x4d40b680430a61)) (q (w 0xd9c19f859d0b2e 0xd8c18a83890246 0x11cc29185d9088e 0x1ec041802f0866) (w 0x17f416880410c02 0x2c292860b056e 0x762021c0cb00a6 0x3f4270835302ca))) (q (q (w 0x1ee239843306ca 0xd4c15e87570871 0xefc0c683ed06c6 0x5dc004809509d2) (w 0x10cc19c85230312 0x18fc05c40f588e6 0xa8403d40b98c06 0xce407a860d0172)) (q (w 0x51c00486ab08e6 0x182c021818902ee 0x1804219800b0a4a 0x32c02985fd0082) (w 0x32c0fd8053024a 0x1b1c22685828083 0x170c1b281eb0c06 0x834009860d09d2))))) (q (q (q (q (w 0xc8430282bf0a2e 0x5fc2198477088e 0x74c2e681088087 0x71436b82010096) (w 0x151c2f481c3027e 0x15c42b981810b06 0x183415786030646 0x56c0c68297054e)) (q (w 0xafc28b80cb0142 0x10c1b1866f0c0a 0x14e0bf86110c02 0x186c0b881ff0559) (w 0x4dc14f82f30b06 0x834065836300a6 0x184430282bf0a2e 0x1804021817f0cde))) (q (q (w 0x161c3b981828087 0x13bc2ea85dd02e2 0x2c29282d1056e 0xafc02182830bfa) (w 0x181430080cb0a2e 0xe042f9400b83f6 0x117c2e184e10662 0x11cc1ba8339075e)) (q (w 0x2c021c35b0866 0x2e0208605041a 0x10604586df04ad 0x14e13e809f0c6e) (w 0x94a03dc3c301cd 0x9fc0bf860f0ba2 0x27c21984770cda 0x12a40d483fe8173)))) (q (q (q (w 0x5dc105812d03b2 0x10cc239875d0312 0xc3c29283c90172 0x187400440cb813e) (w 0x137c11e823b0662 0xdd4021809d08be 0x2761ad843308e6 0x180a073c09f0d61)) (q (w 0x13a415085d5089a 0xedc306805309de 0x49406580130a2a 0x11c4300843308e6) (w 0x2e42fe80e70c16 0x180c0a3819081eb 0x1bf4332839107d2 0x18341be83c309d2))) (q (q (w 0xedc00985d50d3e 0x32c04e85150cf6 0x11c4300809f03f6 0x2e42fe80e70c16) (w 0x2c2fa80f50c0a 0x4e1bf823e8017 0x2761cf835905d1 0xe0a05cc4b102bd)) (q (w 0x24355809505b2 0x10a418582050de2 0x32e23984330636 0x20c13480e10efd) (w 0x159c0698557014a 0x4e43d985dd0a76 0x11c413782370a2a 0x167c23240e1805e)))))) (q (q (q (q (q (w 0xd2073c4eb0866 0x69c3c98243046a 0x2401d804901ce 0x111a073c47309d6) (w 0x2e207ac3250312 0x69421d8167014e 0x3840a880e702ee 0x13ac21985f5056e)) (q (w 0x8dc1378187038e 0x13205cc60b08e6 0x3d405c810f0542 0x10cc23983390196) (w 0x17f4184823709d6 0x2c11b8043038e 0x12c4009815e809b 0x10ec0b380a70eba))) (q (q (w 0x13ac2198177034a 0x4e0fd8473046e 0x1d6c1a981410891 0x2e613881a0814f) (w 0x13bc1fb83b10295 0x17942eb85f10f66 0x180c13a85830b0a 0x17f41d3847106ca)) (q (w 0x3d430580b90d56 0x7ec19c80cb0026 0x145c275843308e6 0x8dc02680430c0a) (w 0xe641f0400b8016 0xfa400483cd01f2 0x4e3558359059e 0x10e1bf83bf0291)))) (q (q (q (w 0x13604f82230e91 0x10631a80990081 0x102048c0910175 0x4ea020c27d0556) (w 0x1bc43d340998702 0xe4c167848f086a 0xc6c05082ab0132 0x2ee1ac82a88173)) (q (w 0xf1c0f980a10921 0x39e1e087988197 0x2437681770e51 0x3d615980a3012a) (w 0x106c1b3847b0119 0x3de005831b07f6 0x14a426e876704a5 0x7ba06ec17f01ba))) (q (q (w 0xb541478291030a 0xc2c11c82a1090a 0x3e60e8847b06d6 0x14410381590621) (w 0xdac18581ab009e 0x372028c00b08f6 0x3e430140fd84f6 0xe8a07cc00b0002)) (q (w 0x8c1fb808d06ee 0x15542a180d30736 0x144c23d82610aee 0x654057849f01f2) (w 0x4e430083f90602 0x17f430680b90636 0x1ee41c9408d8016 0x11ec107808301f3))))) (q (q (q (q (w 0x3dc1b3802301aa 0x176c29d85bd0836 0x75c27783e30bba 0xc6c09c851507f6) (w 0x992011c00b08da 0x8c1a782db00a2 0x17f4046826f046e 0x17d4306861701fa)) (q (w 0x2c05c80f5066a 0x8441e5402384be 0x1e4c183827880a3 0x8e0118326811b) (w 0x9dc00d836b007d 0x18b201fc00b05b6 0xdb405cc3e507ce 0x35600583290a6a))) (q (q (w 0x52207ac1f307e1 0x100c0d9873f099a 0x7c04981dd06a6 0xefc1be81f3058e) (w 0xa72049c00b0666 0xde43d684c906c6 0x3de119839f05ba 0x2c199831f0b69)) (q (w 0x13543ad844881fb 0xb6c1d18313071a 0xfec2d283aa8213 0x8ec118410f8016) (w 0x1bb4004809f012e 0x183c0bf847d000a 0x25e005827d0bfa 0x195a08bc2ab01e5)))) (q (q (q (w 0x151c29c81c503da 0xb242b885750c5e 0x14400541218eea 0x954010839280a3) (w 0x284048808b0132 0x1eea010c23903e6 0x2240b080d70796 0x6dc0988063011a)) (q (w 0x2c06687510446 0x1d6c1c5804280c7 0x31c26686cd035a 0x8e412a8095077e) (w 0x8c199837d0542 0xffc00f40438016 0x14541df837d039e 0x18342ea84ef0a26))) (q (q (w 0x14439886e10c36 0x8cc15b86030316 0x9ec23e822f0cee 0x17d4235817f0576) (w 0x2c011860b0bfa 0x226011860a803f 0x17d430181390371 0x45c044808d8016)) (q (w 0x6c41148001032a 0x13bc2ee85670a76 0x2c01185b308da 0x11a048c01f0a2a) (w 0xb9c1b98093051a 0x148c0888063098e 0x1d44048825d036e 0x6c40118223019a)))))))) (q (q (q (q (q (q (q (w 0x2c00f8031093e 0x47c11c80bc808f 0x6542fa8603011a 0x159c00580230b66) (w 0x13bc11485dd0a76 0x8c28a85b30002 0x7c0d8808908d6 0x52437840638016)) (q (w 0x254004804306c6 0xa841b282550146 0xb1c0118333069a 0x10e005837d077e) (w 0x654301863f0241 0x1bc07d408d8016 0xd8c1a9843f03c6 0x6341f683910012))) (q (q (w 0x10c12581770312 0x234150815106ca 0xdf41b7834d058e 0x8c1998523077e) (w 0x17d4018849f0362 0x17d40f3860d0016 0x22400f804700c6 0xf200fc6010016)) (q (w 0x14e404f83050b52 0x8a428a87750aea 0x11bc0ca81b104fa 0x14c00582a10c06) (w 0x224300801f012e 0x8c3d785a0803f 0xbec07b404384f6 0x8cc13d879f0086)))) (q (q (q (w 0x5c129404386d6 0xc4402780df006e 0x8cc3cf804300e2 0x8c0bf827b08fa) (w 0xe1c05d401786d6 0x111422386870de2 0x183438a81af06a2 0x62c0e686e1072a)) (q (w 0x5fc23e86770466 0xdac2fa85fd0202 0x2c00f80230112 0x44403284c68087) (w 0x88c0668751036e 0x11408a40478046 0x51c08182dd05fe 0x95c1de83a5047a))) (q (q (w 0xaac196830d04aa 0x123c3ad819e808b 0x4c15883a506ae 0x1140b481890c5e) (w 0x8c15580a10116 0x2240f3860d06a2 0x34a009c00b06d6 0x15dc29c8555056a)) (q (w 0x116005802f0aea 0x155401680250d4d 0x19cc2af856502d6 0x4e402282c504c2) (w 0xcb430180470026 0x8c2d9860d06a2 0xdac018849f032a 0x17d4005808903ce))))) (q (q (q (q (w 0x17f2009c01f0086 0x1724351402d802e 0x4c0164043815e 0xc7c306402d803e) (w 0x8c199808903ce 0x7c00985f50016 0x25c009c601005a 0xef406c83a4805b)) (q (w 0x94c26984d900c2 0xcbc33a40458e9e 0x171c0408579024e 0x18343818719014a) (w 0x624124800900f6 0x9f400f804502ee 0xedc018849f032a 0x8a4289809f0c16))) (q (q (w 0xb401181b100a6 0x116300800b0026 0x10bc1c883970ebd 0x1ac35582490622) (w 0x62400880690072 0xf2401e830f02ee 0x8c1c2809f060a 0x6c41cf815504fa)) (q (w 0xb400f80450026 0x4e1f583e08023 0x9f401180b70621 0xb61848010803f) (w 0x5417e80c30011 0x1e7c165869d0336 0x3842fe86770466 0x4411b826f09da)))) (q (q (q (w 0x19dc2fe40398112 0x175438c87b30316 0x158c2d585a50a7a 0x17d401c860d07f6) (w 0x2c01685150112 0xda01cc0230b66 0x14400a84c900d6 0x8cc23e879f0596)) (q (w 0x8c0bf822f0cee 0x183200ac01104de 0x1ecc27685d5021e 0x17d400a85fd01c2) (w 0xb428a80110112 0xde01185b30072 0x1b0a01cc3610091 0x13b405f82fd05ae))) (q (q (w 0x2c00882370c46 0xd2c07883d0807b 0x35405c852f06d2 0x16e42d383fd0c8a) (w 0x1c1408785630b2a 0xca41fd83b70082 0x1d8c38384a10946 0x4400d85fd0046)) (q (w 0x14c15086030a26 0xdc044803d0c1a 0x1bcc01b403d8016 0x2c00880230666) (w 0xd04097801e808b 0x27c16686450db2 0xac430185950b72 0x12840fa82a1021e)))))) (q (q (q (q (q (w 0x1c1c38280530946 0x11430683fb0652 0x10404d82370a2a 0x9bc00d85fd0ec6) (w 0x8c01b8089076e 0x6e005803d0022 0x1e7c16580df0621 0x4413780230466)) (q (w 0xde00d836a803f 0x85410e80ef0515 0x47c0df816d03da 0x154c2bd816b0a72) (w 0x11ac01780d30a9e 0x7c2fe403d8016 0x182c3018139007a 0x2ac0bc82970bea))) (q (q (w 0x61c01185b3006e 0x99c052811b0316 0xd3c11b826f05b6 0xfc00d802d0022) (w 0x55a00dc0110036 0xb1c0d186630092 0xdf41df878f018a 0x4411b826f030e)) (q (w 0xbec01a401f8036 0x4408685f905f2 0x12fc0e5402d8036 0x9bc215842d0462) (w 0xd600d8011046e 0x1e3201bc0490059 0xf603883110192 0x72c21f84410995)))) (q (q (q (w 0x6c137838f0726 0x61a01fc0110efe 0x4411b826f0072 0x624051877e8073) (w 0x8ac1fa803e8083 0x1dfc0bb81630d56 0xb6c132801b073e 0x441378237069e)) (q (w 0x1bc41a340458016 0x422023c01104de 0xe843ae82df0976 0x25403c86ed0192) (w 0xc7c0238045049a 0x1b404e80230666 0x9bc16d8267073e 0x5c008834f046e))) (q (q (w 0xa8a00bc00b0036 0xc141e4808f00b6 0x6c008826f013e 0xb42108310808b) (w 0x11c024803b003e 0x31420182c70cc6 0xccc1be807f077e 0x8dc13781870046)) (q (w 0x6c29180110612 0xa4c1a9401f8016 0xc441b183ef07d6 0x148c008826f007e) (w 0x9bc06040478036 0xda024c00b0022 0x12401f804707de 0x1dfc0bb80090d56))))) (q (q (q (q (w 0xc2411b826f030e 0xde00d85230022 0x148c008826f0079 0xe2c224403d8036) (w 0x4ac00980350de2 0xc5c131807d09a2 0x148c11b826f0c56 0x6c008810d049a)) (q (w 0x1ccc2af4013812a 0xc0c009818b0cae 0xb401e82130cc6 0x25437680090072) (w 0xc2401d8037049a 0x17d4008810d08d6 0x7c30683290bfa 0x6c3058523002a))) (q (q (w 0x42009c00b0046 0x11400b80130082 0xdec02783ca8023 0x794190822f0986) (w 0x7e40f4817b01c6 0x4e005847d0ea2 0x4a00ac0110c09 0x1b1a009c01107b2)) (q (w 0x180414b82bf02de 0x8341dd82cb04aa 0x191a00bc00b02fe 0x9c15886010f06) (w 0x85c2c3853b0eee 0x19fc37d85dd014a 0xa7c305846b09de 0x20c3b380a10616)))) (q (q (q (w 0x50c1dd8515002e 0x11f4009800b0362 0x76c3c286928027 0x17742c3853b0572) (w 0x74430585fd0f66 0x4c28a8223044e 0x5e00885f5002a 0x24299818f00e5)) (q (w 0x62416181bb0052 0xb0417a868302d2 0x161c2b386930116 0x17542ee82970bca) (w 0x86c27780a10c32 0x14542fe846d0d3e 0x2c2fa81430776 0x11b434f40098022))) (q (q (w 0x4c00480168037 0x1d9a004c5f5002a 0x892009c2cb003a 0x4a410483230ece) (w 0x11ac27785d508fa 0x2419382b70c16 0x2c00a85170bea 0x7605080e4802f)) (q (w 0x180419182bf0d22 0x7e28b85f5041a 0x5c00f82710025 0x13bc2ea85dd0b0e) (w 0x5fc23e860b08d6 0x17d40048327056e 0x4e00580150a2e 0x5dc0c4814d020d))))))) (q (q (q (q (q (q (w 0x7402f82a70042 0x1e1200bc0a1041a 0x17d411380ff0572 0x1aec00e401f8022) (w 0x86c30181c102d2 0xbc0ed801f04ea 0x14ec2b3860b0bfa 0x12e427785dd0b0e)) (q (w 0x5410685170026 0x17d40048327056e 0x8e400e40098016 0x1d9c37580a68027) (w 0x5f41e381750406 0x1e6200ec2230636 0x36c079401f878e 0x123c07c831c8043))) (q (q (w 0xc6c23d86670616 0xeb430040238142 0xbcc17b85fd0596 0xb841784029802a) (w 0x5fc14185fd069e 0xa6412a825102d2 0x14ec2b38029052e 0x11ac33c85dd0b0e)) (q (w 0x4400a820d0012 0x8c30540298016 0x146c1dd81430052 0x17d401080a1002a) (w 0x14cc2a680b4805b 0x96408c80d3010a 0xbc1dc86d304b6 0xeec10685fd02e6)))) (q (q (q (w 0x159c29d85d50b82 0x4f417986fb03fa 0x11ac33c85dd0b0e 0x4400580150a36) (w 0x2417982b1037a 0x19e42ee8587027a 0xb40e8860b08d6 0xd600580150a36)) (q (w 0x1d9c07482090bf9 0x14ec01a829703be 0x182c23586790bba 0x54106851b03a2) (w 0x1e542c140358016 0x17430687830eee 0x146c0d880e701ba 0xcdc00a802d006a))) (q (q (w 0x6e00d800a806f 0xe64154859b07c1 0xdfc2dd83cd06a2 0x12140cf83250eb6) (w 0x7540e440398012 0xf5c2008295015e 0xd7c1ef8419079e 0x14bc2db803907c6)) (q (w 0x1e0c08286cb090a 0x4f4004825304aa 0xac40bf829f041a 0xe600880150eee) (w 0x9c30087830ddd 0x14ec2de80390ece 0x84c10b821f0b0e 0x19e437d85dd0bb6))))) (q (q (q (q (w 0x4f428d860b08d6 0xcc23e8037053e 0xeec01a801b0bfa 0x17d40058015005a) (w 0x180420380428037 0xcf41aa8318804f 0x1634341802d8676 0x176c36785670a82)) (q (w 0xa433c81130bba 0x5410d832908d6 0xd22014c00b005e 0x14ec2b382ef0562) (w 0xce005820d0b0e 0x135c24f83f707a9 0xc541c984530ac6 0x16742d785c70676))) (q (q (w 0x9c16585fd005e 0x634306846b0652 0x3f40f980170c16 0x28400d80090196) (w 0x114a01ac00b002a 0xa1429e80378686 0x34403a80770b56 0x14bc127852b0b9e)) (q (w 0x4fc09982ed0d9e 0xcc341826b0d92 0xd429d85810ace 0x17f410d802f0052) (w 0xca4013834f0596 0x182c301860d08d6 0x5c0c680fd0532 0x2840f980210196)))) (q (q (q (w 0x2c00a801b0012 0xa9407581e0802f 0x9a014c009090a 0x4dc003860102ba) (w 0x3f41118015002e 0xccc18f860d0652 0x6c00e860b0012 0xb8401440278016)) (q (w 0xd1419e40298012 0x161c2a086070676 0x44c2ee85db0442 0xca423586790c32) (w 0xa1a01ac00b005e 0x2c2bd85c1006e 0x1654012802c806f 0x16342e680370a9e))) (q (q (w 0xbc19485330096 0x15542bf402d8016 0xb405680ed01a6 0x11ac30682ef0442) (w 0x86407e860b005e 0x97401486030536 0x740048333063e 0x4dc01385fd0036)) (q (w 0xb60058015002e 0x11242b184d50215 0x16742d7833b062a 0x88c15882eb0066) (w 0x1d441a7802f08d6 0x180c14d80350656 0x9c2fe825d0052 0x182c199831f0c1a)))))) (q (q (q (q (q (w 0x4dc004801d01fa 0x2c00a801b002e 0xc642c78036806b 0x9ac19d833d06aa) (w 0x15442b0855d004a 0xd401685830b0a 0xbc01486030536 0xca401385fd04ba)) (q (w 0xc7c305860d08d6 0x2400e833301fa 0x5400b81370036 0x34296401d8016) (w 0x34c06780b30056 0x16bc29d85790152 0x1b841ce81970332 0x18341948601015e))) (q (q (w 0xccc18f80070c16 0x6c004817f003e 0x2c00a8017026e 0x36116800a800f) (w 0xdc417182e500a9 0x2940c5819304da 0xe7438c8355023a 0x171c19d833d0ac6)) (q (w 0xd3c019859d0b5e 0xbc3068329001a 0xc9c199860b063e 0x1c2fe846d0436) (w 0x4dc106801b0012 0x5400b801d053e 0xebc2d640078016 0xd441be82c706a6)))) (q (q (q (w 0xed40be860d0012 0x83400383a9056e 0x1e2fa801b002a 0x1413f85d10db1) (w 0x17f400580070c1e 0x260b48012800b 0xd3c0b482970481 0x9cc3a4874700ce)) (q (w 0x3611b8007013e 0x65430180090375 0x159c00686010002 0x17542ee85e50b0e) (w 0x11ac002867b0436 0x8404f80230c16 0x1c00580150a36 0x7840a286008013))) (q (q (w 0x181428d809f009a 0x3600880070016 0x11b400680570d3d 0x2c00380090c0a) (w 0x1c04f80050022 0x1c04f80048013 0x78402c80f4800b 0x19d4301860d0c36)) (q (w 0x180415f80010e6a 0x27c28b801904e6 0xc9c3058605000a 0x4400580070012) (w 0x1e8c04387188003 0x7843008603032a 0x1c005809f009a 0x1b4400780b0801b))))) (w 0x15e42b38153048e 0x65438187190b8e 0x86c1d8846d0062 0xf8016))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,127),(1,65289373785582407280435347),(2,40),(3,152),(4,97),(5,102),(6,391853304118083625),(7,3210062267336079286313),(8,193),(399,118210788573280),(403,1646688),(409,13423403111),(484,14563876960),(876,101167016345746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2471431,get4 s2471431 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2471431 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (w 0x9cc11b80030db1 0x1834006800f0c02 0xccc3058001063e 0x241e48605064e) (w 0x1c00281b1013e 0x110016 0x0 0x0)) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h60 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u90 := (R (R (R Z4032 u26 26) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u106 := (R (R (R Z4138 u42 42) u62 62) u126 126)
  have u114 := (R (R (R Z4156 u50 50) u62 62) u126 126)
  have u120 := (R (R (R Z4163 u56 56) u62 62) u126 126)
  have good : Claims4 f s2471431 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1145 7),(R Z2408 u39 39),(R (R Z4048 u62 62) u126 126)⟩,⟨Z436,Z1437,(R u120 Z2692 120),Z436⟩,⟨(R Z649 u69 69),Z1641,(R (R Z3234 u59 59) u61 61),(R Z649 u69 69)⟩,⟨(R u114 Z906 114),(R u121 (R u106 Z2100 106) 121),Z3596,(R u114 Z906 114)⟩⟩,⟨⟨(R u65 Z71 65),Z1199,Z2465,(R u65 Z71 65)⟩,⟨(R u106 (R u90 Z485 90) 106),(R u90 Z1527 90),Z2817,(R u106 (R u90 Z485 90) 106)⟩,⟨(R u71 Z739 71),(R u114 (R u106 Z1755 106) 114),Z3300,(R u71 Z739 71)⟩,⟨Z952,Z2218,Z3670,Z952⟩⟩,⟨⟨Z261,(R u121 Z1276 121),(R u114 Z2586 114),Z261⟩,⟨Z531,Z1562,(R u120 Z2906 120),Z531⟩,⟨Z776,Z1865,Z3385,Z776⟩,⟨(R Z996 u28 28),(R u106 Z2251 106),Z3784,(R Z996 u28 28)⟩⟩,⟨⟨Z360,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2642,Z360⟩,⟨Z587,Z1592,(R (R u121 Z2945 121) u122 122),Z587⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 Z1938 101),Z3510,(R (R Z833 u25 25) u49 49)⟩,⟨Z1058,Z2325,Z3868,Z1058⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1167 71),Z2415,Z4109⟩,⟨(R (R Z463 u26 26) u42 42),(R (R Z1470 u25 25) u61 61),(R (R Z2722 u49 49) u61 61),(R (R Z463 u26 26) u42 42)⟩,⟨Z659,Z1653,Z3259,Z659⟩,⟨(R u114 (R u90 Z910 90) 114),(R u106 Z2158 106),Z3620,(R u114 (R u90 Z910 90) 114)⟩⟩,⟨⟨Z158,(R u120 Z1215 120),Z2482,Z158⟩,⟨Z497,(R u90 Z1537 90),(R u120 Z2833 120),Z497⟩,⟨(R u71 Z748 71),Z1773,Z3319,(R u71 Z748 71)⟩,⟨(R Z964 u67 67),Z2223,Z3719,(R Z964 u67 67)⟩⟩,⟨⟨(R Z298 u69 69),(R u90 Z1319 90),(R (R u114 Z2592 114) u122 122),(R Z298 u69 69)⟩,⟨(R Z541 u67 67),Z1566,(R u120 Z2910 120),(R Z541 u67 67)⟩,⟨Z794,(R u37 Z1885 37),Z3412,Z794⟩,⟨Z1019,(R u106 Z2262 106),Z3806,Z1019⟩⟩,⟨⟨(R u71 Z366 71),Z1391,Z2647,(R u71 Z366 71)⟩,⟨Z597,Z1606,(R u121 Z3039 121),Z597⟩,⟨Z864,Z2022,Z3519,Z864⟩,⟨(R Z1073 u69 69),(R (R Z2354 u42 42) u62 62),Z3883,(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1174 71),(R Z2430 u103 103),(R (R Z4160 u62 62) u126 126)⟩,⟨(R u90 Z472 90),Z1496,(R (R (R Z2779 u50 50) u56 56) u62 62),(R u90 Z472 90)⟩,⟨Z675,Z1657,Z3263,Z675⟩,⟨Z922,(R (R u106 Z2167 106) u122 122),Z3644,Z922⟩⟩,⟨⟨Z179,Z1225,Z2487,Z179⟩,⟨Z509,Z1553,(R u120 Z2839 120),Z509⟩,⟨Z761,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3329,Z761⟩,⟨Z970,(R u60 Z2231 60),Z3735,Z970⟩⟩,⟨⟨(R u71 Z330 71),(R (R u90 Z1337 90) u122 122),Z2604,(R u71 Z330 71)⟩,⟨(R Z570 u28 28),Z1581,(R u121 Z2937 121),(R Z570 u28 28)⟩,⟨Z801,(R u101 Z1901 101),Z3434,Z801⟩,⟨Z1028,(R (R Z2299 u41 41) u61 61),Z3830,Z1028⟩⟩,⟨⟨Z386,(R u90 Z1422 90),(R u60 Z2667 60),Z386⟩,⟨Z609,(R Z1628 u28 28),(R u121 Z3142 121),Z609⟩,⟨(R u114 Z894 114),(R (R Z2035 u39 39) u56 56),Z3574,(R u114 Z894 114)⟩,⟨Z1097,(R u106 Z2368 106),Z3948,Z1097⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1187,Z2458,(R u65 Z65 65)⟩,⟨(R u106 Z479 106),Z1502,(R u120 (R u114 Z2791 114) 120),(R u106 Z479 106)⟩,⟨(R u7 Z713 7),(R (R (R Z1737 u33 33) u42 42) u50 50),Z3274,(R u7 Z713 7)⟩,⟨Z935,(R (R Z2191 u41 41) u59 59),Z3654,Z935⟩⟩,⟨⟨(R Z190 u67 67),(R u121 (R u90 Z1268 90) 121),(R u121 Z2525 121),(R Z190 u67 67)⟩,⟨Z522,Z1557,(R u120 Z2892 120),Z522⟩,⟨Z771,Z1827,Z3335,Z771⟩,⟨Z982,Z2241,Z3758,Z982⟩⟩,⟨⟨(R u7 Z338 7),Z1341,(R Z2619 u59 59),(R u7 Z338 7)⟩,⟨Z577,Z1585,(R u121 Z2941 121),Z577⟩,⟨Z806,(R u37 Z1910 37),Z3443,Z806⟩,⟨(R Z1049 u5 5),(R u101 Z2313 101),Z3861,(R Z1049 u5 5)⟩⟩,⟨⟨(R u65 Z415 65),Z1428,(R u120 Z2679 120),(R u65 Z415 65)⟩,⟨Z632,Z1634,(R u121 Z3150 121),Z632⟩,⟨(R u90 Z901 90),(R u120 Z2057 120),Z3579,(R u90 Z901 90)⟩,⟨Z1124,Z2383,Z3987,Z1124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1148 7),Z2409,(R (R Z4063 u62 62) u126 126)⟩,⟨Z440,(R Z1445 u124 124),(R u37 Z2703 37),Z440⟩,⟨(R Z651 u69 69),Z1646,Z3256,(R Z651 u69 69)⟩,⟨(R u90 Z907 90),(R u121 Z2109 121),Z3614,(R u90 Z907 90)⟩⟩,⟨⟨Z141,(R Z1206 u56 56),Z2475,Z141⟩,⟨(R u106 (R u90 Z486 90) 106),Z1528,Z2824,(R u106 (R u90 Z486 90) 106)⟩,⟨(R u71 Z740 71),(R u106 Z1756 106),(R u120 Z3310 120),(R u71 Z740 71)⟩,⟨Z954,Z2219,Z3689,Z954⟩⟩,⟨⟨Z264,(R u121 Z1277 121),(R (R u114 Z2588 114) u122 122),Z264⟩,⟨Z535,Z1563,(R u120 Z2907 120),Z535⟩,⟨Z777,Z1867,Z3388,Z777⟩,⟨Z999,(R u106 Z2253 106),Z3789,Z999⟩⟩,⟨⟨(R u71 Z362 71),Z1388,Z2643,(R u71 Z362 71)⟩,⟨Z593,Z1597,(R u121 Z3036 121),Z593⟩,⟨(R u65 Z840 65),(R u101 Z1939 101),Z3512,(R u65 Z840 65)⟩,⟨Z1064,Z2329,Z3875,Z1064⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1169 71),Z2418,(R (R Z4112 u62 62) u126 126)⟩,⟨(R (R Z464 u26 26) u42 42),(R (R Z1472 u25 25) u61 61),(R u101 Z2742 101),(R (R Z464 u26 26) u42 42)⟩,⟨Z661,Z1654,Z3260,Z661⟩,⟨Z917,(R u106 Z2161 106),Z3633,Z917⟩⟩,⟨⟨Z159,(R u120 Z1217 120),Z2484,Z159⟩,⟨Z499,(R u90 Z1538 90),(R u120 Z2834 120),Z499⟩,⟨(R u71 Z749 71),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3321,(R u71 Z749 71)⟩,⟨(R Z966 u67 67),Z2228,Z3721,(R Z966 u67 67)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u90 Z1328 90),(R (R u114 Z2593 114) u122 122),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z546,Z1568,(R u120 Z2911 120),Z546⟩,⟨Z796,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3413,Z796⟩,⟨Z1020,(R u106 Z2264 106),Z3811,Z1020⟩⟩,⟨⟨(R u71 Z367 71),Z1392,(R u60 Z2655 60),(R u71 Z367 71)⟩,⟨Z598,Z1615,(R u121 Z3040 121),Z598⟩,⟨Z865,Z2026,Z3534,Z865⟩,⟨Z1076,(R u106 Z2356 106),Z3884,Z1076⟩⟩⟩,⟨⟨⟨Z61,Z1182,(R Z2432 u103 103),(R (R Z4167 u62 62) u126 126)⟩,⟨(R u106 Z473 106),Z1498,(R u120 (R u114 Z2780 114) 120),(R u106 Z473 106)⟩,⟨Z678,Z1658,Z3264,Z678⟩,⟨Z924,(R (R u106 Z2168 106) u122 122),Z3645,Z924⟩⟩,⟨⟨Z181,(R u120 Z1226 120),(R u121 (R u114 Z2516 114) 121),Z181⟩,⟨Z512,Z1554,(R u120 Z2841 120),Z512⟩,⟨Z764,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3330,Z764⟩,⟨Z974,Z2232,Z3743,Z974⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u90 Z1338 90) u122 122),(R (R Z2615 u49 49) u59 59),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z571 u28 28),Z1582,(R u121 Z2938 121),(R Z571 u28 28)⟩,⟨Z802,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3436,Z802⟩,⟨Z1032,(R u101 Z2304 101),Z3854,Z1032⟩⟩,⟨⟨Z387,(R u90 Z1423 90),(R u120 (R u114 Z2674 114) 120),Z387⟩,⟨(R Z621 u5 5),(R Z1629 u28 28),(R u121 Z3143 121),(R Z621 u5 5)⟩,⟨(R u90 Z895 90),(R u120 Z2051 120),Z3575,(R u90 Z895 90)⟩,⟨Z1101,(R u106 Z2373 106),Z3952,Z1101⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1193,Z2460,(R u65 Z66 65)⟩,⟨(R u90 Z480 90),Z1503,(R u120 (R u114 Z2792 114) 120),(R u90 Z480 90)⟩,⟨(R u7 Z722 7),(R u114 (R u106 Z1752 106) 114),(R u60 Z3283 60),(R u7 Z722 7)⟩,⟨Z945,(R (R Z2193 u41 41) u59 59),Z3658,Z945⟩⟩,⟨⟨(R Z191 u67 67),(R u121 (R u90 Z1270 90) 121),(R u121 Z2529 121),(R Z191 u67 67)⟩,⟨Z523,Z1558,(R u120 Z2898 120),Z523⟩,⟨Z773,Z1842,Z3339,Z773⟩,⟨(R Z992 u28 28),(R u60 Z2242 60),Z3760,(R Z992 u28 28)⟩⟩,⟨⟨(R u7 Z342 7),Z1358,Z2629,(R u7 Z342 7)⟩,⟨Z579,Z1586,(R u121 Z2942 121),Z579⟩,⟨Z811,(R u101 Z1934 101),Z3458,Z811⟩,⟨Z1051,(R u101 Z2317 101),Z3863,Z1051⟩⟩,⟨⟨(R u65 Z418 65),(R u90 Z1431 90),(R u120 (R u114 Z2685 114) 120),(R u65 Z418 65)⟩,⟨Z637,Z1635,Z3211,Z637⟩,⟨(R u114 Z903 114),(R Z2059 u103 103),Z3589,(R u114 Z903 114)⟩,⟨Z1128,Z2388,Z3994,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1149 7),Z2411,(R (R Z4077 u62 62) u126 126)⟩,⟨Z441,(R Z1468 u25 25),(R u37 Z2710 37),Z441⟩,⟨Z652,Z1647,Z3257,Z652⟩,⟨(R u114 (R u90 Z908 90) 114),(R u106 Z2145 106),Z3616,(R u114 (R u90 Z908 90) 114)⟩⟩,⟨⟨Z155,Z1209,Z2476,Z155⟩,⟨Z493,(R u90 Z1531 90),(R (R Z2829 u39 39) u56 56),Z493⟩,⟨(R u71 Z742 71),(R u114 (R u106 Z1758 106) 114),(R (R Z3313 u124 124) u126 126),(R u71 Z742 71)⟩,⟨Z958,Z2220,Z3716,Z958⟩⟩,⟨⟨Z284,(R u121 Z1279 121),(R (R u114 Z2589 114) u122 122),Z284⟩,⟨Z538,Z1564,(R u120 Z2908 120),Z538⟩,⟨Z790,Z1870,Z3390,Z790⟩,⟨Z1017,Z2256,Z3791,Z1017⟩⟩,⟨⟨(R u71 Z364 71),Z1389,Z2644,(R u71 Z364 71)⟩,⟨Z595,Z1598,(R u121 Z3037 121),Z595⟩,⟨(R u65 Z849 65),(R u101 Z1941 101),Z3514,(R u65 Z849 65)⟩,⟨Z1067,Z2333,Z3880,Z1067⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1171 71),Z2420,(R (R Z4145 u62 62) u126 126)⟩,⟨(R u90 Z469 90),Z1481,Z2748,(R u90 Z469 90)⟩,⟨Z664,Z1655,Z3261,Z664⟩,⟨Z919,(R (R u106 Z2164 106) u122 122),Z3635,Z919⟩⟩,⟨⟨Z160,(R u120 Z1221 120),Z2485,Z160⟩,⟨Z500,(R u90 Z1543 90),(R u120 Z2836 120),Z500⟩,⟨(R u71 Z751 71),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3322,(R u71 Z751 71)⟩,⟨(R Z968 u67 67),(R u60 Z2229 60),Z3722,(R Z968 u67 67)⟩⟩,⟨⟨(R u71 Z320 71),(R u90 Z1331 90),Z2594,(R u71 Z320 71)⟩,⟨Z551,Z1569,(R u121 Z2935 121),Z551⟩,⟨Z799,(R u101 Z1891 101),Z3425,Z799⟩,⟨Z1021,(R Z2274 u124 124),Z3824,Z1021⟩⟩,⟨⟨(R u71 Z368 71),Z1393,(R u60 Z2656 60),(R u71 Z368 71)⟩,⟨Z602,Z1616,(R u121 Z3041 121),Z602⟩,⟨Z876,Z2029,Z3550,Z876⟩,⟨Z1077,(R u106 Z2362 106),Z3885,Z1077⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1183,Z2435,(R u65 Z63 65)⟩,⟨(R u106 (R u90 Z476 90) 106),Z1499,(R u120 Z2783 120),(R u106 (R u90 Z476 90) 106)⟩,⟨Z699,Z1712,(R u60 Z3270 60),Z699⟩,⟨Z926,(R (R u106 Z2169 106) u122 122),Z3652,Z926⟩⟩,⟨⟨Z184,(R u120 Z1228 120),(R u121 (R u114 Z2519 114) 121),Z184⟩,⟨(R Z519 u3 3),Z1555,(R Z2858 u103 103),(R Z519 u3 3)⟩,⟨Z769,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3333,Z769⟩,⟨Z977,(R u60 Z2233 60),Z3756,Z977⟩⟩,⟨⟨Z334,(R (R u90 Z1339 90) u122 122),(R (R Z2616 u49 49) u59 59),Z334⟩,⟨(R Z572 u28 28),Z1583,(R u121 Z2939 121),(R Z572 u28 28)⟩,⟨Z803,(R u37 Z1906 37),Z3437,Z803⟩,⟨(R Z1044 u5 5),(R u101 Z2310 101),Z3858,(R Z1044 u5 5)⟩⟩,⟨⟨(R u1 Z389 1),Z1425,(R u114 Z2676 114),(R u1 Z389 1)⟩,⟨Z626,(R Z1631 u28 28),(R u121 Z3144 121),Z626⟩,⟨(R u114 Z897 114),(R u120 Z2054 120),Z3577,(R u114 Z897 114)⟩,⟨Z1102,(R Z2379 u126 126),(R (R Z3958 u62 62) u126 126),Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1194,Z2463,(R u65 Z69 65)⟩,⟨(R u106 Z481 106),Z1508,(R u114 Z2798 114),(R u106 Z481 106)⟩,⟨(R u7 Z723 7),(R u106 Z1753 106),(R u120 Z3298 120),(R u7 Z723 7)⟩,⟨Z947,(R (R Z2194 u41 41) u59 59),Z3660,Z947⟩⟩,⟨⟨Z258,(R u121 (R u90 Z1271 90) 121),(R u121 Z2532 121),Z258⟩,⟨Z525,Z1559,(R u120 Z2902 120),Z525⟩,⟨Z774,Z1843,Z3382,Z774⟩,⟨(R Z994 u28 28),(R u60 Z2243 60),Z3762,(R Z994 u28 28)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2638,(R u7 Z343 7)⟩,⟨Z581,Z1588,(R u121 Z2943 121),Z581⟩,⟨(R u1 Z814 1),(R u101 Z1935 101),Z3477,(R u1 Z814 1)⟩,⟨Z1054,(R u101 Z2320 101),Z3864,Z1054⟩⟩,⟨⟨(R u65 Z424 65),(R u90 Z1432 90),(R u120 (R u114 Z2686 114) 120),(R u65 Z424 65)⟩,⟨Z644,Z1636,(R (R Z3232 u59 59) u61 61),Z644⟩,⟨(R u90 Z904 90),(R u121 (R u106 Z2093 106) 121),Z3591,(R u90 Z904 90)⟩,⟨(R u7 Z1137 7),Z2392,(R (R Z3997 u62 62) u126 126),(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1161 71),Z2414,Z4106⟩,⟨Z451,(R (R Z1469 u25 25) u61 61),(R u37 Z2716 37),Z451⟩,⟨Z653,Z1649,Z3258,Z653⟩,⟨(R u114 Z909 114),(R u106 Z2152 106),Z3619,(R u114 Z909 114)⟩⟩,⟨⟨Z156,Z1213,Z2479,Z156⟩,⟨Z496,(R u90 Z1532 90),(R (R Z2830 u39 39) u56 56),Z496⟩,⟨(R u71 Z746 71),Z1765,Z3317,(R u71 Z746 71)⟩,⟨Z961,Z2221,Z3718,Z961⟩⟩,⟨⟨(R Z295 u69 69),(R u121 Z1280 121),(R (R u114 Z2591 114) u122 122),(R Z295 u69 69)⟩,⟨(R Z540 u67 67),Z1565,(R u120 Z2909 120),(R Z540 u67 67)⟩,⟨Z791,(R u37 Z1876 37),Z3397,Z791⟩,⟨Z1018,(R u106 Z2260 106),Z3792,Z1018⟩⟩,⟨⟨(R u71 Z365 71),Z1390,Z2645,(R u71 Z365 71)⟩,⟨Z596,Z1605,(R u121 Z3038 121),Z596⟩,⟨Z859,Z2011,Z3515,Z859⟩,⟨(R Z1072 u69 69),Z2344,Z3881,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1172 71),Z2427,(R (R Z4151 u62 62) u126 126)⟩,⟨(R u106 Z470 106),Z1495,(R (R (R Z2775 u50 50) u56 56) u62 62),(R u106 Z470 106)⟩,⟨Z671,Z1656,Z3262,Z671⟩,⟨Z921,(R (R u106 Z2166 106) u122 122),Z3639,Z921⟩⟩,⟨⟨Z161,(R u120 Z1223 120),Z2486,Z161⟩,⟨Z503,(R Z1550 u126 126),(R u120 Z2837 120),Z503⟩,⟨Z758,Z1799,Z3328,Z758⟩,⟨(R Z969 u67 67),Z2230,Z3724,(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z321 71),(R (R u90 Z1336 90) u122 122),Z2601,(R u71 Z321 71)⟩,⟨(R Z569 u28 28),Z1580,(R u121 Z2936 121),(R Z569 u28 28)⟩,⟨Z800,(R u101 Z1892 101),Z3432,Z800⟩,⟨Z1022,Z2276,Z3825,Z1022⟩⟩,⟨⟨(R u71 Z370 71),(R u90 Z1421 90),Z2657,(R u71 Z370 71)⟩,⟨Z605,(R Z1627 u28 28),(R u60 (R (R Z3077 u28 28) u59 59) 60),Z605⟩,⟨(R u90 Z892 90),(R (R Z2034 u39 39) u56 56),Z3572,(R u90 Z892 90)⟩,⟨Z1087,(R u106 Z2366 106),Z3886,Z1087⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1184,Z2456,(R u65 Z64 65)⟩,⟨(R u90 Z478 90),Z1500,(R u114 Z2786 114),(R u90 Z478 90)⟩,⟨Z701,(R (R (R Z1733 u33 33) u42 42) u50 50),(R u60 Z3271 60),Z701⟩,⟨Z932,Z2170,Z3653,Z932⟩⟩,⟨⟨(R Z189 u67 67),(R u121 (R u90 Z1265 90) 121),(R u121 (R u114 Z2523 114) 121),(R Z189 u67 67)⟩,⟨Z520,Z1556,(R u120 Z2889 120),Z520⟩,⟨Z770,Z1818,Z3334,Z770⟩,⟨Z980,(R u60 Z2240 60),Z3757,Z980⟩⟩,⟨⟨(R u7 Z336 7),(R (R u90 Z1340 90) u122 122),(R (R Z2618 u49 49) u59 59),(R u7 Z336 7)⟩,⟨Z574,Z1584,(R u121 Z2940 121),Z574⟩,⟨Z804,(R u37 Z1907 37),Z3439,Z804⟩,⟨(R Z1046 u5 5),(R u101 Z2311 101),Z3860,(R Z1046 u5 5)⟩⟩,⟨⟨(R u1 Z392 1),Z1426,(R u114 Z2677 114),(R u1 Z392 1)⟩,⟨Z631,(R Z1632 u28 28),(R u121 Z3149 121),Z631⟩,⟨(R u114 (R u90 Z899 90) 114),(R u120 Z2056 120),Z3578,(R u114 (R u90 Z899 90) 114)⟩,⟨Z1104,Z2382,(R (R Z3978 u62 62) u126 126),Z1104⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1196,Z2464,(R u65 Z70 65)⟩,⟨(R u106 (R u90 Z482 90) 106),Z1514,Z2806,(R u106 (R u90 Z482 90) 106)⟩,⟨(R u71 Z736 71),(R u114 Z1754 114),(R u120 Z3299 120),(R u71 Z736 71)⟩,⟨Z948,Z2217,Z3663,Z948⟩⟩,⟨⟨Z260,(R u121 Z1274 121),(R u114 Z2583 114),Z260⟩,⟨Z529,Z1560,(R u120 Z2904 120),Z529⟩,⟨Z775,Z1844,Z3384,Z775⟩,⟨(R Z995 u28 28),(R u106 Z2250 106),Z3763,(R Z995 u28 28)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2641,(R u7 Z344 7)⟩,⟨Z583,Z1589,(R u121 Z2944 121),Z583⟩,⟨(R u1 Z817 1),(R u101 Z1936 101),Z3508,(R u1 Z817 1)⟩,⟨Z1056,(R u101 Z2322 101),Z3866,Z1056⟩⟩,⟨⟨(R u65 Z431 65),(R u90 Z1434 90),(R u114 Z2689 114),(R u65 Z431 65)⟩,⟨(R Z647 u69 69),Z1638,(R (R Z3233 u59 59) u61 61),(R Z647 u69 69)⟩,⟨(R u114 (R u90 Z905 90) 114),(R u121 (R u106 Z2096 106) 121),Z3595,(R u114 (R u90 Z905 90) 114)⟩,⟨(R u7 Z1139 7),Z2401,(R (R Z4015 u62 62) u126 126),(R u7 Z1139 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
