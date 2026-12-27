import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2460810 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044931) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040468655) (lf 53332287332377) (lf 140203706269886)) (node (lf 1220629) (lf 16711622825) (lf 1843297) (lf 3391797)) (node (lf 53328528777241) (lf 17114325179) (lf 128108474212521) (lf 3482023)) (node (lf 57727649128487) (lf 1925315) (lf 9372026984762097385646) (lf 11274936360))) (node (node (node (lf 7231862348606289805445) (lf 138551887888456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 91882494582086001678942224) (lf 6241869851) (lf 3285391)) (node (lf 99516339626117) (lf 33539064504365) (lf 7181475939) (lf 3227973)) (node (lf 1351717) (lf 565315) (lf 62129722712165) (lf 3383707)) (node (lf 8560118009301034107016) (lf 14832738445) (lf 974947) (lf 123156845821996))) (node (node (node (lf 92368641532036) (lf 17047347326) (lf 92368641532036) (lf 92368641532036)) (lf 132503030800529) (lf 68725987057741) (lf 3244303)) (node (lf 32437673615379) (lf 106115557187757) (lf 108203214755541699262988326) (lf 3342675)) (node (lf 99517145063587) (lf 112713432342661) (lf 139104396091627) (lf 647192)) (node (lf 837765199746654370) (lf 123709085556937) (lf 2072757) (lf 126455917625396))) (node (node (node (lf 9961593105864873607174) (lf 16644866148) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 846777897163456660) (lf 123709890863261) (lf 3457315)) (node (lf 121506840682637) (lf 9298023808194401697948) (lf 57731139051561) (lf 3375461)) (node (lf 1368103) (lf 99135754527527676485861384) (lf 1957999) (lf 13892812828)) (node (lf 130304007577765) (lf 51132995624981) (lf 2072701) (lf 109964048269376)))) (node (node (node (node (lf 13020446852) (lf 16912449603) (lf 13020446852) (lf 13020446852)) (lf 12819226791) (lf 15101272277) (lf 8523751521)) (node (lf 29139004465171) (lf 94905178124558541550665770) (lf 106389051217826615441096736) (lf 3522869)) (node (lf 123705863938193) (lf 4362592317) (lf 136904835670185) (lf 3228023)) (node (lf 89464347826477860678565896) (lf 7315529805) (lf 111225344864161882050265136) (lf 125355600674856))) (node (node (node (lf 1122313) (lf 15033172047) (lf 1122313) (lf 1122313)) (lf 132503030849709) (lf 14967070875) (lf 3457285)) (node (lf 116560313360516) (lf 68723570860077) (lf 57731139264581) (lf 3375433)) (node (lf 55528357404707) (lf 1614019) (lf 68727060930661) (lf 13422362631)) (node (lf 58827831877675) (lf 647239) (lf 1007699) (lf 16644407340))) (node (node (node (lf 24740957888517) (lf 131955623329876) (lf 24740957888517) (lf 24740957888517)) (lf 3557187603) (lf 68725718491165) (lf 3375385)) (node (lf 14631256219) (lf 103916399599773) (lf 130857454854310) (lf 3473749)) (node (lf 99517413531813) (lf 8412670172896167502018) (lf 139104396091621) (lf 15301640216)) (node (lf 1417261) (lf 132505178579089) (lf 1135043460841767092) (lf 139650057355316))) (node (node (node (lf 3288473613) (lf 16644882534) (lf 3288473613) (lf 3288473613)) (lf 1564839) (lf 9298167940976811344076) (lf 3326247)) (node (lf 8117414157133615939724) (lf 69823350956079) (lf 128108608659625) (lf 3506533)) (node (lf 10847144907794593103878) (lf 8560226109437932765320) (lf 110621361578709332567638062) (lf 126454307012636)) (node (lf 8707709976289488486564) (lf 12544182333624451366932) (lf 14020088513050138345532) (lf 123158187999296)))) (node (node (node (node (lf 10000343173) (lf 13422420040) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 16711950553) (lf 8389533761)) (node (lf 29139004497941) (lf 104466222637226) (lf 123710025113761) (lf 3506491)) (node (lf 123156108116112) (lf 106115691421857) (lf 1925227) (lf 3219847)) (node (lf 128104984289447) (lf 7315628109) (lf 132507192074417) (lf 138549740404776))) (node (node (node (lf 22541666230281) (lf 15436734566) (lf 22541666230281) (lf 22541666230281)) (lf 106114751766697) (lf 68725987057755) (lf 3522821)) (node (lf 10330573028833030774804) (lf 68723839311925) (lf 13134568226422340206628) (lf 3162443)) (node (lf 55528357437477) (lf 55531042054213) (lf 62129722466349) (lf 17046683655)) (node (lf 96218878664867) (lf 1695943) (lf 679987) (lf 105565196386356))) (node (node (node (lf 95117487743109) (lf 125359358771296) (lf 95117487743109) (lf 95117487743109)) (lf 33538930286629) (lf 139103322218715) (lf 3522841)) (node (lf 85835946946058649289785356) (lf 106115557138589) (lf 62129454243941) (lf 3359067)) (node (lf 125906229469349) (lf 1630279) (lf 139104396091565) (lf 16912449560)) (node (lf 90673421238057828838834188) (lf 132506252353681) (lf 16712016057) (lf 123157785346106))) (node (node (node (lf 10805715081) (lf 138554572243056) (lf 10805715081) (lf 10805715081)) (lf 35737953542169) (lf 9298167940976408625308) (lf 3309867)) (node (lf 4228112411) (lf 11732696719620923834398) (lf 136904835915977) (lf 3424615)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 132507192058031) (lf 139648446742556)) (node (lf 8707709976289488437388) (lf 990910679573102740) (lf 2089087) (lf 16644571200)))) (node (node (node (node (lf 13221601413) (lf 125357748158536) (lf 13221601413) (lf 13221601413)) (lf 35737416605737) (lf 1117015867454554312) (lf 3187075)) (node (lf 46732801155093) (lf 104466155389082) (lf 1013431976714698912) (lf 3440961)) (node (lf 11208532131) (lf 869299194305118368) (lf 15906726059) (lf 3441021)) (node (lf 8560118009301034123428) (lf 15906513101) (lf 1085498367919390896) (lf 13087637548))) (node (node (node (lf 92918464454789) (lf 2031823) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607917) (lf 68725718605853) (lf 3195149)) (node (lf 1269787) (lf 68723570810925) (lf 1062977070777794724) (lf 3293515)) (node (lf 55528894341157) (lf 55531042021381) (lf 68726792233005) (lf 12080021528)) (node (lf 129204227498147) (lf 62128917192781) (lf 2040021) (lf 13893009460))) (node (node (node (lf 112711552966797) (lf 138553498501216) (lf 112711552966797) (lf 112711552966797)) (lf 11363464596172608782356) (lf 123709890928845) (lf 3440925)) (node (lf 88521223397525) (lf 139101174472861) (lf 62129454243881) (lf 3318163)) (node (lf 8412526040113757855906) (lf 1646665) (lf 139104127393965) (lf 98966515908636)) (node (lf 103915460059301) (lf 12470404363979179180050) (lf 8523849851) (lf 16644522042))) (node (node (node (lf 14027071633) (lf 139654889193596) (lf 14027071633) (lf 14027071633)) (lf 12416622761) (lf 140202833862875) (lf 3522861)) (node (lf 35736342749209) (lf 12953575599) (lf 132506789388489) (lf 3309933)) (node (lf 15503581351) (lf 1925325) (lf 140203773452463) (lf 105564391079976)) (node (lf 7449485359) (lf 1827015) (lf 17114710238) (lf 15033172035))))) (node (node (node (node (node (lf 1335429) (lf 16107724912) (lf 1335429) (lf 1335429)) (lf 11745452199) (lf 48933972287513) (lf 8523849841)) (node (lf 15944596496403) (lf 106115288703145) (lf 6510338081) (lf 3424565)) (node (lf 53328528744465) (lf 140200551866543) (lf 136905372803273) (lf 3359091)) (node (lf 89464347826477860678582308) (lf 1925339) (lf 9372022478413690945710) (lf 13892911144))) (node (node (node (lf 73735) (lf 139651399532616) (lf 73735) (lf 73735)) (lf 91882494649641645491191824) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 117108525670533) (lf 33539064504349) (lf 6778806307) (lf 3211591)) (node (lf 24741763391523) (lf 581699) (lf 68726792478821) (lf 3408255)) (node (lf 1400875) (lf 15906480269) (lf 974931) (lf 125355869110316))) (node (node (node (lf 109960827576452) (lf 123159530176596) (lf 109960827576452) (lf 109960827576452)) (lf 132504104607889) (lf 68725987057693) (lf 3293455)) (node (lf 10404368998033204142098) (lf 106115557187741) (lf 131407277777095) (lf 3375445)) (node (lf 125905424130211) (lf 117111478853765) (lf 132507057873069) (lf 1695768)) (node (lf 1053937981860438178) (lf 132505178579145) (lf 1876181) (lf 131953475846196))) (node (node (node (lf 1433745) (lf 138553766936676) (lf 1433745) (lf 1433745)) (lf 12819308711) (lf 139103322218653) (lf 3522851)) (node (lf 121508719763613) (lf 9298010295745849426076) (lf 62129453998121) (lf 3391845)) (node (lf 56627600613411) (lf 128106595147913) (lf 62129856929895) (lf 116558702215196)) (node (lf 130304812916909) (lf 51133264076869) (lf 8389615725) (lf 12885549120)))) (node (node (node (node (lf 1089541) (lf 16913031292) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 14564368585) (lf 8523751489)) (node (lf 46731190509587) (lf 94905178124558541550665754) (lf 123710025212113) (lf 3359035)) (node (lf 123708011454621) (lf 4362592305) (lf 9150666052579048063176) (lf 3252619)) (node (lf 97318121824421) (lf 6241755205) (lf 132507192107241) (lf 126455112319016))) (node (node (node (lf 22541129293829) (lf 15034081376) (lf 22541129293829) (lf 22541129293829)) (lf 106114751783081) (lf 122060556427418) (lf 3482023)) (node (lf 48930482233353) (lf 68723570860061) (lf 59930162520101) (lf 3408201)) (node (lf 55528894275619) (lf 1630403) (lf 62129722662989) (lf 16107044871)) (node (lf 32438747488291) (lf 778319) (lf 1007667) (lf 138550008840236))) (node (node (node (lf 42334217805837) (lf 16644735060) (lf 42334217805837) (lf 42334217805837)) (lf 3959840803) (lf 105180088500219139439820828) (lf 3408153)) (node (lf 1286173) (lf 139100906021037) (lf 127558852591782) (lf 3490133)) (node (lf 95119098552453) (lf 8412634141899923931268) (lf 132507057823949) (lf 15435874328)) (node (lf 59926672416811) (lf 132506252353737) (lf 8523800679) (lf 105565599039546))) (node (node (node (lf 9731940489) (lf 138553901154406) (lf 9731940489) (lf 9731940489)) (lf 12752191654) (lf 8265136760400524181660) (lf 3408169)) (node (lf 8117414155484147122316) (lf 69823350956063) (lf 136905372803303) (lf 3539301)) (node (lf 11342766243) (lf 8560262138234951729288) (lf 132507192090855) (lf 131951865233436)) (node (lf 8707655931444491223180) (lf 12544200348022960848916) (lf 16980484317) (lf 125357211287616)))) (node (node (node (node (lf 11074084997) (lf 13893173320) (lf 11074084997) (lf 11074084997)) (lf 26941189365801) (lf 16711885001) (lf 8389402689)) (node (lf 46731190542357) (lf 104466222637210) (lf 123709890896033) (lf 3309887)) (node (lf 1335331) (lf 106115288670369) (lf 7315742763) (lf 3375485)) (node (lf 97318121808009) (lf 6241755149) (lf 132507057660081) (lf 139649252048936))) (node (node (node (lf 40133852274697) (lf 16107044943) (lf 40133852274697) (lf 40133852274697)) (lf 97318390276241) (lf 53332555816989) (lf 3547567)) (node (lf 10330573028832560971784) (lf 68723839311917) (lf 13134550210374361710628) (lf 3195211)) (node (lf 55528894308389) (lf 46734143692805) (lf 68726792429645) (lf 10469212184)) (node (lf 102816082665643) (lf 1827023) (lf 13651140118577370775602) (lf 13087703092))) (node (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (lf 31339638464533) (lf 123709890977949) (lf 3244315)) (node (lf 85837127663781805736280084) (lf 139101174472885) (lf 57731273498697) (lf 3244381)) (node (lf 125905424130181) (lf 12027628456416746422278) (lf 132507057627309) (lf 17046683672)) (node (lf 90673421238059478307602444) (lf 8265082710607389065360) (lf 16711884985) (lf 125356808634426))) (node (node (node (lf 11879456905) (lf 139654083887216) (lf 11879456905) (lf 11879456905)) (lf 31339638497305) (lf 1826911) (lf 3391789)) (node (lf 6375858207) (lf 12953575611) (lf 136904835915945) (lf 3457383)) (node (lf 15503532199) (lf 1695949) (lf 140203907735727) (lf 94569274638376)) (node (lf 1433647) (lf 14967054535) (lf 8523735103) (lf 138551351017536)))) (node (node (node (node (lf 11074183301) (lf 126457259802696) (lf 11074183301) (lf 11074183301)) (lf 26941055115281) (lf 1794139) (lf 3195139)) (node (lf 29139004465157) (lf 1548349) (lf 1013431976446263456) (lf 3522881)) (node (lf 11476967587) (lf 869299194305052832) (lf 16040943787) (lf 3473789)) (node (lf 8560081976655523119240) (lf 14832738501) (lf 1085498367650955440) (lf 109962706092076))) (node (node (node (lf 110510650499205) (lf 16912449615) (lf 110510650499205) (lf 110510650499205)) (lf 132503030833297) (lf 53332555767885) (lf 3244301)) (node (lf 32437673631771) (lf 68723570810909) (lf 1892455) (lf 3342667)) (node (lf 55528357404677) (lf 97926090784102505085681668) (lf 110016382146554406048989228) (lf 12482723864)) (node (lf 129205167038635) (lf 62128917192777) (lf 2039989) (lf 116560312827956))) (node (node (node (lf 918820095555379332) (lf 139653010145376) (lf 918820095555379332) (lf 918820095555379332)) (lf 11363446580124630417428) (lf 139103322218709) (lf 3490077)) (node (lf 88521223397517) (lf 139100905906333) (lf 57731273269289) (lf 3342687)) (node (lf 8412526037914533249156) (lf 99135754527527676485877828) (lf 9298240007368016167116) (lf 105563585773596)) (node (lf 95119232770189) (lf 1744981) (lf 8389615675) (lf 138550948364346))) (node (node (lf 14027202705) (lf 16711622837) (lf 17114603743) (lf 3178801)) (node (lf 53328528793625) (lf 17114341567) (lf 132506789388457) (lf 3211631)) (node (lf 1035923583082487970) (lf 1794255) (lf 9372026984762366017742) (lf 11274838056)) (node (lf 11879702699) (lf 14899937478) (lf 17114710206) (lf 15033983072))))) (node (node (node (node (node (lf 1597573) (lf 2031683) (lf 1597573) (lf 1597573)) (lf 12819226795) (lf 53332287234073) (lf 8523849825)) (node (lf 29138736029715) (lf 136902151184553) (lf 6510321753) (lf 3473717)) (node (lf 53330676293657) (lf 17114325167) (lf 136905372803241) (lf 3424627)) (node (lf 89464347826474012186542088) (lf 1053962173398220994) (lf 1974385) (lf 116559507521576))) (node (node (node (lf 319495) (lf 14227767375) (lf 319495) (lf 319495)) (lf 97318524526761) (lf 14967087323) (lf 3350935)) (node (lf 116558702747780) (lf 68723570860085) (lf 6913024035) (lf 3227975)) (node (lf 55528088969251) (lf 680003) (lf 59930565189677) (lf 3277185)) (node (lf 32438747504683) (lf 8707854109071898083468) (lf 974899) (lf 126455380754476))) (node (node (node (lf 1155085) (lf 125358553464916) (lf 1155085) (lf 1155085)) (lf 3959857203) (lf 51132995575837) (lf 3326223)) (node (lf 120409073885339) (lf 139101174472891) (lf 131407277777063) (lf 3391829)) (node (lf 99517413499043) (lf 125907571875973) (lf 130307900350637) (lf 14227767320)) (node (lf 1053944578930204834) (lf 114912724066449) (lf 1876149) (lf 16644472884))) (node (node (node (lf 13825851536) (lf 139653278580836) (lf 13825851536) (lf 13825851536)) (lf 1564857) (lf 121510330736797) (lf 3211559)) (node (lf 6936696433977169445004) (lf 1564735) (lf 132506789404901) (lf 3424613)) (node (lf 56628003282983) (lf 8560262142083443769540) (lf 69826572574823) (lf 123155772080156)) (node (lf 130304812884133) (lf 12544200349672429731908) (lf 8389501021) (lf 13893107776)))) (node (node (node (node (lf 4630618117) (lf 17046683715) (lf 4630618117) (lf 4630618117)) (lf 16040583343) (lf 16711885013) (lf 8523620417)) (node (lf 46732801122323) (lf 94905178115550791936065562) (lf 123710025212065) (lf 3391803)) (node (lf 123708011454609) (lf 4362592289) (lf 8855486620552901755048) (lf 3449251)) (node (lf 92919941079177) (lf 7315497029) (lf 132507192107185) (lf 131952670539816))) (node (node (node (lf 22541666164741) (lf 15301640271) (lf 22541666164741) (lf 22541666164741)) (lf 132503030849705) (lf 1810525) (lf 3490053)) (node (lf 10330428900450345582600) (lf 35738221977645) (lf 59930162274341) (lf 3457353)) (node (lf 29140078370853) (lf 1613893) (lf 62129722662957) (lf 2031623)) (node (lf 58827831894059) (lf 909391) (lf 811091) (lf 139649520484396))) (node (node (node (lf 9887797112474236461060) (lf 138552693194836) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1482805) (lf 105181121531399715726917660) (lf 3473689)) (node (lf 15944730714125) (lf 139100906021021) (lf 130857387475110) (lf 3539285)) (node (lf 125905692598437) (lf 8412670170696942895236) (lf 132507057823917) (lf 16107044888)) (node (lf 59926403964941) (lf 123709085524113) (lf 205617131085926) (lf 109963645616186))) (node (node (node (lf 10805715085) (lf 139653412798566) (lf 10805715085) (lf 10805715085)) (lf 1515577) (lf 9298167940976811344028) (lf 3457321)) (node (lf 8117414157133615890572) (lf 69823216705583) (lf 132506789404873) (lf 3359079)) (node (lf 127004935774371) (lf 8560262142083443769480) (lf 140203907735787) (lf 16644276252)) (node (lf 8707709976289488486540) (lf 12544200349672429617172) (lf 16980484285) (lf 126456722931776)))) (node (node (node (node (lf 13221568645) (lf 116561655005256) (lf 13221568645) (lf 13221568645)) (lf 35737416622125) (lf 123709622493385) (lf 7584096321)) (node (lf 29138736029701) (lf 855787295844155546) (lf 1013431976714764496) (lf 3350935)) (node (lf 2617548835) (lf 7121298999747529801888) (lf 7449960491) (lf 3391869)) (node (lf 128105521225897) (lf 7315496973) (lf 1085498367919587536) (lf 98967589650476))) (node (node (node (lf 40134926082057) (lf 16107823216) (lf 40134926082057) (lf 40134926082057)) (lf 132503030833321) (lf 68725718605909) (lf 3211529)) (node (lf 10330573028833030774792) (lf 68723839311901) (lf 13134568224772871192612) (lf 3244363)) (node (lf 55528088969221) (lf 55530236715013) (lf 68726792429613) (lf 11274616856)) (node (lf 129204361732267) (lf 1958095) (lf 2072825) (lf 109963242962996))) (node (node (node (lf 112711552868493) (lf 131956428636256) (lf 112711552868493) (lf 112711552868493)) (lf 93089501971846011145191444) (lf 139103053766869) (lf 3326235)) (node (lf 85837127663781805736280076) (lf 106115557073053) (lf 57731273498665) (lf 3277149)) (node (lf 99517413499013) (lf 15503794375) (lf 139104127590573) (lf 92369446043676)) (node (lf 97318390292645) (lf 6107603027) (lf 136904835801273) (lf 126456320278586))) (node (node (node (lf 14026940553) (lf 16913465468) (lf 14026940553) (lf 14026940553)) (lf 35737953443865) (lf 12913153249393756454942) (lf 3440941)) (node (lf 1318945) (lf 106115691405487) (lf 128108608430249) (lf 3506535)) (node (lf 11745419427) (lf 1679555) (lf 140203773485287) (lf 98967321215016)) (node (lf 3288719403) (lf 1827033) (lf 115457101795695841518534718) (lf 139650862661696)))) (node (node (node (node (lf 13221666949) (lf 131954818023496) (lf 13221666949) (lf 13221666949)) (lf 62125695672361) (lf 6376104027) (lf 3227907)) (node (lf 46731190509573) (lf 35738222026805) (lf 1013430876934635680) (lf 3547567)) (node (lf 11476983971) (lf 869299194036617376) (lf 130857723322538) (lf 3539325)) (node (lf 8560118005452542083208) (lf 15906480325) (lf 1085497268139327664) (lf 13892943916))) (node (node (node (lf 110512261111941) (lf 16913129596) (lf 110512261111941) (lf 110512261111941)) (lf 106114751733905) (lf 68725987057749) (lf 3162383)) (node (lf 32437539397651) (lf 68723570745373) (lf 108203214782563847118798918) (lf 3178833)) (node (lf 55528894275589) (lf 97926681079912863791333380) (lf 110016824881924623630434348) (lf 12885426200)) (node (lf 102816082649251) (lf 62128917192721) (lf 2072805) (lf 123157382692916))) (node (node (node (lf 918828892453707908) (lf 126459138850916) (lf 918828892453707908) (lf 918828892453707908)) (lf 11363464594523139899412) (lf 123709890928797) (lf 3522845)) (node (lf 121506840682651) (lf 7084401006900703232156) (lf 62129454227529) (lf 3408225)) (node (lf 8412526040113556504708) (lf 99135754527523827993837576) (lf 8855504637150434525356) (lf 13087506460)) (node (lf 130303739125925) (lf 48933972369477) (lf 8523833403) (lf 139650460008506))) (node (node (lf 7674638256168252833928) (lf 12953526441) (lf 17114587355) (lf 3309873)) (node (lf 18143888220177) (lf 140200686117039) (lf 136904835899593) (lf 3342703)) (node (lf 1384489) (lf 1925327) (lf 8855513644349823500462) (lf 13087604776)) (node (lf 11879702695) (lf 1777753) (lf 17114579134) (lf 15301640259))))) (node (node (node (node (node (lf 1597603) (lf 2031811) (lf 1597603) (lf 1597603)) (lf 16040452267) (lf 1549291054346862616) (lf 8523849793)) (node (lf 46730922074131) (lf 1116998273120764072) (lf 6510321697) (lf 3506485)) (node (lf 106113677893777) (lf 1581121) (lf 132506789159081) (lf 3539315)) (node (lf 89464347826477860678582280) (lf 1679437) (lf 62129856946225) (lf 123156577386536))) (node (node (node (lf 581639) (lf 14228774996) (lf 581639) (lf 581639)) (lf 106114751783085) (lf 14832853147) (lf 3449251)) (node (lf 116560313417877) (lf 33539064438813) (lf 1876069) (lf 3342663)) (node (lf 29140078338083) (lf 811075) (lf 68726792478765) (lf 11274616839)) (node (lf 32438613270563) (lf 663631) (lf 1007715) (lf 131952938975276))) (node (node (node (lf 24740957921293) (lf 126458065109076) (lf 24740957921293) (lf 24740957921293)) (lf 3557187619) (lf 68725718556701) (lf 3358995)) (node (lf 14631010459) (lf 103916399665325) (lf 130857454854342) (lf 3424597)) (node (lf 125905692565667) (lf 117111747289221) (lf 139104127639725) (lf 15033171992)) (node (lf 1053944579064422562) (lf 132506252353741) (lf 1745077) (lf 138550545711156))) (node (node (node (lf 1187857) (lf 131956831289446) (lf 1187857) (lf 1187857)) (lf 1515687) (lf 139103053652125) (lf 3227943)) (node (lf 8117414157133615939732) (lf 69823350956091) (lf 128108608659657) (lf 3457381)) (node (lf 10846892702916925472774) (lf 7969930299079227113608) (lf 110620845065368920025317422) (lf 125354795368476)) (node (lf 6936768500368374268044) (lf 12544200349672429731860) (lf 8389369917) (lf 116561118134336)))) (node (node (node (node (lf 78582687194285503361908741) (lf 17047249022) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8781505959783715651750) (lf 15101272265) (lf 8389533793)) (node (lf 15944596496389) (lf 105015911211163) (lf 123710025179297) (lf 3440955)) (node (lf 105563922071696) (lf 96716463925156082222497824) (lf 9150666052578913616040) (lf 3187075)) (node (lf 128104447402149) (lf 5167947789) (lf 132507192074449) (lf 16644374568))) (node (node (node (lf 40133852209157) (lf 15302516836) (lf 40133852209157) (lf 40133852209157)) (lf 132504104607919) (lf 53332555817045) (lf 3514795)) (node (lf 10330573015638421438472) (lf 35738221977629) (lf 13134568226422340206660) (lf 3490121)) (node (lf 24741763391493) (lf 55530505183301) (lf 68727060930605) (lf 16912449543)) (node (lf 10994736874783114616866) (lf 1712335) (lf 811059) (lf 102266661453876))) (node (node (node (lf 9887797121270329483268) (lf 139652204838996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 31339638579221) (lf 123709890978005) (lf 3490073)) (node (lf 51129237069837) (lf 106115557138605) (lf 1908841) (lf 3342681)) (node (lf 99517145063557) (lf 8412670172895966150788) (lf 139104396091597) (lf 2031640)) (node (lf 90673421238059478307651620) (lf 132505178546321) (lf 16712016089) (lf 116560715481146))) (node (node (node (lf 11879456909) (lf 16644964464) (lf 11879456909) (lf 11879456909)) (lf 35737953542185) (lf 9298154428528259072156) (lf 3522857)) (node (lf 2214846491) (lf 69823216705567) (lf 132506789404841) (lf 3408231)) (node (lf 11745435815) (lf 8560262142083443753096) (lf 140203907735783) (lf 138548935098396)) (node (lf 8707709974640019669132) (lf 14832803989) (lf 139104060407996) (lf 131954281152576)))) (node (node (node (node (lf 11074117765) (lf 123158724870216) (lf 11074117765) (lf 11074117765)) (lf 35737416622121) (lf 136904298930377) (lf 1729450434148171840)) (node (lf 46730922074117) (lf 103366643761306) (lf 1013431976714764448) (lf 3408193)) (node (lf 87650737709102135901454371) (lf 869299194305118384) (lf 16040960235) (lf 3416479)) (node (lf 6789194545579406164104) (lf 14832771277) (lf 1085498367919587504) (lf 105564659515436))) (node (node (node (lf 79791760605864921497911300) (lf 2031695) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751766673) (lf 51133398294557) (lf 3178765)) (node (lf 84628054252200188107194376) (lf 33538661785629) (lf 13134568226422339960868) (lf 3260747)) (node (lf 29140078338053) (lf 55531042086981) (lf 59930162339885) (lf 11543085080)) (node (lf 102815948431523) (lf 1712209) (lf 2040037) (lf 12080242740))) (node (node (node (lf 95118293049477) (lf 16644833376) (lf 95118293049477) (lf 95118293049477)) (lf 11363464596172608782372) (lf 139103053766813) (lf 3391773)) (node (lf 85837127663781805736230924) (lf 139101174472877) (lf 62129454243913) (lf 3244383)) (node (lf 125905692565637) (lf 1035941177416278210) (lf 130307497500845) (lf 94568469331996)) (node (lf 130304007577771) (lf 5704933395) (lf 136904768684216) (lf 131953878499386))) (node (node (node (lf 11879587985) (lf 17047683198) (lf 11879587985) (lf 11879587985)) (lf 12953526453) (lf 15101321435) (lf 3457325)) (node (lf 18144022470681) (lf 140200686117051) (lf 136905372803301) (lf 3539303)) (node (lf 15503515811) (lf 1794253) (lf 140203773485231) (lf 102265856147496)) (node (lf 3288719399) (lf 1777863) (lf 140203773386943) (lf 13422362691)))) (node (node (node (node (lf 13221798021) (lf 16644636744) (lf 13221798021) (lf 13221798021)) (lf 62126769446953) (lf 6241869907) (lf 3252619)) (node (lf 46732801187861) (lf 68723839311931) (lf 6913040483) (lf 3178821)) (node (lf 93469629776035) (lf 869298094524989600) (lf 1941613) (lf 3359103)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 1007735) (lf 116559775957036))) (node (node (node (lf 110512261177481) (lf 17046683727) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607913) (lf 53332555767837) (lf 3211535)) (node (lf 50031738724379) (lf 106115557187765) (lf 108203214782563847118798886) (lf 3227987)) (node (lf 95119098552483) (lf 117111747322053) (lf 132507057873125) (lf 13422362648)) (node (lf 129205167055019) (lf 101553901283135817486237712) (lf 2072789) (lf 125356405981236))) (node (node (node (lf 385055) (lf 131956697071716) (lf 385055) (lf 385055)) (lf 11363464596172608667668) (lf 139103322218701) (lf 3359011)) (node (lf 86322065875085) (lf 9298023808194401697964) (lf 62129454227497) (lf 3514795)) (node (lf 8412526040113757855876) (lf 99135754527527676485877768) (lf 9298226494919463764140) (lf 109961632350236)) (node (lf 130304812884139) (lf 48933972369429) (lf 8255135803) (lf 13087801408))) (node (node (lf 10109185075051814354963) (lf 16711688377) (lf 1144037465621479630) (lf 3375413)) (node (lf 35736342732825) (lf 12819325103) (lf 136904835899561) (lf 3441009)) (node (lf 26940786663433) (lf 1794243) (lf 9372026984762365821102) (lf 109962437656616)) (node (lf 12819243183) (lf 53332287332425) (lf 140203706269886) (lf 15436636262))))))
set_option maxRecDepth 524288 in
private def p2460810 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeb42b443bf874e0efa19ec32106790eae1d6856686a70eac23a433b86420cea01bc023006d009e013835284030ed41004a01876624b21e9c3af07a515f61da857c88ff0ecc23f434986520d221a5c32906950d36194834c8af70ed42bd457f876a15fa2c0c3b50b01160e1da858286af0cac1ab4999840e26624ffc3cd00c927f62b289fb893e12fa4fcc2fb063927de23d849693eb0d5426349f381d227c621480c88c37186c00049ef8072065a345c7210d15237603b88dc93db16bc25849eb803602a24f4c47b0796103c24a49e7873201f2381c7210e0527960db8290837306e408f46b386e2159c35987110df50a3e14781e693c709ac0b788a893c3192c05849df884a17f246cc8d904b10e861cf83a103d927762b9859893b70b244ecc1bb0521275e39a81330e9127562b985fa93a704cc42f4225844a08cc0324229847608a403249d184860f442cc49c78586247c4e349cf818e0a4a4e6c3b3075e126a4e5c1330f4526ee1cf8468935b26b44dd434f86520d3a4e4c2c1138f0bdc18d49c589da15bc2cd446f819611ba4e1c56d0a8616624e0c35507f526fe12d866d030526f60b7826a9377166c2ce839f0a2e0e124dcc42507f526de1cd839706c926d617c8064936725e43138256936304e40968788935f11ec1fd49ad86520cac1b249ab85f624024d4c09f0e65269e4548318934b08f446b49a3860a0192443c379110d266e4cd84b493430ed41d7859a933f0b0c149492f847a0192238c5350a5e217a236c47106ee11b201ec03d125d26762d285a31311266e196836e849f16c412783e89333146c0e1416d827e05b40db811e932f09044cac03f033d264e12282a504b926462b784ed09911a8638586a0931f15bc263498d80e20044020498b84620c5a4c4c25911660f9a4c3c5050bad2616141826093070ac43fa46bb8d760dc24c0c13309be06224bfc0b70d0209624bec245053a09624bdc2d104c125e62d585af0bd21b9c258497791be12ba4bac563111125ce21e83e692e3140c4b7c4170bad25b62d483e691470a94451496b84e2097a4adc33112b5250612d88d98b620f9a336c8d90cd9242e2f4890b07cd1c6e11b822700c918f631e80608dcf1c6c3734651880a2502319c6330ca125a613887f48c7f18fc03049678d0202da4b2c89104b918ae315866c92c70584135496184f2257e0b9826a92bb024c4a046b58d6a0dc245bc42d0bdd1b1645b86c492b7127c25749598662137425b4957805206224aac09912a7100408280b0928b05844a24951813e253e21f8946929b12cc2d683e8928f0ffc4a3494b820202c24a4c41110b5251e19883ec928b0b941354941820225024a1c403128300d405b493f81320fa249ec5070b3924ee0b5826a825f04bc0c446b78daa18861b886210d6d24e602c81f0926f080c08e81c68c9f1b7c327468383fe01cc03246278d061a14313862b0e321b9c2f485a7096124ce1508932926b0b2c0dd81ee9267091445844e786aa139c265470f85aa22ac18f46b189d206621dec91f06390ee61dc83bd06e20134358870f0c6d24c604c825e82bf0bcc149415982b2000c0af492f82a60672496c07700c924ae2b7892988f617e2493c8a90939249623b83fa845b08b4032492382e6132a490c56f0bf1247e121822f00c924761e7806492370f44032420180ee080403246198c321ac41b84919893e12c248bc5170afe08341038290922b026420182590b620fa2489c5dd051124460298908921f224412b490d8f8a04cc430490b8e321b1e38686c69213019432dc1b30cb5241e35983708cb70bfc148462f8c5e196a482c30300c9240e344825c920311ec2fe48ff827e047a47ec13f032d23ee0db829691f30bd403248f78b8221d247ac61310e90f061e0849c91e70bf403248f191660fa2477c2b10ea123b615682b10f5523ae459825c8caf1c5c32b48e9846a15442ce48e7846a0682472c56f0bf51c6e380871a91c70bec2fd48e1912212ca46fc6e70e021b2246ec1ff00c9236e115816f033d236631586848cbb18cc32e46778e0219da46bc22b00c91b8e38b86e291ab06840cf811902b9234e15d844301ad234615d84470bd1233e1aa84ca8ce71c5c33948cd8d061c3433a48bd917a1b12463c8c7046208d43f748c78f2e08fc3d34255855e231c12a88cb8cf61a5a464c14d032d231e157830e918b209c03248c387961272372c70d0dc9230611f859a917f01841b8863f0e221aca45ec7170db91bc638686f091771b8438fc7210e3d1a263198688917302cc340c681116f1c5c32548b585f617f2459c6cb0d0d1c0e38185b28c8b014c0f8462580c2189432248b1825a095a457c2b9115b04e412b48ab820e0192454c10d00c9229e12285e904b2229644287188d9718bc36548a3848a096208dc1f103da046c0e347158e2e1c52450c3d10931227e1418316913b1b84376c7210dd9226e27d82410342226603a859c912f035c0698049017a02ec44ac00100c2186c388863e8c3f035c069804f017a18ec30ec0010c3e1872449c4b111231a14447c7010dcd2236187869b8c661a6a445c7170d89222600083710c3a1c2c35a4887870611ba442c6270d05220e1e882410b3519ee38b86808c7b18f4387867a91030b2414781ec90ff0424032487d8bee166243dc4ef02e6067a1c0c3810011) (q (ReplayFast.packedGroup 6 0xbe44da887911520f342b285cb0bba17d4239849a8b0f20f41358161137e08442c3831d097e22a42e5820b11c621e24d3c2f30582196c4d34a43907a290a515c521093e024c41e8a2b0fe61ffc09984b30dd61a24521c25b04be091414d82b70fb61eac511865b115128ae24f87ff02660abc4bac4b312bb224449846f5899e13ac282850309ee21ac3c8882110c6127c1988403012614843ff852b826628aa092c1250dea21c4282852a8deb1bd445ec5b710c51bd60928859087e0404200809307762084284852b8f22148613987fe877716141dd88bd128d049642c84cf0b6e218c09287910a0a13cc438886b093e2a1a092c4cf10b216dc431895d1042140c43884f110d604042008093024a1a7c5054125893e100441d88090e5e168c1ea83d70d4a1bd43748975096612bc09a81250a5614844444975893e0ce419b8975004e1a8c30d8125148525d626084bd02c625d2543c1010802024c30a86090fe621e413f82fb04d6238c0b085610162192432586ed111612fc2d18a0a950b09fc3f948bd917a21c424484730c2a18243f988b510f11a7e34f86cc95070f2c1b74a8188b20f1c24e49ff93fe1272538c52514e129fe2b9847b1152126a2bbc5770bf529f611c82d5063529ee29a8a108d8b1b140594a79895e16b41f246558796105c24e40c385120a2c28980c30caa1aea359c2cf0d6529de3d082d50ec929d63ac82d50f2903de05d80f701a525ce200897294e71c6436383ec8c8b08dc3224a71894228423ccc0530f311ace18c831f046e23ca0fcc1f90d6529be2b685f894db1ad4251861c8cfb13b4111c1770991045631f80610c3619f4111811494d70a7c15287b094d319f4111453b8a760dc437c46b7851a0a2407880c288971adc2254a5585a20b3c3ab4a4d8946295250eca1d149a22fa2b1c5630979299e13b891f063d04be016812e94cb00c405a4a63804e13020c3c02d026a062208ac189022a061a521ca31148614ac34e4a6184ee0bec13540878a56148425686bb00020f5c04383e894bf20f400380050dbd297617289008437086c0c44a5b806203f405b40098aa2156441a8007000a002252cc161097d295e122889494ab0494258470980ae1aba34fc63301610cf635d861900021a7c12587090679294e1f3838b07d11b5631086d5089929463328168949f0f5405f8437083a108a526c32506420fa2525c02d0165292607c80b0883b0f5420e83e6948f02644be41038062040c05a4a45864a0c9c3814a43946212dc19b869c8d5b1e0c00280070d59288616b8a209483140c51fc4130bad28f620888589477000c0544a398cce05a251bc90110ad28d648f831a946702a40764a318a4212842584a2f87aa10bc1f34a2d88fa17e2514ca29103d28ae25986eb0dd21a24365825b0b6224fa514c035080602ca513c1d3039e01340d48a258c3218da511c27f14431c6c18f4a1f8d4218ea368c7e50da1250e1228035080622e444a468192621a044a146b9800a1ae24e5c12d1395287601180b28d4b193c05846618d4a1c44013825b097a19843424a1b85d20bac3164a1984b61a1c50ac64f12a51af624f84d509610efe1df86190d792576049843f142a257250bc6eb09652856325888b128d284e31980ae920f1ee44834a11826212c2507c88b07d9283623f83fa94171004049843f07cd282619884b2940f104c27885d6940b13c42644a038b7a21824fbc2d7135b15442f74807800a201a4cfc51f0bdd24d60188103016d242601a84e3031112960d384a50c81011e10d804703a51e7620889f68d2b1e743d3854f000a1a52483c007000a1b02368c007000a1b42050c0a10db1225604c8258901f19c40d74695800e1a52405c35506cd1ae600386b8900f001c36c4803834a22523ffc5b50b761f1a3fdc13103111f7e164805303cd1ece16486448f3308dc3bec3cd00f91d7623b842a8e430c0414c4717818a24d2388c24704921872386c30105211c2e01c807c8e13128c38147078f1214a43c647058eaa04cc3b3470183da079c2a1854d000e00140ad43858fca06ec00281b70da10d5e164890886470ec41ab402787520c8c0134007800e0e12002c0050709002640180088de71fec00446df9016002236cc80700111b463ef80088d831ecc00446bf8ffe002235cc75d00111abe40780088d5b1df400446958f3200221bfc37f00110cae195800886eb0dd4004432986520022000c695000119a634a86688cab1a5432a43718db20dc2030c6d900c1173638585cc87b31c2c1ec46678e16199a352c70b0d491a7638889068c371c4430d46398e2218e208bc69d022d003e34e800e8cdf1a7433746798d3a19e2323c70d0c8d1a3638b868c8c471b7c31146638dbe1aba318c7010c6118a638086288cc31c04379465f8e021ab2211c72108451906390864080ff1c8403f45cd8e1217322d9c7070b65191e38285b288471b4421143d98d7e0f62321c6c107b10dc635c8370822f198c08b46418cbe045a318c661022d01fe323807e80c3190c030462d8c820182007c631001d18a6314800e8c4718b400740018c46000244bc2a7112d265e4d089ac87730e9c1dc46b3875a1aca4aec3ff12b924461648910922f0ed448b493585e6267a46dc507132d15a62a389348acf09f446d4169804a05a20b3c02502cd0f6619283d888eb) (ReplayFast.packedGroup 6 0x24ec135817300ca15f411e8379063a2bac1a4806d00e2029c1fa85d70702063c010425195ae16ec16f8ad904da09445838b0905f6019411e89450c1e205a128cad70b7616e416f826d04a22bcc58482fb118a08f44a2860f1085094656b826d04a62c2c2dd825114ed094e12882df0b76094c53bc6110f61094e307852908060cc414d85bb09ba09b43de82530eb2042c161873b0bb6169c216879c8b4f17a438c86c70dca29e2129c403066216ec049844707da1b24447895b12461f02128c33105be100c26e852915b209b413882530e32093c4ac84af04a204e42d385e90c1e10b42238b1b14ee2b5c1368b0a849f0b7c04c827115ae2b6413686eb0dd21a24365824f07da10b421e844716362c7c5854b1d85722c7258fc29b14ee2c7609c825c96372b5c13687e90eb62c2443f879c94ef29dc20888f108f6175c1918b19898617e2129c4dd06621b1c372825315652c564c7856f15370fcc2fc42df8b6a1d441368ad90b762a6c16f874d162a13cc191860f11e21d1a58ac5d70f9a0bec308873c85bf2c243a18505024a019458b82fb060209a416f8199033e079444c4a9b84da16d43a88a9b0e9a1d0c5858b150e792c5e3e685d6962b14142eb8b1388222c46309874695371d0c1368b110e8e2c4c39e8aa1062e2a6c18f4b138b6a18443a8425384a62562588c5b5161f183c3a84b0d86020c5a585caa115692b7656e87c6961305bc182826a960f1f8413887b4960b0664009819e960708cc01c814b03412c063de82710fd12bfe15282a90f292bce57987ba95fb1f0413887ec95f70bcc135816f125e2bd257cc7bf04e21faa57bc509082e2a7257ac2c311560c52579c2710fcd2bc61e7859c95df0bcc18b48eb91d6282a576c73b0bb617a2575c2fb04d60c740b788aa95d30bf44ea4ae7893e134425849a993520972572c51f0b3927f62e589fc95c7142451f4ae18fde09c43e1496992d21f2256fc5b50ffe2b7613887f295b71ee413887e495b314241368a3e95af0ed41d985f895ab16742cd820b15a7145c2c14ad1893e134425f4acf8b7216ec3dd4acd807e0682565c095005e02da0d6c6b5035a18b2564c4790bf92b1e1a7877904e21cd21a7c26f04e61cf200ac015069d1f5e20184e10fad2b1642d88590c062152561c6130c2a21c20cec19900e60672491c4f312460fdc2eb4ac1818e0a5a55fc09f01221d1255ec2bb055e1fca3b0c15302860cac26546b98ec21ae255dc8390a9e15044034ab9806a101405b4209840a082408f4ab7854e0a2a461c41511852ad617d831695670fa42d684ae94db1cec3ec49c5894229b2472c8e5123e2712558c4b309620e3419d46678cce18b2557c12b0c392ab609984b6955715ac4fa4aa98796166a4e2c9c5079e23ca553c2fb04030c641008316954b13cc2848322954703d418e4aa1847a08ac14288f3063228042fe4a9f82160c7a54ec2850bad2a6e17e88a88cab105c1e5836506da0054020807100e6195424d8425132d2a6617d88e3098a09aa39dc73b0b761eba54bc271012203fc4b3896a8dc714a409989810cd619ec37189ed93da095a54ac5290266246239dc73b0b721f3a545c107136a2a2a549c4f312451f5e19885208e771cec2da87db0fae1f2c3098a928faf1cec2da87db0fae2a4e20887d0877b0bec2fe848f07791f5e30287dd0fa70bec3e6c3f50bf91cee2da87db0e7609fc3e586130c0e1f443ee877784ca240239dc73b0eee16d43ed86110fad1dde2da87db0f961ddc3ee82fb12021f4439d860f0fad1dde39d8a930fad1cee2db87d30bae133c28287770a061f34198873b08061482549c5b50c061f6a52cc56114b10bae26f813303050ba617482eb117d2a4629188be93fb13444fe4a8f8b761bd22d9c59504021672256c5b30e061a24361871304ba0fac25685e8951b09fc17d8a8b8e360c5a31bc63700992a261fb84ca86b70d6c25e86ed0d511a0604c86808ca3024432846bd82661af2543c28511af290c4da88d7062d290e083823d063d28ae10e890893c719b448445218132148234fc0ff0d3e0f9a4dfc7030cfd269e13a821f1211245614c82910586031a37ac2b1053e1eba36fc7cb0b7629aa31cc209041617ea260c5a307ae130430d86a3004d08b6101822c89ff279436f422d823a070a092c241045903c6267883b10121cbc04981250dea21c407887910a1213cc27f882110d60c8c4318403093e0cc4208863911e221e448a847305021ffc2c387f3134e222c37183e907da2534257841f010f04ac09e8086934f172c3778723097e058413582e505e617d42ee87da8b0f100c04980ff04e20abc2c3494593c60c7248ac41107f523c620889ae8c7315944d788788b0f2784295c67b11162452078c8bd0126133c078886b09e2208420183310ffe148613981330a5616bc2d688f104b503c6253817d0dea21c409284cf097603c4286427b81ea125a078c52114560cdc19c849f012620ec397858704f609fc3e387f3026603fc10f82af12621a1c34288850c9e18bc315888f0d3226040c184b1061e00c40b2852d01e20f8c05840f181a6035c078804f0c7218fa2c3c52101261ffc09985870fe603fc10f82af12621a14442862b0d32060c4a2830e8b0f105c3ff8133093e20f4521867f0d0a1bb438f888f096214b43d589a70fb609142c382e505f6))) (q (ReplayFast.packedGroup 6 0xb24137407380e60102137c1b704dd286e16481b7122207b438d8b4710e21fcc137c70d0c1621e20c3c5cb093e09bc0c481870062198450d45818e1a1602467c4f1119d2d2e3a687d710392d1e16481b7122207b438d8b469017104c4054b4981321d3a5a3c5ef0b6a118c43787f10c2a215a5a2cb3d160d0826164820913c92d06308886e93a71e344e987c28413171c10485b916812d0e430886f0a5221d25a0c5bf06021f7a59fc60b10e11f7e43b886f03df180c43a4147828e1f7c0f74209836e0b24148891111f608a410487009677161427184dd0f111f7e2a28b3a841306dc09f87df0412019259ec5590a8e001a380c1ed0aa61c0259dc557000d136659d8b3d10ba136442f4b3d89aa137c4334b3b8f121e34268878a89c72cec26f84e310312cee42f84e110392ce6308874c91f70b2406288fa966f02641f34a518c36294259ac2f705212cce17a82949663166c1cc8596965f10f44524b2d848a2c72595c5410bdd2ca602b81f0837f0bd40df8290963f0c7c18c824311e5264e1428992961714d419885a695d7222c4a04993847e0c7a452c2b90a6a04e42ed8993114a17a2542c1b303cd285606282928a3314641484683863e1a0c18c47fb89c21fea326c7ff0c9a13dc43185050f22140c41087510fae24762dc884c8c9b175c3ff85b70b7209b4431884d123a0a0413f826504ce1e443a887d71042233c3eb8821013204cc3f9886b12ae1934342895312d6291c585885905362af4536849509361dbc06e829292af135424f81330c56223c35e84b30a3e0cb42ce836f0422255a48ec5d7050224743d585b9109a16dc43185d704da1ffc3c8827f0ea21fcc04c87d7055a208457583cb0d0e285442c491d907a08a42dc884d0b6e218c3ff85d7107a2c7c1fd891d10f20a043c88a85165524762fc856f0ae624741914b1f8b7216dc3ff8b2908fa2c7c58383c90b2e15b452f4b2b90421f5c3a84b298bae0a0443c87510f22213443187d710422a161e588590c1a2a1258fc83d08fa019458385730b2d2c2e3f98099107a25ac523829b157a0ab4536876f0f560d5c32d823b079e166c2ce8543160e11f42c14b078aa6150c52f40eb818a03aa575c26d04be04cc1408790885703142154ad780c62c2a260c27d15d50c9619284c08d3f024c34f46e389be1b8a53fc3b514fd291e1388a46867b0c8419e4a8b84fa2c1a260c5ad0981293e56b806493ff0b5454549cd939a27fa2efc5df149d2aae13e8afa91af09f446b4a9589b22a52340c2730d012a5e1578a96951b0b5454644ff859213fa3b0c4e90ec108ae13e822a8cab140c32a4799821a1e62252c24b094927be11989ee92b7134c4ad49238502248a547c4eb131d1b7e54786de8c8b0b54322469580121a522b3c5670f1d29d62768aaa94ab295453a40098a8e0022403c839100d1df6164870901d91a9e4208005163d158e029877c804f0f541eb8001004d047608e817a804f1a9c35d80270ac51a7e223869e964f06cc148466d8cda095a592c7030dc12c8e37385e896430cd409e84b2963f210400386ae96370a045714b0b8afa0c8c1e6849b092a042444340778ade0f44191849b092a01dc4cb41d9893e134c25841d580a2007c00981d903aa0774149807d074a037406347d9854a2c2c17987d896170a6c15c831504621ea201ec03d0db12c1e41c850100ca08f611e8acc9603054c36c45558aaa07c257ec33107d12be6179826a93df052c4f74af3960a066409f86d889eb05cc27a88ce807b140401e456784e61f12115c56702de08ac579801303312bce03180430acd0bfe0b782ff04d52b7e16c84670bdd2b763bf82730f692b6e09c852d15cd2a1e16c8a8693170b5c4c54ad5847a00e40d04a9383e207ac16081c687a7024c4a742df8a0a09b42eb8411032216d42dd82df07a625a456e860516010f4e3a987510c0a1d1a16fc26d03220b7a1ddc5970b360e6403c83d285bf141411f89a10bae0fdc16f8a93063a09ac56a816f00f2019216fc23f13420be44da8269033e132c03a859d04a32b4c2cd419184da0b7c0c882510a0a175c3e98ade84a30644128824f8b6a21c20c8c25103220eec12787ef14f3184c42a424f84da16dc16f83bb14f2064456c85050b76175c56d8b07160216e41fe8b15161201940928af315fa10f419884d3093e093c28f85970b3a158403a81a1033e04840b084b30dc21ba437686cb097e168c1f2424f84da16dc16f83bb14f216ec56c85050bae2c5457e849f160e134c2dc8af30662064458083fd095e093c30987b0877709b41dd89458a0a0ef63e985d6877709b42db85bb0322094416f8ad910aa20d440e885f0f860bec20285b9161209ac471884902e615f4198806510ce146c28b824f047a134c24f895b09660c74238812100da07ac3d3419195f2094413683bd106a0bec584826b128a0eec0c885d6877b09b428285d715ae0ef257cc25105be09b42dd8ae10a0a10442eb489d913a12f253cc5bb15f129de18085fa925f183c30887e8918b0c7c18b82fd1155123e296813912ca2b9a1ddc2fb0bfa0ecc247892f13f1094e0f582e284a3161416f8ad904da16e42da8ad704a609443ff8adf1042213404c840316120bec032823d063a251457580f510b21dbc21f83ba84a72b5c2dd85b905be09b42db8ad915f22c2417d88e30bfa) (q (ReplayFast.packedGroup 6 0x13b41aa89f5099615c4455831b04c60c7a217c5a1085d1f96425881310ea093441380730fe2212c4098875062610ec42b8401013209cc2d185a504b61a1c3658b37085a27dc437884b062610ec30488568cef16842f785bd0a3e2184246c4df096110ee004881310ea02642e5886900e61fc4139817d049a16842d2843b0f520b5c2de890d10c2096c3eb8685103e223c1aa840f0fca0fec43784df0962147c2f7848d06360994510443b813209cc2d2843a8627212c04c80730fe209cc2d2831310ae1c6c3d4843b825a096c40988750b9621a4342888f140605f42d087d7103e1f94437842f8a5a137c5084313909601cc3f8831314da10bc3d482390c1221ba217c4010422204c43a809900e61fc413985a3025a0a84499899d0d0e1a14216843b087e10bc32786cb0cee24d449f8a030eda0b6440288370672267c5134313909610044098875013201cc3f882730b46169416282f30626276428c87a9025a096c34386cb116e2cda189c0730fe2212c4098875013209cc12685a30b4a0c4c3b68a0b0d9a1a2412d88278b7a2432189c00905e60b1414881fb0e2e201c233871b045a070c57c8a3b0626019403780ec902701cc3f8881305360a9415d82b914da1db43d488270e37002438d4827904e20ae3028856904f002417989db0e2e201c02c81470216118407686d9003600440f8839900fa0d5a409c0990b9621a4139817d0b46169444a86870c9e1b2c4b988570c0621bc51487e586aa103c2768a75079624943f2880706da0d041cd83c100e20102039c60700e51ee640f803501651e0e2788411119e099c2eb474386aa1952039c60d00e621d4362874280e716d403986678b7e212a039c0090f06172c434860d10ae199c039829b055e0a7415685bd0eda29b43d488610cb609bc3eb887f103e0d5c1aa83cd00a61b64076803b003a0d9a039c5cb10d2183442b827302fa168c2d288950d0e1b2c3dc832d127e100c40f8355124a182c4378a75157613b41e5880706da16741a080728f73172c434860d10ae16f443087d7103e0d543dc87e589da0f2c1b247b98c1621ba3c1c60d10ae1024207884b103e1f5c50146678c1a09cc2d185a5085a199c1fe86c50b6a215c22d846310961db404c82af13111b1651e88748ccf199c36288750e87182c380c64d10e11b16216827308be114422d84630c1616d42e588691096201c3b6886f01320abc53a899d0d73100c40f46818fae2122336c5a50cda0622333c60d0bab215c2da88588b03168c04c84030d8a2cda273c869103e139c430457b8b422ac21dac00906ae1b640a587b287670cc449f43b190d214144334001810a02540004009801220e21d7c66702d107fe0b08b4c801307fc00486030b01002641c8009106a0ebc1da83b10a0a16521d8c78307661ee441a8839076a0ebc00485950a06204c1d8882f0b72209c3eb8742876716ec41c43b19072002441a83af076a13dc2ca437d825a097a1bdc463059a17ba1b9c14b1651078e0a48984801320e400485b7105d00261be8373094e00242da855e801315ec41a83b106f60ed40048b0703c60ecc41884eb098d0ece28f83b30b761ee21d9c1ff06f60df41d78373076a181c3f282390b36140c409868105761ae438083af07662a7c08585d509351a0634087018c0a20aa0f1c37b160e147c0f181ff05360ebc1da86051056166c27585031062204c34087b9059e181c3f246818bb20ebc1d986bd02661b9438c85e9085a12642dc80f5104e1a043a1457b906a1e0c2bd8235107214144d0457b907215ec2c0c5b5107915ee1be83730bc216dc2af456385e60a42111c133121e1af20ffc3b5076617e44204147828e0b240db891103fe088c287c2290aa607b2111c2c9036e1c340ff837904de15ec1b182f304450d8e50d8b46844706dc16489110e36079c0a2811903fe0e841048003041e22ac51941ff859223ec0db8911000e279411181ed0a3a08a40ff81470b01088e5ad822311f6001c2a182c913ca0bcc3f74223859223ec0db80070a86088c137870d1689088e308826e83c3217409987c0828f06dc0a38177023e07845a74147836e05dc08f814505921c345aa816d04de082447d8911028e07b4380836301ea158c59e850f122e088a59ecb3d0fce18444244b3d82da06dc0bb811f02422d745ac8b3d16a22d2a59ec7eb0e92206415886808ac70b2447d81b702ee047c0a2816d12221c040f6870d06aa245c2664363836e244416481ed02ee09bc2f0820911f62d5c1d08b53000e145c1ab8223099a2cf41b18562967b0b2447d81b71222051c0b68177023e0514380826f16ae0e8400381ed0a2e088c2878b3d16bb06dc0bb811f028a2d443e14b3d82da0b2447d81b71222051c0f68b570742001c28b822302ee047c0a287010a1e08241378b5516b22d6c42f8b3d10912d6e0db82c90e1a2d5450d826e96b31de4308878c96af0b2400181b702ee047c0a28911041228ca5aac2c905e627925a9c3a108d12d460db82c90e1a2d3450d4b4f859206dc488826f03da1c6c114870d143606dc3868b478fde2d163038872967b088c2788b4a9437184430187f484df24440db88fb059209bc5a2822903d909be16488fb036e244450d8b3d10ea2d1c0f3811904de2d3613f8af884df23ec50d8b3d04dd2d1e47d8a1b167a1c6c137c7f310e2) (ReplayFast.packedGroup 6 0x2446e49838012268a482c009120923ce00488f292fb00244e34229801208a248fc009123d22a600488a88e1f0024387435780120d5a47cc00911f10196004806490ff002443f497790d60ac43f6493f8f5a244615c887892070264449482b80b2079c1d0801b01d91ac647687f305721e5a2e4ca6d0dbe0a743f9458f80760d041e2836e832b028c1a383f082db2af43b782b10eb501ce4c188788033002412685a10b4a172c00c80730f1e21a40b9819504d6163c0b687f115f20be44da89a514da22a44158875124e1ac443085c90812244449f87a9163a240c29a81390102024438c876d0dca117425a832d07e124fe2e5886902e621d457984ef122f180c43749118b9621a40b9826b05ca167c2d2867f110a1a2c38c82891206068c47f87a89207167c20485c310c214d430185e910de10b41e8849c91ff27bc47f86d890570024039816d0fe2163c0ca85cb10d200643c7817304d60be445489a509ea207c2d185a50b7e16f44258861063e288404c840307660a6c3d486cd0272240a0b6c073123601cc00c878f0b9621a40ca816d04e213d440f85a30b4a16fc2de884b10c21d862018917112905b60048173055a0abc14e87a90eda29b40b6835713de1b62358c7610d61163e03988570b1e20aa3d9c60510e9163e004807300321e3c2e5886909ea207c2028173032a09ac2d185a50b7e16f4425886101320ecc36686890c66066c3f88af9136a2694536860910de13bc579819d0f520484150825c833702641388952832b01cc00c878f04fa1fc448d80090b1e01cc00c878f04fa1fc413685cb10d213d440f824d0b4616842d285bf0b7a212c430809908060ecc19886cd0d921a24447889504b625f414d82ad055e048453687a90eda118c0cd84cf032a12bc28f87b306ad066e004865b02e624441ab887f046603b40cd80110151249e15882a50fe22be4536482b905621d2492c00905aa235a48dc60710e9245e45983b28b1f01cc42b80190b1e1e3a41ec0091349163e13e827b8c1a1fc2039c0730b9609ec20888530c0a210213dc0730822163c0b984f3151201ce2dc80190b96168c2d080730f16211c4678281107a261c43385b510d614a448b8af7153a206c267840304f5245e2e586070fd920f62e5801900e61e2c140883d116f0ec42eb483d8b9601cc304885280e7248c41e8073003216e42d185a50f1a1e143c184eb0b6a1dfc32685b70bae100c3c4826d04fe0ecc3bc86cd05621a2444a483d8b1e0a0427985d68d4b100420188168b1f00642da87870c0a1e42189c27f0bad01ce00c85b900e61e0c2da85b712460c4a1aec5a308062cda1a5c07500f6067a189c5850b4616843c2877f0f221e242018b3b0e0e09ee1d9833112ed01ce4918072822b1a94343825880e70064304878680330c4c45b801908120d2c42b4019801200642168917116e2494437883d10c2093448683130b9621a403987f104e6169413d8115103e00d41a5885708b2117422788070eda15ac15d82570cda189c34282110a3e14d431589d10f5206140b089b500ca06d4107434b8c0a245a08aca7509da045213dc4cf09c2207c53a811586aa0fec4db8425100d006648b88b706260064204882a820707dc08180b501f6045200cc83d116e218418980730fe2172c434892510de24fc40f84e1006a093448682730b4216941ae827b010202441f8876d065a042c2598a810dd60d2c344801904ae0a6c076427b84e616842d2825b0d0e1a14327862b111e06240c284b10422058428f891b001209ec26685710b1e249a13dc3f904f602b248dc009099216742b8891a86bb20f445b8861062601cc3f885cb10d22494437893f103e138401a8917049a243413985f10b42169442b84051026020404883f10eda0cb425986eb0dd21a24331825706ba0a941a88a6d0e2e2832409c035102524fe004840b09da0d544fa84cb0ae205dc03286d9079e0d0c1b249258c06245e18988b711f716fc43a48b78b720c4a41ec5c306251d0e0b086850c560612189c5cb06261d0c41e8847116e233e2db885c916f02641398893108316d4435483d8e860c4c41e85b50c06213241ec3130b6e02643a1831304e620f442085b5116e224c3c18850912716842d2813309be14a4449825a916f1e0c42c484181321d0c2c2831304e616842d284e3108204cc3eb825b0d0a223c2da84b10a522082420c743062616d43018862907b18243a14581887a1602417c5b50fe51d0e18980730b9620bc3f687430fcd20e645988948e871fbc2da87f30e8620d62db87ea8e870264139817d0b46169409987d704b61f8434387430d9625cc3f4482f8626172c417884710ce09fc2db885d0fae290440d48318a06175a417c3130b6a09cc0be824d0b4616944178871109202642db885f13a61f5c12d881d0d0e1e0c365897310a920be004831304fe13ac2db85d707fa104c2088a8902c205e40328243104e218c3028850904f002413985a502661f9440a803509c2204c0488763030a22ac335867b063e0a6c12b481384e6169445c825a8fcb04cc13985a30b4a02643eb825b1042205c34386cb12e51a063eb881a8877217c340881c862701cc13985cb0b4616943f88869109602644098875062610ec42b87e50f5204b412d86870d0a1b2c4478a0b0eda0b642de88610fae207c217886f0012)))) (q (q (ReplayFast.packedGroup 6 0x1f5c40f842f07fa11ec48085f905ca02ac43783cb0ada125410fc45f08a2201a055c5a504b6221434c8685111e18ac0cd821f130202ac12a830f0eda118c36f442f8b4a09340cd878f0b7a243431c85c910c216fc425809904b61a1c36587d7103e168c59b842d085e27a443746778ade13b42ca442f83361e3c3f8824d0b7a24342d288610b7e212c04c825b0d0a223c2d186870d962cdc216864f085e1ea433b82db0eda03fc05846df85360ab42f787a90aa219dc43746ad8ade13b44fa46398a9e066c12685a50f1e1fc442b884b013218e44868a188c73066c30985bd10e9153e2df819b0fe223d442b43c38a9e0f0c2ca45c98336006443b419b8032168c2da85b70b721e0c2e4819b05be064456c887310f2219441185291561066e00c87830b9209cc136819b0b7216dc2da85a30b3e1e4c3c287910f121f4c17d88e30132175c48085fd04d62a9c3c3847d0c7205ec08e829b080210f403281191216147c38385350ada16443b986ad00aa07aa2e4c7830b921ddc19188f1033617243e987e503361b7c14285d7107a1f323f2c77703361b7c2e485b510b2274441c47cd8dbe14140cd85c90b6a168c2d287cd013210043f2843d13a226223f2c0f109821dba3e6c5b90b6a2cf23bbc19b0dbe1d861428ae28dbf17243c18761064623c43b0819b0b921ddc3e986de8eef16e42db85b5108621443f287868dbf1d8436f85c9033616dc2d185a50eee0264200843d12e6262436682bb0d12096c38289c713951dde0cd87830b7216dc2da8785108a205413f82fb080a175c135850d123e058431c88268ec3104c0cd85c90f0616e42da8761120211ec47983fb0bf20f3453f8ad68ec31b7c0cd85b90b6e1d8442188510f0e0264449827f106221523b0c6df033617243c185b90b6e168c2d287610132100421e897313121b3414d82bb054a1a24536825b05ee2cd438289cb0bf6146c0d988ab12fa15f23b0c27f0bae140c30788488dbf066c2e485b90b6e16d42d2879110c62134099827f05f6238c04c825b12022a9c34388590536193c20080b1090e26722e4c19b060e16e42db85b50032168c2d28865109e09fc2e48b1b10462a04366868915ea22522e4c19b003209fc2dc884f013216dc43285b510f21e4c54f8893082620c4439419b803209340cd8a07158d066e3c185b90b6a299c191819b07fa17243b087770f9a23c418087e90dbe2ca23bbc411169d1d862e4819b00321fd430989488b93066c2e785d314ce1ddc2da801910f21fcc2e4876083371e0c5338323132223c40cd8a670eee16d45a787e90502261c58f419b93221e0c53383230b7216dc2da85a310c61fcc426882111e22a0442c86cd0c66066a533c4130eee142414085d68b93172447649918eee2644481c281130d1dde3c18b190eee0c8c47887771206299c2dc85b70b6a2d3c3bc87e70fca1faa5a7c2b10c2620e23bbc4131206140c58c8a670f0616e42db85a30bae1ddc5a583cf169e1de43f387eb0fda28d44ab80990d9225ca5a7c50314ce1e0c2dc85b70b4a0ac4309884310a21e1c429889512ae1a125a5c9830bf615cc0324a678b7216dc2da8b4a9207240c5a7841114cd2d4619183fa94cf240c58c87830b7216d45a78a6711e12c663c185b90b6e16d400c85a510f221b43c98865109e1fd40398a9f1322184c44a84130a06216c3428a9b8796255a3c1c9230f052746142829b054a29b417b89d1062d281e0c88968932316d400c898f90f21fd43088872907316e42db8839102d1d862dc85b70b6a168c2d28863109a1d84410478380321e0c1368273158e1e4c54c83bc8f071e0c4c787d30f06263c4c88a990bad263e4c885b90b6e00645038a9e8f0726443c18b1909d615bc4c78a9b0bad2c664c889031632175c2088b4e9633240c3c18b4f11e211ec58c4b4b9696104c32647838b7216dc2da80190f05264613f899096971e445a28820953f2a7c41149918ba216e42db85b500321e0c5a587770ade240c5618990920716e42db85b512051e0e43c8a9f0fea184c411878310b5240e4818778969f16d45618aa110b12d1e43f89cc932316e42db85b50fd21e1c421885910a218443f28855132215bc5a3490392061fba5a5c4c9168f098c2fd4b4590c61f5c42649038fe61f9c48187ea967b2124307884c96770b543cf4b298fe61f9c04c843d13392c7e3f78b038c1e1fca57dcaa711c52bd614d87f510f224fc15d8771157b27fc4da4ab190da21944278aab92b6237c5404a9f8f2621943eb884e9073168c2d2884310722a7a550c307125e215254fc8431502214254ec85b08c61dc2546c6870c9e066a2e4c16d0b920c0427f8b0306ad2a263098842950f28e431d4955912a1a1c32789549503100c1d94a6788f6240451ec5f915ae260a51ac27f0fd128ce519877f09a61e2a519c4e109aa206a514c1630c61272e4d889cb0ee500260048afa828f00240a3450f8012143a341c0090d05231600488c49447002458f426f801209ba104c009041128860048af4925b00244964a1b80122a1a506c0091555235e00488d68983002426049ff801227fa4e8c0091541271e0048a8c9157002445548e5801223924dac00914451ace00486b2824b002409249a5801228d24d1c00914cd26860048a20800b0024002422580120892003c009000d267e00489b491bb) (q (ReplayFast.packedGroup 6 0x168c2cf8153007a207c2028193109602642de88750cda10f4485860f0a3e21bc27d889b045601920c9c19b00ee09b4126856704e21ab43f841158cda23ea01ec93b007a05bc5808a8a81c700640cd807710ee09c43f8824d05f6159c136895e80ef01dc2c08114815718444334077822a00640cd887708f609bc05585a30b3e16943f880e310c2064c43a80771096225434388850d961c645408611103e21bc20785070796125421685e90a3e14d42ce82350f5101de2268193033606b43f88115003221dc23d80ab07b6102436f83fb06ba15cc28383cb00ca01dc2278494889b066c0c9887501c621843f88115003221dc23d826f0156168c2d284b91096225434386cb1502184440f886f0a0e113225cc193033606b43f88115003221dc05583db0dbe0d74092850715510d760cd8b4110e9064e0cd80e310c21fc43968805106e045400c887708f609bc2d1859f0b4a16fc480884b05ca0c0418289830132225453680670cfe1a1c442868b0c5e1b2c34c828b05122a0440f840f079a126c24a80f510fe10b422f8451061e1db41f5880703ea03dc05f83370a2222fa071c19b022a006443b847b04de02ac2d285bd10ea17242e1884b0132225434388850d961c642e6886f0ada15cc0c9881f08060d74071842d0eda21fc450849913060f1c5648806832713ec2d1859f081e0f2c24a842d07d617a4196851f09722a0c0c9859c8b9b066c3f885bd0c2221d22e4c19b0b7a21d43f88115003221dc23d80ab0c2221bc27d844d8bfe220c4c141ad8b9206b40cd87f1033621d408a819b0c2224ac43741ad822a1e0c2f084bb04de1204055819b0032168c2cf85a5106e201439685bf120213d42e6884b05ca0c044c1881f0da6026444a8a6d00ce100c33f8687133a1a2c36582890516294c21081ad017611322a3c547100d1e0e00c80ab04de168c2d285bf109e225434386cb0b7a13d44328a81104509be00c819b10ee09bc05543b5849a0ed453582b10f950ed61da87f284df1fc4158826f0fe11dde14d8afa8a9f213415287ce876b0a743ed4115822a1724055819b10ae212c04c8401076a1fc42a78776876b066c2e481151096215c05585a50c262554137c87505360abc156829d0eda1ea4536830113b209bc1da4777933a10f421f88750eda1c1e16c88d68a9f0a6c13e8afa88cf115c2338806876b0d5c1498233076a03142ac8806822b066c2a785c910ae16fc43a87070eee207c33b80ab047e066c13e89f901ea101433685a51696041c3b6809102291dde055827d08161ddc11f8b4b156a141c471803f079e167411e856d06de079419f855e8eef066c33b47078156153c0cd827d0d5b172417d86ad047e2d2c4fc84fb11c617f403c859d0ada11f42a588068d5b066c42b85bf0cef191443a466d84fa0aec3ec89270eda05bc455466384fa09aa322c60f10dd18e644884b48b230314232457b88fa2aea055c19b01561e3a071c5a30b4a15ea055c0e3015616060cd8019135621da2bdc44705762622232c005000e1bca194c00706510b8600380050d7d038e0cd885701c60b8440f80350fae21842de858110e90b8620080990032066c43b80ab049a168c2d085a505c22184486825b0d0e1a14365888f12e6282c59b88750eda10b416c85ef0a3e12c435e84df10de239443442e18802026400c819b10ee168c2d285bd10ea10f44c482b90f520aec152860f0eda29b443782f715d20b82104c64506ad040e16c876c81c7066c42b80ab049a212c071881f006a1014104877710c224342708813012a0244042876d0032066c43b886f0b7e21d43968805106e0c1c2d085a515d2119412b866d0d0e1a14327862b111e061453d810288cb0a9415c8a6d0f520bdc170c8ab14f908260cd8857109616fc0ca40e38336212c00c8877015616fc104886f0d5a21a400c819b10ee0bec425840b0b7e082443785c310c21354126890d10ea0d642d085a511c62d2c07185fd0ada019c1e7822304ae11f4403851f0a6614d43438685067e1ea4317888f00aa12cc1d284650eda024408088d3001a013c50f857a8413066c0cac60f10e9038e15d82a505721db453687a904121c5c4ed88070db211940ca40e1881e2702055c6390b92066c126859f0b4a1fc405588750562198c1fe8677112a100c442881f0e3211ec308886f0796125424d842d0bd2147c2d984f910c214d43d48929120208342b6859106020384170810f00da046a070c0e301c2046a33bc19b0fe202ac43a82b10f1e18e42e4824d0b4a1844437870710c2243412b8685110a223c38c867712561b7a331c19b0fe202ac43a82b10f1e18e42e4878310c21844437866301321f5c4ce881f085a27a2331c19b0fe202ac43a82b10b4a09343c78783121a095c44287190d0a223c31586870cc618e4430861110de17242d08677103e1b7c01a84e10ade19b40c284b10422058428f8599076e0d7c1a884cc8cef212c3c785a1082a0f2c33b8a7b0f5211ec24a8459089e08a44e188068cef0f2c20a878f0b42167c26784d510d219dc28f85e9096a10b419688c307e226341b7478383361fc4055887505621e3c31c85c90b4a1ddc04c8895133a1a1c216864f0c2221bc4f487b88eef066c383c5c310951b7e4258323085f11ec20483fa8157066c3f8878f0c72172412685bd10c224342df884b0132) (ReplayFast.packedGroup 6 0x4cc4b5403780d2035a019c91b0b7e00cc30389810f8a207c48d87db060e212c13d860b0806026443788fd0b7a2184198803714da0b9c2ee8245148e19fc343868b0d960a2c1f680b9085a17bc3ae8aba806f181c4c087c5060e09ec48d884b0c1621bc47e87db04e2207c2de8861066214ac3258403006e18f43b6403786f623b455d4033923616fc14d87db0c0e26043e28271103e20dc396891b060e212c13d860b080602644c8803714da0b9c2ee8245148e19fc3438685110a1a2c365888f0d320a2c14481f90f520b6c3b680ff017625fc187803303ea08820fcca6d09021f14425881f106e20142f081c903520b740658a030132100c09c833115020fb42d683d5096a14dc36a40378c0e264448d89810f8a212c14d881f106e1cb440287db05960b343d4876d140603fc04c84030c1609c4005813906622a5c12f852b005e00cc34386850c961c8c365888f15020fb401b894d0b5216b41ea844509a612d429282e904aa08540fc87e50be9264630389810f8a1f6c4258099103e100c138891b006a264453688b9148d264616582cd0f521db40968a969303170448d496790a2210c3eb87bc92ab02444b3825e9237181c48d464d8c9a21c2051c0a301d9254e2a9859c92931afc0a387a4924f184c42840e3889e038a490c24514d923f614e82ad055e29b43d4876d0aa20dea47ac453100d168626784f90b4212f2477c27504e21dd2476c477085523ae16682cb0ead07561bb81d48317063c0c5400f811e003a0c3c4d5030d009e2d180268cc3002c3304037804600da256c00b0959062e0b9818a801f0cd400743b3855a0eca193c32713891df60a3877c89730c1c25c41e3859e078a473c551160d23962d683ea91bf02e4149463d81fe18f23f2ca49083a287230dc8b914ad181e2da861b0fca181c326c4810d8a193246cc8b91261232e32580b29187285452f418b82de062c409c59b0b3a15042c1413b8fb6204c13887c50b82230a007c049027600bc0078a169187204c48d489b824a0ebc0cc48938a0e0494441816f0331220e2838125159a019241cc16f00c9209e49d86d890270c1c2dd87db04ea09c43ba82df0c162b823f2c607167d1f6e3a78607032505160aa81450db11f661c189ce875f0ebc3c747cd893e135450847cb8b76215a3dcc39d00411e0e209850306dd1dde507864a8deb02843b6463381fe18cc31e46d38022029222bc327064212d43fe442b88ae10aa31ec093016109ee30d87e904f618143f9463585be1fc213dc61b0fd216d413d43d98e220f64381461b848e18343038858848f16d412343b384e20864096830f119625aa110c63d0441092633d8aea848f183442b40378b62091c12483b30c3618d401b43918c96254a046c24901190e2e1c58391096d023604686d28dbf0b6c4d646d387ae26222b4c0570ad119b62ee8a6c826b04d433646ad89b6207a336c3390965199609c825e8c03134c40f45cd8a0a239a2e4c49f09aa29ea2d0c49f10c1167e4398adb0f59059e30d866502cd163e11481f08b0319ec44588d8823b080c08e453f91da1f1c15987948a631dd4158879089731bd41da87c6875f05040a786d886d3004c00f8368803300941d7400b801600643a741158a62012c0e940778486167201ec3f90c01006601e800b0972006417d8901001612e400c87470fa6002c13f85b90e8a16d42eb87510b6e10f43a4853f0e7e183c08a874d0d92141444780768a7f140c29f454b876e0d8225cc4b9001609fc54c85b50bae1d44208844d0e8e15bc29fc60f0e9912e600584b908221d1c3a985b50c0a1d4203bc73513ae01da25cc27f0bae16d4275800b0ea61d343018750889b17e41f984c687df1ea42a98543100d0f962a5853f100d0d76233876c8287054c0a186d8868f155c2a28806807b002c01e874e84df168c2d084af11be0faa0d6c13910c1066e4f7823311fa1b62071c459100d013e0bb84ca807b013c01e828100161cf40718aa511e21d1c30981938b6a1d42071c00b0b6a175c5898750807b013c00581930e7a066c2db85b50016169439a8ac70e9600f43a489d701c6095c34281ad11e225c419141ad882226bc19185d11535066e23d800b0b6a2484071873c8327002c39e85b500161d440058b1081c7002c07141158b460cc41ff83e481c72ce43a8404f8016013c3a740778b421384504404f8b6a002c3a9873d0c0e1d4201ec8ef0e7900663a985cb0e95002e00c819b00ee09c443b87f105f624040cd807704da09342b3801910ee09c43f8877705f624ec36c800b100a20dc2d1859f10ae00f443080e310960264200811510ea10f44b9890b0d9a2d0c29985230a6a197411f89f90f520c5c07a82d505821db40888a6d11a6034c033804f017e289208ac19b00ee038c4258099007a218442b826d049a159c00c887704e21fc43bb82fb0b46169457d898b05b21ea43b6813911d5038e03b819b04e21fc4126856701c609b400c887710d2215c01e81150b7e064c40f8677047e27e443084d310ea0bec49d86d90b4a17f44718ae9169611f42b688ab00da01e4403876d0122110c0d68121029609743d485350c4d06b61a3803915aa00842c583ef0749064e20582fb12761b642fe88e308fa19dc5a5856d0a0e163c403403d833601dc42b826d049a006443b82710fe20bec2b3893b0db2))) (q (ReplayFast.packedGroup 6 0x1e44295849f09a61a5c325830f016e084401481a1024225d2061c06910ea044c3e280b110ae2d2c2de886101860f3c12a8a8d1261051623e8abb10f9030e04c8857103e0cc429583908163161405885b50c9902c623d89290ae6019453787c510ea163c2de821f0eda21844f48587103d01a6034880b00d217841ed847b0162240447884110bf208340328ad7098609942eb40b1968201a608981450c1a16dc49381eb042e17f430987bd0ff220a4429800b0132127c180806904ca1cec29985e3148e091410a867f0d0e0f541eb868b0c9e02c41fe88310d4902c60bf863d018602c210bc1eb022616dc49383db0c261ef44298b4b00d2147c29a87a10452085c3c389810fca2bc210bc5050f7217dc2cb40698132085c3c386bd112201a210bc2810a0a1ee42eb830108261cec1cd881683eb15cc2fd85970606147c57641eb89d615bc264844d0bf6098c2eb4145822611ec4958929120215cc0a288f1064609944b8414582fe1f143968837100a02640a280ff088e0194033830114da176c52382450cfe1a1c442868b0c5e1a6438c828b0512035c07b830f0bd202fc0fa8513072a22fa0a2ca6f0eda163c5a541138b8216ec43a85bb168216ec3068901060224a42b9856108f629bc49585c50b7605fc430886914da2d2c24f806707a2163c3b680ff012616841fe840307f6126c24a881f06a2099413488dd00e201b446d878f09aa085c089821903d61722089c5a5088e29b42ed88050e5a1ea40a2826f0a3e14cc089426f888e176c2f4826f0e3a1c6419b83390cba1b94526861e842f1354223809301fe176c24f8805106e1cb40bf82dd097a201c37b86ef08361a6c32e8715061e035c07b85e9042e0e5454845a188f629bc49485731696163c3b68447125621a424f85611202168420783fb06a20994134863d0d3e236c32485a30f1e1bb426a84bc8b43024c40f83310c65163e43f858f11ea22822c3c3310b0d0e6e4ad8891148d07ae44686ea838f0f3c49e411383d6068c0e3828902261a3c34886e50c5e04d430f42dd8bb6111c04980ff02fe0ddc1cd899706ce141c27c83510f1e21842d086f70dde1a6c32e8715061e03dc16e85e9042e02fc291860a8ebb035c1ca85e88c670fb431986cc8b2b0f1c2b784ef166217fc2ca88dd0eb9260642888170fae1e1a4b7c7a1102e21444acc13912b125ae2fd82631409254e543804c9273215c30a886e842b176c10a491b879e019247ecac310b1202e3098aa081f30c0413540c381f2030a3aec39f09311d5e122898885bb03fc04980d282ff05fc01982dd10f20c362da887682ff05fc2da88fc861304e43ed417f85ca0c24186817e8613100451b417f861205fa0d6c5fb0dbe15b4233417f8eae23f43ae809904e20b9430a886f0162192c33d85811262291c216843f14da05fc2de81ac8eaf0b9451b403d8826202c1b3857d0079089611280d90ead23f616e88fd05ca23ac30a85fd07ea1c02473c2910366019450a88e704520f240ea893891fb0b7443a48ef8a36081c2be418389be04c40c141238246058c25248ed80a207aa475c90110b110ae23e842a91d310fc069475d85ba1ffc16e83b391ee1f1216ec03305ba0ecc3e4861310b60c1c4b488770bc201cc1b1870b8822026401983db0b6e21944818793153e01a41e586550a060d54342895710d90b7630882dc844b0154112837307321c2a16ec3b314ba1d743068613056209c417283db14f217ec2b7856d0bfa2d2c429847d08ca1ee43c387e504760b7409689310d0a223c2e487da84770f2411d89528fcb13dc2818967102d1f6e2db88508f7314141408b168ebb0ecc52e86130f791d5e0298039044a052c3dc89388dab14244b7469591de06443e2460d8c26215a305c8050e5a20dc4038387117d181e11485988be711ec1e384610be50d1e1a387a88be717fc24c857310fd163e43f846111410ece01982e705ca184c2dd8a3686f70a4c19fc5fd065310a40634247852206ec4f28a150b761b6440386450aa6091a185c7cb12020b9a174c9990bf50b9e2dd887685bb24043d042db8496069c48942cb84f2224a102c20500c9091e02b81550b1d088611d8356830f0ad40c34215848a26fc4514187855e1f1a0bfc8eb165617bc2a88695142a1d5a09dc5af096900ce48d85bf006616f448d40338c0e212c305886f123600cc3ed813b0596061c4c087c5048e23f41e582551262221434c817f0eda118c36f849d092a1ea407a830f044211dc55d417f8fb6181c42589810f8a04ec48d82470c1621bc47e80330796095449888850d321a1444786870c9e19fc3768099030e0b2c43080ff061e085443480ad093e0844005802905b61ea42a8859d0b32133c2838561097e05fc3c742db876608843c7851f0a0e266a110c21104321674283878e830f181c425813b0c1621bc48d80330fb626043e28247079609540c388fd1261061e3ed80330c0e246c425860b10de0b2c17282e714da26043e2824701320f2c12a82210eda17cc18580ff0276218441b872d100a0d6434386850c9e18ac447821510d2127c0c380ad0f1e00a4283812506de1674196851f09690b361a883668597181c019860d081e215a12ac7c510c2243409c878f0f52141c4744221859a0dec50a8aba842b0d54276804f06ca0db436c8341002907e619f832880d3) (q (ReplayFast.packedGroup 6 0x21b21abc52909ba12ba1a7c5b516050d0e00e87f08683002c12285dd0e05054e0a98ad4861f04b410e825d119a074a123c2470b910a762ee828b122602ec05e880284f708cc123c535164508ee29a8b3a83f322a44e6416d868607e205bc53703a60e3c25b40418202122200ec01d0ba61744020401d8fde007428285d707fa05b42dc84110fc216dc2da85bb0fce1cf43f487eb0fe61ec404c8331087a09ec4a38b150d921fb432f888f09a6127c4ad84b30a3e14d411488c7005202da00ec16d0fc216ec3f7801d09ee08ec3f5401d8ef21fbc14e801c847716e43f3877906ae1ec2114c1210272231c0d0422188f629ba0b6c7ef0a0608a200ec01d048d03ae2ed8b0a803b00740998834816f152c2ce401d808208a43f0801d07fa10343f3873d01320206498803511710076020801d0fde0a6c2da83b502da0204208827b016e08ec029830101d60882114c4130083175c39e80410fc216e42db85bb0fce1fac3d887d705021de2020c5b90fde01042dd87b10e7a175c3f38099050216dc3bc86550fd60c3c1aa81330fde0f2c2eb826d0fda255c34282290102097a187c5d705021de42db87eb06a21fbc1e5859b0b3a158428f82af06aa1fb2157c00b093e135444e86bc8083091c2dc80410fd21cf42eb87e704f610042db87eb055e1fb4140877909aa14841968340855f1fbc1aa8a8e8083175c3f7804104f615bc4b540418fd216ec3d8873d0bae09b43f787ed00820f3c01f87790b6e16d42dc87eb0fe61f9c0998957087a026420086850d922502020c5d7055e0a0402042af8fde00ec187429d8b760a7200ec5bb003a16e405440818b6a1ac200ec835048e1fbc008801d01021fa41a787e106e60aba1a7c417069d0dce04087e908221fbc481877906af1f5c39e434f8a062a0a185c8e104b902064178081055f16e43f340818b761fbc040830b0f2e17843d886b10b6e1fac29a8139069e0abc12f434f887a1a1c44286cb0e3217a42d489730e7909ee13d87f486171fbc00d801d0b761ec4240801106161de41a0c7ef0e7a16dc3f587d70fc21e0c1e7830f84f62d2c3fa430b85021732110c6d1070a150c11081ec860b0f3c2cd42f585ea2c9a174c24502720a8412b42dd83761c6c0f642b5859222ac0d98b32855f18d456342ad8066213c01e8752853f180c3f9429d853a18d43bc429d869e1ec2138c25d0dca16bc246426f86ee0e0c2ae42638202110c15385350bb617a438e865d0cf2011c44b81a50426073a12ac3770706157a0c1c21d0305091e2dd87b08467138453d415182a213ec0d04225823209aa10fc27704d505660ac801b002e0b540724219826606220f5c2e90e41038e0f585b501c5085e2a1800483d7038c2dc81ea81d7277c07541eb807a2134071803d03d61e1210ac5590a8d052e0a588ec81c71e3c01e884b0b7e21d430880e2821f102423d8495092e01e408740e390ea00f4437860d1096085407183230ade11ec5168a6f0b2a201a071c47b13d229bc0714215885e212a0f5ca8912460a0436a832311e106b62e3884a830f14d4034c13903b100f6019803d00d221da0a2c13d155d01a6019803d00d205143e483070b6a01ca0bfc5b510f1051601e803305cd044e01480b28187220c2ad403d807a16d401e85e100d2030c3b682af010d030e08980c30f1e00f42f081050fae207c034829d14da0ab43d4817f10ae185443786df035a119c4828a6f04520f3c0a2417f88f6103c2fc890108c608345a34113807a03862f08086818700f42da803d00d2030c157876d053a29b415687a9028e0a6c21580e10ab20d5c119837306e903860a388070702052c2b440c381c21f1201ec113010e0f6c43a85b701c201a40618531168a20840c3876f0a7e12e414d83010cb60d5c4ed84ff118600ec473803c8187044c03480e10185044e0708069030e0ac43ac853f09720c040a38069053624041488a150d821ef40d981bb120e015c30a80650f8608a42a983c903aa07c2070c069053600cc12685bb010e0ad4159829f0eda1ea45368301048e0c2a01ec3c5068200f2061c53f0972061c3b7829b06020d5c50a89db09fe0a4c1128a5e80d300cc183806901860b9c4b440c3806601a41838877018616d44c740c380d200cc43b80c310b600cc2da861310f1030e03480330b761c2c3e4406980d209c404380c30b762d040348271010e030c2dd80e10c1903fe20c8b5081c309b413a80c304e216ec3c78b4b04822c240588087120211ec537858f04d21db41d788db01fe024c2238197103e00a420183310eee02ba061c2710d2902c62dd85c510c1021e06187ff11ed01a60588069010e23f42da8938810f01a408284a70226030c04c80b107b611ec0bf80e103d624042da83010e5a20dc402886f103e29b4201833109ba291c34386850d96223c540894d15660f5404341eb90ea20844918b450f2105fe23d8105094e030c00583db02fe24042da85f913060c14180826504d221bc43485610afa29b424f84d10a36291c33f86850dda18ac44784bd15b60d443d483fb11fe103c3c7881f121a269a0bfc47b090221d436288eb147a23c2082c1050b6a280a082c8bd10e9030e3ff87c4816f019448289d481631614034811302fe0f6c05880c30ffe16d42db87010132216443183fd0ba6173c209810510422c545a2833110d6) (ReplayFast.packedGroup 6 0x95a0fcc56b0fd1044e08981f88aef23e41494575858a0bcc14880ff15de07ec4964571933e0c722b7c2b70cc915ae01e87468ad30a8c12e454b84e61d1a257c74704e606443c343578e8e2b6c0e48529094e25bc01e83b1146a28fa0b8c529096a12bc1ab8121026604e426784d1102e1e1c3d08285047a08c40cc817100c9151e0be82850fde1d3401980e310e5151618387a7118e0b54462453f85e62bbc0fec31903fa24b2298c1b7028e2b020f3c71b03cd14ae13f8aee853b0a9c14e437d856e0df20eac2c9072e0e7c02b80dd0e3620ac0f8888103660754032450d88160fea285c091129513fe17989a489eb15cc17e85fe89e7111c04f82bb0976097434388850d961c64278c96d0bd112ee2d585b1121502ae25d80aa891312ec24440c38976030a277c4bb11dd13b625d88128027258400944eb92be004a027c04f0025047625d811c89b312ec26c44e989ea004a272cb15002513364918012899729d400944c98cfa004a0bcc179002505c60b8801282ef05dc009435586aa004a263c571002513162628012898715e400944b98aea004a233c56b002505ce0b98012885712ec28643f389de004a1e4c4e900250f062798012876313c4009439589da004a0bdc4bb02f50e462668012871f132400943738996004a191c4c700250bfe2b7801285c312ec2c142218976142a106c4bb064507e643d801283eb139400941e189d6004a087c2f70bf50426456889115b5037e29a862712f222c2055c20d0b05004e009886881470aec223858080270ec43a581f510a60e543e085b510d6004c3c583730fda2bdc142881b014604243b485b9108e037c22387d501561b3436386890e32225449885ab0bd20bcc2db82ff10ba22a42948139118e0c72084c0130f161d2c1b987ed050a00243ea838f01bf16d443580130f161d2c1d883730fda0a1405181f510a62bdc40d83950f82295c34386850d96223c2db885d06622a042d68357082222da055c403072a1f0404c83ed0662233a051c3950f820aec152876900121f52009c5b510d61d2c0fa8853072a1f04055829b01460aec15282b912ee211c3b487d50f4a042c1e480df08c2114c170894903760b7438d85450636079c42e88f900261e6434040df81da037c1c240ab8b6a21ac0fa8853015604242dc827f108e25c4433822103ea214c0848417021e02ac2da886b0b6e07e40f082fd088e2b242bb876905c2042c1e04109871e206c1ca87c102121d2a087c10f071d0886301886c821f043c21685b510d616dc0f0c86702fa0ec43a583950f82217426c81e10a52189c498410f81561d2c0fa88530b72211c087881b072225c2087c3950f8204263eb88ce815716d4435874b03ea214c3f6803d0066211c43680ab08b2113c17081090442219a084c6110fd902ae3f685b510d602ac3f6803310da07d442983f3021e04244c18ac910fe15dc2f982e0821f07d4429874b0fda00f44238033021e21b21f9c7ed006621b40fa879d10a50ec63a583950f8209cc434878b05be0644433886d0c0621020fac1f510ce183c1d842878ac60a1a1e4c14708cd0a3e0a286b481bf029c06c80df01521c6c00d828f0635036606c82b487030c7c18c823711f1094613f8abc84570914152825683eb0ec41ca87c104561e2c1e482510faa176c1f9876908860e543e082a3048a10ac115878b02660e043f682570d0e221436587190c0a17a4436851f0a6a21a43d282390b72211c4a8881b0a0616740fa891a87e721a442085b9108e0e543e082510faa0914215822b0f1604cc1c087ed054a176c21e83f304ae221438c85e90c0a14d425c43f384560fcc3c544b990da271c3d241c385860eec08388ab11f2070a1ddc31907760c7a128c3810fda094425c88f90586130c1178391062d130e1c087ed04a2019425cc2c30486041c179831a8777090c47c425187021fb43b4825105360b14160886b07761e921f9c39507921f021ddc42b0a6a110c1ca87c104561e2c09983bb146625e431388b1079309cc3a543bb8776290443443bb87020e443f6425184a221b430283b190d616d4434425187021fb417b837a845716141d883810fda09f411f822b063a0be44fc83bb04a20e0421587ed04fa08fc115831d063e0eec1ca87c105e61f544cf874b00ea06840f288690f4a16e42da884710d6026459743bb8fda267c13e823f0b3a09a41a5422b89720e043f68585090208ac1e484c300ca1fb411f83bb0b0a08ac1e480790b3a145c1f98582898716141d8422b91560ec411544b987021fb425c886d07e70bec3dc886886df0fcc1b744b987021fb413e823f090217c425c84ff09860c5c302886b05b2044227fc381063a1fb2261c3810fda08fc244c3cf00c6141c24444b987021fb413e899f04d2236a244c59b15a6071a233c0570d7d113645582b50366036c0f6442f848a0a321ecc00b07b110ae42e85b710d1106e202803512a90e061c085bf0c2621aa097c21d025d1066009807c8793018c088439b81fa29920e1c22f062d03fe41e831e8187019441e8315021a24ec0af82910fb2031c19481c306ee03fc06181f084c704c413143958b7621a21c0c381108d0e4613f8868814721ac14d82b905760a944bb87a50ed21f54085845d028e1afc02b80a2871f16e4423438585920ad40744381807a1d2a1b9c03301c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a842e6417185c216620acc17102b10a760b8829c803305c400c426382e2098a1dfc171077d18660b88888864f05c4193402782e2009a306c171117d0cf60b8833c8a7705c429d444b82e2112a305c171144d17fe0b88a1c86e305c41b845f782e218622f9c1710c41178e0b8869c8bab05c435d45d182e218922e7c1710c7d01860b880608b9b05c435a45a982e218b22cac1010b2309244f0417b9692212a08cc11902f5163e1d4845a8b0704344cf457984e6087409689e306f9156e1e6836689e327fc26dc71b063d132e1d6857489771fcc3f8860f003912be39b803d0f2d127611f831682e305c441b449b879a0434094414184f205040b5893b133e20f401f819686cb0d54207836482e305c42dd87b682db0e540b64499824a166a0b6c3cb03f211641aa84cb02da0d9224bc3a9074e117224ac3d111e5124e1d68a6e89230d6c2f7448b87961672240c9a3021a247c23fc99f062d11ee0868065123e131c2cd429d854e0a7206fc12d01bd106e139841a82cf0aec2ca4025804a059a1bdc2f706f511e6139865088ef14b44ac41eb860207aa236c27f13f103fe13e80fe82231204088446b890211aa234c48108d11196240847e88c712042364129893604a2230c4990251117e24b812888bb1254094445b893a04a2086c10d0251116623b812888a7114c094445188a204a2227c44f025110262048128881f103c0944417892604a21e8c3d1025110562488128879b0f3409443cb879604a2208c48b02510f1e23c8128875b11ec09443a9878e04a21d3c45902510d7e230812886b7117c094433f88ba04a216ec46302510abe22d81288217042c09441f9882a04a20f3c91f0b3505c63a081710fc600f41ad417184fe1d040fc87810b6e20b40b885d70b7216d4412883b0fae079c408828f882e04a20b8c1f90f0205c42db882d0e820ec440887d706b507e60fc828102e20f042eb81e70413104409441e78bae05c4307883309ca181441f417184120a3c09481710c261f8a0b8c28f02521d04104883707520e9c00581e70f020abc408840509b600d41af86a90dda05c416e42af84121d0414781e70f0220dc157827f147d0abe41b83ad0752140c27e8833105a14a415741e7825220dc142833f03ce28fc40841e7906e079c1adc5b910490cfe282860f1065079e0948405106e002c0f382dd8b6e20b2147c741041220dc00585b90b6e2094416803d0fc60a3c3c08af71022100c0f3428f807a1f8c41b83ad07521f5c15788110a5220cc13f8970841320dc0fcc5b51075079e1d683a9074e127c269833106b505c624f84d302e107763d481bb8b721e7a0b8c3a9075a12f20acc28f0a7504a642b85b9025105560dd85628253210c0fc85790fa2160c42d812905820bdc4f286f302aa15e43e8858310b60bdc09482c102b20cfc14a41598f9617540aa87650f7a0aec0ac85790fa204a442184470b06216c257885509e205c43c389c901ea1d1c053811100e201b40ee812102ae24c4428852909be189a0eec1550eca210c04f85d50576056409485790fa206ec22382c1095e13c40b887870bc200840f8839d0a3e156c1a288170d4a00d425d897e82b31c6c09441558af21f440948155041215e43e881290b06216c16082f713ca1bcc02b815503ba06cc0dd81590baa17840eb84650e2e26ea0eec2c103cd056616088ab0e362a120aac5790fa2160c42d812905820bdc4f286f302aa077438641558252055c00d871b02aa015c1608171089a03b40ac81d505b9160e25788550c061752232c12900ae0b0407683850022031403289e708c915e625785a90baa12bc42a8857125e04a42bc89c70ec915e642187cb0f7a175415284f10e8e295c4428719095e215442b85db11a214a43ed42dd8252039416e85908a97058c3518a62895f12bc421874710ae152c0b8850309ee26022a5c74710ae16dc42181711302104c2bc44f182e21e1c42b85bb0a961ef2184c9790b1d05c60b885d50bc2215c16f8191158905c62ea83090fd213c43b285830fa2215c2dd82850b6e1ef442885cd102e173c1fe85d70b720f042828843093e215404f833102e2224445145cf8b9a205c42b85b710a216ec3de85830fa213c43b285d50b72210c223809f06620fb445988a28b9b215c18487610fd116ae11882cf113d16a62ea85e11589169616781490149160e18487e902520b0413e823115dd13c60948309124a1fa2192c27d06290c262c1874682530c242574117893e14d415485db088e13c42d38b0b121617a425d86ef06721c7419281a70252045a278c71511160af422384f086f72ba42d2837a814b000c4c285c7014912be3e587bc86af127c59281d8861317543d082b90e8e215c18485a910a204e41ab84af126216aa257c5d50bc212bc562435790aa1754342888f06ae16ae2dc88428b5316dc42b430990ae16dc3a388570b52104c2ea88510a6a215c18487470572205c2d5878705be16e4266884312ba07622d5c81710ae093420689668b5309342db85790a0a140c3c388170b72259a2bcc5d70b7215e451a45a5915625f22d1c17304fa236c2d0c99f09d5165604f84471311163e313825c8b0f111c58545838066216c2bec17d01c515e601e88428aeb0bfc2fc451d84fa15d2233c4670a3915ae1f9823f0a82119c2cb429d85b60a7212bc2450546) (q (ReplayFast.packedGroup 6 0x23fa000c001012a2182052c8770c0a180c43780a189f60f442cd859d0a2e02aa04ac1c904fa2be40a1819909f621bc2f0860f03de0bec02140018f8a0ae41ed800b04fa1d3c3968805093e14d457c8a6d048a176c05086e10dd61b9434587030d121c6459685e901220254042841f07b2190c3298001034e1ada050c7c50272127c25381c904fa01a4258881f099e06645828063044a0572021c31d062e042c1714003875e000a01fc87505a6076a001c0e314c221dc3c7827d01de1d3c0cc85c1032e133c43a85d90006171c425804303c609844bd87a9053602c43b6821f0336267c01f881e8087171c05086d28007038c3c780ef000609f40cb85c110ea0664530874f02822be40218a6d02061ea415480a505a21db42e287a9103e21d443b85d9099e21840d6819b8806161a052c27d14860292081c27d059e290c2d240ef8f1e20f4071c0e30e9d004e3a7801301c7038c3f840138f1e13a4009881e80c709f44cf883d1329004e3c7804f01de218400985c700c61ea4077886104fa1d3c3e2813909d6051c53682fb10ee1774172886109ba14b439688050f8a091415081ef020619fc342868b111e0b6c1458a31096e1c1c19783350b661db2081c7c50542091412e86090122040c0ed40ef84fa05cc27583c9133e050c0ce40138f1e013c03187a9028e29b407787c500260bec43b813f8c06021a08fc6870d0a1b2c4478ab281df212c1228139054205ec4b2847680c709f403185a0815f180c43b40638b0a08c413e817300c627bc13582fb0db2066c09f81b900e201ac03a811f0afe0e441fc83f7015e077c34140af83e20b5c43a860f0251013e3c781730e9e21bc1f9804f046a038c3f8827d15e5013e3c7886f07e605cc02782791135013e3d4878f10de1d3c05780e30fe209f427582fb10ee013c2df87b2809f102402740e38066038c43b404f87e605cc13e823f03aa2c1427583110db21994027834b07f204a2057c7c5001621bc1f981730e9e1cb4425817b007a1fc413e81470b4608fc536881f033e066458284eb0542091420180290242010c17282fb04ba019c43b867f0d0e1774345871f0c9e1b2c1458289015e03bc0d281a90ba21b6c37e83ab0bea10742418352824b141c092888300ca23541e783688ad30f1c2288460879b0f342b446338cd217522cfc99f07a2116a2bbc59f0f9115a61e88220891f09142474559848a15a22a7c49f09a62822287c8730f921f7443287ad091f0a8424741ef83de21da226c86f0c1221da1dec20d073310241de438583f20ad61e5845a83b709f4319854e83ab09f411f8633062d055614d831f063223cc17b823715fe29b20a3c27d02e62be202ec07d0b3a0e8c02e40d98bc20a9415d893f0fba00443b8409d813a0ce44728134803708dc02881f080230b040aa82c103aa1c6c0ed80d900221a9c062838500a615da008c14700b21abc00d882b002207c40d9839900fa01920edc1d50e360b043be82b50216113445580db018a06cc353850f0ab221cc307887883ab07541cf87170d4d07560ea82c10e3619f20eac2f303aa0b0414a81db0d01075606281d50d4d1a06160871b089a1a020eac14703aa1aba340c14701ca006c357467d828e1c240f84665933e26f4032465f875a08241fd465594ee29645a6465186021432121c24300c90dee13b837a8c9b23e41484575878e15d2324c5bb1095090612084888c7f142431ec28f0bad18d641e831c8c67267c08680fe8c431a2c14e45b3817a02fc30c454f907a0c5a278c10d0e3623cc18b43bd875a0fea102c1f103d201b410243a5881e1172163c2f3058e09dc38d8316869b0434032423b84fe08ec0f085d7069a082211dcacf0e8a188411d83a50f0a0b9456785b7108a0ef43b181c30f9e0914128879f0542088c29a884d05b211b648f8316877b16dc422823b074a1e14567813305ca2afc1a685b5109a0aec12f8685111e1af42e4851f0f3e08e418e83bd102a140c1e585b2877b08ec17283a50f0a16d442685b7108a2b3c55f81330576097c342862b09aa1d1401a896303090d361a6884f0c0a16d442643a585ca0d34427823f063a16d4135884d02de0194302810c847708ec3c2834d109e16d442685050bae1814104423b8e8a2b3c005834d109e09cc2db85b5108a213409984d50bb2290440a820d006a08ec3b18abf0576181412f867f0d0a082438f862b111e0fec0c282190d7a11cc0b082110a3e17d41358561133e0f442cc423b869a213c42685d9159e09cc0e187cf0a9e09141d2823b0445094616a8250874b091401a827309e21e7c1508933044619fc342868b0c560a240e587fa86f7247c15f8aee869b09fc1de827f069a1e7c1d2829b06f6288c3e782a70ec622ac11788c4874b1d14574862d0a0a1e14281881509ee21141a6879f00ca090c09889f90b7603d445587bb08361d8a1a6c4f7108a140c40a85050f0a18b411c83a505aa0d34031811108d90e9611c8ab4869b1c3c3b1829b059e1eec099846d01ea106c3a2405580aa0e941a6801f00062a4a316c3ad116918962ed88a68c430b7c13987848917141c245450d875a17f21c0c2c107020c5c08688f886db176c1234365879611ea00ac3cb072a103c1aa847b06ca116c1b689b7002905b61aa816d0a19020e05e808301a515e604885788c3f01ac0cb42e18676) (ReplayFast.packedGroup 6 0x774257805d0ee6008430287d30f59017e14d8aff15de29b202ec1dd095e1ea413f805d0f2a1cdc0ee80390f4e1ea42db87a30fae29043cd403f8202024c1e98a130d9900e6009801f0c1e1eaa00fc5b50f51004e3d480130b6a1eaa009c7a900261cdc00f8039007e175c02f879b0a1213f41d887730f4614a42dd85b90f2a1e7c13989cb0d7a026437586891146097c536829b0a7e2be202fc01f0f5200e401f85d700be1dcc552865f0c061eb202fc7a90e6e01743ca805f0f461f5c0dd405f8b6e1ea202ec5bb0f5100fe10487a880731ea413f8012803f1ea400987a704120c4c3d48013041200843b985b70a06007c3cd4021850a261a00fc7a30f521cdc2dc879f0b761f5c3ca40138f5212bc0dd40018f1e03bc071800102de003c00f887700720d340098149031a063c0a7803f04fa180c18e80ff10de267c16883d100b9004e071878f000205bc01c801f10ee003c0b580ef00261d3c2e08875004229b402f81d5122d017e2e0887500be09f41a686650b8e212c168876d059e1ea443b85c110ea176413e8603063a21bc05082cb10c2207c20184d30b0d00e600788f7003e02aa010c00f0f1e038c13e8665000205bc077801305e60afc51085c50b8e170418a83af00da030a00fc00f0f1e00040b7816101c609f407780130e9e0bec00f8827075e00e456a84cf0041017e14d82ab0dea2612010c2fb0b8221d42e3884b04fa000c200872d0b560c5c26087a9057e1db453680930cee045c0a88860803f1e3c41c8000801f1e3c00080e301de004c010884b001e007c13e82fb062e0bec437805f05ae21d42fe80638c1e0eb202fc16b02de09f417d85fd063a11f445580c703d616fc171401f85f60084425816b02de09f44fc849d00ca01e403885c300be141c0e3889303ca057400f812506de22d202fc7c504fa008442582fb093a05bc4fc88ab00ca170c430849f0e9e1db4048800b02d6058440f84d3104e22d423e832911c615842b684bf100e1bdc344805f0f5207ac09c855914d9017e16089370aa6052a007c78f002603bc071800102d61d3c012800f00be09f4332405f84fa13ec0a986d8801f21dc3e2816f02c209f4396880510c2017c14d806310ea0b6416b82c50eda1ea45368091027217742ac867f094a003c40f848900c9003e04881390ab21a1444786870c5e19fc3458245093e134c034800f028614941c685b3051a2adc0e682e515460342031c87702de09f4302834d04d20c7202fc27d04d20c5a012c78f002603bc071800100420094017c66710e90096057886e80430094010886f005e07ba02ac29b054a0c541798a6c805f0084012887502de0bec437827d063a183c1a64021804a21d43a787c507b605ac0b7827d005e0bec4fc88ab069a01943b680a7080201e402a8021104d0156090818f15ca13ca010c27d13f20194038806d00f20d34455846305f6127444981a1004213ec1a4837706f20e74063805503d60b8a017c877004a21d43a787c502de181443b85d9013209f40ea829b069a0c744cf82f3014209041e88a6d10c2207c122849f0806134c198802f0286111c0ac87a8805f218440f833109a609140a08ae50b4d00963e2874f004a026428e8a6d005e1ea4031816f04fa017c4fc88b5149e01e42bd859c80bf026428e8a6d005e1ea4031816f04fa017c276831d00f20192031c245099e141c27d881f10c2127c198814280bf21dc28e8a6d0e0e1db415185e10e5a2014172899f00ce090440f8095020900be13e82d7131615444d08afb133e081403c818a804b009428e8a6c804b21bc2f0874f0f8a026413e802505f6262c3d4848f020900960b7826904fa1134001c10300c9000607180ef00261d3c3c780030f8a0004425817b0cc60bec1798a6d014a02c40cd8861004a207c2808062804b1e3c07780e304fa004c001800110961f140bd8663133e1d3c05282e505f60bcc53680b10336218402f87a900ce0094017405f829a187c0ce402f8f8a091443b872d100a0a84226825d03b619fc34382d90d161db414e8049066600bc31140258f1e004c07780e300061f14000884b02f6198c3a780a5016221bc26b840305ca0bec1798a6d0336218443b85650bba09144cf8067001609f439688050242065c038806b00ea06743d48137024e11340ed82d90eda0a74347868d0d8e1c8c2fa847308c2009421685ad166d00963788647097e0f541eb861d004a1b5c02f8352833b0b5c2aa419b90de1f1424787a905ae11340ed40b185e629b4122899f04fa02c446d88610e0e207c24f84d306621db40a182a30f520c2c4d082d70aa2048410240a58f8a0bcc536824505f6267c13e8875054a067440f8403014a218424f84d306620c2c0908199033610b40a0419d933e0bec13e88db0fbd066e40f84cf10c2088424f833102861ea44fb8875028210f422381d502b30b543b64143854204e41854141854a176c40f84cf0e5a20144308221093e22941988585095a169c18583d507ae148c29981588003000447d4103821a0c72058c4fb0a920d2c2ce40958122091424f813909a6097400786210cfd0006001878f01c609f4077801300021ea4331899f05f60254055810d0162102422d40b1869601d446483cc8157181443b409585f621dc3d4860505f6267c13e83a7089e201c43b860310de0f442a186070a36))) (q (ReplayFast.packedGroup 6 0x9fc0898041049a16d4036411383c205242eb4111849a0d0c2f085b70222044c09e81e100db04f413f891f13f22ad447185730b160194455806d05f609fc2fe832904d6047408c872104a504f617d827f162d044e13f879310ca290441185b904761f5c3a94111868609fc2db823f004216e416f83fd047610f402087530e6220340398865013216043258113093e04442448823128e1b343648689111e24c40c3813d01d61dc2088c27f133e0504088404184fe2512004c6050c26183c43985b90b6e0d0c0aa81530f86002442f89d3055e136445a84730e9a127c005843d10020724200809904e61f5c2908249066e1bbc32586dd0caa24d453682a50c4a1d5c452852307aa08c41df80410ed50abe0a9834304fe0bec3e181c90e9a10ec1d88b16855b0b7c00041c980121e32045c3d701160f9a0a5c14b1089025e19c80971299052e0a587ea82b316e4156401382b2004a08bc1c9022d09be0e4826e8087072402140e38392038a155c4f100250046008801284f3181c00942618392143a12ac3810025006e00d801284a30b1c0094205840a004a11cc531002508de26d801280bf017c00942358392095210ac215002508c64e38012845b07241164227936a004a112c6b30025088638d8012843727dc00942178742004a105c1c91331080e4ec801283fb196c009405380a6004a028c051002506d60da8012836306c400941d783ae004a0f8c227002507b60e4855e83d707242ae405780ae004a0dbc1b7002507a611880128237046c00941e583da004a02cc0590025078e2ab8012838b07240e241df83d2004a0eec1f10025055e0ab801283ab08dc00941c785aa004a0ddc2c900250646167801282a716ec43741478062086a004c00910dd050e53985e8801300243f781530afa1d32004c74d001216ec3e14009849e16dc42f814303aa002404c8547028e253c571881c828f002415d85b710be050c0ea8099060e200439586cd0d12181443984cd0322127c2b78931118e04f20a1c14314da075400485470c7e20742018099066216d4438844707da1b2444781bb0026061c0a3414383aa00242a3863f103a100c04c88010e56050c00985b710be0cc4095887105ae076a095c5db088e0fb436686c70d121c64095855882870024151824503aa151c31f881d0b6a21c410481c68013075404c85470ed6077431f8547001229b440e81d50b6e1334128885f0026127c19884d3028507760ee8191143621cc302887083bb077450d887083bb283453681d50132151c21e82a50c4a181443985b708e215120eac5b902a9071e2ed800b0a8e16dc2eb885f08e2133c1e081390662127c1ab814307be0f84585412b825612ac46841b9837221c20e0c0350147028c46541bb8a8e08c416083810c0a2c34439413d8272004c0958a6d058214aa095c6c70e321b0c095813d0016176c12288d10e06148c29980d0837316d443741b38202106a0d0c1b3002503660b9875080e7178406c8072833f0f2c27c859c833b0b14149419b8c921eea0cbc06114d1063e0498a5b07ce294c21b85fe803f17c400f411182220c720c6c3550721062e22c845e807316b41ee83d707aa00e41854109854204220bac3cb072a11ea0b9c5b50e9d05c61d68066828709140a1416b8a9a004a0aec0030f89056611c82c10635055611d884882a721cc019801c82a3176429a85e8829f11440a6c35b100d001e00380050655052e01e874882830c744de88aa827f0534009413786ea0dfc234412787961172075c2510025000e09b803f0f9200cc3d880030eea03ac3e18127004103ae01f813f0f91000e01f87c900661ec409387390b6e1efc270817d028200fc3e480870bae180c3e1800303c100fe39c814f007e052c075862d0295053e3e9814b8f6200f4567414983c213920a0c73902822b3a0a2c2390025050601e827f0f6104de3da8413007d018e1608012807f00fc3d88acf007a1ce202fc2c105e900fe3da803f04fe20c201fc7c30b6a1f1c01f86030f9100fe03187c2800716ec567803d0f6209fc2db87bf010e16d41ac8403007e083432f83fb0bae1f2422c842b0bb2247c02f831d04d6000c20a811d041605d448a85990d82010c2a9821680bf0cc413f85b50b7216ec17c899f069a0f4418f845b053610b402f85a704a2147c4438170824f174c01f820881d709fc01fc0870c1e1f0c01f877500421f4c093403f807e1d64043860f0f8603ac3ba823f0982049a075c087159e16dc3df860f0f860ffc21e84e1024e247c0754127810e18143e4405f8026017c585403f959e16dc3df873907fe00d401f40eb95d216dc3df8acf0196070c45588c50f5e05540758a54824b08242eb411793320704101838e80f31db403c81038b6a1dba07fc2d7002501e6301877100c7018c45a402584fa2bec0be8025047e03fc18b82f9133e01e427685050001009613e8afb05ce05f42da802481df02442b740e38aee2192068c3d707aa1862063c2a70bba2adc16d85b281871dfc1118818816316d442540af849a159c3a740ab880a1d3a053c139096d02964f98460814328bc30c4095855e0d941c2407582160c7a038c40f08b501ae0fe8316803f102c00f4069871a0e241b0406789ea0d34230405d82c227ec0b94039828a173200fc35508ca0fea009c01f0f56004c3d480390f4e) (q (ReplayFast.packedGroup 6 0x2aec403802106b616f4430849105a605741628a6d048a086c09c8adf00f20a6c1c3872d100a019c00881730122097433f86870d0a1a2c32786cb111e05342df884b0072025c2ef80c70bc60bb417785cf001e09cc52d403986b6086c01085bd10c204e4122825d0d0a223c0a6867f070e1cb4402806700220ff420180390b1e207c1a0849f02e9053625085250961019e1d6814d0326019c24a85fc829b17ac0c981c702e2071c0c981c3069a15a424980210299071e0c983d111e614320e1c22f13b9064e0c980210fe1064e08c80210ccd062e01987f082ff00840e441678042180c0e4415980420022095c399002104862d684a907d1044e198825d06161a1c2d686cb15f903ae04f856e81c71a242ac40a586e219c203dc5b5123901be0e38078808711440c54011861a21e403780110086183c0e44073867e01e2037c0110f260b9c3e4880d0e6201bc3ee807b10f201cc00780210b6e0a042dc863f03920d8c432884f1046133426883310ea6081404c840301d604ac03c407b90ee00443c981130fea1d4c02182e70f921c1c03c809103b603fc03787dd048a16dc13084cc80df00443c982e700de14743fa8159001d01be00882e710f201bc1b18021001d01be43c80110f260b9c3e4827d0ea6010c0e481ef0b6e04842dc863f10ca213c09d8822802321dc037801105ce1f2401085b510f20d8c075827f00f216e4427809f088e082417387c900e6008443985d70b6e133c43281330a520c22008c01100df010c439844d0c1e05fa008c1130fea004413f887680230b9c3e487530226059c03c80430326213c04c87f50216004416c8a9d06320c7c179899f00de01ec0524011808621cc10e82e70f9209cc0968879122207bc00886850c56223c48480e31045064e43985bf0b7207ba0b3c75302261fd417387c904e6010c048887306fa15e43428823111e0c3443c81ef001209fc071c28f0b6e175c07183b082930aec223809f0611045610e812d022904f60fc81750569049608580788227056443b411194da04cc12b410f84420c6a081c34d002503e6088846c818714f41b886f880f31db408180410bc2049403c875500421dac2db87670e0a030c089873304e60bec09e814901f2043c2628b16829300843b580790eaa16dc3b387050bc2030c089873304e604f429484df024a1cec11586850c1e223c2dc84b70ec60cc43af83b10c7904f626f800b152a127c37086eb0dda1a2432a822b0e750496399827f0eb600f42dc876281871d6c010876b0c221dba03cc079018504860f4825480f3008403c876a82271dc401086030ed5030e3ad80330ee215f4399407580421d3a034c4b1091a015626e877e8087008443b403f88b21182008c25f114604b400887dc8043008401f858504fe056400e40218b0a04f400e81210bc2015406185d900d216e42db81550e92049408982090042175c39a81e10b76127c0018133123e153c372871900ea14d413d88d1085a1ccc0e1810b0b3e010a03ac05500d2161409e801d0b6e1d242dc8155024a08242eb81e100421cd42dd80030266153c37586890226064c03a89a8824b048430280c280d3030c09086050b0a04f400e814900d2049209dc5350662026409c813b150216c42d68639163904ee09c85350d9a1b24344888f02762c72034c0550806044c27b850504521e2401a80690082026413989b111b101a602a850509ee08a43c480350ffa133c20181210226030c2c2813d003a16ec0a2819300ea000c12a8767013209cc536844702ce160444a897f0c4a0f54355867f01ea01a429d868b063a144c17289128453078428284cf00aa100c08981210b0a04f400e833100821f5c04c877b0e4e08140a2807504aa1d540958a6c840b026424f8331027214d418585b11555044e0908585027a007414d811308da1cec088c8f9021a0eea061c0550b0a04f400e803f0ea616dc43285b902aa030c0928585027a04842dd81110005030e28287930fae010202aca41007e208c0908605024200fc41185d90fee1ca439f8585027a00742dc82090b6e055401085d710321dfc26781e10b76127c0018add013204cc48f80550ebe111c15d80df04be189c12a81930d0e1a14291853314da0c2c256864f0c5e1b2c01c833907ae0f541cd80f70c3217fc0b181ab0c6101562c2813d003a082401085d703c21cfc2db88190b76000c48f8add0242070c085807514da015429a8245018501d62c2813d003a05140e380748327161409e801d0b76051412a8921000504862c281210b6a1c02090c209024204120a0c12d028104862c2813d003a05240c982310b0a04f400e85b50f22141416f823f148220843ff809902420a6c2668665040a1bac37486890d9609642d88a80840b16144ad854f0a3e226411441218326161409e801d046216d43c887ff1482208411f8993062e081409084cc840b1ba436583d311ae1dba090c95b0a9e147c0908139040908c606c82311482094e2da8820847704cc1398594846301042c2813d003a1f5c0a4c5b90475050608082b7083504f601f8158823b00a410c4113854a01062dd8002807f01042c2803f003a16d408985b50082161401f801d081a184c3804119807a05ca089c61300db1d4401e884c80830eb4020828f0a06175c13285fc8083132c106865e807f01042dd803e8083) (ReplayFast.packedGroup 6 0x7be28b839f00420ad440387f10552113c0f742b5832206ba154c0210b0a08fc01e87f0830f0b54032415190ea207c430815d02a21b9c0c3427587e600442088498824f049c0be80c6824f003c010812700ea159c3c782750fe206bc0c885c5046909a616482e0824f00841cf800f024e11bc3a780210ace1e3c01082750fe2099e16881ae824f008405781178b8e0572082c12710e9032e16482de80d729b4150815c800f0ad41ca806b058a03fc06583c3020a0e542648117000e0c8a08bc11705510416065806b01fe0b1415a8383123e0a7c032817909920be408240cb80d617b426382b5072a0bf200fc2b5001e032c22a801e819716f403582d3004210b416c80ff056a0e54007858506aa032c1fe823f10c2212c0ae8101012a00e409c8590819726e44db80ca80d70ad41aa82b5072a0dcc134826700d50bf603b8064856b16fc06382fd0b7a178415a802110c20bfc4254301818a057a17fc7d70e9d0bf62c2825485f7161401c823e85ef10b421f82f585b217ba14fc3950609007600e87f0852f014c07442818266243c55642578ac21594104c1e105bd06ee0dd81b70472031414b401d803a16e4130401d906a007439e402985b6033c008401d803a00a4294882e805320bc140832d0b7608243d887790fae1f8400e860f051e09cc04c813309be095c35e848d07620d542d7836b06e6096c014874284af16ec1048779003a1ec4099860f0bc209cc04c86eb0d12097c1da860304ad0a062dd82090ef2007426f87b1026609cc04c8aad0dd61ba434486cb04b6097c2d885e707d50826104801d0b6a0a7a104c01d069e0a0410480cf0bae2a941fd40e5858e0b7a065c0cb08d5016e065805a80f3039403c40e981d201e2073c0e700f10b7616e807885db0d7c03c42e788a601e2029c05300f1015e02b8078820f041c03c42c3858601e216cc2d900f10b46168807880b3016403c40c5818a01e206ec0dd00f1036e06d807885c717c42bf40118bf20042170c5fd00210b7e2fd801085b712e400842d78606004216ac2fd00210b3e261801085970bdc00842c985f60042163c57300210b062b68010857f0bfc00840278b5a009a15ac0210765083e152862481bf0ae406f4109848a04220b6c43f041d00560b68014822b0adc08a42b186420b82157c43b0391071e13981c6855b00841f742ab80420f92154c54108cd09960108aba82ab0554130c1ef0fcd01b6036842d089e189404f81ee84970904125875100422ce2125c173048309041254255903e008440e424b84aa092a12ec4490eb9096639680210e55095e328801084ab095401e85b903dd0956308886f007a07bc18385c310c2184c01f424b807a08bc0f74241807a16fc0f7423f8e9e00843a64231900a0084400406d80da04662df811880db0ac4036822f8b7221d2114c2a5109605ec21e8624844b034c06b80490b65087e13b806b043d083e049810101ad046608c81ee840b11f400841bb837601e20f7c84b00422124308807a83c30c0400841c781220df20c0c1310946069c1258a4d0c8206040e741c590de2d043f881910bc2183c0f782ab044903b607680788013002443841c3851e0c4a0dfc40f08b204a20d7c277090101de1e7807683271d3c05784010a1505d60ae856701dd05c615f8518824f0aa4536412189c6008440f84e110c103e615f80f8823f01b43f9410b850a18d2052c289051606bc05f80a4807f00843f8818b00221d3c01e884b007e042c01084930812125c403410b8042062c067c3ad002100fe010818b00221fc41e3803f0e9e00f4425844f03f2049a01fc021031600442ba802b077a212a015c021103e1d3c01087d70001003e0108585001e11442de802b043617042df817310c205744258139007200fc53682a114ae1a1444780cf103e1f5c2a7804e807f003c228802b0b8205cc0ae8039004216fc10d85bd10c2212c01f80eb00cf1c5c03c403f801e114401582c50bde147c01f83cb043617040ae80210b7a218409c80670d0a223c0858919058a008426784d50f1e08fc12088c109da081c326410b801e114401582c50bde147c01f85bf0b7a005201fc00f08a200ac2e0817302ba00e401085bf02f6086c2de88610272212c01f881f00f20cc4201856f023e1a1c34286cb111e048425a4105838a083a067c00f08a20f2c04bc4590749025604980910f7500fe007845100560b6408585ef007e0f442c9899f063500e601080af04e60ab2007c00f0057019c00880210315003e010800f099e2aec015823f0072167440f83a9100e15ac2698a028057008455d800f099e1e3c01585bd10c2138440f8095002900ae01084d50d5a218448f819e801f003c04b802b00f102f6132831a812f0b7416c8b2a8057003c01080970002178408285410b8205742df80211096027c005872d100a14440338011026605c453685dd048a0a8c2ac867f0d0e1a1434586cb111e05d42d6849f0946119c0d18289051a0bb417780bf017a064c1f58445019e16cc306802b0c51064e198833706720cf20bac34107ba12ca04bc00f012e29b40b8c2c5037e0d3427f40c78042000204bc00f0b8205742df8021109614442f08105012e04cc00040978546091404f8021100a0c1c2f0858504ba19fc34386850d96223c2ef894d066e17cc3928616807308fc245400f8042)))) (q (q (ReplayFast.packedGroup 6 0x21bc26f880502fa057401e826d02f61d3c16480cb0802066c13085610a420d7419c85ef03d60e8c0848a6d050e01941058107147603b2084c4df043a14b409c82a1048a0ba4015830f0d0e1a1437f86cb111e16245178a710771037e063803d01be0a343c740df80ba133400040c78b6a000202ec03d00ba031c12681530c1e021a063c0df00ba09d401e805b004221d4063822f03a20dec53640a1862e028418f40df80ba05c413a40a1820e061a045c43f0126022c050405d84ea00f402d815d00ba13540ce810901be002456d86eb0d12071c58740df82fa21d4057844301bd0426121800915b61bac337825704e604240c181ff14d9095e0ac875080130084004424382fa21d405785350572088c307824510de29b403cc28300f2090a0cec05d02ba09d401e805b04ae16d415b84d50016127c3a781c70202024433f86870d0a1bb4317888f14e2284428f85370592032c2b084bf02c60a5c536819d0b7e02e4474884a852f1d3c0e386870c5e0244080872d100a0adc2df822505ee212a12bc27500ba057402d85b502fa02bc0a88585021229b406584ef026d054616c886f01ca0b2406582c106ba17bc2c6815080bb00f402e878f04ae0a360ac879084af01740e4c5b50f1d017602d815d001609d401e81c9051a00040bf84d115b61b84376860f0ea202442478a6d169a095c02e428d82ba0004142817f040229b40ac848f0ea2026448e420185960b0c10081e085070b2c161807902a107260ae827500b60a0c06381c902e61474048848f14d90a0e13a82d90049039616a80e483a30a9c221836c819b0744066828c84f716ec000427584ea09ec2f0801d0482021a13dc27b0fe600f443a8021158509ee01e8613097600f213ac73d007a185411f4261859e0b7a123c9f1052d050e049844708060cc40a14237824a0b0c18d4235824a01bc18d419b85b60b7a0a5c0d301720a520a4c191029500f60cd803c809b08fc018c13309be14a40a4402d8a6a0ae409c84df043a00a401586e30cea00c401a802d03a60e4c026863b0d421c4419d8280845f0b440a5405584e6008402d8139057224c4342888f0b920154147806987620c4a02ac05b0a6a04e415780550b5e01a20a6c13714d904ee02d881f024208ba02ac05b0a6a04e44578685111e115c3158055055e04ec3c28a2b102904ee09c88af0d0a223c29a82b900520e2c0a680a70c56026409d843506721dfc2fb81470c6e0c3a117c3310501087e092806f0592043a10bc12710e9081e093878f0fae207a067c0cf081e126c0c382e083e316e400041b98b7221ba08fc51508e904662df822e807b007408c801d007a0574120811f0ea100f601e85c704c1047e12081b8807b00741ed803d023e06e6308823e836f016c26f81b880ab016c0908055039101e616b80e480b701e402d406d853e01b202dc861036e016a0f1c2850c7d06de0f18863004206da0abc2c302ad06de301885e826f0b2c1618290824f01bc13f812680f3078c431815910c1014602980ed00f20314234821700a206dc09b41ef83d20c920f6ca01062d079e1fa826883c716d443041e185960b7a0efc42904420a5c0c3831a837f0b7417a419b819e09a203ec2370b0601f20b8c2d30295055e09289a482a30194083831a80b7033c02d82690fd5052e164821e824f08dc083822108fd03e6083806480fb0c5c18c81f10699016e43083070b72052a00bc1e503be005c02d406d830e00fa028c051073e0e5c20c81dc8037055c0f1801a809f00ec1e2807c807f0afc16f402b910a1b944f64029827226ca008c39f00420044403851700560824536842d001e008443a801105562184156803f0fe2176c015839f100e00041598247005100fe01f815d0056008400882ab10c20e7c40382ad001e21d4216815f03da207c24f806d14da04142ed827b009d01b61658170809f00fc0ae802100220aac43082ad0f1e0a0c07c82a914d900fe015800f004221d400882ab10c20e7c4038517055a049c28f842d007e0ae409c815f1366207c26984e104ea1e3a015c00f004221d400882ab10c20ab4093851f085a16140c5815f103e066c0ae82b9027205444d984e1009d004601080110316057c0df819b10c200ac0ae401185ce1094007802110ea049c28f826900221fc40f782e102ba07840368a6c837f00840af800f10ea049c28f842d02d60aac212844f05ce212c0df815d03de066c00841bf857a027c1078a6d035e221438c85e90bb20b2c17041af86fa00020afc00f004221d4093851f085a0f2c0d7815d02be0aac27c85c3084a109c0bd820f14da103c0df849b069a23e448f859b040e0a620afc00f004221d40d7815d024e147c21681e7084e113c11a817b041e29b4031815e83cf0084430800f10ea06bc0ae83cb024e0e7c28f842d055a201c09c82b90a2e26cc26781e680570084227802b10950aa6007802110ea176c0f6842d0537091c00041af879607bc0d784f903cd06be2e3839f001e0ad40d7823508de0b420cdc24d0536171c0cd429b8b8a07b4010829b0c02218214dc2fd0a3e10b4007802110ea218440f85d90662169c14d81ae83db0e7c00785c703da0e0c237826683db0aa40fa839f001e07b217ec0210b0a1ae411f41ed83da0ad2154c27703de079c2c9841707a215c20f7c00f03de0e7c28b85c503d9) (q (ReplayFast.packedGroup 6 0x16c26f821d001214b42b286bd0dca1bfc2c483b700e100960048609000f00940a98006804b001c01081ad0056095403a8009004a176402d8535007e0af40a1402b804200ac42585c7000d00b60928073070900ae015802d0042002401285d900b600fc15e84470536005201fc02b005a099c003402d8042062c004402b80121814012c02d000f002402d815d004a001c29a85d9005605fc11f81c7110a1c64468803e8057002400385d900b614d40ae8025056e04e41188033068621bc000817d0056017411f80af02ea1a14442862b111e1c642f488d1085a10e4224884b027a09540908035149a29c40c287fb0b9a084c51c402b80b617243758689038e1d3a003c02b0b6a001c333802a8053016c09c86bd0052038c37540298112026c12280090bba0adc02d81390d7a1b84375868b024619e4066861d008e069414e82ef0b51001e01585b502ba009415b805b02720964118800900660d0c437800f000e10fc24f800109aa0bec07586870d0a18bc365888f0f9a02745388537047e10040b68a0b011607342d88a28804b015401f805502ba009402d808f02fa0964118800900660d0c437884b00ba0494039838504aa048411f80af006a01b401485af048a08cc53686eb05e619bc11b82110ff500a615c8535005200d409c828111620cd4197867f0d0a18ac44781850ff608cc5388a4d042616b42258a510842021403f406d857214d42e482230dd609143378a6d0ff60bcc108823680ab0024019834300da0574047802500ba0f6c0be8055047d01b60ae8025011e05f403680af001200cc1a1886f00ba0ae402d8535010629b4179815681070024019834310de091400a813a80db0574047802507b60ae402d817d0b921bac34480af027205ec12f405d8c0a0022012c02b004a199c01fc5b902a90096015803f10de0094007403f8b6a00aa012c00900660d0c015808f02fa0964118815d00b621bc00384d5047e02bc2008521066e0ce401f82f3123e009201fc05b093e05740048a6d00d624cc12282230cfe149409180d1068100f60aa884a804b0b6418d829301ba031413285ee801b0814170400984ea00340048148801b0574012803d0c1e01b401f8091004a0aec01e84430202016c13a8009018204cc139825f0d0e18bc06980b90366095416480bf04b208c401e80250576016c099825f0d0e18bc469844301a6221438c8685111e19fc2f0800904ea176c107825d02b22d0c291808300ba127c259800d01750306307808e817f29b4031829281771bb40058245017e16cc2f181630c8206ac37d811f097d02de06d8294807f002413a803f004a00f4307827504fe002413a80b180de21bc16481450636041c0728064814309fc000408f82fe0002041c00904ea016c09084d500b901b6012803d0c1e08fa013c2c70b2d009600482750292046401380250f8e213401e8751080210fc04f827500b601b411d879080db1d4443a80f1050a079c2eb4025801209d4013815d004a02c402d8133157e00f421f817304e604042008590804b009407f82c90002089c134826104fe07b2012c0ff004a072202ec2bf028a01b201fc06f04420282013c00904ea00fc10b815d001209d4013812700de0b24134819b04c20d742f7821501f2077a013c05b026605f4005800904ea01bc01e84d50b6a2014396884b0e9e05ec05787d708020544290858501960ce419b856109de158c536824504b619fc34386850dda193c365888f15a224d45178a3102ca058c3068619004e030403f403f84ea0024063806f0f2221d40f4803e809719842e6403f850a0282004c009007a183c01f40098012054c02d803f0a6a178411f82590462037c098805d04ea00f401082bf03c229b408285db016e03bc22181010bd225e4389871d0e321a2c32e86790dca020c02381811422098c2d6808f019a18740d285a901760a2c06a80f30096108c19340ef84ea08bc00440b780ba0afc13a80df030e048201fc009005b0934043402b90ea00844384009807a016c0ae80df005a00fc05b8009005609cc12b402b89be087429682b7027200ac30786750e5e20243a8811503a603bc02486870d0a16e4365888f109a29345388401011502de2da803f805a037c0be815d007e21d4057803d0886016c29a82b700ba09d4014812109be029e43782bf030d00fe396880502ba00b415b80df02fa016c09c805d04ea00f4003886f0a5a087426f874f015e04040a0809102ea00ac34386850cb219d4365862b111e073c08a812f149a12340538a71034616b401f8a0b14da0ac42198224807f09d416582c5052100b606f805b02ba017413a803d021200b401f8a6d04fe080201fc27500b600f402e815d01be0424016800902b2137c10e852d054204e43a8827305d200ac33f86850cea18ac447818103a6073c05b8183025e051c0d28952805b21d40168a6d059600fc322402d8a6a05f4057874f0e5a201411483db005a21bc15f817104aa061e48f806c82e314d417488850e320ae42ed85e9090a121c22084310d0a223c343864f157208cc5658085064d04262da827500ba001c06f817d00b6057409c803d100a21bc296821d09be199c1ed8109040229b403582450e9e02bc0bd8401126200ac14086870cea0cdc19c864f0d9624d4517860a821309d416c866707b6037c02d805d000e) (ReplayFast.packedGroup 6 0x19fc3428703111e0f5406186bc802b03fc0fe81bb05e60c0403282030db208840298107009e201a005c0090c0a00160158005109601ec002802b109600243018154800b0024019801d000e0014136800b002a0364093801701fe00fa00ac00b0012059c003800b0b76000c0048033003a001402d8273009a049a005c005001200cc00e80070016021c43a8029015d002e00080090e9e00141368033003a001c0be8567056a0712002c009006600740038005024e0024019801d00160bcc0028125000e01bc087400b80021d3c005800500b629b4011802d02ba0264451820f0fae19fc342851f0a52148c299888f002900b60048033003a001c0378046804700043a7800b001200cc00e8005024a001c037805b085a008c0ae87d7103e180c437814507960c6c2308247133d008e0048033003a001c15a82770389004e07680e700ae031411c86d88017001c0048033003a001406c8127000e0024019801d010e049402d800110ea05f40df8207042a103c0214005801200cc00e8007000a018c00b800b088e0024019801d000e0014031805b0e9e000404982f3004605744868031057621bc12f810300261a1c0d080f50c5e052a011c00900660074003825080170024019801d000e0014031800b002f09fc03e400b80c621d40fe82f30ac60d3418d820303ae053c2f7400580b60024019801d14da00dc0028447002e0574005809f00620444107823104b208fc33f86870d0a147c29185330fae1bb4365888f04aa0054147827f0bae133c1d8809d093e0d041ea83d70059005612a80090066007412c823100b604cc003886f028a00541e5849f09aa166409a83410ac20f540254017801200cc00e80070091001653680370012177402d8033003a001c06c8087001604cc08882a3048a19fc34386850d162914327862f0d96223c002804101fe003c0db8281096229342d684a1002e016c19c8337012600242ee8033003a001c07a834d03e60294177818f07c6034c2d98023015901060048033003a021c02d87d700810016003800900660074043805b0fae0a8c126809302fa147c02a80ff0bde12442168451000a005e0048033003a001c03e8221017900160048033003a001c07a834d021a035c1108017008a06c40da81dd000a056a02ac00900660074020c875104203c40e1403780b600dc223827b02ba027c1078529011d00de0048033003a03640208007001200cc01b801c80831e4443a8285007f03c436285d6806f03fc050807c805b18642f1854a80570024015800700aa00dc016806f024a00fc113886e806f00fc0dc800700aa171c0ae803f008229b408c82bb03e208fc139805b0266024412f8685111e18ac343862f0cfe1bb412c800b03f20c1c0a283cb00d210b42278011132e166426783950ac2127c25e84bf09660d440b2832d06ce00dc08e4069879604cc00581f902fa04f41c2849f09aa1af4259851f065a16641f88561131a0b3425e404180c60bcc03e827f008221ba02ac117000e0154039806f024a00fc093886f028a0c6c179899f07a2091c230405580b607c40998121001204642ec8307000e0aec01f823104b208fc12a8273012200d412f867f0d0e1a14345864f0c5e18ac4478219030a05840fb805514da00dc224843900d2127c0ec81631642148c2d98371101e10ba034c4390892016c09985e509622934250863302d100de07b819701fa00da02ac2f3169a21bc00980f5015900fe01f811880930644023c27700f9010602f8102805700cc00e402981fe076a012c001001218240bf401981f207ba003c0470052010401485b9000e006402a8b4501b10066014801904a5001e00385bb0051001e00480070c0600a42dc8007003200a40ae804900b604e4296802500aa21343c88821099a03645558099080616c401582b7022500ae0048033003a0494014828500b604e40058019041a1b141fd8473107a042c18f82e5058619b401540558b6a00a2024c05b09ba094a014c029008f001c01fc603001100a608c80288057016c003852d0012159457388bb0be900a600380090c06021c00c881f00b6212c00087d701b1006600380090c0600640048033003a00941478069000e016c014802b0a5a1f343758689007e071c06c403f80820062014c019001200cc00e802503c616d43c84019800e002430188750b8221d42df802b02ba0adc0038001043a016c0988875001200cc00e852d1096027c01f8675039e068c012802900aa0d6401588050e5a027c02d80070a5a04c415b821d007e19d40e98049039e011c08a868f001209142ac81a50352069c14e867f0d0e1a1417786cb0c56006430685d105d6177c3678273080d00a6003821d00b604c4296815d056e212c04f803f0cea073c0d1872d100a0024019801d0052015202ec6090011015653682c50ac500fe442827080570024003860302320024019801d004a049401585b500820a3c0048033003a078c034800b000e016c3c884df043a0024019801d0a5a159435e86e10dca09fc376871f0dfe27f42c48161076e2d34135812914da0b9423985dd0be900ae012887500021704003805b0b0a0024019801d037e09bc16e82d9024a14b40ae802b02f600fc536806b048a0c3c02280c901d100fe16c80070b0a06fc00482f30ac608dc28c81fb045a0b8c0c6402b800e))) (q (ReplayFast.packedGroup 5 0x19fc3438685110a1a2c327862b0e32051c0c48213002e1744030869305e20a240d481cb0bd2110421885d4802f03ec05a400d8162002e00f87b2800b007c00a8875001a180c002800b02a600a41e5891f0b3a057c04b80308023017c01f4005800a003600580ce800b180c2ec8009001600143a7886f02ba212c04a8017007206bc442871911a2147c013400b802a21d4302860f059200344378031005201dc0054005802a001443a8019024a0f2c0388011004f247c016401990de180c067401385e6004a00bc0290081001601080048017247c0138064800b001c01b800500161cb440288750e9e05745368105000210f404c840104e624cc3ab808d0b02083c33f83d50c96149c29c812314961862005c005006e0f6c037800b0f1e21d43a7815d14da09cc30282290a3e183c437814500520b242cb831b058e03e2005c06f002e07a4019827d033208f40b7899f0031001600288750c0a183c09b820910de082c0de80f9008d0016161803707b60bcc0338203005e201c0058004806f00244254007802a00840034025806e0572003c01f10ea0574012800705720004096881f02fa0024425874f02f602bc015c403010100960ae80370002001c40f874f006a0024425840302ba05f4057817b10ea00941798a6d054a186a012c001000e207c3a780350012212c201815d02fa02bc0bd8875014621d4004884b000e207c3a7815d000205f4057817b004a004c53682a51285004e092806f00ce080c017880705da016411080430025009643a815d006e1ecc015400580c607f40028064800f21d40228359000e0d54207817902ee1b6403280250076156a023c2f305862692022c15d006e181430780a68057183c015886e800b075400280a900a1010e4f581dc807f0d3401f404187960514011859c80570afc0158023028a165a01fc2cb00c6043a01ec66b0ce619ec0e7893303460532001c24b000500de3a782410fe1006e0968a2a800b006c0024033827e0012018c2ab000900be1a38004805b067c002402b83ea0012003c00709cd00a627c8004804b0d14002402382d60012010c5c50009007e2de8004802f140400240158b6e0012004c5c30009001e2538005800e005400480050c1200f200ac5b90012001c0028605005d002e0378107044223e403281a1016e0792003c00b000e0084127805d0009001e005887501c2001402d874f000e0094049843f080205f409982730492192c0c94007800a1d3c200800700120f6c019801d001621d4402802502fa016c304886f0436007c2e0835d093e172c26a8087121a159c288852102f61f5c19b881f002a29b42ee824504b6) (q (ReplayFast.packedGroup 3 0x1440f815d001621bc007803910ea000400980090122212c17e81c0802f005c00f8874802f180c3a78005103e000401a815d04e621bc00980910012212c17e80a280271d3c002881f000205741398009109605ec00982b9025a00aa009c86f0016008c0a2806f002e004c17c899f07a2014c13c81e50a36046a00bc1450469003609580950165002e00f8195003e21d44378005103e0574005874f015600e400082c9006a003415d8443012204040a0847912fe192c122865714da034c03188de801b001c3a78005103e000401a86ad10de057401c80ab10ea2014396800b060e003415c8079025a29b411582450bb6) (ReplayFast.packedGroup 2 0x84000800500060092002c01d0003008400a80070016005c002881f02ba08343a78009000209cc01a800f012215e400f8875002229b445186870c9e04ac42584030019003e0008273000a207c00f821f10ea006c10e812d057214bc01e40098e9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460810 : (runProg 6 (evenMask 217) (s2460810,get4 s2460810 0) p2460810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  intro h60 h64 h75 h91 h107 h122
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2460810 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4095,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1165 71),Z2236,(R (R Z3263 u123 123) u125 125)⟩,⟨Z440,(R u91 Z1429 91),Z2435,Z3564⟩,⟨Z771,(R u91 Z1592 91),Z2689,Z3830⟩,⟨Z977,(R u101 Z1899 101),Z2857,Z3988⟩⟩,⟨⟨⟨Z87,Z4112,Z87,Z87⟩,Z1205,(R u37 Z2285 37),Z3324⟩,⟨Z483,Z1505,(R u57 Z2493 57),Z3635⟩,⟨Z864,(R u37 (R u1 Z1666 1) 37),Z2754,Z3881⟩,⟨Z1022,(R u101 Z1940 101),(R u57 Z2920 57),Z4010⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4131,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1227,Z2343,Z3385⟩,⟨Z611,Z1528,Z2618,Z3706⟩,⟨Z892,Z1751,Z2781,(R Z3949 u76 76)⟩,⟨(R Z1070 u69 69),Z2048,(R u122 (R u121 Z2979 121) 122),Z4029⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4155 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1335 u89 89),Z2370,Z3483⟩,⟨Z693,Z1549,Z2663,Z3775⟩,⟨Z917,Z1844,Z2806,Z3970⟩,⟨Z1115,Z2124,Z3158,Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4099,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u71 Z1172 71),(R u107 Z2250 107),(R u64 Z3272 64)⟩,⟨Z446,Z1469,Z2457,Z3570⟩,⟨Z799,(R u64 Z1610 64),Z2693,Z3853⟩,⟨Z996,(R u37 Z1908 37),Z2882,Z3993⟩⟩,⟨⟨⟨Z141,Z4118,Z141,Z141⟩,Z1212,(R u101 Z2317 101),Z3334⟩,⟨(R (R Z490 u73 73) u76 76),Z1509,Z2544,Z3652⟩,⟨Z871,(R u101 (R u65 Z1692 65) 101),Z2764,Z3915⟩,⟨Z1032,(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57),(R Z4014 u60 60)⟩⟩,⟨⟨⟨Z264,Z4136,Z264,Z264⟩,(R u57 Z1245 57),Z2349,Z3432⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1534,(R (R Z2642 u113 113) u123 123),Z3712⟩,⟨Z901,Z1759,Z2790,(R Z3954 u76 76)⟩,⟨Z1076,Z2053,(R u122 Z2998 122),Z4033⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4159 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u91 (R u75 Z1384 75) 91),Z2376,Z3506⟩,⟨Z702,Z1562,Z2677,Z3782⟩,⟨(R Z943 u27 27),Z1867,Z2830,Z3975⟩,⟨Z1124,(R Z2141 u58 58),(R Z3183 u58 58),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,(R u107 Z2255 107),(R u64 Z3279 64)⟩,⟨Z452,(R (R Z1495 u89 89) u125 125),Z2470,Z3595⟩,⟨(R (R Z806 u76 76) u79 79),Z1635,Z2700,Z3868⟩,⟨Z1003,(R u37 Z1913 37),Z2892,Z3997⟩⟩,⟨⟨⟨Z158,Z4123,Z158,Z158⟩,Z1219,Z2332,Z3338⟩,⟨(R Z569 u11 11),Z1513,(R Z2563 u58 58),Z3661⟩,⟨Z877,Z1726,Z2769,Z3937⟩,⟨Z1050,(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57),Z4019⟩⟩,⟨⟨⟨Z285,Z4147,Z285,Z285⟩,Z1299,Z2358,Z3439⟩,⟨Z673,Z1538,Z2648,Z3733⟩,⟨Z905,Z1765,Z2794,(R Z3958 u76 76)⟩,⟨Z1101,Z2057,(R u122 Z3093 122),Z4058⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4163,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1406,Z2381,Z3524⟩,⟨(R u7 Z719 7),(R Z1578 u27 27),Z2681,Z3787⟩,⟨Z950,(R u37 (R Z1888 u5 5) 37),Z2839,Z3979⟩,⟨Z1128,(R Z2165 u105 105),Z3211,(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4108,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1193,(R Z2275 u76 76),Z3318⟩,⟨Z456,(R (R Z1499 u89 89) u125 125),(R Z2485 u128 128),Z3616⟩,⟨(R u65 Z840 65),(R Z1655 u128 128),(R u101 Z2736 101),Z3876⟩,⟨Z1018,(R u101 Z1934 101),(R Z2909 u128 128),Z4004⟩⟩,⟨⟨⟨Z179,(R Z4127 u60 60),Z179,Z179⟩,Z1223,Z2339,Z3373⟩,⟨Z599,Z1518,(R Z2590 u113 113),Z3668⟩,⟨Z882,Z1732,Z2773,(R Z3942 u76 76)⟩,⟨Z1056,Z2025,(R u122 (R u121 Z2975 121) 122),Z4024⟩⟩,⟨⟨⟨Z293,Z4151,Z293,Z293⟩,(R Z1311 u58 58),Z2366,Z3454⟩,⟨Z679,Z1542,Z2654,Z3756⟩,⟨Z912,Z1818,Z2799,Z3962⟩,⟨Z1107,(R Z2086 u43 43),(R u57 Z3106 57),(R Z4062 u60 60)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4167,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u91 Z1422 91),Z2411,Z3534⟩,⟨Z764,(R u91 Z1584 91),Z2685,Z3816⟩,⟨(R u91 Z961 91),(R u101 Z1892 101),Z2850,Z3984⟩,⟨(R u7 Z1139 7),(R u107 (R u75 Z2214 75) 107),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4096,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1167 71),Z2238,(R u64 Z3266 64)⟩,⟨Z441,Z1431,(R u64 Z2445 64),Z3566⟩,⟨Z776,Z1594,Z2690,Z3833⟩,⟨Z992,(R u101 Z1901 101),Z2858,Z3989⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4113,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1206,Z2299,Z3327⟩,⟨Z484,Z1506,(R u57 Z2497 57),Z3644⟩,⟨Z865,(R u37 (R u1 Z1672 1) 37),Z2758,Z3882⟩,⟨Z1023,(R u101 Z1941 101),(R u57 Z2921 57),Z4011⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4133,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1228,Z2345,Z3388⟩,⟨(R Z621 u5 5),Z1529,Z2626,Z3707⟩,⟨Z894,Z1753,Z2783,(R Z3950 u76 76)⟩,⟨(R Z1072 u69 69),Z2049,(R u122 (R u121 Z2980 121) 122),Z4030⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4156,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u91 Z1372 91),Z2371,Z3486⟩,⟨Z694,Z1551,Z2666,Z3776⟩,⟨Z921,Z1854,Z2807,Z3971⟩,⟨Z1117,Z2128,(R u64 Z3160 64),Z4068⟩⟩⟩,⟨⟨⟨⟨Z35,Z4100,Z35,Z35⟩,(R u71 Z1174 71),(R u107 Z2251 107),(R u64 Z3273 64)⟩,⟨Z447,Z1470,Z2463,Z3589⟩,⟨Z800,(R u64 Z1615 64),Z2694,Z3854⟩,⟨Z997,(R u37 Z1910 37),Z2886,Z3994⟩⟩,⟨⟨⟨Z153,Z4119,Z153,Z153⟩,Z1213,(R (R Z2325 u105 105) u125 125),Z3335⟩,⟨Z564,Z1510,Z2548,Z3653⟩,⟨Z873,(R u101 (R u65 Z1698 65) 101),Z2765,Z3931⟩,⟨Z1034,(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57),Z4015⟩⟩,⟨⟨⟨Z267,(R Z4137 u60 60),Z267,Z267⟩,(R u57 Z1253 57),Z2351,Z3433⟩,⟨Z652,Z1535,(R (R Z2644 u113 113) u123 123),Z3713⟩,⟨Z902,Z1761,Z2791,(R Z3955 u76 76)⟩,⟨Z1080,Z2054,(R u57 Z3010 57),Z4050⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4160,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2377,Z3509⟩,⟨Z703,Z1563,Z2678,Z3783⟩,⟨(R u91 Z945 91),Z1868,Z2833,Z3976⟩,⟨Z1125,(R Z2142 u58 58),(R u122 Z3201 122),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1183,(R u107 Z2257 107),(R u64 Z3280 64)⟩,⟨Z453,(R (R Z1496 u89 89) u125 125),Z2476,Z3611⟩,⟨Z811,Z1649,(R u37 Z2710 37),Z3873⟩,⟨Z1008,(R u37 Z1914 37),Z2901,Z3998⟩⟩,⟨⟨⟨Z159,Z4124,Z159,Z159⟩,Z1220,Z2333,Z3339⟩,⟨(R Z570 u11 11),Z1515,(R Z2565 u58 58),Z3663⟩,⟨Z879,Z1727,Z2770,(R Z3939 u76 76)⟩,⟨Z1051,(R u101 (R u71 Z1999 71) 101),(R (R u57 Z2929 57) u58 58),Z4021⟩⟩,⟨⟨⟨Z287,Z4148,Z287,Z287⟩,Z1302,Z2359,Z3445⟩,⟨Z675,Z1539,Z2650,Z3745⟩,⟨Z906,(R Z1787 u43 43),Z2795,(R Z3959 u76 76)⟩,⟨Z1102,Z2059,(R u122 Z3094 122),Z4059⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4164,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1408,Z2382,Z3528⟩,⟨(R u7 Z725 7),(R u91 Z1580 91),Z2682,Z3789⟩,⟨(R u91 Z952 91),(R u101 Z1889 101),Z2841,Z3980⟩,⟨Z1129,(R u107 Z2201 107),(R u64 Z3220 64),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4109,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1194,Z2276,Z3319⟩,⟨Z457,Z1500,(R Z2486 u128 128),Z3619⟩,⟨(R u65 Z843 65),(R Z1656 u128 128),(R u101 Z2742 101),Z3877⟩,⟨Z1019,(R u101 Z1936 101),(R Z2910 u128 128),Z4005⟩⟩,⟨⟨⟨Z180,Z4128,Z180,Z180⟩,Z1224,Z2340,Z3375⟩,⟨Z602,Z1519,Z2594,Z3670⟩,⟨Z883,Z1734,Z2776,(R Z3944 u76 76)⟩,⟨Z1058,Z2028,(R u122 (R u121 Z2976 121) 122),Z4025⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4152,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1312 u58 58),Z2367,Z3456⟩,⟨Z680,Z1546,Z2657,Z3757⟩,⟨Z914,Z1839,Z2800,Z3965⟩,⟨Z1108,Z2117,(R u57 Z3112 57),Z4063⟩⟩,⟨⟨(R u71 Z370 71),(R u91 Z1424 91),(R u107 Z2414 107),Z3545⟩,⟨Z765,(R u91 Z1586 91),Z2686,Z3820⟩,⟨(R Z966 u67 67),(R u101 Z1895 101),Z2853,Z3985⟩,⟨(R u71 Z1158 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4097 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1169 71),Z2241,(R u64 Z3267 64)⟩,⟨Z443,Z1438,(R u64 Z2447 64),Z3568⟩,⟨Z777,(R u91 Z1597 91),Z2691,Z3837⟩,⟨Z994,(R u101 (R Z1904 u69 69) 101),Z2859,Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4114,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1209,(R u101 Z2304 101),Z3328⟩,⟨(R (R Z488 u73 73) u76 76),Z1507,(R u57 Z2503 57),Z3645⟩,⟨Z868,(R u37 (R u1 Z1677 1) 37),Z2760,Z3890⟩,⟨Z1025,Z1957,(R u57 Z2922 57),Z4012⟩⟩,⟨⟨⟨Z247,Z4134,Z247,Z247⟩,(R u57 Z1242 57),Z2347,Z3390⟩,⟨Z635,Z1530,Z2627,Z3708⟩,⟨Z895,Z1754,Z2786,(R Z3951 u76 76)⟩,⟨(R Z1074 u69 69),Z2050,(R u122 (R u121 Z2981 121) 122),(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4157,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u91 (R u75 Z1373 75) 91),Z2373,Z3500⟩,⟨Z699,Z1553,Z2674,Z3778⟩,⟨Z924,Z1865,Z2811,Z3973⟩,⟨Z1120,(R Z2138 u58 58),(R u64 Z3172 64),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4101,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1175 71),(R u107 Z2252 107),(R u64 Z3274 64)⟩,⟨Z450,Z1472,Z2465,Z3591⟩,⟨Z804,(R u64 Z1616 64),Z2696,Z3861⟩,⟨Z999,(R u37 Z1911 37),Z2889,Z3995⟩⟩,⟨⟨⟨Z155,Z4120,Z155,Z155⟩,Z1215,Z2329,Z3336⟩,⟨(R Z567 u11 11),Z1511,Z2560,Z3656⟩,⟨Z875,Z1712,Z2766,(R Z3933 u60 60)⟩,⟨Z1038,(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57),Z4016⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4138,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1288,Z2353,Z3436⟩,⟨Z657,Z1536,(R (R Z2646 u113 113) u123 123),Z3715⟩,⟨Z903,Z1762,Z2792,(R Z3956 u76 76)⟩,⟨Z1086,Z2055,(R (R (R Z3024 u27 27) u43 43) u60 60),Z4053⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4161,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1394,Z2378,Z3512⟩,⟨Z704,Z1568,Z2679,Z3784⟩,⟨Z947,Z1869,Z2834,(R Z3977 u60 60)⟩,⟨Z1126,(R Z2143 u58 58),(R u122 Z3202 122),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4105,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1184,Z2260,(R u64 Z3284 64)⟩,⟨Z454,(R Z1497 u125 125),(R Z2482 u128 128),Z3613⟩,⟨(R u1 Z814 1),Z1653,(R u37 Z2716 37),Z3874⟩,⟨Z1014,(R u37 Z1915 37),(R Z2906 u128 128),Z3999⟩⟩,⟨⟨⟨Z161,Z4125,Z161,Z161⟩,Z1221,Z2335,Z3352⟩,⟨(R Z571 u11 11),Z1516,(R Z2566 u58 58),Z3665⟩,⟨Z880,Z1728,Z2771,(R Z3940 u76 76)⟩,⟨Z1053,(R u101 (R u71 Z2000 71) 101),(R u122 (R u121 Z2973 121) 122),Z4022⟩⟩,⟨⟨⟨Z289,Z4149,Z289,Z289⟩,Z1309,Z2361,Z3449⟩,⟨Z676,Z1540,Z2651,Z3746⟩,⟨Z907,(R u107 Z1799 107),Z2797,Z3960⟩,⟨Z1103,(R u57 Z2070 57),Z3098,Z4060⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4165 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1411,(R Z2404 u43 43),Z3530⟩,⟨Z758,Z1581,Z2683,Z3791⟩,⟨(R u91 Z954 91),(R u101 Z1890 101),Z2843,Z3981⟩,⟨(R u7 Z1132 7),(R u107 (R u75 Z2203 75) 107),Z3237,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4110,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1195,(R u37 Z2278 37),Z3321⟩,⟨Z458,Z1501,(R Z2487 u128 128),Z3620⟩,⟨(R u65 Z849 65),(R Z1657 u128 128),(R (R Z2748 u113 113) u125 125),Z3879⟩,⟨Z1020,(R u101 Z1937 101),(R Z2911 u128 128),Z4007⟩⟩,⟨⟨⟨Z183,Z4129,Z183,Z183⟩,Z1225,Z2341,Z3382⟩,⟨Z605,Z1520,Z2615,Z3689⟩,⟨Z884,Z1735,Z2777,(R Z3945 u76 76)⟩,⟨Z1060,Z2031,(R u122 (R u121 Z2977 121) 122),Z4027⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4153,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1313 u58 58),Z2368,Z3458⟩,⟨Z682,Z1547,Z2659,Z3759⟩,⟨Z915,Z1842,Z2802,Z3967⟩,⟨Z1109,Z2119,(R u57 Z3118 57),Z4064⟩⟩,⟨⟨Z386,(R u91 Z1425 91),(R u107 Z2420 107),Z3550⟩,⟨Z769,Z1588,Z2687,Z3825⟩,⟨Z970,(R u101 Z1896 101),Z2855,Z3986⟩,⟨(R u71 Z1161 71),Z2223,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R Z4098 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1171 71),(R (R Z2248 u43 43) u60 60),(R u64 Z3268 64)⟩,⟨Z444,(R Z1446 u76 76),(R u64 Z2451 64),Z3569⟩,⟨Z798,Z1606,Z2692,Z3841⟩,⟨Z995,Z1905,Z2863,Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4115,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1210,(R u101 Z2311 101),Z3333⟩,⟨(R (R Z489 u73 73) u76 76),Z1508,Z2541,Z3651⟩,⟨Z869,(R u37 (R u1 Z1678 1) 37),Z2762,Z3899⟩,⟨Z1028,(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57),Z4013⟩⟩,⟨⟨⟨Z261,Z4135,Z261,Z261⟩,(R u57 Z1244 57),Z2348,Z3401⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1531,(R (R Z2641 u113 113) u123 123),Z3710⟩,⟨Z897,Z1756,Z2788,(R Z3953 u76 76)⟩,⟨(R Z1075 u69 69),Z2051,(R u122 (R u121 Z2982 121) 122),Z4032⟩⟩,⟨⟨⟨Z334,Z4158,Z334,Z334⟩,(R u91 (R u75 Z1375 75) 91),Z2375,Z3501⟩,⟨Z701,Z1557,Z2676,Z3780⟩,⟨(R Z938 u27 27),Z1866,Z2829,Z3974⟩,⟨Z1123,(R Z2140 u58 58),(R u64 Z3174 64),Z4070⟩⟩⟩,⟨⟨⟨⟨Z61,Z4102,Z61,Z61⟩,Z1177,(R u107 Z2254 107),(R u64 Z3278 64)⟩,⟨Z451,Z1487,Z2468,Z3593⟩,⟨(R (R Z805 u76 76) u79 79),Z1627,Z2699,Z3866⟩,⟨Z1000,(R u37 Z1912 37),Z2891,(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z156,Z4121,Z156,Z156⟩,Z1217,Z2330,Z3337⟩,⟨(R Z568 u11 11),Z1512,(R Z2562 u58 58),Z3658⟩,⟨Z876,Z1724,Z2768,Z3935⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R u57 Z2927 57),Z4018⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4139,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1291,Z2356,Z3437⟩,⟨Z661,Z1537,Z2647,Z3732⟩,⟨Z904,Z1763,Z2793,(R (R Z3957 u60 60) u76 76)⟩,⟨Z1098,Z2056,(R u122 Z3092 122),Z4056⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z4162 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1405,Z2380,Z3515⟩,⟨(R u7 Z707 7),Z1569,Z2680,Z3786⟩,⟨(R u91 Z948 91),Z1870,Z2837,Z3978⟩,⟨Z1127,(R u122 Z2162 122),(R (R Z3208 u125 125) u128 128),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4107,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1187,Z2266,(R u64 (R Z3290 u60 60) 64)⟩,⟨Z455,(R (R Z1498 u89 89) u125 125),(R Z2484 u128 128),Z3615⟩,⟨Z833,(R Z1654 u128 128),(R u101 Z2729 101),Z3875⟩,⟨Z1017,(R u101 Z1933 101),(R Z2907 u128 128),Z4002⟩⟩,⟨⟨⟨Z164,(R Z4126 u60 60),Z164,Z164⟩,Z1222,Z2336,Z3372⟩,⟨Z572,Z1517,(R Z2567 u58 58),Z3666⟩,⟨Z881,Z1729,Z2772,(R Z3941 u76 76)⟩,⟨Z1054,Z2011,(R u122 (R u121 Z2974 121) 122),Z4023⟩⟩,⟨⟨⟨Z290,(R Z4150 u60 60),Z290,Z290⟩,(R Z1310 u58 58),Z2365,Z3452⟩,⟨Z678,Z1541,Z2653,Z3753⟩,⟨Z909,(R Z1814 u67 67),Z2798,Z3961⟩,⟨Z1106,(R u57 Z2074 57),(R (R Z3103 u123 123) u128 128),Z4061⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4166 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u91 Z1421 91),(R u107 Z2409 107),Z3531⟩,⟨Z759,Z1583,Z2684,Z3792⟩,⟨(R u91 Z958 91),(R u101 Z1891 101),Z2847,Z3983⟩,⟨(R u7 Z1135 7),(R u107 (R u75 Z2205 75) 107),Z3257,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z4111 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1200,(R u37 Z2281 37),Z3322⟩,⟨Z459,Z1504,(R u57 Z2490 57),Z3632⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1658 u128 128),Z2753,Z3880⟩,⟨Z1021,(R u101 Z1939 101),(R u57 Z2919 57),Z4008⟩⟩,⟨⟨⟨Z186,Z4130,Z186,Z186⟩,Z1226,Z2342,Z3384⟩,⟨Z609,Z1527,Z2616,Z3701⟩,⟨Z891,Z1749,Z2780,(R Z3948 u76 76)⟩,⟨Z1064,Z2034,(R u122 (R u121 Z2978 121) 122),Z4028⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4154,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1314 u58 58),Z2369,Z3477⟩,⟨Z683,Z1548,Z2660,Z3763⟩,⟨Z916,Z1843,Z2804,Z3968⟩,⟨Z1111,Z2121,(R u57 Z3124 57),Z4066⟩⟩,⟨⟨(R Z410 u11 11),(R u91 Z1427 91),(R Z2432 u79 79),Z3563⟩,⟨Z770,(R u91 Z1590 91),Z2688,Z3828⟩,⟨Z976,(R u101 Z1898 101),Z2856,Z3987⟩,⟨(R u71 Z1163 71),Z2234,(R (R Z3262 u123 123) u128 128),Z4094⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460810 ok2460810)
