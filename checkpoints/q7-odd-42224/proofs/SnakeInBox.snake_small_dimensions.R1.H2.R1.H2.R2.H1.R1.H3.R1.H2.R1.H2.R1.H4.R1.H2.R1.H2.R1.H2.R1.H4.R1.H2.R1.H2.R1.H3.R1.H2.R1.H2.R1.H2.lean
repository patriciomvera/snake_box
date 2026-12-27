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
private def s2456843 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15435874383) (lf 286739) (lf 286739)) (lf 11879702695) (lf 1827015) (lf 925793)) (node (lf 10805715085) (lf 12416622761) (lf 123710025113761) (lf 3342667)) (node (lf 18144022470681) (lf 12953575599) (lf 15906726059) (lf 548888)) (node (lf 11745435815) (lf 8560262142083443753096) (lf 1085498367919587504) (lf 13893009460))) (node (node (node (lf 13221601413) (lf 131956428636256) (lf 13221601413) (lf 13221601413)) (lf 91882494649641645491191824) (lf 123709622493385) (lf 3211529)) (node (lf 46732801122323) (lf 35738222026805) (lf 13134550210374361710628) (lf 3506533)) (node (lf 87650737709102135901454371) (lf 106115288670369) (lf 110016824881924623630434348) (lf 105563585773596)) (node (lf 8560118009301034123428) (lf 6241755205) (lf 2072789) (lf 126456320278586))) (node (node (lf 110512261111941) (lf 132504104607889) (lf 68725718556749) (lf 3522857)) (node (lf 116560313360516) (lf 33538661785629) (lf 62129454243941) (lf 3473785)) (node (lf 29140078338053) (lf 55530236715013) (lf 139104127393965) (lf 105564391079976)) (node (lf 129205167022243) (lf 1712335) (lf 8389501021) (lf 13423370312))) (node (node (lf 112710479093893) (lf 846777897163456660) (lf 121510330736797) (lf 3547567)) (node (lf 51131384602653) (lf 139101174472885) (lf 7047028777) (lf 12080021511)) (node (lf 99517413499013) (lf 12027628456416746422278) (lf 140203773452463) (lf 109962706092076)) (node (lf 130303739125925) (lf 8265082710607389065360) (lf 140203706269886) (lf 17047249022)))) (node (node (node (node (lf 1597603) (lf 16912449615) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 6510288981) (lf 3187075)) (node (lf 11879456905) (lf 94902964506261946789871642) (lf 1013431976714764448) (lf 3391829)) (node (lf 35736342732825) (lf 17114325179) (lf 62129722712165) (lf 1695768)) (node (lf 15503515811) (lf 12175328519692063703106) (lf 1007735) (lf 126455917625396))) (node (node (node (lf 73735) (lf 131956697071716) (lf 73735) (lf 73735)) (lf 106114751783081) (lf 104576584825608357357961242) (lf 3326223)) (node (lf 29138736029701) (lf 33539064504365) (lf 1892455) (lf 3506535)) (node (lf 93469629776035) (lf 869299194305052832) (lf 139104127639781) (lf 10469629980)) (node (lf 8560118009301034107016) (lf 15906513101) (lf 1745077) (lf 12885450816))) (node (node (lf 109962438189188) (lf 3557187619) (lf 139103322218715) (lf 3326257)) (node (lf 10330573028832560971784) (lf 95509714830349899919622172) (lf 7584161895) (lf 3219847)) (node (lf 95119098552483) (lf 97926681079912863791333380) (lf 9298226494919463764140) (lf 13892911144)) (node (lf 1053944579064422562) (lf 1712209) (lf 14020088513050138345532) (lf 14228676692))) (node (node (lf 647185) (lf 12752191654) (lf 8265136760400524181660) (lf 3162439)) (node (lf 88521223397525) (lf 103915996946589) (lf 132506789404873) (lf 15033171975)) (node (lf 6641602578041397330052) (lf 1646665) (lf 9372026984762097385646) (lf 123156845821996)) (node (lf 130304812884109) (lf 48933972369477) (lf 8523849825) (lf 123158724870216)))) (node (node (node (node (lf 2483200005) (lf 123159530176596) (lf 2483200005) (lf 2483200005)) (lf 16040583343) (lf 5973385241) (lf 3326211)) (node (lf 14027202705) (lf 105016045559979) (lf 6913040483) (lf 3539285)) (node (lf 53330676293657) (lf 106115691421881) (lf 68727060930661) (lf 15435874328)) (node (lf 22542605918217) (lf 1925325) (lf 1007715) (lf 105565599039546))) (node (node (node (lf 22541666164741) (lf 138553901154406) (lf 22541666164741) (lf 22541666164741)) (lf 97318390276241) (lf 122060556427418) (lf 3490073)) (node (lf 46731190509573) (lf 68723570860077) (lf 108203214782563847118569510) (lf 3457393)) (node (lf 29140078338083) (lf 581699) (lf 132507057823949) (lf 125354795368476)) (node (lf 58827831877675) (lf 13758931085) (lf 8523800679) (lf 13893107776))) (node (node (lf 24740957888517) (lf 1482805) (lf 139103053766813) (lf 3473717)) (node (lf 32437673631771) (lf 139101174472891) (lf 7584161893) (lf 3441021)) (node (lf 125905692565667) (lf 117111478853765) (lf 110621361578709332567638062) (lf 126455112319016)) (node (lf 59926403915789) (lf 114912724066449) (lf 139104127525053) (lf 15302418532))) (node (node (lf 1433745) (lf 4362543157) (lf 1826911) (lf 3375433)) (node (lf 86322065875085) (lf 9298010295745849426076) (lf 132506789388457) (lf 16912449543)) (node (lf 8412526040113757855876) (lf 99135754527527676485877828) (lf 111225344864161882050265136) (lf 138550008840236)) (node (lf 8707709976289488486540) (lf 12544200349672429731860) (lf 1040449) (lf 138551887888456)))) (node (node (node (node (lf 10000343173) (lf 138552693194836) (lf 10000343173) (lf 10000343173)) (lf 35737416605737) (lf 5973286937) (lf 3482023)) (node (lf 15944596496403) (lf 855787295844155546) (lf 6913024035) (lf 3375461)) (node (lf 123708011454609) (lf 106115691389089) (lf 68726792429645) (lf 92369446043676)) (node (lf 89464347826477860678565896) (lf 1925339) (lf 811059) (lf 13893058618))) (node (node (node (lf 79790579942186610048679940) (lf 139654889193596) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132503030833297) (lf 51133398294557) (lf 3359011)) (node (lf 117108525670533) (lf 68723839311925) (lf 127558852591782) (lf 3252619)) (node (lf 24741763391493) (lf 1630403) (lf 132507057627309) (lf 139648446742556)) (node (lf 102815948431523) (lf 8707854109071898083468) (lf 8389615675) (lf 126456722931776))) (node (node (lf 95118293082253) (lf 11363446580124630417428) (lf 139103322218701) (lf 3391803)) (node (lf 12483526811) (lf 139100906021037) (lf 57731139051561) (lf 3383707)) (node (lf 125905692598437) (lf 8412634141899923931268) (lf 140203907735783) (lf 98967589650476)) (node (lf 103915728511147) (lf 132506252353737) (lf 140203773386943) (lf 16107724912))) (node (node (lf 1187857) (lf 4362543145) (lf 17114587355) (lf 3162443)) (node (lf 8117414157133615939724) (lf 11732696719620923834398) (lf 1080992018976014504) (lf 11543085080)) (node (lf 10846892702916925472774) (lf 8560262142083443769540) (lf 132507192074417) (lf 12080144436)) (node (lf 3288719399) (lf 990910679573102740) (lf 1024065) (lf 15033172047))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436734566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 14899937478) (lf 925761)) (node (lf 11879456909) (lf 12953526441) (lf 123709890961617) (lf 3211601)) (node (lf 35736342749209) (lf 17114341567) (lf 16040943787) (lf 1597464)) (node (lf 127005338443943) (lf 647245) (lf 1085498367919390896) (lf 116560312827956))) (node (node (node (lf 11074183301) (lf 138553498501216) (lf 11074183301) (lf 11074183301)) (lf 97318524526761) (lf 123159866671304) (lf 3178765)) (node (lf 15944596496389) (lf 35738222026797) (lf 13134568226422339960868) (lf 3539301)) (node (lf 11208532131) (lf 7121298999747529801888) (lf 132507057873125) (lf 10469531676)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 2072757) (lf 131953878499386))) (node (node (lf 110512261177481) (lf 7084346957107568115856) (lf 51132995575837) (lf 3457325)) (node (lf 10330428900450345582600) (lf 68723570810925) (lf 7047274597) (lf 3506553)) (node (lf 55528894341157) (lf 55531042086981) (lf 9298240007368016167116) (lf 13087604776)) (node (lf 837765199746654370) (lf 1695943) (lf 8389500989) (lf 647235))) (node (node (lf 112711552966797) (lf 12819308711) (lf 139103053717661) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 106115557073053) (lf 132506789404901) (lf 12885426183)) (node (lf 125906229502117) (lf 12027736546106338197510) (lf 9372026984762366017742) (lf 11543371820)) (node (lf 130304812884139) (lf 6107603027) (lf 140203706269886) (lf 13422420040)))) (node (node (node (node (lf 13020446852) (lf 16913129596) (lf 13020446852) (lf 13020446852)) (lf 16040452267) (lf 53332287332377) (lf 3195139)) (node (lf 14026940553) (lf 94905178124558541550665770) (lf 1013431976714698912) (lf 3424597)) (node (lf 53328528777241) (lf 140200551866543) (lf 68726792478821) (lf 14227767320)) (node (lf 15503581351) (lf 1695949) (lf 974947) (lf 131953475846196))) (node (node (node (lf 319495) (lf 138553766936676) (lf 319495) (lf 319495)) (lf 132503030849705) (lf 14967087323) (lf 3490067)) (node (lf 46730922074117) (lf 33539064504349) (lf 108203214782563847118798918) (lf 3539303)) (node (lf 1351717) (lf 869299194036617376) (lf 130307900350637) (lf 13892812828)) (node (lf 1400875) (lf 14027432077) (lf 138553767657652) (lf 13087801408))) (node (node (lf 109962438246537) (lf 3557187603) (lf 123709890977949) (lf 3375413)) (node (lf 10330573028833030774792) (lf 106115557187765) (lf 62129454243881) (lf 3375485)) (node (lf 99517145063587) (lf 117111747322053) (lf 9298240007367613317292) (lf 116559507521576)) (node (lf 1417261) (lf 101553901350691461298487312) (lf 16980484317) (lf 15033172035))) (node (node (lf 647199) (lf 1515577) (lf 9298167940976811344028) (lf 3211591)) (node (lf 88521223397517) (lf 139100905971869) (lf 132506789404841) (lf 15301640199)) (node (lf 8412526040113757855906) (lf 48933166964805) (lf 9372022478413690945710) (lf 125355869110316)) (node (lf 6936768500368374268044) (lf 46734814781461) (lf 8523849793) (lf 125357748158536)))) (node (node (node (node (lf 4630683653) (lf 125358553464916) (lf 4630683653) (lf 4630683653)) (lf 8781505959783715651750) (lf 6510288969) (lf 3350935)) (node (lf 7674638256168252833928) (lf 105015911211163) (lf 7181475939) (lf 3359067)) (node (lf 106113677893777) (lf 106115691421873) (lf 62129722662989) (lf 16107044888)) (node (lf 89462576903014139050622984) (lf 1794255) (lf 1007699) (lf 13087752250))) (node (node (node (lf 40133852209157) (lf 139653412798566) (lf 40133852209157) (lf 40133852209157)) (lf 132503030833321) (lf 1810525) (lf 3522841)) (node (lf 46732801187861) (lf 68723570860061) (lf 131407143297191) (lf 3482023)) (node (lf 55528357404707) (lf 680003) (lf 132507057823917) (lf 126454307012636)) (node (lf 96218878664867) (lf 15906611405) (lf 974953) (lf 116561118134336))) (node (node (lf 42334217805837) (lf 33538661834773) (lf 123709890928845) (lf 3506485)) (node (lf 32437539397651) (lf 103916399665325) (lf 62129454227497) (lf 3473789)) (node (lf 125906229436579) (lf 125907571875973) (lf 132507192090855) (lf 131952670539816)) (node (lf 90673421238059478307651620) (lf 132506252353741) (lf 139104060407996) (lf 15435874371))) (node (node (lf 1695889) (lf 31339638497305) (lf 15101321435) (lf 3408201)) (node (lf 88521223348365) (lf 1564735) (lf 128108474212521) (lf 17046683655)) (node (lf 1368103) (lf 99135754527523827993837576) (lf 132507192107241) (lf 139649520484396)) (node (lf 8707709974640019669132) (lf 12544182333624451366932) (lf 8523751489) (lf 139651399532616)))) (node (node (node (node (lf 11074084997) (lf 139652204838996) (lf 11074084997) (lf 11074084997)) (lf 26941055115281) (lf 15101272277) (lf 3514795)) (node (lf 29138736029715) (lf 103366643761306) (lf 1876069) (lf 3391845)) (node (lf 105563922071696) (lf 106115557171377) (lf 68726792429613) (lf 94568469331996)) (node (lf 97318121824421) (lf 1053962173398220994) (lf 679987) (lf 116560715481146))) (node (node (lf 79791760605864921497911300) (lf 106114751733905) (lf 53332555767885) (lf 3457315)) (node (lf 98966516703364) (lf 35738221912093) (lf 1071984270166769830) (lf 3375481)) (node (lf 55528357437477) (lf 1613893) (lf 139104127590605) (lf 94569274638376)) (node (lf 129205167038635) (lf 663631) (lf 8523833403) (lf 131954281152576))) (node (node (lf 112710479126669) (lf 11363464594523139899412) (lf 123709890863261) (lf 3244349)) (node (lf 14631010459) (lf 139100906021021) (lf 7584161865) (lf 3408255)) (node (lf 99517145063557) (lf 8412670170696942895236) (lf 132507192058031) (lf 102266124582956)) (node (lf 130304007577771) (lf 123709085524113) (lf 17114710238) (lf 16912449603))) (node (node (lf 3288473609) (lf 4362543129) (lf 1843297) (lf 3195211)) (node (lf 8117414155484147122316) (lf 12953575611) (lf 1925227) (lf 12080021528)) (node (lf 10847144907794593103878) (lf 7969930299079227113608) (lf 132507057856721) (lf 13087703092)) (node (lf 7449485359) (lf 14967054535) (lf 8389533793) (lf 15034081376))))) (node (node (node (node (node (lf 1335429) (lf 16107044943) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 1777753) (lf 794689)) (node (lf 14026940557) (lf 106115288703145) (lf 123709890896033) (lf 3244369)) (node (lf 53328528793625) (lf 140200686117039) (lf 130857723322538) (lf 13422362648)) (node (lf 15503532199) (lf 745551) (lf 1085498367650955440) (lf 123157382692916))) (node (node (node (lf 13221798021) (lf 139653010145376) (lf 13221798021) (lf 13221798021)) (lf 106114751783085) (lf 1794139) (lf 3211535)) (node (lf 29139004497941) (lf 35738222026781) (lf 15906676933) (lf 3359079)) (node (lf 11476967587) (lf 869299194305118384) (lf 139104396091627) (lf 13087506460)) (node (lf 8560118005452542083208) (lf 14027432133) (lf 1876181) (lf 138550948364346))) (node (node (lf 92368641532036) (lf 8855234388183685070992) (lf 68725718556701) (lf 3522861)) (node (lf 10330573015638421438472) (lf 68723570810909) (lf 57731273498697) (lf 3539321)) (node (lf 55528357404677) (lf 55531042021381) (lf 9298240007368016167084) (lf 109962437656616)) (node (lf 1053937981860438178) (lf 1827023) (lf 8389369917) (lf 1597519))) (node (node (lf 918820095555379332) (lf 1564857) (lf 139103053652125) (lf 3227973)) (node (lf 85837127663780156267462668) (lf 139101174472877) (lf 128108608659657) (lf 647175)) (node (lf 125905692565637) (lf 15503794375) (lf 8855513644349823500462) (lf 13892943916)) (node (lf 130304007577765) (lf 5704933395) (lf 1040509) (lf 13893173320)))) (node (node (node (node (lf 1089541) (lf 17046683727) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 5973385289) (lf 3227907)) (node (lf 11879587985) (lf 94905178124558541550665754) (lf 1013431976446263456) (lf 3473749)) (node (lf 35736342700049) (lf 17114325167) (lf 59930565189677) (lf 15033171992)) (node (lf 1035923583082487970) (lf 1679555) (lf 974931) (lf 138550545711156))) (node (node (node (lf 581639) (lf 139653278580836) (lf 581639) (lf 581639)) (lf 132504104607919) (lf 14832853147) (lf 3408153)) (node (lf 46732801155093) (lf 68723570860085) (lf 108203214782563847118798886) (lf 3309933)) (node (lf 24741763391523) (lf 869298094524989600) (lf 139104127639725) (lf 116558702215196)) (node (lf 32438747504683) (lf 14832738501) (lf 1040503) (lf 109964048269376))) (node (node (lf 1155085) (lf 3959840803) (lf 139103053766869) (lf 3391797)) (node (lf 84628054252200188107194376) (lf 106115557187757) (lf 7047274569) (lf 3391869)) (node (lf 125905424130211) (lf 125907840344261) (lf 1957999) (lf 123156577386536)) (node (lf 59926403964965) (lf 123709085556937) (lf 16980484285) (lf 15033983072))) (node (node (lf 647215) (lf 35737953542185) (lf 9298154428528259072156) (lf 3227975)) (node (lf 103914654638235) (lf 139100905906333) (lf 128108608430249) (lf 15435874311)) (node (lf 8412526037914533249156) (lf 44535120437257) (lf 1974385) (lf 126455380754476)) (node (lf 8707709976289488486564) (lf 51132995510293) (lf 1040497) (lf 126457259802696)))) (node (node (node (node (lf 4630814725) (lf 126458065109076) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 53332287234073) (lf 3416479)) (node (lf 10109185075051814354963) (lf 104466222637226) (lf 6778806307) (lf 3318163)) (node (lf 123705863938193) (lf 106115691421857) (lf 62129722662957) (lf 16912449560)) (node (lf 89464347826477860678582308) (lf 1925327) (lf 1007667) (lf 109963645616186))) (node (node (node (lf 22541666230281) (lf 138554572243056) (lf 22541666230281) (lf 22541666230281)) (lf 106114751766673) (lf 53332555817045) (lf 3490077)) (node (lf 46732801122309) (lf 35738221977645) (lf 130857454854342) (lf 3359091)) (node (lf 55528894275619) (lf 811075) (lf 139104396091597) (lf 131951865233436)) (node (lf 102816082665643) (lf 14832738445) (lf 974937) (lf 123158187999296))) (node (node (lf 9887797121270329483268) (lf 11363464596172608782372) (lf 139103322218709) (lf 3522869)) (node (lf 50031738724379) (lf 139100906021045) (lf 7047258185) (lf 3539325)) (node (lf 99517413531813) (lf 8412670172896167502018) (lf 140203907735787) (lf 138549740404776)) (node (lf 90673421238059478307602444) (lf 123709085556881) (lf 2089087) (lf 15436636262))) (node (node (lf 1695919) (lf 3825639465) (lf 140202833862875) (lf 3457353)) (node (lf 121508719730829) (lf 69823216705583) (lf 132506789159081) (lf 10469212184)) (node (lf 56627600613411) (lf 99135754527527676485877768) (lf 132507192107217) (lf 102266661453876)) (node (lf 8707709976289488437388) (lf 12544200348022960848916) (lf 1024113) (lf 14227767375)))) (node (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 62125695672361) (lf 14564368585) (lf 3522821)) (node (lf 46730922074131) (lf 104466155389082) (lf 13134568226422340206660) (lf 3424613)) (node (lf 123156108116112) (lf 106115557171361) (lf 59930162339885) (lf 98966515908636)) (node (lf 128105521160329) (lf 1679437) (lf 13651140118577370775602) (lf 123157785346106))) (node (node (lf 92918464454789) (lf 132504104607913) (lf 68725987057749) (lf 3211559)) (node (lf 116558702747780) (lf 68723839311917) (lf 130857387475110) (lf 3408249)) (node (lf 55528894308389) (lf 46734412161093) (lf 139104127590573) (lf 98967321215016)) (node (lf 102816082649251) (lf 647239) (lf 8255135803) (lf 138551351017536))) (node (node (lf 112711552868493) (lf 11363464596172608667668) (lf 139103322218653) (lf 3162431)) (node (lf 14631256219) (lf 106115557138605) (lf 7584161833) (lf 196615)) (node (lf 125906229469349) (lf 8412670172895966150788) (lf 140203907735727) (lf 105564659515436)) (node (lf 103915460059301) (lf 132505178546321) (lf 17114710206) (lf 16913031292))) (node (node (lf 3288604689) (lf 3825541145) (lf 123710025212113) (lf 3244363)) (node (lf 8117414157133615890572) (lf 106115691405487) (lf 7449960491) (lf 12482723864)) (node (lf 11342766243) (lf 8560226109437932765320) (lf 132507057660081) (lf 109963242962996)) (node (lf 7449468967) (lf 1827033) (lf 8389533761) (lf 15301640271))))) (node (node (node (node (node (lf 1597573) (lf 16107823216) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 53332287332425) (lf 3162371)) (node (lf 10805715081) (lf 1531963) (lf 1013431976714764496) (lf 3375445)) (node (lf 18143888220177) (lf 12819325103) (lf 1941613) (lf 647192)) (node (lf 11745419427) (lf 876623) (lf 1085497268139327664) (lf 125356405981236))) (node (node (node (lf 7231862348606289805445) (lf 126459138850916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030849709) (lf 6376104027) (lf 3244303)) (node (lf 46731190542357) (lf 68723839311931) (lf 1062977070777794724) (lf 3408231)) (node (lf 11476983971) (lf 869299194305118368) (lf 132507057873069) (lf 109961632350236)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 1876149) (lf 139650460008506))) (node (node (lf 109960827576452) (lf 3959857203) (lf 123709890978005) (lf 3244337)) (node (lf 10330573028833030774804) (lf 68723570745373) (lf 57731273498665) (lf 3187075)) (node (lf 55528894275589) (lf 97926090784102505085681668) (lf 8855504637150434525356) (lf 11274936360)) (node (lf 1053944579064430763) (lf 1958095) (lf 68726792364093) (lf 14227767363))) (node (node (lf 918828892453732493) (lf 1564839) (lf 9298167940976811344076) (lf 3342661)) (node (lf 85837127663781805736230924) (lf 139101174472861) (lf 128108608659625) (lf 14227767303)) (node (lf 125906229436549) (lf 1035941177416278210) (lf 9372026984762365821102) (lf 116559775957036)) (node (lf 130304812884133) (lf 1744981) (lf 8523849841) (lf 116561655005256)))) (node (node (node (node (lf 4630585349) (lf 17047347326) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 48933972287513) (lf 3252619)) (node (lf 14027071633) (lf 94905178124558541550600218) (lf 1013430876934635680) (lf 3490133)) (node (lf 53328528744465) (lf 1581121) (lf 68726792478765) (lf 15301640216)) (node (lf 1384489) (lf 1794253) (lf 974899) (lf 139650057355316))) (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 14967070875) (lf 3473689)) (node (lf 29139004465157) (lf 33539064438813) (lf 108203214755541699262988326) (lf 3162479)) (node (lf 55528088969251) (lf 565315) (lf 139104396091621) (lf 123155772080156)) (node (lf 32438613270563) (lf 15906480325) (lf 974951) (lf 12885549120))) (node (node (lf 24740957921293) (lf 3959840787) (lf 121510733455517) (lf 3424565)) (node (lf 1269787) (lf 106115557187741) (lf 7047274537) (lf 3416479)) (node (lf 99517413499043) (lf 112713432342661) (lf 69826572574823) (lf 125355600674856)) (node (lf 59927477723173) (lf 132505178579145) (lf 16980353213) (lf 15301640259))) (node (node (lf 9961593105864873607174) (lf 35737953542169) (lf 9298167940976408625308) (lf 3342663)) (node (lf 121506840682651) (lf 7084401006900703232156) (lf 132506789388489) (lf 16107044871)) (node (lf 8412526040113556504708) (lf 57729259970569) (lf 62129856946225) (lf 131952938975276)) (node (lf 8707655931444491223180) (lf 12544200349672429731908) (lf 1040481) (lf 131954818023496)))) (node (node (node (node (lf 78582687194285503361908741) (lf 131955623329876) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26941189365801) (lf 6510288921) (lf 3449251)) (node (lf 1220629) (lf 104466222637210) (lf 7181492323) (lf 3514795)) (node (lf 123708011454621) (lf 106115691389105) (lf 68727060930605) (lf 17046683672)) (node (lf 89464347826474012186542088) (lf 1794243) (lf 811091) (lf 12482895930))) (node (node (node (lf 40134926082057) (lf 139654083887216) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607917) (lf 68725718605909) (lf 3522845)) (node (lf 99516339626117) (lf 35738221977629) (lf 130857454854310) (lf 3391859)) (node (lf 29140078370853) (lf 1614019) (lf 139104396091565) (lf 138548935098396)) (node (lf 129204361732267) (lf 15906480269) (lf 1693418338057388088) (lf 125357211287616))) (node (node (lf 95117487743109) (lf 11363464596172608782356) (lf 123709890928797) (lf 3359035)) (node (lf 120409073885339) (lf 103916399599773) (lf 7047258153) (lf 3359103)) (node (lf 95119098552453) (lf 7822338331541218279556) (lf 132507192090799) (lf 139649252048936)) (node (lf 97318390292645) (lf 132505178579089) (lf 115457101795695841518534718) (lf 16107044931))) (node (node (lf 13825851536) (lf 3825639449) (lf 17114603743) (lf 3490121)) (node (lf 6936696433977169445004) (lf 69823216705567) (lf 1049465172316979368) (lf 11274616856)) (node (lf 56628003282983) (lf 99135754527527676485861384) (lf 132507192107185) (lf 105565196386356)) (node (lf 1433647) (lf 12544200349672429617172) (lf 1024097) (lf 14228774996)))) (node (node (node (node (lf 10000375941) (lf 126458870415456) (lf 10000375941) (lf 10000375941)) (lf 62126769446953) (lf 15101272265) (lf 3547567)) (node (lf 46731190509587) (lf 1548349) (lf 13134568226422340206628) (lf 3457381)) (node (lf 1335331) (lf 106115557105825) (lf 68726792233005) (lf 102265050841116)) (node (lf 6789194545579406164104) (lf 7315529805) (lf 2072805) (lf 125356808634426))) (node (node (lf 110510650499205) (lf 132503030800529) (lf 53332555767837) (lf 3457321)) (node (lf 116560313417877) (lf 68723839311901) (lf 1908841) (lf 3449251)) (node (lf 55528088969221) (lf 55531042054213) (lf 130307497500845) (lf 102265856147496)) (node (lf 129205167055019) (lf 909391) (lf 2072701) (lf 139650862661696))) (node (node (lf 95118293049477) (lf 12685058213) (lf 139103053717709) (lf 3350935)) (node (lf 1286173) (lf 106115557138589) (lf 62129453998121) (lf 10469212167)) (node (lf 125905424130181) (lf 1630279) (lf 140203773485287) (lf 13087637548)) (node (lf 95119232770189) (lf 132506252353681) (lf 17114579134) (lf 17046683715))) (node (node (lf 9731940489) (lf 12953526453) (lf 123710025212065) (lf 3293515)) (node (lf 1318945) (lf 140200686117051) (lf 16040960235) (lf 12885426200)) (node (lf 127004935774371) (lf 8560262142083443769480) (lf 1085498367919587536) (lf 12080242740)) (node (lf 11879702699) (lf 1777863) (lf 8389402689) (lf 15302516836))))))
set_option maxRecDepth 524288 in
private def p2456843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25c630c863e92df1814412496d8a8224c24b5c6050f7d25a61408967830a09a234dc0a7129d185634d86150d7a16dc2c5858d094222f41f949658cfa0e224b1c4330ba51a6e344869b12ad20fe3f0883e92c3124424e495f815a102c08880c692bb02cc4adc43f12a925662488515093d255e250859707e52556203895092a7042c0634951867e0fda4a7c10b12952536207894b806e03324a4c2e50ba5251e2d78832928b0bb42e94943847e01da4a0c0ad07e524fe45f88f8927b16bc206893b899a16da02dc05b01f124e63018836926f0f3c11e8586926b13d42c3434f869e007c1dc493382fa09a209cc139033124c603181f4925f081c09381c8925724ac064492d818e24ae36186318d2e18c2494c5f91071185e32786510c2e1864368869f124f17242c8849e92470aa4491492585b206ec0f94923848e21fa490c36509ca12e248fc4e703412476424825491ff02b412e417185f60a5a0b5c16b000a05c242bc08d00ed214642888ff0e5e215c39384db0e6a133439984d50e62246c39c85e50b3e1cda48dc559122311dc2ed485791fe1cbc20f8856920b1564466c8fb0b09215e42888cd10ae1cd426483650e65215e42888ff0e5e12fc395872507b2241448887210bf217c439b8739122e215c243848f08ea19e41cd85350afd245e2aa891892231cac47d4905897e1cac39285850b0e13fc48d873309861cc4298852f07361cdc23985e50bf2123439c87210232232a466c85111fe1cbc25f872b122e244439984c9099e130c39a87190e620f641bf8043120a233411e85870a5e1cdc2f288cb0e71233639587250e4223342fc88570e6d24162bf85850a5e08f44824911922e214447f872f097e1cac392891107b20de41bf801d123615fc2c283af073624744898738923b02242f88721047a011248dc72b0e4a156c2ac87390bca17c439b872110ae21dc247491190a212fc39a84dd12221c6248bc85111fe1cbc25f891b07b21cd426489170e65246e42884bf12361ccc26484cf09861cd438c87310a46161c2bf823d0aaa236e46d87209237214425f8917922e12d248cc5250afd245e2a9855f0e6a17b439c491588e6100a489c4750bb508ae115807691ff244c47f87349227214425f84dd0992136c38c87330e4e0d94488c185097123fe47f86050e4123fe47f890f8bee1cda47fc85111fe24362f7873891ff12fc39588ff0ab2157439984cf0986133438c87310e4e08f429788fd0b0d23fe2ee84bf0e560c1403b88fb0b02161429783dd0e621354393485190a216b42d787390e6623fc39786050c021c84485c73512130c0c46448ff90a216bc39985ad0e7223fc23b8735120f15642ed49058e6e17e439048518b6e214439c85e50e6e1bd420889038b421cb2480c4110de9214642885b691f70904116807690a3214447d872e91fb0f7403b4851880a1cac23b88510e6a180c2fa87210e6e176c2ef821100ee0464246848907b6115447e4851880a1cac39288510e4217e439b85db0aba155442b848707be01da428c4050e56176c2ae885100ed23fe2f6873908ee180c440872091fb1cb420687268cf3023410280768c13182433c838891f7105c37a48f9848e0a8412a48f78922127a2b3c4ff0ace0844105829491eb02b420788f384ae23c62cd83f291df16ec14548ed80b22392475c4a110bb217412a48e98aba08ac2c248e78da21a2e35f868a91cb01dc31ac1b50c6919ee33d83888c6b0c1c14a461b8c3618d2471c2a30f49238623b85de91bf06e414d48dd85fa01da46dc5f10e71236630286031041235e15a82a10eb52356182807691a71ad41f948d1846605640d448cf846614dc2c348cd8236123a465c55d00ed23262ac85dc918f186436046d38d661b4a462c88704b1230e24884c30941230618185dc917f217425048bd8d3e1acc34648bb840601da45cc2290302069a45bc6190ca122d61e083c306fd18de30f86368c871acc321484b90961a6a459c22900ed22c6367869a9147102445188a4915f0bfc14b48ad858e0abc3d248ab8a6608dc454c3d90b0d229e1b284b8914b10fc20483f69147226c2db48a1845e0554142819e913f227c11782330f75227e3ae823d0edd227635e85b69137216435e47c98f92002a34ec6bf0d3922663c9800a912f08f42c048958f0e13bc3c548938b4616a440c4891847a1612447c06f07121894364867a8daf1b6436b488d89ce12da445c533047207d404285869113116c225839a910f187c32a48858192220e32686cf0c59220618185de8d6b21c432946298d6a1672309c66f00de184c314487f826e095243ec2c310f7050c12a4879822601da43bc11900ed21d6225848a90e719542db861f0d8921c630d868e90df091c12b486d83ea07c409281c88d9b1b3c366486b87be122a434c2850649219e34c86a58db21a92432c4f1047e06a4045858690c7039c071805101a60344430c00300de182c36486248c1f091c18487948c1b000c307860c90bf127c42ec65110b71acc34f48598d9e1a2242bc44908b20e6a42ac34310a7000c1c4860d0d7219f2428c3df02321232427c6170c9d21361ef823f0b09212e36786bc90931af4423c6cf0c99211616b829303e1210e08a807690830b8c08b8328907f052c0ad800a907b13ac0c281a6907720ec41384c9105120ee26884c3105d) (q (ReplayFast.packedGroup 6 0x2b413b83df0a1e21bc326864f0d9e1afc35e86d10b6e12fc4c849e793d61d5c3d387390fe609d4059840d09c22796437850f10e5274e2fa8792935315742c148418d9621042df83e708d6179447087be9083282c365872101660b1442087910dfe16e41238433082209dc28785e504ae17d43df864d0c9e26a43dd86cf0d7e1eb435e86d1127a16dc2e487b9097e141c4ef484186122802365c9d313ce1b2c11b8225046a279403b46cb8d9621024f2c5f5100d1b2e17181170d9609ac19646cb8bea0c0c36587938bca20da365c793055a16e408b82e3141a0c0c17984330d9617242f28507101e0bec17189e5141e26d2365c2ad0b72091c36586d50db2198432b8655051621bc12a81ab015a04ac4ff853303d91e4e17d82e301be1e643d18793136a149c507c05907be160c28181f0941b0a0c19649e78f62279c2fa82270f75282e1018a0b0472280a505c7b100ed279e4f38a0294130b5c503c1bb0529279e4f389d30f621eac44485e50f7e28162aa85dc93cf274c4f38a038bea1eea4f3c7b10f5622244f38a018bca1efa4f3c9e71195270e13b89c293ff1bdc09e870e93f303bc19449d38bea27c42df83e713a61b4c4f882e30bee17944fc8303104927e62df83e713a60ca408989f700ee27e44fec55d0bb927ee1d383b30b0527e62fb882093ef17dc41249f5827a20a24f9c223046201da113c239044e01da4f8c5f70f6927be29984a693db13542db49cd859e23ec4e649eb858a0ab438f49e981b60a5a4f3c3df1389279617188890fc22354182805910d9278e17f85e093c30fac1f749df8ab216024eec53302b2129a0cec19d06f5276e1c5839308d9276620484110e19275e09e876a93ab10b414b49d387160e4c23349b1936226f24e8c0ad0de90d7619b835c939f0b344e6c2ff06511e4e3c988890e3d272e27489c98ab216124e3c0df08d927162aa85270b05219620f8864938311fc08c887711aa15742f048ab89ae04f448e446f846e14cc27785870d1e22ac1ee846f1049147e1b2840287d7165c1f584a08907120c28f89c0938709d437b49c18bca1c5a4dfc18104d126f62c28587076613fc1cd49bb8bea1c4a4dcc40d0e09251e2d68946936f0eb41d38378936b0c0403b486588ee12341ed88649357050c09b874e920b156448283df08fa26aa4d7c9af09c213343a849b3897e1bdc38484e1099e1c1438883d9120926c619b833906f126be3a284cf0fd926ae46a85e08a3f147c24186ff134f0c0c470494381661bd2483c23b1165232e186807690cb23542ef468f878e0f042c2451f8bee147a33ec2cf052d199611d80768a2f146c28b88288a3f120c386446f80ee15742c0858309de0e9c1f0446b88de0e3c2354483882202b413b8943090610cc161850f0bee17d4410851f04ae097443785950b3604ac0a181370f3a239c40e874d05f6141c11e8283064a219419582cf0239147e21985e5104a1fec1f385bf0c9a193c32986cf0d7e1a5c35e86d10d1e16dc1f884bf0b261724283851f0cca177c2ed83050ab201dc40f83dd127a1fa2332c4bf0b0e15fc11e85590e9a133c40f451f88f2119c47d83a70b0d143e2c7858d132d120e13b80ad08220b0c21988cb0c9a193c32986cf0d7e1a5c31686bd0da21a3c1fb83f10b1a164c1f185b70b9217d42f284bf0a0e146c28f850f0906203c41b866508fa26ba332c411086602b432986970d1e0fc413b864d0d9e1af42c685b707ee18b433289a70fe519961ec8906890709dc0568411065e11dc2418805071219f435c866513560d2400780c8935709dc0568411134f0dbc064490784ee193436786bd082202b432986970d1e0fc42c685b7097e269a241c4bf13560f041ec848308060ce44838366935f23ec2c348cb858610cc12b825d10de163c2ca859b026e239c1f885070a2e1a2436786bd0b6e179425f88cb0f4620dc4d6c2fb11c1232e4d583c107be121423e88cb0f4e1d5c46e8283047a0caa465c8cb0bb526ae2c3857f048208b41e38076928710cc1618411015a09dc2fb87b10f6a26ac12b825d10de16542cd8143026e1e4447387b70e82141c28b87bb09e217943df83090bbe177423e855d1286161a4d5c433082202b413b85f70f6a193432986cf0d2e1af434783f10b1a16dc2fa85e50f761efc4d487ad099a246c3dc49a9882210cc05686530d2e1a3c1f882770bee1ed42c685e50f7e11dc2fa87bb0c9a1b3c35e85b7097e0f644d3c41f091a03fc056864d0ca61b3c34b862d0d1e260c1fb802f06760e024d2c5030389268e0a4817f037204a24d0c1830ab612da4cfc23f133b010c0d346078d8e181c001499b8ab212d24c8c5b90b9217d42838990933308bc192499784ae1ad41f84995850a09824c9c2b90f7d1a0634083889323161c41b498f84ae220c061498d827a134c0cc498b819a220c12b4989848e0a8412b46338a0e146c3194987814a03324c2c2df04c1260e13b80ad019926062ca85990b921a7c24f4497892e1264429497f8b260fc2437c2ad10dd25f6137825c92c30cfc4b0497b84b222de2cd83f08c7f22dc31f48e78b92239c1f84979827a20b2369c235044a01da34fc6d30d3d253e20a894e8c6707d43b9461f8c3e18ca312c62500dd186631f86190c5e032a4bbc491095525d613a85b6923b24742db48c7918e18fa4b9c41f091d) (ReplayFast.packedGroup 6 0x107c2444a6b84fe23ec1964139806204e2534c30304fe0c9a086c10d00dd299e23b886b11961782532c031027e0662531c11f0d65298613f830304d1297e4058009000e1aca0eac7f703a9294e52b8a528437086c0cc4a5d87a6122a52dc035020e033252cc5370a82295252bc52f0a7629564038009000e002a529c8290ffe14d400480070cfd10a629b842894a305cc2564a4f87b2122a526c76f0a5e1daa525c247127d29263ac85410a5a1a5a523c3030651087e10e821f0eb91b2e283853d0f3e04f43654a45825e127a521c037032d290617082eb0e4128fe02f867a947b187c06344298a7a20a21d0c3f107420fca0bdc63d02f5109e1f180d50872109c2144a3b842a0652213c3e3084e0fc24c4c0ad131128e6126812f092a0fac2414a3787e60d143054a338e9228ca51ac51312c928ce00380090ced06c617281b092e70f644b94a3191f60ca2511c10b144528be06080fc8fc30f8c21a83f08c8711e42ed405b81ba016a311c19502e612da0eac0070fc1025625086a30d42221c43882590b362502029c13704e623fc32886430ca607540e9805300a20252304c6090c4506c6369832c812b02b412381af0362259430683e501a602524acc7b112b128b625e8802942b103c50a4693800e1a4a4ebc13713ad28ae01480c88c7f18fc0cc4a298d6a285a513c93f144b194c511c631018d287624884c7093d1a6e053843f143a1a6a1b9c373094228864588672943f1a8c2504a1d8c5a21644aa4a1b8a6a218234bc7810d2d286609d849e82230444084872e942f102c053843f07e1285626c833f12ad2186003886094270b94508c5370ba5283e28385d289bf00dc26f8198941b06bc24c8120809f086c02781d491331d943b78535000e2262505c3e507e11a5e00480070d2d256600480070d5d24fe056825691cb18743174899801219d2430c00911311a4e00486928fc300243e447dd835a21823ecc13b12b11f5609d81988fa3157c25a47cd903a135c3a647c585ae01640f547c187be161a3d5c7e508261fea3bdc717082e20923afc71708321fca3a1c7250e1a10643f44725882e104c382470381ae19f236cc24904961832367c30905291b2601e80928d8f1c6409e873080cb0084032416d83e207ac29385330012001c0b646b984e224fa1cdc2d711c90d9e1e1836686c70ef41b14361877a0d821b1c33106c50d861988360801300241cd4007800e0e6a005c7d900151ade3e6800a8d671f7400546b18e06002a357c7ab00151a5e3bd800a8d2b1f5400546938e4a002a33fc7d1001519ee3f0800a8cef1d0c00546758ebe002a336c7c10015197e3e2800a872f0e5c00543398672002a1c6c38d00150cde19b800a8007197c00146498cbe19221c4c695071119a635c866c8cc31b2433d460b8d92182a32ec6c70d5d1966363865c8c8b1b1c33440178cc2005a320c6610c8118ee33086448b3b1b3c2ce46398d9e196204ac697012918ae34b86768c231acc30846278d661ac230ec6b30ce910a636c842882431b64090459d8d6e1672214c69308510e2633f8388824318e409046118c76048204ac62b012901be313806e802f187400b40038c22000a431c2af10c526c634789b0892f0cd424b469b880e1a6a476c2d711d9159e1e38566930710444c1467d85f619f24cfc4f5133d2496296892491ef130c47b48d189e2234245cc283117105ee015817a82f300ac0bc4551877e15421a4c32f06910d1e1978346807700a401d4039805200e21b1c02d06c50d86016836087970eec1e549a189d626822f1c3090bc519e61e3867894030f1442b4357866e0d5a1f0c3c107c115961e3856486ab0cdc1aa4359866e0d621adc33706b5158e1e385628ad30f1c2b4456b878e15aa1b3c33906cd269610589a493cf124425649e584ee1bd24edc303065526f623b848893670d9425a4991885e0372305c60b0005241601e819e9177135c26e88289157153425648898d82216c25146578db2195a046c08d117521062cc849e8d97127c2cc82588c9f13842db462988ee0f6420f848689071b64314446f83720a52236c29303d511ae241846f0df2120c237875d08da1b2c38d80b3058a16fc1f3846b0eca10cc20882770a1e179432a85b70bea1dcc25f876f113e241439d84cf0ed911b6365871b01660b143b2875f08660f9c2df86f90c9e104413b850f0bca19542db87730bea12fc3b7868908da0e9c4de46cb8d961d943af85e50bee1dcc2fa87690ede281444446cb860619362f2877288df0f9c2df86cb13b6210436985bf07ce11ac219864f0bca26444f5846f08fe177c326486584d2060443b464d81fe1c5c20880ad04ee1934367862d018d11be2df83e70c9e26444f585f513b611ac219832b04d60a0c237868908da0e9c4d988ab0e261d4c056850f0caa16dc27088650fdd22ae2df83e708da0e9c1c689db08d610cc4de84bf115526ce2028477091922ae4f588ab015a143c32a85b68d1310ac2ef464d8c9a1a2232ac6c50d7a198436786550d131a2445bc8b704ad22ae4f586f50dfa26cc05989e488df27ac2f285bf07ce11ac23d84330e2e274c3d3875713ce1044056824708de143c455882c9323276c23582cd0652275443b846d036a1afe1d983b503e1193e2df83e713b611ac21982fb13d60bec18185e513a61c5c3d389b50822))) (q (q (ReplayFast.packedGroup 6 0x16042c283a9011e0f8258fcb050b092c7643384aa96370cb4192830510f12c660a5815b0d652c5e18488e08d171724368868b0d3a2a5a58ac181061a09a2589c1a10036069a158c2b10f1a0aa43b842b1855a0ac43ac466585f609a40c0866516192c46020815f03512c3e1d78586961b0b3c43c832296170bec1924b09860609a4195818110f127f618289fc89831244260849e960f0f1c1e285da960b13fc2b54b0387160f041e1835d06f12c0602181a886bb00741ae4aff951a1c34408874d15a320740d2c40f09b22b42044c1a10112069257ec0db05352bee05980a50e151cae0af814d067212e2349c72b0d252bd630085ed10492b963d382b30e71286e104820d02512596157828c91e7001c05d48cd86060c92432c13d0496026c12c479587e6165c24e46cb8b1e166450d85b68d1321943ce8ae511e61e443658b010f4a21943ce86010f462bec11e89650f4216bc261879509ea16dc57a879b016610fc581865502860a7c466875b0a6e1a2257acb0115f91e564b287a1098616bc432879d16021e943ca8af50d7a21644ae8afe95eb2bec2db496591e61e44432879d0c022bd43d14493892625922a7c54f09592c0643285f70f3921964328afb84ee1bf2432c6fd11e61e445828afb10ca2c1c58085b6960f23cc3c886cb160a1e6425f84d5098613443ca87a10f4608f44548ae90a6a14942ad886110ee25ce224897290cb2194582cadf0f49219636288870d9623cc3c8879910ca12fc26a84c309a21e543d087a307b208f44678ae911521d6c2a9855b0a6a0b040a1886110ee0974224848f016610843cd48658dfa2c0447987910d961e640528b0302861d6c117828310ca06c4180887696071af445888590d8a221c12e8259053e16842cc859b0f36127c1f88af38a0e258a365c8f30f221cfc26b8275027a1bf40528adf0f4a2bcc3ce8afb160616dc36286bd110e2164458825d04b20a7c16085a10b361d6c3cd86cb12c60fc2581c6fd15be1e94580c41115ff16843cd4afb8b5a269c3d34af395be1e9420b86010f462bcc2db85af15ea1e82579c0a50d8a1af4443885904b216842cd8a170f352b9e0ca88c70b6d2ae62aa88c0956f232447d8ae68c0f181c33183469437212c24f49178ac20c142ee48f384e20adc4798aff0f3602cc48b87a1098618143ce85f90c061e943d18a1b156e1cfa50dc3d9098609c427a88cf0eb6050c50d491795fe1e6c05982b704e2245c39f84d7156f04f450dc25d108e1af455b84110df9245e47984ed0c0a1e742fc86030be21e943d183d9122d23ce479879509aa0adc1388a1b156e1b144438ab904b92ade5798ab694372bec3ca48f38f2a286c479879b15ff17e457ec5a10f492bee20c86fc91e70adc138893d01660cfc20686c50d7a221c42c88f29437050c3ad813d0e7e1e842fc86030be21e943d187a709d614dc11989de922f1e643d38559122e176c2bf847514352be612a859909412bce2db85af15e61e8257bc1350c192bd62f789090f4d2bce2f886050f4e246c3ce4af183ea07ac29381c895df154c4d94aed847a0a140d04aeb8aa612da574c3d90b0923f647e89ca95cf272c1ee88d48d13174c3448586919b1e645738ae90f4a17e42f287910f4e15544664ae9853e245c29287a70ba6161c2f885ef0b461e443ce8775046e11743ad82c10e3d2b9e3cc83d907ba1e742f786050f4e1e4446a8a048d131e641e783d907ba21843ce85ef0f4e2354344467986060c9c33c83249337138c4cd4ae5882e1bf2240c8770aba160c24085e095c723dc570c84b0b6d2b7e2f287a70bf21e442fb89a70f392b7623b85e095b708cc2c04ad9822e0cb2317c85b0c5d2b5e285812f10a52b5604e80ab0c15288624e8a2106e12b4e4208254958f044c4da8ac695a30cfc04a4a518a9a2942567c15700be07d40f58acd8a020722549ca9306ed2b2e26085b10a9e25da564c57f0cf2161a563c6d306492b161d6835c958704dc0cc4a358eea04f43cf467186e212ac35286708a13142451a48d3894200bc46942058b0e15fc102856a958302944a74a1d827a287255fc0030ccd2af601b80ca91672af44da88b306492af6089823b0659137e10e84de917b127445e83ee812b02b404a4abb8d8a187c4a74ab9814a1bf255bc6030f452ad614e8295059e036a559c58d07ca12bc558c60b0cd60d82557c3cf07712aae1038aaa955b051c12c4aab824e0712115c23f04552196432832a91eb211c42c88f491a70cec1bd409584e604f404a85990b2e234c12c4095827a0252309c4ad095605dc30983609553114c1e9848e954f00c405180cc954b02941558256951314345444aa385c60cb2550c54d09552a7e11b82e306512a7611b82dd06592a6e28d8a189533058c4f74a97893a165c1f74a8585ba2a1254ac76905c61cba0b3c71d05c61d620a9c16702a52a4e30e868c9523034408080e2951f20944b987f2951b0d943f44a8b87ca0fca544c49314312a1e2ab8582950b0c9c196823511a9167612684950b39093e12783e50b392a0e249849c950315542ed496592ca12543064a7f8dbe1c8c4474a6d88ee29b253ec189096d29ee4588859068a04fc4ab4a79854e0ab43bb4a7787c60fba53ac4190fcd29ce16f82dd0e35054e0a9867494e30ccc19783ee948b12545224a6f8ffa1f3c375888e94db) (ReplayFast.packedGroup 6 0x1af444388590b9a202c2f3869300ea10cc22a87f7014e168c3c0813712f501d61e083c50ba60c7c2454073872628b40398127100e1ffc03a87b10d1e1d9409d81da8d1f01d43d888070726295c2fc8b2e83b71ffc1ca838b039615240ed86050ff5076e13c85070e12080c25f81db0fee104459c81c7100613a43f242038b5a080a0edc3c1078a115420d848680eb1ffc4038073097e049c2838393072a1a3c44c813b00ea203c2d681db100613a43f288ed038e16843fb41db80ea203c47685ad07820f1459c85ef080a1fec24384550f89071e206833f111216da03ac3c5078e071a039c127100e28bc03987ff09ae141c1ca83c107160f1c2c28215046e1d942a4813b03b6200c2d788f70d4622c432086bd11da16dc0cc840500ea00bc45a87aa83b70f0c1e384b480eb0f041e2840503b611542434073824e063c403839300ea01cc1e083c70f6217e42c2880b14ae090a517c393145b2934347c68f101517361e283c70bca17323ccc8b112c1049e40381270726295c597868f878a0f1c2fc85e50f62173640781c786061782093c7490eca049c2838807072a0f041c583c713c61ec411e868f0b0a1ffc2a484eb1006071c3cc85a30f02050c12382a90b9a23da42ec4f102ba2bb2367cb4b0ca11736351888710ba09520e3c5cd038e1ec40f1c2fb0529071e2f886cf101d049e1c98075072a049c52b81c7078a0f1c0f182d105221ec42f085f1101d278e2f8820283c7278c3d883c5078e17c40f149e387260f041e283c713c6203c2f787fb0bce036c0b8485d84ee1c223e2c7f708221c22347c4f1047a1a3a0f1c5e3101d049e4058807024e0f141e385e30bca203a0edc7f7080a103457787e4824f202c0d583c300ea0e541e387990392071c0028125024e076c0f185f90f6228b440585330f8a21743c048ed84fa1c2242ec27f04c216a42fb87fb065a045c05e47c590161ffc2838247055a21742f9874905061f1246fc433090d217640582ad048e1ffc2dc850704d61f143a48a1d0d32195c5a082688f8b01cc0cf81a109ea011a2f9c13d10ba28722f3c11708ba122a101c3c7078a176c407415182a2080a2b1c8bb0ea5084e40980ad0e1d080e16b81b911da080c109846f844e14e40f8421385ae06e43678203072207cc2b1846f05f6084a237c5e716bd084e0dc82d711da1b4c0f5814f0246080c35f85f3000a084c43c8a2e84070b5c46f81b911da00242378b5103e21414113820302a21f125a8cb6b16a2237c004852705ae11bc17d87ba96a30b5c46f81b90012149c5b381f30d9e2d425b6c33f0c292d9e2fe81f28acf209c09e878883cb11ac3d94151837205440c4812903ca2d9a0a8c1b9031204a40a782d70d9e268c46f88ed02a207c40b68b6d09f2159c53e4b6d85ae237c0dc81890252053c4d188ed02da07c436783650ace12f25b5c1b905ae1b3c5b585e703e52dae16b82fb08dd2da63a584d710252d9e16b81b911da07cc0f886d3044e1b3c2f381b90d9e2d7e3dd8b518bd620da2f3c5fd0bce1efa3e2c6cf0ad107ce47681b911be0b5c0f987c516a218043018b5f0ba607c422e86d30f691f1616b883514ae174c0f8845d0da623643dd41f391da06e446f82d716ce07cc0a787c496cf2d7c5974b518c0617b43de8b5110712d9613c82750eed17ce16b85f308dd2d8e2fc87be96c321244be4b5d8c0620d250dc84b118527d63a989f50f1517ce2d487c50b420bec18489d30f7a20e42f9883482a3054450d81f28f8b06e416b829511da237c11387c502d9286e2958b5c8f8b06e40a487c5143601da5afc5410a5a00220b6c1f10a7205b25aec53f00112d6e012833691bf0b5c06b88de96b31b2c12c4b57815a0fc25aac0ab14f52d4e04e8a0a82f7182c0bd4b5185fe0a525a7c2fd053106ce0d981ea969b16141d485809697216c47b49c989c627223cac33f081a1e52462c8c50d892d2629285d2837f0bf40df8294968f146c19f868a968b1b1435e8887168721644bd4b4185e60a2a59fc0d7052d2cf62808294967714c42918a5e967312445708a188fab13643ea4b2f8a72149c52f4b2b81ae03ea584c1bb0a4e154c2824ac781ae10c2559c5070a6e127c0a18772954b0a0c584433386662aca4c4c2771549152e13789888a8b15141c8854a80a70b040294ab38b2e2aca2dec2e3158d109e2de842696230a0c33248b3850622ca303c32f0c0d2b3e0028ace94ff1ca453f486584e62192395c4e70e5508a61418228954b091c5524a0d849a2832581c231165d2586262896095df2c0c45a44f389e62c4244cca57113129ce13e8b2a94b313a4577416794e6059a52bc52d14b129362948a56885310a452648618f322182032c3b100c92cde16b8a3f01f90776407800703b92cd6093818c91cb06d414a40cb86ea23940654b3383760a6a34fc69f0b9124162238453001107861a081470941077640780090cf5075e02b8025003607740eb81e1052e024c1dc80ef01b5100620083fd06f508ee11d890487e70cfc1f94b3185f609a2597c15712092cb60c288a789da229a595c2770e7908a645c818104522cac00d81a0965701c402388b8860f0604183826895272a4c1f74b2985ce11942e944c182861454260499985ca2662593c23b007a06a2592c325064e08a443c495b814e256a0bfc17f096d2c8e36685c89643)) (q (ReplayFast.packedGroup 6 0x207c411881d0f9a0c0c09e88c904b22084329865110e2216c5ab8709093e10cc3b4890b8a0e25221e3c5af11fa113436989f50b66242c30083c693eb02b4128858d0b1e159c4fb873292171b4c2d9844d11fa02b42da82510b1a163c5b3860113ea242c4fbca2904b11b4e3698b7a92f3001c00486b68da72ddc2d9c44d11fa02b42d6858d0b1e209441c8739142e1a44443859f12f20962226c5b5089a16cc2d78b4a8b6716b44fb444d95e616d447e86d316f216cc1f38a310c0224242264af396f223f420880ad0b6a16342c5858f104620743e682e7027a2bca2d9c411015a16bc128858d0b16163c41888270ace0b9c2d98af294631b4c2da8a3116f21b4c47e8411015a16d4128858d0b16163c17386010b662d9c41489f515e70964329865110e2216c5ab8af3093d2de65bc8b7b8b3e208a5bcc6d316ef16d45bb859f14612dde2d78ab38b3e20c2369c8fd082202b42da85ad0b1a162c2c7883905ce167c416813d09ae096457a86530ca220dc438885b15661b4a5bac5f710312dce07f8abc96e3138426b87ea956f2dc441848fd91fa16bc2da8ab7102220544848601102d2dc62fb881e969717dc5b84ab7956e23f42d785b516962dc640f890916df17d44104b6b80120cda5a5c5f7156f23f42d785b50b422ada1e3c5b51216242405282510b1e1fbc4fa83c6968300240038694944702945114ab7904620c4518c9091337180441a48fd8b5a206c476c5ad104a16843a4c5f7107114462c585108bc72bd441b45b58b6a23f455b84770b5e1d443a085db0ab2180c3a945b58b6a16bc47e8ab704a2163c3a487b908ee266c3d980ad14621ef42358b410f5a00dc2fa87bb0ab2178c476879101fe29e44c54b4188ee16bc28f87b89463266c3d984770b5e1ee42ed855f14621eb40d28aff8b3e1eda518c365083e24544ac8459079a121a4cdc5af0f7216843de85f512361eea3a4c5f90e911d961ec8a308a3f107c28f474991fa2bfc30183e70b5e2adc3b28477133611342ed85590e91266e2d78b408ecb2adc30185af13361d944188b6710691d9647e841f156e11dc57f80ad0b5e16342c788e10bb608443b283d90ab2121c219845d132e0adc399476591fa107c1288aff0c0602b42d7882f117620a44fa83650c2a0cec03b876507b600bc1bd499b8b3e20c44cd883495ff17e430185af11fa2adc57f8831123620d257fc5af08ee176c2d08afe968311dc2cf8831106a138c2ac85e104ce12da57fc8150ab2205a51dc4770836100a518c55909d215fa47ecab716822dac3da8b4b102202b42d7881f0e9a163c2cf881d14621f3457f813d0fd2096446c86510ab213a4464897109760c3447e817314752dae5a08ab70c0a1ecc3a08b0d0b5e1ee42cf87b7034a1eb430087bb16cf156427489b293370d944cd4b5f8bf21d525a8c605169717e44114b418b422c44592c823163717e43da4b118c0a2c362fb87bc960f00243364aef8c021eea576c4e109ba1fba568c605103d2ade2d687bf0eae25bc5688ab7145a167c4944ad18b5a1efc55b881b125216b4208841f128e0d94301883708be167c19d882d09ae025255bc5ad0f7e16844944aa5883e0d9452c845f069607724b7c5ad12de1efa542c8b50bba157403b4a6b86ce100a533c82913821fba518cad1102128b651687f2945f20ac0d288188cf319e44604a2d8eae20b40d2881a941f20744b0881e93e7204422e872c93c7209422e8738939b156425b495f8b1e24fc329863112bd270620783c08ccb26ac4eb873a80e701cc332415180e60542237c07308dd05b6039816c936b01cc58d490580e624120f9c07303e5264e0398b0c90af01cc42b497b80e62c92479c07311e5258e0398b10916701cc459494f80e62a922dec0730b791206039848091fb01cc47e487980e621e248fc073156d241e0398a84845701cc11548fb80e628c2476c07314cd23760398a6a836301cc0d8400780e6001a46ac07313e500260398008919701cc4da408d80e6023245ac0731195222603988d4910b01cc4e0487780e62732113c073044d217e03988fa908701cc43b439b80e60e6a407c07311b901de0398076901701cc421480790620ae43dc48038ee60b0c41c40dd81ee03f421680dc8a2304f4288849e8fff018c0f586bf004603f23fdc99310711fde1ef848e8d6b103c35a893e8fcb1cac48f47c580e60b8c45946b58d6a0f023d8c073120d069e0458091034d1eae14f8a0e8f030884324866e878f0f1c4a744d38b16163c09e84d30a22217c12c476584e6163c44282588e93209c0d287ec889b20a422687ee8e13162c28a84d314311b4e4b18b568d1f01cc36945e789c6148c2a98aeb094e16040b9812b042a064a2e6c0370191117e27483d906f111360d28816885310a43b8853310690f1e4418258878b206439b8461089e297a1e1c463089a117c34943c1867e2502032c06503e901ce583880f0bda01ca1cac13d16b1048624a812080eb04dc12e4073878e0f0403988070afe278c03a439388ba0b6c2e9407580e6201c1e083c70f6201d43a4823d0b050e2e0ab801f03e9076e0aa8994824f04940f840758f62049c03a81db0ff5080e12e8433053e174a0edcb070bde203a093c3c3078a10142014075900e0f0403983c70b0608dc3b282030e1223b425f8393072a0f141c585b70d8a) (ReplayFast.packedGroup 6 0x4fe09f89a686b300841ac49a7868a12824d1c93d067e286a4cbc33f118525be0a1825c92db187436048d7854a235a4afc491098e2a6a4aac3a30c0d25260a488d5033d1abe0a5815b0d5d25062328978924b14cc48ac22703e922de4238859116d242e1038b3491fb14d434b48d7878e1dd23fbc6890f3d0a8e46b877505461d623f2c33f116221644f0895486fb006c012837c8197032c2d787110fee23f44d387e4920b17dc38a48fd8fee1f94065870d121223b6300871291d7001c00486b08fef1f9406587f70dfe246c30187128fef032c3fb86fe914f17e438a47f78c0a1c323f2c5ad01961c5a35ac3dd139517f62758ada8b1f001c004867e87ab112c52f4231950a02462bf80910b0107ce0c484b8819709dc0f98231134e08c40f980cb0b5a251c0c28b2d07aa206c20d858f107217d441b84eb15d608a442185fd155211cc0ee45fd965a13ac1148843050606143d8883d1626011c045848c8b1f16b41ea850f8b42206a1eac5ad019608c41418947030a2cc43d38b2d0a1e0f5441687f30b1a163c35a450f853e0aac459873887ab0a0c0c28b2d09ce1cac114808900ed08c60f9858d0b1e08c41ea89470b5e1ee43f288270bfa20540568411127e143c329843310e227043f6841f08ee121c1ec8603105d17f61ea81f3128e11dc065841b08060d9c2fe84f507b208ac2438447136117f61ea85af0b4220c43dc85fd105d1f961ea85af0f72167c2f1c5f9106117362fc8b5c8a23104453a43d58a220f5406585cd0a220f542f185f90ab22d722f1c511122207ca2e6c7bd0b9a156450145cd830a12dc2758a02874b111c1d2454789d6156425d451187aa16b4269c9290f7d0f560658185046207cc2c6858f07aa168423b85db0ab2229c269893f0ca621c428888eb0f5914462c7893f0ca621c406581f3030a11dc45385db0ab216342cf860314cd134e3d9843d8c06205a1eac5ad019608c42c6858f0b42206c49f865310e2167c596882d13821fca118c231128e07cc2d787b905422c5c3d0423183e616b411887fb162e0e6e128839b14f20ae43c8439b8fca1ef2118c29f03e6032c2d68251046211dc2d088e10bb60c242af8559078e0c34184839b11690f1e3fb82b705421c7a1cdc45d1016174c2cf848b07aa0244042854701fa2b3c0604231853e11ec3df82b7056a0a8439c89e30ee61e9c4d1839b022a08c402c80f901ae19ec0ab86c9124a0f540ee41f381960f1c28885af03e6134c40a881f015a104414185e30a1e10f421f88310e660b9c33c44d38b9a07ce2d783c7019607cc3da881f030a236427589cc83e716bc28881f309a620544af87b891d7270457f41f38b5e0f1c065829f09a61ee440385ff056e0ad415087330eda1e840f98309140e0a5c34a839b01ae055c118896d000d134e2698b108fcb0a843d244d3878e032c0c282510fca13ac2ac859f09a51fde3c882ab0e411f963028aee8ef70b9c45945e3853e0a0c33c45118a2216bc2d08ab68a2314442e6c3c70196061418185b5850609a2288c5b50a2227c22dac5110b6716843de44d395d629f426945118b5e236456880cb078e13ac2ac8185096d134e54285db047e11e42c28581169a022c29b800702de068a226c44d105213543f7445f81ae25e2226c4db09a21faa1e1c3e707860f121e3c0cb0b5a251c3bd818512de0a0c59687f311da206c05685e309d608f40d087e5025620b426a8b6c819716b42da80cb0eae0c0c47080cb0e9a16b43ab85b5060616bc3a888c90c021d4a1d2c4530836241400383390805032e2da80cb06060f1c47080cb8b6611341e385b50b5a163c4a3882d027a0e940658457088e1ce405284d304b220dc3298aa50b99032e2d6841b09ae04f42c780cb05f6232c3d38119055a0954328885b0a221fdc41b43a58b5a16cc41684d7027a251c22683c7103628b40568411083e0d942698615106e0cec22f40cb8b5a135c4a3841b11d60e94239891506be0d943f9875f006e122424380ff0792032a1d2c5ad0836077447e8097014a0fe439c83a5022e123a47ec5ad083604f44a3858f09a6096441b865315522a9431880ff0fe61d7c4a548eb8b5a135c09e89470b1e23ac2698259106e194c52c85cd8c621fcc3af85cc91d716b42c5858f012e02941fc87390676252447545e78bea205a2d9c5b5078e269c2d68947089a0f1c2da830f0b1e169440d80ad082211ac2d98739022e265c47e893f0ca618c42f3890b1281179e2d685a5103602b420885e71217107c2e687f28bcf16b405684110b661ce44a3848f091211cc48581dd0bce1fca4cbc8cb13a6138c12083df10d616142c384730aa614c40ee45b38b1a163c2d948fd8b7e0a7c1568803065223f43d34941822e0c3c40d846b091e0f4c4e945e7806e16b420889470b1a163c4a4893f0ca619444e9887112e2250419d85e6929316fc156880314121e9a485c92107b6062c03b48fd846a0e6a226c3c70b6a269c2264709883e1232226c5b5078e11342d6858d0b16163c4a38839105a04f426b85a1103628b405684110c2a0d9420f82590676194c328845f10e2216c41b8b570e12127c219890b0ee511364d3844c8da70aac39b444d8b5a167c41c43c78b1a163c47e80ad082211341e385f70e5e16ce22282c5132d0f1e47e8411015a16bc2da858d0b16163c2d986d3078e)))) (q (q (q (ReplayFast.packedGroup 6 0xcfc20384d50b6e185435e80a1016a22c41f687e48cff130c33f427984f21d0413e86fe84f309ec13c86f68a9727d43db454782ba12d627881a888c308f44ed81191509113e0918268887709fc1344435827a06621d8c0290f7a025c05389850e6d0e9623b8a3b15020e94314891b06cd0e4e01485f910310af62988586854f113c59542a5883626f2111c089044606820ebc1850a8d05360a681a0807711842278978805317c401d8029061e075c3c787fb056e0ad439c87730c0a180c5c288248473051c57b41d78be200ec2fc805b8b4620e201dc029061e08e402d82a70076075a02dc603054e08e402d8029054a18143ce82a10f090a9615181cb01be0ec408682a10f4508e6014829f04720c2459d42398c0600a414f8309167e0a9c02d82a50c0a23642ee8239139a15544a042a588f60a941c942a78b46016a152ca5704730a9411c8769056a1e1211cc29f08ba0e4c2a58b490a6a08e421142a58f160ad43b74239856a1a5a02dc02900b612d411c87a5054a1cda11cc2bf054e1c7a02dc029053e12d415e85f916a21734542811504720f7c02d89c514be11d443a43ed887610d41f68b348c1f00bc064454b88ea2ada2a1caa50a8512d658b8b508847295c44c85250edd00a613d85f10052104425a85a30b3e1e3c41680ad0a961d5c21189388a97032c26b887312f9108e2f88029096a168c3c780cb0c0a20942cf882d0a3e1fcc1ec841109ea233c3b9814311fe211c35e85b70986108a28fc0cb0822135419f85b711ea1af225ac5f1005224a2211cb2d106500a613d802887ab108c53543319062168c3c44111904e169c3c440298052236401483d5082204442e6859f066202b4065847711c2176c10884b5083e147c41d80770b6e0f6c46f8654896b032c208844d0b6e1b1435e888710b224fc2cd89c10c1d0cc630188288223180c3c540298bf21044198880b01961814411859f103a00a42ac88c906122db42a588470d7a16dc25f84d5096900a640580cb0c0a0cc42fc88230b3e20743e580ad0822207c5be84c3150a16dc03c86c50d7a19544438859086625f449f88ff028e050c0148769139a0442405c33107aa2daa198c4110ada17e41ea85f107ce11ec23b891b1222177c2a6855d00ee01e440580ad1106126c2d5830906621e842a586530c622b1c0638b3701fe2d0a198c0ad0196104426185b70d761b1435e86a5110e187c42c833112fa24fc47f80c9028e00a2441c4771236177c5408411061229342cf8a5d0f3e2b1c441854a949b02b420888310f4a152c32988470c621af4063893d01fe2932405c4110f1a1e242cf85af0f0e130c2db86c50c3e2b1c38e880b1687117443543d58b4617342d185f90b4e20ac5a8841108ee246c4888a85150220c42ae83df0b5e130c2db86c50c3e2b1c39b811516860f542454a5d9222157423b873110162a1452e886b0896163a56ac3dd1269293638487f0945310ec51447d992f214944104611949a294c2928828892f125c25684fd0c211c261ec84770e11132e26587d8946f2b5451b405b871e016a52ec45b14b92e160868836909713542db884b0f292e0e0a18b818d9624725bfc92d0b6d2df606586310d8616dc2cf84c3103924c614a81b500ee2cfc575822707ae028c4984a6394c6182a105c503041615925bdc3e307e104b6096817514192de639b845b10452dde41a85a30f152db6302879c96d718143c24b57967e001a5a5c2270b052d0e405845b10d52b5e1158ad680b7116c02d4b3b852e177c59cc42f01b52cde39c872f0e6a246c3994b35866a12820d7c24d035e23ba56bc043012527c61408aa8922b082403b48e394ee0cd42508ad70939171e2e383f682c3017c0b0891487632cd43c542bd93e20af4471402187620082597c34d165d2cd638e810d0eb129de21b8a76930f13d42c2434b86962daa4bec13d12f9044608889870e5d18fe09e84d90c7e23e609e88f8965f14c42534b13817203f2583c0b90d6d043629b810c960322c450c4aff899a130c3f5402d805a00ac2574af38a32127246bc59f0b461e1a0ebc3c70e39028e1c781d6802f028c00b47e5880e1f920e3c4d5038d124e2d7849280770c3c46b4029805200ea00bc341002d124e2638b38866b0cd42494aef82a22cda48ec0cb1239235e06f88d6942311ec5084429893610a20edc2dd03b52bae29b8b2e95b714bc59d435987620d621fac59707e92b460508acf8496095a563c1091461088e1118076956f112c5634a1f8a0e15fa4a2c007160d043622e8944820718b4064405182060432019c5850b0e14942b5401780a205140198017143d2aa627a822b154a06040d04aa589ea08ac580807686630cc419a84aa951b0d8425549e9873227a2545c491098e28620a7c14f029705540a5815b0ce9053e39d8161029d29f629389788cef09ec38a402180420d5a0a7c14f0ced24960b2892494f300dc270819894eb1afc1da89fb10db082c43644b5951a12d205bc22b033d002e05b800a94cf08643ea4a31814e031a32dc54112b10b2632d82c890ab04d442a4a2d805e068a514c34307ed286e232845111d50f064238b428077166c124824b0782182c310803a9423105c4ec870a941718ac1ba4977898625da4fbc0a1151527d646187b893e31dc4153875a93c3028450549cd85da28424d3c52503a9) (ReplayFast.packedGroup 6 0x1cca2f4c04f0f122104388808b103e032c43187ed0bca178e12f8832841b17d417e4041841a1ee402085e2841b022c40f820d0083168402042fd8b4220c2106c8310bea179441784611065067e08b8aa280832054020819f0b3e20c4493871100521ee40458461103d067e020882f0bea2aca088c88911c10106413871100521ee4208804f0f1202b442080cb0c5220c4020829f022220bc41d85b70d8a221c30f819f045e1db428a85e8833f1c4401487b9009e1e2405688410116207c477832d064a096407f88430256260c106802f033d044614f808b103e013c3c4823d02220cb456c88430e660bf44e24041904e18a4418871100521ee4420808b103e013c3c4851f0fda221411e83d909ea161c46788910a4a13d411e808b103e013c23089ed0ad6232c45c8933155201040b748ef809e1e241238998910b209c38880290f72104402787891082032c417883b0b6e1b1435e8887116223bc384822f0ed918a638880290f72013c3c48841110a147c3f68629137b17d441746298e2200a4027878908d6022c40f85e50c5220ca477c71100521ee4420808b103e013c3c48a4b0f420bec1838843065522160278789058a0ab439980730f4103c607e80f113092106388804f04ee1e22384c87b02861454420469585fe082a045c08b0c0220ba2f4c14316b111b60a8869481e302fc07480f101821a3c011846d065103a60748898882b0cb41938235101d0f5617d89bc823b091c1568254811723bc0458751110a135c027878904ea04743d08247027a032c2d08815081216dc362888704b202b4388415b859e069c0898879101e056a0d3c327034e0cb208ec7090f72047416783d5037e047438487b90e062d04477853516510f5638487b9023a01dc1678241022606a617d8328834f0904407411d8e121ee408e82d111dd047608e85ef1065047638487b905fe2cea045c11d0fda1c4438487b9050608f4442804f0f120f54195832d05f60a7c3d0824701162934203873302860b8c3b6408b8e121ee4141823d07aa0cac18089db034e2c7c3848885023a1ee4141823d07aa0cac196829f009e1e2417d87a1048e232c3f687110ada022c0d48406834f1ee44658283047a161c13381a687ab1c4408e87ed082a1c243dc888508f617a439983d5149a01dc3dc823d164215b42f483d50fda1c44141804f0f12021c04781a90b0e141c27f856b119a0a7c52bc27709aa1b2c2034a4d8e2204743f684150e121ee4141823d009e1e2406584bf04ee17dc2db88310d8a221c4c4899993d21e822f4c7ed0e220a0c027878900e616f445987a10eda0a7c1bec2470286101a08ec04f08f61c243dc888509360a0c2f48833047a276c466830312662aa447784f505ce266408e816f0bbe010c1ee802506fa0fec1c045e98e121ee4141823d08f617545268a5d14ae0c942f4883105ce047252ec70906561ee252bc7090f7208f44f6c3dd00e213d44f64a4d8e121ee44fac2831196099c4cf49ed8b0a2c1456a49e985a22c2a0a6c17d0299271615587a08d2b017c34a490b90f222640da80eb03e12216442882691df17dc41848858bee2aca384c8ef0b4217fc4184139843a04e22a1c01b01250f56038811c8663135c43a425f8e1222143144187847a1d420adc22d0649047e3d8832c82230c94193822d1085013e4f6827f149a10ec027825f089e1a540ad818d04020c92027c9ed04fe293421d83d5030e01dc027873305be044c193404f84a20cc4526811113da10ec4fa890b0ea20f544e287a1023e0014388827f0b52205440087d30dda037c0538445017a17942fa8261106620bc16e885f13b61db407f813b009d0f564fa89ed149a10ec1288331031a083c2f285dd1065071603b87b1064604644998171052a27a406d8b39038a0e3c1ea854303e927d612889f506612936128833113da0c0c49349f593da09fc2f285f70bea20cc40f8461105d27b63dc88ef0f7216842f148ef91de2052403c831053e0b0c16282ad100e1db439987a1022e115c0a8869513d7017c58949c5852a0b3c14e8b39138a177c41949c58be21ee416889c18bca20c24dec2831265261616b889901f1249e2f2883291df00a438847e591621b34493409b81362b3a241c0cb048e16ec24147dd82be2c9a1a8c35112bd0a362dd828d11de034406987dc8d3f1f941a8c51b0d3d06760ce837886970d441a546d3930a27ac36949858f1a0acc38e497d856a25ba32dc65b0eb919162688b828a0309f424941298a0204a231fc2190c7e00a446f865110b625c432586a50552050c12380cb0922131c2f984c109422a245328195074605dc1a386630c8a19742a88a8c8c7f00dc31f465b8a5a196a0d4c12b0286227c0d4494992aa12824a0c4d70b6d24e60658491098e2c7450e48bf917e096a105c29504161772494c3dd0b09246e17e88e491eb1bdc14f82e505c21be437d8247026e270c48e48df848e050c154825491b3203c59e489985ae21e40da8b4e82c30ba40b04883814e2a420e0c1c10529118e40d80290e2d0a4605680a50f66118c3904209852208240e14875882e16da431c41913d91b562f287bc8c77008c05d41d390920972027c2af0a3616e42e486d50c6e18ec0278863035a085c0e9480b871e0e642a447e589b22a6a203c4d507db09dc20c891c816b05f44a440a18196)) (q (ReplayFast.packedGroup 6 0x2b40658823123e08f43bd82830e5e27a43ce89890ca6211c31886bd109e12fc30784c3099a20743f48927829a13cc35b460f8c1e159a490c80f052d247e410870d1022208c48f8af506061ec41418277082202b4192832b053e03fc513491f8506091c3ce891785a20bec14a811f161607fc42b491391960caa484c2c112dd23be193832d0482232a473c6c5110e1af447080b300ea0f043b484331425238609e859f10392326014870c91530aac12d489b861e1dbc44f82e31369223617d8b0b04030c9c1008856910b274c41a486b8372054457e45458396151242ac5f710690a36157828c909f10442db4075858201d21bec2a906f90fb61548247026e13841f6484190b22d540c38b5310a5028e16b83a70766017c077868f0ffe07d442281b5014601da20ec41d08051f2605289528d631ac401487c90bf216843594831805220c241ec4eb030a12e241dc4710bad20ce3588411106316843e4482f8aba0c142f04827888a02cc162831904b6194c42788710da212a64bf85c8863316542cd88e680830c64020408b8952022a40fc4a913d9071625481c4841712a4105454b8952152a0ebc1d7008100ce254803282ff05fc020481592d20102403c88d008120064b380408fdb12a450746b58d6a01022fec5fd00811f4e25489468ecb1d9402047d196ce01023e0c909008107ce0f980408f732cb402047ab961201023d0c9c900811cae39580408f13245c0204205895208123b6c9b300811d4652c80408e6723240204711923e0102384c9df0081188e31180408ddb1f44020469593420102314c4a9135d17a64e580408b8f2484020418b831601020c1c183008112ce259804083130624020436586ca01022adc55b008115862b080408abf157c02045538aa601020c2c185008113ae275804089cf139c02044ed89da010227bc4a909ed1396272804089d313a4020418d895206322b2c4a90ac912f625e8040897712ec02044b7896e010225cc4b9008115ae254883a8ab315640204569895215aa1b3c4a906cd159e41e804089c7138c020446d85fe177221bc5230afd0ede09b891c8633156448942fd847a13c42c34187886e2dea03dcae700f6065a0adc0a91559044600481c881e31034327404f8a36185c4c0887e8083010440a82fd009e17e43dc404f809e20cc02088150b422702045c2110ad5013e181808b11c2207a020c0410e2200a43dc8187106217d4417804f01e20c6c18b832111f5013e0c388310e22013c3c485e5106617d441783b7005211ac3dc80410116207c2988523168211d4470831910d62222078c18710621c44420804f0f12032c07885e5106617d441784110b6e12fc01487b90116207c3e0811081e3061c418871100521ee4208804f0f1202b442086c50d7a221c2f1886f0e661e84167815b01e21db20adc18710621c4401487b9008221040278789058623fc09b815a876f061c418871100521ee4208804f0f1202b4420846d076e1b1435e88870bc621bc39982cf0f410ede38880290f720104236831b063a013c3c48841030e20c4413819f0fda11ac208808b103e032c2db85e5097e20ec26b883311520f645278ae90ea223a423a84ff00ee2d041db8ad688db013c3c487111082061c4188827033e1fb4014846b0f721044045881f019611b42db85e5097e20ec26b883307b21d44474823d10862ba419485d9149d11b6413818710622104388804f0f121b1444380f10eda050c16188fe81e31c4401487b90116207c0278789108202b4208818710621af42f18733022e1b14443886f0f4211ac1f3846d01e1067e20880ad0196218c28f833f0d7a21642e3884a830f1c44208804f0f1202b442080cb030e1fb40cf829f0ace174c2cf8507104e212c44d88628acf061c3f6808b103e1c44208804f0f1202b442080cb10021f4c376843308b211242cf8b41104e13ec43185690d79067e0c387ed0e22210402787890a3e167c41341878b3e061c0cf871100521ee4208804f0f1202b40208841104e159c509876d028623fc14f82830ba61d4428384d716b1159e413819f0e2200a43dc8411009e1e2405680411082032c417883b0b6e1af445885670ba6141c5ac813d02b5159e0278789053e0b94384876c830f022c40f871100521ee4208804f0f1202b442080cb10021f4c376843308b211245a084fb0b3e209c2e585670ad21af42db84bf09ae061c454456990b20f041fb8b7b13c2051c42a45678e2200a43dc819f009e1e24045881f08ba1ccc4c487a105a211642248b41037e172c2cf8433082202b442080cb10761a542db85690caa141416081bb0ed9067e027878910821c4420880cb108e1af42db80290f7201042cf882709ae056e141875080831c440cf88150822013c3c480ad00821d4442080cb02b6209c2b385ab041b135c2db86c50d7a221c1e08b5911fe10cc3d5415b8e22067c40a80290f7210440278789015a21042cf8831041a1b1435e88870bc61ccc0ad89bc8bc70b1422288b6841b067c40a87110052013c3c4859f10621ee420880411082022c40f80cb0bea16dc2f2882f0bc626ba0cfc5a50419056e045881f00821d4402787891082056c3d089230eda08dc0cf420d809e1e24045881f0082168440388310ea2083441788410e22209c2fc85670f7217a4362888704ba047405287a102b6) (ReplayFast.packedGroup 6 0x18ec00280bb001a007c1a381ef0cc606ac0e48659051607dc17c4005800a02ea032c50112a6208411b805503961cbc54a8b07136a2a7c03280f3024d038e02a85010a520b14156872f0a7a1e7201dc81d12a6208402a85010a52053411b85a90f0a00ec16282ad0e5e1e7422f82fb153d00ee386814d019e1e742d78369092202f43a684c70a52254c410805502921fe4374813d048e047448e85f30c96194c32884050d4a186c42d84a10bca0cec2e0882507f20c0c4608a8512ce153403c803b0c261cbc0528a90819f14044a98821046e02f43a6852902920bec1668325065209fc07f845f0f0a1cbc09e80a504ba194c328861b10b628742f285c1104a038c06788ae829b2c6c29440858376078a02ac52900aa2dba032c32103650156032805510221c3401487b50e5e14a404288790fba00a43c487b4810b204428081cb00aa1c3401487b5152a08dc3b48a471049019629487dd1022052438680bd0e9a133c2d7884f0d8a221c28081cb00aa00a43da8a95046e1cbc4da80290f6a140411b81490a5209fc1818785153e02b4437845f0f3901562948501029a1e1402a829f05660afc3ce87b5046e1da441282ff04fe0c9202ac811029a1e143868529088a037c28080a7005210443da85e5046e0b744128065097e169c40e80550256058c27485590fd211b419f879d0b721a2c283808503e9058e02a812b01be14a422280a700ca12fc28080290f6a0b7411b8411029216bc0b185b7009a1af40fa88590d9a141c25440558b4e207429484450292029c06f8065097e10442f2882500521ed405e874d0a02072c3fc87cb0c2a0d0c1a2833f0fd21f442d781630b6e1b1435e861f10b21f9452d81870a16182402a4085897e14a42f288250a0208dc026816309d215642c180850755058e0a4850105ba16bc2db86c50c6e039c07f88dc80cb00a43da84110a020b7411b81db02c614cc54c888b00c9076e01487b5029214a42f288250a0208dc05e874d0ff21f2c374881d0f9a076c2ac87090c862d3453e41db8b5e12442db86bb0d7a1a9442c86cd07ee12a41d185070a1621042c08175115505362948811088a0b14059870d0a0200a43da8237019614a40a480bd0e9a10442f286550b6e209425f87cd099e14cc3844149817a251c3a640bd8a02052405e872f0e1a09dc13d87850f6a0ba445940bd8e1a037c0a4850104ee09ec3c287b502aa0b740ed8743017a006435b40bd8a5214040a4870d04ee1e14135827b0f6a16a416e815501be1d0c2d381db0b7e22840c28181045e099c05e838b003e07ac0e28acc829314a45b785010292053440e87c512de1ed4368879d0d9e1cbc280822f12c6241c14287850e1a032c4c487d90c961fa435284f500860f7435a85850346130c2488a50920f258c038814d103a1f144b787b50da21e74367872f0a0208bc55287e90e1a1f643c282dd120e1d0c4b4c08115e11f6606587d892c71f144b787b510d327f403b43e1845e0b7443443ab87560f82497c84913111fb644389888f8b20943b4c5e50a511b464b787b50a020b34141822f1615117e28082e31216226429c852708bd1b3e280896f0f8a1ed20d9c2e310f203cc0d9420b8612082a34ec92f03dd140629485bf0a022c922f5c6cd10b20b1c22284a88a031c342f5878512d2204420887690a52169c40e851b13021a74280874c8d3b26042f5878504fe14a43b485a7103a146c4b4881112c608f434e87ed11ee1fa40958aa88d3b17ac3c285a7103a09fc29487690a3625a4408869d0da21b3c46687dc930314a44b187c10fb91b3e294829f05be1cbc22286ce92ff27f44bf8b3a925700dc495864e8313062453049698bd616a43c24743800a26542d480bc8d9f14a42e485b90bf21e7416587b48bd71c343b4896913b21d0c40885eb0b4a14a43a685f5104204dc13b881d0a3617942fc88250f6a260436787d08bd717ac4b1c953104117ae3a189d91022258c328885b0bd6169440e45eb8a52146c0a188f7124e0d943da81d70bd620924b1c70d04ee14a416185bf0b4a20740a188df04ba1e74052872f12c62c924b4c52916de1c3413b852901961da44b4874d12de1ed42f288251302211c35e85b7099e1f024c0c1370a520b0c491825d0f3a02944fe872f12ff21e443b496f8a5216fc5a849698e1a09dc2948769058616fc0a6881d0a36050c52b8b810fd2130c5928927830a0a0c4cf88cb10011f762f28824829b14a42df8b2509e20a0c11e814d124e08a403b87dd0d6d249e141823d09e2249a4b3c5290bca281441249538bea14a2411c445168d14a641185290b461e124a3c27d0e19247e2ac85da897713ac25d49178506245a473c5530a090a36275823d0a4a154c2c041af835e0a32470c24705560952464c13d123905260ab81490d6d1f664c4884910c514a641185a10a5114f60a88b068a53204429488c90f6914ee2ac84eb046114a648f874d0e1a09dc4088411015a032c41187d91042137442786c5110e14ec29482028a77247c3a688e11045080e36288870d7a080c1e045298a0e0e5440e853d0a5214ec3b48979026e248c03a825d0f3a1cbc14f89528fb31d3413b8811082202b4065856d11c2251c36286bd11ce221c1e0872f04b210cc17382470ba61e7429a87d912a70bec59f49479022213c2cf87cc923f1c3413b88110822))) (q (q (ReplayFast.packedGroup 6 0x12e425f84e909d61f8c1aa835b0e8e02f432c8371075e1dfc09d86730ec621640b08a7f088a0fdc05387068d6f0e2c22a44b98c8a123c25c835506ba107c1b2837e8973010440483af0afe156425c46b58d6a1f8a31fc4e90b5a18fc406466589d2123c3fa84090cc91ad608686ab87a61a2e274867186ca107c1bc466586ca107c32fc3d306f119660208809091e1fd41de83bb081a135419f83710ce62164458895709460fac2e083ee8c8b19143f180bd0c8f169c3bf46458082202425c804110121f44246448f891e0436020810c8c7f15643b64065898601921a5c4e9069518ee115858486970f4c071844b06ca1d441a58378891f123c02088090c130e2c25c4065892201920e4c041039114f63a385298e0e0ef41dd819784fa065a280c5ad07162032263c27d12950536540814c891f123c06784c6891f123c20d84a90a020f4c22a84210ea20532280c7e3017a131e2d4877e898b061c40644b98bca2032254c3750686115224bc3db1111123e0208809091b17d4402448b88ae023c22a448987162a02243c2f90ba512161e985868903237408c885f11960c92020c0410b461dfa23fc38b0bb511f627483d308f7107c2298477823201dc42f855b0b0900060008496835f0abc0d7404f826e013a050c0bd014109b6136863e88eb1454322447385fe25fa236c273158111a6141811e88cf09b447c4287850e1b4a230c4f113b9117e0a489f288bb11ec234445b88f6119a002c48d00091166245800488af12240024455890e0012229c48f0009046608c8004889711cc002444988960012223c4490009108622380048837106c002441f883e00121efc48500090f6e1ef800487b30f6c00243d387b200121e6c47f00090eae23e8004874b11d4002438b88ee00121bac3d300090d0e22980048643116c00242f988b2001215fc3cd0009076e22b8004822b045400241b388ba00120a4c4550009045e08b800481c710840024041817a1f8c0678149000a01043d780e309d220142f6880d0f12210c5368459089205342af89108083052400285f10c06203440287650082149429a814c81c7033c05e87e30292001407188050bda20343c4884314da1164224814d06ca1bb2071c0cf017a1f8c0a4800503b6038c3a3827501960f6412f82bf0ab6210c4b9814d08b214d4594859f14261ca43fe86650e0e06cc05984d70406213a15fc3d9054b217c2c2425f8aa624620a6c009000e197a0a4c6050f5e17bc300880d0e222012093c3650971038e05e87e3019e1ee205ec70704be1fd407187af017a136c0938005019609dc056884f0d8a221c0a68809030e21bc0a4880c829b097c3fa840d07760ef405e84db04ee032c42786c30c560dc419f814c84bf038c3d780bd024e001406785ed0bea203440484550f12210c1524149935a1e5a071c603017b049c002825f0e8e033c40284eb01c620342ac884d029222243d783a5017905262ac8adc81c7038c20c870681c7032c0a480e3030e1b0c31583bd0776167c3fe84d506e20cfc0ed40e38b6e179426a80e2824f17bc093880d019e156430288c10f5d097e1de83bb019609d4383819789c2106401b837512da16da0b1c3bf077a0eec24884c5067e19c2071c14d1011033e0678005021a038c248814d8b3e1ff2093c601100904362fb8808819f038c24887fd019e049c406825f100a04340b18706821b038c24887fd024e203412f8805021a052424c85990f8601a437283bf077a0eec06583670fc6133451d87f5127a103435d86c50d86247435288870c5612c412b893f15a20dd4008860b0322188401c410d832e1d8c0868729058a0532086c10d10120ae415687af0f2e045c43b425f81c612443fe859f039317d4404419785860532093c0e30922065c3fe40e381c61ebc03ec5f9101201f40ed40e38292032c07187fd0986019435286bb0b6e049c0c381b38b421fd42088706824f038c3fe84c3019601940d988050d4e22c43558887101a072440485f7000a049c3b1851b0286127a093c3bf077a08dc18181270e8e04f449c811d0a0e1e5c24089ce8393032c07187fd0986019435286bb036620142db880d0392076e2d087f48393102449e800504be1f8a071c0e3100a06ce06584c900ca1a9435d87070992032c13b884f0bea1fd42d08808829309dc38340e381c605243a341978b3e061e2f2880882c700a412f87ae82931c1c0a480050bee05362cf8808829316943fa80290f5e167c40485e5101a049e141846081e7106449d40e38196133c13a80650d4a1aec383884f019f16943fa40bd8fea01f6014870680cb0ef41df84aa80ab09dc13886fe800b14a40028953104217942fc88250f821ed2028c247123900ee03e864700a20882002c0050b4a0152002c0050fd2207424880bd0e9a131c2948953104205243fc87cb0dd213dc01d8785027a019436286bd110e19044588a1d03c2141c28c850b019e06640cb821502ea16042c3870d10ca214c21287dd12a620842aa8a8507ae25e2067c0bd0e9a00143f480370e1901962d787e90292218c38640058a522c6c002803b8b520152002c70d0a02254c4108237061e00ec04b881d06d2124405e874d098e14a402a83e702921e1409e80e3019e09743ce864b0ca616e412386570c3617cc45f85e50a0e14642e088250606259c03280df1522) (ReplayFast.packedGroup 6 0xe4c3d987850fce1d342f887691035191e17c86468ed30f4c20f838b08aa2a042fc88190e5f111c17c81d487271e143f3874d0726101450887690dcb0e2c0a6877e87271c2c1c9827d10261b943b384930a36224a1c9c74b0ed21e741c987b3050a276c58a85a300ee1cbc40c43938e16168c1c9479d8e9608ac3a64797847e207a3c4c6c50d7a190445888d303311e162d788130dca1d9c3c2826b04fe0a043d9874b0e1600dc43188c714cd1e163c287b30bf2224a3c2c74d0f0a1da640d85e50ed11e1642f88cd13b60b8440c85f7071604643bfc82f00ed1da62d188188ecb1ec4195476391121ec408c832c8ea3232c08c84688e9b1d3440b40d381a6035425c474d8bea224a3a3c2850e871ec419240c394d20c0c06188788e5f17dc08c4729846624d2386c38b08051c1e2ac85fc810307d40f6808112291bb643681f08dcb1b9444946e9880a284435b46e58bca206c08683e18bf21eca0aac23302aa0b7446e83e10e86232c180896880fb0ba413f807c8da7107c22a42d385f60b4c13f868f06491b4608c80768d9f112c22a46b58a6a269a358c5f110351aa6168869f837e01da340c5070a6e2a2c3b34665859e045c194466190be0c9232cc85f05962c2a323ca8103a919161c588808c7f0bfc30b46258a72149c0ea448589ea121230bc38b0bbd068e02181a28bb3176431d4609859a10541928119101d16f604688e510ad162622382f902c50ee63a881d4820317c43d9404d8e2e01162fb804513a609f402685e50c1217e43df861701961e3c080827d009a17944e980450bf21efc1dc861701961e3c13f8a9d0ee6237414f841b0b120014229844b08660d0c2de81dc8c2f16dc26b85c18b4a20b21dcc609023201dc2e080cb07721e3a2e0c6090b6e193c25f87f3083b0f4c23b43b99196030a022c9d304fa01342f28609103600a43df8045105a135c427858d019617dc3c7827f06a61fcc19f83650e72111405383ef0c2a1a4409d861f0ee6253407f8a9c86cb0b7c08b88dc86a70f4c274841f06ca11dc338845306fe26dc1ae40458bee09f402689d30bca01143f9864f01960d462d3878e82030f6c46580770187062c21d404584fa013430485e5103600a43df818f09ca0f4c21b841f06ca19c41bf834d06a60774022844b0299013620886130b4a0132027c34308420772026c4190822105c202827d0c26107426787d30bca17e44e986f30ebe20b43df83d30922013c225885f0b521e3c09e804d0866076c1a1873903ba0294162825d0c96194c32886170d4a18c442d85070942160c19d854d0aae12ac03b835f00f20dec258802f0202030a026c78f10be2a3c07f8119022e01dc39c80a5058a097432986510c36216c24f84a10a0e170419d858301ce0fe42ab804d077223ca027c3d3029a1154254843303b6108439c81dd10be01dc2ab85830a4e1dcc1638351009e16e43c787a705962362309c5e5103510762fa84170bca1d7c41b834b86ca0d2c20e45bd84fa16f43f986090ea2274a304c4cf0fa616da2dec64f0b1616bc4e9869f0aa620b429184e30b02024411680768a8f143c29ec27d106e104429e87730a6e167c41685a309ae1e3c06580ad027a080c2db453d8a7a168c3c7453d8a7a02b409b80cb082209f42db818d0d7a080c2cc88b10a0e14bc50c882c8a7b135c294c59f105910de2a984368a1304641208328808301c42b485828077010401d41af808206ba280c0410a1100060208000898b010447144b98082214a19ac041066912c6020861280a70104029448f8082223a1c4c04107111236020866087b3010434043bf80821892037c04100dd063605688c5109d048e091818c877b187c1ddc037014e03221d8c51113710e1e1ba8452870b095412e81c9848e07221c1c185100d0dc626d874486b7046446541c98f3602cc38f41878e5a24fc37a416392b2058600480070d6102ee06f80ba819f17b440b40bd814e09f455d884e80fb16f4036c68f065901ae1c5891e80d31be4014875c80cb0c0c3d88065050a0c9417085f7133501961428b15047a23344ed83e1129e0a7c17080ff00ee021c2a385f70e2a2c6441587710e6e0ec4552843f0fe2256c348868d0c6e216c073896103a2265a020c041101217dc02088090c1202f42d780650fc601f43d7853d070e01a40368383070a01ac24787f5017a16bc206816314de1334067877f077e0ef41dd82850392201442e823d02e6151c258802f14161aa2032c41f017a033c3bf848f0fea01943a3870700521ebc0a680771196060421d414d87b204640024065870e0e141c1806d00d601a40328a6f017a033c3234065817a033c3bf85af0082202403286a71162257c0c38763101a01f43d7810d84fe0b7433c40bd808220242468645091e1fd405e8405081210343f1836509d20f4c332837f06ba0eb41d78ac908a502f602084c5017a04341ba85590716190c0a640bd817a1ad41ad8161008220242fc85e50f5e2034294855911221d1a1adc1610c8a1ff424787f5077a0eec2c585ad0c7e20343f1855909aa0cfc50f8a2082c319143fe848f0fea0ef41dd84bf09d213ac3f18747067e0dc4086867310b214a42c5858d0b5a140451083ef101a141c219855908b2160c04685e0817b19143fe80411012123c3fa8387070a0e0c036806b00d20ef41dd833b021a)) (q (ReplayFast.packedGroup 6 0x7f4034873b029e057c3ac876b0f96130c2db818d0d7a166c123885904d2285c3ad819b0302264c38d443980d2006c18185ef0ee5006e034801b06061dcc18086d10bda1dbc42f87670659006e00d86170ee509560a9876a803709543e68423089e19d400d8b5b083e04ac03484390cc217b43b7443980d20a7c17082d10eb21d6c3ee85ed097e10e43b747678f9a01a4179830305f6232c18983150ee61d9c3ad47c380d21f0c19347dd8f9a1f2c02847cd8f9a07f2211c06908460bcc18182fb11961dcc3ad87dd06260c543b3c5d10ecd1ff6270873a8ba30a7c2dd85ad03fa01a43e5824704aa17b42f782e70ede1c6c1ed80b304ae192c42386d70d7a16dc25f85870b0a17443fcc54d107611623eec06908461f0e1818773060217b42f7876f0da223ba211c1fd0f861d643e887510e3602cc21147518fea01a417387710bea17dc3b7885f0ea1108e3e1875901961f2c3e8829f0fea1d6c1238257108e1af42db865310e21c6c17884a708461dca253c5b7097e17b43ee873b09ae167c3b54423897e07f403488810c2e1804452876f06761ccc23c84c30846129c3b547f580d20b443b885e50bea17dc3b9876f0fd327f442f87688403080419247d180d20c9433c87730bda1fd23e1c5a30ee21f4403485e50f851f4637c80690b461dc43e88269031617d43b7885f0ff11f4603485a30ee217d43b7885f00d207f412881670b5e029c3fe877313b603fc3f4873b04fa1f423f4c0650fd11ff62d182548ff317dc3b447f590be1dba3f4cb150ed11d9e3ac864d80d20c0c3b983010bde17b42f286d10ede1dc417088dc8b2b0614276859483fb1d9c32681fc8cd701a43e580cb0506245c3bd86f910021d6c38d892f01e51936335864c8fc7045c0ed846e873f0e8c1cf83768fbb01a4187889f050606842f781810ed11f6658a87d88f631ec43a847d98f621da2335c66b0ecd1f4e41786d108b11d7642f85828cd716843b88069060617dc30b463d82e6279c0c241fd8b421dc20bcc60b0cd618f41b084ab095e07f40bc42558bca1dc200ac25515f22b4c124824b002a2552034c75d00d21d9a3aec5a10eb91f462678b7e8ebb1d742fc87708f9b104437c47cb84ee1be23e2c20f04d11f0e33c87728f6b0a0c32f47af8f2e232a3b4c76900ed1e761548143117d1e5627d84b88ed30464195475186560c9408b82f08b2b0a0c46587b11339079e11982ad03ce161a147c3a5088e1162068c0d501a2123a144c2890b2a0a3a34ec5f10f1d0ebe1c883af00ba1a72386c70d0f3d1d0e12388a88e1b1a2438f46b98bda1ade4e988388d6318042f788368cf70d9c323c41b0e1917ee45a85de8a8f17342d087130052205a237c0e307eb0f4c22943d587a615fa1d4c2830ea21d0a156c283047a1d4419241df8286146c52b41838506061459840e98b7e0ab416288030f4e006439c40b1823201dc2ad8183100d028e22581dc810b02c41a283f5027d018e11a805703e900661668085059a028c34781df01d200640ee80d7130a0164490401982a2018c33d80230ffe00640fa81b50752024c03b41df81461a3c1668aef1132045c485887901d6035c0da81dd08de150441b85fb1071028e05183b30e060772051c0a3059a1a3c1ea40a385f6028c166829903be151a051c0d7014607722a3c2cd0d1e242c2a340a382a2028c33d454782a203dc011867a87ab054451f81f484cf099c2b685470e2d099e3ab82670ef61efa140c6c50c3e1f22130c0a5058a032c2228411038b1954427401f8e2e007c014844282ab17e400fc7bf003e0b7c459401f8f7e168c41c815505020bec40082cb0b4e16a41ea8269030220fc33d81c5003e09820aac7bf0e721e9c57285f70b7217d441b81550c8d197e46589bf00ed191e323865f0b4e1fcc3b9882d09aa208c221465f847a0a0427a892707a612142c284ff011626fc2b446478e2e1044221c5a9103510f60ed873888730f4c1c043d98a3a143421e4011881a135419f849d0f2a128c5418597092a004404f83ef000610e422183d888c713ac3b4445f90b222c41f783f707c60f9405883eb087b04cc25c436b90b222c454b4015802a004c12e426d8bf220e4133c5a108c502d605a843d0c0a01ac35840b587261e0c138879b0542091c065843d0c0a17e440c826d016a1d9c133854d0b3e204c261849111be050c325891d0d721a94202833b09560d7c1b587e709ea197a133c5f10c0a11fc40d40b584da17c440d85f91032181421e82330a6e02d42c185dd07b622d205ac81b0aba155439782ef150a185c1c5845904ca099c043870b016a2c0c41842ef87b601da136c5f91032167c3cd843d0c0a17c42fc88190e9609b406f84cf10360e4c3c182710542091c0658813027a119c2f98491123a1ae432585070d4a0bbc3b3845f0fce13dc1b58aa10461117e20283d308be1cbc35b445f8aaa2d2a177c3930f061e6c15082470be6141c18781cb05de191c2e9426d87261e0c396845f139a167c3b3881304da1c2a3c2c11500ed1dfe1c584568e9b0c2430b4647888e0e2c32346e5883e1b9232cc24100ed0e4e2d383928c8710cc22c461384fe19621f0c5e510310f5e1d2891e8727224c1f088930c26224c1c9874d10be15642fb838b0c862a042f081d511960f5c4fd811908b11da62a98185096d0e4e1c987b30c0a) (ReplayFast.packedGroup 6 0x4f435e86c310b222c431589f700262a1411c860b00f21a14310803906ee0e7c1e546b58c8e1c2a345c88115721a2c23c88ea8d1719cc26685351652168c2d086f50df61c2c57d868b0b3e284c2e9870f00360b44248833f0dfa091c3ce468b8a6a168459486f50b461bec57d870b0c8a19cc266866b0b3e173c3878679067e09ac45146818bf217dc32286fe8ce7156446086730dfd19f617c88ea8cd716b42d787170cd61c4c2ac88c10dfe16b438b85af0ce71814035466b8b5a1c5c33585ad0e2e19cc181864c8ceb103438546738b5a177c38b466b8c020e2a326c6030dfd18e6292853502c514ce299801a8853168421488810eed189e2d789768c4709ec37d42cd846e0b3419445d188921362040c23705ca14dc04083248b8b18e436d85d68ae3002400383388a9f00a4387415982b2006a27cc38d072e116a26cc4d905f22de226cca5f03661a4a262c3d308a912be20887830b4210643be8417095e1ddc260815f0f1d13062f2878c895f17e43c64499893205d42a744a793de006a0d8c1b10035103e26c840f067e21644588b55094d01a601b84d9081e0cfc54983770ce621644588b5500d1129e03483ee866b02742208334885310a43c14473846e006a22fc5a10f05113e29288fc88730b3400d416d844e05b2214c0290df5108e1858294883b0b3448d4413899e2d9448e43b987a6128c47b833b0d15081e4d281c3040e12da1b6c2e50035095612a83418bea1cda12ac73104aa0c462d1871c84ab1bd4141827710a21b1444388df00360b9433c890d075108c62f78032843b26243fb4033922e0ea41418679003e1c5c3d3878f0196087411e826708d20c9439c83011196023c01984bf131209dc42386bd10e9087614186790d620ea210bc0a51211083620d870a83fb1474286885909aa0cfc538845e83ef156411840e5867e10341fb86910d1a18dc42d899712c20514099851d03a2034c07240f184ea032c07841bf89261cf2077c5a103fa1ecc17381bf0fce006c0fb88170b3e0e4c40987830196050c10684c301de06cc08b83d30ba6114c283840515c503be40b859f1026130c1c98783019603bc50885b681df167c40983930f061b1444388df01de1e6a106c2e70fce08342838b290ba611441dc420d8fce167c409801b07261e0c0a1877b0e162da4077879b05522e0420b835281df0b9c33e870305f6217c35a832901de174a0fbc7b3037e1f9c2f6881b0c02057a0dfc01b02f716843d981fd041a167c173817b080a104c12a81b3022e205c2e9845708961ad20bdc74b10260e4c3c180cb09c20b9c32786c50d7a221c45889230f36087440b817b0d02174c33e82fb10be27e20bdc3930f061d2c065864f0d8a221c491879b05ce05ec2838b290ba611440ea81bf0d5221e412081a882f70e4c3c1874b0196193c36288870d7a22c4320813b09c21b9c3e381f7148a0d043858a7910ca01ec10b817a843b1b0431386bd11621b14320813b06d215b410e8515098213e44c681f70c4615341b6857084ab101420981b3022e17b422b838b103508363bd87b283fb1c2c13b85a30f0507de0a184a283af1f8425c419b90c61af442c8419015a212a0b3c1350f29057e20f838b0c2e0534444415382921074237401392c2075a007c3470026003c066408d811a0012091c4c315c2230a034c59707ca2bcc262401b82461dcc2f287710b3e048c3b985e50ee207f4034801b04fe1d6437c80ad01960a0c39d826b0f9a1dac4eb820c829f141c101412383fa01a400d827f0eb21be405682830e7609ac3e681530d8a1af444381230ed6275c26b8b5904ba0f0428385c504061dc2091c14f0ede17d4091414f82a61b14443814f03fa01a400d827f0eb21be413584730eb6292c2cf82b082a701a4181801b04fe1d6406586f905061cec13581fd109e133c26e87330edd053e034801b04fe1d6406586f905061cec13581fd0636053c3b9815f109e054c25f84d7099e13742fb876b0ede10a4384415f853e07f4034801b04fe1d6437c80ad04d61f343628655110e292c3ad82d1059e1dc4222871a82a701a400d827f0eb2032c37c82830e7609ac3e681fd109e193c26b84cf09ba1d843b5876f07a61e820a7c06900360c4414f81fd04fe1d6437c80cb050609ac3e685e50ee20b443ad8a4b108e1af4253859f02d5006e3e68069029e054c3b9801b05e60c0417d88cb0da21d6c32687c30eb20c4c2e8401b82a61dcc00d87610f9a108c09580690fa20a7c2f287f50ee21d6c17087590fba19ac3fe415380d219e437c806902a61d643e5830300361d840fe829f0a3e1fd43a8876b0b3e0bc20a9c6f900d20944181843b0402059c0fe82e10ee211143e68423014e095400d87610f9a108c09581fd09aa0cfc30a83f704fa1a3439d885b132e06120a7c14f02a61d620a7c0690bde1dcc181801b0ec21f34211812b0bee1dc433c82d1053e1d6c30087dd0ede1334399407b89c209f4521401b80361f3421186f900f61ee40a781538b4617dc3b8414f82d617dc091c59f0ee101ee2d7843906d21f34211812b00d20c3c0a7818f04fa133c2db86bb0d8a1af435288870c8222c4134817302462b9c03d81f702be054c3b5849111ee12b4257856f0f020d820afc4390f9a108c09581fd0eb223fc14f87d0829f16bc21c87cd0846113c33a801b0256))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc086800b00360b7403e804506060804530407d80ca1d4c40b80290f76169c41487d70dde1af403e8735088a103c3f787930bee057a03ec81700521eec086800b00fa006a005c0290f76002c053873505be17dc2f2811714d220da005c1cb00521eec032875304fa104428b8045060629840c4818b0aca030c31680c9018e00dc07f87ef00161cd4085815e801709fc03282df00160c8c122808301b91596530827f0596223228bc6bd0187104406187350bd6169c28b40c380521eec16f80c313a5043640b80650ea609f426785af109e1af4458810d12be169c414410d8036205c01487bb021a274a226c30910010196226883500ca17e42fb89d30c7e1eea226c0650a8e245c3dd406580ca11342fb85a110691136310866b00ca1684442411f84221592039c0cb0c99019640b862100ca167c41a85f70cd6274a032c7a30c421c4c032873500e6113433588370b5a193408f878a8cd70a0c18187d88c9b09dc4c486459092213a226c62100e620a43d18283089a019439a8713014e104421f86b10bee23041818679106a1534400826905c216bc31e878b0d4e09dc45b444d80ca1cd415582b316ed07ce2d1883480e70a0c226856b015d0196032883700e617c43dd411f8b462212039c0730ef620d2039c9d300cb1934389866b0c8a205c01487bb00ca01cc44d811f03960b9c41a85f70ce501963898645102e00a43dd83030c9a1c4c322881700521eec16f81f300ca2052322c5a1106a19ac2fb81db0c8919ce18187b08cd719ac41a85470f7617dc08b466b8a8e19343dd887905ce0c144bd464d85061882322c41b0efd18862a387ba836b06d400d41eb83d6006a074c5bf01d21fea2cac4af0df515d654e801a8acf0f4c277858688cf0b4414b442987261e0a1fdc5a510310b9614f82e510fe006a1cfc82b05b7168440942a188220a842d087b2854310442d0881b02be144211bc54105ca08dc53a8a1284b717c437f420d807a23b401e85a11422083437f859f0e1e0b6c37b84d707f60a841cf803d0dfe08e436e870b13860284382871104b508e637b84d70e1600f4508866b04721c5c33c8ab904d609fc2db86fb0d7a22c447b85070ba6080c50d894287f727fc1cf42db841a1bfc01e828305b619e412d42db841a1bfc3bd86f5122e1bf411e859f0e1e1684385803d05c20b9437d801b0166050c3a186530ca221c442d895d0e0a249c47b85070bde2b54434871685430b4447a86fc84b717bc38b42398bde00f2106c605007907ce3b18746815f1654400403d815e00f438986450bda1c5a057c03d0c9a1c4a046c48b042201da01ec0130e2e17c437f808d0b461bec11c82d10dfa091c14f8a130036167c3878143007a1bdc4e184d7124624743258651080a216c05783d308a603c424888c309060fa40f940f187a613a423b40af80261c5c2f886ff011a168c37d803d138608e416886fd1426006c37b8923108e1af438280f103e500f600987170be21bfc04685a30df6284c00d859f0e1e050c11c82d10dfa091c14f803d11be194442d80af0e0a135448e840d03e7168438540af8be21bfc11e84850a0e23dc493403d80261c5c2f886ff047a09ac057832b007a05be3d78594815f004c38b85f105b61bfa01ec70500261c5c2f886ff011a284c2d1859f04d61bec150823d00361c3c0a1823905a21bf417386f5053e1b74380845908a60cac17988cb00f202bc10683fb0ace061427581f3007a05bc0d0420d80261c5c2f886ff011a168c37d8a130036167c3878143132e0832057c2470d321a8c32b8887035e02bc12d42db8232197a150c3db0cbd08e600987170be21bfc04685a30df6032c509801b0ba6167c283870f02861684385823907a61c140e382658752270a11cc08d0ba614d400987170be21bfc2d186fb1426006c2cf870f169223ac283823907521bdc4e18493080a1b3a11cc0130e2e17c437f82ad011a174c2d0870b00261c5c2f886ff0b461bec509801b0b3e1c3c0a185070196270c0e383530e09023604684670a4a004c38b85f10dfe173c42f85830aae1b440fbc32904ca0cb2046c3d30e0a0f7c0a4870b03661bd421980130e2e17c437f840d0b5a168c2cf85cf0df61c3c57d833f09aa0fdc42c86bd0b6e11a44e140138472167c38780130a0e14d429b8525003623ac1d2891f092216842d184290b5e130c2ed81430aea127c3e986731162015444e4013811a0f4c009408d8b3e1c3c15081f7098616bc2d186fb0ba616842ea86730b0e08ac04642a18b3e0e2c48f85db0bbe15342bc85730b421c2c2d182a0811b0a7c38589ff13862474046824704061bf405982db0de9023638587170c421c141e9808d097e16dc339c2390dd1188649e840d0a76193c37b408d8e2e0f4c2c3838b0c2e107c04644ab883e0e02233c4470cf90a8645a83db0b0e0c0c18486fd05421214009c0130e090a8638784910dfe1bec1508247019612fc1ed86f713fe119c32586510d4a216c255899709420d7c382833b082610141bd80870009182e1c587d280271a0438a8013073f168c37d4239888e0be424488ea80271a0438a80130b3e1c3a01cc40d0caa24f2009c6810e2a1a2c37f860506d219cc1b38013067e1ad2009c49b0d021c5434586ff04e218141b4867306ce13342b686dd0e021684385840d134624f44ff8147026a) (q (ReplayFast.packedGroup 6 0x4f4569825d023a146c05287a700321ce2027c04f013220e400f809b0eae17e43df80450d7a20b407f80a308660d9426b827f0c2615d4572813b0a361f92051c0a30e72110c02780991072007c04d8757008a1af441680ff0fbe1bcc222840f151d028e04c88390bf205e204dc09910722d8c11e8099107205543c780e904ee032c00f882d009e03fc1568283065605bc17d87f30ebe1e9c0ef886301ba1b143f68738803f007c051404d85f6081a00fc099107200a420887bf009a029c04d801f0f1e09dc2f182610c5a138426682bc813702c402780ff151d0136058804f01fe2a3c39c80290f7e104404c883906d206743c780cb04ee02b404d8653108e18c435e804d01e60af63ab8267847a0a0c307409b81d221bc04d87a70eae0bec09a41d3889611620cec02902f30d943df401f803e1d5c208809910720114362827d077902c602781790f7e02c41a841798052042421e881a8163026441c830f08d6028e2d2881a813314a42b685a1103614f43ab804f04ce1ce408487bf02160ab42b685a1103614f43ab801f0f1e09dc02782670e7204243df829f05a2147c3d387f300e6130c493405b8132031a027c04f0f1e028c2fb805a8147013c3c785a9009e1e3c40d80290f7e028c1b287388147013c3c7801f0eae15b429e8839008a1b1430f841104fa28c2027c04f01d220e4133873905561e9c15b87bf0ada168440d853d122e1d5a027c04f0e92013c4b582670e72028c3ab804f033a09dc0588a230ca502c64c489170f4d028e0278277019617dc41c82670e7202942cf882d027a074c198409b84ba21bc051404f833a09dc2b6804f103600a405687bf01361d5c29e8839008a1b1435e88870bc623fc5258739014704dc00c87a68137013c40d80290f7e067413b80cb013620b428f87f30146211c35e85b709860d4a051c277105a147c3f984f507a600a43df823d015a23fc0bc81430a2e20e204dc04f103600a43df823d015a0af43d383190146026c21c82ac81470c6415e87a7009e206c01487bf047a13c411180ad033a09dc0658653108e18c443886bd130616dc49e836f0b3e02c41fb88390866111439c86650146203a18cc2bd0f4e13c4027881b00521efc11e80ad033a09dc3f983d3090a1614283852f0a4620e41ac808b0ad219941078739088a209c18c812b145a262a1acc7f3009e206c01489270f7d0af6027881b015a067413b8a251495028e1ed843701461162111c3750579013e02785c0826b08f4278828304521da204dc19d04ee032c12e812b013604dc31887570d8603cc0c1409b898e03343ab802f050612d2027c0cb01361fcc13b88630d7a22c4362888709aa126c20d8135025604f40a1826d009e1d5c0c487bf09d61684248883902f20294111873906760d6406e8633093905e613b886f0e0a1e9c39c82cf055904d657c813504b9013e065809b0fe609dc43186c5110e126c095813d02861d5c0c4826d0f7e013c1ba817903ba091444b850303da10e406e821d0e7105e620d84210896115c368840306ce1a52027c41b0b0e091411a804f0d9e077209ac33b0445026e1f3819d04ee032c3ef86f306d21694416834b098612442db86bb0d8a1af435288871162026c00a813d026a051c0bc4223812e029421e83f8833b104440d85a50822206c2d0883909a61d7c20b841110360d2c416849109860f4c202826d0f7e1f8c42f87390e0a192c32888470d4a216c35e804d0eae13d424287970b0a141c03b854d041e23dc24e86270256050c19d835f033a088a382c82d04ee097410e8909027a1824141875689a71d7c20b84111036029439c87e304ce134a0d3c80f0232069a380c51b104d1bf6014820c8df31c5401488188ddf1c1401487e68ddb01943a9454f81961bfc02a8862813f0f9404f83f0859b00a437a4237846e204a055c3450156255a11bc54f0f6d006e11b801a840f0b3400d40818102006a0b6c16d0035072e0e5820683cf079c00d40ef839603ba1d7c3af003516f62de801a8033006400d42b183960ac2312c62500351826304801a8dd31ca400d46dd8dda006a031c06300350b4e169801a8db71c1c00d46bf90d6006a35ac8d5003501b6036801a8d1f282400d468b8f56006a2fec5fd00351a064f5801a882b105400d441d883a006a104c1cb041119f60e5880a8ce724c400d42238446006a230c461003519ae599801a8c9b273400d4635924a006a151c1cb054505460a8801a8acb2bac00d454983962aaa10fc1cb043d1506347801a8a7f284c00d45398d7e006a29bc9cf0035089e113801a8a5b281c00d452b8c6a006a293c8d10035145e467801a80b3016400d405780ae006a0dbc1b7003507660ec801a844b089400d41bb8376006a0f4c1e900350c8e296801a85e314ac00d42ed8396152202fc05f003506e60dc801a85d30bb400d422f845e006a0b4c1cb02d1019e0e580668487072c12141c38396070a0f7c1ef003507c60f8801a80bb017400d42e38a7e006a16ec541003505ae0e5816a83db07b400d41f583ea006a16cc84500350b5e0e582f0848b149c00d42358a72006a119c5370035086e16c801a82af055c00d416582ca006a0c4c2330035043611a801a81bb0b8c00d40c385ae006a041c2e9003501f616e801a80171c4c00581f2806b00d410d400b902e00a43dd80650ea6) (ReplayFast.packedGroup 6 0x4c00185ad007a20cc053827d0b6e1b1435e888710b20fc42cd85a30d2e0b941e080730136167c51a408b8b460904009828f06ea0af439e823d0b0e160c275808b0ad2083c2da42bd851e0904594801b090e0b4415e873f007a01cc2d0874a857b167c0098003047a121415e85ad007a087442386bd0b6e0b362d08510851f28cc34b828f057b09dc01e428f847a09042428945000e002400980030b5a0a3c01e883301e61b1435e888710b20af416882e710c2262400d42bd847a12144a285bf0ba6167c21984d902921cbc2c780a712a10a3e0048007067220f2120c013000616b429a8009000e00f4419828f048214d40038009067215b452982330a0e20f4519813b0b461b2c227823912390a3e29a827704fa1a5c51982e10559090629a8007001220cc2b68a530466141c1208143050f168c34b40138716004a11cc18d015d004e00982390fa6125c2ef40138b96004a0e2c0a704ee0b040e2401384720af4009860a834b01cc39f401380260af411c82870da20a3c0d285a30b4212242df82f909b21cbc00480070d2e28cc13b82fd047a121429d858f128a19fc4d18073028614dc34442bd857a08e20d2c239034a0af61ed88890c2d069615e80130472168c2d08489050e1b44147860b05f21cbc34b8945034a167c2c742bd8dca08e2143c22d135109b63a080290e95099626182418b5e2b8a11cc38b04720f6c2fd42398c2e12242df88b500e2090411c84590f0a09942d987b284cb0c2400d8013123e167c3db84c304ab1e44039824d8b461dda120c241005200f2120c3090b4202d211cc44705f22562118c6ef0f5902d605a87b283cb1ddc0f287bc843f037c2e8420b8f1a2b0c3aa42078432087c3dd41b18d6a055c0f5419d833a06c20fec5f70ea9077e3238002833b06743a585a116bd07762f88002833b06740d8c74105c21d542fb81a7071609fc1818a610bc2083c03b8769048217d437641a78bca000a0cec0290ded00460fe8010830f0f4c2f4418382861c020b7c8491211055606582751281053e0598908823b006c16781e281bb037400d40af856a0b0400fc0ef0035006630086ec801f076c00d4003823a003c3d380030eae053c3c7826d0f7e1dec00d87171312211c35e850f00061d5c38b814f0f1e09dc00f86ed0506032c42784db099202bc3f9400f80061d5c08e891704da1efa001c16f04da003c3d380030e2e007c15086b6801f053c3c78247023a053c3c782750196167c2d08717105a206c09e84d70319000e0a7878f04da1efc13a800f0196006417d843900361c5c296801f014a20dc35c84dd0b3e16842db882d10361b1435e88870c3e21644588a7b0005003e38b8155001e006c13687bf029e1e3c09b80cb0e2e09cc00f88370306206c35c84dd05ce278c0c6884f0ba6167c2cc86bd0a0e2c044164183906e168435c400f8e2e007c41b86b9029e1e3c13980a500ea211c35e801f106e032c26e884f0a1d000e0a7878f014a137413a87df0de604f443282590b32092436c849f0942000c28385010a26199c21281dd090e060c23684170216003a0c1c40901661f820bcc0e301e20fd20b7c71702ab007c358414f8b46047209fc1170035047641c89d3003e1c5a074c689027a238204cc5410651020636882068037026400d85e50e71006e00d872d0b421cdc2fb8080816313d4494409981321cda040c38b1102020204dc1a70cc1026600d890281031c8400d872d0bf2168439b401b81021cdc2fa80990e6a020439b801b0bca1f0439c40818036026c04088510d8a221c2d1871d059a1c840c187190dea167c20880ad0e621b1c10184d70a0e0e52051c51d09710206040809b04d6006c48b844d11b5026e04c871f0b461c742cf87310036279442886c50c3e026c38c82550e6a1bd420880ad04cd026e4f282470196135c09e818d0de9006e00d8098808b0624242401b80361cdc2f28739008a006c4874045808a1cd400d834081031bd413e8718808b011438e827f06061fa2022c01b0e6e020438f85f70bca0112040c9e510a21b14443801b04a20f9c1438247030d006e2cf801b122e168c38e801b05a2026c39a873107ce1c64363827510a21af445888f70a0e174c21982fb01020be420489d10781020616888510d7a22c447b85070ba6275422e86930a121a7a00dc09b0e6a1cc426185af0e3e006c38c86f505060204051871c810309dc123818d0256050c04081b08147006c38c809b0e6a0c3c52082310559006e480809b0e6a1cc426180a30e721c7c0588ab9110214fc00d842b0d25028e0c7871f01361cd439884c30b5e0f9c05185ef01620db42d1871d04720994123818c81631cc405185a30e3a09d412382a91239028e09e83108003124435e88b1027e216435d86a50d82167451c8a45049a05d409783e312ae0e8c50680010a420e24356409b81361c6412a89170e3d026e398809b0e4e1bd40d2831081370da437a818f0ada1cc426185af0e461b7c208827d0b6e1aec35e86a51162132c1b6809b0e722b2c24c80a30e3e0b4c38e86c7015a053c50e40a396aa12442dd824f1561026e39884c30b5e19e4105827f0e3e1c7412386c7031902661668720809f08bc30440458c7e1ce200fc01f01321d2200fc0991072007c416809b0eae09f426b80450d8a1af444388b10bf21efc027878f01d2))) (q (q (ReplayFast.packedGroup 6 0xe5a048c007088e112c21880a301b1004e07780ed000e111c2d081d301fe112c21880a30036004c00185ad007a0404135809101b1040628885a3016a2dfa077c0ed000e111c0e9801f0b3e12fc57f847681db001c22383d301a3112c36940b5814e02943c140ab8c8a23fa051c007088e007c17381170ba6074c1ed857d11960ca2048c01f05a2026a028c7870b2a06fa00fc03d000e111c22584310b46004c00185ad0b3e014432680d70122106c20f80a3003e02d414f82a30ba61ddc3d6850700aa066a048c007088e112c218845708aa100c3c280ed07a60d9c2ad818b0ba615ec25b4051800e111c22580910026000c00384470b3e168400f801b0b46107c05582330ba6040414f85f100a21eb402a851e8157028c15d82c10eed028e20f8003003e014402a81010be2147c3d6409188ae122c08d40518d3a1dda020c3d30b09001e00386390b42168c0038013000604040208411007901060038013000617c4028816306ea0104048874109d608ac2c34091800e167c00980030be21ddc02885890ba60a7c00f84d716ca055409e80a304062474055821b039101460098003000e167c00f804101de04042f887ad09aa103406885d3053e02442d184eb01461ddc3a0868b16ca04f4028879081a3004c00180070b3e010407781010be21eb4206801f09aa154c0d985a301461ddc34585fd078e1e443a0824716ca2322008c40d10b222c40084091800e167c0098003008203bc08085f1003e1eb426a855311ce160404881ff03b2090c05182d502fe070a020c59f0b460102022c14507b101060098003000e054c29285a1003e130c0a481530a4a001c02085a1032a174c0d9804501a206ec57e40d18026000c00f84c301a217c41e38776832b004c001801f09860a7c0ca8045043603420cac0130006007c261814882a701041e980130006001c0b185890a6a174c102829f097e13d42d080d10436052608080a38006007c2f880a30eed03460098003003e124405a85f10f221ddc3a0824704ea028c09e80ab08260e14325865110b60522020c0130006001c02085a10201010600380130006054c0b1853506ea081427b8aff0be2007c3d680d10eee14d42c485d305d60dd40ca804107fa1162020c0130b12174c1758040832b0dd429a80130b120e1c020c22b0082046a0a9c01300062bfc29285a1003e04042f887ad049a0346009840d067e028c055801b016603442e9843307ee216435e854e81a3086c15e8790815706cc32640a3800616b40a1803d00aa06b200fc5f10f6d001e00f856d000e028c26186290012184442f85668147167c003801f014602ac3a7835316e102ae003801f0146135c26a83530e89028e25f859f0012054c5b8874509aa1d3a004c4c3099e1d3a003c01f0ada028c14680ab0a6a294c0048007066e1354355866c8157028c146823d003e12fc04585870b3e0dd42c784d51289028e00f856d099a130c308808b0b3e1faa00fc0130006007c27d85250b42065400d85ad03ee0a7c168836d007a097c051808b0b3e1444055827710e60872055c5a10116168c21487790dc21dd43be8787014e039421982830cbe0f6c08c845907fa114a051c013000600f412f81f706da0b4414f85ad032a006c29285a10b4613ec2df856d14e60a3c068873d08521de437084af0eea213c2dd86bb0d7a216414388d70276213c35e88b110b2124424980ab0002093c05140d187a60da40098003007a16b42df8afb034a04dc03a81ad0c96194437387c70f36195c35289710b76091c01a885f0ace160c1cf854d092217cc258851d05ee03420d2c1a50e950a3e2d6801b0a2216dc3628887051e2bec4c480750e7d0a3e30f851100361cf421483bb0ef90a2e09d89a284bf07dc1b682d10026000c2d68195003616842d1828d01de29cc2cf85110b6e1b1435e888710b222c410e873d08521df43c380a7027628520fbc85f0a4a174c0fb82418da20f7c543419583660b9c5a4414989060fa425040ef87a613a412f408b847a121200fc013000616b4120808b032a09ac00f814901de167c2e982d105c20b9c18d831d0d2e1e1c38e87790dc21dd41ce8375070e04ec2dd84590b06101401e84710a9a16dc35d86c50d7a1b5c32088591162175c01a8a8905ea0bdc247828708361e0a143c0a7084d052629f80ef85f20a1a00fc19504d6022c1208013000616b400f853f0b3e0be40a4858f027a0a2a00fc2410b7e007c14f82c109b2174a00fc08b026e065413582410026000c2d6801f01de0a2e01e81ad8822213c056820281df0c3c07781490b3e174c168870c803f022c09b819504d6091c48e8405007a091c0458137032a09ac00980030b5a0c3c0c6801f032a022c120807307da05242e9831d035905260a4872e835b0e1c22983d31289065604582410026000c2d6828f05f20dd42438b290b3e0b4400d803d04fa065410e88470d7a16dc20283870da20c5418f87c50b0506560098003007a09f42cf82e105a214fc2d687870eea16542dd85b70d761b5c0ca82f306260c543fc858281a30a2c4b281ad01a1065613e8013000616b42db86c50c8204ec1348173032a08542c1820f0ed10a3e04582410012001c147859f0a7e174c2c7829f05a20b8409d88610d2e091c13a883312390af6039803c851f052439785bf09b210cc00380090116) (ReplayFast.packedGroup 6 0x1be17e806e816f0b94041c027000501fe001811f05ed01be080895880bb122c03b40258bea17942fb87bb0612000c15d82ef0dfe17942fa87bb0612000c15c82bb0bee01dc0128115008701bc22c830312b1009603c85e50bea1eec1848003055e00943d684cd060a06c420685af05ee0bcc2a685f70f52111405382610eee169c3db833f09220fdc343868d10b2195c352861d10b61af4256854b093a24f40b9812b0a0e170c28d85190a1609ac13c80b7113e06fc017807f0f220ddc0f783cb03561a0c14480d5091900962f285f50f760c2400182af05720aec2a682f7060a06c42fb85bf06d20f4c03b807900ba2564037808303b2010c27a83d3083e11541c081e5094a2b1401289f081071bfc0538445082216bc3a08279099e16dc35d86c50d7a06fc352863710b21e441598a9107e2165c15b406f822a0bfc22c405d8bca17dc18485f50f76000c15d805d0e8213d41e980770456010c12f84aa80bb0c140d885f50f7617941848003057617dc37f8411055e16bc15c82f7099e09f42db81bf0d761b1435e80770d4a18dc320805d0b4e13bc1a68531039204ac16b405d80f21e442dc88b10a9a06c42df87a90dc61edc2d5849116aa257c12784ad044e08d402e817702ea1b74306829f010601bc2228882861b08ac4c343058bea1eec2fb85e506120c1400182b912b2106c25443058842030c20d830486170aec17a43098bee03b2182c00309160aec03b42d796ca17d431083d30ace08540cc802f0955037e06f845c8237037c08d40f781be0b5a06dc0df01b5006e07b801a81f303e400d40838106006a174c2e90035045608a801a836706cc00d43038642006a17fc4490035016602c801a81eb03d400d405f80be006a05cc0b90035044e089801a859f0b3c00d42e785ce006a16fc2df00350186030801a85fb119400d40d781ae006a075c0eb00350be62ea85688007176c00142f78bbe000a17ac5dd00050bae2f0800285cb157c00142d98616000a16ac30500050b4e1868002859b158400142cb85fe000a15ec30300050aee2ae80028573155400142af8ab2000a072c2af01c90ade01684b0835b032c0d641c58822071215ac2c710450a9e13a839485471034425404b84ea012a0cdc0cb033502f627080bc8523106452b40e7887e039a147c34b06a5098613b8260851b106426340f38b5e03ca139c27d066109c605985e2833f09dc0cf426f84ee147a11fc27d14f101d61398074816308fc05841f789c610da0eec4390829076e00f829083b308fc56a41538936054a0e4c4ef165d06ee03285628123106404841b183861eca0d3c5830afe08ac27b4151800e002c3c541098f0a006a07dc74d0005007e01481c30b4a007a061c3a50005007e01481c3061e17e430185470c0a007c061840508321fc40d881dc81870c3c0c386030a8e181400f8109003600a40e181db0bf209bc06580c3108e1af443181550b6e17c43f88755097e000c1e9846f11d21e12061c30f030e180c2a38605003e17e413780cb0186218c0aa85b70be21fc43aa84bf098607dc00140c381f6030c137818710f616644be8097061e180c2a38605003e042400d80290386076c0a185f901961af4458841b07f20cec250812309aa0d2c3f840c3830e18142fc81dd034e042400d80290386076c0dd87a501860544359868103b21e120ddc5f903ba069c084801b0052070c07d82470b9a06ec3f88407027a1d5433d83d70aca1b6a0ddc1db01c60f4c262846f074a1e1411385651351069e01485a10385061e18785f90c061814415801f10510426084830f030e180c4148605003d061e0d38109814a00a40e1826f01960c3c2fc86030c0a17c42a38003003e04244be88470d7a218c3f880e30361042618786050c06151c00f85f1000617e408480a50052070c13780cb037607243aa8189125a218c2db87f10986061a0e4c0fb027a2d840aa41bb880a106404881b18bf217341c58489098a12a42108a5e834f17e4415416d8392000a07dc1a7056e006c187839b05720ad437c816d02a20a3414f86b300be03ec34082a70b7a2d742b282d904e105b614f82b700360c3c1cd82b9056a054437c828d0d66017c15383e704a20f140dd81b102da2d72146c0b90d6509c6339868f16ad080613f82010875097e1ba8b0e81cf029c08580e6843f070c2fb821e84871bf40e1421f80521c520abc6b500ae055c0fa421b84e2188a102c479000507fe061801a83ef1ccc1e985d9123d07660da842283930c2429641c38bf220640d3c1a7061e06f20dfc309000506f63018620834f1814003406b80d6000a0bdc0a5015a05ec00d4075814a01d20cac5ef0bca001c41540fd81fa006a0c5c8cb06260f6c2c3416b883e112c002415f84fe12020a9c61115b620d20a4c0070981045e2fb87f08203114400d40ef843e006a06cc4e115da02fe00387f081370b2c04d4091859a1fc405f80030122036205fc2cd017d03b61c581a681b317e43d640bf8bca1fc2051c18b096d024620c8417080a0e2c04885110c8e0d9c05180bf08420d0c4a240bf8916115c44486d10ac21782051c55f08fd024620b815e80cf1be43de404b89ba0eda013c38b0005004e381801a800f028c003838f088e007c29f801307b6019c2cf85a101da0d542d180bf01220b440f1891700ee06f40b5804b004e)) (q (ReplayFast.packedGroup 6 0x1ef426185af0b6e1b14443814f0f1a1d742f887bd05f2083c108843a8023001c24d87db0de210cc05a8819008a0abc2a985ad0be21ef40778011051e1fc2008c4d5081a004444e4045800e02d440c849b0fb61bc401c8433010616b411a87f1048a1354206833f0b6e1af442c88b107de0fdc1f183e5008a0faa05ac0070686108452f80b7000e0d0c2108a5f0aa600e42f887bd01da001c38a80070686108452f85ad0072154c11a87f10276218c3628641016a01ec10a81730b060f2406c84bc81db1d54275889681b31fc41af81970e2902d609d80070fe208fc38a4039800e02d406c812f000e036438a80d9000e05ac0078819007215942b6815310560ecc52f84ff02c2052c3aa813b09ae02d42d680ed0a0e104424986cb04b606343c6416b807203642b280070ada054c41583b314be13fc0b0814b0eaa04ec26b8507138e16a43c6871500ea194442d83b882c3001c01c80d90ada054c4158565016a03b428384330fe20914007816104621e34160814305221c520b0c007025f17c43de40d98bca02d2066c85f136100e617f8421016a16b407685070866001c2b680cd07c20ec411d85e50462091438a878d0a6600e405381c50582036445b87550c5a099a066c421016a001c1f080b50be2001c11d80cd0e2a11ac12886fa819b0f4c17f80b501da141c21980a70386052c0668585045a0582066c4110bca001c3aa86f107a60da42d684bf09d213bc2db882b0d761b1435e826502d61a9430f885916aa04bc07f80cd07e2064419941c381da02d421984110bca0bfc05383d30b5a001c2b9821b0f1a070c2ad841f02d603fc51e86910d8a0fc41fb85b70b360cec2618195070214cc01782c11315070e1e981618da205aa0aec029038502d600380b5084207a404180b508561084003821b06a2079205ac083043615dc27f8573016a0f4c1d9800714be26c434b80e303aa058423540f585a60bd205ac3b301ea148c05a815d004e0bac15e816282bb02d42158002816b03d429980ed000e15b410d82af06ce00e405a8523076605740ef81d482bb10ac2108351036100e63f881530f1a0bfc1608038816b0abc10d80f5058a148c29980ed0766141c05a82b30d2d02d649e86bd081a0f9c17f82710bd602d437d40f581da0ecc2838433000e057412280f50fd6204c206808309fe086c157858f0f0e24f417f82710d7903d61528aff09aa2dc415780f50e890a96041815d054a1f9c00384330a0e03b4122821b058b1df4159c5f908d50a9600384330a0e03b40ae8245054a024433a42a581da141c219827b0b6e1b1435e888711621b34159833f085206c4152849f028618942158350854b03b428384330b32164443e82a485671b34458850708660dac24e84a3085216440a182a58b92189416282fe84f7162c2c680cb08520cfc45e42458fe220ac40c84d5081a0cfc1b586bd0b6e162c2c688bc82bb10841d9815d048a15c40ef415d800e0ecc0ae82ec807310cc21082ff103202cc01c425187a6086c12884ef054909462d483b3000e08dc0af867d138e0b7a118c251046216a421442318b4e096c57f83e70762096c2d880ed0a0e001c2db85e50d7a08c4415425b8766001c2d4825b0732271c1a5425b84b6138c1d9800705da08da12dc27f04360a942be83df07b6244a11dc25b00521b5210dc00704360ecc27f85a705d9086e10d823780fa057a10dc533043508c63cc87f08437001c27f80ed0766141c21981630856108417f8393046e07a437f87bd0bca0abc17b85af098606fc42787910d7a0acc2dc8b2283d317e437c4189827e0b7c196417d85aa01da0a5c4f507a6224207ac4eb00060eac31d40ed862609ac1d98007029603b42318129031215dc1c182ec81db001c07a83b301da148c0b184210b4e086a076c3130b5e03b400380f502fa052c13583b30a0e08ec261827b02c60bb42108189036207a42a68573034218f435388b112c22aa4118427b800e05f427f81e884771c3c13d87b683d3179400140ed800e03d4076817d8cee1ef2094c4eb030a068207ac313055a09ac0a58341062a232c1ed800705f603d411e8353076604a40be823a81eb08f41d98b270d9213c407a81e901ee19f42d489c6847717943594129847a09ac11d81a109e2179438a86b304ee1e342ba812905d90d0611e832b02321ed20a5c31304d6052c11e834106a70af41958769079a0aec1754341800e0d0413b85e50626001c58c878c8683179438a414b8766001c0a584210682058a0aec4ff0105052e18983b3000e086c0a5815d05da0d0627f83410105086e10d81e4868317c436a4313862606760ce827886270d044e180070df609e40af807d0b4e19f2180c8cb06020c4c1ed82f90b090d4615e82f68683270c1d980070682271c1a886fb069609e21a8c27d033a09b21a5c2df02bd0d064e18279033a16a437d419d94e609f40ce815e86730c6c19bc2af06630af417a4321867e04ec30a431f86f20d741bf431d85ce04042e9431b8bde001a18cc2e705fa174a188c433087e0c2617385d2860b13a449442ef8f76001c3de42d7804e115a07cc05901f10a6e423885911e2096212fc5f50bca1eec157823589d20f52113c6c50d7a221c458801483df16840d841ab804e115206ac39901a9047e0df82f4822b07fc0dc86bf01ae0a6a06ac0db0cd5) (ReplayFast.packedGroup 6 0x174c283865b0646066c5ac80c300fe1eb4095800309da0b342a686b500ee18f40d14041897e130c26a82af00821eb2046c18102c1020e15785fc800b001437b826d011a001404186f704da17d403486ec82370c8c5194005832a001408d80830b42180c0348834832b17e4002414b89fa154208dc005005306c401481038bf206da002c279000900f628d833f168e164445e40058012020c01e80050b461ef2002c00901061bfc00281b1140601a6013841b095205940b1842108ae122c08d4005888a029c2fa87bb004e1ea437180690f5a0f4c20f845500720012034c411006e103c081400589ae10442fa87bb0f521b8c03487ad07a6001407f892d109e16bc12f406980d2103c1e4862d000a03fc146403d8eee2d9401287bd007a02940f780b5882204f426b81550d8a080c4438507054d020e13c80830e821bdc00f826d0b521cf2046c5a10ea9020e04185f9036e007c014808d000e02d2046c1bd010700240ca86ff02961ef400381b30b46081c3bb80cb0172009c04187ad05ee107c046414b8dfe00240ca8a03032e003c0a583d301c606aa0a5c6ff1406065c28d85bf0276052c2d48776832f15b428d81b10822124c15781970f5a13a43b641978a36104424984d7027600dc19f81c70946162c13d86a30d420dcc22086410c560d8c01a83770cd21a141e54195832a065c0d885a10b5217e43c6801f036f00f438a419787ce00a401e85f900cd065600484d70dfe05fc0d982e90542168c2e985a10eee141c0d880cb027a0646365818c82ff00943de41658572020a05bc0b700ed052e37f87ad01220a44132839b055e047a02bc2d90615002602b800882830c140a5404f8506013a004c009105617940c8411d827e0af4141876480af00242fb882a8037016407e801b01ae116c29c8057037213e2004c1650f0e00243db801f0e1d002608e85ef023a00241a88601040a1842098c2bd06620d44141846900660b345008324823b001c41485ed03c902ae06580aa809710bc2a080f902fa0ca2004c5a1102605940ca84fb0f0e032c3e786eb0e1e084c13b8411009620a4003831102fe00244d581310282047442786bd0caa21641548b530fc20fdc3cf84b90d520cf40ec87ea823b012c414817f02ca1e1c409870f001226ac11e8007023a0652004c339000e05943c38277032a06b42f784bf00120ae444b417f809620a400388130e1e05943c38277032a0e641c8836d0a7e11cc06f80d5025606b408ec5ef097e0ae42c040d588e607b40fa81b700b201da025c601009606cc184404b8ada204c387841102ca1e1c0ca80d50ba60a7c1b682d10f3e091c039804b097e15ac2f6874f05ca05fc08e40d58e1e06540b287870866173c0cb81c5055603543cf41c58e1e10cc2e7856d102610440b2878704ee084c06586550b6e22ec1d4874e832f15b440981650f0e065406581c5097e22ec2b585ed0e9e0b940bf82f50a0a0b2c0e5419585b606542c7831902ca1e1c065819703ca10fc3008829067207a4387827700e607140d6879f087214fc239812b076a07d20f4c4bf001224dc57f41e5804e0d420cbc5ef000e17b44144195832a08141a841958bde001c41485ed030f030c1a84165830e1edc0cb882b05c2065400388290bda05c2036c06d06b605920cac1950c0220a20cac195032e20ac0c387b703bf0b840b841c3827e23ea0ccc07702260ca20cbc5e50bee0646013818706a21eda0b8c2bd040105ae089807682cb0c9419382250da105861698268816f0b6405b415f87ba160a0a7c2bd05720bd20a5c17d01d904be2708320824f00e42a2411d85ea082428240b9806e09f443188c70fa9015e02b83b3074e150c0fa403f80b2043415e87150a5a04540b880d70d66297c01f87f100c628bc05c83c301f9018e0b282e300c500fe01f83d1012503b615782f481b3032c4ba40b7836a0a52042c71504ee1f22022c4db0fe2132425f812709ba1d5426481848023001c01c8715033a00441e980451032107c1a1842110be297c1208005010a02d6449878c8023001c38a819d002216bc3aa813b09ae126c01c87f109ee0244145864f006e206436283430842003c443864114be01d40cc878d042a057c13f824103160caa042c0070e2a06743aa849b010a003c40c8a2f008a1fc2042c0070e2a067400884910eaa04ec26b8039075602142d6839908660b0403a80a50c96194c32888470d4a186c4b886bd006a03cc42f85830a9a140c15b8a910f4a0bec55a408585721d72022c41f000e0f9c02283910732271c1e98011093600e405a80b706be0364045808481b3001c03340b587ce0f4c00384f5016a0d7c0338085810a192c42f86a50b06153431340b5800e13d43aa83d30922130c2d780b50f7a021442386bd109e1c52042c0850eb902d609d83d3043202d43c485b6810b001c3aa8503057217c43de834b0f1a248c08e87a4808b0f9c1e980110922001c26185af093603bc02280b50b6e1aec36286a5110e053c3c680850a9a189c1af841f016e13d42bc875502761e2410c87bd04fe0d4a05bc9b7063d02162198039016a001c07780110b5e130c2db86bd10b2027c45883d30fb61bc42bf858309ea08543aa813b092602145448ae70a3a05d425c8b7b014e1c5205ac0070169011607783d30022001c01c8045016b104438a40458be2)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c57d808301b204f408580878d8a1af4443861f116221941538259154e11b42cc8249129101be00480330032000c00a805506da0af4106835104fa02d434d877d0c0208143c5885f0a7e02c419480df00ee021c1e783ad08010066001801500aa0db4004820d02621cf40378339003101be1a8836d02620af426181a508ce081406d4033802a0154001800900662064204878d01961f6c378830f0e2a09dc01684d7027a0254055818d068a016e12386d9059100b606e8755045e0a0c016404b855e11cc0a04033802a0154004803300b601bc15e8351007a03ec025826b041a023c05a81d505ba0c62025c0dd0202012a047ca4906321a5a037c0dd0a8200b202dc00314220024019805500b61e0c041813d04ca141c18c831d03aa18040a7881680b7002402a80150006016c300878b04660c6418e814f0d2d016e04180b5041900ce02a80150066016c15e8351007a03ec037810105fa28ca037c0dd0ba6012c08d405b81ba04c2019c0031422015400a800900661cf43a586f700de04ac00c80dd046611cc05880d701aa0c6418e811103d900ce06e8032809705ac02540158006180400185f700b6015400a81df10690056047801500aa0ce438a827d0006105c004813b00b6009c3f8803701420b7c08582bd087605cc30c807a814301540b8805b8006016c028805b002a015400183390c021e2a04fc2af0eaa1fc411e814080b7016c0658009002a0154001808f04ea17dc38a82730d8a221c46f87a5059603b44cd408f802a015400183370031016e00a80550672002400185a10106016c300808d8e2602d440b408384ee083202dc01500aa0ce408a86ec804f0abc42f8140802b01540018009002a028404185f71336009c37887150fb6016c30987a480b709f408584170b5e09cc362861f154e1af442c84930a1a147435d813b024604b404f8abd00b6181a041c0090142005402a80030032009c48285f70eaa08f414284c30bee0af421d808d065601dc047808303b2141c05740838fe2020c2d48392815f16bc2618aa9061a04ac2a688f710ce18f2016c325005a0cb2050c01503be0152016c11302f9005602a80030012005401680518bee1e32016c5af098618042fb871504ee21d4362888711be1e9410b8057106900562d780090986124402a8003005a063c00a86e10ef2165437d860104fa09cc3c580510d761b1435e85070a3a1434352861f10b202840858aa706621534256817508be027e21f80a7013e075a050c319063a168434b842905720bd414580a10ef9005602a830f000600241068275027616bc2618491016a0054139402d80060064004800300aa00b4057845f00aa0024001802d015e1bec058873d06a201dc26180830efa0764102844e815f16bc261820d082e09dc052816f0b6d00b6173802d00661cf2016c5af098612441878143041a105c13b887500de005635d86c50d7a02bc352888711620974016817b0029015e06b80570cb1035e16582cf00ae0662058c2d5061502860be885f02bd020e248895b067e1a44346863710b6265c24e81d1039e039a02ac1450212093400181090dfe105c0a28055024e0024065814304ee020c3dd80b70a2a11d43658238810707bc37f82770286105c37180a10f5a01bc15780b101ea01da037c2770986099428381ac80ab000c3028145024e000c004811500ca168c11987770106032c26186ff00aa105c43a86c50c3e1f2437f84c30196015443a86bd1162216420b87a90dc60ba406b85a10ba61e440d8843303b601bc123818d028e1f845148b5302cd0456300800281af0ba408a80d702da009432d815702c5051e1a281471185055e0ab838c824f049c084874082370b7408d4127828a000c004812704f218140f7824d016b02b405a40d7837e035a0a6c409016610fc5a280d8828b051408487bc828b000c2ff8b0d0005035e06b8296824f1bfc084c605000503ee16682f48187030407e40b7801213440dd407f932203e2034c13f059e0ca202ec5410081010e20282d6808304fc06e8328807b0b9417a402980fa05c2001c1e50005009e16f8170803f04fc06e82bd01310016013841f029a05f417b4003800a000c00f80070c06019200fc029000600f400f80410b521e32020c5f9000500f64538002805300a4001402583fe02da001c0030b42000c01e80050f7a01a40214003807a1bfc0018005001206c401287bd000e0194268802705ee06fc12a40258dfe10440c187770bea1eec1158041004a1eb435789f0807b00f42d087bd007a003c00280270836017416982eb0576010e2fa8064807b1bfc0018005001206c4208803d000e01942d1851509a21ddc065814300aa064201ec00501861eec01e826b004e0594046810900ee0f6c021403d81861eec3de86ff000600140048027007a1eb427a83d3083e01fc22a403d804e146c0d884110dc6135401e819f0b5e09ec3bb8185102a0abc21984bb07fe0b4c02e40c38bea1ef203fc00305fe0c0c0938959057215fa01ec8630d7a22c442c833f09aa104428d8a77038e0a8c1b5849d028a0cd2012c445058e0ad42c9803c800700943de85a30eee015401287bd0b4200943de85a30eee032c0048005000e019426881b10dfe10442db86bb0d8a1a94443800301f60872001c5a30eee02b420880cb000e019426882e90366) (ReplayFast.packedGroup 6 0x148c000405b85e20002027c4ef0001012e007834880770b8c00040358a660002018c4f1000100b62d380008057167c0004023869a000200cc5f50f1500462d28000801f126c000400981ba044c2a0880f00ee06d400c81f0800300b40004003827e077406e805d062e203c02c80f9018603f4149802303d50006007804b000617940158009000200d406e8068801300c402780090022003c0db803b016a054201dc0090022135c0db8411001e000c2d685b70d7a1b1430f804f006a04fc00080dd0be21f6c41a805b11ba00ea02dc009027a135c00185ad000210445aa80ad002e02ac515805a8023000c2f280030be2004400185e500bd01a6135806c80bf00d409f800101ba013c376800708d21d5201ac035001e012e00185e51032001c0674035809600d40078001009e08dc005404b8062000c2d6800f001206dc20880a70096135c13e884f0d7a017c027803b027a0f0202fc1b7000616b4025827d0012135c42786c50c3e029c208800f009e00ec09e80ab01c2031a025c0010096013c376800707a61d54374803901a21592025c1b7006a0024007804f0dda00ec02a800704de1d5414f82ac807705443c64035800617c40188010801f000c2f2800f0057000c2f880118bda0bba007c0030bca003c000804b00fa09fc036400f80061794027800f0b4220d4008800f009e00042d0883507a611cc0718369036e002401a813d031e270c26b80030b5a0c3c052802b01d21a243258651048e0aac352897110b60a3c1dc84911186141c19d85830a9a12b4313817706be0d841bd866f005e19244c78435020e0882015c2fb083a0202007c04f036e002401a813d031e270c26b800101220364362864100aa08fc10a802b012e029400780dd027e03f402c88cb008100ae004813d0d8a190403d802b110e00ec12c4055817e1fba01dc00909ae1af4458813d0b32128419786c50c82187c000823f00f60a340f081f90db200ea01ac035009f17b4001404b8b421e3201ac0030bca1bb400380030be20bbc3aa80070e2a001c00085a90f1a09dc00185ad00120ab4141804f01ba087442386bd10c61fc41e984f503ce2aa2000c0030bda000200bc2770319000600185e50001004609f800f08dd000600881f30022224c004802d000e005c3aa84d70276012c0ce87db0de2000c2d68411109e1b1435e86c30c822164458862b006a00043f88037067e04bc0e38377094202741f5851d0796125451b86828003000401680030be20a3c1774001805a001c00b87550012135c025819d000616b442786bd11622a242088b5510b21aec09d87db0de217c417780110922099428e861306961e942dd8001050e093c25c40178022224c0168011000617c41778285000e08f400b8b190251005e01680030be20bbc0088285047a062402580a70822001c04d87a5115a1f6c37880090922130c02a87f1002e1ed4004833f0986124403c807102320f6c3b482f300d2127402f850d08e2190c07240698006002434c86a10cae21c40d7859b07e5017e00484c30922000c2dd85ad093a230c283851d0a1a04cc0e681a701a615342e2828880ab0a1411e8189014e104404584f513ea141c3b4832b117203fc4f8802f0256031431788f6809700b40db40318bca000a008c003005a00440a4878a8023000c2f28031001200b400185f1036e0bbc13b8011106a01543764011836e09dc00480030b5a085c42386bd10c6194442d8143000e1fc41e9804b0eaa004426b8155109e101440c845308aa05e4368844b0772230c42f85070676160c1fc855701760d3c52f404b8012022c28388f7051d00c600185e500621e2c001831b0f1900c600185e5000616b400485f1006209d401682ef009620d402ac5a10119012e0db813f09ae09d40c78143000e004401f881908de1fc41f680b90f4a085416781a8807f001c0db818d0156091c14f87a505f6070a018c6ed000617c4004802d000e06dc3de8755027e08f41568283059e0cac3d289f506fa1fc2016c5ef000500a617d821500d100660758298802b0af42398329022602c403b4003800617dc00a805500520062012c2bd12650066001800900320f9c2d0878d0de2032c012802d09ae09d409e8715082e042c052808704e500b600c85a10f1a00b413b8714805b00642d080250f1a000c0168417006200ce04186c4806300b400480190b421e340658055000621d443184c3013e02da016c0190b421c52012c009003216843c680cb002a0154001871504ee00b409e82730d8a221c432802502b609640188097057a09cc36286410c3e105c06e803d007e01ec11f81f900662af201fc7f10096266a018c78d0e2a032c13984170061009606e82470f4a0094089803e80631e3438a8277027a0af436286410c3e03741f38031047e08545b9832880631e3409e871504ee0994065812307461244362888710ca187c35d86a509ae1bc411380310152094c1a386070cc605d432e8ae7095a04840fd856f029500c612c80c9049200c4303403387861f6c37880ff021e041407e83bf00be298a016c055002a00642d0802c8033000c004803300321e3440c871504ee021426b806e810b09dc001840b01960154004875501061a44362895d10ea1fc42618927016d020e30f808480df04f40a640198066000c0048a110032135c03787830e16)) (q (ReplayFast.packedGroup 5 0x133c09b884f002e1af42cd8249049621641e0829b07421f84219833b001a180441a809b013a2abc0f18061024a05a2006c7db0de2004c17d82cf14be13ec0e084b9001a1aca004c2cf05060c1c0b5846880030b3c01783e705f6004c29685f70076297c0048000805f00445ba4001887214ac0008076804f0bec16788fa804700ac01680110046019c017802700d617d431040279622008e0178011057a020c02988190f1a1c5406584110046009c03787f10eaa193c27080bd0d8a01cc44387a5023e01d41668098804f004440c84110102009c3dc807d106a1d5402280d900e61b143d288870c3e01d43e480988047004402988190e2a10443c6802f057a020c03f818700d6047441a803d0eaa011452f80d90d8a190401187f10142007a03fc7150f1a01fc03787550022206405687f10822032c495407f804e266a03ec2cd0145014e017807d00fe17dc035805300de027c05382611375014e15e803d00d6061c0408052810709ac40080a880470204011407d805e004403e808900de01fc2fb806b013e007c16185e70bea1bb4389801b826e02aa000c10d0002030400d407f8bee01ac00c407d805e0af404080270bee061c01e80538bea008c52a402f8be21b5403f85ef0b5a0044017808900de179440c878d036e1fc43aa83b115f624aa017c07f0bde004404087b90152179440c878d036e02cc20880830f4a0aac52580730c96194c0228871106a109c02d80f101ee23bc017826300f900be3dc87550102004440c8073008a20d402d813701e20f4c1558a4b0ca225c43ed86f1065208540298507046a01f40b984b3032600bc20f837e8107004404082fb0bda20d402d83d3010a01f42a4829d08fa10b401c841f138e08d425989b680ff17c436a85ef0b5a004403f80890982179440c81b70fe20ec4056806f12561d5203fc5ef002217c404084c10bca17b441a83d3010a01fc23d402380460afc338406f830a020c114828300de01da044c26b015220040c28083119601be0378088815329cc4e186fa814f004403585e6804300d401040998da2026203fc2ff060603bc23581d480d3037409f807f0a8205f4020405b87a611cc01a8586804301a401081f4807700ec02d8a5e81330b2c21c8098806300c4032409f95da027c37640a1826e137a04fcaed06e1018e2f688348003018c000409d8392000204dc1530001025e1118000812b04d4000408f82b20002046c5670001021e1fd8000810b07dc000408389ce0002040c4e5000101f62e3800080f7118400040798c6a0002038cadb000101be395800080db13cc0004069894e000202fc5270001003e007889480bb) (ReplayFast.packedGroup 4 0x5c160800f0eaa133c00d400f80060f4c045800d8072034403840098bca001600280038bee00b40118715082e16bc000878d04ee004440c80030eaa133c140884e80070a0c30085ef002620d2000c02d004600041b485af00061bc43ed87150f1a09dc0048755099e003c41a8019026e021c20880ad109e063436286bd0b360924125864110b20a6c09c83a1001900660018001001e20d42f6801e801f008c3c680090eaa133c38a82770b5e004400b8819026e00fa004c13f001220d42f6811c80130f4c045803903a601c2001c023000200240c784cf0152000c00785f5058604dc00c871301560092013c8470d7a036200cc023026e0b0c267813f004e2b7c2f28247030e247420283d3009e0334021400f800217d43c5800f0bca061c42f808d012e017434b4003861e004400b8019006a11ac2f2800300d20d4201ac017004b00442f34009800200242fa86ed0bca013c0c3885f011a025c02e8a32802f013c02d40098bca0472000c02d00460024000802f0b5e17dc38a878d0f4a02b413b82470562095c30085ef108e20d435e884f099e1d541418013847a009403686b2801317dc4cd80dd006a11cc02785ef0011003655f804a80130af42c08329057605aa000c02300020b3c01785af0812004c00480a90bee1c543c68755015a))) (q (q (ReplayFast.packedGroup 3 0x25400282ac801317943aa400580460c0402e818a80071804015802300021c940018051022e17dc38a8277006603ca001c5ef057a000c0008051022e17dc41a871500ae00143d283ed0ea900160008283006208f4195822902d5000e01180010e4a16bc2f7802f07ce000c31480a90b6e1b1435e861f000a01440fe8271022e11b438a400590aa037400a400380020a0c0328031047a023c03d800300be068400e8439008e0ebc1ab40038002019411e808f00ca00c401040018056001400080090022000c2f6800a8007000c02783d310be00342c340018006079400480111032018c01180090e2a1e3413b80030002) (ReplayFast.packedGroup 2 0x8c0018009036e000402a80370122063c05484cf00561e3406c83ed0d8a1e943208029041500260008055031e00ac41a8473001204fc06e804111960f6c02c809300f20122004c023099e00ac3c68001036e024406c86c50c3e221c0528989051a1e9407f804c800b17b400186ed000e002400180310002)) (q (ReplayFast.packedGroup 1 0x440ae8243043e040a000c001005605fa000c02d0006079400285e50bda008c0008003036e024426780090016001c0138074800f1e34003878a8017) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456843 : (runProg 6 (evenMask 217) (s2456843,get4 s2456843 0) p2456843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h60 h64 h75 h91 h107 h122
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2456843 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4122,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1161 71),(R u107 (R u75 Z2214 75) 107),(R u64 (R u60 Z3281 60) 64)⟩,⟨(R u71 Z362 71),(R u91 Z1422 91),Z2470,Z3670⟩,⟨Z759,(R u91 Z1584 91),(R u101 Z2736 101),(R Z3946 u76 76)⟩,⟨(R u91 Z948 91),Z1870,(R Z2907 u128 128),Z4024⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4149,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1206,Z2260,Z3352⟩,⟨Z450,Z1501,(R Z2565 u58 58),Z3782⟩,⟨Z833,Z1649,Z2777,Z3965⟩,⟨Z1018,(R u37 Z1910 37),(R u122 (R u121 Z2978 121) 122),Z4060⟩⟩,⟨⟨Z183,Z1228,Z2346,Z3515⟩,⟨(R (R Z490 u73 73) u76 76),Z1517,Z2648,Z3862⟩,⟨Z881,Z1728,Z2799,Z3984⟩,⟨Z1067,(R u101 (R u71 Z1988 71) 101),(R u64 Z3172 64),Z4080⟩⟩,⟨⟨Z291,(R Z1335 u89 89),Z2373,Z3620⟩,⟨Z668,Z1539,(R u60 Z2667 60),Z3903⟩,⟨Z907,(R Z1787 u43 43),Z2850,Z4005⟩,⟨Z1109,Z2059,(R (R Z3262 u123 123) u128 128),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4128,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1169 71),(R u60 Z2235 60),Z3318⟩,⟨(R u71 Z366 71),Z1468,(R Z2484 u128 128),Z3708⟩,⟨Z770,(R u91 Z1592 91),Z2754,(R Z3950 u76 76)⟩,⟨(R u91 Z958 91),(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57),Z4029⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4154,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1213,Z2299,Z3390⟩,⟨Z454,Z1505,Z2594,Z3791⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1656 u128 128),Z2784,Z3969⟩,⟨Z1022,(R u101 Z1934 101),(R u122 (R u121 Z2982 121) 122),Z4065⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R u57 Z1244 57),Z2358,Z3551⟩,⟨(R Z570 u11 11),Z1524,(R u60 Z2652 60),Z3868⟩,⟨Z891,Z1735,Z2804,Z3989⟩,⟨(R Z1075 u69 69),Z2011,(R Z3183 u58 58),Z4086⟩⟩,⟨⟨(R u7 Z306 7),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2377,Z3642⟩,⟨Z679,Z1543,Z2679,Z3925⟩,⟨Z911,Z1818,Z2857,Z4010⟩,⟨Z1122,Z2119,(R u64 Z3267 64),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4133,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1175 71),(R u60 Z2239 60),Z3327⟩,⟨(R u71 Z370 71),Z1475,(R u57 Z2490 57),Z3715⟩,⟨Z777,Z1633,Z2764,(R Z3955 u76 76)⟩,⟨Z973,(R u101 Z1892 101),(R u57 Z2923 57),Z4050⟩⟩,⟨⟨⟨Z155,Z4160,Z155,Z155⟩,Z1220,(R (R Z2325 u105 105) u125 125),Z3437⟩,⟨Z458,Z1509,Z2619,Z3829⟩,⟨Z869,(R u37 (R u1 Z1672 1) 37),Z2791,Z3974⟩,⟨Z1032,(R u101 Z1938 101),(R u57 Z3010 57),Z4069⟩⟩,⟨⟨Z264,Z1288,Z2365,Z3568⟩,⟨Z602,Z1530,(R u60 Z2658 60),Z3876⟩,⟨Z897,Z1753,Z2830,Z3994⟩,⟨Z1095,Z2050,Z3204,Z4092⟩⟩,⟨⟨(R u71 Z321 71),(R u60 Z1407 60),Z2382,Z3652⟩,⟨Z683,Z1551,Z2686,Z3935⟩,⟨Z916,Z1839,Z2882,Z4015⟩,⟨Z1126,(R Z2140 u58 58),(R u64 (R u60 Z3271 60) 64),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1193,(R u60 Z2243 60),Z3335⟩,⟨Z441,(R Z1497 u125 125),(R u57 Z2503 57),Z3775⟩,⟨Z804,Z1638,Z2770,Z3960⟩,⟨Z996,(R u101 Z1901 101),(R u57 Z2927 57),Z4055⟩⟩,⟨⟨⟨Z162,Z4167,Z162,Z162⟩,Z1224,Z2336,Z3477⟩,⟨Z484,Z1513,(R (R Z2644 u113 113) u123 123),Z3854⟩,⟨Z876,(R u101 (R u65 Z1698 65) 101),Z2795,Z3979⟩,⟨Z1054,Z1957,(R u57 Z3112 57),Z4074⟩⟩,⟨⟨Z287,(R Z1312 u58 58),Z2369,Z3591⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z1535,Z2663,Z3881⟩,⟨Z903,Z1761,Z2837,Z3999⟩,⟨Z1104,Z2054,Z3257,Z4096⟩⟩,⟨⟨Z334,(R u60 Z1412 60),(R u107 Z2420 107),Z3661⟩,⟨Z702,(R Z1578 u27 27),(R Z2699 u124 124),(R Z3941 u76 76)⟩,⟨(R Z938 u27 27),Z1865,Z2892,Z4020⟩,⟨(R u7 Z1135 7),(R Z2165 u105 105),(R u64 (R u60 Z3277 60) 64),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4123,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1163 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u64 (R u60 Z3282 60) 64)⟩,⟨(R u71 Z363 71),(R u91 Z1425 91),Z2472,Z3690⟩,⟨Z764,(R u91 Z1586 91),(R u101 Z2742 101),(R Z3947 u76 76)⟩,⟨Z950,(R u37 Z1873 37),(R Z2909 u128 128),Z4025⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4151,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1209,(R (R Z2275 u76 76) u124 124),Z3372⟩,⟨Z451,Z1502,(R Z2567 u58 58),Z3783⟩,⟨(R u65 Z840 65),Z1653,Z2780,Z3966⟩,⟨Z1019,(R u37 Z1911 37),(R u122 (R u121 Z2979 121) 122),Z4061⟩⟩,⟨⟨Z186,Z1229,Z2347,Z3531⟩,⟨(R Z567 u11 11),Z1518,(R u60 Z2649 60),Z3863⟩,⟨Z882,Z1729,Z2800,Z3986⟩,⟨(R Z1070 u69 69),(R u101 (R u71 Z1997 71) 101),(R u64 Z3173 64),Z4081⟩⟩,⟨⟨Z293,(R u91 Z1372 91),Z2374,Z3632⟩,⟨Z675,Z1540,Z2674,Z3909⟩,⟨Z908,(R Z1791 u43 43),Z2853,Z4006⟩,⟨Z1111,(R u57 Z2070 57),(R (R Z3263 u123 123) u125 125),Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4129,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u71 Z1171 71),Z2236,Z3319⟩,⟨(R u71 Z367 71),Z1469,(R Z2485 u128 128),Z3710⟩,⟨Z771,Z1594,Z2758,(R Z3951 u76 76)⟩,⟨(R u91 Z961 91),(R u101 Z1889 101),(R u57 Z2920 57),Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4156,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1215,(R u101 Z2304 101),Z3408⟩,⟨Z455,Z1506,Z2615,Z3792⟩,⟨Z864,(R Z1657 u128 128),Z2786,Z3970⟩,⟨Z1023,(R u101 Z1935 101),(R (R u122 Z2998 122) u124 124),Z4066⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),(R u57 Z1245 57),Z2359,Z3563⟩,⟨(R Z571 u11 11),Z1527,Z2654,Z3873⟩,⟨Z892,Z1749,Z2805,Z3990⟩,⟨Z1076,Z2035,(R u122 Z3201 122),Z4089⟩⟩,⟨⟨(R u7 Z315 7),Z1394,Z2378,Z3644⟩,⟨Z680,Z1545,Z2680,Z3927⟩,⟨Z912,Z1820,Z2858,Z4011⟩,⟨Z1123,Z2126,(R u64 Z3268 64),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4134,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1177,(R u60 Z2240 60),Z3328⟩,⟨Z386,Z1487,(R u57 Z2493 57),Z3733⟩,⟨Z798,Z1634,Z2765,(R Z3956 u76 76)⟩,⟨Z991,(R u101 Z1895 101),(R u57 Z2924 57),Z4052⟩⟩,⟨⟨⟨Z156,Z4161,Z156,Z156⟩,Z1221,Z2329,Z3439⟩,⟨Z459,Z1510,Z2639,Z3830⟩,⟨Z871,(R u37 (R u1 Z1677 1) 37),Z2792,Z3975⟩,⟨Z1050,(R u101 Z1939 101),(R u64 (R u60 Z3057 60) 64),Z4070⟩⟩,⟨⟨Z267,Z1294,Z2366,Z3569⟩,⟨Z605,Z1531,Z2660,Z3877⟩,⟨Z899,Z1754,Z2833,Z3995⟩,⟨Z1098,Z2051,(R (R Z3208 u125 125) u128 128),Z4093⟩⟩,⟨⟨(R u71 Z322 71),Z1408,(R u107 Z2409 107),Z3653⟩,⟨Z689,Z1553,Z2689,Z3937⟩,⟨Z917,Z1842,Z2886,Z4016⟩,⟨Z1127,(R Z2141 u58 58),(R u64 Z3273 64),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4139,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1194,(R u107 Z2250 107),Z3337⟩,⟨Z443,(R (R Z1498 u89 89) u125 125),Z2541,Z3776⟩,⟨(R (R Z805 u76 76) u79 79),Z1643,Z2771,Z3961⟩,⟨Z997,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4056⟩⟩,⟨⟨Z164,Z1225,Z2340,Z3483⟩,⟨(R (R Z487 u73 73) u76 76),Z1514,(R Z2645 u123 123),Z3858⟩,⟨Z877,Z1712,Z2796,Z3980⟩,⟨Z1058,(R u37 (R u7 Z1962 7) 37),(R u57 Z3118 57),Z4075⟩⟩,⟨⟨Z288,(R Z1313 u58 58),Z2370,Z3601⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1536,(R u60 Z2664 60),Z3882⟩,⟨Z904,Z1762,Z2839,Z4001⟩,⟨Z1106,Z2055,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4099⟩⟩,⟨⟨(R u7 Z340 7),(R u60 Z1413 60),Z2435,Z3663⟩,⟨Z703,(R u91 Z1580 91),Z2700,(R Z3942 u76 76)⟩,⟨(R Z943 u27 27),Z1866,Z2897,Z4021⟩,⟨(R u7 Z1139 7),(R u107 Z2201 107),(R u64 Z3278 64),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4124,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1165 71),Z2223,(R u64 (R u60 Z3283 60) 64)⟩,⟨(R u71 Z364 71),Z1431,Z2476,Z3691⟩,⟨Z765,Z1588,(R (R Z2748 u113 113) u125 125),(R Z3948 u76 76)⟩,⟨(R u91 Z952 91),(R u37 Z1879 37),(R Z2910 u128 128),Z4027⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4152,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1210,Z2276,Z3384⟩,⟨Z452,Z1503,(R u122 Z2584 122),Z3784⟩,⟨(R u65 Z843 65),(R Z1654 u128 128),Z2781,Z3967⟩,⟨Z1020,(R u101 Z1932 101),(R u122 (R u121 Z2980 121) 122),Z4063⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1231,Z2348,Z3534⟩,⟨(R Z568 u11 11),Z1519,Z2650,Z3864⟩,⟨Z883,Z1732,Z2801,Z3987⟩,⟨(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),(R u64 Z3174 64),Z4083⟩⟩,⟨⟨(R Z295 u69 69),(R u91 (R u75 Z1373 75) 91),Z2375,Z3635⟩,⟨Z677,Z1541,Z2676,Z3917⟩,⟨Z909,(R u107 Z1799 107),Z2855,Z4007⟩,⟨Z1115,(R u57 Z2074 57),(R u64 (R u60 Z3265 60) 64),Z4104⟩⟩⟩,⟨⟨⟨⟨Z35,Z4130,Z35,Z35⟩,(R u71 Z1172 71),(R u60 Z2237 60),Z3321⟩,⟨(R u71 Z368 71),Z1470,(R Z2486 u128 128),Z3712⟩,⟨Z775,(R u91 Z1597 91),Z2760,(R Z3953 u76 76)⟩,⟨(R Z966 u67 67),(R u101 Z1890 101),(R u57 Z2921 57),Z4032⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4157,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1217,(R u101 Z2311 101),Z3433⟩,⟨Z456,Z1507,Z2616,Z3816⟩,⟨Z865,(R Z1658 u128 128),Z2788,Z3971⟩,⟨Z1025,(R u101 Z1936 101),(R u60 (R u57 Z3000 57) 60),Z4067⟩⟩,⟨⟨Z247,(R u57 Z1253 57),Z2361,Z3564⟩,⟨Z572,Z1528,(R u60 Z2655 60),Z3874⟩,⟨Z894,Z1750,Z2806,Z3992⟩,⟨Z1083,Z2048,(R u122 Z3202 122),Z4090⟩⟩,⟨⟨(R u7 Z316 7),Z1405,Z2380,Z3645⟩,⟨Z681,Z1546,Z2683,Z3929⟩,⟨Z914,Z1831,Z2859,Z4012⟩,⟨Z1124,Z2135,(R u64 (R u60 Z3269 60) 64),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4135,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,Z2241,Z3331⟩,⟨(R Z410 u11 11),(R (R Z1495 u89 89) u125 125),(R u57 Z2497 57),Z3756⟩,⟨Z799,Z1635,Z2766,(R Z3958 u76 76)⟩,⟨Z992,(R u101 Z1896 101),(R u57 Z2925 57),Z4053⟩⟩,⟨⟨⟨Z158,Z4163,Z158,Z158⟩,Z1222,Z2330,Z3456⟩,⟨Z460,Z1511,(R (R Z2641 u113 113) u123 123),Z3833⟩,⟨Z873,(R u37 (R u1 Z1678 1) 37),Z2793,Z3976⟩,⟨Z1051,(R u101 Z1940 101),(R u64 (R u60 Z3058 60) 64),Z4072⟩⟩,⟨⟨(R Z270 u5 5),(R Z1310 u58 58),Z2367,Z3570⟩,⟨Z609,Z1533,(R u60 Z2661 60),Z3879⟩,⟨Z901,Z1759,Z2834,Z3997⟩,⟨Z1102,Z2052,Z3211,Z4094⟩⟩,⟨⟨(R u71 Z332 71),(R u60 Z1409 60),Z2411,Z3656⟩,⟨Z698,Z1568,Z2692,(R Z3939 u76 76)⟩,⟨Z921,Z1843,Z2888,Z4018⟩,⟨Z1128,(R Z2142 u58 58),(R u64 (R u60 Z3275 60) 64),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4147,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1195,(R u107 Z2251 107),Z3338⟩,⟨Z444,(R (R Z1499 u89 89) u125 125),(R Z2562 u58 58),Z3778⟩,⟨(R (R Z806 u76 76) u79 79),Z1644,Z2772,Z3962⟩,⟨Z1016,Z1905,(R (R u57 Z2929 57) u58 58),Z4058⟩⟩,⟨⟨Z179,Z1226,Z2341,Z3500⟩,⟨(R (R Z488 u73 73) u76 76),Z1515,(R (R Z2646 u113 113) u123 123),Z3859⟩,⟨Z879,Z1723,Z2797,Z3981⟩,⟨Z1060,(R u37 (R u7 Z1971 7) 37),(R u57 Z3124 57),Z4077⟩⟩,⟨⟨Z289,(R Z1314 u58 58),Z2371,Z3606⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1537,(R u60 Z2665 60),(R Z3895 u76 76)⟩,⟨Z905,Z1763,Z2841,Z4002⟩,⟨Z1107,Z2056,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4100⟩⟩,⟨⟨(R u7 Z342 7),(R u60 Z1414 60),Z2463,Z3665⟩,⟨Z704,Z1581,(R u37 Z2716 37),(R Z3944 u76 76)⟩,⟨(R u91 Z945 91),Z1867,Z2901,Z4022⟩,⟨(R u7 Z1148 7),(R u107 (R u75 Z2203 75) 107),(R u64 Z3279 64),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4125,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1167 71),Z2234,Z3317⟩,⟨(R u71 Z365 71),Z1447,(R Z2482 u128 128),Z3707⟩,⟨Z769,(R u91 Z1590 91),Z2753,(R Z3949 u76 76)⟩,⟨(R u91 Z954 91),(R u37 Z1880 37),(R Z2911 u128 128),Z4028⟩⟩,⟨⟨⟨Z87,Z4153,Z87,Z87⟩,Z1212,(R u37 Z2278 37),Z3385⟩,⟨Z453,Z1504,(R Z2590 u113 113),Z3786⟩,⟨(R u65 Z849 65),(R Z1655 u128 128),Z2783,Z3968⟩,⟨Z1021,(R u101 Z1933 101),(R u122 (R u121 Z2981 121) 122),Z4064⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u57 Z1242 57),Z2356,Z3547⟩,⟨(R Z569 u11 11),Z1520,Z2651,Z3866⟩,⟨Z884,Z1734,Z2802,Z3988⟩,⟨(R Z1073 u69 69),(R u101 (R u71 Z2000 71) 101),Z3178,Z4085⟩⟩,⟨⟨(R Z297 u69 69),(R u91 (R u75 Z1384 75) 91),Z2376,Z3641⟩,⟨Z678,Z1542,Z2677,Z3921⟩,⟨Z910,(R Z1814 u67 67),Z2856,Z4008⟩,⟨Z1120,Z2117,(R u64 Z3266 64),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4131,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1174 71),Z2238,Z3322⟩,⟨(R u71 Z369 71),Z1471,(R Z2487 u128 128),Z3713⟩,⟨Z776,Z1606,Z2762,(R Z3954 u76 76)⟩,⟨Z970,(R u101 Z1891 101),(R u57 Z2922 57),Z4033⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,Z1219,(R u101 Z2317 101),Z3436⟩,⟨Z457,Z1508,Z2618,Z3818⟩,⟨Z868,(R u37 (R u1 Z1666 1) 37),Z2790,Z3973⟩,⟨Z1028,(R u101 Z1937 101),(R u60 (R u57 Z3001 57) 60),Z4068⟩⟩,⟨⟨Z261,(R u57 Z1254 57),Z2362,Z3566⟩,⟨Z599,Z1529,(R u60 Z2656 60),Z3875⟩,⟨Z895,Z1751,Z2811,Z3993⟩,⟨Z1094,Z2049,(R u122 Z3203 122),Z4091⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1406,Z2381,Z3651⟩,⟨Z682,Z1547,Z2685,Z3931⟩,⟨Z915,Z1834,Z2863,Z4013⟩,⟨Z1125,(R Z2138 u58 58),(R u64 (R u60 Z3270 60) 64),Z4110⟩⟩⟩,⟨⟨⟨⟨Z61,Z4136,Z61,Z61⟩,Z1183,(R u60 Z2242 60),Z3333⟩,⟨Z440,(R (R Z1496 u89 89) u125 125),(R u57 Z2499 57),Z3763⟩,⟨Z800,Z1637,Z2768,(R Z3959 u76 76)⟩,⟨Z994,(R u101 Z1898 101),(R u57 Z2926 57),Z4054⟩⟩,⟨⟨⟨Z161,Z4164,Z161,Z161⟩,Z1223,Z2335,Z3458⟩,⟨Z483,Z1512,(R (R Z2642 u113 113) u123 123),Z3835⟩,⟨Z875,(R u101 (R u65 Z1692 65) 101),Z2794,Z3978⟩,⟨Z1053,(R u101 Z1941 101),(R u60 (R Z3076 u58 58) 60),Z4073⟩⟩,⟨⟨Z285,(R Z1311 u58 58),Z2368,Z3589⟩,⟨Z635,Z1534,(R u60 Z2662 60),Z3880⟩,⟨Z902,Z1760,Z2836,Z3998⟩,⟨Z1103,Z2053,Z3237,Z4095⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u60 Z1410 60),(R u107 Z2414 107),Z3658⟩,⟨Z699,Z1569,(R Z2697 u124 124),(R Z3940 u76 76)⟩,⟨Z924,Z1844,Z2889,Z4019⟩,⟨Z1129,(R Z2143 u58 58),(R u64 (R u60 Z3276 60) 64),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4148,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1200,(R u107 Z2254 107),Z3339⟩,⟨Z447,Z1500,(R Z2563 u58 58),Z3780⟩,⟨Z811,Z1646,Z2773,Z3964⟩,⟨Z1017,(R u37 Z1908 37),(R u122 (R u121 Z2977 121) 122),Z4059⟩⟩,⟨⟨Z180,Z1227,Z2342,Z3512⟩,⟨(R (R Z489 u73 73) u76 76),Z1516,Z2647,Z3861⟩,⟨Z880,Z1726,Z2798,Z3983⟩,⟨Z1064,(R u37 (R u7 Z1974 7) 37),Z3158,Z4078⟩⟩,⟨⟨Z290,(R u122 Z1332 122),Z2372,Z3613⟩,⟨Z652,Z1538,Z2666,Z3897⟩,⟨Z906,Z1765,Z2843,Z4004⟩,⟨Z1108,Z2057,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4101⟩⟩,⟨⟨(R u71 Z361 71),(R u91 Z1421 91),Z2465,Z3668⟩,⟨Z758,Z1583,(R u101 Z2729 101),(R Z3945 u76 76)⟩,⟨Z947,Z1869,(R Z2906 u128 128),Z4023⟩,⟨(R u71 Z1158 71),(R u107 (R u75 Z2205 75) 107),(R u64 Z3280 64),Z4121⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456843 ok2456843)
