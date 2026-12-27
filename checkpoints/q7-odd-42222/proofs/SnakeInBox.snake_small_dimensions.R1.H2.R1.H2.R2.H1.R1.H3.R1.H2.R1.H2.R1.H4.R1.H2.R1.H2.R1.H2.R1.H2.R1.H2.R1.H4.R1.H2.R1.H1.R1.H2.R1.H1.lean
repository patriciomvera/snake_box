import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473749) (lf 286725) (lf 286725)) (node (lf 59926672416805) (lf 117661971955796) (lf 59926672416805) (lf 59926672416805)) (lf 5167947789) (lf 139104396091621)) (node (node (lf 1812127763) (lf 11543830572) (lf 1812127763) (lf 1812127763)) (lf 101716973740181) (lf 103367511432038389123694614) (lf 7986667575)) (node (node (lf 32437539397651) (lf 131951865233436) (lf 32437539397651) (lf 32437539397651)) (lf 105016045559979) (lf 53332555817045) (lf 8523849793)) (node (node (lf 29139809902627) (lf 12482773050) (lf 29139809902627) (lf 29139809902627)) (lf 565315) (lf 13134568226422339960868) (lf 3457315))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 131956428636256) (lf 7449468971) (lf 7449468971)) (lf 1827023) (lf 132507192090855)) (node (node (lf 46732801187861) (lf 14362402902) (lf 46732801187861) (lf 46732801187861)) (lf 105015777091763) (lf 53332287348809) (lf 16712122552)) (node (node (lf 51129505521685) (lf 131952670539816) (lf 51129505521685) (lf 51129505521685)) (lf 35738221977645) (lf 139103322218709) (lf 3227907)) (node (node (lf 56627600613411) (lf 14362001472) (lf 56627600613411) (lf 56627600613411)) (lf 97926681079912863791333380) (lf 135255904018630) (lf 3522861))) (node (node (node (lf 756688309946753158) (lf 3244399) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 35737416605713) (lf 139654620758136) (lf 35737416605713) (lf 35737416605713)) (lf 1728595) (lf 132507124990128)) (node (node (lf 47832446984211) (lf 98966247473176) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136309) (lf 119311441764505) (lf 17114816747)) (node (node (lf 4228112407) (lf 138550008840236) (lf 4228112407) (lf 4228112407)) (lf 139100905971885) (lf 105785658223678075989245982) (lf 3326217)) (node (node (lf 1384489) (lf 15033172035) (lf 1384489) (lf 1384489)) (lf 1646665) (lf 66528037642341) (lf 3309887))) (node (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (lf 3557187603) (lf 12544200349672429617172) (lf 2023635)) (node (node (lf 48930482233353) (lf 139648178307096) (lf 48930482233353) (lf 48930482233353)) (lf 136901614297269) (lf 8265118743802991411352) (lf 8523800639)) (node (node (lf 53328528777241) (lf 139650057355316) (lf 53328528777241) (lf 53328528777241)) (lf 96114251522628260181950494) (lf 1013431976714764496) (lf 3424537)) (node (node (lf 828759099802173576) (lf 123158724870216) (lf 828759099802173576) (lf 828759099802173576)) (lf 936859236700815496) (lf 15906726059) (lf 3408201)))) (node (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 131955623329876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15906513101) (lf 139104396091565)) (node (node (lf 29138736029715) (lf 12214919222) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571348) (lf 122609976533143) (lf 16712130775)) (node (node (lf 50031738740763) (lf 98967321215016) (lf 50031738740763) (lf 50031738740763)) (lf 9224218816401005428890) (lf 68725987057749) (lf 8523620417)) (node (node (lf 55528894275619) (lf 116560715481146) (lf 55528894275619) (lf 55528894275619)) (lf 1614019) (lf 1876164) (lf 3326247))) (node (node (node (lf 40133852209157) (lf 3457381) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819226795) (lf 126459138850916) (lf 12819226795) (lf 12819226795)) (lf 101553901283135817486237712) (lf 140203773485287)) (node (node (lf 117110136316053) (lf 15435874311) (lf 117110136316053) (lf 117110136316053)) (lf 105015642841239) (lf 66526426882073) (lf 2056315)) (node (node (lf 85837127663781805736230924) (lf 100067101294636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311917) (lf 139103322218653) (lf 3326211)) (node (node (lf 56628003266595) (lf 16107044928) (lf 56628003266595) (lf 56628003266595)) (lf 954875284611965122) (lf 1108016365720617126) (lf 3424565))) (node (node (node (lf 24740957888517) (lf 3457393) (lf 24740957888517) (lf 24740957888517)) (lf 62126769446929) (lf 6107619411) (lf 1007735)) (node (node (lf 100615985504407) (lf 10201096216) (lf 100615985504407) (lf 100615985504407)) (lf 31339772715033) (lf 136903762043081) (lf 2072701)) (node (node (lf 12819112095) (lf 12080144436) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 140202699612375) (lf 3211535)) (node (node (lf 57727112241161) (lf 15435874371) (lf 57727112241161) (lf 57727112241161)) (lf 44535120437257) (lf 66527500738601) (lf 3440961))) (node (node (node (lf 2214731789) (lf 3441021) (lf 2214731789) (lf 2214731789)) (lf 3959840787) (lf 119311307415701) (lf 1728691)) (node (node (lf 84628054252200188107194376) (lf 100066027552796) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101716973658265) (lf 6241869851) (lf 69826438225983)) (node (node (lf 87046200935750735069642768) (lf 13087719478) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551833775) (lf 1013430876934635680) (lf 3195163)) (node (node (lf 58827831877675) (lf 136352864600136) (lf 58827831877675) (lf 58827831877675)) (lf 12175328519692063703106) (lf 62129722712165) (lf 3162443)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3277149) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1062952877965025450) (lf 125358687682646) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 15944596496389) (lf 1105987) (lf 15944596496389) (lf 15944596496389)) (lf 1499191) (lf 9076770979996205891734) (lf 17114783927)) (node (node (lf 120407194837147) (lf 13087604776) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026797) (lf 68725718556701) (lf 8389402689)) (node (node (lf 55528894308389) (lf 126456320278586) (lf 55528894308389) (lf 55528894308389)) (lf 46734412161093) (lf 57731273482279) (lf 3457321))) (node (node (node (lf 40134926016521) (lf 3408231) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583343) (lf 131956831289446) (lf 16040583343) (lf 16040583343)) (lf 132506252353741) (lf 9372022478413690945710)) (node (node (lf 116560313417877) (lf 16643981319) (lf 116560313417877) (lf 116560313417877)) (lf 9076653869361651925142) (lf 48933972287513) (lf 8523833451)) (node (node (lf 8117288054694580748428) (lf 109962706092076) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570810909) (lf 8265136760400524181660) (lf 3482023)) (node (node (lf 88859811120685952419553286) (lf 13422362691) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 56630687899719) (lf 57731273498697) (lf 3359031))) (node (node (node (lf 112711552966797) (lf 3473779) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833321) (lf 14698602707) (lf 1007715)) (node (node (lf 819742003801809030) (lf 116558433779736) (lf 819742003801809030) (lf 819742003801809030)) (lf 66524816023605) (lf 136904298930389) (lf 14020088513050138345532)) (node (node (lf 14966579355) (lf 116560312827956) (lf 14966579355) (lf 14966579355)) (lf 69823350956091) (lf 1843297) (lf 3326223)) (node (node (lf 89464347826477860678582308) (lf 16643981379) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 99135754527523827993837576) (lf 66527500509225) (lf 3195205))) (node (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (lf 102266796671155) (lf 990909030104334484) (lf 8121147495)) (node (node (lf 101715631349897) (lf 13087506460) (lf 101715631349897) (lf 101715631349897)) (lf 833265998702641304) (lf 14967087323) (lf 140204310257855)) (node (node (lf 123705863938193) (lf 117659958689846) (lf 123705863938193) (lf 123705863938193)) (lf 4362592317) (lf 7181492323) (lf 3391773)) (node (node (lf 102816082665643) (lf 14228774996) (lf 102816082665643) (lf 102816082665643)) (lf 1794243) (lf 68726792429645) (lf 3293515)))) (node (node (node (node (lf 319495) (lf 3342687) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 138552827412566) (lf 3288719399) (lf 3288719399)) (lf 778319) (lf 69826438324327)) (node (node (lf 46730922074117) (lf 1695879) (lf 46730922074117) (lf 46730922074117)) (lf 93696104730989123407855654) (lf 53332287348821) (lf 2039929)) (node (node (lf 119859250970779) (lf 117659019165736) (lf 119859250970779) (lf 119859250970779)) (lf 33539064504349) (lf 123709890977949) (lf 7584096321)) (node (node (lf 55528357404677) (lf 1597504) (lf 55528357404677) (lf 55528357404677)) (lf 55530236715013) (lf 108203214755541699262988326) (lf 3244331))) (node (node (node (lf 79791760605864921497911300) (lf 3359083) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62126769446959) (lf 136355548954736) (lf 62126769446959) (lf 62126769446959)) (lf 132505178546321) (lf 7583965233)) (node (node (lf 30238650343447) (lf 17046757502) (lf 30238650343447) (lf 30238650343447)) (lf 1515577) (lf 66526426767385) (lf 17114833147)) (node (node (lf 2214846487) (lf 125355869110316) (lf 2214846487) (lf 2214846487)) (lf 103916399599773) (lf 69825364451415) (lf 3178761)) (node (node (lf 127005875364007) (lf 14227767363) (lf 127005875364007) (lf 127005875364007)) (lf 127008023060679) (lf 62129454243881) (lf 3522871))) (node (node (node (lf 1302673) (lf 3375481) (lf 1302673) (lf 1302673)) (lf 1466419) (lf 12544200349672429731908) (lf 811059)) (node (node (lf 13745439023113) (lf 126454038577176) (lf 13745439023113) (lf 13745439023113)) (lf 35737953443865) (lf 136904298930377) (lf 1139548160517701820)) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (lf 69823350956079) (lf 123710025212121) (lf 3227927)) (node (node (lf 101716705222823) (lf 17047249022) (lf 101716705222823) (lf 101716705222823)) (lf 119311039013063) (lf 7449960547) (lf 3211591))) (node (node (node (lf 14026940553) (lf 10469212167) (lf 14026940553) (lf 14026940553)) (lf 11363464596172608782356) (lf 103366625961301253300994070) (lf 8523800663)) (node (node (lf 7969822190145161576584) (lf 117658213859356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 14967070875) (lf 1148555359906676926)) (node (node (lf 3422855203) (lf 131953610063926) (lf 3422855203) (lf 3422855203)) (lf 4362575929) (lf 13134568226422340206660) (lf 3440927)) (node (node (lf 1417261) (lf 15435874383) (lf 1417261) (lf 1417261)) (lf 1679437) (lf 139104396091627) (lf 3342673))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490133) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 59926672416781) (lf 123159530176596) (lf 59926672416781) (lf 59926672416781)) (lf 7315628109) (lf 132507057823949)) (node (node (lf 82814444134824463330082835) (lf 12080021511) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103915996995733) (lf 122610110882003) (lf 113039213253971785714155574)) (node (node (lf 50029725442067) (lf 136349911810076) (lf 50029725442067) (lf 50029725442067)) (lf 105016045559963) (lf 68725718605909) (lf 8523817025)) (node (node (lf 55528088969251) (lf 13087752250) (lf 55528088969251) (lf 55528088969251)) (lf 581699) (lf 15839568068) (lf 3211559))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 136354475212896) (lf 7449468967) (lf 7449468967)) (lf 1958095) (lf 140203907735787)) (node (node (lf 46732801122309) (lf 15033171975) (lf 46732801122309) (lf 46732801122309)) (lf 101717107957927) (lf 53332287348761) (lf 136905708208312)) (node (node (lf 85835946946058649289785356) (lf 136350717116456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221977629) (lf 123709890928797) (lf 3252619)) (node (node (lf 30239724216359) (lf 15033172032) (lf 30239724216359) (lf 30239724216359)) (lf 117111747322053) (lf 135255904018598) (lf 3178801))) (node (node (node (lf 900803498022609030) (lf 3285391) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 62126769446957) (lf 139654889193596) (lf 62126769446957) (lf 62126769446957)) (lf 5839167571) (lf 1085498367919390896)) (node (node (lf 47832447049751) (lf 100065759117336) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558569) (lf 123709622509769) (lf 17114816731)) (node (node (lf 6375596055) (lf 100067638165556) (lf 6375596055) (lf 6375596055)) (lf 139100905971869) (lf 140202833862875) (lf 3178765)) (node (node (lf 26940786663461) (lf 15033983072) (lf 26940786663461) (lf 26940786663461)) (lf 40136939708425) (lf 62129454227529) (lf 3350935))) (node (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959873587) (lf 119311307530437) (lf 2023603)) (node (node (lf 84628054252200188107210772) (lf 92369446043676) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107875993) (lf 9150562459341049888920) (lf 8523735135)) (node (node (lf 35736342700049) (lf 102266795671606) (lf 35736342700049) (lf 35736342700049)) (lf 140200551866551) (lf 1013431976714764448) (lf 3473689)) (node (node (lf 1400875) (lf 125357748158536) (lf 1400875) (lf 1400875)) (lf 972888033719779464) (lf 16040943787) (lf 3457353)))) (node (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 136353669906516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14027432077) (lf 139104127590605)) (node (node (lf 46730922074131) (lf 12483354682) (lf 46730922074131) (lf 46730922074131)) (lf 101167217918100) (lf 9076798002144061571270) (lf 16712130743)) (node (node (lf 10404368998033204142098) (lf 100066832859176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224227823600260169882) (lf 53332555767837) (lf 8389599329)) (node (node (lf 29140078370853) (lf 117660227125306) (lf 29140078370853) (lf 29140078370853)) (lf 1630403) (lf 15839568068) (lf 3375401))) (node (node (node (lf 40134925950981) (lf 3506533) (lf 40134925950981) (lf 40134925950981)) (node (lf 16040452267) (lf 131956697071716) (lf 16040452267) (lf 16040452267)) (lf 101553901350691461298487312) (lf 140203773452463)) (node (node (lf 117110136348821) (lf 15436144742) (lf 117110136348821) (lf 117110136348821)) (lf 105015642742935) (lf 53332287332425) (lf 8389615723)) (node (node (lf 103914386186389) (lf 102266124582956) (lf 103914386186389) (lf 103914386186389)) (lf 68723839311901) (lf 139103053717709) (lf 3350935)) (node (node (lf 56628540137507) (lf 16643981376) (lf 56628540137507) (lf 56628540137507)) (lf 1026932878649893058) (lf 1108016365720617126) (lf 3473717))) (node (node (node (lf 9887797112474236461060) (lf 3482023) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 91882494582086001678942224) (lf 5839151123) (lf 974947)) (node (node (lf 118208171548823) (lf 13087473688) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136281) (lf 119311441666201) (lf 8389615725)) (node (node (lf 14966595743) (lf 13087703092) (lf 14966595743) (lf 14966595743)) (lf 35738356244535) (lf 140202699579551) (lf 3244303)) (node (node (lf 26940786647049) (lf 15436636262) (lf 26940786647049) (lf 26940786647049)) (lf 57729259970569) (lf 57731139051561) (lf 3522881))) (node (node (node (lf 3288473613) (lf 3473789) (lf 3288473613) (lf 3288473613)) (lf 12282405043) (lf 990910679573217476) (lf 137455463973042)) (node (node (lf 101715094462613) (lf 102265050841116) (lf 101715094462613) (lf 101715094462613)) (lf 136901614280873) (lf 6376087635) (lf 115457101795695841518534718)) (node (node (lf 123705863954589) (lf 109963377180726) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833759) (lf 6913040483) (lf 3244315)) (node (node (lf 58827831861283) (lf 138551887888456) (lf 58827831861283) (lf 58827831861283)) (lf 1679555) (lf 59930565189677) (lf 3195211)))) (node (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 1062952877965025420) (lf 126458199326806) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 15906480269) (lf 9298226494919463764140)) (node (node (lf 29139004497941) (lf 1597575) (lf 29139004497941) (lf 29139004497941)) (lf 34638307581975) (lf 9076798002144061472918) (lf 16577781975)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026781) (lf 105181121531399715726917660) (lf 8121098337)) (node (node (lf 55528088969221) (lf 131953878499386) (lf 55528088969221) (lf 55528088969221)) (lf 55530505183301) (lf 57731273252903) (lf 3506473))) (node (node (node (lf 40134926082057) (lf 3457383) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 136354877866086) (lf 1450033) (lf 1450033)) (lf 132505178579089) (lf 1974385)) (node (node (lf 1237015) (lf 16644104312) (lf 1237015) (lf 1237015)) (lf 9076626847213796245654) (lf 66526426865689) (lf 8523833403)) (node (node (lf 8117414157133615939732) (lf 116559775957036) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 1826911) (lf 3514795)) (node (node (lf 88859811120685952352403462) (lf 13423370312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 98530627489893313900199942) (lf 57731273498665) (lf 3408183))) (node (node (node (lf 112161729937549) (lf 3539315) (lf 112161729937549) (lf 112161729937549)) (lf 132503030833297) (lf 981902380739748034) (lf 1007699)) (node (node (lf 963857191877664902) (lf 117657945423896) (lf 963857191877664902) (lf 963857191877664902)) (lf 31339638497305) (lf 123709622493337) (lf 139105000063196)) (node (node (lf 12819095703) (lf 117659824472116) (lf 12819095703) (lf 12819095703)) (lf 35738356211759) (lf 53332690051153) (lf 3358995)) (node (node (lf 89464347826474012186542088) (lf 16644595832) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 99135754527527676485877768) (lf 1925227) (lf 3227973))) (node (node (node (lf 14026940557) (lf 3539327) (lf 14026940557) (lf 14026940557)) (lf 1482805) (lf 990910679573102740) (lf 8121147479)) (node (node (lf 7969714099905612644488) (lf 109961632350236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116994424628740264) (lf 14832853203) (lf 1148555360443678942)) (node (node (lf 123705863905425) (lf 123157516910646) (lf 123705863905425) (lf 123705863905425)) (lf 4362592313) (lf 6913024035) (lf 3440925)) (node (node (lf 129205167038635) (lf 14362001487) (lf 129205167038635) (lf 129205167038635)) (lf 1925315) (lf 59930162339885) (lf 3342667)))) (node (node (node (node (lf 581639) (lf 3375457) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 139652339056726) (lf 4228259887) (lf 4228259887)) (lf 909391) (lf 61030076833839)) (node (node (lf 46732801155093) (lf 14227767303) (lf 46732801155093) (lf 46732801155093)) (lf 93696104730989123407855638) (lf 48934106603593) (lf 8121147481)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 139103053766869) (lf 3162371)) (node (node (lf 55528894275589) (lf 13422362688) (lf 55528894275589) (lf 55528894275589)) (lf 55531042086981) (lf 108203214782563847118569510) (lf 3309867))) (node (node (node (lf 110511187435657) (lf 3506539) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416605737) (lf 138554572243056) (lf 35737416605737) (lf 35737416605737)) (lf 132506252353681) (lf 111225344864161882050265136)) (node (node (lf 47830836387863) (lf 85772107743256) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558581) (lf 123709622509781) (lf 16980599019)) (node (node (lf 4228128799) (lf 126455380754476) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 52232909938719) (lf 3211529)) (node (node (lf 819750800968704134) (lf 14228676692) (lf 819750800968704134) (lf 819750800968704134)) (lf 7896134315035445444742) (lf 66527500755017) (lf 3359035))) (node (node (node (lf 1433745) (lf 3408249) (lf 1433745) (lf 1433745)) (lf 3691421747) (lf 12544200349672429731860) (lf 679987)) (node (node (lf 18143619768329) (lf 131951596797976) (lf 18143619768329) (lf 18143619768329)) (lf 66524816023593) (lf 123709622395033) (lf 139104060407996)) (node (node (lf 18144022470681) (lf 131953475846196) (lf 18144022470681) (lf 18144022470681)) (lf 69823350956063) (lf 123710025212113) (lf 3277079)) (node (node (lf 101166882300070) (lf 13422420040) (lf 101166882300070) (lf 101166882300070)) (lf 119311039013061) (lf 7181459499) (lf 3227975))) (node (node (node (lf 11879587985) (lf 10470088732) (lf 11879587985) (lf 11879587985)) (lf 11363446580124630417428) (lf 103367511432038939215151126) (lf 8523800631)) (node (node (lf 7969822190145161560200) (lf 123155772080156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94905178124558541550665770) (lf 14698569883) (lf 1148553160883421374)) (node (node (lf 2886000675) (lf 136351656640566) (lf 2886000675) (lf 2886000675)) (lf 4362543153) (lf 13134568226422340206628) (lf 3522847)) (node (node (lf 26941055131685) (lf 16107044943) (lf 26941055131685) (lf 26941055131685)) (lf 7315529805) (lf 132507057873069) (lf 3375445))))) (node (node (node (node (node (lf 1589382) (lf 3539285) (lf 1589382) (lf 1589382)) (node (lf 59926403915789) (lf 125358553464916) (lf 59926403915789) (lf 59926403915789)) (lf 14027432133) (lf 132507057823917)) (node (node (lf 1220629) (lf 12080701492) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 122610110881991) (lf 17114800375)) (node (node (lf 50031738724379) (lf 138548935098396) (lf 50031738724379) (lf 50031738724379)) (lf 9224227824150620029098) (lf 51133398294557) (lf 8523751521)) (node (node (lf 29140078338083) (lf 109963645616186) (lf 29140078338083) (lf 29140078338083)) (lf 680003) (lf 1933541) (lf 3227943))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 138553498501216) (lf 12819243183) (lf 12819243183)) (lf 1712209) (lf 140203907735783)) (node (node (lf 99516339658901) (lf 15033491552) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091751) (lf 66526426882121) (lf 136905708208312)) (node (node (lf 85837127663781805736280084) (lf 138549740404776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311925) (lf 139103322218701) (lf 3285391)) (node (node (lf 56628003282983) (lf 15301640256) (lf 56628003282983) (lf 56628003282983)) (lf 125908377215173) (lf 130857387475110) (lf 3375413))) (node (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (lf 35737416572945) (lf 6107603027) (lf 132507124760752)) (node (node (lf 84023517438318590189256710) (lf 102264782405656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953558553) (lf 136904298930391) (lf 17114816699)) (node (node (lf 6375858207) (lf 102266661453876) (lf 6375858207) (lf 6375858207)) (lf 139100905906333) (lf 140202833862871) (lf 3326221)) (node (node (lf 22542605918217) (lf 15301640259) (lf 22542605918217) (lf 22542605918217)) (lf 48933166964745) (lf 62129454227497) (lf 3375425))) (node (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (lf 3691405347) (lf 121510599237829) (lf 2056403)) (node (node (lf 84628054252196339615170568) (lf 94568469331996) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614297257) (lf 1794139) (lf 8523735103)) (node (node (lf 53328528744465) (lf 12214337590) (lf 53328528744465) (lf 53328528744465)) (lf 140200551866543) (lf 1013431976714698912) (lf 3490073)) (node (node (lf 32438747504683) (lf 126457259802696) (lf 32438747504683) (lf 32438747504683)) (lf 972891882211819656) (lf 1126030764565946538) (lf 3490121)))) (node (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 138552693194836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14832738501) (lf 139104127590573)) (node (node (lf 29139004465171) (lf 524295) (lf 29139004465171) (lf 29139004465171)) (lf 103366241173652) (lf 8191327264458147414166) (lf 17114783975)) (node (node (lf 10404369013426501148690) (lf 11274813480) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1548349) (lf 68725718556749) (lf 8389599297)) (node (node (lf 55528357437477) (lf 123157785346106) (lf 55528357437477) (lf 55528357437477)) (lf 1728707) (lf 15839568068) (lf 3408169))) (node (node (node (lf 22541666230281) (lf 3539301) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (lf 123709085556937) (lf 8855513644349823500462)) (node (node (lf 98966516727957) (lf 16107044871) (lf 98966516727957) (lf 98966516727957)) (lf 7010591510958326464662) (lf 53332287332377) (lf 8389615707)) (node (node (lf 121506572230805) (lf 11543248940) (lf 121506572230805) (lf 121506572230805)) (lf 33538661785629) (lf 139103053717661) (lf 3416479)) (node (node (lf 56628540203047) (lf 16912449600) (lf 56628540203047) (lf 56628540203047)) (lf 1026937276964839618) (lf 62129454243941) (lf 3506485))) (node (node (node (lf 9887797121270329483268) (lf 3359091) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849709) (lf 14430150867) (lf 974931)) (node (node (lf 118209782161559) (lf 109961363914776) (lf 118209782161559) (lf 118209782161559)) (lf 35737953542185) (lf 136903762043033) (lf 8389615709)) (node (node (lf 10671579287) (lf 109963242962996) (lf 10671579287) (lf 10671579287)) (lf 35738356244527) (lf 8265145767599913156766) (lf 3260687)) (node (node (lf 57727649128457) (lf 16107044931) (lf 57727649128457) (lf 57727649128457)) (lf 99135754527527676485877828) (lf 66528037642281) (lf 3547567))) (node (node (node (lf 3288473609) (lf 3539325) (lf 3288473609) (lf 3288473609)) (lf 12550840499) (lf 990910679573217428) (lf 2023543)) (node (node (lf 88520954912905) (lf 10469507100) (lf 88520954912905) (lf 88520954912905)) (lf 136901614280857) (lf 6376087579) (lf 140204310388959)) (node (node (lf 123705863954585) (lf 12214460470) (lf 123705863954585) (lf 123705863954585)) (lf 860289795624386718) (lf 7181475939) (lf 3277083)) (node (node (lf 10994520702001000833058) (lf 139651399532616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1794253) (lf 62129722662989) (lf 3244363)))) (node (node (node (node (lf 73735) (lf 3244383) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (lf 663631) (lf 1957999)) (node (node (lf 46731190542357) (lf 13422878792) (lf 46731190542357) (lf 46731190542357)) (lf 65425170161687) (lf 9076798001593970114710) (lf 16577781943)) (node (node (lf 102265185861787) (lf 11274936360) (lf 102265185861787) (lf 102265185861787)) (lf 68723839311931) (lf 123709890978005) (lf 8121098305)) (node (node (lf 29140078338053) (lf 138550948364346) (lf 29140078338053) (lf 29140078338053)) (lf 55531042054213) (lf 108203214782563847118798918) (lf 3522857))) (node (node (node (lf 79790579942186610048679940) (lf 3506535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416622125) (lf 138553901154406) (lf 35737416622125) (lf 35737416622125)) (lf 132506252353737) (lf 62129856946257)) (node (node (lf 30238247673875) (lf 16912449543) (lf 30238247673875) (lf 30238247673875)) (lf 9076653869361651826838) (lf 53332287234073) (lf 8255266875)) (node (node (lf 8117414157133615939724) (lf 117659287601196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399665309) (lf 69825498701911) (lf 3522821)) (node (node (lf 100617059377319) (lf 1597519) (lf 100617059377319) (lf 100617059377319)) (lf 98531217785703672605851654) (lf 66528037642343) (lf 3473719))) (node (node (node (lf 9961593105864873607174) (lf 3252619) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030800529) (lf 1744981) (lf 1007667)) (node (node (lf 1253401) (lf 123155503644696) (lf 1253401) (lf 1253401)) (lf 66524279119913) (lf 136903762026697) (lf 139105000063164)) (node (node (lf 14966579351) (lf 123157382692916) (lf 14966579351) (lf 14966579351)) (lf 35738356211743) (lf 53332690051105) (lf 3490067)) (node (node (lf 89464347826477860678582280) (lf 16912449603) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 99135754527527676485861384) (lf 7449976939) (lf 3342661))) (node (node (node (lf 10805715081) (lf 10200743943) (lf 10805715081) (lf 10805715081)) (lf 93089501971846011145191444) (lf 1761367) (lf 8121147447)) (node (node (lf 7969822190145161576596) (lf 10469629980) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1116994424628740248) (lf 16846135515) (lf 1148555360443678910)) (node (node (lf 725166411895472272) (lf 125356540198966) (lf 725166411895472272) (lf 725166411895472272)) (lf 4362592305) (lf 1876069) (lf 3490077)) (node (node (lf 102266259734699) (lf 15033172047) (lf 102266259734699) (lf 102266259734699)) (lf 1925339) (lf 110016824881924623630434348) (lf 3178833)))) (node (node (node (node (lf 1122439) (lf 3408225) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 125359358771296) (lf 7449485359) (lf 7449485359)) (lf 1712335) (lf 69826438291503)) (node (node (lf 29139004465157) (lf 14228185172) (lf 29139004465157) (lf 29139004465157)) (lf 93696104703966975552176150) (lf 66526426882133) (lf 13872496543862660726840)) (node (node (lf 51129237069845) (lf 125355600674856) (lf 51129237069845) (lf 51129237069845)) (lf 68723570860077) (lf 139103053766813) (lf 3187075)) (node (node (lf 1368103) (lf 647232) (lf 1368103) (lf 1368103)) (lf 55531042021381) (lf 108203214782563297027211302) (lf 3440941))) (node (node (node (lf 110512261177481) (lf 3309933) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055115281) (lf 139654083887216) (lf 26941055115281) (lf 26941055115281)) (lf 8265082710607389065360) (lf 132507192107217)) (node (node (lf 47832447000599) (lf 92369177608216) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813353) (lf 119311441764553) (lf 16980599003)) (node (node (lf 2080595991) (lf 131952938975276) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 69825364418591) (lf 3227913)) (node (node (lf 1035923583082487942) (lf 14362001475) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8486430125394151096454) (lf 66527500754985) (lf 3391803))) (node (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (lf 3959857203) (lf 12544182333624451366932) (lf 13651140118577370775602)) (node (node (lf 48930482233367) (lf 136349643374616) (lf 48930482233367) (lf 48930482233367)) (lf 66524816023577) (lf 136904298930329) (lf 2089087)) (node (node (lf 35736342749209) (lf 136351522422836) (lf 35736342749209) (lf 35736342749209)) (lf 34638576148527) (lf 123710025179345) (lf 3375385)) (node (node (lf 96768366002312) (lf 116561655005256) (lf 96768366002312) (lf 96768366002312)) (lf 972891882211819716) (lf 109412288176133265261609002) (lf 3342663))) (node (node (node (lf 14027202705) (lf 11274616839) (lf 14027202705) (lf 14027202705)) (lf 11363464594523139899412) (lf 103367511405016791359471638) (lf 7986798679)) (node (node (lf 1269787) (lf 125354795368476) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665754) (lf 9224371956933029675162) (lf 8523849849)) (node (node (lf 6644129827) (lf 138550679928886) (lf 6644129827) (lf 6644129827)) (lf 4362477601) (lf 13134550210374361710628) (lf 3178785)) (node (node (lf 26941055131661) (lf 16643981391) (lf 26941055131661) (lf 26941055131661)) (lf 6241755205) (lf 139104127639781) (lf 3391829))))) (node (node (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 126458065109076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 14832771277) (lf 139104396091597)) (node (node (lf 15944596496403) (lf 12214255623) (lf 15944596496403) (lf 15944596496403)) (lf 103366442524850) (lf 122610110881943) (lf 16712130791)) (node (node (lf 32437673615379) (lf 94569274638376) (lf 32437673615379) (lf 32437673615379)) (lf 9224227824150620029082) (lf 53332555767885) (lf 8523751489)) (node (node (lf 55528357404707) (lf 13893058618) (lf 55528357404707) (lf 55528357404707)) (lf 811075) (lf 15839568068) (lf 3309863))) (node (node (node (lf 22541666164741) (lf 3424613) (lf 22541666164741) (lf 22541666164741)) (node (lf 11745452199) (lf 139653010145376) (lf 11745452199) (lf 11745452199)) (lf 53331750363153) (lf 140203907735727)) (node (node (lf 117108525703317) (lf 15301927012) (lf 117108525703317) (lf 117108525703317)) (lf 105015777091735) (lf 48934106505241) (lf 16711876792)) (node (node (lf 85837127663780156267462668) (lf 98967589650476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35738221912093) (lf 123709890863261) (lf 3293443)) (node (node (lf 56628540153895) (lf 15435874368) (lf 56628540153895) (lf 56628540153895)) (lf 125908377247941) (lf 135255433986214) (lf 3391797))) (node (node (node (lf 24740957921293) (lf 3342703) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446953) (lf 5704933395) (lf 132506990543024)) (node (node (lf 84023517546408279781031942) (lf 10201071640) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524816023607) (lf 123709622509721) (lf 16846250171)) (node (node (lf 86441664369572614550798358) (lf 12080119860) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 851282596235411612) (lf 140202833862815) (lf 3162383)) (node (node (lf 57727649128487) (lf 15302418532) (lf 57727649128487) (lf 57727649128487)) (lf 57729259986953) (lf 66527500738633) (lf 3408193))) (node (node (node (lf 1140957193) (lf 3416479) (lf 1140957193) (lf 1140957193)) (lf 3691405331) (lf 121510599237781) (lf 2056371)) (node (node (lf 84628054252200188107210760) (lf 98966515908636) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297241) (lf 6376104027) (lf 8523604031)) (node (node (lf 53330676293657) (lf 12214362166) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866527) (lf 1013431976446263456) (lf 3522841)) (node (node (lf 32438613270563) (lf 131954818023496) (lf 32438613270563) (lf 32438613270563)) (lf 972891882211803272) (lf 1941613) (lf 3539273)))) (node (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511147) (lf 123159664394326) (lf 103915728511147) (lf 103915728511147)) (lf 15906480325) (lf 139104127393965)) (node (node (lf 46732801122323) (lf 1105984) (lf 46732801122323) (lf 46732801122323)) (lf 103366442524820) (lf 9076798002144061571222) (lf 17114783959)) (node (node (lf 102815008792731) (lf 11274838056) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026805) (lf 51132995575837) (lf 8389533761)) (node (node (lf 29139809902597) (lf 125356808634426) (lf 29139809902597) (lf 29139809902597)) (lf 1613893) (lf 1892455) (lf 3424553))) (node (node (node (lf 40133852274697) (lf 3359079) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 132505178579145) (lf 9372026984762365821102)) (node (node (lf 116558702772373) (lf 16107233392) (lf 116558702772373) (lf 116558702772373)) (lf 9076653869361651925158) (lf 66526426865737) (lf 8389615675)) (node (node (lf 103914654638229) (lf 13087637548) (lf 103914654638229) (lf 103914654638229)) (lf 68723570810925) (lf 139103053652125) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 17046683712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1630279) (lf 66527500755045) (lf 3522869))) (node (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 14698586323) (lf 974899)) (node (node (lf 118209782210711) (lf 10201194520) (lf 118209782210711) (lf 118209782210711)) (lf 35737953542169) (lf 123709622493385) (lf 8389501021)) (node (node (lf 12819095707) (lf 12080242740) (lf 12819095707) (lf 12819095707)) (lf 35738356244511) (lf 9371954918371161129118) (lf 3293455)) (node (node (lf 89462576903014139050622984) (lf 16107724912) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 99135164195684672269221896) (lf 62129453998121) (lf 3178821))) (node (node (node (lf 5435957257) (lf 3383707) (lf 5435957257) (lf 5435957257)) (lf 12550856883) (lf 972894631594852500) (lf 8523817079)) (node (node (lf 101715631349909) (lf 10469531676) (lf 101715631349909) (lf 101715631349909)) (lf 136901614182553) (lf 6107586587) (lf 140204310388927)) (node (node (lf 123705863938201) (lf 116560447045686) (lf 123705863938201) (lf 123705863938201)) (lf 1144019321196232862) (lf 6778806307) (lf 3326235)) (node (node (lf 10994736874783114616866) (lf 14227767375) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1925325) (lf 62129722662957) (lf 3260747)))) (node (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 136353804124246) (lf 3288719403) (lf 3288719403)) (lf 647239) (lf 69826572574823)) (node (node (lf 29138736029701) (lf 1105999) (lf 29138736029701) (lf 29138736029701)) (lf 93694038668630720082395158) (lf 1777753) (lf 16577650871)) (node (node (lf 119857371906203) (lf 116559507521576) (lf 119857371906203) (lf 119857371906203)) (lf 33539064504365) (lf 139103322218715) (lf 8120967233)) (node (node (lf 55528894341157) (lf 548928) (lf 55528894341157) (lf 55528894341157)) (lf 46734143692805) (lf 108203214782563847118798886) (lf 3195179))) (node (node (node (lf 79791760533807327459983364) (lf 3539303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416622121) (lf 139653412798566) (lf 35737416622121) (lf 35737416622121)) (lf 123709085524113) (lf 7584161841)) (node (node (lf 47830433718291) (lf 16912539772) (lf 47830433718291) (lf 47830433718291)) (lf 9076653868811560468630) (lf 66526963769369) (lf 8255135803)) (node (node (lf 8117414157133615890572) (lf 123156845821996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021045) (lf 53332690001951) (lf 3547567)) (node (node (lf 127005875314855) (lf 1695939) (lf 127005875314855) (lf 127005875314855)) (lf 98531217821735768159698950) (lf 62129454243913) (lf 3506487))) (node (node (node (lf 1187975) (lf 3342711) (lf 1187975) (lf 1187975)) (lf 797232803100295312) (lf 46734814781461) (lf 811091)) (node (node (lf 18143619768341) (lf 125354526933016) (lf 18143619768341) (lf 18143619768341)) (lf 66524279119897) (lf 136903762026649) (lf 139104999932092)) (node (node (lf 14966841503) (lf 125356405981236) (lf 14966841503) (lf 14966841503)) (lf 69823350956087) (lf 106389051217826615441096736) (lf 3211543)) (node (node (lf 89464347826477860678565896) (lf 16913031292) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 119310502125765) (lf 7315742763) (lf 3162439))) (node (node (node (lf 11879456905) (lf 10201653272) (lf 11879456905) (lf 11879456905)) (lf 11363464596172608782372) (lf 103367511432038939215151174) (lf 8523800679)) (node (node (lf 7969822186296669536392) (lf 116558702215196) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116994424494424216) (lf 14832853147) (lf 1148555360443547838)) (node (node (lf 1008894837821505680) (lf 126456051843126) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4362592289) (lf 59930162520133) (lf 3522845)) (node (node (lf 128654538801323) (lf 15301640271) (lf 128654538801323) (lf 128654538801323)) (lf 1053962173398220994) (lf 132507057873125) (lf 3260753)))) (node (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 126458870415456) (lf 3154468903) (lf 3154468903)) (lf 1695943) (lf 110621361578709332567638062)) (node (node (lf 46731190509573) (lf 14362001415) (lf 46731190509573) (lf 46731190509573)) (lf 93696104730989123407757334) (lf 48934106603545) (lf 16712122584)) (node (node (lf 18143888187405) (lf 126455112319016) (lf 18143888187405) (lf 18143888187405)) (lf 68723570860061) (lf 123709890928845) (lf 3195139)) (node (node (lf 30239321546787) (lf 14227767360) (lf 30239321546787) (lf 30239321546787)) (lf 97926090784102505085681668) (lf 131407143297191) (lf 3457325))) (node (node (node (lf 110512261243017) (lf 3162479) (lf 110512261243017) (lf 110512261243017)) (node (lf 62125695672361) (lf 138555109113976) (lf 62125695672361) (lf 62125695672361)) (lf 8855378520966094717072) (lf 132507124990160)) (node (node (lf 47830836371475) (lf 94568200896536) (lf 47830836371475) (lf 47830836371475)) (lf 31339772813337) (lf 136903762043093) (lf 16980598971)) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (lf 103915996946589) (lf 105785658228184424664121374) (lf 3293449)) (node (node (lf 1035927981531652230) (lf 14362894422) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8486466157489704943750) (lf 57731273269289) (lf 3277119))) (node (node (node (lf 1433735) (lf 3506553) (lf 1433735) (lf 1433735)) (lf 3557187619) (lf 12544200348022960848916) (lf 2056439)) (node (node (lf 18143619751945) (lf 138548666662936) (lf 18143619751945) (lf 18143619751945)) (lf 101717107974297) (lf 136903761928345) (lf 8523833439)) (node (node (lf 35736342732825) (lf 138550545711156) (lf 35736342732825) (lf 35736342732825)) (lf 69823216705591) (lf 123709890961617) (lf 3408153)) (node (node (lf 101166412513416) (lf 117661166649416) (lf 101166412513416) (lf 101166412513416)) (lf 7969930299079227113608) (lf 16040960235) (lf 3375433))) (node (node (node (lf 7674638256168252833928) (lf 11275395112) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363464596172608667668) (lf 103367511432038939215052822) (lf 7986798647)) (node (node (lf 32437673631771) (lf 126454307012636) (lf 32437673631771) (lf 32437673631771)) (lf 94905178115550791936065562) (lf 1810525) (lf 8523849825)) (node (node (lf 87650737709102135901454371) (lf 139650191573046) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 96716463925156082222497824) (lf 13134568224772871192612) (lf 3359011)) (node (node (lf 59926403964965) (lf 16912449615) (lf 59926403964965) (lf 59926403964965)) (lf 7315497029) (lf 139104127639725) (lf 3424597))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x291615d82c51181 0x222444782c71165 0x29263318286948f 0x17062e085af1461) (w 0x170451485b51455 0x17061d2846a8b6b 0x292e0b8816b00c5 0x1e8a526c43b0c8d)) (q (w 0x154125874710c2 0x1e8e43387a68497 0x219c42d4a4f90b6 0xc395872894a3) (w 0x294e39787a88e53 0x1fb252ac5210da5 0xc1f4872110aa 0x2966042828c94af))) (q (q (w 0x16602c805b06d9 0x1ff252dc6010b09 0xd8c1a34a5d90ce 0x1f2e39b87ca94bf) (w 0x9e2530c80506fe 0x114424a4a6384b6 0x299e425882894cb 0x29ae2bd8a698f56)) (q (w 0xc390c7230e41 0x26141b1896a8e47 0x1d224c2c25d04b6 0xc02a871f10c6) (w 0x29be17086a094db 0x12538c85d0f91 0x1ec24d9c8951366 0x29d63e28a7390de)))) (q (q (q (w 0x8ec0d3837f0532 0x20ba53bc67f0586 0xbac350482f90de 0x29ee08a84fc94f3) (w 0x9ac16f80a90515 0x29fe21d856494fb 0x1a8a540c0a50515 0x2a161738a8389ae)) (q (w 0x191a03fc02500fd 0x2a261bf8a878466 0x200a545c25d04f1 0x294c43448038e66) (w 0x2a3e221865c951b 0x1a82548c19104ed 0x18142c24a938d0a 0x62c4f18931152b))) (q (q (w 0x2a661c7845c952f 0x1d4254dc18b04ed 0x1f74395c0550e56 0x1d1c43087388ea3) (w 0x197254ec0550072 0x200c3d64a9f909a 0x2a8e433875e9543 0x18f42b247a78f4e)) (q (w 0x2a9e226848a954b 0x19aa3d7c7370f5d 0x6dc2d34aa9889e 0x2ab6226848e9557) (w 0xac2557c6bf0cd5 0x9ac1434ab184d6 0x1ee639b87b89567 0xa1a55ac68b0d49))))) (q (q (q (q (w 0x177c2d04ab7866e 0x2aee22684909573 0x207a541c2ed1505 0x1a1c350481f9042) (w 0x2afe290846c957b 0x2afa560c52d0dad 0x103c36d4ac389a2 0x2b1e291846c958b)) (q (w 0x1622564c6610d3d 0x1a1c34f4acb88c6 0x2b3e268869e959b 0x1a82568c6630515) (w 0x1faa569c28b0cc6 0x1541f4874910c6 0x1ec4437875c95ab 0x24c256bc0e30f63))) (q (q (w 0x12fc3514ad98476 0x54408b4adb8d12 0x2b76539878a82a3 0x29da524c2ed1491) (w 0xbac3534adf8696 0x2b8e1708ab495c3 0x26cc26f84cb142d 0x2b9e3428a7895cb)) (q (w 0x260e4c1888b0009 0x15a2413c85d104d 0x27c40314ae9886a 0x136457049f1913a) (w 0x2bb626f86a695d7 0x2446488887f0009 0x216a577c60d0b09 0xe942c44af194ba)))) (q (q (q (w 0x1e5e431879695e7 0x1f1a57ac32306fd 0x2bd413a8af78f46 0x183436a4af58646) (w 0x22cc4e9800495f3 0x22bc4e7800493a7 0x1da64318768939f 0xee42d347578eae)) (q (w 0x223c4cc800495f7 0xcc428886d09333 0x2bfe347848e95fb 0x3ca580c44308b9) (w 0x1f1c1bf4b038162 0x2c1e30486d4960b 0x2092584c3890b11 0x24bc0024b0b90ce))) (q (q (w 0x2944412492f9102 0x1e7e425879e94a3 0x1eaa3bbc7370eed 0x840ef4b0d8e62) (w 0x8940a48062961f 0xad633182b49623 0x2c4e414884b1001 0x9ec58aca690af9)) (q (w 0x15ac2d7857c962f 0x21dc46580049633 0x21ae425886a9197 0x1dce3ff885d0ee5) (w 0x1ffe3438689077d 0x12584cb090009 0x1a4c248494b9296 0x1b141854b1b8772)))))) (q (q (q (q (q (w 0x2c7e1a5837e963b 0x1824590c6b90da5 0x2c9631286f49647 0x2c9e21a84db07c9) (w 0xa1a594c4dd0d4d 0x10343694b2b8682 0x52c0ba4b2d881e 0xa1a597c5610ad2)) (q (w 0x18243234b31861a 0x13fc3694b3384a2 0x182436d4b358bce 0x163259cc341166f) (w 0x1a1434f4b3b8c02 0x1dc64338770967b 0x2cfe226868f0921 0x2d0619083251281))) (q (q (w 0x2d0e30486bf0da9 0x234a44ec89d0009 0x125c264845d0886 0x2d1e550845c968b) (w 0x28825a4c1b500c5 0x125a5c7170e2a 0x14a436b4b4d90f6 0x10d426d8568969f)) (q (w 0x252e442894a96a3 0x2272478c8f11699 0x1af41fb489d9376 0x15a25a6c6bb1377) (w 0x270c0024b53885a 0x2d560b789c3914a 0x2bb25abc6b90dad 0xd8c1584aed85de)))) (q (q (q (w 0x2d6e19e86d696b3 0x270a5aec2ef0d4d 0x1b145214b5f8e2e 0x5bc0794b618d7e) (w 0x25a64b4800496c7 0x2d962a2868f0ded 0x18a4dbc9b70009 0x2c7a5b3c36506ce)) (q (w 0xc444ca4b69861e 0x1cce399877496d7 0xfa23bac5e70da5 0x2bc14647eb8fd6) (w 0x2dbe2f3820c96db 0xa6a5b1c4db16c5 0x28b25b8c67b06be 0x9da5b9c95d0322))) (q (q (w 0x2dde2be8b7594d2 0xbea5bcc6510caa 0x196c22e4b7b8d66 0x2df604d84b104f2) (w 0x2dfe1e8806f0799 0x15e25c0c44308f5 0x26ea2eac5d50bb2 0x1b6c36b85f90c0e)) (q (w 0x26ee0a781148bb3 0x9da5c1c56b0af5 0xfa25c2c25d061e 0x18a38ec71d0fd2) (w 0x1ae459247e98872 0x2e1e1dc85a0964b 0x11aa5c4c24f00c5 0x17e431f4b8b889e))))) (q (q (q (q (w 0x17f42c24b8d8c46 0x2e462278470971f 0x52e0a5807b00c5 0xd843a688430f7d) (w 0xcbc13b47bf80aa 0x201e4378806865f 0x2e425c9c09b04fd 0x293c13b4b918a36)) (q (w 0x1b542068b4c949f 0x16fc0e945d98bb2 0x69c0e84b4d834e 0x6414e4b958b66) (w 0x69c14c4b97802e 0x1a4c57d4b998cfe 0x2e6e06682b295f7 0x15ea5cec4cd1599))) (q (q (w 0x21a441486d10ca2 0x1ea43d5872f0e62 0x1ea653887608e5f 0x1d922c3c6050b0d) (w 0x22e400247659042 0xd7414c49d993b2 0x144109435d8346 0xfa439287ee80a3)) (q (w 0x1c9630786da8427 0x1a723f7c6b913b1 0x19c42578b9f8b76 0x2e8e04d845c9743) (w 0xb9c5d2c4dd0d45 0x2ea601980e8974f 0x136434f4bab8962 0x2ea25d7c65f175b)))) (q (q (q (w 0x13343514ba982c2 0x2ece17382ae9763 0x2c025dac39508c1 0x132434f4bb7872a) (w 0x2ed62558bb49773 0x2eee2be865708b9 0x2ed25dec4df0d3d 0x2f060508bbf8a16)) (q (w 0x38a5e1c2ef1761 0x16025e2c4ad02ce 0x38a5e3c3950b86 0x21bc42645558aaa) (w 0x19f422e8a8f0ff6 0x15e2426c56b0886 0x2c2c3c64a8f8ad6 0x1ff25e5c5811793))) (q (q (w 0x20945dd4aa39546 0x1fb41f448258ffa 0x15f4589845c8fdb 0x216c34e864b0c9a) (w 0x1e3a396c8250e5a 0x2545d4482594e2 0x1e3e42e878e94e3 0x110c34e8af108b5)) (q (w 0x940ee4af18ce6 0x1cc63988790979b 0x19942b4840508d5 0x293e527869c880b) (w 0x16525e7c4d70d3d 0x3a25e8c3b10ad6 0xb4c13a8bd38f4e 0x15213ac25d0322))))))) (q (q (q (q (q (q (w 0xb3c4d747498e92 0x1cde39b876697ab 0x1d823b3c12f0159 0x12d45d4476190ba) (w 0x20a6435882890bb 0xa6a435c3b10b31 0x1a8a5d4c0bd0d02 0x2c343c84bd7898a)) (q (w 0x116a586cb930f23 0xe545474bd98cb6 0x2f6e167827e951f 0x1f825eec19d0565) (w 0x1ff63fe83d110ce 0x9ea545c31b1515 0x29b25efc19104b6 0xcba5f0c0b9016a))) (q (q (w 0x194c22d4be384b6 0x2f9e26c86a697cb 0x98c1bf8a751751 0x116a53ac2c50696) (w 0x15cc52b4be98a12 0x2c4c2bc4beb8ae2 0x126c1ca845d17db 0x20a42bd4bef8886)) (q (w 0x20a632a86590da2 0x13f2213c42707a5 0x1a2434f4bf18a36 0x2fd612d829c97e7) (w 0x2fde12e830f04f1 0x3a45fcc7a704f1 0x2e545e4857a97f7 0x2ac25fec56b0b66)))) (q (q (q (w 0x2a8c22d4ab185c2 0x12b404d8bfa97ff 0x1fce3f983e89803 0x26ba601c09317f5) (w 0x1a1c3524c05864a 0x9e4550845a980f 0x302e3d880e69813 0x25fa606c68b0d41)) (q (w 0xa3a607ca1b0d02 0x19fc4bf428f85d6 0x201c3ef4c11946e 0x199c15086f49827) (w 0x1a3431285a08543 0x1cf642a873c982b 0x1f4a60bc0b308f9 0x1c6c00147d390aa))) (q (q (w 0xc6c13e471b90c2 0x178c0fb4c1984ba 0x222e44580629837 0x302260ec38f0b05) (w 0x168a60fc64f0c9a 0x26fc0024c218c4a 0x308e221847c937f 0x1162612c22f03b5)) (q (w 0x10743224c27983a 0x17dc2c24c298846 0x1bec32f86f88bef 0xda41b580628df3) (w 0x7401183e48df7 0xe241c583dc9857 0x65c0c5891c985b 0x2e1e3498b86985f))))) (q (q (q (q (w 0x101e206840707b9 0x2762618c0b308f5 0x177c1fb4c338cde 0x30d632286470822) (w 0xac415780c91691 0xabe4e580048193 0x3d24b4c88912d1 0x110c22d40f5810a)) (q (w 0x2d261c785889397 0x15f261bc5891349 0x190a22bc65708ae 0x30222fdc6230bf6) (w 0x18943224c398142 0x21ec5b188769877 0x1243dc01f003a 0xe241d643f187e2))) (q (q (w 0x2d8e6168c34875b 0x30b6339867512e1 0x13de27a84f7060d 0x118261ac25b1731) (w 0x64449c4c3d983a 0x11843028c1c987f 0x310e1dc8c149883 0x124a3a6c8430e99)) (q (w 0x124a622c6930772 0x159a246c48d0cc2 0x1bd2249c421083a 0x18543204c478c52) (w 0x1d1c430877c9893 0x1894320477d80aa 0x313622b84589897 0x14e629e853915a9)))) (q (q (q (w 0x16a229ec1911455 0x64446b4c4f8c4a 0x188c37a4c51917a 0x1b1c0f9830498a7) (w 0x222a0f9c26f0672 0x334246488b930e 0x22e434882b6930f 0x9e262ac01f0042)) (q (w 0x13c437b4c5797b2 0x160c51544f589ea 0xc390876a98b3 0x1dae36383048e43) (w 0x18a17fc10b05fd 0x2a7a126c253049a 0x174434e4a9f90de 0x317632c857a98b7))) (q (q (w 0x1eea588c07b1621 0x173451547bb90de 0x179c3204c5f8b92 0x1c7e38f800298c3) (w 0x11ea3a6c74d00a9 0x158a631c443017a 0x271c0024c658a8a 0x319e2b58596938f)) (q (w 0x306a634c43700c5 0xe2c1de4c1b8456 0x18c62118630877b 0xefa1ddc38b0775) (w 0x10842a643bf8716 0x18be211862e8a9b 0x114a1d5c3890755 0x10842a74453871a)))))) (q (q (q (q (q (w 0x6fe01081be8a9f 0x18b20ddc0210375 0x840de44238846 0x34600f80d0837b) (w 0x10f2069c01f01a5 0x107421f443d883a 0x10e00e8042883b 0xea2020c01d0081)) (q (w 0xe2c3ff43a98712 0x52e210814a887f 0x312210c68b1561 0x5c06340c5802e) (w 0x10ae20a842a818f 0xed21d9c01b0765 0x6c1db43b58036 0xd600a8034876f))) (q (q (w 0xe201bc015006d 0xe041cf4039802a 0x14fe20c853e873f 0xe822a0c4190a81) (w 0x105421443a18702 0x187e20d861e8853 0x6ba0d8c0190361 0x640d941af8032)) (q (w 0x18b61318b708367 0xa823ffc5af1705 0x113c5f842a18cc6 0x2da615d8b689563) (w 0x3032202c51f0809 0x127c6314b7185ca 0x2a7600a8a9c9707 0x176256fc31115bd)))) (q (q (q (w 0x127457845d98712 0x29c62558a7095e3 0x2d125f5c38717d5 0x5c5f04b4589be) (w 0x2d8e6148b6297c3 0xa064c2e30191 0x1cd400840038e4e 0x1c9e3a580548023)) (q (w 0x15239ac74700a9 0x1d5404140558e9e 0x20e3a980828e8f 0x51a3a5c779028d) (w 0x1e040bf41478ef6 0x5fe3bf817e8e9f 0x17721f4c7f107d1 0x20ec2ee47539072))) (q (q (w 0x1d56427865c8bbb 0x19723bcc8530cb9 0x215c341465d90a2 0x20e43780828d07) (w 0x1d4a0bfc86f02fd 0x212c3f1475390de 0x1dfe42588328ef7 0x1d3a3c0c84b1091)) (q (w 0x20843f2474f9096 0x1f96410880c8fc7 0x1ef23a3c8210e8d 0x219c3aa47bd90ce) (w 0x1e863e687a08eab 0x423cac7cd0f29 0x1f340a340118f9a 0x1f3643087d6828f))))) (q (q (q (q (w 0x1cd23ebc861107d 0x218c3e8473590c2 0x1c7e431871e8fa3 0x1f6a3f5c8630fd5) (w 0x21543ac47db90aa 0x1e1642a87848eb3 0x1cfa3f8c8430fed 0x205c001473f902e)) (q (w 0x15640b80548007 0x1d021f4c81707d1 0x1f0c3a247418f86 0x1dbe3e1876e8e8b) (w 0x123c4c7c30f11 0xfac00243898712 0xe361c6800487d7 0x121f9c3f30009))) (q (q (w 0x26d4002438b8716 0x164eb80048f87 0xeca1fbc89307ed 0xe0c1da43b38706) (w 0xede1c183b6876b 0xed21d9c4170765 0x105c1db43b5882e 0x1fde44c89b6876f)) (q (w 0xeea1dec41f0779 0x107c1df43bb883e 0x107e20f843e877f 0x1f0a1c5c0230715) (w 0x22641fb443f912e 0x1f0e35e8ab087ef 0xaba406c8a7138d 0x22844df42af9156)))) (q (q (q (w 0x1645b8004902f 0x2b7a410c6811705 0x1fdc031483384c6 0x20e61c4847080c7) (w 0xa6a41dc25b0531 0x64447e483f84b6 0x984391484391c6 0xd8c58e484984be)) (q (w 0x1a4c1de484b84de 0x1eca349c48d091e 0x20fc13c884f8f46 0x12dc465485184b6) (w 0x12a440b44b79386 0x18a42f248539196 0x215e395881890ab 0x27044fa88a314d9))) (q (q (w 0x218e332846c90c3 0x219e48a890f14d9 0x21be50e85c91235 0x75a449c67b0531) (w 0xc9c4954899831a 0x103c1d449b58626 0x26fe2c48585136f 0x271e34386891425)) (q (w 0x26d4472831111d5 0xb0c16288bc936b 0x2ac62f3857a93af 0xede20b8751076d) (w 0x1d463db87e508f9 0x39256fc18d17f9 0x1e6c0f74a5994b2 0x15944e1479b8006)))))))) (q (q (q (q (q (q (q (w 0x123c011838c963b 0x26c13c4b83891a 0x30a6262869e97e3 0x832631c4c51599) (w 0x75a023c23d008e 0x3a211ec0330b9e 0x30a20b2c02d02ca 0xe545dd4c298d12)) (q (w 0x155422d4c6b8b96 0x15ac2cc45559042 0x1552637c1a718db 0x1eb440387651006) (w 0x2f422184ad0f4a 0x1c9c3ed83b48aab 0x31ce26486a498e3 0x15f263ac38d0cd5))) (q (q (w 0x28c52b4c77872a 0x8bc0dd4c79811e 0x6742d34c7b8b42 0x169c117862e98fb) (w 0xb84559462f8b42 0x28440c689349567 0x32061eb858898ff 0x12b404a850b08b5)) (q (w 0x33c2a7848a9907 0x153e403875c819f 0x110c2568bc508f6 0x2ee63448bb8990b) (w 0x321e0b3815f11f5 0x392537c68b14dd 0xa2c15980850166 0x322613581d5033a)))) (q (q (q (w 0x252a645c18d0af5 0x1cdc6444c8d94de 0x29745da4c8f8f2a 0x20b42be4c918ebe) (w 0x325653789689927 0x15f464bcb0b0fc1 0x32445384c9987a2 0x1fe2538c0950a16)) (q (w 0x16cc2bd4c918e52 0xd6c3934c9b8ad6 0x1dfc3d54c9d86b2 0x21241d9827b0b2a) (w 0x33c24847db8fb6 0x327e3c881d6819f 0x328600b801501c9 0x328e1a286091201))) (q (q (w 0x75a61fc18b187d 0x18244e74ca58e62 0x2e4c3d38baa994f 0x32ae2588c6a9953) (w 0x32b60ce80b3056d 0x12c0f4871d0e85 0x2e8a0f4c20d0412 0x1ebc401827b0cb6)) (q (w 0x1c762be882d1056 0x19aa657c3430dad 0x140422d4cb188a2 0x15b42bd4cb3888a) (w 0x55406945e98bd2 0x32de042828a996b 0x2f5a3a7c1eb0e9d 0xe6c3f54cb98d12))))) (q (q (q (q (w 0x2a7a65dc5e90b02 0xe8265ec385070e 0x111c22d845d07fa 0x1cd43a487cf0e3e) (w 0x330604d8bf6997f 0x330e22284e708b5 0x33160ae814301c5 0x742663c60d0db1)) (q (w 0xe0422e4cc98466 0x20442894ccb870a 0xff422e42138426 0x33363f583fd88b6) (w 0xe82667cc5518e9 0x18345154cd18fa6 0xd041a188e499a7 0x335e1a188ec99ab))) (q (q (w 0x336600b801501cd 0x116c66dc3fd0425 0x58c0744cdd9986 0x60c2bd4cdf805a) (w 0x338e1a486f499c3 0x2fc2672c7ef0dad 0x180449c4ce784ba 0x10d42b24ce9927a)) (q (w 0x334e3048cd299d7 0x2f72676c601139d 0x1592677c1d30166 0x33b44064cf18862) (w 0x33d630086d299e7 0x17a465d85ed0fd5 0x32b665681d49977 0x1fca67bca951281)))) (q (q (q (w 0x194c35a86b707fa 0x9c0c981d699f3 0x32b665680e699f7 0x2e8a67ec1630e4d) (w 0x130c2b14b499692 0x33862b78ce099ff 0xea2680cb97110d 0x270456a405180a2)) (q (w 0x273456a4d039146 0x98c5cc4d05915a 0xc5418d89469a0f 0xe740c98bba9a13) (w 0x1d22685cb0b14ba 0x151467f47978f2e 0x196c22382fe99ff 0x1fb42b7872285ff))) (q (q (w 0x188c36086f29a1b 0x344632b85989a1f 0x28c21aec26306b9 0x2bee4f38a1515f6) (w 0x9a613484470ea9 0x1172689c56d1915 0x189431f4d15888e 0x27841dc8a0e9a2f)) (q (w 0x340e4fa8d029a33 0x2fa268dc38b1829 0x56c0924d1d895a 0x127c4e540ff81fe) (w 0xcfe19f8ab282b7 0xe044a487fd1745 0x1ff62588383070a 0x2c0268fc6851759)))))) (q (q (q (q (q (w 0x1a246394b01893e 0x168431581ba98e7 0x1eda0ddc6870b4e 0x1314632462b8fca) (w 0x2540af8baa98cb 0x13642b44d2185b2 0x31ec2d34d23886a 0x30544ac4c7b8d0e)) (q (w 0x349633c867d12c2 0xf42693c6150b29 0x30762df83b1183a 0x314a609cc1307a5) (w 0x314e36383630d22 0x1c7a694c545154d 0x29b2133c26504ce 0x1c9a695c0bb016e))) (q (q (w 0x295a29dc7ed0a76 0xaca224c4490896 0x344a16fc26b05be 0x150c2b14d138bd6) (w 0x151c6344d2d8a2a 0x11aa634c5630ad2 0x1dfc3da4d2f8756 0x69c5cc859b1a63)) (q (w 0x148c053846c9a67 0x34de5388a2e9a6b 0x9ea38ec1910e39 0x196432b8d39968e) (w 0x1c7616981910e3a 0x2df63d18a5d16f9 0xccc1434d3b8f8e 0x18d41e6428784da)))) (q (q (q (w 0x2004417877b0b2a 0xec45f78b010ff6 0xe542b584b10cfa 0x96c1ab829a9a7b) (w 0xc8c1ab88509a7f 0x2e2612a8b889a83 0x19ec15d80a11a81 0x2ea431588209a87)) (q (w 0x240058d389a8b 0x351e0cd827a9a73 0x297413d800f1745 0x34e4074875f0f46) (w 0x89c0fb4d49812e 0x1c7c3ec83b2844f 0x193422184470b32 0x8b411786f49a97))) (q (q (w 0xa1e17582869a9b 0x2a9e34484bf154d 0xc74476833f1259 0xc764c0831f1a12) (w 0xc7e0b382cf1801 0x260a19fcaa104f1 0x1fbc67a4c01862a 0x3546334846c9a9f)) (q (w 0x1612412c82503a9 0x349c3794ab99572 0x354e59683aa9a4f 0x8f616c82470479) (w 0xdfa6aac5210dad 0xbb45d24d578f92 0x2b4e1758ad2974b 0x160a6acc7e51069))))) (q (q (q (q (w 0x38a2ecc6010bb2 0x1ae43354d5b82c2 0x153c0714d5d8d0a 0x13443514d5f88f6) (w 0x263e52d898e9ac3 0x38a6b1ca9f0f49 0x57c22d8d659546 0x1c7604d871c9acf)) (q (w 0x2142589cb1308b1 0x8c42114d698136 0x35b63f287ac9ad7 0x35be23b8a5d1011) (w 0x1a7a6b8c44308b6 0x7142cc4d73897e 0x1dec3bf857d07a2 0x716404880b1616))) (q (q (w 0x1a1c6bac4d50d3d 0x2a4612d8a909aef 0x1f561d087290fa9 0x16526bcc2e50d41) (w 0xbbc3504d7b8762 0x35ae2ef8d6a9afb 0x96c04d855517e1 0x16c42b581c48aab)) (q (w 0x14042838c78838b 0x326e0c88c9a98f3 0xdfa654c09b1951 0x20bc2ca4d7f8476) (w 0x360e1a4837e9b03 0x16526c2c51b08d9 0x941e94d878cae 0x362e41787de9b13)))) (q (q (q (w 0x11da6c6c3cd0b2a 0x9645ee4d8f8886 0x1cd43a1804a97bb 0xefc26483bc8097) (w 0x18ae315847e9b23 0x1244245815501a1 0x364e56b883e82ab 0x313a6cacd5908fd)) (q (w 0x56407c4c4f8d1a 0x1a926ccc0b31b2f 0x36763458d9b85ce 0x2f426cfc7a317b5) (w 0x365a30bc6790c2e 0x8f25e8c0b3004a 0x2d1c13f4b0d961a 0x17140c881d09b2f))) (q (q (w 0x18540ce859c9b43 0x1c761ca871c9b47 0x9da6d2c2e51579 0x22413c4c5d98ba) (w 0x1d24393871f1092 0x9dc04b88489b4f 0x1a2c5424da997b6 0x57c5e98bda9b57)) (q (w 0x11f26d6c2cf0126 0x14cc6934daf8762 0x36c63bf88009a4f 0x11626d9c6850d45) (w 0x35f26dac83114ba 0x1a145d24db78d12 0x15e464b83cc9b73 0x36ee0538472992f))))))) (q (q (q (q (q (q (w 0x36f62a284c50919 0x2f843a482670539 0x7540c98183048a 0xb243dc879503a6) (w 0x1c7a6dfc35506a6 0xa7a6e0c08b0132 0x169a6e1c1d515ba 0x2ac5634dc58d0e)) (q (w 0x2f41d88c229b8f 0x1a240aa4dc98cfe 0x11f26e5c44d097e 0x13c45b14dcd8cb6) (w 0x1d403b8d230ace 0x136421a83e50082 0x3440a986f68083 0x1514245848d0cca))) (q (q (w 0xa7432c859880ef 0x203c40587b90efe 0x34c42cc4b638cfe 0x11f432d8657053a) (w 0x2f425383b116c6 0x11340aa4d318cfe 0x68c0cf8a6c9b9f 0x3746409853e94db)) (q (w 0x2e826e9c685159d 0x19443684ba190b2 0x375e528869c9bab 0x2e640d386590b2d) (w 0x1bcc0ab86f49bb3 0x1bca6edc6250d1a 0x376c3f44ddd8a8a 0x18842d147e99876)))) (q (q (q (w 0x377e0c885808c43 0x15f26f0c609068d 0x9e26f1c2770cb2 0x66c424871f011a) (w 0x1a345924de58312 0x87410c8596964b 0xe3c58a827e843b 0x379e236846b010a)) (q (w 0x15ea6f4c3b91a51 0x1f3c1cf4deb94a2 0x1c84086471b8e36 0x15b4686472189da) (w 0x19646f5869c9a1b 0x195c2bc4deb8c9e 0x2ba62678ae89bdb 0x31d26f7c0a115e1))) (q (q (w 0x293a6f8c3f704e2 0x3426f9c25b0cea 0x1a3c24a848b098e 0xe341c588170a8a) (w 0x1a3c53240d187ee 0xfc440b838b003e 0x1b0c3478cb094cb 0xcc25a80e89963)) (q (w 0x12ec2908d2e9beb 0xad41564df7889a 0x1a1c55c862e855b 0xc3427f8c08856b) (w 0x2ae62ec8cf50c5f 0x26b26fcc38b1555 0x23426fdc3310646 0x28ea6fec0a10126))))) (q (q (q (q (w 0x1c726ffc7110e32 0x287438ec4b10b96 0x2354501891b1c03 0x14440ad4d199a32) (w 0xb3415e89649c07 0x243415d890a9c0b 0xb4c4634e079c0a 0xb3c45e4e09859a)) (q (w 0x1bda704ce09121a 0x2afa705c5430d86 0xa40744abf8976 0x5340694e0d812e) (w 0x59c16c8df4829b 0x42c35a82fc9c1f 0x38463a6876d15aa 0x25a2709ca451285))) (q (q (w 0xafc4634e15858a 0x12644694e17928e 0x283a70cc8d111aa 0x280270dc4ad093e) (w 0x386470d8a030946 0x8bc2ef86309c33 0x252a117c6470c8a 0x387e4cc8e1d859e)) (q (w 0x2592709c2cf1c25 0x254a709ce131c2e 0x258270bc9a1059e 0x29144614bd597aa) (w 0x7860df81e0948b 0x38862b585ad0af5 0x267a618c5331861 0xb144bf4e23859e)))) (q (q (q (w 0xe242354e25935e 0x268412189349c4f 0x38ae5f388d49c53 0x38b653c8685135d) (w 0x1a9c26c86ff1345 0xa22717c2b91c5a 0x56c641808519ae 0x13fc36b4e318886)) (q (w 0x320c7188cd71c67 0x14d4410880914ba 0x26b44cf89650886 0x231c71789a11346) (w 0x13545378c731c5a 0x198c15c86a709b2 0x25ca29aca790cbe 0x31ce1628e250e12))) (q (q (w 0x31cc715870911c1 0xae435384d914de 0x14d653c85350d0a 0x1afc1368337060d) (w 0x335e559897298e7 0x2a4a712ce211439 0x2a4c4ec4e2b8572 0x255c16789a49c5b)) (q (w 0x256416789a69c5f 0x388e71189509c63 0x384c606c2b91819 0x1d4a29ac8cb0a6a) (w 0x356423e41eb83d6 0x266c167894c8ea7 0x38d60a6884a9ab3 0x38de4cd82c512d5)))))) (q (q (q (q (q (w 0xaca71cce151331 0x1532159c01f0042 0x12143794e3b82ae 0x38f660a86250776) (w 0xec405e8d950b29 0xb144cf4d958cfe 0xb144b84e3f92de 0xb144bb4e419342)) (q (w 0x8bc0ed4e43934e 0x782117c63d03b7 0xfbc21e81e180f2 0x8bc3238c250c62) (w 0x10f402d81e0845f 0x8bc32086450812 0xae4715853516e2 0x16c42b58d8c83c3))) (q (q (w 0x8be1ca86790762 0x234446b88d311b2 0x388a318c8cd11c2 0x35647178e31045e) (w 0x8be3188e1717aa 0xec42d8856b192d 0x38c47118bd5872a 0x309670b8d591c5e)) (q (w 0x235c4698bd511b1 0x179c61288cd11a2 0x8be11786150c82 0x15ac30a8c61192d) (w 0x18c41ca83b10b62 0x234446b88d311b2 0x179c6244631919a 0x16c42b58c971b1a)))) (q (q (q (w 0x25d25eac3950762 0x390c5ea89a5058a 0x18c471b8e411c7e 0x8bc53c8a6f0cda) (w 0x134424b8e2b0a6a 0xae435381e1098a 0x18c61d48588845f 0x29167098a45118d)) (q (w 0x10942188631045d 0x14d40f084d103b6 0x2af415c86a71c56 0x93c0df41db8572) (w 0x2dc415c8abd03b6 0x6fc02181de837f 0xae40ed82550a6a 0x16c42b5886a8087))) (q (q (w 0x76e2d88c6c837f 0x38420f0c26d1305 0x2545df422f846a 0x161423489b6849f) (w 0x9565708ad30b12 0x10c60cb85ef1c41 0x11f21ddc0230775 0x11a6403882f1b0e)) (q (w 0x121e244848707bd 0x12261a285ff0db5 0x14d62b585b10af5 0x2762318c6611a69) (w 0x2fe4071486b8d0a 0x34c2569c4a7136f 0x1b5a5eac1a70b7e 0x1dfc6884c25866e))))) (q (q (q (q (w 0xa745b187b508fa 0x2f42518d5a96c7 0xc3c1a5885098c3 0x17ae2f5861e98db) (w 0x2cc012808501ed 0x200c23e83d108ba 0x208c41588070fc6 0x15ac2d883950afa)) (q (w 0x344624d83b10886 0x166469acdb108b9 0x110c1d8849b072a 0x2c4c5474d598ad6) (w 0x1b5436b85e709fe 0x9da6adc3950cbe 0x329c36a4d878f22 0x359e2888d669b63))) (q (q (w 0x384e5d487b90ef1 0x385e2dc824703a1 0x30f630084ff1879 0x197c11482310bc9) (w 0xef601183bc8453 0x107a1dfc023077d 0x8c6c8441f8046 0x215636088549b23)) (q (w 0x232a669ccd319d1 0x2ac44e40a5814a 0x18c626986308157 0xeda674cca7125d) (w 0x300418e43b78036 0x16a634385a8863b 0x2a3a600c68f1bb9 0xb245ea4a8f8b62)))) (q (q (q (w 0x337e16c8cde97ab 0x37225efc2bd17bd 0x16b430b4dc98936 0x37761608df28c2f) (w 0x33a433c87d10cd 0x27ec68240cf8d2e 0x21f62db8d3c8d2f 0x36b2224c3850891)) (q (w 0xe0438d4d058646 0x32a61698ca88e37 0x31b2234c67d08d1 0x19ec6a04c6d8576) (w 0x124e2498c689a7b 0x14ea29cc4190a71 0x28c69c453b8832 0x34ce33f8d3298d3))) (q (q (w 0x3762695c0171a55 0x645364d398cfe 0x350615f8d9294db 0x3652586c2cf1619) (w 0x19f46884d93894e 0xbfe32982fe9a23 0x2d8a6cac68d1c79 0x195c6a54b638d02)) (q (w 0x337620c8cdc9a97 0x169265fcccb197d 0x260a6d6c0210046 0x1a546fc4dd98d8a) (w 0x2afe2268abe9be7 0x1a7a660c2cf1981 0xaf4548441f883e 0x155615f85549523))))))))) (q (q (q (q (q (q (q (q (w 0x35a269ec2bb1a79 0x111417f42bf857e 0x359e04a8d6685ff 0x33726a5c3851a95) (w 0x9ac4b44cdd9996 0x1fbc28d86d29ad3 0x38be435869e9c43 0x38c636385e10615)) (q (w 0x302271bc4dd16b9 0x142c05084430932 0x91411b8be09c7b 0x2d340ea82650326) (w 0x1ee43ca8b99053e 0x2d360d3867f0066 0x2d3269fc67b1a7d 0x69c33f80331b7e))) (q (q (w 0x39c3d8829e969b 0x22662e588989b7f 0x1bda71fcc151469 0x39061a4834b1bb2) (w 0xa6a6abc78f1aad 0x1df40b44e438f62 0x1514263856282d3 0x15ac6eb8c8a8efb)) (q (w 0x63c0c087229c8b 0x36a61928da89c8f 0x39263a6875b018d 0x1daa725c35712d1) (w 0x2a34368476b8bc2 0x35ca546c6af1832 0x9b41464c198d12 0x211602a88449ae7)))) (q (q (q (w 0x4d2726c5f90db5 0x65442441358226 0x34be2268d2e9c9f 0x342a672c52919c9) (w 0x26c22d4d0b8132 0x394e26a85c09ca3 0x224a04ec09d1091 0xc4213435f86be)) (q (w 0x1b5420886d6884f 0x2af272bc6b91cab 0x137c1dd4e5985d6 0x172c4f34e5b899a) (w 0x173c4f14e5d9456 0x247a72ece5d0b8a 0x16b648e89210b5a 0x397e2d985c51461))) (q (q (w 0x397c51485b91455 0x96c5d445ad8b5a 0x246c1238a209cbf 0x256c12389089cc3) (w 0x39962d183be9cc7 0x256a733c6bf1581 0x30d229ec9210a7a 0x2e6a734cb9515ba)) (q (w 0x2f7a5cdc68b05ce 0x32725efc45d1542 0x75c67d802d0fb6 0x1f6e33b856b059a) (w 0x327632c864b0531 0x38144a382c31285 0x39ae33c89529c0b 0x25aa3d3c7a701c5))))) (q (q (q (q (w 0x193c14b4e6d872a 0x6444ac4297853e 0x29cc14b429f9452 0x2b7656e8b949cdf) (w 0x235a738c7111441 0x38a739ca050136 0x13141dd4e758282 0xaec13b4e7789b2)) (q (w 0x13447174e7984b6 0x10c40cb8b749cf7 0x39f6190825b0576 0x39fe0c88b751935) (w 0x64464d8a691709 0x3a0e09b88f09d03 0x3a1611d818b0411 0x224a743c15f14e9))) (q (q (w 0x224e15d825b06ae 0x30d2744c34311e1 0xaf40e94e8b857a 0xaf45fe4e8d8322) (w 0x1de347807697fb 0xa5a1afc26306bd 0x21243934e8f834e 0xdc39e87269d23)) (q (w 0xa2619b82889d27 0x3a56294833d0db5 0x163274bc0a711e1 0x2cc23f4e998752) (w 0x3a76362836c9d37 0x9fa0b0c1611805 0xec423b409d813a 0x3a8605e82be9d3f)))) (q (q (q (w 0x2ad2751c2cb1751 0xe545d14ab585ca 0x240c73389829d4b 0xc94191830f147e) (w 0x14b44784ea7861a 0x240c2968a3e9d53 0x183449a4a0b9416 0x14b44744eab9422)) (q (w 0x28ea756c97d12de 0x3abe66989410c0a 0x281a758c26f155d 0x2bbc49b4eb3959a) (w 0x193c6c381d69d6b 0x3ade38e8a089b0f 0x1a7a75cc2471456 0x19bc4e94ebb8cda))) (q (q (w 0x28942628a189d7b 0x1afc6634ebf947e 0xc3c1908983127e 0x4bc36d4ec1861a) (w 0x103c5968405015a 0x15f2202cabf1bee 0xc342ec4bc99792 0x28443d78bf1056a)) (q (w 0x277c5d1871d100a 0x39dc26884d91402 0x1b74326864f141e 0x1fdc24b82d30cf2) (w 0x2fc41908eb49d87 0x1c744028a1d0f5e 0x132450189e11746 0x125c76184c5097e)))))) (q (q (q (q (q (w 0x1934327838f1d76 0x287275ac70905a6 0x278438e8ec38b12 0x131425f84c91406) (w 0x284459d82b49d8b 0x136450089df0e3a 0x3b145078e7709a2 0x1b7433c87091d76)) (q (w 0x30a450f4eb59d6a 0x19dc75e8eb51426 0x3ad600287090cf2 0x3ad275dc3b90081) (w 0x2a5449b4eb58e02 0x300e0af8c029d7b 0x2040858757018d 0x17bc2e28c8a8eaf))) (q (q (w 0x3adc4f34c8b8c96 0x1c744f24eb79456 0x1c745084ec79452 0x3472764c9df1402) (w 0x27ac4f087ad1006 0x193c04d871d04f6 0x3b2e0c882d30c9a 0x1d943988cef01c9)) (q (w 0x19b413d87ad0f56 0x28ba169c2d30c9e 0x3ad44cc4cef9d96 0x3b3625e85c09d6b) (w 0x1016290840508d5 0x11b4042838f162d 0x2c5e325864f08d6 0x2442767c67b12d1)))) (q (q (q (w 0x19ec4b48ab51d6a 0x3a941ca8bec9da3 0x12b425889e097db 0x170e2e18bec9da7) (w 0x3ad448d87091219 0x3b564018ea497db 0x2fb63368d7917d9 0x131473b8aab1231)) (q (w 0x3ad433c866d17da 0x19b43504aab9da2 0x3ad448f82e517db 0x19ec4b486771556) (w 0x354e6a9846a9557 0x19be3378aab13a5 0x2f12555c33d1ccd 0x31d25e2c09b059e))) (q (q (w 0x1b24187898316c2 0xc3c4c1826f18aa 0x399e33789d896c3 0x260c3368b6106c6) (w 0x260a5b0c66f061e 0x23c218cc8ed0632 0x2d844cc4eb5969e 0x3b461fb8c7496c3)) (q (w 0xe2c63d4ed789ee 0x2d844b4867f055e 0x290e6028a4296c3 0x37ec482832511d9) (w 0x37ee1928004980b 0x9bc3628363199d 0x2d843378a430cda 0xc7418789ac9487))))) (q (q (q (q (w 0xc765b08a431306 0x290e4be86811431 0x2d86474868111f1 0xbc2667c6c513b1) (w 0xc7606a8273063a 0x329c76cc7191385 0x3b6e36a8b4f1332 0x3b764b286811341)) (q (w 0x23ea76fcb610646 0x3b8647689010e32 0x26a44cd85c3133d 0x12fc7708323134a) (w 0x2ee4614869f092e 0x179c326864b0cda 0x3b6c76f830d0daa 0xc3436a8af90c12))) (q (q (w 0x1419289988b87 0xc7618e82e50b86 0x170e51a8325134d 0x260c1878d091359) (w 0x2be613986b90d8a 0xc744cc8321125d 0x9da18ece6715f2 0x5043df4a6b94d6)) (q (w 0x292e3fb8a4a95f3 0x322126c7f70499 0x1fdc5b340c98fee 0x1bee3fb86fa96cf) (w 0x2e22588c7f71621 0x1fdc2ec4b898fee 0x1fa63fb87e88bb3 0x38ba3fbc7f71571)))) (q (q (q (w 0x8bc1bf4ab9897e 0xa5405c80b51306 0x20642a0422f867a 0x1196232858c8a83) (w 0x169c23182a31ab9 0x135425f83bb0b12 0xe2402f84229a13 0x11c42fe8d5d0542)) (q (w 0x342475486b90da6 0x241a238c69f1596 0x2b02565cc2f187e 0x287a76dc6b9068a) (w 0x1344507867d1a12 0x3426336869f097e 0x278450e81910479 0x8f626884d51236))) (q (q (w 0x11c45658edb1085 0x3b7e33e8a3488e3 0x3b86507868112e5 0x25c2771c4bf09a2) (w 0x3b8c7174ee58cfa 0x3b9e3378e2e9dc7 0x3ba66a7860108c9 0x38fa76fcedf1431)) (q (w 0x12fc50c83bb0cfa 0x19b451d8d751c5e 0x3bae60a8a1e9c7f 0x3bb64bc867f1461) (w 0x3bbe4bc86811429 0x3bc64bb86811425 0x3bc2772c67f1dc9 0xeec7778ee5182a))))))) (q (q (q (q (q (q (w 0x3bce71784bf09aa 0x9dc042809308e1 0xae4327866d04f2 0x2fea13cce67063a) (w 0x19f451444718066 0x19f45074ef59422 0x19f448c4ef7943e 0x15142454ef9923e)) (q (w 0x1cc4684823c9df7 0x134451282790f56 0x399c31987191dce 0x8f606a827305e2) (w 0x8ec4808edb1279 0x9e60198d871a0a 0x3426518867d1429 0x19ac2318cf30b05))) (q (q (w 0xeec35c85a70546 0x118e2ba84d5097e 0x19b42318ee91a11 0x397413c4463897e) (w 0x9cc490853d13ce 0x172c2d989e484f3 0x244c2d8891e9dd3 0x24c6fa4efd9dd2)) (q (w 0x3bfe4f288ff1beb 0x19f44ef8df511f1 0x179c369852d1dfe 0x1eac3b28a670af6) (w 0x193c0c882770f5a 0x3be477b81670c96 0x9e460a8ef51dfa 0x134426a83bb08c6)))) (q (q (q (w 0x1ae47738497097e 0x9cc178823d1c7e 0xc7415c866f01aa 0x1a04508423d9cce) (w 0x1a044ef427992ea 0x1c64779446392d6 0x19bc11e82e51dc6 0x37d6387823d9cce)) (q (w 0x38fe4f2867d13bd 0x3b8e1dd8c151ce1 0x399c77187111ded 0x134425f8df5047a) (w 0x295211ecee709aa 0x14846a94df58bce 0x268433e89a69dc7 0x3bfe7728ef09de7))) (q (q (w 0x15ea11ec23d1331 0x302453384ff0eea 0x127c0c886b90f56 0x278c4f5809b17e2) (w 0x1934325864f13ba 0x23f41a286d68eeb 0x2fec604815f09fe 0x28bc7398a050d72)) (q (w 0x193432781911596 0x3ae46c34e7381aa 0x1dd401984a71ce6 0x23cc07081288eeb) (w 0x1b5427f83451ca2 0x179c498804d0da6 0x15f42bd8c8b0736 0x200c533802d004e))))) (q (q (q (q (w 0x1eb43d58d870e66 0x26c5f881910d72 0x193c4ee89e313d6 0x2812070c64d0c96) (w 0x361c0c88e730962 0x38612380e10066 0x1dd407087450d05 0x300a070ceb70cde)) (q (w 0x2c8476f46838c9e 0x3bd40c8857b0bce 0x41434b47458c96 0x3fc2e98245046e) (w 0x108c0af8af5024a 0xd8c1b489011306 0x2d9429486f30692 0x39442568a210a8a))) (q (q (w 0x179c1cd8b2109fe 0x14f473f86b90afa 0x34245188a3b1456 0x9cc326864b0cda) (w 0x1eb440187330136 0x193c5f887ab14ce 0x19941538b648eeb 0x151424582a7891a)) (q (w 0x38fc38e8ef4891b 0x322e7658a1c9807 0x1912684c4b11d49 0x3054312823307b2) (w 0x39ce11e889c9c7f 0x2fc43d688031691 0xae4326864f1ce6 0x2d267738497063a)))) (q (q (q (w 0x3ae626484d91ded 0x2802586c18b1619 0x361a76fca070cfa 0x24da6c3c18b0476) (w 0x2ac45904ef78b0e 0x287451281910b8a 0x39740704ab18c96 0x1c6455884d901c3)) (q (w 0xc7415c86990c66 0xa44773823d1cce 0x7340f44f019692 0xcf42bd893d1306) (w 0x2c8436b85e7068a 0x27ec29e89010d72 0x3c0e3258a2b1476 0xdfc1a48b250009))) (q (q (w 0x3c1631286450466 0x1214783c6b90de5 0x3c141ec83bb19de 0x35247818c150c4a) (w 0x59c18f8c831966 0x302427f82730cda 0x1f243d58a670f3e 0x200c1fe8ccb14a6)) (q (w 0x1d9424b8cdf0c9a 0x193c15c8bf10f5a 0x13940f44f038136 0x15344c1823b0236) (w 0x179c1b1893714be 0x18243128ddb0de6 0x2c8436b8ec5164a 0x27d40c8839d0d72)))))) (q (q (q (q (q (w 0x3c0c50e8a251442 0x2d2473382730cda 0xe3c1fe8ccb0f3e 0x1d9466f88031746) (w 0x1eac5338f010f5a 0x125c60484ff17e2 0x26c15c831d1dce 0x163c326864f1ce6)) (q (w 0x136460a80e09d8b 0xae434c8ec51cee 0x3b9c11e8e67063a 0x3862c78b490522) (w 0x39c673884d91d6d 0xd34681874f1a55 0xd2437a86c51306 0x38c1bf81c90176))) (q (q (w 0x192c327866d17f6 0x168a0e4c9f519be 0x184a3a7c6f9054a 0xdac2a6824d07da) (w 0x73c0ce8621056e 0x14cc23c80b301b6 0x8cc2bd81c90e9e 0xf6431f86450bce)) (q (w 0x11d40c8839d1d96 0x39dc68c82a1143a 0x305431283af0046 0x1424281870f1ce2) (w 0x192c33680e10d92 0x2d2411e8e6701aa 0x1d943d288071812 0x1f243d58a670e62)))) (q (q (q (w 0xff45d18ccb14a6 0xae45f887ad1006 0x193404d864f063a 0x3867398ee7092e) (w 0x17140f48e3f1351 0xcf42bd892d1306 0x2c8436b85e7068a 0x59447689ad0d72)) (q (w 0x268c71e8be91966 0x266c26484d91342 0x269438e8191073a 0x2e8c1fe80e1133a) (w 0x200c3cf8a671996 0x1eb43d584ff0eca 0x39cc04d8bf11812 0xae4326864b0c9e))) (q (q (w 0x3b9c24b8e67063a 0x8cc1bf40e19692 0x2c941ec83490c8a 0x24944908c150c4a) (w 0x246c0b387110e32 0x1f24684891309b2 0x2fc43d68a531006 0x3844868917123a)) (q (w 0xc7415c864d0c9e 0x2d24773823d1cce 0x23dc1a2893281c3 0x1b5401986831b0e) (w 0x2ee435c85e713ba 0x3b7c50685b31cfe 0xae43278a05140e 0x125c11e8e67063a))))) (q (q (q (q (w 0x1d146148ab082cb 0x399c31985ad0e32 0x26c24b8c0909fe 0x2fc43d58a670c9a) (w 0x3b9c5a480e102ca 0x726327831d0572 0x1bd2150c5ad0ee9 0x1ae459083490c7a)) (q (w 0x16cc0e68a3506fe 0x13241f08ef50e8a 0x7360128d910cda 0x278c73f85e71641) (w 0x383c0e689e519de 0x13fc7338167063e 0x299c3b2809b1812 0xe3c52987c90f56))) (q (q (w 0x2fc43d688031746 0x125c327831d0572 0x27820e6c64d02ca 0x73475c8a1d0e3a) (w 0x136460141cd82ca 0x72415081cd098a 0x399c18e82b902ca 0x5960708b491dce)) (q (w 0x3ae46018c291915 0x5943648e730e22 0x5960708b491dce 0x26945dc871d1335) (w 0x8f40b2899f1de6 0x244a0b2c0e11692 0x2fc45dc87ad1daa 0x59448b8ef9123a)))) (q (q (q (w 0x19343278b4901c2 0x125c11e831d0572 0x136477040e19dce 0x19fc4b941658992) (w 0x38417841c9943e 0x3652070c0d504e6 0x37c20e6cc150046 0xf642d4423d8a3a)) (q (w 0x2e241b68c3b045a 0x18945928ddb1b5a 0xcf476e87191dde 0x2d8477886b90dae) (w 0x2ee434f8ee51486 0x90470842a18cda 0xcf41bf8983046a 0x24c405c8295016a))) (q (q (w 0x193c4b589db11e6 0x24e411788fc8483 0x342401789f712ea 0x2c8436b8ca30482) (w 0x1e943dd864d0d72 0x294c3e487ad1006 0x27aa117c64f17e2 0x1c641178a2f1a12)) (q (w 0x2f140b3831f0b12 0xff466587651942 0xa845d1838f1966 0x26c2568c0909fe) (w 0x19343d688031906 0x399c3278e7317e2 0x38417282b9063a 0x266c6848c36845f)))))))) (q (q (q (q (q (q (q (w 0xa845d1838f045e 0x26c2568c0909fe 0x19343d688031906 0x399c3278e7317e2) (w 0x38417282b9063a 0x19b40b2869e845f 0x34242c4827882cb 0x3b0a120c64d08c6)) (q (w 0x90461489e11a12 0x1a7c24b8ba3071e 0x200c32682418cda 0xae47398bf10f5a) (w 0x8bc0b2864f063a 0x2882117c0e105ca 0x59412042798e1e 0x1eb4401822f1a3a))) (q (q (w 0x193c18e82b917e2 0xb94739864d0136 0x19f450d40e181c2 0x2c1c4984165946e) (w 0x2a84684422f93d6 0xa563f78ac08483 0x582150c0210559 0x35340de41618c9e)) (q (w 0x177c2988b20863b 0xa8600f82a088c7 0x11e6517871d1419 0x38633680e10d41) (w 0x27aa249ca4b0925 0x280a264c92508f2 0x189c03145099c02 0x18862628efa8c27)))) (q (q (q (w 0x283a341c0e113a5 0x1a0c33989a10e2e 0x11bc29680ac8e8b 0x12f422683a51d9a) (w 0x189415585a48eeb 0x172462f8975164a 0x1d9434d80e291db 0x23ec049827b0f5a)) (q (w 0x64458b852d190e 0x23b44cc8717143a 0xee458d80b30eea 0x113406a82730c9e) (w 0x19d47338745097a 0x1c5c50f47458d06 0x1a0c3388745134e 0x1c6451c47459222))) (q (q (w 0xc8c5058ec08eeb 0x33d451c48ed8d92 0x23b40b08a0b0e32 0xcc35c86c908aa) (w 0x58607089e9096a 0x3a9c76d8d87127d 0x2dcc2e58d051206 0xcc25a8161145a)) (q (w 0x9cc4d58a2313d2 0x17344f3416181c2 0x1c5c0b045cd8ba2 0x26620b0c9c31332) (w 0x58473348ed8e2e 0x19aa0b0c9110e8a 0x26b23a2c6c504de 0x243638b870b8e16))))) (q (q (q (q (w 0x2434512870d1345 0x28920b0c68302c2 0x24b638b890d8e1a 0x26765008c431411) (w 0x26864cc87170d05 0xd8c29781f31dad 0x24dc4c68cc704de 0xc8c190830f11f6)) (q (w 0x2d2a4d3c6b9061a 0x200c5d1838f1676 0x19b44d38bf10f5a 0x19d44b9864d0c9e) (w 0x67466449a78966 0x36b42d283690fd2 0x1eac3128b250e62 0x6444f0827b1696))) (q (q (w 0x2874284886f1a32 0x35432786b9134e 0x19c450f891b0ce6 0x280c04d867512e6) (w 0x1a0c4d089a3121a 0x1a0a0b0ce6702c2 0x2674503427b8e2a 0x305450a450995e6)) (q (w 0x158a2d2c3bb1426 0x148455f86d70ece 0x1d9e35c85450976 0x1d9c50386251411) (w 0x151435c886f8de6 0x1be415585a2921b 0x113425d862515fe 0x28344be8a351476)))) (q (q (q (w 0x14242d28545121a 0x15846d6814a8a13 0x189457483691876 0x133c2908b25086a) (w 0x28046168a13142a 0x21ba0a5c6730ce2 0x1ae40a585a38a8a 0x37a20a5c6710cda)) (q (w 0x283451a8a19099e 0x19cc338866d0296 0xc346c389348297 0x148452a86d70c12) (w 0x3b2450a85d10066 0x1ae42d1867313be 0x19c406a82730cda 0x19b4284814b000a))) (q (q (w 0x58473380d504e6 0x1a0c33a86730ce2 0x52e341870d04f6 0x311213dc673102d) (w 0x28c44bc8afb0556 0x1ae45b287f70782 0x130c2a2864d0c9e 0x28d46218a3a8557)) (q (w 0xf7a155c2ab0a13 0x18c1698437004a 0x1cb400f82a9071e 0x14f41dc8c4506d6) (w 0x28c44bc8c5f1456 0x1c5404d86750ce2 0x9cc17b86830296 0x399c2a280d501c2)))))) (q (q (q (q (q (w 0x23fa070c1610986 0x13fc2948c090646 0x38421a86250ac2 0x1ae45b286f30462) (w 0x19c4326864f0cda 0x15140a5809b0d06 0x14240b084c31cce 0x19cc338827b0556)) (q (w 0x52c38a809b0cea 0x38673381610d06 0x361c27f8cd30da5 0xd8c4c9830f183e) (w 0x279c35c803316ca 0x19d44bc85cd1476 0x19c433985a50136 0x18bc36a42ab8aea))) (q (q (w 0x193c35c86011a9e 0xaac00282d38c9a 0x3b1a155c09b0cde 0x3adc35c86f30c4a) (w 0x16942a282ab0992 0x19c4733866d01c2 0x52c38a84550ce6 0x1a0c38681610d06)) (q (w 0x52e1378b5881c3 0x1a0c34d80e11331 0x189460040e19222 0xaae528857c82c3) (w 0x14ac264c60b1641 0x168e1fb83888a13 0x17244f143a7874e 0x149426445a58ba2)))) (q (q (q (w 0x173626185668993 0x147e28f84cf16a5 0x18a317c33d060d 0x3aa4002466f836a) (w 0x1cb66fc89688d37 0x1fde1b1826f056d 0x19d4070866d0e59 0x19b46fc40e18d06)) (q (w 0x285c33e8a328e5b 0x19c43398a1290df 0x19c4157467390de 0x1d5e09e875690df) (w 0x24364cf830f1311 0x124c4c30f1305 0x1d94071499d8e22 0xc8c18788ea933f))) (q (q (w 0x18a42d543198632 0x184420485648c53 0x205a4d0c3451496 0x38415749a796ca) (w 0x1a0a070c6830ce2 0x284a070c0e105ae 0x5960b286770cf2 0x3b42341c0e11195)) (q (w 0x395436a851d0bfe 0x231435f826f0dae 0xc8418788bb117e 0x2352462c30d0646) (w 0x38447088c70e12 0x26b633686a105ce 0x238433c8c2911a5 0x282e4d680e105ce))))) (q (q (q (q (w 0x1374470867911a5 0x19b45058cb90d46 0x31da4d6c9ad01c2 0x26b44e94a0b8b96) (w 0x282e3258a0a935b 0x2386470867b1185 0x303c33d867912e1 0x28de76789d89437)) (q (w 0x304433b867b12ed 0x26b64d68a369487 0xe841da87cd0f9d 0xb9c38c88d48743) (w 0x28de33680e10d42 0x2d141fe839d03d1 0x1eac04288030f3e 0x38f413b81310f5a))) (q (q (w 0x314436b8347117e 0x94c46885e711ae 0x139427884f90466 0x2cec032807b00e2) (w 0x260c3f484d51a2e 0xf641eb80630a9a 0x1bcc1b183690776 0x2c9460a8ddb1b5a)) (q (w 0x231451b88db0c4a 0x233c46488d511a6 0x1a7c15c82e7092e 0x193c33686b90d42) (w 0x1ee07082730c9a 0x38446f870f11b5 0xee01d806284a7 0xf5e50084a113b9)))) (q (q (q (w 0xf5c24c84ab13bd 0x2b3464083ba87af 0x1c4446f44a1982a 0x38454982e711aa) (w 0x2fb203dc9ad00f6 0x38446387e985ce 0x193c5bb407b80f6 0x28de0c883950c96)) (q (w 0x235438c81cd11b5 0x1ae45dc8b9d0d3e 0x23520e6c0e10cda 0x1d3a528c0e10e22) (w 0x2a4c60a869f090a 0x294446f474f8c4a 0xb9c5d84a5181c2 0x19b40e68a511563))) (q (q (w 0x282a0e6c9ad00f6 0x2334468827714d2 0x22f446b8c51118a 0x1a7c15c82e7097e) (w 0x193c3368bb90d42 0x13346034a6981c2 0x1ec0e688c705ce 0x19f446c407b81c2)) (q (w 0x3843f481cd91a6 0x185429986f88fd3 0x200c6134ac18692 0xd1445f8a9b0f5a) (w 0x22f4326864f0bb2 0x37f445d860101c2 0x236c6a782d309fe 0x125c25f88d10e32))))))) (q (q (q (q (q (q (w 0x382446a88c5167a 0x2ac436e80e10cda 0x1fa4534866d0fd2 0x1fa43368ab114a2) (w 0xb4c55888c685a7 0x384336807b0fd2 0x114c6ae407b935a 0xb4c38788de85a7)) (q (w 0x134415282a31c16 0x2b341dd85a711b6 0x19b45d684a1157a 0x37d446842d381c2) (w 0x23342e58a0b0af6 0x9dc3d58a671a3e 0x193c33686b9118a 0x3052250c0e10c96))) (q (q (w 0x12822bdcbad0776 0x382416988d718a2 0x19b45d380e1117a 0x19b42bd825285a7) (w 0x19b45d3425385a6 0x94e4d6807b04a6 0x19b41298ba7118d 0x732129c07b01c2)) (q (w 0x3843368253174e 0x2bdc1bf41cd80f6 0x32e41de848c84a7 0x19b463184c5175a) (w 0x1ee4d6807b039a 0x32615986fb0191 0x1ee4e98b7100f5 0x73631f807d0c81)))) (q (q (q (w 0x1bd2169c52d1b75 0xbc45f6448d8d72 0x1a0448c44a184e6 0x396c0dd457b9216) (w 0x3bfc2508acd1dfe 0x192e52a89c28377 0x2cf2326c4cd0d3d 0x26b40dd84a1099a)) (q (w 0xcec36a41bb80f6 0x193e2668e2e8943 0x1fa6461868111a5 0x1fa445ec2ef1579) (w 0x2f0c34147e981c2 0x1ec0dd87e90cda 0x230c33f88d88fd3 0x19b45d88efe918b))) (q (q (w 0x1fa407088c505de 0x1ee4e9807b0376 0x1904596807d0879 0x6ee59d8b870c7e) (w 0x1fa636185490de5 0x23165138679141d 0x234651e86791429 0x30ea4d6c6c1188d)) (q (w 0x30cc03d4a0b8872 0x6ee30081ba944f 0x1ea13dc27b00f5 0x18940dd4a518e2e) (w 0x294652889c28377 0x23c2534c3631649 0x1c444be4af38646 0x266257fc97315f7))))) (q (q (q (q (w 0x15145c14a5194a2 0x2c5c0668968962f 0x1ec33a866d04f6 0x1a0e5288683144e) (w 0x294638687151475 0x1ec2e882d5146d 0x25cc534898c8ba3 0x1ec33a87171696)) (q (w 0xc94002830f144e 0x1ae40dd8b4a946f 0x6ee13d8a2700f6 0x132c50185d113c1) (w 0x38446a8a1d0982 0x1a0c03d81bb0e2e 0x1ec4968a3704f6 0x1bcc2428c148377))) (q (q (w 0x1c4c4d484858c4a 0x289c03d866d0d72 0x6ec13d86831346 0x1ec0dd89a30e16) (w 0x130638a88da8377 0x237a265c6b902c2 0x131c46384cb0e1a 0x384341827b0376)) (q (w 0x386488807b144e 0xd61e88b7f0069 0x19d44b4872d01c1 0x1ee03d886f00f6) (w 0x38603d8e6b12c1 0x6ee4f6867913bd 0x260a13dc32304fd 0x2c2c6f144cb8672)))) (q (q (q (w 0x174643988710f5e 0x19e60c883951b2d 0x2cea341ca6f13a5 0x31345da470b8752) (w 0x1c4e1ca8b0b14ba 0x31ac2b6856f18f1 0x252a389c57d0e26 0xca4493472d9312)) (q (w 0x1c4a437cb4112be 0xe545858a5d0322 0x21c61c584948e27 0x2272439c63319d1) (w 0x103438548c7814e 0x27604e8276881b 0x5c00d8c23113d 0x235620b8c708e17))) (q (q (w 0xa523cbc79703dd 0x2844e54961868a 0xb6c48849898a16 0x4ce28e81329347) (w 0xea4d4c32311c9 0xc84742403b803a 0x5c00d847e9397 0x289e1d888f293db)) (q (w 0x297462b4a3791fe 0x1afc2504a698f46 0x7161ca81c48943 0x15f258bcd631709) (w 0x2c6e2b583951626 0xa86150866f0559 0x20e2156c2d11295 0x1c244cc466f871a)))))) (q (q (q (q (q (w 0x1c7c3c181ae9073 0x20e641c89c28f07 0x15ac30b877f0cb9 0xe5469a86168cbb) (w 0x20e44ec4b458886 0x2d666c583d09693 0x114a108c3450421 0x10e41f2445389f6)) (q (w 0x2d863838a1489f7 0x29ae32a865114d5 0x277258bc25d162d 0x3da5b9c47f0762) (w 0x2e045b940f7803a 0x2dde38489c296e7 0x9fa5c1c085176d 0x1abc58b4bc3832e))) (q (q (w 0x2fb61ca8b1897d3 0x300e1ab835112c5 0x1cf639e839d006d 0x303e49c83951261) (w 0x260a608c39d0af9 0x309e4978c1f8622 0xa6414d80c114d9 0x30de30684a09867)) (q (w 0x4ca557c26d155d 0x2c4c6ef41338226 0x1b5436b85e709fe 0x310e35f89829627) (w 0x3432144c26d0511 0x298a201c40309ce 0xbb455b44e78142 0x9b455b4c4784da)))) (q (q (q (w 0x315e0d381be989b 0x319a0c9c1931821 0x111c6044c11834e 0x319e1dd8c7a98bf) (w 0x31ae5158b071271 0x31c649d8b071461 0x1932389c4ab0e25 0xe745ef464d8d12)) (q (w 0xbb43514bdf8146 0x31ee086812498f3 0x2cda0a7c14f022d 0x1fec22c4b37868a) (w 0x322e19b89829903 0x25064a083151255 0x53e182814f0611 0x2a6a663c8b70719))) (q (q (w 0xcf40994cc98642 0x332e0478d148267 0x317a677c0a31a8d 0x2a842304c5f811e) (w 0x340e051839d19de 0x28c1ce8b4719dd 0xa1e143894a8147 0x1d243938de50139)) (q (w 0x2d1e2e385d4813b 0x2e62677c44f1b09 0xc45364add95ba 0x345e0d38e169a2b) (w 0x332a58acb151cf1 0x232219fc08f067e 0xe141c089b91746 0x194c3588cdc9997))))) (q (q (q (q (w 0x317e1308c5e8d63 0xe638f873b0071 0xb40198181197d 0x26004809b0322) (w 0x606297860f0db1 0x3b4238fc39b08c1 0x9bc0f9862f0226 0x44e35f81810d16)) (q (w 0x14c20c0c92f12d2 0x393c5c941f389ee 0x13a428944f797e2 0x39540f9451387fa) (w 0x111c08541f38dae 0x2bdc5ed410b888a 0xb3c11d818b06fe 0x33d42068b3a8e77))) (q (q (w 0x2bde01380e8881b 0x1d2259dc19d1799 0x1afc5ad4bcd8ed2 0x1d063a087f896b7) (w 0x1fe613582e1156d 0x2a544974ab79306 0x4b6096828c9a33 0xe1c1c0857f1389)) (q (w 0x271662186d6851b 0x36fa025c0070095 0x347600b80150032 0x35ca69acab312d1) (w 0x336c5f240af815e 0x351e16e89d299b7 0xb644ad80431211 0x26457b47058e0a)))) (q (q (q (w 0x35ce00b8e4895ef 0x1632382c7051181 0x2572028c60500a2 0x1816460870505ba) (w 0x2872382c1630e91 0x31344be4d85872a 0x4326c3c3571806 0x116a277c4ef088e)) (q (w 0x252a6c5c443093a 0xab44e94d95859a 0x35662d88d58855b 0x365e221849b1d3d) (w 0x2492090c12108b1 0x2a7a6ddc95f059a 0x20bc2b581db17ba 0x275e4eb88c297bb))) (q (q (w 0x36fe7038e051211 0x7fe54781ff0af9 0x236a6f1cded08bd 0x2dda4ebc9d70086) (w 0x30344eb82b91652 0x275e38189d30e0e 0xbea606c5250da5 0x15ac3de8b0b03fe)) (q (w 0x1c1c51d41ff872a 0x29bc71c4de58e02 0x38744eb4de993ae 0x275c16e89d31bd2) (w 0xa40088c9293af 0xeb2008c0490332 0xc944a54c93965a 0x37b600788489bd3)))))))))) (q (q (q (q (q (q (w 0xad26fac5851019 0xe1c2bc42b59cee 0x1e3c6444df98702 0x57467e4c898ec2) (w 0x38066148c6699fb 0x381626c841f0081 0x2e9a703c2f10d41 0x16fc3fe4ba78d16)) (q (w 0x348a704c0331392 0xf9407883ad080e 0x10d426c8be707ba 0x32dc6ac40f1883e) (w 0x101e3808004875b 0x154475f8bf31431 0xdf46524bf38d32 0xcc5c98ca90f56))) (q (q (w 0x2d0654a8b40994b 0x28d265bc18b19ed 0x1c1c4ad4cf797aa 0x2ca659482ed1ab3) (w 0x239c707c52916b5 0x38765d2894a9c2f 0x2ca65bb8b291195 0x24ba71cc70711b5)) (q (w 0x22ea71fc8f1064e 0xc8c75a48bb9c1e 0x141422f4e49861a 0x5a434b808f1c9f) (w 0xac018813914da 0x8ec2f9889906fe 0xe544e689fb115a 0x1eac39887ad1006)))) (q (q (q (w 0x68c5488a530f92 0x31424d8bde811f 0x2043cc87590e46 0xbec17e81ef027a) (w 0x24f4062c4a11306 0x377c0d185e7011e 0x1eec5338d3f1126 0x195c2b7856d14e6)) (q (w 0x2c545bc87a50f56 0xd5c12d83951522 0x27344bc8a2b0a7a 0x9cc2a88707115a) (w 0x23e71c8ba71cba 0x7be1878c431c91 0x23c34bc70713cd 0xad4566408f83de))) (q (q (w 0x14a41a286da856b 0x334c49e89010eb3 0x1e8c5318cc90142 0xd5c12d8c350f66) (w 0x29b638389791462 0x15d415a88cb174e 0x1b7459481ef011e 0x23e5bb840713ae)) (q (w 0x8ec0c68bc91729 0xd044944b298ad6 0x126c6888d5b031a 0x16fc65c89710886) (w 0x25ac4ba82ed174a 0x2f265d384dd1286 0x32e433183ad1269 0xeb649382ed174a))))) (q (q (q (q (w 0x175c0c1801b0f35 0xe146378c110442 0xbec547857d0326 0x2c2c3aa82690efe) (w 0xd7c3d987b50f7a 0x12844c186b304c6 0x15ac59483ad0c12 0xd5c5bb89d7072a)) (q (w 0x3872110c5bf034e 0xc341d68b070cbe 0x20341ca82211652 0x69c5bb89d70b7e) (w 0x98c64586d48443 0x63456f8add0bce 0xd0449842698476 0x2e9432f8269045e))) (q (q (w 0xd5c110894d13c6 0x2ddc36489d71792 0xdfc5e881d68443 0x29cc3e587950536) (w 0x260c3fd880504c6 0x1b5427f833708b2 0x2eda117c2ed0da6 0x1f2c401837f0242)) (q (w 0x179c2c0882d1056 0x8ec193818d045e 0x126c22183950b96 0x24ec1a08c708243) (w 0x271c54088ff0242 0x2e941ab86630cbe 0x2794514897705da 0x18cc4eb822112b2)))) (q (q (q (w 0x2ddc26e8acd174e 0x101c4658a5b080e 0x22ec4c14121811e 0x7bc13f8b851bfa) (w 0x7441ba86ea8443 0x1684201819d0c2a 0xcfc22c80a30b4e 0x1a1c56684971cee)) (q (w 0x196432b856b11b2 0x1cc45338ddf0afa 0x8843d687ab1006 0x172c1ca85d116f2) (w 0x275c22a88d718a2 0x21d45bb840703de 0x296c46688cf1192 0x28e203808f0242))) (q (q (w 0x2844c18e0f11d1 0x20b43d7827f170a 0x6441ca856b0afa 0x8862df81ef12ea) (w 0x284669875911f9 0x39e45318cc91596 0x30d43d987a31522 0x7bc110835704b6)) (q (w 0x2b540508e4e8443 0xdfc018813902d2 0xe5411d88990be6 0x4e4062893a8273) (w 0x224c6ef81a30bce 0x1cc453387c91a7e 0x15b453987bb1006 0x1eac52986570ade)))))) (q (q (w 0x96c58a87a50f5a 0xe545488b7906ae 0x28a414f89770b96 0x88445489f91392) (w 0x3160f782730aa2 0xd5c61a884f1521 0x3144b589e313ca 0x28c26e8ba7159a)) (w 0x18cc09081ef14b6 0x2ddc20389d7011e 0x185c1d88b58811f 0x51c95b12a6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(2,2064508),(4,3791246477267991718799575518083596439070515206),(8,17282012711232188271564683271018283013),(26,54503702640835042062978554688285376516),(27,9740205143287027277828),(28,1460496911638618596537382763282436),(29,905319193217540233),(32,75264524615074624495222936),(33,1121528809709043769),(35,742796666782169733297973993489),(37,1582216129874555527191914881294342),(40,596756317761046540565859377309),(42,14942214005766452543494),(44,105015844192401),(49,95668115996806),(59,77077323008161509486805144),(61,974901),(63,7674638256168252833801),(65,124824616366432827151122451),(71,5050815218104550515953462419988504),(78,3434452247611263769442242219671641149629661190),(81,2676380735439965129011943481714098805070528520),(82,99516339626008),(85,99516339626068),(87,7822266266799280717976),(99,10256777044239291965458),(100,631423775762676315617599103120),(103,628941247846624910751009652919),(104,631420150498008126055739801686),(105,117658348617879),(112,139652339499127),(120,616566985757479884596738334873),(122,7969822190145161576469),(123,7969822186296669536391),(127,703177749821822150881258446868),(133,10404346509172259651611),(137,626472922521282957321277120669),(150,8154307656827316445339),(153,9335038892430503157908),(154,66499000599488434414002316),(163,130869688240410236721250326),(165,9408947465916891193494),(166,117658147291287),(167,75565907353110007013261468),(168,122610177507483),(170,74356907868128918665347224),(173,12544200349122673451028),(176,9408965510005369086167),(178,139653413519479),(191,124825206662251983023669283),(192,626472922521282957319531315244),(201,107598235323386772274356229),(215,10846928735012546469922),(216,10847144912193109426215),(217,10847144912193109418018),(221,1144031966519025736),(222,126455515512999),(223,108203214751036999385817126),(226,6957158679035360798901875314835497),(228,1035951071812313184),(230,132507124990097),(237,108203214751036998446268454),(240,12148170810),(244,224496517633718386492145986908729745885438107503951876),(245,1022575348745992497062811754531),(247,1139534405145436213),(249,5132068667451183481089886615126172),(255,4649871448970745626463030159276285754796818477),(264,9335115447577727025309),(265,2515281263158786803703400460992540),(270,108203214755541699262816303),(275,128654404575399),(276,1112518866104737967),(286,42041906578236107041423153321678897309),(288,93393246190384046278090777),(293,2271823009066154195719340926566406),(294,1085464828586475654),(295,102762421346442267177754649),(297,93391917921215851992055840),(298,1121522214719889577),(307,14499438109751106387972),(308,344407297370229188082783783015600710066217),(314,16783288447400322568032357254172934152),(316,1080987064260624449),(317,93089686439286747301126164),(323,1121499123163668532),(324,1139513522411446420),(326,1603406818917769252),(327,1121499673456353428),(330,1139527816330846334),(331,11437260579666835849238),(336,57430765657765662059315344),(339,5172571589052207329671947056783543),(341,13909313461470162878500),(342,136351521972281),(343,1884262),(345,1107986675685277831),(346,9372067517708566831329),(351,292179541232683067103909191702),(361,9335025395927688126617),(367,9076622342513851834518),(383,6369374839421517564170001812013084),(396,102265050865717),(398,9408965512754080579751),(399,240186059693377558900690329608),(407,93091900048575593386975268),(415,217903139096921180044232376339),(430,93696104717478324525719593),(431,11437553315291949621286),(452,1613958),(453,199),(454,1728646),(463,11953868503918762827780),(464,30831298091300944729382916),(467,1053968221517553861),(468,116561924391109),(469,125358017413317),(473,179226167279687),(474,179227241021511),(475,3763523139640452431888),(477,14362935495),(478,15436677319),(479,15436792007),(491,963886881912397913),(500,14942340130748496445506),(501,1679494),(504,1794182),(505,1925254),(507,128657491853447),(510,12544182333624451440660),(514,42041460313225904667179205812580417688),(515,16912474177),(518,9335178533710396555464),(526,1080978823225868432),(527,16711876807),(528,1121500773102297238),(529,1080995317913796782),(531,812120101421584147896101838865),(532,12396716465226405969936),(533,12396716473473078755344),(536,13134590743870720876589),(542,1008921229187940496),(543,79),(548,262469585527588075253608267780),(553,117661972979867),(555,107598235323379625314517013),(561,5172640918833043061140562239914140),(562,1062975420973654229),(564,1022571721747150195846537592854),(568,14622988718104872805183137945485516820),(572,623990696393527666154492207129),(578,77078245480487479651541207),(579,67405547480326508163293320),(580,1139539913106366621),(582,1148557009711120574),(585,631417430230437543553942134918),(592,139104060137645),(603,123155503849561),(608,1080947481573335064),(612,1148557008570163405),(613,103915459944506),(627,93090424327065744735379485),(631,10404346509174138716187),(634,1148553159742546110),(635,65969186483454131075741808798399143942),(637,8892303531561723240584),(644,1148557008570065101),(649,473729549459023703516738106775474431811604),(655,1013427027905683616),(666,13134568225872584187940),(668,2576128491667288936085706539925510),(669,8032096675049588280127517135863814),(670,8855464075062946955301),(671,12913288357932669026334),(672,15053110669932885622814),(678,1008928926708973726),(679,2810137),(682,29319661241962540315353113),(701,963870387090677800),(707,132506520682669),(721,128657491853509),(722,1026930674324283433),(724,1121527164602728614),(726,1080990369708310633),(730,1080990369707925609),(736,8449599696438547857609),(737,1135033556780163125),(742,8302034750498034753696),(746,13134581738870691110980),(748,139104396026044),(750,129359564199774646644260906),(756,13134590746069945851940),(757,906210194052786854044901949485),(763,16175161573),(765,9408924974308643963053),(770,54407270264867203918012468),(777,9408924976504311513222),(779,108203546837467422882717769),(783,13503584177088541573166),(784,77078208586990535065616582),(788,9408947492308324499622),(789,93998336330025563111079958),(790,11437553315291949621270),(791,76473782318448895560229018),(792,1112512817314111641),(805,1139548160517644384),(806,16711868569),(807,136903627317374),(814,21103969179245190212377707377777516594),(823,120960574455942),(825,136354878636151),(828,16783288509304276593719499654204563476),(833,12282404984),(841,67103352950441143751065734),(843,1080973870255112257),(845,121510330073116),(856,56494765993924896114485851885983203348),(892,140203706269886),(893,1148522920622030982),(898,970568567251504534098876243974),(901,12618536781614682906631),(905,567608270036834116992248358965404722601990),(909,207996898847158477818741964804),(910,3726625148993387438105),(911,102762421323925919114043412),(912,1926992337962773258603244275417092),(913,14647012050793696116740),(914,1139531665762648237),(915,14610172612439680614406),(916,15089733908562725355524),(917,15089787958356128956422),(918,102266661511229),(919,765084727195193116863389728804),(920,3481897),(921,3514653),(922,14351918195407746891782),(923,3547417),(925,1318510146938072816486435025788948),(926,982954919705807997295122317321),(927,3318025),(928,2760969),(930,1148553159004086455),(931,129660319644891343849947155),(932,14462598659850004201478),(933,126940679326662691903455254),(934,14794640053176776130566),(935,77078208586999332232421559),(936,93998336303003415255498774),(937,108505446138378965351972886),(938,15385134061506068627506),(939,3320801272524366372887),(940,1139540463197724829),(944,3449113),(946,3514649),(947,77078356066362034874646680),(948,3219739),(949,8744815141316982169778),(951,3350811),(952,3416349),(953,2793757),(954,1117024657037074497),(955,3547421),(956,15938536383717355175986),(957,3481929),(958,9408852908468738457753),(959,3481959),(960,3481969),(961,1338772745269375909803418336673796),(962,3252519),(964,3350823),(967,3449129),(968,2531625),(970,3547433),(971,2150128550537476016981492537360390),(975,3481901),(976,3547437),(977,3416373),(979,93392766444406249623830548),(980,2629913),(983,3547445),(984,2547993),(988,3547447),(989,3383611),(990,3416379),(991,2555776747748960717202868393869318),(993,1139532766214004890),(997,3547457),(998,3187015),(1000,3219781),(1001,3252549),(1002,2028429149014349121198275170451460),(1003,3187055),(1005,8172095709009967047170247023314661493446431169647291668702101287741849606),(1009,3514697),(1010,3514711),(1012,1148553160883396823),(1013,14499618272979467206722),(1014,14610298737421724516418),(1015,16980598910),(1016,3285329),(1017,15053020595190753755202),(1019,9408947465916823945366),(1020,1139547607473250485),(1022,54405499188271749445918728),(1023,13134626775416653520932),(1025,3514709),(1027,3383639),(1030,1867876),(1035,1753174),(1039,3514721),(1040,12617996332616766644249),(1042,97020134199069293020495880),(1043,3449189),(1044,309517654655852345188011106340),(1047,3383655),(1049,31132238197548901095252000),(1052,1835135),(1053,93696104730989123407880230),(1055,93696104730989123407880214),(1057,8412471988114417819676),(1058,13540261456164526620678),(1060,14647012061241271173124),(1061,1148520721598988442),(1062,2474709017822220544144454808125460),(1063,2548021),(1064,292172589835415292292806918164),(1065,117657945710681),(1066,1148547663124029610),(1067,12949965645805820968966),(1070,693275741144415467583658205204),(1072,554626153516774707917492453380),(1073,1130524467246309524),(1075,415961757322706005379592093700),(1077,16712130686),(1079,1135006073687121981),(1080,1108007568553951382),(1081,139104396091436),(1085,8301940138067320078360),(1086,279805582444985181619504750612),(1093,837765198806908986),(1097,11437553318590417379366),(1100,732891031327367254858969456648),(1102,1736788),(1118,136904701190297),(1122,1144037465016688736),(1123,86321931657300),(1125,1245208),(1128,1144046261109710960),(1130,30830265051100522454581254),(1136,1144014371111755800),(1142,991329),(1144,1277980),(1158,954865381221572661),(1160,1376296),(1174,138553498476609),(1175,1409068),(1184,9297996777242667491372),(1189,1474612),(1200,1139527815324213374),(1204,1490998),(1217,1523770),(1218,9408740302525538148403),(1219,8191327264457341984921),(1220,102762273731958381172138013),(1223,1139543209358950458),(1228,64),(1230,16912228417),(1231,129660541032845124865015828),(1232,2821370978069493951873248609599632851263004806),(1233,92367097438265),(1235,1148555359033999446),(1236,6346382558636177530924),(1238,1148553160682168510),(1241,1638472),(1242,837764099160416317),(1243,1785000614852978297614542898905108),(1245,105015843979419),(1247,15369666760),(1249,1835104),(1250,139102986403898),(1251,136905774383190),(1253,90673421260580225223573545),(1255,1966192),(1257,2031736),(1259,8523358265),(1260,2080894),(1270,12618104422856315822087),(1272,954858789118541908),(1285,9408924972109150945425),(1293,139652339515511),(1299,7379400247656378327068),(1307,8486403079599613861916),(1313,139653413257335),(1314,100067638968377),(1315,136351656763449),(1316,1121532109519233177),(1317,1013405584475791494),(1318,1085497267669303441),(1319,2454463747326441678226592547356708),(1320,138554572218433),(1321,3449141),(1322,1139548160517742805),(1323,2150158270771006118228631549427716),(1324,5679540209187699796488358398705672),(1325,16980517093),(1326,3416405),(1327,77076068507949713904205980),(1328,103063324478132885389705248),(1329,11363464596172743024660),(1330,140202632503382),(1331,3481957),(1332,1032469801304868081667202785300),(1333,304565894498710806495960145956),(1334,23112671042815891865230602709613234835936279699497),(1335,16711606453),(1336,250093207523047756379608817689),(1337,3383607),(1338,215421214094099937019488895001),(1339,2089249140121793214143371439054880),(1340,136905707921577),(1341,619037123143232545580559614108),(1342,117110270763161),(1343,8892344075504718184593),(1345,1121531561441140889),(1346,1121531561441157273),(1347,132506990542897),(1348,6490967831601767584521470937071648),(1349,11363757331797856657428),(1350,309517654212945821691847933972),(1351,13134568225872584286281),(1352,11363649245956488470569),(1353,17114800312),(1354,16175112365),(1355,72845159779810440309448741),(1356,12544673227633303633940),(1357,93089501971846011145265193),(1358,193140408490553001469529890820),(1359,15237560108916392214578),(1360,2793781),(1361,2793753),(1362,72846599242925462586622112),(1363,1121518367436087494),(1364,1126035161471426738),(1365,139102516633757),(1366,9076798002144061595798),(1367,1139545959749345461),(1368,1121531561575375001),(1369,136901815623861),(1370,136903694672041),(1371,1139547607204798522),(1372,136903627808894),(1373,9076770979996407218326),(1374,16711999672),(1375,1139534415213011092),(1376,140195182403647),(1377,9335174021313602404500),(1378,1139531665762721980),(1379,8302007727800892760212),(1380,16711876819),(1381,1026915284315185189),(1382,16711999704),(1383,136905708282069),(1384,135802035544212),(1385,14456835218631758321070157114678362132),(1386,2150158270771006118235229424582662),(1387,93997229354213564211183636),(1388,7379472288206509449257),(1389,136903627808952),(1390,2089338271804474187570574700912676),(1391,267426182051991750787713048617),(1392,136903694655657),(1393,136903694672053),(1394,977365239832690760),(1395,140204444131497),(1396,8892344074404737130656),(1397,1121520015763742889),(1398,136902687924377),(1399,16980418733),(1400,36573843380488864300204052),(1401,85766269542453),(1402,10801235113813172382872801666050269204),(1403,693273021504043192437245681669),(1404,2555776747748960717202867924107270),(1405,1135007168165584950),(1406,114852565098906732856778781),(1407,1135030263614021686),(1408,12544177830023884120084),(1409,534854176681272382350674804872),(1410,125730683595907182415446048),(1411,1139548160852983981),(1412,1876102),(1413,3416421),(1414,2292122757084611827494454647136281),(1415,101166412267655),(1416,105015240040582),(1417,344407297512208531189272700568257859854377),(1418,2109620692288901001425447855497252),(1419,2474746155116483280819359127609380),(1420,13134626772667739963428),(1421,2109625644956638054969594528473124),(1422,999920077515260000),(1423,792301272401087145672706490400),(1424,140204713017564),(1425,1148557009375428781),(1426,1148557009375518910),(1427,8892344063958369640584),(1428,2109625644955752507655320309702697),(1429,1139511872942653613),(1430,139104999809221),(1431,68010194893607202471477392),(1432,101167217918013),(1433,1139543210835943593),(1434,139104999022685),(1435,1139543211641249949),(1436,1139543211641315501),(1437,96768364961801),(1438,17114800344),(1439,9408812373323179147414),(1440,9298244506558254260277),(1441,1139543209493881005),(1442,2576145825246207133527620362772500),(1443,107598862557726223549145156),(1444,2080992),(1445,131956428709953),(1446,39553047839231002073372720432780646951064478883846),(1447,1139548159779242141),(1448,8892344074403931488409),(1449,8302025743848334500000),(1450,88521223381088),(1451,140204712886460),(1453,139102986395805),(1454,136903694557337),(1455,15033376833),(1456,1080981566836621377),(1457,17282053251296826103403107055718154262),(1458,1148555359034204350),(1459,1148522920890466438),(1460,96716463911642534359990304),(1461,9297996750854388424749),(1462,7822266263500544508056),(1463,90678180498030495371919372),(1464,16711606441),(1465,6937109031476173162481815929937942),(1466,13171245515396144840740),(1467,15033425985),(1469,94905362591999278646181930),(1470,1032467685131204872661195202585),(1471,99135754527523827993837585),(1472,103367511432038939215175702),(1473,102764192251889392011616329),(1474,11363487115820214427684),(1475,130857387614409),(1476,1085464828318040198),(1477,990912329042010308),(1478,1148557009375551696),(1479,16980467941),(1480,1139531116543770772),(1481,93090424327065744601022489),(1482,732891636823294734149783724068),(1483,11437512781245968695303),(1484,93695551328666912121307177),(1485,9187446923244502040729),(1486,136904701567129),(1487,113643491687322366918598712),(1488,15200662108922136043576),(1489,102761941677051505598177305),(1491,136904298651801),(1492,93694961032856553415655449),(1493,693272114366956623696335413268),(1494,136905708282057),(1495,138005421236425),(1496,1121531561575383193),(1497,75264708924879477685928089),(1498,102762421346446116274118676),(1499,102762421305910970848714772),(1500,16711868617),(1501,7221379649562506678158901750562836),(1502,136905708085401),(1503,102762421346442267177754644),(1504,102762421346442267177951261),(1505,93091014622876103306747924),(1506,84628386424216047893815318),(1507,107598567396306945705582628),(1509,10957852425724612870180),(1510,10441208451781321949190),(1511,136905708183705),(1513,93392766444406249623814152),(1514,3800421132487614603289),(1515,1121531562246725816),(1516,12544200349672429477908),(1517,93089686457301145810575380),(1518,4605438751921579837604595493398600591818170438),(1520,1582191373794443236556237485244420),(1521,93091900048576693099929636),(1522,12544339963460102823956),(1523,136904298799288),(1524,2535593383927438292091200881467428),(1525,255045572327589054522597621764),(1526,107598862521694126921556004),(1527,267426484283635823224025587732),(1528,93090424327065744601137177),(1529,1135044010395533398),(1530,93696104703966975753502742),(1531,11363487115820214427668),(1532,10367340416192292995092),(1533,1785000614852978297614542898888712),(1534,267426182051987246088574017572),(1535,10367484548974702641172),(1536,1148555359906701527),(1537,837769594772398143),(1538,138548934582325),(1539,136904701575352),(1540,1866199586675567109017255218135060),(1541,93997229354213564211183624),(1542,1139548160517742797),(1543,8412616112100734443564),(1544,886400735498763035597401940009),(1545,103669226351082535891025928),(1546,140203907670214),(1547,103368729025234195102449734),(1548,16711868629),(1549,16040427691),(1550,6653214726911094197125756091703304),(1551,102258943959085),(1552,1148553161084821670),(1553,103367511405016791560798230),(1554,1139548159443689653),(1555,102266124640317),(1556,16711950551),(1557,118761216090247),(1558,117659958976631),(1559,1026913077574344741),(1560,103371385505016089722675282),(1561,28317910085684182347199787789143722054301559947268),(1563,139103590375597),(1564,1866199586675567109017255218135069),(1565,1148550411634475184),(1566,841875700164511301571317506068),(1567,1026915276597567525),(1568,841872072944078327417131409428),(1570,8523395679932774949014),(1571,1139547607473234073),(1572,132506990280815),(1573,1148550411970207920),(1574,139100771778741),(1575,1148550411634393254),(1577,1148550411902738615),(1578,855784546460819582),(1579,886400735240495098968614035497),(1580,1080993666095251556),(1581,113643491687314119574618153),(1582,7221300422609028972433430093930532),(1583,27808540860932401333182483),(1584,693275741660924309344107044884),(1585,136904701649111),(1586,9408960997608910413984),(1587,9187518997882446725288),(1588,217903139613411998060121235461),(1589,76473782489586226726469676),(1590,35665710021103761037115412),(1591,886400735277397602011667947561),(1593,1139515171880214682),(1594,137455463710854),(1595,107598235323386772274618404),(1596,1121531561642467481),(1597,386607625975242043657965721357663156207634),(1598,135255433986087),(1599,8412679162495584509989),(1600,15200531496286605164612),(1601,12544222866021097381913),(1602,19608080564318087995829644182501376020),(1603,1008892082800304153),(1604,4694641732715702406917579528978162505432113160),(1606,16711606324),(1607,4828446203906886145766793838614052674467995656),(1608,12433402761948549922820),(1609,1139548159980765381),(1610,16711589942),(1611,2190757759251544668352068463411268),(1612,2109620692289638907222691686940680),(1613,13134568225872584024105),(1614,11437427216151650689062),(1615,93393356740225405496360968),(1616,10330573028832560971783),(1617,9335119958324179501084),(1618,17281688130779109733831304723453739033),(1619,139104127131760),(1620,210471871788570615883090886681),(1621,7221379648655221950059385349939220),(1622,221519075162676594288500897901043367037336191871688712),(1623,1139548159443640477),(1624,140202431144114),(1625,12544222869320035377172),(1626,122609909039255),(1627,76171218997757653956239397),(1628,136904298913976),(1629,65305546110558776927524043133746167844),(1630,1860053724232704050),(1631,31058024950335131328817159705780938463465598664708),(1632,11363577191111498047513),(1633,12544213862120780636180),(1634,693275137234948523123475161108),(1635,16913162364),(1636,93089686439286748240781353),(1637,12544740816812287483957),(1638,65305221574669726230795419363173744660),(1639,16845856894),(1640,14647165196274395291652),(1641,1139541005369638956),(1642,1139514621720625180),(1643,9187487458390128197686),(1644,10330573028833030774791),(1645,31058292606920534653843129826186277166925872332820),(1646,56494705102122083458993476406652141588),(1647,84628054292737532555853841),(1648,13134568226422339739683),(1649,1148555360443678783),(1650,1139534413400612990),(1651,93090424327067394069930009),(1652,139104126631980),(1653,8892344075504718520480),(1654,139104127590512),(1655,1139531116745236628),(1656,8892344075504718553248),(1657,139104126632036),(1658,1139548160853319900),(1659,623991297609643883310119985177),(1660,8276064954694311554513083642109972),(1661,732891939054749633958316810245),(1662,119686534126683053747281926),(1663,9408852908468738793632),(1664,11437801045707047976967),(1665,250091696476507745731731668997),(1666,26598766346961997491544072),(1667,93695551328668561455898665),(1668,102762421292397422382063641),(1669,1032473428561955796012945842181),(1670,2048768509300306193827614299308036),(1671,1148553161084854494),(1672,4381456082568430915963916080717860),(1673,13134563722822712401961),(1674,12961453738228705761251635348446978052),(1675,732894659211671279964430606372),(1676,16175112236),(1677,17114734823),(1678,292180447927029763675871453191),(1679,140204444491977),(1680,84627943648315082530856985),(1681,9187564039927376715936),(1682,8892222455218256404532),(1683,59488125444868289422899942028556886086),(1684,77078097811945552831226054),(1685,1764762774112797123438590556241924),(1686,9408852907919050186912),(1687,68916889258322026468835528),(1688,257522661221276436268543426585),(1689,2231322579062277784232364159156265),(1690,136901815607350),(1691,41875306563652931907501831397092597785),(1692,7261870194180952373618037546737705),(1693,794783197588411859880563351577),(1694,38385793097221177048481812),(1695,93696436785893249061920790),(1696,2393542229418190921537392270819348),(1697,38386531012021222826549270),(1698,232759024658453856363122933785),(1699,136343804387353),(1700,1785062519713071088108514704564229),(1701,59485062437015105915108400262820184068),(1702,1148555360443162791),(1703,1139543212245614718),(1704,990910679572963476),(1705,626473226154834541713504747720),(1706,1139548159779446972),(1707,89765140462371964467937312),(1708,1080962875138777140),(1709,42041845587366957086274768103795212361),(1710,1148557009912217778),(1711,19608019702233996458672799008914849812),(1712,1121531562246709432),(1713,11400637341584805478450),(1714,103064173001323283021479956),(1715,2535519103596072255525511036608534),(1716,12148170806),(1717,1080995318115123391),(1718,2810165),(1719,103065279977135281921474630),(1720,292182262422707962826025648148),(1721,212949262803023434589264822288),(1722,136905708183753),(1723,136904701550793),(1724,136905707937961),(1725,886400735498763035597200875593),(1726,136905707823257),(1727,792301272474878625566500921376),(1728,124825944802264998271008838),(1729,96721112518173455911616544),(1730,8412724156710349512773),(1731,55617303132337132177727551),(1732,99136972084698533870510150),(1733,12544330956260780974100),(1734,19608344260406572436250161416688418884),(1735,103367511432038939215175750),(1736,136904634474695),(1737,2231322579063310946032723608133657),(1738,98960409042985),(1739,103367511472574634396393545),(1740,7969822186295729070103),(1741,1121531561642483865),(1742,136903694672025),(1743,126032915041799790821318676),(1744,732894659137843769623208861734),(1745,108207679151342560171802694),(1746,136904701305001),(1747,28134776337527139082765767498737989666581273165828),(1748,65969186582489334403039671526820618246),(1749,136903493345433),(1750,15973802119),(1751,846786653983304383377290371094),(1752,1139548157296091248),(1753,140204444418232),(1754,13245176624473392693316),(1755,136903627448473),(1756,1148554809278111897),(1757,9297969753449839468601),(1758,9408960997608574730390),(1759,100067639099449),(1760,118780098020886115820675078),(1761,19608222461947780761275046981909266440),(1762,136904701427878),(1763,8302007727800892956829),(1764,103366957998189880329822233),(1765,9187446939738518765720),(1766,103367511405016790554009622),(1767,74356907868130567932788888),(1768,14462814860124271362078),(1769,140204444491989),(1770,14020088505352952971324),(1771,13171520269061697765432),(1772,17114816570),(1773,1148555360108077215),(1774,36573843362459620370456612),(1775,107598382910851808959569961),(1776,76473450488725851323400348),(1777,7221379650771543236788617770205204),(1778,138554572267585),(1779,299484376366985252406441711015806212939812),(1780,98964435640381),(1781,299614134341569300789526421540),(1782,119988433544700833395154950),(1783,299612924972964776347271864349),(1784,619044377214654560521313239220),(1785,15503646889),(1786,1933412),(1787,76472970819351034809909448),(1788,1603340847951945795),(1789,138542827675701),(1791,138554572021825),(1792,9187519003929760678056),(1793,102763306745121806009704468),(1794,9187564039926101377176),(1795,9187586534283328946328),(1796,69519875838553817981722649),(1797,1148553160010981566),(1798,693273021061321341265286209541),(1799,139103321940125),(1800,1924881752448672614255098183005977527084704378400391954438),(1801,20273120502715742820949517564985622553),(1802,100059920670745),(1803,9335065914029608697884),(1804,1008923978503487577),(1805,1008923970248548377),(1807,12080062489),(1808,1139540462795399294),(1809,954862082686656537),(1810,881482225007559100751447588900),(1811,990910679573217414),(1812,963864885841281073),(1813,17114800185),(1814,16711614590),(1815,16711876734),(1816,8744815141316914987162),(1817,139104999669853),(1818,77076917049169904617586839),(1819,136904298537113),(1820,1080947481975988248),(1821,1008928926708973759),(1822,240186664894157130813128720413),(1823,94568469504061),(1824,9408947485150357741623),(1825,84931392538783061891235862),(1826,20106967028006567832216418427947294761),(1827,119988322805682997972582406),(1829,100064081485887),(1830,1139543212648267964),(1832,102762089264516544363667481),(1833,9187509993982599512265),(1834,139104999809212),(1835,140204712763580),(1836,136904701288617),(1837,136903761911961),(1838,1080989268317118505),(1839,93694961032856553415680025),(1840,8855446054062535483441),(1841,8855247895676850700337),(1842,1108016364579774630),(1844,2089338271804474187572223968354340),(1846,7379517340147044098102),(1847,15237289858851003482134),(1850,693273020692386448246155976724),(1851,136904298930375),(1852,11363487116369903132708),(1853,136904298897534),(1854,34155954888291758536826925),(1855,267426182052009765736313929769),(1856,267426182052032285383919575081),(1857,8117414157133011845148),(1859,215421214094099937019488870425),(1860,139100905971740),(1861,11437445230550093045801),(1862,732891939054745133107468615688),(1863,93695551328666912121233430),(1864,1582191373190164848235603831078916),(1865,1582206226354241226135316910358532),(1866,1139540463197839517),(1867,117108257234972),(1868,1062975420369567944),(1869,103368729025237493704482886),(1870,9408969986113917010078),(1871,846786653983331405525146026057),(1872,292180146544152111757304176665),(1873,93696215524046854884311065),(1874,841829755338013664344149499929),(1876,139103053717532),(1877,9335119972063175688236),(1878,8154280603887161753628),(1879,8744788083430233243692),(1880,1139545959749345463),(1881,1121515068698968148),(1883,594280135451020834569070125081),(1885,616566985868160348488501362840),(1886,1085493419310841900),(1887,9298136362446528184406),(1892,564565343267803042475728511001),(1896,9224480051020600803506),(1897,1008916273667153945),(1899,5071211538142560840257239738966194),(1900,15033311297),(1901,1148557007495995549),(1905,626473226154857059711641600200),(1908,1035937872505249833),(1909,9408924968260658315360),(1910,1080990366620901488),(1915,8892362091001128157228),(1918,1035937876733141093),(1919,126458199982199),(1923,1148557009711120606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ac045856f1921 0x15f42c0816307f6 0x342c1bf83d51602 0x1f243f38805105a) (w 0x22646448c8f0f1a 0xcc258823b031a 0x70c1bf40c5872a 0x2c2c3e4835f1956)) (q (w 0x1d7c3b08a7314ba 0x57c04a8d210eba 0x2f2c44c412186ae 0x179c674823b031a) (w 0x149439241398db6 0x70e38389ce82d3 0xcdc1368e0f16d9 0x32e417089288443))) (q (q (w 0x2edc5dd8c7f031a 0x34843af8a5d1616 0xe542e584b1012a 0x32e406288f8845f) (w 0x21e4472868b05c2 0xd0411788e911de 0x34d42e585510686 0x23e2062c80d0c66)) (q (w 0x2b3453984c51752 0x2ca444c88ff0f16 0xcc1a18cd50476 0x14a409c422f8b96) (w 0xe54090822f11e2 0xd4401986330b96 0xd44062880d04c6 0x115406a82211306)))) (q (q (q (w 0x14a467486da818b 0xc4c188830d11e2 0x11541108983018a 0x275c4a5863301aa) (w 0x70c4d98b77080e 0x35fc49e40c5811e 0x34843b087070f92 0x2402090c35102be)) (q (w 0x260c09081398e0e 0x70e1a183370682 0x1b54117c70719d9 0x3a621afc6bf053f) (w 0x1b6a0b4c60d02d2 0x48409c8529045e 0x70c1af898302d2 0x383c71f412188aa))) (q (q (w 0xc340b48c270387 0x296c090869682d3 0x3144a5845502d2 0x23c5bb840713ae) (w 0x11543838eb6818b 0x5a6383893c8243 0xcc2588d050316 0x240458688e4845f)) (q (w 0x8be7078c37045e 0x75472381a519f9 0x28c42df8ca506fa 0x394383808113f6) (w 0x1d9439882fd1942 0x1e943d687ab0f76 0x1acc673835117f6 0x3824117898304ba))))) (q (q (q (q (w 0x9cc36e8121056a 0xcc25881ef0136 0x48452d880c8243 0x2ddc20380c50e3a) (w 0x23e4d9808f13ae 0x232a062c3371ab1 0x28c2090c94b188e 0x25e4343826315ba)) (q (w 0x1c1c46d8ba718f2 0x8be11d8351031a 0x8bc15ac7071455 0x8be4c181f9068e) (w 0xd0c117834102d1 0x236c5248c78845f 0x2e544bc435f8e0e 0x1c1c46d8a31174e))) (q (q (w 0x1eac398818b0476 0x62c0f780a104fe 0x179c64d43ad8272 0x24f451884a10807) (w 0x9fc3d58a670e0e 0xeb409c81910142 0x383c09081ef056a 0x3564117835e8243)) (q (w 0x2e644bc422f89b2 0x28c43d28ba714e6 0x6443838b8511b6 0xd44117825d056a) (w 0x2b344eb81211306 0x101c5bb808f09b2 0x4840788e048243 0x2ddc04784d908aa)))) (q (q (q (w 0x35640f78a6c81e3 0x2ddc4eb8e3905da 0x2f9c52d868b0aea 0x136456680f1175a) (w 0x3c62038b77011e 0x383c06280af1295 0x20cc5378978815f 0xb844bc40c582be)) (q (w 0x197c2f386a315be 0x14a41a18caf0db6 0x1c1c51880c50272 0x31611d8b7713ae) (w 0x9436d855b090d 0x74c2f3848b071e 0xebc34484910afa 0x31bc50a818319c2))) (q (q (w 0x64c22084431a96 0x2c2c3aa87310efe 0x69c5cc87b30f6a 0x28c44bc856b04c6) (w 0xd045718707115a 0x356415a80c502d2 0x136456683c113ae 0x260c1a886b316ee)) (q (w 0x38142d68455015e 0x136456680f101aa 0x2be2038b77011e 0x8ec39d86e50fb5) (w 0x128427f893d02b6 0x299c64d85e70da6 0x1eb43d588030e62 0x14f44808b9302be)))))) (q (q (q (q (q (w 0x27ec4e68a2b1462 0x1afc7078707115a 0x38142d683c113ae 0x23c26c8acd01aa) (w 0x7bc078809b04e6 0x3165bb8407015e 0x1ca441e81e70be9 0x111c1cd87f307d2)) (q (w 0x2c5c0c9857d088a 0x28c473f856b0bae 0x1c1c5bd88ad13f6 0x6443dd8cbd14ce) (w 0x339c15a87a50f56 0x260c359835104ba 0x16b405781ef018a 0x136456686c913ae))) (q (q (w 0x101c07880d51c0a 0x25e2057cb77011e 0x8ec53a80c58e0e 0x4e45b0816902be) (w 0xa7c19b83431306 0x70c5a789b48243 0xbc45778121061a 0x2ee45d78be70d16)) (q (w 0x35470280af175a 0x2ddc203808f01e2 0x126c5db408f9222 0x2fc2078c085015f) (w 0x574382412184b6 0x5a626c8ab48273 0x350c3d98a5d0d61 0x26c24f80bd1752)))) (q (q (q (w 0x297466e418384b6 0xd5c0c18d448387 0x305c5ee418384b6 0x23a117c3b1100e) (w 0x8bc3fd429f96e2 0x3a82117c443176e 0x25ac4ef82b586ae 0x29745c1828a86bf)) (q (w 0x25f44f58dc91012 0x29bc5f38663146a 0x257c1758a791cb2 0x38dc46f8bf3093e) (w 0x201c36f8d968517 0x27ac752822f0ff6 0x110c34582e517ce 0xa2c04d8bf3093e))) (q (q (w 0x384a1d6ce3711be 0x25f41ab825b0306 0x275c2a8856b075a 0x2fcc2218e3711be) (w 0xeb65bb808f0516 0x350c3d9856d0385 0x2f45d48d451c26 0x25f41ab825b0306)) (q (w 0x26c1d68a351b4a 0x2fcc221849f0516 0x275c2a8870111be 0x60e5bb808f1c6e) (w 0x60e0c18701145d 0x2ddc0478e371195 0x2d1406c87528387 0xe544ad80a30c2e))))) (q (q (q (q (w 0x260a051c3b10886 0x203c3dc8c4d0c5a 0xbac4b480bd1b92 0x205c2d884b10146) (w 0x28e14f808f13ae 0x3664a98aeb13bd 0x1c1c4ad8aeb13cd 0x30a40478b770146)) (q (w 0xd0c5a740a396ee 0x3a40178be08517 0x23e40af80950022 0xa6c14c81ab035a) (w 0xc440ff87b30ebe 0x31344c186b304c6 0x26f44b8893506ae 0x2dc42b589d713e6))) (q (q (w 0xe542d884b11852 0xa2c17586631656 0x2ddc0478a790cbe 0x25a41318e1283ff) (w 0xcdc4c18c030d66 0x29e40ff84431ab6 0x23c5b8856b13ae 0x385a0ffc5b10962)) (q (w 0x18b45db8983012a 0x203c40487b914ba 0x250c4a980bd1b92 0x2dc44eb84b103fe) (w 0x7fe5bb808f1852 0x56c4c184ff1849 0x1d7c5398a5d0c5a 0x57c04a80e30eba)))) (q (q (q (w 0x25ac14580bd11e6 0x2b8453c84d90cbe 0x324a14fc49f16e2 0x10d45d683dd0cbe) (w 0xa7c4a683ad89b2 0x30a41df81ff01b2 0x11542c781c30146 0x2ddc0c1808f13ae)) (q (w 0x3663838a308147 0xbac72c8be713c9 0xa7e26c8acc83ff 0x7fe0ff894d12b2) (w 0x57c04a8d65176d 0xa2c05e88ff07d3 0x197c4e388d912ee 0x2b8453c8e59092e))) (q (q (w 0xfa2243cb711c6e 0x121c4a543e98962 0x23c4eb80a303fe 0x23e2051cb770306) (w 0x2845a241ff9c1e 0x383c19d88e5127a 0xd1448044878936 0x1974426893d0142)) (q (w 0x121c4c186b304ba 0x126c6888d5b032e 0x1a8c65c8b610886 0x23c71c84dd05de) (w 0x121e1ca85b116ee 0x2d846cb86df045d 0x23c34582e51972 0x2df4404809b0962))))))) (q (q (q (q (q (q (w 0x2ddc0c181ef090e 0x8be051839513ae 0x200c24884411a11 0x298c69f87ad0166) (w 0xe545be87b30136 0x37245b08689098a 0x2df4404822f018a 0xf041ca83bd090e)) (q (w 0x60c05181ef13ae 0x1a5a117c58f16ee 0x121e5bb808f02d2 0x124671c8aed0d2d) (w 0x16865b082b512d1 0x23c243849103de 0x28c1178c2916ee 0x362117cb770306))) (q (q (w 0x22f446d44879b4a 0x124604787071462 0x17461ab8ea116c1 0x121c2488c290b41) (w 0x121e5bb81ef011e 0x124646c829f1199 0xbbc5768c0713c9 0xad44bb45a189ba)) (q (w 0xd7c26c8acd1426 0x23c2d0849103de 0x8bc24342b596ee 0x3632117c0a30306) (w 0x2ccc32084250c2a 0x65c45f860904a2 0x234c58a83b10936 0xe542d8856b1186)))) (q (q (q (w 0x18741fd8538890f 0x16545bf83cd0c32 0x25c41d88bef1b2e 0xe542d8856b12ce) (w 0xbc5fd43fb8e16 0x6b43918be119fa 0x27cc4de819b0312 0xafc58a8299067e)) (q (w 0xfec1ab825b1b92 0x20c440487e10e16 0x12c404d8b7d0f66 0x275c2d88395090e) (w 0xd7c46641898ad6 0x163c1df8189075a 0x38dc05181ef08aa 0x23c1178c2916e2))) (q (q (w 0x2eda0c4cb770306 0xd7e24d8a631542 0x65c49486090941 0x1ebc6608b931306) (w 0x12c44b88bb7100a 0x271c63e43fb8136 0x96c1af82991426 0x2df43d983fb06ae)) (q (w 0xe541dd81c30136 0x30a40c482b50782 0x28c0f7822f16e2 0x2ddc0c1808f13ae) (w 0x2f9c12a40a3901a 0x2ddc4a5818385d6 0x257a0c4c08f0146 0x2dc406241c38e02))))) (q (q (q (q (w 0x38dc71c85d1011e 0x2ddc6f28c2903de 0x237a062c189011e 0x1c044be422f8e02) (w 0x3a8215ac08f16e2 0xd5c3808a191682 0x38dc0c4822f056a 0x28c0628c29011e)) (q (w 0x28c0628a5b16ee 0x336a051c9d3011f 0x25407140c58ca6 0x195c22f418982be) (w 0xad673b841e845f 0x25a21afc6010009 0x15d4757441f84de 0x12463468628890f))) (q (q (w 0x52a29cc68d1359 0x1a443fb414b8d22 0x1236342848c8b43 0x270a2e8c68f0fd1) (w 0x1ec41d45f58a42 0x186603d883e8c2f 0x18ba30ec6910e89 0x19f40df46298d7e)) (q (w 0xf601e84fa837f 0x365a27dc01b11a9 0x1ec15f462f8cfa 0x197603d8d24857f) (w 0x31b218dc31b1519 0x6445fe469780f6 0x1b7e1898e868d63 0x322372c6811d41)))) (q (q (q (w 0x1a0462b40c985c6 0x1bae2d98c1085c7 0x2272382c2c31a2d 0xb3466447259556) (w 0xcfe130833e8e53 0x293a089c33d0225 0x1ec428474580f6 0x1e6e03d8d408ea7)) (q (w 0x34323edc2cd1d01 0x19f45b947e7870e 0x12e033804a8fd3 0x36a20c0c33d0301) (w 0x16cc72247f7859e 0x20f603d8b169077 0x4239dc3210e75 0x1a0470940118732))) (q (q (w 0x1c4e2e58712907f 0x2682426c5cb1699 0x1a0461948518a52 0x2600a800890eb) (w 0x2622064c6910191 0x19fc37548798932 0x12e00a804a8dd7 0x2c6a41dc6711075)) (q (w 0x1ec5f448a98b62 0x4604880109177 0x378a164c2c91099 0xaba426c39b0bda) (w 0x2ec450d45ab8b56 0xee01d83de917b 0x22fe4a18ab101c1 0x2ada464c43707c9)))))) (q (q (q (q (q (w 0x390c0c448cd86a2 0xb3c48448cf858a 0x2046b948d385b2 0x6dc15b48d5827a) (w 0x22f44bd46958d2a 0x15f245ec66d11c2 0x211a100ca8f0402 0x29bc45e47898f12)) (q (w 0x22f6051867b0dba 0x22f417682e11185 0x230245ec0a30cf6 0x19b436e88bd117e) (w 0x28e4e980a30cf6 0x19b600d80190b31 0x2c1a45ec4d115c5 0x28c44e48bf8682))) (q (q (w 0x3582460c2730147 0x232c46080a915a2 0x232a054c9d31072 0x2a605489d305da) (w 0xdfa460c86314a9 0x13745a4411f823e 0x23663838a0891af 0x1e945398e8b1d65)) (q (w 0xd5c03d808f1522 0x237c71b891691bf 0x28143808a0d03de 0x235c6ce896f1692) (w 0x237e03d808f0dba 0x2834470ca5b11b1 0x1ec04788df0e02 0x2aea051c8cb0146)))) (q (q (q (w 0x1a2456d8abf01d6 0x198432f8d5291bf 0x1b7446b8d9c91df 0x2a444278e8a9313) (w 0x331c56349a192d2 0xc8c0f78905014e 0x2d2446b8e4b1342 0x11046f349a18dba)) (q (w 0x268448849ad907a 0x232c051894b1312 0x21d24c4c7010152 0x11c6ef80c30732) (w 0x299c49e8a150c32 0xcec2268a730f3e 0x1eac4f38e5d0bce 0x1b5c6a989010f4a))) (q (q (w 0x96c5488d7714aa 0x148435f8aab06ae 0x27ec4e689791462 0x21d24d0c1911476) (w 0x8ec061820d0092 0x1e7c49d8619008e 0x1eac2f3860914e6 0x295447f8a130f4a)) (q (w 0x237c1ab825b1522 0x27244bb86bf0e4a 0xad45668a3513f2 0x1b745a484551342) (w 0xac68a40498322 0x8ec12287968e4b 0x15b439281d70f2f 0x4f44f38e5d135a))))) (q (q (q (q (w 0xd746bb819f0102 0x28c429086170c32 0x32f451d89fb12f2 0x29cc68087ab0e62) (w 0x1eec17d82fd00f6 0x9740c88b850f4a 0x1c9469189e490eb 0x1e5c5b481d702b2)) (q (w 0x97465e89ad0ada 0x294c3e487ab0e62 0x1ec1ae8acd13f2 0x6445c287a514e6) (w 0x5645b4419f833e 0x67c77481c716a2 0x185c30c8081027a 0x2b3451a89770a42))) (q (q (w 0x340417e82fb10ea 0x294c53987bb0f92 0x1acc12e8b850f4a 0x2d2402489831806) (w 0x1260c8807b0dba 0x1240f78acd0b85 0x1b745a488d70e0e 0x26246d589111b7e)) (q (w 0x232c051894b0e02 0x23bc35140498152 0x14040c52117ce 0x2d2446b804905de) (w 0x1c0446580a30dba 0x334c04288c08093 0x96c290872914c6 0x126024880c827b)))) (q (q (q (w 0x67e34f865f19e9 0x9da0e3c3a708d5 0x1a7c3188cb7180a 0x1c1c3d98a3b0f46) (w 0x25f41ab825b1d16 0x1c046dd89251b56 0x252c36e8b4911ae 0x2a446580a30092)) (q (w 0x2eb43308e5286bb 0x1e8c09e43a78a42 0x25e41ab8e8b0f66 0x67c48885750e0e) (w 0x7bc2908dab1b7e 0x1b745a488d706ba 0x232c05180491296 0x2b3406c40a98152))) (q (q (w 0x67a06cc6dd11ae 0x1c0451a813d8a42 0x2d2446b80d9159a 0x28c46580a90dba) (w 0x232c46b8b5d0092 0x20f2024c9d30dba 0x18243ac40a38d66 0x1b7438388d08153)) (q (w 0x290c6318a1a81b3 0x1c444b9419f94de 0x1fdc4248d6286bb 0x23c44e45c380f6) (w 0x12d42538a0e8c33 0xfb42788d2e8c63 0x12fc2268aa7019e 0x1c062688acc819f)))))))) (q (q (q (q (q (q (q (w 0x2ea23acc7091235 0x153c4f647f79b9a 0x15ac4d6487599b2 0x23c33d89789183) (w 0x1c444e148d18e0e 0x29cc40387f691af 0x1a2455d47f7817a 0x16dc2dc891291bf)) (q (w 0x247c2e789e48b6f 0x2f5450f45b78b6e 0x16e64f08a0f12e6 0x278431884a313bd) (w 0xe2c6e545cf8c62 0x1ba474d82b68c63 0x20bc0df8595033a 0xd241d8856b100e))) (q (q (w 0x1cd43fa842a8dd3 0x9140b18cac8feb 0xf441e983930fea 0x1ba43ae878b0fbe) (w 0x129c01985cb05b2 0xd641ad83490762 0x3640478e2286b3 0x25540218bd71ac2)) (q (w 0x1a2c46688d30c0a 0x35415c82cf1c2a 0xd5c466896886b7 0x1dac11382b68c0b) (w 0x18a436c8305029a 0x9bc35f852d067a 0xcec29089c48c53 0x18a236cc935141e)))) (q (q (q (w 0x2544473868b0226 0x44e19083271286 0x44c4a5818115e5 0x35436e80e1011e) (w 0x44e1ab83490c0a 0x9bc1ac870112b1 0x254c4a889550d16 0x24244ab894f1106)) (q (w 0x18a604783571286 0x129c7078d0511ed 0x245c5008b490066 0x367c3c646e98dba) (w 0x284447c88990126 0x2f4c13f476b8066 0xd6438088fe91df 0x24c47e88f511f6))) (q (q (w 0x1dac253887511de 0x23a4137868b0066 0x1dac25388ef0126 0x1ba455589110066) (w 0x1b9c1ad8357185e 0x18a4047837506ee 0x1c2438386e10c0a 0x64437443598226)) (q (w 0xcec63546e7940a 0x24c4778191187e 0x1b9c36c88f1094e 0xd6448881810066) (w 0xd5c1a883490c52 0x1c1c384835b0d7e 0x1814370808f06ee 0x1a2c56741138226))))) (q (q (q (q (w 0x44c4ee896b13c2 0xd5c38486e1011e 0x24c3d1827e8227 0x383c0eb88f70f1a) (w 0x280c0c885cb0066 0x23c4a88a05122e 0x1b841b883751832 0x44c302835b0e12)) (q (w 0x23c60c89dc8303 0x18140c0894d00f6 0x23346c341138226 0x25ba0c0c6c905d6) (w 0x2b24771435996e2 0x2dc44b9435b89a2 0x1afc384835906b6 0x60436e80e1011e))) (q (q (w 0x250a314c3570226 0xb944b746d99af2 0x1ec5a4808f17ae 0x1b6634486dd0db2) (w 0x2b6c172838b1b9d 0x18a434486d9097e 0xd5c06a81130302 0x60604788e08227)) (q (w 0x18a638387091441 0x1a7c300846519e9 0x1afc3458acf0c52 0x181436e80e10302) (w 0x134435346d98226 0x44c36e80e10302 0x260c30286d905e2 0x12406a840706a2)))) (q (q (q (w 0x33d423286a68dc3 0x25cc38c89790c02 0x60436c82f10dc2 0x35436e860501c2) (w 0x260c08986bf06ae 0x1b66024840706a2 0x1ec383840d12b5 0x3ac20c0c6bf0302)) (q (w 0x372a206c44d0d12 0xbc460386e1877a 0x18140c084bf081a 0x260c08980d50db2) (w 0x44e024840706a2 0x25a20c0c7af04fd 0x44e1ab811316e2 0x280a1a8c0d50441))) (q (q (w 0x286c04783510e12 0x27721a8c6dd0ff2 0x23c48b89510dce 0xd4636e835101c2) (w 0x23ba1abc6bf06b5 0xd5c5bb435b8126 0x1c244f0435186a2 0x103606c861886af)) (q (w 0x67e36e819f0c31 0x36606c808f1411 0x181611d8d571131 0x1b740dd808f13b9) (w 0x23140478a028377 0x67e36e819f0e12 0x134414586651b8d 0x23a45ea88fe8517)))))) (q (q (q (q (q (w 0x302c31646d991f2 0xcc25380bd02be 0x248450a89791202 0x284430289348c5b) (w 0x25d430289288dcf 0x29d411d893a8dd3 0xc4c37386e917aa 0x244401986d902be)) (q (w 0x1c1c31687011672 0x22f42908e150516 0x23ca316cb77033e 0x22f4145896b0dbe) (w 0x1b9c59c8ad88dcf 0x1c1c4f383570a42 0x67c316891313be 0xdf405d80e6833f))) (q (q (w 0xbec0eb82170f2e 0x1eac3dd87650e62 0x15b42b787a50f5a 0xc3c12e89ad170a) (w 0x28ac45689fb0a7a 0x2d84253870712b6 0x397420684d10a42 0x67c46986b30066)) (q (w 0x23022b6c6291222 0x284c0c885cb061e 0x2e12316ca1112a6 0x34ac07346e78322) (w 0x9141be817b1c1a 0xbec0eb81d3042e 0x1eac3dd87650e62 0x1b9c25387a50f5a)))) (q (q (q (w 0x243412e81910b96 0x281450089ef1372 0x29520e9c03312a2 0x15ac431893b194e) (w 0x181413a89ad010a 0x148401981910b96 0x18cc4a5880d061e 0x1484380862d094e)) (q (w 0x38404781d309a2 0x1b9a0e9c6b30dba 0x85e0c885cb193e 0x74c1be894b101a) (w 0x15b40cf88d306a2 0x74e4888b770066 0x1c044f28efd1181 0x1c244f084d10a42))) (q (q (w 0x278c4ee830f0322 0x23c0e98913129a 0x1acc0cf88d301c2 0x12436e83511306) (w 0x23ba0cfc113080e 0x134409e41d38316 0x1aec35e81c6827b 0x33b452a41c78cca)) (q (w 0x1c1c2688521038e 0x67c5bb8a5b081a 0x7bc4a5419f880e 0x11ac1428ac486a3) (w 0x113455f8df70a42 0x101622684048adb 0x18a4316cc29033d 0x277403d808e8d67))))) (q (q (q (q (w 0x19ec64a46e9929a 0x1b823b5c89d011e 0x12fc56d8acd05c2 0x67c02480d50ed6) (w 0x280c38e89548ed7 0x1243748709143a 0x33a374c76b0c5a 0x2b6c56682f1077a)) (q (w 0x18b43b586e9097e 0x67c02480d50dba 0x242c33d808e819f 0x2f5c2b682e1122e) (w 0x245a2b6c4c50d12 0x242403d808f080a 0x1d6406a84c50ada 0x33c0248407033e))) (q (q (w 0x101c52d86b2819f 0x30a441c40cf819e 0xc262f08308833f 0x1f942ca86e30fd1) (w 0x2ea43da87b70efe 0xd641628263017a 0x16c41d88c4d1306 0x281450384a70ad6)) (q (w 0x6ec0b2808f1402 0x12436e8cb91cb2 0x33c1758113080e 0x3542708ae082cb) (w 0xa3a0ddc0cf0092 0x1a2453c44058156 0x26fc06781650376 0x6ee05e8d3c82cb)))) (q (q (q (w 0x8422b6c09306b2 0x78c49982510c12 0x1ef45c28b7b032e 0xd645d487b30f46) (w 0x260c12e870701b2 0x28142b688f71c1e 0x7bc0248e231402 0x384047883912a2)) (q (w 0x24c3cd41e38dba 0x296c06c421182be 0x44c20381e30e0e 0x3660cf8165019e) (w 0xbac0c184d10101 0x33c06c86290103 0x119c36b4165880e 0x67e19b82890307))) (q (q (w 0x1f942ca86e308fd 0x2ea43da87b70efe 0x2f42b585b10762 0x28744b98a1f04c6) (w 0x1b7450d8709141e 0x197c0cf898306ae 0x10c5b88a79157a 0x44c06a816515c2)) (q (w 0x36404085cf05d6 0x9540248407019e 0x33c1758adb019e 0x197c771404381b2) (w 0x101c268869f0cc2 0x2b2089cb7701b2 0x2b0c06a81659c1e 0x67e268869f0cc2))))))) (q (q (q (q (q (q (w 0x2f444983b10c55 0x256c4bc8a31094e 0x67438389e7142a 0x107403c807d03ba) (w 0x4bc2b185690a66 0x2b0c305819f068e 0x71c3308d5514aa 0x1c045778b710d3e)) (q (w 0x124268813d0a42 0x10c07080d9080e 0x2ddc06781130dba 0x2b6c17286308087) (w 0x35406780d90086 0x3302021c9d30092 0x239203cc4430482 0x381203ec3350666))) (q (q (w 0x3794067cbe705d6 0x366021804901aa 0x25644a182e51d75 0x19dc33d80e117ce) (w 0x2544383808f12b6 0x10c02480d50dba 0x2b8c46888d881c3 0x12406a80e1019e)) (q (w 0x70a070c04309b2 0x57c41940d981b2 0x24844bc8901127a 0x33c4c187071462) (w 0x2b8c14583370682 0x136402480d50102 0x38402180d91aee 0x2cbc0978ac28103)))) (q (q (q (w 0x2eb4574803d0cc2 0x256c21a8e05056a 0x36429080810e0e 0x136402480d501c2) (w 0x92404e40818086 0x3547028de4813b 0x1d4a06cc0430092 0x24c0c040e1817a)) (q (w 0xcf464d8901105a 0x28c52a89830bce 0x15ac6f384410cca 0x28245158a310a42) (w 0x38142d6853d1242 0xb3c139830d01aa 0x20403d808f0092 0x10c26c8407159a))) (q (q (w 0xeb450440a38e0e 0x13645668c29077e 0x10d401e8b2e8227 0x28540dd8900827b) (w 0x12406a813d12f2 0x38450a413d8086 0x4bc6018d2312f2 0x2b0c042813d067a)) (q (w 0xefc33081130a42 0x28c0b48c290d3e 0x23c02482cf061a 0x101c566808100f6) (w 0x28e383804309b2 0x28c1d38a5b1411 0x1ec04784070e0e 0x257a040c0430102))))) (q (q (q (q (w 0x2dda047c9550e22 0x22ec4c140818102 0x38608681228147 0x389a086c44f1c4d) (w 0x3645bb4113871a 0x48e0c88bda81b3 0x12406a8e050819 0xe8c2d140498086)) (q (w 0x1aec35e813d88d6 0x13642908d550cca 0x6045dc80488303 0x2ddc06c80810086) (w 0x36613489368093 0x2dda0cfcbb90085 0x126021804902d2 0x1b740248a1b0c31))) (q (q (w 0x2040c089c28093 0x17d436b40438086 0x12402184068103 0x10e4e9819f0e12) (w 0x1b439d82351539 0x6b40d58be08093 0x21620b4c2990536 0x1c0c02141819b02)) (q (w 0x6ee32c82aa833f 0x1d520e1c0a104f5 0x61419741c784ce 0x33d20f1c7231092) (w 0x2a2a120c6bd0a2e 0x2daa124c25d1ac6 0xc2212ac9410652 0x307c67442678d8e)))) (q (q (q (w 0xa2670788f084f7 0x2e4c4958197131d 0x264c47589450152 0xa2e6f68b928153) (w 0x2032155c94915a9 0x2d9449a43098b06 0x2b9c48c432f926e 0x335c5114357942e)) (q (w 0x25fc5598a4086b3 0xeb65b28970874f 0x2e02203cb65142d 0x103605986f70a66) (w 0x31d2233c5e3044d 0x229463a456d90d6 0x160e136868f16ca 0x274c5b2814d0841))) (q (q (w 0xc1c1488359074e 0x26ca03ec26d00fa 0x21ac335414d97aa 0x227c56a435993a6) (w 0x1a4463a43a7937a 0x114c0cf83588843 0xd2422a830708ea 0x114c30e435984da)) (q (w 0x168e1f089b288a7 0xcd42c18359102d 0x1dcc0ad43598692 0x2542888407024a) (w 0x5422c1c9031446 0x21ac37b815189f2 0x9b418380fd0b06 0x168462982268c33)))))) (q (q (q (q (q (w 0x359c05980bd12f6 0x3f4221849f0616 0x288c51c8583080e 0x306c18540fd9206) (w 0x23ca113c26d02a2 0x89c37a430b8db2 0xccc07e886b0dee 0xd240cf83590c32)) (q (w 0x1c3c388870d04da 0x27641bb837106e6 0x3f60cf8ccf033e 0x25a2113c26d18e9) (w 0x32544e943598696 0x1bd42a3861286e7 0x363c4f945838dee 0x67c4ec4613882e))) (q (q (w 0x18a61ac89828c33 0x1da315cae71215 0x2a8c0ad4077898a 0x260c1a583728c5b) (w 0x254a07ec70d01fa 0x219440388210242 0x160a1b9c86d0f5e 0x2f46af463180ca)) (q (w 0x19de04d84430cbf 0x298a33dc885102e 0x205c04d88211ada 0x201c4104689910a) (w 0x285453185330f4a 0x25e45b2809b1c82 0x354522834912b6 0x3b2448c46b381fa)))) (q (q (q (w 0xf42c146bd92a6 0x1b1e07e8de8807b 0x101a36cc35312d1 0x2fea33bc95d0cee) (w 0x96c209817100fe 0x254c06888f90136 0x2fac0e3874880ff 0x2644a7894912b2)) (q (w 0x357c404809b0116 0x110c05e882110ea 0x140c286851100fe 0x2e2452685e70da2) (w 0x1941b98eff0cf6 0x160c33b8e070876 0x35452283550cf6 0x151c2998e0b01fa))) (q (q (w 0x189477f86230dee 0x1fe1a48b650dea 0x110c6af806515f1 0x22241d6809b0b06) (w 0x1fc4a1896d110e 0x3f406a8a45033e 0x1bdc29983770d8e 0x2d9437a86251dfe)) (q (w 0x1fe1a489830d8a 0x102045cb890c8d 0xeb44ef8689007a 0x125c258849f080e) (w 0x18941df86d900fe 0x291437b86f50a66 0x2d9436380fd01aa 0xf61a489830d8a))))) (q (q (q (q (w 0x127c03fc0bd0f4d 0x101c04cc09b0242 0x1aca0e3c95d12f6 0xddc0e3886b007a) (w 0x3545228349033e 0x260c36386c501fa 0xdce4f983a6807b 0x484680894f0555)) (q (w 0x208440787af0f72 0xd54344863106e6 0x3f406a8a4506a6 0xd2437b853316ca) (w 0x26c24f865e8557 0xfe44a580d106ee 0x151c31189690556 0x1bdc37a8e0b0a66))) (q (q (w 0x3f406a8a450692 0xd241bb81c68557 0x71e07e80d5148a 0x71c43582ab0d65) (w 0x192432986ab0d5a 0x67c363803d0caa 0x357a01ec9830d8a 0xf20e3c13b0282)) (q (w 0xf1c1d9403d8e1e 0x2182155c59d0b2e 0xaac32b85731a92 0x2fec0718293016a) (w 0x20bc12d809b00f6 0x4843d687650f4a 0x228c4fa872b0fba 0xf601e88d686e7)))) (q (q (q (w 0xf21d3c0fd1295 0x279a01ec70d06b2 0x4ec73a43599a3e 0xb9406982a08277) (w 0x114c42540d380b6 0x71a1d6c5e30543 0xbdc0a54145828a 0x32821e3c26f0d2a)) (q (w 0x127c23a870b0a9e 0x3c00187c0880f 0x332a001c25f06c2 0x3e03d83831ade) (w 0x274a1b0c4190c25 0x353403144138e1a 0x9bc2d0806518aa 0xa441a489830f7e))) (q (q (w 0xf0c1d044538d22 0x1f9c6c7845d17d6 0x201c40185030a1a 0x1eb45fd8c091a92) (w 0x330412e82490f4a 0x151c0cf84530d5e 0x2dc0598145080e 0xddc24f84431abe)) (q (w 0x1bdc299807b0136 0xc944d382cf0d22 0xe861a4803d074e 0x2fc4660800308b9) (w 0x20243d78a5d1726 0x67c1d08613101e 0x5142038b650522 0x2dc06a8455001e))))))))) (q (q (q (q (q (q (q (q (w 0xddc24f84431abe 0x1bdc299807b0136 0xc944d382cf0d22 0xe1a4803d074e) (w 0xcc4f384d91191 0x347c4df4145804a 0x24840a288ef0a7a 0x18c0de86250b3e)) (q (w 0x52c2d08c5505ca 0x8541a6898304de 0x357c05984130006 0x151c4d38443093e) (w 0x115437b86f50a66 0xb3c03d80fd033e 0x1c3c1d383250136 0xf4348834906ee))) (q (q (w 0x277c5d589188007 0x104c6148bad16e2 0x26c167803d0d22 0x33043d6876506ee) (w 0xe9c00186c51306 0x2fac0db8a32828b 0x27920dbc9fd05ee 0x85648f8bab175a)) (q (w 0x18c1e1806509f5 0x19629985471b1e 0x18944908bab06b1 0x8540dc80650df2) (w 0x2dc203869117d6 0xb941b0849f01c6 0x2dc15882b7036e 0x2fec07185030166)))) (q (q (q (w 0x2c041248d4907fa 0x110c24f840702b6 0x1d94401814508ea 0x9743d287ad100e) (w 0x260c1a6834f1982 0x199c35486c518aa 0x1c3438783770006 0x1ec167809b064a)) (q (w 0xd240cf80d5074e 0x235c01e869101fa 0x2652001c19f13b2 0x1201ec6b90d8a) (w 0x1c5c4e940658006 0x3b5a0a2c9c301fb 0x1bd472a86d70bc6 0x142c09241b7860a))) (q (q (w 0x9b419b81b68373 0xd24001803d0d1e 0x2892001c81700ca 0xc4c141b79bfe) (w 0x6340e840039296 0x1a3c63a42498b8a 0x9ac0cf8c550fde 0xd665b289c2864b)) (q (w 0x177c6768ca70c21 0xe8634786f50daa 0x25a21d3c7ef18e9 0x252c1a58349064a) (w 0xe40b80650006 0x3392192c0bd12d1 0x1a144e944538686 0x315434883a68a7b))))) (q (q (q (q (w 0x25aa1d3c26b033e 0x178c76845979a42 0xcdc18284f91caa 0x18a42cec26d18e6) (w 0x1fbc1a486f70dea 0x14f6341853d033e 0x2540c484ff17fd 0x167e19b828916ae)) (q (w 0xd2c24f84431306 0x2632314c969017a 0x25a41a586318e2e 0xd2437b86f50b3a) (w 0x1be22cec19f0fde 0xc14087854d1836 0x32bc28e834318e6 0xd0c36a8ca71306))) (q (q (w 0x18c419b81f28c8f 0x7ce0cf87ef08aa 0xd2c0f987150c8d 0x18a42ce866312d2) (w 0x67c3f784750692 0x7ce1a483a70a7a 0x395436a85df1da1 0x1bd436b84f5074f)) (q (w 0x1940f9894a8a7b 0x34c21140038006 0xc7415b40d39b4a 0x14bc59041f38d22) (w 0x1a3c40b431d8c0e 0xc4e18988f08b3b 0x18a64c6834b12e5 0xc70a82dd0d05)))) (q (q (q (w 0x18c4715895c8c63 0xaaa001c00305ba 0x1fbc1ac42ab8fba 0xd240cf80650c63) (w 0xf8a07ec81701fa 0x1d121f1c3e10aba 0x181c76846479bd6 0x192613786230d22)) (q (w 0x119a33bca4d0b05 0x270a233c84b0676 0x1a4437a86490cee 0x52c17b85a103b2) (w 0x13e423383068c93 0x9bc2d08c550c92 0x119e34886f50dee 0xabc12e85af0e89))) (q (q (w 0x33a46798983032e 0x160c17b81d9149a 0x9cc62a82b1056e 0x2d5a0eccb250d22) (w 0xac612c8c0909fe 0x18f41e1838f0b45 0x200c3698d8f1602 0x1eb401284ff100e)) (q (w 0x2fc45fd8c090f4a 0x110c04d807b04b2 0x7644e144f9893e 0x2c941df86f509f2) (w 0x14cc6af80b308ce 0x1ec24f86910dee 0x11d4167809b0886 0x3540cf82730fde)))))) (q (q (q (q (q (w 0x212c74a811683b3 0x6d421185e30bbe 0xf1c0a585a105ee 0x6d62a386911c16) (w 0xf0c1c783e313cd 0x946c78b01075e 0x1eb45fd88071006 0x264c660825d0f4a)) (q (w 0x2cc0ec8b4b036a 0x1bdc37a85331abe 0x1c5c38a89690d22 0xd2406a809913a6) (w 0x26c167807b04e6 0x67c03287ef0006 0xdc407e849f0886 0x125c59e40fd86ee))) (q (q (w 0x33cc5da89b2836b 0x1b5c36a835909fe 0xdca0eccbb90c66 0x2fec50f89e1005e) (w 0x2f3217bc09b04b6 0x13bc20a837380de 0x142c64181b90aae 0x76419e82f711e2)) (q (w 0xbe429986151772 0x2e5c40f88030e66 0x2fec03d87a514e6 0x4843d6809b04b6) (w 0x7661a4848d164a 0x6e42ab837309dd 0x205a17bc50b1906 0x7661a486f703b2)))) (q (q (q (w 0xdce72b8ed90741 0x1c644fd82f71201 0x14cc1b9833d1386 0x1ccc17c83490dee) (w 0x2e5c3d6881f1006 0x1ec09087a514e6 0x76404d825b17f6 0x3f4435835306aa)) (q (w 0xb3c032819f0fde 0x1c6450a42f78006 0x76417b8a0f06e7 0x21ac3f78349134e) (w 0x19407e81b5033e 0xc167835506a6 0x270c5b281fe83b3 0x242a0ffc15f02ce))) (q (q (w 0x7644b4408b8116 0x67c1a487ef03fe 0x2eac04541d980ca 0x37c44b584330c0e) (w 0x189c3118bb900c6 0x1c644bc408b9112 0x18a40b3808b05ef 0x2d942a4854b0eca)) (q (w 0xd2c66089710f5a 0x26c16781d91306 0xd243f786f7091a 0x19407e819f10d6) (w 0x22e1b8800304e6 0x7660ba807507cd 0x27841b8c18b1951 0xe865b88bb91236))))) (q (q (q (q (w 0xf1e0c58b711235 0xcec18683a1065d 0x7fc4d3826f0a7a 0x1943f780030116) (w 0x67c07e886b0692 0x2cc0de85a0865f 0x13fc534875f178a 0x188c76886070da6)) (q (w 0xb3c5928b710c4e 0x14f4186848d0136 0x1fbc37b854904de 0x6f6256819f10d6) (w 0x1fc449083710851 0x1bc0a5875b05ca 0x3a42ab80b3018e 0x1d7c40e813b178a))) (q (q (w 0x24042858c5f14d2 0x1bdc299809b059e 0xcf418681ff0522 0x1fbc435826f0a7a) (w 0xcbc0de84ad033e 0xc03280fd0116 0x31e19787190692 0x4ee19d87191279)) (q (w 0x31c1fc84631da1 0x152419781bd0276 0x14f419e86f7091a 0x22c4d3886b04de) (w 0xc03287ef01fa 0x31e22a819f0692 0x28540598b2503e5 0x29a43af8719178a)))) (q (q (q (w 0x283c47c8b710a16 0xcf44d380c71c32 0x354137853d061a 0x26c167834908aa) (w 0x67c43587ef0006 0x31e045806501fa 0x14bc0258b6f1641 0x18c209dc11b07f2)) (q (w 0x14a41a341bd833e 0x14943078b2083ff 0xcbe0de881685cb 0x33cc0cb83750275) (w 0xc7429789fb1642 0xc3c13981f9068e 0x35ca09dc34f069a 0x317c2ab841500de))) (q (q (w 0x4ee09d8ce880df 0x2dc41578e7f1221 0x33b409d8611164a 0x260c12e830f19e6) (w 0xd2424685df0bce 0x1b5c59087191946 0x2f1403784ff0a16 0xb3c19784ad063e)) (q (w 0x1943f786f70a66 0xa440cf886b0692 0xd3c1a6830f0116 0x1eb440f876504ba) (w 0x260c66087ab0f3e 0x1be00180fd018e 0x1bc40b81670379 0x357a037c34900ca))))))) (q (q (q (q (q (q (w 0x1fbc37b8533064a 0x3f4435834900ca 0x110c03d849f033e 0x1bc00182cf0136) (w 0xcec60d82a08117 0x31e246826f0a7a 0x4ee036823b1539 0x8340f381970fa9)) (q (w 0x46c025813b0416 0xc3c13981f9068e 0x337c3ed84fa8277 0x24bc3068911101a) (w 0x151c674863301a6 0x12342ef85e701aa 0x13ec7128a20837b 0x2466f86090c1a))) (q (q (w 0x6f45b8891b126e 0x2c841e185e70276 0x184c58083fd0dae 0x1e7c53384ff08ee) (w 0x2fec40387651006 0x1eb43d58c091a92 0xd34660825d0f4a 0x22c0638983061e)) (q (w 0x101c23a8d5f016e 0xb3c04d807b038e 0x1bdc2998443001e 0x21ac1a480650fde) (w 0x1bc24f819f01fa 0xddc06a84550006 0x241928c848013 0x1bdc299807b0136)))) (q (q (q (w 0x21ac1a480650fde 0xc167819f01fa 0x15cc0f5408b80de 0x34ac56a84fb19f2) (w 0x241a0dec49f0e56 0x6f401687191946 0x2c841e185e70276 0x11dc3098b010dae)) (q (w 0x1e7c27f85070a02 0x2fec71e88071006 0x1eb43d58c091a92 0xd34660825d0f4a) (w 0x31c5b88983061e 0x59c64280b70116 0x101c0e3800f0012 0x1bc23a8443093e))) (q (q (w 0x123437b86150a66 0x1943f780fd10d6 0xc03d82cf0136 0xd240cf845501aa) (w 0x19c46a40038c32 0x1ddc0c481250252 0x3a404a815f0e6e 0x492004c0950e6e)) (q (w 0x622007c15f012a 0x97460440658166 0x3b442938cf080df 0x158a045c6f30c46) (w 0x333207ecceb09c6 0x5f429f88131b82 0x4ee276813f0bb6 0x29fa09fc4130009))))) (q (q (q (q (w 0x1da045c08b0a32 0x30a409f417d856a 0x71e38789ce837b 0x2b9c1ab817d1235) (w 0x1c3c50a417d8d32 0x21ac53c891083d7 0x1c2c09d420b833e 0x29743f282fb05fa)) (q (w 0x1edc20c83870f7a 0xa6c6a2883f0f66 0x110c23a80bd04c6 0x21ac53c413b893e) (w 0x4fa167c19f0543 0x1abc09d420b8416 0x2402192c9830277 0x38041de432f8e1e))) (q (q (w 0x6f440b434d9a3e 0xdc62428acc837b 0xe5c5f0861b14ad 0x116c22e83fd0a06) (w 0x196c132816301ae 0x1f245cc8d3906fe 0x2d4539882f14ba 0x370c3c5878d0f1e)) (q (w 0x69c019800303aa 0x1c4450742658b7e 0x9e6388827886eb 0xaba0dec1bd11ad) (w 0x292c04543a197aa 0x1bcc37b862716ce 0x1f9441085330117 0x22544f28e8f0f6e)))) (q (q (q (w 0xc362826d0742 0xc0cf8325017a 0x305477f89690aa2 0x21ac06a82b5019e) (w 0x4ea192c475033e 0x1c3c4f3413b8d02 0xc9619281c68743 0x4fa1f1c70f12f1)) (q (w 0xc960de820b064a 0x9406f8a9907c1 0xdfc52c849f0886 0x10e450e8ebd0476) (w 0x1bdc30a8b670dd6 0x1f1441085330de6 0x29743bf87650fca 0x1ecc3da87b714e6))) (q (q (w 0x16e41df8a1f1d1e 0x11d40cf886b0006 0x1b1445280bd093e 0x4d206fc33504da) (w 0x2d9c588807109e2 0x1bcc37a86450a9a 0x30546ed84e107b2 0xcd406f8acd0c4a)) (q (w 0x4ec45289830d8a 0xc22a80d50e22 0xd7423a819f10d6 0x260c362822680e3) (w 0xc388813b114a 0x1c41f1819f10d6 0x6f4105813f064a 0x33c60a830a80e3)))))) (q (q (q (q (q (w 0x23ec19780d5056a 0x6f423a80710e22 0x1592038c20b027e 0x35c212815b09fe) (w 0x18bc23e83d30a66 0x564221867d0762 0x4d6416858081bf 0x1c609f8a6f00e1)) (q (w 0x33c60a8cf713d5 0x25f406a8bf3056a 0x1c4002413b924a 0x6f6412837e80e3) (w 0x82e017802902d1 0x96c3d28bfb14e6 0x25da185c121044f 0x25ea192c9590dca))) (q (q (w 0x254a197c95d0dca 0x4844a689591b92 0x1f1c3d187c5100e 0x3a4017816887f3) (w 0x29cc3b284b11c1a 0x27cc4de89df1426 0x48404c87a50f5a 0x2664a5809b04b6)) (q (w 0x3a2045c6c50115 0x2df43bf85950796 0x202440586150e6e 0x15746c78645101e) (w 0x19644c1808b0a66 0x21ac5f88cc104b2 0xec4258809b033e 0x87442b4419967a)))) (q (q (q (w 0xbc1e58beb0a7e 0x2c041fe8cc3016e 0x18bc6118e0d01d2 0x201c41787651006) (w 0x12c404d87a50f5a 0x10621e5c3b10886 0x331431744199112 0x1eb41e588070eca)) (q (w 0x67c11984190f4a 0x26c4b688870aa2 0x205429f43cb8962 0x330c1458419998a) (w 0x2df43b0862f17e2 0x1f2440387a314ba 0xf2c1bf87c50f8e 0x25dc4b8809b0962))) (q (q (w 0x259c44388e912d6 0xc0cf80991286 0xef403b8eff0aa2 0x164c1e7409981aa) (w 0x118428687f507aa 0x185c1cb81ad0517 0x29cc3f1880302d2 0x27cc4de89df1426)) (q (w 0x36c06e87a50f5a 0xafc09086e5002e 0x18cc4a5809b04b6 0x180c76840dd8aa2) (w 0xe3c4ba85f70b1a 0x202452e8b7d015e 0x22c29985431b1e 0x330412c89830d8a))))) (q (q (q (q (w 0x22240cf886b17e2 0x2a7a1e5c4b10136 0x204c42487eb0d56 0x2dc1cb8beb102a) (w 0x2c041fe8cc30a7e 0x201c401862f1846 0xec41e587a50f5a 0x25c404d84b10886)) (q (w 0x25b4474896b12ee 0x3744a18967110e 0x3bfc04c815d02c6 0x67c06a855100ee) (w 0xa2a04cc3bd0006 0x6b40b18861072e 0x82c30b8bfb0356 0x1eb453987e31006))) (q (q (w 0x48405c80b50f4a 0x228c04d825b057e 0x72450f89c113ea 0x3b4c38889e112aa) (w 0xc319809906ba 0x376387895a8133 0xc06e86e503d5 0x35403b828b87c6)) (q (w 0x26413c8397877a 0x1b945dc83748133 0x347c1ae871112aa 0x305204cc0030132) (w 0x318c14543cb856a 0x308413c428b8796 0x1e945398617033a 0xd7438889550242)))) (q (q (q (w 0xf3e0cf886b0006 0x1c420980990516 0x96404589828133 0x1732045cbf11982) (w 0x1bea1eac4350a8a 0xe443fa417182e2 0x18821c8c3d107a6 0x32e42628545054e)) (q (w 0xcc3fe42a78d22 0xf464e4890f0b7e 0xf4e37b8c3103e5 0x1f840ea81a50721) (w 0x330a1f1c5bf0f1a 0x18bc23e853f01ae 0x1cac3ef8819100e 0xec422184b10722))) (q (q (w 0x1f8c06f40d78cfa 0x7543c58793100e 0xf8c52e80d7034a 0x12c42a8819f02ba) (w 0x35e1d885bf0066 0x97449a84cb00a1 0xdfc5fd873b0466 0x12c404d800308aa)) (q (w 0xcfa028c9df0066 0x24d46b98587071e 0x75c0ea818b034a 0x26c3af878d01ca) (w 0x161c49a40df93e6 0x2df45c9838f0316 0xdf406f41d58f46 0x1d7c0288cdf02ba)))))))) (q (q (q (q (q (w 0x16fc01981d50f8e 0x23e435e89190962 0x26c22a89df1426 0x37e5b8891080a3) (w 0x1fb437a86150bb9 0x1b3c362836303da 0x1e641b083fd0a06 0x201c52e8a691306)) (q (w 0x196412e82610e46 0x1d743af87650caa 0x2fec11b8179031e 0xdfc6548bab0e76) (w 0x26c03d86910006 0x304c1b041798066 0x16fc1d880d7082a 0x63e0b18033093e))) (q (q (w 0x9644c186c503e5 0xaba0f6cbf11982 0x63c15a833f982a 0x1ec04d840706fa) (w 0x5e415a8633054e 0x127c22183d101be 0x26c1488051080e 0xa9c60a894b00f6)) (q (w 0x1a445d68b71056a 0x1b342e1418f8826 0x1c9c12f85731812 0x2bdc0e580bb1a56) (w 0x127c22180e901c6 0x91403d809b080e 0x2a544f14391846e 0xe443af87a30246)))) (q (q (q (w 0xc1bf873b1262 0xf464ed89b10136 0x14fc64d8cd11029 0x39441fe8cc30d9e) (w 0x1eac4018a671746 0x2e04299808b0f5a 0x15440cf80db004e 0x127c221809b00f6)) (q (w 0x9e0ae8bad112a 0x22e5f8898503d9 0x36e0c585871261 0x6742c885a10145) (w 0x278c06d81d7039e 0x39441c786cf1936 0x1eac4018a671746 0x394059808b0f5a))) (q (q (w 0x20243af878d004e 0x279424f84430136 0x2dc448982b5182a 0x9e1be8691175a) (w 0x1e8c5c98123152d 0x279448983d1004e 0x14404d818f11e6 0xad41538c151296)) (q (w 0x104c3488bad16e2 0x10340f940278522 0x9644c186c506c6 0x201c3d18bf11982) (w 0x127c01387c50f8e 0x30544a5807b00a2 0xad45d68b71054e 0x9e20986910522))))) (q (q (q (w 0xe82028c6911af1 0xdf406b40a39a3e 0x7ac221817902c6 0xf0425883bd054e) (w 0x28c44fd88ad139a 0x28c5b8870f1242 0x264209802701ba 0x8ac71a40a380e2)) (q (w 0x151c069842303da 0x2d9437a86f7075a 0x33044c186c506c6 0x35405187c70f46) (w 0x9c06e869108aa 0x28e03880990826 0x1c3c49089bf1d6d 0x369401380dd08aa))) (q (q (w 0x1c40518413053e 0xf1c77b40278132 0x1e8c5be8b93071e 0x1b1413783d280e3) (w 0x2664c183630d22 0x28d2013c02711ad 0x6744f58c210416 0x37fc30b8a3f1772)) (w 0x1e943478a73125a 0x96c0908a19063e 0x27544ff80030aaa 0x51ca2500f6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,46733606772761),(2,2064508),(4,324017471605476366040061649034817244382718079036268569),(7,703177750744186392107418861593),(8,257522057164194992526507319301),(19,5172638408493043891981755456127001),(26,54503702640835042062978554688285376516),(27,9740205143287027277828),(28,1460496911638618596537382763282436),(29,534852968530387177594783252633),(30,140204577882170),(32,75264524615074624495222936),(33,8523808833),(35,742796666782169733297973993489),(36,7125623397299016820176433162826794641987911884804),(37,23576857594766550171230217),(40,140204444147881),(42,14942214005766452543494),(44,105015844192401),(49,95668115996806),(50,693292062196513204873948536857),(55,1866199586675567109018904686927892),(56,38093163193784129775141545434856634146305406836761),(59,77078208492409444191617176),(60,250090185208498724755682533401),(61,974901),(62,340313939879102091862098606588106987896860),(63,765073543856382232372814487572),(64,1139548158973935712),(65,124824616366432827151122451),(69,230496257447736981988363786455494873079411253369544729),(71,1135030263479803956),(76,56829669403761817368755636021192441914),(78,230483285182141527682633368771837312792525326776508422),(81,347129889484791243622427532562381540859929),(82,99516339626008),(84,3434659163717350308850830887111845358912897049),(85,99516339626068),(87,12544240881519320178708),(98,3791295484243229327861710183860627337149382676),(99,42374274434319201673149227963040358583),(100,9408663734191557648528),(103,9187564039926101483672),(104,631420150498008126055739801686),(108,23112782538367796755383453372017517342260575264809),(111,16711606312),(112,386607625934602947442883108186377607593996),(120,12544457061998149673033),(122,7969822190145161576469),(123,7969822186296669536391),(126,5030634336814818517032617809019032),(127,703177749821822150881258446868),(133,10404346509172259651611),(134,990912329042010246),(137,120960776315014),(143,6490532024114205700642424009957389),(144,93090424327065744735379481),(150,8154307656827316445339),(153,9335038892430503157908),(154,15938473325626191806500),(156,118477608307068424572575750),(157,42374254149431299316361430879857246233),(158,70730277996751719241498825),(159,16913465409),(162,16644833345),(163,130869688240410236721250326),(165,1148520721666203798),(166,7379161548077886939161),(167,75565907353110007013261468),(168,14966554779),(170,74356907868128918665347224),(173,12544200349122673451028),(176,9408965510005369086167),(178,9335065914029609517205),(180,3456776136164825906999493341162072378068566020),(184,77077322895553924133265542),(190,631424682383245028796836528168),(191,124825206662251983023669283),(192,113945612425733335698653254),(193,9335178520515183083669),(196,693273021504083733080027897878),(201,107598235323386772274356229),(207,1040449),(215,10846928735012546469922),(216,10847144912193109426215),(217,10847144912193109418018),(218,17114800217),(219,1135039062526099521),(220,703179261901438377002587602964),(221,13909313461468149473316),(222,17281282455350844531259953460212400136),(223,13208332683068834390054),(225,93090424349583742737874973),(226,6957158679035360798901875314835497),(227,16107151425),(228,1035951071812313184),(230,132507124990097),(233,14622725036875598029631430935873486856),(234,4650033444148838737638753396558049092584153113),(236,534852968530378151153001267352),(237,108203214751036998446268454),(240,12148170810),(241,65969186582489334070984763001911951364),(244,224496517633718386492145986908729745885438107503951876),(245,1080981566702403649),(247,1139534405145436213),(255,76472860120857898579820716),(256,59152755438073713203621795264626827309),(261,3456776136164825924331863038342446090429865993),(264,217897094246439658364829114390),(265,2515281263158786803703400460992540),(266,3122443289910166876243409381632913546884096020),(267,2048704128861775915107948880535560),(270,108203214755541699262816303),(272,9335065927773974864024),(275,1894252796002557742048275026321978719871082730335395586068),(276,1112518866104737967),(279,12544231877068844466196),(286,42041906578236107041423153321678897309),(288,1139543212245655771),(292,732894659137843766874228465702),(293,2271823009066154195719340926566406),(294,1085464828586475654),(295,102762421346442267177754649),(297,93391917921215851992055840),(298,1135009372222005309),(306,6277825150363759016552601990019202804150875007522891230289926),(307,8744815140217403359386),(308,344407297370229188082783783015600710066217),(314,16783288447400322568032357254172934152),(316,131956428742721),(317,9335119956670818033725),(323,1121499123163668532),(324,139103321939996),(325,347129391166519784713166702959524370153497),(326,1603406818917769252),(327,1121499673456353428),(330,1139527816330846334),(331,11437260579666835849238),(335,136904701649097),(336,136901345747070),(339,9408960997608574730423),(341,8276109519025380291499726513422345),(342,136351521972281),(343,1884262),(344,347130054908260145317205235661713088880660),(345,1107986675685277831),(346,16711950535),(351,25691961333322227715874838),(356,589386175366227660190707159678207494660102),(359,136901345747009),(361,9335025395927688126617),(367,9076622342513851834518),(369,108202661339699891323461673),(370,1148557008301564077),(379,1080963972637138998),(383,6369374839421517564170001812013084),(388,15839297636),(389,723414977078252716812566811528960408283850779955497738260),(393,85766269542459),(396,102265050865717),(397,37782916774040687840886804),(398,1148557009375305885),(399,240186059693377558900690329608),(402,4665404873419609486237181673963545),(407,5030488246286003636654885740970009),(415,140203907399782),(422,9408960997607500857512),(424,1139534412862988349),(427,9408803347425984692264),(428,1148555358362910816),(429,1785000614852978234564148384178184),(430,1008906380478259254),(431,132507057823868),(432,12618536781614682906703),(440,77078245494001027983925463),(441,1080981564823355457),(442,1008923972664475713),(452,1613958),(453,199),(454,1728646),(456,1716488551283971687590903389158482731501272274597484691481),(459,23295459114447774434469481324632493761195567185945),(463,11953868503918762827780),(467,76473782570679064679907506),(468,116561924391109),(469,125358017413317),(473,179226167279687),(474,179227241021511),(475,3763523139640452431888),(477,14362935495),(478,15436677319),(479,15436792007),(485,1148554810352263393),(487,2843683972436109793960657978973999693046415385),(490,9408924968811555791008),(491,963886881912397913),(500,2048738797228021553196900435566614),(501,1679494),(504,1794182),(505,1925254),(507,128657491853447),(508,53339938814977379030796960769977540633),(509,23112682171403273404145594872927087356823374045209),(510,12544182333624451440660),(513,13135149190224514818089),(514,9187325324954447355988),(515,35666521794937142445768711),(521,16644022337),(524,539053794738440321444499303982380666265620),(526,1080978823225868432),(527,12550823990),(528,1148555356215328902),(531,812120101421584147896101838865),(533,12396716473473078755344),(536,13134590743870720876589),(542,1008921229187940496),(543,79),(548,262469585527588075253608267780),(553,1139534412930850942),(555,107598235323379625314517013),(562,1062975420973654229),(564,1022571721747150195846537592854),(568,14622988718104872805183137945485516820),(572,623990696393527666154492207129),(579,1067479014090604588),(580,1139539913106366621),(582,1148557009912447166),(584,1148547113099509926),(585,631417430230437543553942134918),(592,139104060137645),(603,123155503849561),(608,1080947481573335064),(612,1148557008570163405),(627,93090424327065744735379485),(634,1148553159742546110),(635,65969186483454131075741808798399143942),(644,1148557008570065101),(649,473729549459023703516738106775474431811604),(655,1013427027905683616),(666,13134568225872584187940),(668,140203505017022),(669,8032096675049588280127517135863814),(670,77078356178969066445701298),(671,12913288357932669026334),(672,15053110669932885622814),(678,1008928926708973726),(679,2810137),(694,1126036807986757758),(701,963870387090677800),(705,631424986976153430005078163590),(707,132506520682669),(715,5679569920047442902537013427413017),(718,17114783830),(719,2843689415956309080478364528309243541098536982),(720,1148520721598955670),(722,1026930674324283433),(724,1121527164602728614),(725,1108016363505762406),(726,1080990369708310633),(730,1080990369707925609),(731,1035937876733206633),(736,8449599696438547857609),(743,1008923977697665049),(744,140203706245335),(746,13134581738870691110980),(748,139104396026044),(756,13134590746069945851940),(757,906210194052786854044901949485),(762,139103053717600),(765,9408924974308643963053),(770,16782984223636575138516489940519616520),(779,11437260579666835972134),(780,2080833),(782,140201826934967),(783,13503584177088541573166),(789,9408960973966791852072),(790,10367484548424946360340),(791,12618036868861838139465),(803,2454438988526135712069999804194852),(805,1139548160517644384),(806,16711868569),(807,136903627317374),(814,1085476373928009815),(815,19608019702233996458672811653768355860),(822,13208400238713586335751),(823,120960574455942),(825,136354878636151),(828,16783288509304276593719499654204563476),(841,67103352950441143751065734),(843,2398342472200383283220),(845,121510330073116),(856,32644797613767974376046633),(862,564565343267803094160492904473),(879,26296534919090384597655577),(880,75264118741675603815481496),(882,26297272802366881110859801),(883,93091014645395750912434217),(892,140203706269886),(893,1148522920622030982),(898,89464680079549716725309476),(901,12618536781614682906631),(905,69288058043844768866875220448814374918),(909,207996898847158477818741964804),(910,3726625148993387438105),(911,102762421323925919114043412),(912,1926992337962773258603244275417092),(914,1582208708279871308746537518120969),(915,14610172612439680614406),(916,11363487112521276825641),(917,15089787958356128956422),(918,102266661511229),(919,765084727195193116863389728804),(920,3481897),(921,3514653),(922,14351918195407746891782),(923,3547417),(925,160950945412861018827674296340),(926,982954919705807997295122317321),(927,3318025),(928,2760969),(930,299612924825269210624536494116),(931,129660319644891343849947155),(932,14462598659850004201478),(933,126940679326662691903455254),(934,14794640053176776130566),(935,77078208586999332232421559),(936,93998336303003415255498774),(937,18740564065547416613601300),(939,3320801272524366372887),(944,3449113),(946,3514649),(947,77078356066362034874646680),(948,3219739),(951,3350811),(952,3416349),(954,1117024657037074497),(955,3547421),(956,15938536383717355175986),(957,3481929),(958,9408852908468738457753),(959,3481959),(960,3481969),(961,1338772745269375909803418336673796),(962,3252519),(964,3006759),(968,2531625),(970,3547433),(973,217896187293811511616619069460),(975,3481901),(976,3547437),(977,3416373),(980,2629913),(983,3547445),(984,2547993),(989,3383611),(990,3416379),(993,1139532766214004890),(997,3547457),(998,3187015),(1000,3219781),(1001,3252549),(1003,3187055),(1005,32644797613773472336879657),(1009,3514697),(1010,3514711),(1012,846815067318801235305653002262),(1013,14499618272979467206722),(1015,16980598910),(1017,15053020595190753755202),(1018,2271867584580155762065474714730502),(1019,8376927346756989315111820814901273),(1023,13134626775416653520932),(1025,3514709),(1027,3383639),(1030,1867876),(1035,1753174),(1043,3449189),(1044,309517654655852345188011106340),(1047,3383655),(1053,299614134304675812642107269161),(1054,302086991293772139993663709220),(1057,8412471988114417819676),(1058,13540261456164526620678),(1061,1148520721598988442),(1062,7221379652282700511306904238661652),(1063,2548021),(1064,344405636971373773422027418146974245036166),(1065,117657945710681),(1066,1148547663124029610),(1070,693275741144415467583658205204),(1073,1130524467246309524),(1075,415961757322706005379592093700),(1077,16712130686),(1079,1135006073687121981),(1080,1108007568553951382),(1081,139104396091436),(1084,12544222867120810532893),(1085,8301940138067320078360),(1086,279805582444985181619504750612),(1093,837765198806908986),(1102,1736788),(1108,255046176864330879080394727460),(1119,1139548160852926637),(1123,86321931657300),(1125,1245208),(1127,19607898000342084483055836563415179286),(1129,810740296265965593),(1130,25994783057009696403808272),(1131,15033409601),(1135,9187451444438664528022),(1142,991329),(1144,1277980),(1160,1376296),(1175,1409068),(1189,1474612),(1200,1139527815324213374),(1204,1490998),(1217,1523770),(1219,8191327264457341984921),(1228,64),(1230,16912228417),(1231,129660541032845124865015828),(1233,92367097438265),(1236,6346382558636177530924),(1241,1638472),(1242,837764099160416317),(1243,1785000614852978297614542898905108),(1245,105015843979419),(1249,1835104),(1253,90673421260580225223573545),(1255,1966192),(1257,2031736),(1260,2080894),(1272,954858789118541908),(1285,9408924972109150945425),(1299,7379400247656378327068),(1307,8486403079599613861916),(1315,136351656763449),(1317,1013405584475791494),(1320,138554572218433),(1321,3449141),(1322,1139548160517742805),(1323,2150158270771006118228631549427716),(1325,16980517093),(1326,3416405),(1327,77076068507949713904205980),(1328,103063324478132885389705248),(1329,11363464596172743024660),(1330,140202632503382),(1331,3481957),(1332,1032469801304868081667202785300),(1333,304565894498710806495960145956),(1335,16711606453),(1336,250093207523047756379608817689),(1337,3383607),(1338,215421214094099937019488895001),(1339,2089249140121793214143371439054880),(1340,136905707921577),(1341,619037123143232545580559614108),(1342,117110270763161),(1343,8892344075504718184593),(1345,1121531561441140889),(1346,1121531561441157273),(1347,132506990542897),(1348,6490967831601767584521470937071648),(1351,13134568225872584286281),(1352,11363649245956488470569),(1353,17114800312),(1354,16175112365),(1357,93089501971846011145265193),(1359,15237560108916392214578),(1360,2793781),(1361,2793753),(1362,72846599242925462586622112),(1364,1126035161471426738),(1365,139102516633757),(1366,9076798002144061595798),(1367,1139545959749345461),(1368,1121531561575375001),(1369,136901815623861),(1372,136903627808894),(1374,16711999672),(1376,140195182403647),(1381,1026915284315185189),(1382,16711999704),(1383,136905708282069),(1385,14456835218631758321070157114678362132),(1386,2150158270771006118235229424582662),(1387,93997229354213564211183636),(1393,136903694672053),(1394,977365239832690760),(1395,140204444131497),(1399,16980418733),(1400,36573843380488864300204052),(1402,10801235113813172382872801666050269204),(1403,693273021504043192437245681669),(1405,1135007168165584950),(1406,114852565098906732856778781),(1407,1135030263614021686),(1408,12544177830023884120084),(1409,534854176681272382350674804872),(1410,125730683595907182415446048),(1411,1139548160852983981),(1412,1876102),(1413,3416421),(1415,101166412267655),(1417,344407297512208531189272700568257859854377),(1418,2109620692288901001425447855497252),(1420,13134626772667739963428),(1422,999920077515260000),(1423,792301272401087145672706490400),(1424,140204713017564),(1425,1148557009375428781),(1426,1148557009375518910),(1427,8892344063958369640584),(1430,139104999809221),(1432,101167217918013),(1434,139104999022685),(1435,1139543211641249949),(1437,96768364961801),(1438,17114800344),(1439,9408812373323179147414),(1441,1139543209493881005),(1443,107598862557726223549145156),(1444,2080992),(1445,131956428709953),(1447,1139548159779242141),(1449,8302025743848334500000),(1450,88521223381088),(1451,140204712886460),(1453,139102986395805),(1455,15033376833),(1457,17282053251296826103403107055718154262),(1458,1148555359034204350),(1459,1148522920890466438),(1464,16711606441),(1466,13171245515396144840740),(1471,99135754527523827993837585),(1474,11363487115820214427684),(1475,130857387614409),(1476,1085464828318040198),(1477,990912329042010308),(1478,1148557009375551696),(1479,16980467941),(1480,1139531116543770772),(1481,93090424327065744601022489),(1482,732891636823294734149783724068),(1484,93695551328666912121307177),(1485,9187446923244502040729),(1486,136904701567129),(1487,113643491687322366918598712),(1488,15200662108922136043576),(1489,102761941677051505598177305),(1491,136904298651801),(1492,93694961032856553415655449),(1494,136905708282057),(1497,75264708924879477685928089),(1498,102762421346446116274118676),(1500,16711868617),(1502,136905708085401),(1503,102762421346442267177754644),(1504,102762421346442267177951261),(1505,93091014622876103306747924),(1506,84628386424216047893815318),(1507,107598567396306945705582628),(1511,136905708183705),(1514,3800421132487614603289),(1516,12544200349672429477908),(1520,1582191373794443236556237485244420),(1521,93091900048576693099929636),(1522,12544339963460102823956),(1526,107598862521694126921556004),(1528,93090424327065744601137177),(1529,1135044010395533398),(1530,93696104703966975753502742),(1531,11363487115820214427668),(1532,10367340416192292995092),(1533,1785000614852978297614542898888712),(1536,1148555359906701527),(1540,1866199586675567109017255218135060),(1542,1139548160517742797),(1543,8412616112100734443564),(1546,140203907670214),(1550,6653214726911094197125756091703304),(1553,103367511405016791560798230),(1554,1139548159443689653),(1556,16711950551),(1557,118761216090247),(1558,117659958976631),(1563,139103590375597),(1564,1866199586675567109017255218135069),(1565,1148550411634475184),(1566,841875700164511301571317506068),(1568,841872072944078327417131409428),(1570,8523395679932774949014),(1572,132506990280815),(1573,1148550411970207920),(1575,1148550411634393254),(1580,1080993666095251556),(1581,113643491687314119574618153),(1582,7221300422609028972433430093930532),(1583,27808540860932401333182483),(1584,693275741660924309344107044884),(1585,136904701649111),(1586,9408960997608910413984),(1587,9187518997882446725288),(1588,217903139613411998060121235461),(1594,137455463710854),(1595,107598235323386772274618404),(1597,386607625975242043657965721357663156207634),(1598,135255433986087),(1600,15200531496286605164612),(1601,12544222866021097381913),(1603,1008892082800304153),(1606,16711606324),(1609,1139548159980765381),(1611,2190757759251544668352068463411268),(1612,2109620692289638907222691686940680),(1613,13134568225872584024105),(1614,11437427216151650689062),(1619,139104127131760),(1623,1139548159443640477),(1624,140202431144114),(1625,12544222869320035377172),(1626,122609909039255),(1629,65305546110558776927524043133746167844),(1631,31058024950335131328817159705780938463465598664708),(1632,11363577191111498047513),(1633,12544213862120780636180),(1637,12544740816812287483957),(1639,16845856894),(1647,84628054292737532555853841),(1648,13134568226422339739683),(1649,1148555360443678783),(1650,1139534413400612990),(1652,139104126631980),(1654,139104127590512),(1655,1139531116745236628),(1657,139104126632036),(1658,1139548160853319900),(1661,732891939054749633958316810245),(1663,9408852908468738793632),(1664,11437801045707047976967),(1665,250091696476507745731731668997),(1666,26598766346961997491544072),(1667,93695551328668561455898665),(1668,102762421292397422382063641),(1671,1148553161084854494),(1672,4381456082568430915963916080717860),(1673,13134563722822712401961),(1676,16175112236),(1677,17114734823),(1678,292180447927029763675871453191),(1679,140204444491977),(1680,84627943648315082530856985),(1683,59488125444868289422899942028556886086),(1684,77078097811945552831226054),(1685,1764762774112797123438590556241924),(1686,9408852907919050186912),(1688,257522661221276436268543426585),(1689,2231322579062277784232364159156265),(1691,41875306563652931907501831397092597785),(1692,7261870194180952373618037546737705),(1693,794783197588411859880563351577),(1699,136343804387353),(1703,1139543212245614718),(1704,990910679572963476),(1705,626473226154834541713504747720),(1706,1139548159779446972),(1710,1148557009912217778),(1711,19608019702233996458672799008914849812),(1712,1121531562246709432),(1715,2535519103596072255525511036608534),(1716,12148170806),(1717,1080995318115123391),(1720,292182262422707962826025648148),(1721,212949262803023434589264822288),(1722,136905708183753),(1724,136905707937961),(1725,886400735498763035597200875593),(1726,136905707823257),(1729,96721112518173455911616544),(1730,8412724156710349512773),(1732,99136972084698533870510150),(1733,12544330956260780974100),(1734,19608344260406572436250161416688418884),(1735,103367511432038939215175750),(1736,136904634474695),(1737,2231322579063310946032723608133657),(1738,98960409042985),(1740,7969822186295729070103),(1741,1121531561642483865),(1744,732894659137843769623208861734),(1745,108207679151342560171802694),(1746,136904701305001),(1747,28134776337527139082765767498737989666581273165828),(1749,136903493345433),(1750,15973802119),(1751,846786653983304383377290371094),(1752,1139548157296091248),(1753,140204444418232),(1754,13245176624473392693316),(1755,136903627448473),(1756,1148554809278111897),(1758,9408960997608574730390),(1762,136904701427878),(1765,9187446939738518765720),(1768,14462814860124271362078),(1769,140204444491989),(1770,14020088505352952971324),(1771,13171520269061697765432),(1772,17114816570),(1773,1148555360108077215),(1774,36573843362459620370456612),(1775,107598382910851808959569961),(1776,76473450488725851323400348),(1780,98964435640381),(1783,299612924972964776347271864349),(1784,619044377214654560521313239220),(1785,15503646889),(1786,1933412),(1788,1603340847951945795),(1789,138542827675701),(1791,138554572021825),(1792,9187519003929760678056),(1793,102763306745121806009704468),(1795,9187586534283328946328),(1797,1148553160010981566),(1798,693273021061321341265286209541),(1799,139103321940125),(1800,1924881752448672614255098183005977527084704378400391954438),(1802,100059920670745),(1804,1008923978503487577),(1805,1008923970248548377),(1807,12080062489),(1808,1139540462795399294),(1811,990910679573217414),(1812,963864885841281073),(1813,17114800185),(1814,16711614590),(1815,16711876734),(1816,8744815141316914987162),(1817,139104999669853),(1821,1008928926708973759),(1822,240186664894157130813128720413),(1824,9408947485150357741623),(1830,1139543212648267964),(1834,139104999809212),(1835,140204712763580),(1836,136904701288617),(1837,136903761911961),(1838,1080989268317118505),(1839,93694961032856553415680025),(1840,8855446054062535483441),(1841,8855247895676850700337),(1842,1108016364579774630),(1844,2089338271804474187572223968354340),(1846,7379517340147044098102),(1847,15237289858851003482134),(1852,11363487116369903132708),(1853,136904298897534),(1854,34155954888291758536826925),(1855,267426182052009765736313929769),(1857,8117414157133011845148),(1860,139100905971740),(1861,11437445230550093045801),(1862,732891939054745133107468615688),(1863,93695551328666912121233430),(1864,1582191373190164848235603831078916),(1865,1582206226354241226135316910358532),(1866,1139540463197839517),(1867,117108257234972),(1870,9408969986113917010078),(1871,846786653983331405525146026057),(1873,93696215524046854884311065),(1876,139103053717532),(1877,9335119972063175688236),(1878,8154280603887161753628),(1887,9298136362446528184406),(1896,9224480051020600803506),(1897,1008916273667153945),(1900,15033311297),(1901,1148557007495995549),(1905,626473226154857059711641600200),(1909,9408924968260658315360),(1910,1080990366620901488),(1918,1035937876733141093),(1919,126458199982199),(1923,1148557009711120606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c2013c0270009 0x34e0cf802708a6 0x9a406bcd1b055d 0x2b9c4888cf319d2) (w 0x18cc4e989690daa 0x3b6467640db8686 0x67c3f783430daa 0x181449e40dd901a)) (q (w 0x248465381670066 0x3960018ed91442 0x12343798b871c75 0x184413485df1462) (w 0x248465389e7127a 0x39476c857512f2 0x274c43580dd059e 0x32bc36a8e550a3a))) (q (q (w 0x67c3f780db0686 0xdb206dc003004e 0x1a043fb40dd8292 0x36e06980da81cb) (w 0x120c57187751445 0x17e4379866b0a9a 0x14741b58ed1074e 0x32bc36a8e550a7a)) (q (w 0x1a441a1819f0fde 0x9c06980db04d6 0x34e47880d316be 0x189c31e8a4b0ac9) (w 0x48e204841c81b7 0x48a069c0d31295 0x16478385650c7a 0x1a3c5b2854519fe)))) (q (q (q (w 0x150c5528f068247 0x383c18e85f91be2 0x285a0bcc5291642 0x9744b1418f865e) (w 0x8c41b641cf84b6 0x151409181491e0e 0x3c1a091c68f16ca 0x150c705836d0c4e)) (q (w 0x17e40bc8df102d6 0x14a45908e0f063a 0x25e43728a1482d7 0x25a4372881682f3) (w 0x383c590812303db 0xdb20f9c7ef0a52 0x13f431386f70222 0x37c42e884510a92))) (q (q (w 0x2d6c590831d0bf2 0x7cc0a241118d1e 0x67c013800311e2 0x48c0bc41f381a6) (w 0x14a4707816b1642 0x1db417f422b84e6 0x38443a6817b07fa 0x3834036823517c2)) (q (w 0x59c18f8cb306fe 0xafc05c80b50c2e 0x28844e689fb127a 0x4440da89e712f2) (w 0x8ac04d82731772 0x1b5c1a2800310d6 0x1d943dd819f0fde 0x294c3e487ad1006))))) (q (q (q (q (w 0x33043d28a731a02 0x73c03d81f31306 0x446069802716b6 0x8d470885070e3d) (w 0x24d450880b9016a 0x12205ac00312e2 0x31a44948975072a 0x110c3728b010176)) (q (w 0x32cc1bf806d016a 0x270c0b3831f178a 0x5e41b08ccb1a9e 0x1f2468081111c36) (w 0x1eec40387651006 0x1e943d68a5314e6 0xd144c181cf1982 0x115406a86d716b6))) (q (q (w 0x21ac115809b00f6 0x67c3f780d303e6 0x2ed2024c003004e 0x4843d689b31006) (w 0x270c36a896919e6 0x2d627f809b067a 0xdb421e82250c85 0x343c37a854b00b2)) (q (w 0x2d46f886230bf2 0x9cc5dc851d0a5e 0xe3c6798c58816b 0x1eb44018461176a) (w 0x25e451089e70242 0x26c5dc81b5016a 0x67c3f7886b0456 0x1240f684ff0006)))) (q (q (q (w 0x7cc06980270006 0x65c5e3404991e2 0x13242fe8df0816b 0x277c05a8a108223) (w 0x39b44ba41ed926a 0x26c0f686e51602 0xdb40a4856483db 0x3c1c02c8231083a)) (q (w 0x132408885431c16 0x63c4358d1f03da 0x1eac4018a670e2a 0x179c0918bf10f5a) (w 0x383c1a28b21039e 0x1fbc0018ce50a52 0x4463198273033e 0x283a091c71513a5))) (q (q (w 0x44476c41498dca 0x34c013804911e2 0x9cc66080a88093 0x14a46768b208153) (w 0x36c53283f68223 0x14a459085df063a 0x36c457885081b7 0xda478385df0222)) (q (w 0x1fbc23a8b650a8a 0x14a45908ce50d22 0xe2c2d7833e81b7 0x127c4e98cf30d3a) (w 0x4462948b21102e 0x31635a86b70189 0xbf42ed84e90425 0x63e0628a9f05f6)))))) (q (q (q (q (q (w 0x362c22181ed87fa 0x28e450a825d0966 0x4444e689fb1326 0x26c03d86c901b6) (w 0x36e3dd8e0f0aa2 0x2d94632802302e1 0x63a088c529054e 0xa341fe817186c2)) (q (w 0x2b2c221849f02b6 0x1b245b88d4f102e 0xd142a8809b00f6 0x14a459085e719ca) (w 0x260c12e88070f76 0x63e3f781111c1e 0x110c24f81ed02b5 0x63c4e689fb142a))) (q (q (w 0x36c4c1825d0222 0x1eec4018a6710b6 0x1e943d687ab0f46 0x1fbc36480030152) (w 0x124069809b00f6 0x9c0cf8e0f0aa2 0x42c2898c088153 0x7943a6876d1022)) (q (w 0x97406282fb05fa 0x5740b181b5018b 0x26f449a8e2906fe 0x1b24001889f13e6) (w 0x1eec2a8809b004e 0x1f243d688030f4a 0x36e0698cc114a6 0x56c1fe8ccb02e1)))) (q (q (q (w 0x44406d8443093e 0x201c401871513a6 0x9743d287ad0f76 0xd1405489831982) (w 0x115406a8ce51c1e 0x9c3f786c90006 0x34c04d807b033e 0x2a647885510092)) (q (w 0x31e3488363018d 0x246a06dc0a90289 0x42e50e89e10e3a 0x1cec48e8d091225) (w 0xbf43298ba3181e 0x59c5e28cb30eae 0x353c5dc8b710216 0xa4404d8003033e))) (q (q (w 0x1e943dd825d08ea 0x33043d688030eca 0x1cec5b889208223 0x44449e8a2102ce) (w 0x3b4a088c09b0006 0x4444c141459772 0x1fbc36b8b5b068a 0x14f2088c145033e)) (q (w 0x1a4419e836304de 0x1d5c5e289c282e3 0x30245f2844505fa 0x11d40a2811109fe) (w 0x974148809b0006 0x200c3b287a50f76 0x312088ccc10f5a 0x246c66f873b02ba))))) (q (q (q (q (w 0x1eec04d8003126e 0x200c66587650f4a 0x35422a8cc10f5a 0x24d439d8918818b) (w 0x8d411b8906831f 0x2dc05d83fd1c22 0xdfc036818f0886 0x59c5e2831f1966)) (q (w 0x97404d8003018a 0x294c3e487650f76 0x201c03d83610e16 0x200c70d8ccb0f4a) (w 0x35422a8cc10f5a 0x26c1a28db08137 0x36c4c1811116e2 0x5c405480d30d92))) (q (q (w 0x9c0cf87ef0092 0x9e47880a91db2 0x9e0138e2b1a8e 0x196c24a80b3119d) (w 0x359a024c0030882 0x348204dc443017a 0x12054c37f0f52 0x181c60640c58e1a)) (q (w 0x13f418186d681a7 0xd9c068851708a2 0x15146878b6508ea 0x3b42068c0d30d1e) (w 0xef424a866908a2 0x3741b683d502a6 0x343c0b080d301a2 0x15143478f070462)))) (q (q (q (w 0x1fbc4e780d196ca 0x28d206dc19f027e 0x1a740ce8593189e 0x39442f8297075e) (w 0x6243ae876514e6 0x2864528897d017a 0x1c3461684b30006 0x233c05e88168223)) (q (w 0x58625980270006 0x63e299865f102d 0x205c4a580bd0b3d 0x12cc0b0825b0cb6) (w 0x63c221881683db 0x63e34686251e0e 0x30b408881ed12d1 0x164c34e41ed804e))) (q (q (w 0x29cc072885f052e 0x2f40c4875d0eca 0x58413189911316 0x58625980270006) (w 0x5820f9c5f910a9 0x4442598095031e 0x25a4013815f185a 0x38cc6c5416183da)) (q (w 0x1d7c4c98a5d066e 0x2f4467818904c6 0x25e40bc8a1512b6 0x30b408887ef02c2) (w 0x67c4e984b301b6 0x48c01380950006 0xcdc719815a81b7 0x98c3af898314ba))))))) (q (q (q (q (q (q (w 0x2f434088cf0312 0x11442a28a7a8223 0x324c1f041618a2e 0x1a4437d8582831f) (w 0xd8c1b5816083db 0xaa4438416196ca 0x343c0b08ed10cd2 0x34c348854516ca)) (q (w 0x2e342ad86d282c3 0x34c2a183f70bf2 0x3f428b83f68427 0x1740ba82131a1e) (w 0x584069869103da 0xd1c27f8b2281fb 0x9bc4a582b11812 0x3b44221825904d6))) (q (q (w 0x63a0bac691102e 0x158453f84e300ea 0x5d428b82410a86 0xefc07e843b171a) (w 0x12cc04a845501aa 0x1fbc0b080d313a6 0x46c06d813f033e 0x83c0fa4075804e)) (q (w 0x1b54369855b0c86 0x150c0ba85f903e6 0x18941b483630de6 0x34c0b08075164a) (w 0x1a4401380950236 0x1fbc4e984b301b6 0x24f203ac19f027e 0x1d44e740db8682)))) (q (q (q (w 0x10e454340758246 0x586551818881fb 0x270a0bacc3d1a9d 0x351c4e9871700ea) (w 0x260c07f873480eb 0x18ac04d817c831f 0x1ec45cc41ed81aa 0x284c4ef82631a42)) (q (w 0x2e620f9c00312e2 0x1d7c5398a5d17b2 0x284c4ef8d210eba 0x84e04a800312e2) (w 0x201405e87370b2d 0x84c221815b1ace 0x1dc09d851103da 0xf2c15a8bad15ce))) (q (q (w 0x67c435809501aa 0x1c3c49241ed8aa2 0xd3403b42139242 0x1c3c4bc809b142a) (w 0x1d40f682cf01aa 0x2a44f5422b804e 0x8ac51d8d1f048e 0xc0f682cf0426)) (q (w 0x7b603a802702be 0x2fec53487b30415 0x277c509822b84b6 0x25c44f989bd12a6) (w 0x1c84007426f9dfe 0x1ddc12f8d711c1a 0x1bc60483b10e6e 0x25ac40280bb016e))))) (q (q (q (q (w 0x56c6b389671286 0x110c203809b064a 0x57c001851104de 0x257a007ceff012a) (w 0x56e4be8bf30dca 0xf2c15a8077001e 0x7b468f80270006 0xe5a007c0d500ea)) (q (w 0x56c03a8d1f0516 0x1d400181ed001e 0x3540f9817c801f 0x98c05e88ce82b7) (w 0x56c4b4817d8006 0x115406a82211306 0x3bfc4358bad0aa2 0xf2c0cf87ef01a2))) (q (q (w 0x284c11384e682b7 0x27cc4de895313be 0x7b677f809512e2 0x1b944a683e912ad) (w 0x25d20f9c003017a 0x7cc4a1896b07f6 0x296c0af800303da 0xf2c5d680d102b6)) (q (w 0x1fbc03a886b004e 0x1d20adc19f001e 0x6f2113c19f0542 0x16dc0d382470066) (w 0x28544ef8a131232 0x35ac36a426f92e2 0x14cc19b8f070dee 0x2f40be8d5f1306)))) (q (q (q (w 0x1fbc435809502be 0x2a20bec443033e 0x242c4bc80a9848e 0x89c137817d12d6) (w 0x3bfc013815f0006 0x1d4007815b1852 0x4420bec0751a3e 0x67c3f780950006)) (q (w 0x396414f8e008223 0x249a0bec07502fa 0xdfc4ad8aef0486 0xc1fc86e503e6) (w 0x330c20c41f382be 0x29743b0862f09ee 0x1f1c3e488070f46 0x24a4121837f0f8a))) (q (q (w 0x25e443e897515de 0x7cc4b3894312d6 0x101c1928551033e 0x254001815f03da) (w 0x9c1de80771dfe 0x5f468f815b001e 0x185a0f6c0d500ea 0x139c3d28a7318fa)) (q (w 0xeec001897112a6 0x1d740ce8e6e83e7 0xc05e81890b4e 0xdfc1c78d3a84df) (w 0x2bbc49482430b12 0x8e404e428b8006 0x20143e587af06fe 0x25d41f480af0176)))))) (q (q (q (q (q (w 0x250c4b589790516 0x9bc4b3888712da 0x21ac04a815f0006 0x318c1dd81f3033e) (w 0x56c0be8d1f03da 0x67c4358027001e 0x2a8c057400f80ea 0x279c51589211a42)) (q (w 0xc054409d812a 0x29bc03a40a982be 0x7543af415b801e 0x254c4ef89191a42) (w 0xad45d682a70d7a 0x21ac013845516e2 0x56c0078075033e 0x7565b8807482fb))) (q (q (w 0x2a450a41ed801e 0xef415389df1232 0x7b468f8075004e 0x5f603a800f02fa) (w 0x29a403788090131 0x110c48489250a22 0x7ce04a8e028133 0x7cc51a84871839)) (q (w 0x1dec3e4837f0476 0x1d7c3b1876114ba 0x57c0018d210066 0x1ebc04542398c66) (w 0x359c0f980b3100a 0x26411c894d13d6 0x2dc42218027012a 0x1d423a83bf0cba)))) (q (q (q (w 0x5f40ad800f14b6 0x67c03a886b175a 0x3484045894c8473 0x1cdc10a867d0132) (w 0x7cc05988050f5e 0x9c04a815f1ace 0x2dc40be844302b6 0x1d44358bad001e)) (q (w 0x11e44af408b833e 0x1154045892513d6 0x2eb40078b7102b6 0x8e40cf807510d6) (w 0x242403c891c8117 0x3304057895680f3 0x34843af87a314ba 0x1ba03cc09500f2))) (q (q (w 0x278c4a687db166a 0x260c03c89e51226 0x8e404587ef018e 0x25422a8b71175a) (w 0x1d40cf886b004e 0x110c23a815b001e 0x29740f9408b82fa 0x2a46908a3b0ebe)) (q (w 0x279c38789ea8133 0x11c204cc2130132 0x2a44ad892104ba 0x3302109c09502be) (w 0x2534123821584a6 0x260c488821313ce 0x347c04c87ef018e 0x57c001819f08aa))))) (q (q (q (q (w 0x56c0078075004e 0x7b4045817d08ea 0x13140f58ebe8117 0xf2c59e85510d32) (w 0x3aaa0bec0750116 0x16144a989190e76 0xc2ba8acd098a 0x7ac61486bc83d7)) (q (w 0x2540af845502fa 0x3c6d2815b004e 0x5f603a808b053e 0xa941518e0b1da1) (w 0x2e3c55e84c90b4e 0x64412e8af483d7 0x244c4f1894d048e 0x260c0f5809d00f2))) (q (q (w 0x2641dd87ef018e 0xa7c1e5817d08ea 0x3c0ad808b1b4a 0x2540af800308aa) (w 0x1d40cf886b004e 0x2fea007c075036a 0x287c12d87b30416 0xd7453489c113ea)) (q (w 0x57c00185110e22 0x25f203cc07b012a 0x2782045c00f0146 0x23c045871100f2) (w 0x1e60078ed3004e 0x125464180b302c1 0x1262a484510092 0x14c43008b2d0b19)))) (q (q (q (w 0x80c12540999a9e 0x2a3c10e80b9005e 0xdfc0c480e90252 0x1f2c39b877714ce) (w 0x1fec4028801105e 0x255c2b58bbf0b62 0x19fc28580490132 0x25344ac894312aa)) (q (w 0xc22a8883129e 0x9c04a815f0236 0x3c769863310d6 0x1e43f781c1077a) (w 0x67c03a8bb915ce 0x12543af80648093 0x13fc2a4845114d2 0x46c22a8d4f0132))) (q (q (w 0x3b4c4358027012a 0x1fbc03a800f1772 0xc2c4b94065833e 0x27603d89c113ea) (w 0xe145f0824f13ed 0x30240d581ad1006 0x48412d86170f5a 0x2542858a690f66)) (q (w 0x87400488048147 0x15ac5df85b10013 0xbc051896d12ea 0xdfc0c480e91c1a) (w 0x29a43e388310ebe 0x57c001809d0a16 0x482051c07b012a 0x287c4bb8bbf1542)))))))) (q (q (q (q (q (q (q (w 0x28e04a80a31452 0x1ecc1bf806d02d1 0x29a45fd8d030f8e 0x278c285815b84b6) (w 0x26c44ed89e512d6 0x1ec03280a313c2 0xc57380790092 0x11d4013809502be)) (q (w 0x2ee41de800f1da6 0x2974620404980ea 0x348411d875f126e 0x72448d851104ca) (w 0x27d44518a2512e6 0x34e2032c0951382 0x29cc41782331892 0x16fc0d3875d037a))) (q (q (w 0x24941af885d0066 0x2540af80030e22 0x9c0328afb004e 0x1245dc800f1da6) (w 0x1c4451a406580ea 0x1c444f54079943e 0x201423040a393c2 0x246c28883950592)) (q (w 0x228c5128973143a 0x58604a89c113ea 0x5843888d371249 0x9c03c80a300ca) (w 0x3c03a8bb91da6 0x36448d40658092 0x6f2051c973143a 0xcc2df81a70476)))) (q (q (q (w 0xdfa06cc91d1272 0x20043e58a670402 0x3bf41ca8907100a 0xc2b58a71177e) (w 0x25d20b0c09502be 0xc051816101b2 0x3660cf87ef02be 0x247c5148a71143d)) (q (w 0x9a449840d981b2 0x27944b589e31226 0x1fbc52d88bf01b2 0x9c001819f00ca) (w 0x12403a8bb9001e 0x21ac06a80491c0e 0x1a7a024c075033e 0x21ac22a80d509c2))) (q (q (w 0x1d40078049033e 0x289404d8a0e80cb 0x1ec474740d99c36 0x286449280bd18c2) (w 0x25400180d90e22 0x1f2c54440d995fe 0x5d42c6880507b6 0x36403c41618c02)) (q (w 0x24d41348a1080f3 0x1a64001811106ae 0x3660cf87ef117e 0x8ec0baca611905) (w 0x25c448589290886 0x57c00180a301b2 0x2b9c0078e1b004e 0x1d40cf87ef117e))))) (q (q (q (q (w 0x284c08889768147 0x1a7c03c81610146 0x57c0018ae700ca 0x67c4358027012a) (w 0x3c0248e1b00ea 0xd7404d837480cb 0x22c04740799c36 0x5244aa408b801e)) (q (w 0x4a40038cbe811f 0x200c0d581ad00da 0xa6405c837f0e66 0x1f1c3d987ad17f6) (w 0x29a4090825b057e 0x347404a89f312a6 0x318204dc00302be 0x23c04d80a38c5a))) (q (q (w 0x26e70d80950006 0x73c1bf80fd16cd 0x25cc5348e3d0f8e 0x26c44489711286) (w 0x180404c84ff09ea 0x46c00185751a9e 0x1fbc70d809502be 0xf0401380790116)) (q (w 0x67c435869f09c2 0x354007845500ea 0x26f40ad895280f3 0x2540af800313e6) (w 0x23c285809b0146 0x26e70d80950006 0x3a4036819b0071 0x1ebc39b837f1726)))) (q (q (q (w 0x97c13088050f96 0x25cc4ba8e3d10f2 0x259c44389711286 0x57c00180790136) (w 0x70470d8027012a 0x21ac34f84e10782 0x3c22a8075033e 0xc94509403981aa)) (q (w 0x28e1788a9280f3 0x3bfc03280790072 0x1d400180d50092 0x12613c81b68073) (w 0x278448d80a91441 0x8ec06d86d480cb 0x69c53881bd19e6 0x279c49080330b7e))) (q (q (w 0x1fbc032871912f2 0x9c0af80030092 0x89c01c800f033e 0x2a45dc80748153) (w 0x28c438c8a1e8153 0xe400780a901b3 0x255404e89e08153 0x27ec776822a813b)) (q (w 0x1c644ad8979139a 0x142c04a815f0006 0x36c38c89e681b7 0x57c0018bb9013a) (w 0x3c03a8027012a 0x3640a280a90072 0x27601c800f00ea 0x25cc50781111449)))))) (q (q (q (q (q (w 0x44450a40a99c36 0x2a46ff871912f2 0x27470d80a984f2 0x366013800f0072) (w 0xbda047c08f12e5 0x1e404780db0136 0x27470d8eff01b2 0x3c01380030072)) (q (w 0x1e600789c28073 0x21ac1b886b91339 0x1e401c819f00ea 0x2bbc11d893c8137) (w 0x1d8451587c906fe 0xc490885d14e2 0x26cc38c809502be 0x26c1138bb90092))) (q (q (w 0x3c03a802700f2 0xf345778d8480f3 0x90c31c83b7126e 0x185c1bf82190c6e) (w 0x29cc3f187c9005e 0x1eb45298bfb0172 0x48412d82bf0f4a 0x25544b989e11442)) (q (w 0x163c04a815f0006 0x1cac2a085568137 0x185c23082190792 0x200c017844506fe) (w 0x2e43e387b3103a 0x29a43d68bfb1812 0x279c090825b057e 0x256c4bc88ad13f6)))) (q (q (q (w 0x2540af8003033e 0xdc404d87190a16 0x22c3f781b51772 0x9c23a8079079e) (w 0x3c0cf807510d6 0x39450740798072 0x39450c409b92e6 0x13c4612409d92fa)) (q (w 0x1bcc112854d06da 0x2743f78b251bb6 0xdfc3e2809b0e22 0xebc1ec8c3b0466) (w 0x2b3431284e1182a 0x57c001845501aa 0x67c03a886b004e 0x3c03c8e1b0072))) (q (q (w 0x1e470d80270152 0x2d9c6f0409b801e 0x13c450586410dae 0x1bcc178854d1712) (w 0x2c946ed84e11b5a 0x2765668625157a 0x27438c817912b5 0xf3c045808f0fde)) (q (w 0x35401c80790136 0x9c08d800308aa 0x3c0cf807510d6 0x1e603a8a6f0073) (w 0x42c69080710ebd 0x1c64aa89e11236 0x29a4045c75f10b9 0x2544af89eb124a))))) (q (q (q (q (w 0x3bf4004408f8a16 0x296c48e856b177e 0x2454484891f00f6 0x11d404a815f1a42) (w 0x1d7c418850b1772 0x1eb439981b88013 0x72c11b8b9311aa 0x244a6891313b6)) (q (w 0x1d7c0c480e900da 0x2ee423a809502be 0x1d0c61b818e8013 0x8dc0268957124e) (w 0x3420083950476 0x253c4a6890900d6 0x29a409484611106 0x57c004877114ba))) (q (q (w 0x262858bb9012a 0x1d844a68d211211 0xdfc3e387c914d2 0x142c388808f0012) (w 0x2ee4769807900e2 0x2540af800316e2 0xa440078075004e 0x21ac6bc40098072)) (q (w 0x1360ea8038801b 0x134032cbb900c9 0x240078075004e 0x29a438c895a809b) (w 0x67c006406b8f8e 0x248404589e6801b 0xdfc731871914d2 0x2540af800300d6)))) (q (q (q (w 0x1ae5dc850b095a 0x2403c804d001a 0x2601c8075004e 0x1d3c03c806b00c9) (w 0x21ac01380091be6 0xe4007819f00ea 0x7cc55183908013 0x13fc037400d82be)) (q (w 0x182406386d31306 0x2c12026c4550fde 0x2894288800d14d2 0x110c39d8937009a) (w 0x255450f8a0f1236 0xc0cf89c113ea 0x386c013809502be 0xe40048a6f16e2))) (q (q (w 0xe2006c075001e 0x3a42032c075191a 0x38f405d8af7046e 0x1c2c50c892513aa) (w 0x62403d880906c2 0xdfc3af80e900da 0x2542858a690f8e 0x35ca035c00302be)) (q (w 0x2464399823701fe 0x1bc66084430f5a 0x1ac3f780c71306 0xd840c480e900da) (w 0x1f1c404875f06fe 0x19403d8a6918be 0xc0cf850b0e22 0xa44013809502be))))))) (q (q (q (q (q (q (w 0xe40048b711c36 0x19622a8075001e 0x14446ed806f1bb1 0x13461d8a25049a) (w 0x3054566893707b2 0x1c400684430e76 0x22944aa8a0f1236 0x67c5b88a6f00ca)) (q (w 0x9c04a815f0006 0x2470d803900ea 0x398410a400d801e 0x2852026c00312aa) (w 0x19612e87191c7a 0x254c731844302e9 0x31c4c1804d00ca 0x1e40db87ef16e2))) (q (q (w 0xe4004800d04f2 0x57c0018455001e 0x38ac0cf8075004e 0x1c54457400380ea) (w 0xc30c40098df6 0x3657389d28007 0xabc40b814d1221 0xad44b483cb00ee)) (q (w 0x1f2007c0d5019e 0x1b144e9800f06c6 0xcac19483151306 0x1544001819f01aa) (w 0x28fc537813a801f 0x1446b800d001e 0x3e6f48002801b 0x2cc2006c005001a)))) (q (q (q (w 0x30a4024402785d6 0x13663382ae8073 0x244440b89b317aa 0xc136802712d2) (w 0x260c4e98d1f0072 0x9e0068003062a 0x2acc013800d0091 0x14001830d13a6)) (q (w 0x9e59d80e6801b 0xa007c00d001d 0x34007895f1bf6 0x3e05e879a801b) (w 0x274c4358a791295 0x32c42984039833e 0x19618989828093 0x1ae4978719194d))) (q (q (w 0xc18683210daa 0x7bc4e1819f0fde 0xe600680390006 0x9b4768812d04cd) (w 0x147436a8e5710d6 0x1fbc001830d0dae 0x252c00689d3033e 0xc4403589c280df)) (q (w 0x2d3c36a806f1306 0x67c3f78003061a 0x5c4051406f801a 0x1bc139830f1306) (w 0x1fbc001803901aa 0x1be00689d3033e 0x1b5c72b8c290091 0x884006404984da))))) (q (q (q (q (w 0x2cf2038c0d508aa 0x354024807109c2 0x1fbc4e9806f08aa 0xc186819f001a) (w 0x14c42798aae8093 0x21ac22a80491a3e 0xc344e986d71cae 0x67c00687ef0006)) (q (w 0xd8c051404980de 0x1241a8853109ea 0x21ac01c845501aa 0xc344e986d71cae) (w 0x67c00687ef0006 0x194001400d80de 0x314006c00d00de 0xc346728b5e8073))) (q (q (w 0x67c01c800d0006 0x33a419382888093 0xc18686d50e2a 0xe40cf87ef001a) (w 0x23ec193893680cb 0x1be00680030e2e 0xc340378b071695 0x67c3f7800d0006)) (q (w 0x12603280390092 0x196193832111cd 0x19603289a9124d 0x1fbc186827b0da9) (w 0x67c01c80030092 0xe30c800d0e2a 0x364a88dd312a9 0x280401cc07f14c5)))) (q (q (q (w 0x1be001889c8093 0x25ca038c6dd1cf6 0x24da03ac96f1cf6 0x101203cc9331cf6) (w 0x18546c9407d866a 0xd2472086f50a66 0x1b744358d6080ff 0x23e2098a3e8117)) (q (w 0x195c0ee8da30de5 0x11f401282330a66 0x39c0178726812b 0x203c3d7873703c6) (w 0xd54720853308fe 0x26e05e807b06a6 0x39c1bf809508fd 0x1d743e2877f0fca))) (q (q (w 0x397c07287b50f6e 0x2b4c04480970136 0x2f412d807b0762 0x12fc50783bb1dd6) (w 0x35d471789e1092e 0x27d4451870f1442 0x28944aa8a031382 0x21bc03c807500e2)) (q (w 0x1b74435800300fa 0x39ec48d40958d8a 0xc04a809b922e 0xbea04ac6dd011e) (w 0x2763de8be303f6 0x272051ce7b1419 0x29d472f87b30f46 0x255471784bf141e)))))) (q (q (q (q (q (w 0x289450186af15ce 0x1d41a5826300e2 0x26c36e800300f2 0x23c04a898304aa) (w 0x14fa038c6dd0006 0x11f423f808f89d6 0x2f8c0ca8da6812b 0x27625d8d288137)) (q (w 0x26e5f181850135 0x1fa423e8815011d 0x25c3d187e503c6 0x1d4c3d987b70112) (w 0x281c05e8e5f0762 0xf2c4ee8a01092e 0x21ac68f8c290d3e 0x26e444d807b0dba))) (q (q (w 0xc047ca090006 0x1c3c00686dd1cf6 0x252054c00300fa 0x205460a8a1f0762) (w 0x25c3d187e503c6 0x1d4c3d987b70112 0x283c1dd80bd1cbe 0x38bc4f08497097e)) (q (w 0x27044518a211aea 0x3403d80a91406 0x21ac0ae83770e1e 0x226001807d0dba) (w 0x2244998dd3126d 0x1d4001807d10de 0x289203ec0030dba 0x1f4044ca0d1cf6)))) (q (q (q (w 0x23a03ec6dd0006 0xd2c00189510e1e 0x28c36e8ae71cf6 0xc03c86dd0006) (w 0x79417d408f8dba 0x1ecc3d187bd0136 0x38bc25f8a0f1cbe 0x24dc3578ae712aa)) (q (w 0x280c4e089f51146 0xd2c131808f144a 0x95403a86dd0006 0x1b74001807d1306) (w 0x246a03ec16302ba 0x21ac03e8917159e 0x1b74001807113a6 0x1f636e8ab880e3))) (q (q (w 0x189423f83b11469 0x390437a89eb0a66 0xd2436e886b1aea 0x1c201ec34b007a) (w 0x1ae467a4071933a 0x2560cb8e78811f 0x25e657852d1139 0x17f46f882711551)) (q (w 0x1ae436e886b0da6 0xec43a8409b8a12 0x110405e8ba9094e 0x25344a98eff12b2) (w 0x347c3b38acd1aa6 0x28e35c80d509a2 0x12fc2268bb91aa5 0x31e1d58b908153))))) (q (q (q (q (w 0xc742fc80851be2 0x1d944ad80e31aea 0x2ea453a87b70486 0x2a44a980bd0946) (w 0x21ac051895502ce 0x98c1a586d30dba 0x25c2968aab0136 0x270a067c0030d72)) (q (w 0x1b7443586b902d6 0x39f45668a1281b3 0x283c5088a1509a2 0x11042538dae81b7) (w 0x2b346a989e31452 0x25450e84d11a3e 0x1ecc3db87a30fca 0x36406d80bd1cbe))) (q (q (w 0x1ae429680a900f6 0x284c31285a881b3 0x299c30b8535033a 0x2543d287ab14e6) (w 0xeec50889df032e 0x3c04280c681b7 0x17e42e78df101b6 0x1b744358d75063a)) (q (w 0x2a436985e71556 0x59c2a886b90a5a 0x28aa063c34b01b2 0x1ecc12187a3012a) (w 0x31c1b98e5f14ea 0x1ae405480d902ce 0x26c067834b0a5a 0x1bc2968aab1306)))) (q (q (q (w 0x1c435c89d3012e 0xa544a8409b8006 0x25ca063c30d0642 0x23c4bc8e7b0e32) (w 0x33e001896f0dba 0x376c1b6822d0b51 0x14d44bb8b250c4a 0x25e46ba896b0776)) (q (w 0x1eac53380750e32 0x25d40548197170a 0x1b4c4c185e7019e 0x25bc75689431556) (w 0x1b2408d80c70136 0x274c04b86dd10d6 0x25e00180710d72 0x1b4c73d806b126d))) (q (q (w 0x274c04b89330a5a 0x1b7400180710d72 0x39ec388891a80e3 0x1c406f89d2812f) (w 0x23dc73d88fa80e3 0x134461480488137 0x12fc5074049892e 0x2f402480a99406)) (q (w 0x298c3d6876501c6 0x3404d815f0126 0xc7178a79092e 0x2802024c6dd10d6) (w 0x1de36e8e7b00ee 0x1dc5018dcb141d 0x2eb45014077877a 0x1b7443580771aea))))))))) (q (q (q (q (q (q (q (q (w 0x2f40da80e280ef 0xf2c0548b3c818f 0xc06a80c700ee 0x298c3d6876502be) (w 0xca402440778126 0x22400186dd00ea 0x12636e800300f2 0x31e03889d30e22)) (q (w 0x2f4630854f0079 0x1ec0498a19001e 0x2cf44af8497097e 0x25f44828a3b15ce) (w 0x1240b380c7141a 0x3e4e980710006 0x22201ec6dd0135 0x1c6436e80030e1e))) (q (q (w 0x76a007c9d3001e 0xf0c0b480e30526 0x29cc4178765005e 0x1eb40088bfb162a) (w 0x3aa404740118f4a 0x14cc51b847e8093 0x397c1a48e41164a 0x2543d28a73100e)) (q (w 0x23e405e804911fa 0x239c24b84bf00f6 0x35d45738b3d00ca 0x23dc47288e91202) (w 0x12636e886b0006 0x1ae450480d11405 0x2cc108408980fa 0x13d427884950692)))) (q (q (q (w 0x1b74047809909e6 0x16c400840998d72 0x281404a81970ad6 0x24c5038d910132) (w 0xdc425a807b04b6 0x28244ee8951167a 0x21ac35c89ef1372 0x2ee4193815f0dba)) (q (w 0x1f400180890aa2 0x2f424b89b68023 0x2cf4044c25b0126 0x57c00189511402) (w 0x39ec03b8a208133 0x26436e8003001a 0x1804232808e801b 0x96c5fc8c6080ef))) (q (q (w 0x1dc4ad809b8126 0xaaa059cb3d102e 0x1cac30a8a130ade 0xa4c2468b2517c2) (w 0x27cc44f834906a6 0x284a05cc0b9137a 0x82c11985e71896 0x38c05c8af501b6)) (q (w 0x20bc3b28029005e 0x1e943d68bfb14e6 0x96c0498095032e 0x27cc4de89df00f6) (w 0xc9c0af89531422 0x252a05ccb3d092e 0x135405980b90136 0x2852059c327167a))))) (q (q (q (q (w 0x34059895b0136 0x4619380110132 0x25dc2b585b11af5 0x2662468b250c2a) (w 0xec429a85eb0b29 0x139407040b38b62 0x1bcc2a681e703fa 0x6c43128ddb02fe)) (q (w 0x1da43c380b312ee 0x15412f856f108e 0x8d4695872b0e92 0x2ec04c834906fe) (w 0x299c3e480e3016e 0xbc41787650e66 0x1eb43d58a530052 0x65c13f8d050f4a))) (q (q (w 0x1dc4b5897112ea 0x1ec0498497097e 0x250c59e8d750aa2 0x221c4b6897900ea) (w 0xc9c008896f12ce 0x1b7443586b90006 0x24d2008cae702be 0x1e459e84bf0136)) (q (w 0x19449389331252 0xc0248ae70022 0x3c4e986dd00e2 0x260c4da8a74801f) (w 0xc38c803c8023 0xa600789d300e2 0x1f438c8c291405 0x347c4ee403d8006)))) (q (q (q (w 0x24c01c84a71c32 0x28041938ae712a2 0xc06a893312de 0x283a024c03d02be) (w 0xe203ac7191cf6 0x125c26889550126 0x2cf438c807982be 0x25a401e86dd00ea)) (q (w 0xa40248ae700ca 0x3e03889d3001e 0x35d425f8acd0dc1 0x14cc720402990d6) (w 0x2f440380e508fe 0xc04b8916807b 0x12600786dd1246 0x196001807d122d))) (q (q (w 0x51c212811d0aad 0x11fc30a880f0c8a 0x219c11985371b26 0x1fc0d681ab06fe) (w 0x247477e856b1a62 0x2cf4268891b00ee 0x39c0488087005e 0x1d743e2881b01c6)) (q (w 0x305448f83b1007a 0x35d448983bb094e 0x21ac00189171242 0x248c35c815f0dba) (w 0x242c48c80bd0af6 0x15341d386f2805f 0x1b5c29e851b06ce 0x21ac19b826d1aaa)))))) (q (q (q (q (q (w 0x36ca03ac6b90dba 0x1d417889090112 0x246401782430022 0xc9c024892500ca) (w 0x242c471890702be 0x35400789171246 0x274c02880710006 0x1d74013400f9222)) (q (w 0xec42d8803d1a62 0x4625380bd0d02 0x1bc013c6dd0051 0x274a017c9d301aa) (w 0x13444e1403d967a 0x26cc008833e8093 0x9441dd8817101a 0x59c36e886b001e))) (q (q (w 0x12426a896913a6 0x1bc01e8a95005e 0x1246ff800f13a6 0x4603789d3007a) (w 0xc47d80790151 0x42017c4d104e6 0x4648889d300a2 0xf64e98ae71295)) (q (w 0x37c2028cca70941 0x3884320852b0c46 0x21ac30482511642 0xe2032c6b90dba) (w 0x57c038c0930946 0x25e44808a15001a 0xc64139807d00ca 0x1b74037896100a2)))) (q (q (q (w 0x3c4e9803d16e2 0x60c147400d8022 0x1ae417583411b66 0x295430680a2807b) (w 0xd2c38c89550a42 0xf435c894304c6 0x1bc143898316e2 0x205c191807080a3)) (q (w 0x321c4b48ea90bea 0x1ae419d8d550dae 0x37c2032c6dd12c2 0x18342ff8ee3089e) (w 0x13441728a551a3e 0x1c635c86dd10d6 0x1c644b9802f1679 0x1f4032831900e2))) (q (q (w 0x1bc01e86dd12c2 0x274c008800d00a2 0x24444e98b71001e 0x98c1a58ea2801b) (w 0xe0c1c2847c801f 0x106c422861e805f 0x1460c881d6807b 0xaba032c6c309f9)) (q (w 0xaca037c80d0b5e 0x9ac4e98c7505c2 0x1d6386888e80e3 0xd2c6834079916e) (w 0x1fe00e8b0e80fb 0x1ba043c01f01ed 0x12e43a24089982a 0x922048c5c705ae))))) (q (q (q (q (w 0x14842354097847e 0x26e35f86d68133 0x28e1f683f50c21 0x9da054c5431e0d) (w 0x2ce12e8197062e 0x11fa05bc68b1561 0x201c07284691582 0x15c401e40b9817a)) (q (w 0x31e2e4869c8177 0x38ba067c5451a1d 0x2d8a03bc6dd00ee 0xcc10b40d18762) (w 0xd3c083874a81b3 0x1cd409c8d2b0a76 0x187c2ca84170766 0x1f443e987cd0fae))) (q (q (w 0x68438d839f0f9e 0xffc1c0802d034a 0x1446898cfb03a2 0x39fc218857d0cda) (w 0x97403d856b0b66 0x20bc5298317032e 0x1eac53387310f4a 0x8ec06c80030166)) (q (w 0x8342008580805b 0x198476840d98be6 0x43206dccef08da 0x10d42b085431172) (w 0x44a06fc4cf0a42 0x17e406f80e187ee 0x133c3f78a5501a6 0x1c5452040df8a42)))) (q (q (q (w 0x38e51e89af1cf6 0x1f0c056816d0229 0x258407185431a5a 0x1b5c30883410676) (w 0xfb406f87ef14aa 0x133c22785c107ea 0xd0449740e38a42 0x273c091899881cb)) (q (w 0x276436b82851b66 0x37c29084cf0fde 0x177c00486f481cf 0x15a428f843701c2) (w 0x2634884cf025e 0x297c0a58cb50ded 0x3a63488009068e 0x2cb45a9842d03b1))) (q (q (w 0x1bd42a385df01c2 0x295429084cf0dee 0x256c3238a2a81ef 0x284c73e897081fb) (w 0x3fe5088953142a 0x41e1b6805f07e5 0x256c515819701f9 0x16d407f84a90e2a)) (q (w 0x3842fe81070a72 0x4bc2b1851f0a8e 0xb740748165068e 0xc3452a85e7099e) (w 0x7e43b385210dae 0x133c6d989d30982 0x17fc07040e99332 0x24fa07ec52105ca))))))) (q (q (q (q (q (q (w 0x3a467489990e2a 0x133c52a80fd1b66 0x2452f80f681d3 0x1b5c34c82f50d22) (w 0x133c52a80fd0a42 0x133c59e400981d2 0x264cc800913a6 0x177c37a86631c61)) (q (w 0x39f424888aa81d3 0x8445388851cca 0x222444788af1102 0x212c07486f116ce) (w 0x15a42b1843702a2 0x3de2ef85e10efa 0x223c45787151165 0x45c6d980e916ce))) (q (q (w 0x3dc0b680ef02e6 0x3b41f340e98bfa 0x3845968b53085a 0x24053834701d2) (w 0x133c52a86d701fa 0x38c07389d90a42 0x2662004c7ef01be 0xda424940a78e2a)) (q (w 0x273a071ca5f0566 0x17c33740a7814e 0x1c419b852106da 0x1bcc2a386f50dae) (w 0x19a406d8a550bbe 0x11b433084730746 0x39e0538521099e 0x1244074c7db055d)))) (q (q (q (w 0x2214453887b001a 0xae41528023111e 0x38c08d89830926 0x38e52f836306d2) (w 0x842488e7d055d 0x20344a5838b12d2 0x19bc4e7892f1332 0x133c2908473074a)) (q (w 0x1bd405380e701c6 0x1b5c2f380fd0bbe 0xe8c06d89d914aa 0x11cc3348661074a) (w 0x37c0048cef08da 0x2626787ef0a42 0x2e206dc6851ae9 0xb2c33885bb0762))) (q (q (w 0x37e1738a928173 0x38e25a803306b5 0x1be2073c1970121 0x7fc36a40ed954a) (w 0x12bc62d40f79642 0x22e4381899881fb 0x266438188b281ff 0x42e0cf8998820f)) (q (w 0x7c44585a11172 0x17c02e80570042 0x1c3445b410d9112 0x22cc5d388d68223) (w 0x44645b88890222 0x1c44089cacf1149 0x232c00189f1116e 0x15c02f805d0222))))) (q (q (q (q (w 0x44438688b28223 0x1c744534111916e 0x446088888e822f 0x113c032812b1375) (w 0xfdc5c885431c16 0x353c06985f90756 0x244578b210dae 0x1c0c38a89d90fde)) (q (w 0x43417c85211332 0x1c5c447411d8222 0x474091c9c30243 0x341476d88f0823b) (w 0xcc0c884b5125e 0x22541578885005a 0x1c443f88d3114e 0x2dc403b8d75182a))) (q (q (w 0x1c2445789d90fde 0x43401189990e32 0x22cc6d588cb0222 0x22cc0898889023a) (w 0xc447402d823a 0x2e9c08ec8cb0227 0x4ae38a888e8253 0x227444481291166)) (q (w 0x45c442412d805a 0x232c44a8a5b10fe 0x2e9c5d68b7100e2 0x2224083889d0d32) (w 0x4b4457802d0222 0x1bd431183f6822f 0x156c2fd412f9c16 0x1b4c36a80f7041e)))) (q (q (q (w 0x188c2fc8d0f0bca 0x18f40b7856481ef 0x2a403286d31376 0x3dc1fb85170a86) (w 0x196069812f0cd2 0x189445385e701d1 0x145c05482410da6 0x14a46f788f08153)) (q (w 0x1b4c45085bd09fe 0x12442fc80cf055e 0x32443f80a907ee 0x34c45982ad00ca) (w 0x15c01180210252 0x21dc4ec810d05f2 0x22bc08b89990006 0x22744448111025a))) (q (q (w 0x21dc16f8885005a 0x8400f89990006 0x196016889d1112 0x199c35c836f056d) (w 0x174010801f00ca 0x43417c888900be 0x2c1c49740658222 0x276406f88768153)) (q (w 0x1c5c38480031166 0x227403289c31332 0x41a016c889005a 0xb434888b90d16) (w 0x102c20e402d9112 0x32604d88b680cb 0x4cc74a860707ed 0x1c5438688af116e)))))) (q (q (q (q (q (w 0x3cc42940cf911e 0x22140cb8ddd092e 0x313c65788a700de 0x22dc35c8b651a9e) (w 0x1c3418889d9115e 0x26641b687030e2a 0x7c44080cf1306 0x1740118021003a)) (q (w 0x33e016829100be 0x1c344578b37116d 0x33c44780df8e2a 0x4c419e8118819f) (w 0x22dc2448053026e 0x33c1f783f500ea 0x39a029c05d00ae 0x2254453888504c6))) (q (q (w 0x353c18683431306 0x220414a8aab0012 0x37c4f888af116e 0xc38187150e1a) (w 0x15c0b788cb1332 0x33e016805f00ba 0x1a7443b849d118d 0x216c450806f1d46)) (q (w 0x2d946a78c4f14e6 0x1fbc45787a50f46 0x1c541a58bf713b2 0x291c1b688850e06) (w 0x8c01083431332 0x1a64148805f00ba 0x33c02980850cea 0x1e4016898304c6)))) (q (q (q (w 0x14c19e807880a7 0x14c03a80c880a7 0x181c2a183f680df 0x276445780ed1c9a) (w 0x26641b687030e2a 0xa4402f805d0db6 0x1bc02980cf005a 0x2e45d0405380f2)) (q (w 0x1e2037c4b30596 0x14e09180530a52 0x2444f880091129 0x17c02e80570006) (w 0xb412d8717114a 0x2602988f10646 0x1d6011801d164d 0x12bc4508b3f13e1))) (q (q (w 0x171c34e8497094a 0x2443b8075112a 0x65c04a87a310b6 0x17402b8023003e) (w 0x1b74016867500be 0x23c41918717114a 0x2c8c497400980a6 0x291c04788a70012)) (q (w 0x266401682910d32 0x382c33084fc8013 0xfdc08a836d0a86 0x22145ab80d3066e) (w 0x266438b88a50012 0xb4148805f00ba 0x22ba004c6b900a6 0x2607f80090256))))) (q (q (q (q (w 0xfda03ac2c11bdd 0x48c048c5170a4a 0x7d42f240098012 0x96c1918c388173) (w 0x1b5419b80b88193 0x110c0648885117e 0x17e460088a1093a 0x1c544ec88af0c46)) (q (w 0x22744cc8a470e06 0x13fc09088a50a42 0x1a64016829100be 0x2435d805311e2) (w 0x22bc2fc86d280a7 0x14c00486bb0e2a 0x36f2004c079111e 0x244598023003e))) (q (q (w 0x137408e889c80a7 0x24459807989a2 0x2445986dd1c5e 0x21dc17781de8173) (w 0x22144cc82bb001a 0x8400e81c114f2 0x244598685005a 0x2454988b2819f)) (q (w 0x228401489f081a7 0xa64658bd50006 0x232c6e58bd51141 0x22cc01682910046) (w 0x3a7437c40df8012 0x390469986150de6 0x22842a6825b0762 0x17417684cd110a)))) (q (q (q (w 0x22cc342829100be 0xb44cc82c30012 0x17402b8e2f0052 0x2e436e83ed00be) (w 0x33c60a82af10fe 0x24459802d0522 0xa606989990046 0x227426f80031195)) (q (w 0x22546ba842f1856 0x22cc34289990052 0x10c44740298012 0x2401480b99172) (w 0x39e6e288aa81a7 0x22cc01180210b7e 0x33c05c40e98012 0xc4cc40b98012))) (q (q (w 0x137c26a88cb113a 0x22542178c2b019f 0x34c05c887f01d2 0x3b62069c0091166) (w 0x244cc88b309ba 0x1c3c45b40ed915e 0x10c4ec86b901ef 0x3dc4cc40ff8012)) (q (w 0x2c0a07bc0d3115e 0x14bc048852b02ee 0x7c07f80f70da6 0xfbc02e8057003a) (w 0x3b44cc80d3115e 0x2940bb409181a6 0x36e417680f9010e 0x7c43b80ed0122)))))))) (q (q (w 0x22cc02e8057003a 0x266402189d901a6 0x39ec45240918012 0x34c45780430e32) (w 0x2664048800313e2 0x22cc02b805f00ba 0x5bc05840918012 0xbbc6dc80f9010e)) (w 0x10c00189d910ee 0x24459801d003e 0x87913a 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,5704785945),(2,2064508),(4,1106041),(6,9408379945285042110489),(7,93696215524048504420229145),(8,77078318699913452672319513),(19,9408960992110882242712),(20,1148550409889046632),(22,1105974),(23,12618104419557713666070),(26,54503702640835042062978554688285376516),(27,9740205143287027277828),(28,1785067464824136230758002362359828),(29,534852968530387177594783252633),(30,311994743918519630106273644550),(32,75264524615074624495222936),(33,8523808833),(35,742796666782169733297973993489),(36,136903762026592),(37,23576857594766550171230217),(38,9187442428990991958118),(40,732891939054749636707565772808),(41,140202833797255),(42,14942214005766452543494),(44,105015844192401),(49,95668115996806),(50,1080978822956974221),(53,1139541004362719276),(55,631385993842008421816980660249),(56,1126035159055245432),(58,299612924972964776347204755485),(59,9408979025202968830165),(60,136904298930311),(61,974901),(62,93695551342179360338010153),(63,12349415559),(64,1139548158973935712),(65,124824616366432827151122451),(67,8302007727248385302593),(68,9408924970459681726569),(69,1148554809278374072),(71,1148557009375502556),(72,15839371399),(74,93091014645396300601139245),(75,89464680070537568997154854),(76,9335065929974743187652),(77,139102986404027),(78,9408947486809692741830),(81,1080994217999425708),(83,1966201),(84,1139548160852983852),(85,99516339626068),(87,12544240881519320178708),(89,11363649245406799765549),(90,881447464110546499220133027885),(91,136903627563161),(92,1384583),(93,2555860942180402368065728722108422),(98,16912425025),(99,113643491687321267406831657),(100,1866199586675567131535253489229853),(103,16711885001),(104,17282053251296826214083571497975463958),(107,17114734694),(108,7221280614359363798183568682098724),(109,140204444393673),(110,860289795624386721),(111,7858997596767576989737),(112,8634067138275356352716),(113,16118370213362903162159385742875533337),(114,139100905971756),(115,1121505170007580774),(116,74224081903657),(120,12544457061998149673033),(122,7969822190145161576469),(126,113643491687312470307176489),(133,127),(137,9060392985),(143,6490532024114205700642424009957389),(154,15938473325626191806500),(158,70730277996751719241498825),(159,16913465409),(167,75565907353110007013261468),(170,74356907868128918665347224),(192,113945612425733335698653254),(201,107598235323386772274356229),(207,1040449),(215,10846928735012546469922),(217,10847144912193109418018),(221,13909313461468149473316),(223,13208332683068834390054),(225,93090424349583742737874973),(226,6957158679035360798901875314835497),(227,16107151425),(230,132507124990097),(231,102266795630643),(233,14622725036875598029631430935873486856),(240,12148170810),(244,224496517633718386492145986908729745885438107503951876),(276,1112518866104737967),(279,12544231877068844466196),(286,42041906578236107041423153321678897309),(294,1085464828586475654),(314,16783288447400322568032357254172934152),(343,1884262),(361,9335025395927688126617),(369,108202661339699891323461673),(388,15839297636),(397,37782916774040687840886804),(398,1148557009375305885),(415,140203907399782),(428,1148555358362910816),(452,1613958),(453,199),(454,1728646),(468,116561924391109),(469,125358017413317),(474,179227241021511),(477,14362935495),(491,963886881912397913),(501,1679494),(504,1794182),(505,1925254),(513,13135149190224514818089),(527,12550823990),(528,1148555356215328902),(531,812120101421584147896101838865),(533,12396716473473078755344),(536,13134590743870720876589),(543,79),(548,262469585527588075253608267780),(555,107598235323379625314517013),(592,139104060137645),(603,123155503849561),(627,93090424327065744735379485),(671,12913288357932669026334),(678,1008928926708973726),(694,1126036807986757758),(707,132506520682669),(718,17114783830),(722,1026930674324283433),(725,1108016363505762406),(726,1080990369708310633),(746,13134581738870691110980),(748,139104396026044),(756,13134590746069945851940),(757,906210194052786854044901949485),(762,139103053717600),(779,11437260579666835972134),(782,140201826934967),(783,13503584177088541573166),(791,12618036868861838139465),(805,1139548160517644384),(806,16711868569),(807,136903627317374),(822,13208400238713586335751),(823,120960574455942),(825,136354878636151),(828,16783288509304276593719499654204563476),(841,67103352950441143751065734),(843,2398342472200383283220),(845,121510330073116),(856,32644797613767974376046633),(879,26296534919090384597655577),(883,93091014645395750912434217),(892,140203706269886),(893,1148522920622030982),(898,89464680079549716725309476),(905,69288058043844768866875220448814374918),(914,1582208708279871308746537518120969),(915,14610172612439680614406),(916,11363487112521276825641),(917,15089787958356128956422),(918,102266661511229),(919,765084727195193116863389728804),(920,3481897),(921,3514653),(926,982954919705807997295122317321),(927,3318025),(928,2760969),(930,299612924825269210624536494116),(931,129660319644891343849947155),(951,3350811),(955,3547421),(956,15938536383717355175986),(957,3481929),(960,3481969),(961,1338772745269375909803418336673796),(962,3252519),(964,3006759),(968,2531625),(970,3547433),(975,3481901),(976,3547437),(977,3416373),(983,3547445),(989,3383611),(1003,3187055),(1009,3514697),(1013,14499618272979467206722),(1015,16980598910),(1017,15053020595190753755202),(1018,2271867584580155762065474714730502),(1023,13134626775416653520932),(1025,3514709),(1027,3383639),(1030,1867876),(1035,1753174),(1043,3449189),(1044,309517654655852345188011106340),(1047,3383655),(1053,299614134304675812642107269161),(1054,302086991293772139993663709220),(1057,8412471988114417819676),(1062,7221379652282700511306904238661652),(1063,2548021),(1065,117657945710681),(1073,1130524467246309524),(1077,16712130686),(1081,139104396091436),(1102,1736788),(1108,255046176864330879080394727460),(1119,1139548160852926637),(1125,1245208),(1131,15033409601),(1135,9187451444438664528022),(1142,991329),(1144,1277980),(1160,1376296),(1175,1409068),(1189,1474612),(1204,1490998),(1217,1523770),(1219,8191327264457341984921),(1228,64),(1231,129660541032845124865015828),(1233,92367097438265),(1241,1638472),(1249,1835104),(1253,90673421260580225223573545),(1255,1966192),(1257,2031736),(1260,2080894),(1272,954858789118541908),(1299,7379400247656378327068),(1321,3449141),(1323,2150158270771006118228631549427716),(1325,16980517093),(1326,3416405),(1331,3481957),(1333,304565894498710806495960145956),(1337,3383607),(1339,2089249140121793214143371439054880),(1342,117110270763161),(1345,1121531561441140889),(1346,1121531561441157273),(1351,13134568225872584286281),(1352,11363649245956488470569),(1353,17114800312),(1357,93089501971846011145265193),(1360,2793781),(1365,139102516633757),(1366,9076798002144061595798),(1367,1139545959749345461),(1374,16711999672),(1382,16711999704),(1386,2150158270771006118235229424582662),(1387,93997229354213564211183636),(1393,136903694672053),(1394,977365239832690760),(1400,36573843380488864300204052),(1406,114852565098906732856778781),(1412,1876102),(1413,3416421),(1417,344407297512208531189272700568257859854377),(1418,2109620692288901001425447855497252),(1420,13134626772667739963428),(1422,999920077515260000),(1423,792301272401087145672706490400),(1424,140204713017564),(1430,139104999809221),(1435,1139543211641249949),(1438,17114800344),(1441,1139543209493881005),(1443,107598862557726223549145156),(1444,2080992),(1450,88521223381088),(1451,140204712886460),(1453,139102986395805),(1455,15033376833),(1459,1148522920890466438),(1466,13171245515396144840740),(1471,99135754527523827993837585),(1474,11363487115820214427684),(1477,990912329042010308),(1478,1148557009375551696),(1482,732891636823294734149783724068),(1484,93695551328666912121307177),(1485,9187446923244502040729),(1486,136904701567129),(1487,113643491687322366918598712),(1497,75264708924879477685928089),(1502,136905708085401),(1504,102762421346442267177951261),(1505,93091014622876103306747924),(1507,107598567396306945705582628),(1511,136905708183705),(1514,3800421132487614603289),(1526,107598862521694126921556004),(1530,93696104703966975753502742),(1531,11363487115820214427668),(1553,103367511405016791560798230),(1570,8523395679932774949014),(1582,7221300422609028972433430093930532),(1594,137455463710854),(1595,107598235323386772274618404),(1597,386607625975242043657965721357663156207634),(1600,15200531496286605164612),(1603,1008892082800304153),(1611,2190757759251544668352068463411268),(1612,2109620692289638907222691686940680),(1613,13134568225872584024105),(1614,11437427216151650689062),(1629,65305546110558776927524043133746167844),(1639,16845856894),(1648,13134568226422339739683),(1649,1148555360443678783),(1652,139104126631980),(1657,139104126632036),(1658,1139548160853319900),(1671,1148553161084854494),(1672,4381456082568430915963916080717860),(1676,16175112236),(1683,59488125444868289422899942028556886086),(1704,990910679572963476),(1705,626473226154834541713504747720),(1710,1148557009912217778),(1711,19608019702233996458672799008914849812),(1716,12148170806),(1726,136905707823257),(1729,96721112518173455911616544),(1732,99136972084698533870510150),(1734,19608344260406572436250161416688418884),(1735,103367511432038939215175750),(1738,98960409042985),(1740,7969822186295729070103),(1741,1121531561642483865),(1744,732894659137843769623208861734),(1753,140204444418232),(1754,13245176624473392693316),(1755,136903627448473),(1756,1148554809278111897),(1768,14462814860124271362078),(1770,14020088505352952971324),(1771,13171520269061697765432),(1772,17114816570),(1775,107598382910851808959569961),(1783,299612924972964776347271864349),(1784,619044377214654560521313239220),(1786,1933412),(1788,1603340847951945795),(1789,138542827675701),(1799,139103321940125),(1802,100059920670745),(1807,12080062489),(1811,990910679573217414),(1813,17114800185),(1814,16711614590),(1815,16711876734),(1822,240186664894157130813128720413),(1824,9408947485150357741623),(1837,136903761911961),(1838,1080989268317118505),(1842,1108016364579774630),(1844,2089338271804474187572223968354340),(1852,11363487116369903132708),(1857,8117414157133011845148),(1860,139100905971740),(1861,11437445230550093045801),(1862,732891939054745133107468615688),(1865,1582206226354241226135316910358532),(1867,117108257234972),(1871,846786653983331405525146026057),(1876,139103053717532),(1896,9224480051020600803506),(1900,15033311297),(1901,1148557007495995549),(1918,1035937876733141093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2445982ef00fd 0xa438c88ae80ff 0x266402189d901d2 0x137c1ef40298012) (w 0x244598023003a 0x2960488409081e 0x21fc05280291129 0xa64e1887700fe)) (q (w 0x37c073407f8226 0x8c01080b910fe 0x1fc4f8802901aa 0x22cc02b805f00ba) (w 0xf8444a40218012 0x103c011801d0042 0xf7a010c0910812 0x22cc011801d09b2))) (q (q (w 0x244204840f0012 0x36cc4ec401d8042 0x2445989990086 0x22dc30588a68053) (w 0xc8c05085110cf2 0x5bc44288f10192 0x126c22188771b72 0x244459802d0006)) (q (w 0x14c450801d112a 0x84004804313b2 0x2f42538d5e80ff 0x21407784411196) (w 0x103c208847308d6 0x56400e88950122 0x7615c802d0d02 0x2274043807f10fd)))) (q (q (q (w 0x14cc01482b9003a 0x14c2b485611142 0x244cc804313b2 0x8404884090822) (w 0xa6089889c803b 0x2445980790039 0x2af4157401d8042 0x14e31282ae8043)) (q (w 0xaba03fc5a7055d 0x1a3415740878d0e 0x2961dc82ae8123 0xaba058cacd055d) (w 0x163c2d640d3973a 0x3b662282ae81cf 0x19ca077c58f1df9 0x2445940f78b1e))) (q (q (w 0x26640218e2f01f3 0x2f5440b40ff8012 0x3e403c80fe820f 0x1c4c41882e280f3) (w 0xb444888970026 0x38b207fc0791386 0x3e400489990086 0x2664021864e821b)) (q (w 0x3b62088c0f90012 0xd4c05d411380f2 0x3a2c2cc859b084e 0x4c3d988310fc2) (w 0x2402180791386 0xb40d380e900f6 0x1ca42c3892e8027 0x203406180130f46))))) (q (q (q (q (w 0x69c1d880ff01a2 0x205c08989cf067e 0x3a425583a90222 0x270c00e80230782) (w 0x2d244cc82b91222 0x252c016825b00f2 0x232c07c810d05da 0x17c02e89f10052)) (q (w 0x2ef44d9401380ae 0x2664021886b0026 0x3e400480291196 0x7c25f88de8027) (w 0x276200fc0f90046 0x44c4cc40298086 0x232c26b8e2e80af 0x8c4ec833f17aa))) (q (q (w 0x205c488802d01f2 0x15c4e78013003e 0x17603c89c30dfe 0x2402fc0431331) (w 0x23c41918a9080f3 0x2664169894b0f5e 0xb8c26b8a83106e 0xcfc40683ab01be)) (q (w 0x1e44ec886b00ee 0x15c4e7805d000a 0x3e400e80230782 0x7c40b8911005a) (w 0x36c4ec401d8026 0x744d9801301f2 0x2605c800900be 0x12cc25b80991139)))) (q (q (q (w 0x232c1c4838d092e 0x1a6c33740138012 0x7600480850126 0xc44e8aab11e1) (w 0x1c5c2fa401f9332 0x46c056866f0047 0xc44e80d5003e 0x22200fc0091332)) (q (w 0x27644e785f5011e 0x1c0c38a87170d3a 0x260c5fb87a310b6 0xc44e801d003e) (w 0x4c364838b1332 0x252c16b807b01aa 0x59c0e9892e8027 0x26cc4e18edb0066))) (q (q (w 0x135424b84d1015a 0x227400e80e10cde 0x266470f8003001a 0x4c4e98b57061a) (w 0xfac1f883f31296 0x4e00480d50d92 0x7e6ae828316ad 0x205c00780bd15ad)) (q (w 0xb74348868f12d2 0x31d414186d6801f 0x57c00f89d3001e 0x125c04280ab11e2) (w 0xc44e8e270cde 0x1ae41c680131332 0x382007c0091306 0x4e2a884d30bea)))))) (q (q (q (q (q (w 0x274c3db8853133d 0x2f4340808b0536 0x35a41408e150696 0x23c4056815f04d6) (w 0x27440b8259010a 0x198c4658003113a 0x134409f401f8716 0x148c713800f005b)) (q (w 0x22741c682f9003e 0x2446589990006 0x389c707802c803f 0x260c0f080ad0a46) (w 0x2664001889d003e 0x2446589d9071a 0x260c55580c4803f 0xb64658003113a))) (q (q (w 0x26a02bc0090ad9 0x1c3400285f5066e 0x15c4e9802d015a 0x15444ec89831bb2) (w 0x232c001889d003e 0xc011889c803f 0xc44e866f0047 0x7c5af402d8012)) (q (w 0xbe4011800e803f 0xb406a89d9003e 0x2b429188d6803f 0xfc41f9846f01c2) (w 0x3541c683eb0712 0x24001889d04e6 0x8c26888d68047 0x1c344e98003113a)))) (q (q (q (w 0x9c083833e8047 0x9e4b480d50716 0x26ca016c4bf02a9 0x13440208ae3004e) (w 0x1c4438789c3139e 0x8c4a580d50716 0x27644e98003113a 0x440e0870d0086)) (q (w 0x1c34364804313b2 0x274c02189d91c56 0x35744ec40118e1a 0x387c6b489d30086) (w 0x141c682c505ba 0x273a011c0090022 0x8ec123892f117e 0xb475488170dbe))) (q (q (w 0x1c40f08d69001e 0x227406a838b155e 0x357435c886b0006 0x341c68011000a) (w 0x8c34c804313b2 0xc8c01c40278012 0x205c4788c87092e 0xb4555808b1b66)) (q (w 0xe2c1488df105e2 0xe341f583f107e6 0x70435c886b01aa 0x1a6402189d9001a) (w 0x9c4a5801d0046 0x44001889d000a 0x1ac2c5402d8012 0x38c13a818b101a))))) (q (q (q (q (w 0x125c26a89b30066 0x14b40b380ad08de 0x1cb400785f51d52 0xb44b4861d1306) (w 0x34013894b003a 0xe2434c804313b2 0x4400280d5071a 0x240118003113a)) (q (w 0x274c381801e801b 0x360088005001a 0x244b48d690841 0x232c0098b5e801f) (w 0xfc41f583f3001a 0x3c4a540118012 0x4e2528b9e801f 0x93200ec00900c5))) (q (q (w 0x245b3401f8012 0x9e00486fa8047 0xe32016c0090d25 0x241c440338012) (w 0x1060048c748073 0x3a4a004c0091611 0x2e54746821b00da 0x1ec14e8e8b0282)) (q (w 0x15e0d382bd04b6 0x2c202ec7910e09 0xe7402b405f89be 0x18e0ce807e80af) (w 0xdb2035c32d1785 0x55c0118225004e 0x1bd43798641039a 0x1b619d80808047)))) (q (q (q (w 0x1bca038c5f50279 0x1cbc13e407780a6 0x1fe1778a9280f3 0x19e203cc82900f1) (w 0xe5458a40898886 0x22e2b581910b7e 0x22c2d980571629 0x1e9453981910ad6)) (q (w 0x15e54887ab0e62 0x2662045c2e701f5 0x2662047c8cb001a 0x129474f40938052) (w 0x26e26c89c28133 0x270a04ec4cf1385 0x134c4e140ab89ba 0x2e62ac89c2815b))) (q (q (w 0x270a05dc5291385 0x15144e140bd8a46 0x3462a189c2818b 0x270a06dc5471385) (w 0x10d44e140df8ab6 0x3a621b89c281c7 0x270a07cc55f1385 0x130c4e140fb89b6)) (q (w 0x41e26389c281ff 0x270a086c4bb1385 0x145c4e141118a2a 0x4560b689c28227) (w 0x270a08bc1731385 0x15844e141198ad2 0x4862b189c2823b 0x1532091c5671385))))))) (q (q (q (q (q (q (w 0xb3437341298aa2 0x25619080948257 0x4a05ac5ef0169 0x19f474f40138cfa) (w 0x1c604e8070825b 0x1e0a04ec2bb0191 0xbb435040c98032 0x4ce06286f2825f)) (q (w 0x1bca09bccf30b09 0x180431e8d530cc2 0x4762fa811d01c6 0x343a09cc0ab0d4d) (w 0xf7209dc68f018a 0x1c9a052c0a501fe 0x10fc02a40ff887e 0x4f621f872a80ab))) (q (q (w 0x1faa09fc43f0fe5 0x10fc0f44141887e 0x51e21f8cba828b 0x11220a4c43f15a9) (w 0x10fc025414b887e 0x53621f87248097 0x295a0a8c43f0fe9 0x10fc02b4155887e)) (q (w 0x17c069804c80af 0x17e0488076809b 0x1de43580ab0d49 0xbf202ec05d1cf1) (w 0x19c1a781450212 0x36400581e50096 0x144104820d1bbe 0x1eec398879f14ce)))) (q (q (q (w 0x4ac12e87a50f56 0x2e0c882cd14d6 0x190a025c0e307c9 0x314245401f803e) (w 0x404082815480cf 0x3661768a9281a7 0x4060cc83990af9 0x16ec00983b10301)) (q (w 0x1f44278b84820b 0x115c0c3815480fb 0x11842228447013e 0x42652e8b0b08b2) (w 0x88c2ea86350079 0x2a3c5bf83cd0286 0x18bc61181bf0b2a 0x201c4178b0b0fc6))) (q (q (w 0xe5442c885b10be 0x46201ec3b10ad6 0x5160718b5501f6 0x5520adc07b17e9) (w 0x8bc0c941558736 0x14204fc09f073a 0x2602018c031048a 0x7c4497415d866e)) (q (w 0x112c060847a82bf 0x58e05d800482c3 0x596679809519d1 0x3a608b80e90245) (w 0x720b3c1f9068d 0x31da08ac117022a 0x325a0b4c56b0b62 0x366a0b5c3930be6))))) (q (q (q (q (w 0x5be348816d8156 0xfe01f80fb0095 0x2c72025c1411ba1 0x2c2089c0d10226) (w 0x146c5c5409b8136 0x16542a98db48283 0x14cc37986151b1a 0x6ba0b8c1c50c5e)) (q (w 0x5ce2ca85990446 0x4a637a81570251 0x55e2d78dd71631 0x3f20bac3550535) (w 0x49a07ec2d500f6 0x61c2f9820501a6 0x299c5f68a8f0332 0x118440288010eee))) (q (q (w 0x8a0bbc395095e 0x343a011c09100a6 0x1e1a029c6230252 0x4a60b980350e7e) (w 0x15423e81430131 0x5cc06487870896 0xec42ca82230cda 0x171c08040998ce2)) (q (w 0x19b40cf803c8193 0xf62b58859105e 0x1294338837b02ad 0x4b40a1847c8203) (w 0x2d1c2f9814b02a2 0x19b42ca8579079a 0x201c4178b0b0fc6 0x171c42c885b10be)))) (q (q (q (w 0xec4252856b0ce2 0x1540a1812c8297 0x2643c38385005e 0x88c33684a502e6) (w 0xbe1d886710b2a 0x52c58585ef0af1 0xbc163869d10b6 0x61c0c684a50e2e)) (q (w 0x19c42b585950446 0xbe0df83b10b8e 0xb1c30f878902e5 0x2d1c00987150e06) (w 0x1f843f18b0b10be 0x1654111802f16fe 0x15ac33885c7037e 0x61c0c683b1094a))) (q (q (w 0x10ac3a08034805f 0x4c38a85f305ba 0x21642bc83cd16fe 0x20d44178b0b0fc6) (w 0x1c5c2b585c71062 0x4a202ac3b1094a 0x216400982c705ba 0xbc40588070ef6)) (q (w 0x171c0c6818700aa 0xec4252856b0ce2 0x8243eb85ea8027 0x1ce40d4870306f2) (w 0x6fc2ca871502f6 0x1e843f18129006a 0xb1c16d82dd105e 0x55c411882d1056)))))) (q (q (q (q (q (w 0x171c00981010afa 0xec4252856b0ce2 0x8342eb861e8027 0x1c0c1bc8841040e) (w 0x165438a87850446 0x20bc3d08173037e 0x20b40158007058e 0x40464c81571046)) (q (w 0x4c00081990192 0x12942b586710b8e 0x12435140018762 0x1ffc1c780a4800f) (w 0x1bd2009c0e30b02 0x1284497402b844a 0x5c2017c5e70bde 0x172c2b583b10cfa))) (q (q (w 0x18ba01ac443072a 0xec4403882f1a4e 0x338c64e40498cfa 0x20bc2cd85990c2a) (w 0x13202ac67f14e6 0x1366be802105ce 0x23c204cc1150245 0x32600280a58176)) (q (w 0x18a080c32d1c79 0xe2c4e981a7010e 0x1724004880c80c7 0x38c04c408780c6) (w 0x4a61c781408133 0x2d0a096c0c50df1 0x17bc00541438666 0x52e34789d88017)))) (q (q (q (w 0x1e920a8c0c513b1 0x1a3c099405580aa 0x55e19c892e8267 0x24ba0b8c33b125d) (w 0x7e40fb41738c1e 0x5ee0fc825682f3 0x24ba0bec345125d 0x13c497417f8bfe)) (q (w 0x60659b892e809f 0x24ba036c06d125d 0x7e4051401f803e 0x50e0a1892e8147) (w 0xa20c1c2c3163d 0x3202014c9990d32 0x110c2b583950092 0x61638c89ce8093))) (q (q (w 0x2a0c006c00d1195 0x266434c804310d6 0x25bc00188c2830f 0x21ac097418992ca) (w 0xc46586990086 0x10e4cc8187113a 0x14e1fa86c100a5 0x22a2097caa109cd)) (q (w 0x18bc05583cd0aa6 0xec4688849b0886 0x1f8c4118807072a 0x6440c3c1691056) (w 0x69c02a8e78831f 0x2ac7174055859a 0x266400686dd0327 0x33e0678b3c832b))))) (q (q (q (q (w 0x2c619f8e5b0161 0x6660d581a11215 0x23c3428bcf1139 0x68603f808e8337) (w 0x23c3428d7d1221 0x176419e8a268353 0x2b944f58d8f0202 0x39042df87110a66)) (q (w 0x201c3988b9903a2 0x62c3d287ab14e6 0x125c03d87290476 0x6a468c81a704b6) (w 0x38bc02686a10572 0x33c047819b0dba 0x1a1434c8999032a 0x23c35082e712d2))) (q (q (w 0xc7411e41018d0a 0x69e67a85d902ce 0x1f20d4c7111249 0x1ae40d3407d8316) (w 0x9cc4b4807d0352 0x4044c18d1900a6 0xb9c36e8e2f099a 0x1346be86a10572)) (q (w 0x1a144cc8195011e 0x14e3268a18809b 0x12ac1eb80b712d5 0x115404780cf032a) (w 0x36dc485407d8336 0x14a080c08f016e 0x23c0ca80538e22 0x1fc49241a79332)))) (q (q (q (w 0xb9c01085b1031e 0x203438889eb011e 0x6540cd81a7009a 0x2492010c0cf1332) (w 0x23c06a80570342 0x844be88b5061e 0x66c026880d0e22 0xeec19f8999032a)) (q (w 0x8606781a708ea 0x12644f580351249 0x20344cc86850e22 0x844c186c5009a) (w 0xeec19f819b032a 0x14c0d080cf08ea 0x864cc8195011e 0x26ca029c0b1011d))) (q (q (w 0xc84054407f819e 0x6c02a40b1861a 0x23e200dc19100ae 0x2c4c19e88e9016e) (w 0x9dc0e189830cb6 0x5a441687af0256 0x1f403f8395006a 0x1a1416681910036)) (q (w 0x66c04780d5032a 0x33c0d0805301de 0x1ae4058804d101a 0x210a00dc9990042) (w 0x13fc28581970302 0xb9c48c8049030e 0x23c342890b0202 0x203402980ef0d72)))))))) (q (q (q (q (q (q (q (w 0x6c48984ab009a 0x65401081a1019e 0x4bc5e040358336 0x65c054817d11c6) (w 0xe5401a82bb162a 0x3bc058801b1226 0x1ae40d080530ad6 0x2664026880d0042)) (q (w 0x6e0cd80cf032a 0x23c00d80d91295 0x5d200dc6990126 0x18c30b40218186) (w 0x2a443d28a730586 0x14346ea857e806b 0x1fba026c5f10736 0x21cc07286d50216))) (q (q (w 0x15600d89d280a7 0x1a7a031c2310229 0xd540a4407d8156 0x1adc0aa857c80ff) (w 0x28403c40938ca2 0x23c203cc3310a22 0x21ac0b640a9817a 0x1de17780768163)) (q (w 0x31a05bcb5511e1 0x61205ec07b05aa 0x23b4061c9d30036 0x198c03e40c79332) (w 0xcf45ab407d818e 0x1c3408d80050192 0x31c03e89d31332 0x140648b5a819f)))) (q (q (q (w 0x276406386fd0236 0x1f603e89d3019e 0x125c24e8067102d 0x512033c0330716) (w 0x360c09640c782c6 0x264091862702b2 0x1a7424e8a19018a 0x294c3d187c910b6)) (q (w 0x62c06388f10386 0xb4403d89250476 0x3ec190819f13b2 0x4cc40b40c781c6) (w 0x5dc4d240cf8d72 0x26ac4cb888d02ba 0x37c59040d5861a 0x266a06ccb8d0bf2))) (q (q (w 0x62400189ab00de 0x33c348805f1196 0x192c06c86f3113a 0x188c00d86b90bf2) (w 0xba407a80d480df 0x17c2e980530012 0x2c8405d88f109fe 0x192c44e836d02a6)) (q (w 0x38c03789b30036 0x8a434880dd0246 0x1b5437985e50602 0x1ae431186f90bf2) (w 0x5ec32040d581b2 0x1644a3805301aa 0x179418082290d22 0x17e435c86d50de6))))) (q (q (q (q (w 0x35606c86230df2 0x2143f18d8901e5 0xb1c34e8af110be 0x3dc2dd807501aa) (w 0x2ec47884ff0276 0x10941b681531642 0x1bc4d983b10936 0x1a4406e812301c6)) (q (w 0xc0444e80cf0452 0x1be436a86f30bca 0x188c00d85f90c96 0x1be35c80d900be) (w 0x5ac1e681090fc1 0x28b41ca856b0b62 0x2744a580530012 0x1bc4e888b11356))) (q (q (w 0x2ec47884ff0ba6 0x126c22184251642 0x48c07189b30762 0x33c114869101ba) (w 0x1bcc2f28301113a 0x17e432586f90daa 0x36402f86230036 0xe54000406f8d72)) (q (w 0x14c00489750003 0x1a444bd80cf00be 0x188c35c80d90de6 0xb446f740098036) (w 0x25942dd80091286 0x33c4d9806f12f6 0x37409180e3113a 0x1a4402f864b0036)))) (q (q (q (w 0x1b542f283010452 0x2ec47884ff0df2 0x1ae406c86f31642 0x2e32004c5f90c46) (w 0x17e4590800901f2 0x1be09b880c8013 0x16ec163869d007a 0x3dc40b89d312d2)) (q (w 0x232c07d81071366 0x6c31989990006 0x9c35c805f092e 0x2274056808e804f) (w 0x2b444e4027804e 0x5e40a7403d801a 0x252c1368143066e 0x1ae41b18969013a))) (q (q (w 0x3566f7894a80eb 0x164348804900dd 0x274c22185bb00ea 0x13fc05d80c9102e) (w 0x45c4d98b1d0226 0xc46580fb020e 0x1b2400d8633007a 0x1ae402f84970012)) (q (w 0x9e4cc802700b6 0x41452d856b1019 0x3416380fb1366 0x3dc40b89d312d2) (w 0x266435c805f0036 0x1bdc37c86910c2a 0x9e35c802706b2 0x1be401ec63d1641)))))) (q (q (q (q (q (w 0x274c000880c80b3 0x16c41ca8c968003 0x44d2405b8ad6 0x179c43983b100b6) (w 0x6c3778b21019e 0x16e35c8cf500be 0x227402d803d0de5 0x23c05689b300b2)) (q (w 0x9c21280e301f2 0x2c82013c4970d72 0xcfa01ec0270172 0x2b44d9889d0002) (w 0x205c006838b01f6 0x33d401e88731332 0x6c01380c50172 0x180440640278d72))) (q (q (w 0x26cc257889c807b 0x16601386b9023a 0x31440b84a51365 0x1c444e405980b2) (w 0x34440b8033093a 0x1674033405b818a 0x16c08e889d093a 0x9c00486b900b2)) (q (w 0x24441c5803e8013 0x2a3c44e403f801a 0x2c2c01f89b30022 0x179c41d869d10b6) (w 0x2401e85af10e6 0x3a004c0d70ce2 0x1ae400482d1058e 0x2c84004c0551332)))) (q (q (q (w 0x16ec0248308801f 0x189c40b80991366 0x9c37980670916 0xe40198999001a) (w 0x24325889d0716 0x1ae402f801b13a6 0x2008c00f09fe 0x2744a580530b0a)) (q (w 0x127436480c90886 0x13fc44e801b13a6 0x48c0ac8a768003 0x44d980e3007e) (w 0xcdc4c1834b04c6 0x110c04e894b00a6 0x25a440b830d093a 0x44348868f0daa))) (q (q (w 0x17c00784ff0192 0x22744cc80270d92 0x274c35c80090c96 0x1bb431f40018036) (w 0x3e00080df0012 0x46313802b0c85 0x12742dd80491be9 0x31440b801b13a6)) (q (w 0x26cc27f864b113a 0x2400780110076 0x406d80df0d72 0x266400680390716) (w 0x1ae40048023004e 0x274a000c0091642 0x32444e881701aa 0x382004c6c909fe))))) (q (q (q (q (w 0x2762007c5f5015a 0x600080118216 0x6c4f485cb1459 0x44423640239cba) (w 0x2a013c44f015a 0x2e123830f0b8a 0x23c2015c0bf0291 0x56c443403b82ae)) (q (w 0x49200bc0170032 0x2d5a00cc12700d2 0x274a01ecdfb061a 0x2ec38b80331aba) (w 0x37ec4c1807d007a 0x44187832311e2 0x28b473489228023 0x44006403d92f6))) (q (q (w 0x274400d89cc8023 0x237400d88da807f 0x14e0008a188093 0x166458801b1159) (w 0x6e4f4801b13cd 0x2636b80810011 0x19202dc001139d 0x1694011405f80e6)) (q (w 0x10e02189d28047 0x3a2014c16f0051 0x1a040b0406581f6 0x1a607d809880cf) (w 0xc2010c6810041 0x4402e4031859a 0x15e001805680bb 0x2762037c4bd1559)))) (q (q (q (w 0x2444ec40718d22 0x1d631389d880e7 0x276203ec36713b1 0x36c4ec409186ca) (w 0x27637a89d88133 0x276205cc6f713b1 0x43c47840bb8de6 0x31619e88f0817f)) (q (w 0x23c2027c04f11e1 0x4c447840cf82fa 0x35608d816681a3 0x11ca019c03308d5) (w 0x377a06bce970152 0xb206cc19116ea 0x4340a5815100de 0x268c4cc402d889a))) (q (q (w 0x36e000800480df 0x2ee0a8814b0175 0x376529882718b9 0x1b5a06fc5f50009) (w 0x39675480e1818a 0xc1a074c15f0609 0x3a205fc03b017e 0x2fa048cccf0122)) (q (w 0x16aa03ecccf00fa 0x1fbc07040bf9cca 0x1c454240e9814a 0x26604c806880e3) (w 0x71a077c6150175 0x25e2079c99900aa 0x96c06c40f58052 0x3e6176813881ef))))))) (q (q (q (q (q (q (w 0x4164a5810193a6 0x2664079c70d01e5 0x43606786d68213 0x28ec087c7ef014a) (w 0x44e05889e88223 0x7402780c91d05 0x24403e8085009f 0x1ebc4c1827f0076)) (q (w 0x364416825904ba 0x17140c88395178e 0x45e08789ea822b 0x964048807d009d) (w 0x2e1413b80851306 0x13e0c8801104fe 0x54474180f11431 0x2ac08c812100be))) (q (q (w 0x200c06486db147e 0x4542f3804f0f5a 0x252c0088111022e 0x1202fc0b70086) (w 0x17e406805f019e 0x2e14027803b1305 0x185405f403b8322 0x48421281510c76)) (q (w 0x326c03980c90232 0x33c36d404f8b8a 0x13c2f380c9000a 0x1e04533805f01f6) (w 0x1eac39881d1033a 0x64412380b70076 0x4442e280431296 0x43451f403b901a)))) (q (q (q (w 0x3a5c056819310c6 0x266401d889d0152 0x249201dc10900aa 0xee084803b021e) (w 0x28fc4be886b1765 0x3a0c06880c50606 0x9640428983033a 0x2a6c13f8b85012e)) (q (w 0x6343d78795012a 0x3844c1405f8022 0x37e44f5800b0fde 0x11402f882d016a) (w 0x17bc06e879d041a 0x2e008823b031a 0x1b4c4bc85e701ed 0x6c3f780b1072a))) (q (q (w 0x3240058a3b1472 0x1b5a005c0b70022 0x28fc3f780a51d12 0x22a022c94b01f2) (w 0x75c4be8085004a 0x1ebc3ca809504fe 0x17e11d818d0022 0x25e2027c5ef009d)) (q (w 0x28e404d80b100ae 0x74400a819d009e 0x1cc4533878103ae 0x3a44c180b30f56) (w 0x2dc00580fb000a 0x20340c680450022 0x26c51c400b8476 0x203407380230b8a))))) (q (q (q (q (w 0x17c2f781348047 0x13e0c68a3f1476 0x179c4c1825d01b1 0xe3c027864b01ca) (w 0x3a5c05680d710c6 0x8c005889d0152 0x203402a803b016e 0x266408480450022)) (q (w 0x2c0c989228017 0x3f40dd87448017 0x6442e48395095e 0x2e053800a8077) (w 0x44063803b13d5 0x2a027c0010b92 0x122005c10901b6 0x2c04740498e1e))) (q (q (w 0x2c16681048017 0x2c16c80491332 0x11446540499332 0x266416682d90092) (w 0x2444005806f0016 0x48403180b88017 0x1163f781510176 0x7a024c0610131)) (q (w 0x38c024806900ea 0x15dc3658778803f 0x3043b78c7a8093 0x185c0ad813f06ee) (w 0x2bf404386ad0d56 0x8402480790636 0x1c3c01f807b04b6 0x1ccc3d28a730f5e)))) (q (q (q (w 0x299c5298869009a 0x200c22f832b0f56 0x110c0c881c30f5a 0x28e407a80a10a22) (w 0x252c02a870f142a 0x222024c89d0e1a 0x252c50b89e90142 0x25f402b809a809b)) (q (w 0x18600b801100bf 0x24c00c802b0e8d 0x73c41e80d30d6e 0x6640d2802f1306) (w 0x18404d856b1936 0x27c426845f0702 0x200c39980a10022 0x29cc00b84430f5a))) (q (q (w 0x74453385e90f4a 0x70c3d58731048e 0xa4c24040198322 0x1f6401a804b076a) (w 0x51c02b825b0042 0x4403d89d512fa 0x6442f480170886 0x26c20186d28057)) (q (w 0x1414287802b0fde 0x201c539801909fe 0x2840578a670f4a 0x91c0e887ad1006) (w 0x6440e187ab0e62 0x1fbc0b880088033 0x1a5c6cc81828013 0x25ec17980091306)))))) (q (q (q (q (q (w 0x1440128019147e 0x294c3e48011048e 0x28440b80af1366 0x1eac39887ad1006) (w 0x273c4a581910386 0xa44e9400980aa 0x203402a80230012 0x3fa004c9990016)) (q (w 0x68c06c80470e7a 0x962f7825b0042 0x44001801b12d6 0x2bc3cf87a514e6) (w 0x7443d688030142 0x1cc411d8051002a 0xae0c881c30f56 0x25ea00cc019139d))) (q (q (w 0xac00c8a39004a 0x1e9453980110006 0x200c05080af0f3e 0x14400a81d10f5a) (w 0x70c3d587310476 0x1cfc01b40198322 0x87c0d9839d0f0e 0x272c0238ce11bbe)) (q (w 0xa451c84310bde 0x1440e880190522 0x4400180090476 0x299c40b80af0f3e) (w 0x15401187ab0e62 0x70c3d688030142 0x2c4a5880d0322 0x3ec02640099332)))) (q (q (q (w 0x4400484970156 0x2664005880d1296 0x660c881c28013 0x2f44e7849d00a5) (w 0x643d1885b0e2a 0x124004894b113a 0x266444e880d0016 0x68c03f837e8013)) (q (w 0x114090897d02b2 0xe1c22f84ff0a0a 0xc42be85ed0cae 0x5440a58395178e) (w 0x200c0508011020e 0x17a452987c90f5a 0x546d08a670322 0x1eac398824700a2))) (q (q (w 0x564a589b30032 0x117c51f84ff0089 0x123c33484411736 0x5408980cd072a) (w 0x52c1238da1033a 0x200c050810702a2 0x643d587310f5a 0x16c51d40159296)) (q (w 0x28fa00ac055002a 0xf2012c01100be 0x7406580ed1c5e 0x2ec05c83490462) (w 0x41c0a580250fde 0x544032880d0322 0x15ac0778594803b 0x123c07683af0cca))))) (q (q (q (q (w 0x5440a580cd130e 0x91c00e4025820e 0x540128017139e 0x8c3d28a73105e) (w 0x252c03d80550032 0x564cc800b101a 0x27ac00f85e70025 0x1c544e78001009e)) (q (w 0xec00c87ab14ce 0x54444e80110322 0x3cc00a894b0b92 0x22744cc800b0012) (w 0x264cc8d95101a 0x244cc870d0201 0x2608080088027 0x5638a805b0009))) (q (q (w 0x232c4cc80130012 0xe4cc889d0006 0x14fc03383c50901 0x30440c80830206) (w 0x53409e808d0896 0x1ec02881d10346 0x26403825b0322 0x2b402a8e2f1471)) (q (w 0x1c3400189990e1e 0x8400440139332 0x66667806c8013 0x35440bf81731da1) (w 0x142fa87ef0c96 0x17403980ad004e 0x2450c40058322 0x3ac4f5802d0062)))) (q (q (q (w 0x28fc4ea80070136 0x1cc12d85c5048e 0x1eac398819100ba 0x2a443d28a73002e) (w 0x3a003c2910022 0x5fc0b980d90252 0x1c3f7864b0bce 0x171400880ad000a)) (q (w 0x37c239400584b6 0x17bc06c838f015a 0x1714008825b000a 0x1c2fa8032802f) (w 0x17bc06c838f002e 0x1714056825b000a 0x16406894b0022 0x1e51f807112f9))) (q (q (w 0x9740a0838f01b1 0x5fc0b98983001e 0x192c2f380ad0032 0xd2408f40178fde) (w 0x177c3d7809d04fe 0x19846ef800f105a 0x11cc236838f165a 0x8343e485f5015a)) (q (w 0x171406e879d002e 0x1fbc32585e70322 0x102007c011048e 0x1eac533843100e6) (w 0x3c042841f00d6 0x192c00b80d50146 0x1400387ef0102 0x4c005894b0022))))))))) (q (q (q (w 0x20342e286330006 0x6a002c0431332 0x11c53987310012 0x1e743d287ab0136) (w 0x59450a825b0d62 0x8ec022897901ba 0x5c43580b10bce 0x28e43f785f50c96)) (q (w 0x440c880231476 0x2664005880d00aa 0xfc0018013015a 0x28e2003c00500b2) (w 0x252c07c8a3f0002 0x60098005000e 0x252c09c8a7d12f5 0x415c82cd0586))) (q (q (w 0x52000c0031332 0x3400089990026 0x274a000c9111332 0x6047800100ee) (w 0x1c544e7870d01b5 0x30c000c9990002 0x42c4cc80010e2e 0x390b12)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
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
  intro h58 h64 h66 h73 h81 h82 h96 h113 h116 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1089,Z4132,Z1089,Z1089⟩,(R u37 Z1912 37),Z2790⟩,⟨⟨(R u1 Z398 1),Z3902,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1317,Z2196,(R u57 Z3015 57)⟩,⟨⟨Z605,Z3976,Z605,Z605⟩,Z1475,Z2330,(R u64 Z3268 64)⟩,⟨⟨Z866,(R Z4050 u96 96),Z866,Z866⟩,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58),Z3483⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),Z4149,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u101 (R u71 Z1999 71) 101),Z2833⟩,⟨⟨Z459,Z3924,Z459,Z459⟩,Z1368,Z2228,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z665,Z3995,Z665,Z665⟩,Z1511,Z2367,Z3321⟩,⟨⟨Z921,(R Z4071 u96 96),Z921,Z921⟩,Z1735,(R (R Z2641 u113 113) u116 116),Z3534⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3821,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1196,Z4166,Z1196,Z1196⟩,Z2064,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z509,Z3942,Z509,Z509⟩,Z1398,Z2253,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z722 7),Z4015,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1544,Z2408,Z3359⟩,⟨⟨Z970,Z4089,Z970,Z970⟩,Z1818,Z2658,Z3611⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3866,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1245 57),(R Z2143 u58 58),(R u121 Z2937 121)⟩,⟨⟨Z564,Z3959,Z564,Z564⟩,Z1424,Z2271,(R u64 Z3218 64)⟩,⟨⟨Z771,Z4033,Z771,Z771⟩,Z1579,(R Z2482 u128 128),Z3434⟩,⟨⟨(R Z1021 u116 116),Z4107,(R Z1021 u116 116),(R Z1021 u116 116)⟩,(R Z1867 u116 116),(R u101 Z2736 101),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1098,Z4136,Z1098,Z1098⟩,(R u101 Z1934 101),Z2794⟩,⟨⟨Z443,Z3906,Z443,Z443⟩,(R Z1337 u122 122),Z2214,(R u121 Z3028 121)⟩,⟨⟨Z615,Z3981,Z615,Z615⟩,Z1498,Z2341,(R u64 Z3274 64)⟩,⟨⟨Z873,Z4056,Z873,Z873⟩,(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3506⟩⟩,⟨⟨⟨Z156,Z3780,Z156,Z156⟩,⟨(R u71 Z1169 71),Z4153,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2034,Z2843⟩,⟨⟨Z482,Z3929,Z482,Z482⟩,Z1379,Z2233,Z3105⟩,⟨⟨Z678,Z4000,Z678,Z678⟩,Z1515,Z2371,Z3327⟩,⟨⟨Z930,(R Z4075 u96 96),Z930,Z930⟩,(R Z1760 u66 66),(R Z2645 u116 116),Z3566⟩⟩,⟨⟨⟨Z264,Z3829,Z264,Z264⟩,Z1202,(R u57 Z2076 57),(R u57 Z2919 57)⟩,⟨⟨Z525,Z3946,Z525,Z525⟩,Z1402,Z2257,Z3158⟩,⟨⟨(R u71 Z739 71),Z4020,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1553,Z2420,Z3384⟩,⟨⟨Z980,Z4093,Z980,Z980⟩,Z1831,Z2662,Z3616⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3876,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 Z1254 57),Z2158,(R u121 Z2944 121)⟩,⟨⟨Z572,Z3963,Z572,Z572⟩,Z1434,(R u37 Z2285 37),Z3231⟩,⟨⟨Z780,Z4037,Z780,Z780⟩,Z1597,(R Z2487 u128 128),Z3443⟩,⟨⟨Z1032,Z4111,Z1032,Z1032⟩,(R u37 (R Z1888 u5 5) 37),Z2754,Z3661⟩⟩⟩,⟨⟨⟨⟨Z61,Z3746,Z61,Z61⟩,⟨(R Z1124 u82 82),Z4141,(R Z1124 u82 82),(R Z1124 u82 82)⟩,(R u101 Z1939 101),Z2802⟩,⟨⟨Z451,Z3913,Z451,Z451⟩,Z1341,Z2220,(R u121 Z3038 121)⟩,⟨⟨Z629,Z3986,Z629,Z629⟩,Z1502,Z2348,(R u64 Z3280 64)⟩,⟨⟨Z879,Z4060,Z879,Z879⟩,Z1723,Z2598,Z3512⟩⟩,⟨⟨⟨Z160,Z3786,Z160,Z160⟩,⟨(R u71 Z1175 71),Z4158,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2051,Z2858⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3933,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1390,Z2238,(R u57 Z3116 57)⟩,⟨⟨Z700,Z4005,Z700,Z700⟩,Z1519,Z2377,Z3335⟩,⟨⟨Z942,Z4079,Z942,Z942⟩,Z1773,Z2650,Z3572⟩⟩,⟨⟨⟨Z293,Z3839,Z293,Z293⟩,Z1221,(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨(R Z540 u73 73),Z3951,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1407,Z2261,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z746 71),Z4025,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1557,Z2435,Z3390⟩,⟨⟨Z992,Z4097,Z992,Z992⟩,Z1842,Z2667,Z3633⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3882,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1282 u73 73) u81 81),(R Z2168 u122 122),(R u57 Z3001 57)⟩,⟨⟨Z589,Z3967,Z589,Z589⟩,(R Z1441 u96 96),(R u101 Z2304 101),Z3256⟩,⟨⟨Z799,Z4042,Z799,Z799⟩,(R u64 Z1610 64),(R u57 Z2499 57),Z3452⟩,⟨⟨Z1051,Z4115,Z1051,Z1051⟩,(R u101 Z1898 101),Z2770,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z4145,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u37 (R u7 Z1973 7) 37),Z2817⟩,⟨⟨Z455,Z3920,Z455,Z455⟩,Z1363,Z2224,Z3052⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z3991,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1506,Z2359,(R u64 Z3284 64)⟩,⟨⟨Z883,(R Z4066 u96 96),Z883,Z883⟩,Z1728,Z2618,Z3521⟩⟩,⟨⟨⟨Z164,Z3801,Z164,Z164⟩,⟨Z1191,Z4162,Z1191,Z1191⟩,Z2056,(R u64 Z2879 64)⟩,⟨⟨Z499,Z3938,Z499,Z499⟩,Z1394,Z2243,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z710 7),Z4011,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1534,Z2394,Z3351⟩,⟨⟨Z961,Z4085,Z961,Z961⟩,Z1799,Z2654,Z3579⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3858,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1235,(R Z2138 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z548,Z3955,Z548,Z548⟩,Z1411,Z2266,(R Z3209 u122 122)⟩,⟨⟨Z758,Z4029,Z758,Z758⟩,Z1562,Z2462,Z3425⟩,⟨⟨Z1001,Z4102,Z1001,Z1001⟩,Z1849,(R u37 Z2712 37),Z3644⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3897,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1311 u58 58),Z2192,(R u57 Z3011 57)⟩,⟨⟨Z597,Z3972,Z597,Z597⟩,Z1447,(R u101 Z2317 101),(R Z3261 u128 128)⟩,⟨⟨(R u1 Z819 1),Z4046,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u64 Z1619 64),(R Z2562 u58 58),Z3463⟩,⟨⟨Z1076,Z4122,Z1076,Z1076⟩,Z1905,Z2781,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3713,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1092,Z4133,Z1092,Z1092⟩,(R u37 Z1913 37),Z2791⟩,⟨⟨Z410,Z3903,Z410,Z410⟩,Z1320,Z2197,Z3024⟩,⟨⟨Z606,Z3977,Z606,Z606⟩,Z1476,Z2335,(R u64 Z3271 64)⟩,⟨⟨Z868,Z4052,Z868,Z868⟩,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),Z4150,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u101 (R u71 Z2000 71) 101),Z2834⟩,⟨⟨Z460,Z3925,Z460,Z460⟩,Z1369,Z2230,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z673,Z3996,Z673,Z673⟩,Z1512,Z2368,Z3322⟩,⟨⟨Z922,(R Z4072 u96 96),Z922,Z922⟩,Z1749,(R (R Z2642 u113 113) u116 116),Z3545⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3823,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1197,Z4167,Z1197,Z1197⟩,(R u57 Z2067 57),(R Z2909 u128 128)⟩,⟨⟨Z512,Z3943,Z512,Z512⟩,Z1399,Z2254,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z723 7),Z4017,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1545,Z2411,Z3372⟩,⟨⟨Z971,Z4090,Z971,Z971⟩,Z1822,Z2659,Z3613⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3868,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1248 57),Z2145,(R u121 Z2938 121)⟩,⟨⟨Z569,Z3960,Z569,Z569⟩,Z1428,Z2273,(R u64 Z3219 64)⟩,⟨⟨Z775,Z4034,Z775,Z775⟩,Z1592,(R Z2484 u128 128),Z3436⟩,⟨⟨Z1023,Z4108,Z1023,Z1023⟩,(R Z1868 u116 116),(R u101 Z2742 101),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1100,Z4137,Z1100,Z1100⟩,(R u101 Z1935 101),Z2796⟩,⟨⟨Z444,Z3908,Z444,Z444⟩,(R (R Z1338 u82 82) u122 122),Z2217,(R u121 Z3029 121)⟩,⟨⟨(R Z621 u5 5),Z3982,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1499,Z2342,(R u64 Z3276 64)⟩,⟨⟨Z875,Z4057,Z875,Z875⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3508⟩⟩,⟨⟨⟨Z157,Z3782,Z157,Z157⟩,⟨(R u71 Z1171 71),Z4154,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2035,Z2850⟩,⟨⟨Z485,Z3930,Z485,Z485⟩,Z1384,Z2234,(R u57 Z3110 57)⟩,⟨⟨Z684,Z4001,Z684,Z684⟩,Z1516,Z2372,Z3328⟩,⟨⟨Z932,(R Z4076 u96 96),Z932,Z932⟩,(R Z1761 u66 66),(R Z2646 u113 113),Z3568⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3830,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1205,(R u57 Z2080 57),(R u57 Z2920 57)⟩,⟨⟨Z526,Z3947,Z526,Z526⟩,Z1404,Z2258,(R u64 Z3160 64)⟩,⟨⟨(R u71 Z740 71),Z4021,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1554,Z2427,Z3385⟩,⟨⟨Z982,Z4094,Z982,Z982⟩,Z1834,Z2663,Z3619⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3877,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 Z1265 121),(R Z2164 u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z575,Z3964,Z575,Z575⟩,Z1435,(R u37 Z2287 37),Z3237⟩,⟨⟨Z788,Z4038,Z788,Z788⟩,Z1598,(R u57 Z2490 57),Z3445⟩,⟨⟨Z1041,Z4112,Z1041,Z1041⟩,(R u101 Z1890 101),Z2760,Z3663⟩⟩⟩,⟨⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨(R Z1128 u82 82),Z4142,(R Z1128 u82 82),(R Z1128 u82 82)⟩,(R u101 Z1941 101),Z2804⟩,⟨⟨Z452,Z3914,Z452,Z452⟩,Z1358,Z2221,(R u121 Z3039 121)⟩,⟨⟨Z635,Z3987,Z635,Z635⟩,Z1503,Z2353,(R u64 Z3281 64)⟩,⟨⟨Z880,Z4061,Z880,Z880⟩,Z1724,Z2604,Z3514⟩⟩,⟨⟨⟨Z161,Z3789,Z161,Z161⟩,⟨Z1182,Z4159,Z1182,Z1182⟩,Z2053,Z2859⟩,⟨⟨Z493,Z3934,Z493,Z493⟩,Z1391,Z2239,(R u57 Z3118 57)⟩,⟨⟨Z701,Z4008,Z701,Z701⟩,Z1531,Z2382,Z3337⟩,⟨⟨Z943,Z4080,Z943,Z943⟩,Z1787,Z2651,Z3574⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3841,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1224,(R Z2112 u73 73),(R u57 Z2924 57)⟩,⟨⟨(R Z541 u73 73),Z3952,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1408,Z2262,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u71 Z748 71),Z4026,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1558,Z2437,Z3401⟩,⟨⟨Z994,Z4098,Z994,Z994⟩,Z1843,Z2700,Z3635⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3886,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1288,(R Z2169 u122 122),(R u57 Z3002 57)⟩,⟨⟨Z594,Z3968,Z594,Z594⟩,(R Z1442 u96 96),(R u101 Z2307 101),(R Z3258 u128 128)⟩,⟨⟨Z802,Z4043,Z802,Z802⟩,(R u64 Z1613 64),(R u57 Z2503 57),Z3454⟩,⟨⟨Z1058,Z4116,Z1058,Z1058⟩,(R u101 Z1899 101),Z2772,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3758,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z4146,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u37 (R u7 Z1974 7) 37),Z2819⟩,⟨⟨Z456,Z3921,Z456,Z456⟩,Z1364,Z2225,(R u64 Z3058 64)⟩,⟨⟨Z652,Z3992,Z652,Z652⟩,Z1507,Z2361,Z3317⟩,⟨⟨Z884,(R Z4067 u96 96),Z884,Z884⟩,Z1729,Z2619,Z3524⟩⟩,⟨⟨⟨Z185,Z3808,Z185,Z185⟩,⟨Z1193,Z4163,Z1193,Z1193⟩,Z2057,Z2882⟩,⟨⟨Z500,Z3939,Z500,Z500⟩,Z1395,Z2250,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z713 7),Z4012,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1535,Z2395,Z3352⟩,⟨⟨(R Z964 u81 81),Z4086,(R Z964 u81 81),(R Z964 u81 81)⟩,Z1813,Z2655,Z3589⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3859,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1239 57),(R Z2140 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z551,Z3956,Z551,Z551⟩,Z1412,Z2267,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z759,Z4030,Z759,Z759⟩,Z1563,Z2463,Z3427⟩,⟨⟨(R (R Z1018 u82 82) u116 116),Z4103,(R (R Z1018 u82 82) u116 116),(R (R Z1018 u82 82) u116 116)⟩,Z1855,(R u37 Z2719 37),Z3645⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3898,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1312 u58 58),Z2193,(R u57 Z3012 57)⟩,⟨⟨Z598,Z3973,Z598,Z598⟩,Z1469,(R u101 Z2320 101),(R Z3262 u128 128)⟩,⟨⟨(R u1 Z823 1),Z4047,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u64 Z1624 64),(R Z2563 u58 58),Z3467⟩,⟨⟨Z1077,Z4124,Z1077,Z1077⟩,(R u37 Z1908 37),Z2783,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3715,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨Z1095,Z4134,Z1095,Z1095⟩,(R u101 Z1932 101),Z2792⟩,⟨⟨Z440,Z3904,Z440,Z440⟩,Z1326,Z2201,(R u121 Z3026 121)⟩,⟨⟨Z609,Z3978,Z609,Z609⟩,Z1495,Z2336,(R u64 Z3272 64)⟩,⟨⟨Z869,Z4053,Z869,Z869⟩,(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3501⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨(R u71 Z1163 71),Z4151,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2011,Z2837⟩,⟨⟨Z478,Z3926,Z478,Z478⟩,Z1372,Z2231,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z675,Z3997,Z675,Z675⟩,Z1513,Z2369,Z3324⟩,⟨⟨Z924,(R Z4073 u96 96),Z924,Z924⟩,Z1752,(R (R Z2643 u113 113) u116 116),Z3563⟩⟩,⟨⟨⟨Z247,Z3824,Z247,Z247⟩,Z1199,(R u57 Z2070 57),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z515,Z3944,Z515,Z515⟩,Z1400,Z2255,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z725 7),Z4018,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1546,Z2414,Z3380⟩,⟨⟨Z973,Z4091,Z973,Z973⟩,Z1827,Z2660,Z3614⟩⟩,⟨⟨⟨Z334,Z3873,Z334,Z334⟩,(R u57 Z1250 57),Z2154,(R u121 Z2940 121)⟩,⟨⟨Z570,Z3961,Z570,Z570⟩,Z1429,Z2276,(R u64 Z3220 64)⟩,⟨⟨Z776,(R Z4035 u96 96),Z776,Z776⟩,Z1594,(R Z2485 u128 128),Z3437⟩,⟨⟨Z1025,Z4109,Z1025,Z1025⟩,(R Z1869 u116 116),(R Z2748 u113 113),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,Z4138,Z1102,Z1102⟩,(R u101 Z1936 101),Z2797⟩,⟨⟨Z446,(R Z3909 u96 96),Z446,Z446⟩,(R (R Z1339 u82 82) u122 122),Z2218,(R u121 Z3036 121)⟩,⟨⟨(R Z625 u5 5),(R Z3984 u96 96),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1500,Z2346,(R u64 Z3277 64)⟩,⟨⟨Z877,Z4058,Z877,Z877⟩,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3509⟩⟩,⟨⟨⟨Z158,Z3783,Z158,Z158⟩,⟨(R u71 Z1172 71),Z4155,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2048,Z2855⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3931,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1388,Z2236,(R u57 Z3111 57)⟩,⟨⟨Z685,(R Z4002 u96 96),Z685,Z685⟩,Z1517,Z2374,Z3331⟩,⟨⟨Z935,(R Z4077 u96 96),Z935,Z935⟩,(R Z1763 u66 66),Z2648,Z3569⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3833,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1212,(R u121 Z2093 121),(R u57 Z2921 57)⟩,⟨⟨Z529,Z3948,Z529,Z529⟩,Z1405,Z2259,(R u64 Z3161 64)⟩,⟨⟨(R u71 Z742 71),Z4022,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1555,Z2430,Z3386⟩,⟨⟨Z989,Z4095,Z989,Z989⟩,Z1839,Z2665,Z3620⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3879,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1268 121),(R Z2166 u122 122),Z2999⟩,⟨⟨Z583,(R Z3965 u96 96),Z583,Z583⟩,Z1436,(R u37 Z2291 37),Z3254⟩,⟨⟨Z791,Z4039,Z791,Z791⟩,(R Z1600 u96 96),(R u57 Z2493 57),Z3446⟩,⟨⟨(R Z1044 u5 5),Z4113,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u101 Z1891 101),Z2765,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3753,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,Z4143,Z1129,Z1129⟩,(R u37 (R u7 Z1962 7) 37),Z2806⟩,⟨⟨Z453,Z3916,Z453,Z453⟩,Z1360,Z2222,(R u121 Z3040 121)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z3988,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1504,Z2356,(R u64 Z3282 64)⟩,⟨⟨Z881,Z4063,Z881,Z881⟩,Z1726,Z2615,Z3515⟩⟩,⟨⟨⟨Z162,Z3791,Z162,Z162⟩,⟨Z1184,Z4160,Z1184,Z1184⟩,Z2054,Z2862⟩,⟨⟨Z496,Z3935,Z496,Z496⟩,Z1392,Z2241,(R u57 Z3123 57)⟩,⟨⟨Z702,Z4009,Z702,Z702⟩,Z1532,Z2388,Z3338⟩,⟨⟨Z948,Z4083,Z948,Z948⟩,Z1788,Z2652,Z3577⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3854,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1227,Z2117,(R u57 Z2925 57)⟩,⟨⟨Z546,Z3953,Z546,Z546⟩,Z1409,Z2263,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z749 71),Z4027,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1559,Z2439,Z3408⟩,⟨⟨Z995,Z4099,Z995,Z995⟩,Z1844,(R u37 Z2703 37),Z3641⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3895,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1309,Z2170,(R u57 Z3003 57)⟩,⟨⟨Z595,Z3969,Z595,Z595⟩,(R Z1443 u96 96),(R u101 Z2310 101),(R Z3259 u128 128)⟩,⟨⟨(R Z805 u96 96),Z4044,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u64 Z1615 64),Z2541,Z3456⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z4118,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,(R u101 Z1901 101),Z2777,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3759,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),Z4147,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u101 (R u71 Z1988 71) 101),Z2824⟩,⟨⟨Z457,Z3922,Z457,Z457⟩,Z1365,Z2226,(R Z3076 u58 58)⟩,⟨⟨Z659,Z3993,Z659,Z659⟩,Z1509,Z2365,Z3318⟩,⟨⟨Z917,(R Z4068 u96 96),Z917,Z917⟩,Z1732,Z2620,Z3530⟩⟩,⟨⟨⟨Z186,Z3816,Z186,Z186⟩,⟨Z1194,Z4164,Z1194,Z1194⟩,Z2059,Z2888⟩,⟨⟨Z503,Z3940,Z503,Z503⟩,Z1396,Z2251,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z716 7),Z4013,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1536,Z2401,Z3353⟩,⟨⟨(R Z966 u81 81),Z4087,(R Z966 u81 81),(R Z966 u81 81)⟩,Z1814,Z2656,Z3591⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3861,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1242 57),(R Z2141 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z553,Z3957,Z553,Z553⟩,Z1413,Z2268,Z3211⟩,⟨⟨Z764,Z4031,Z764,Z764⟩,Z1564,Z2466,Z3432⟩,⟨⟨(R (R Z1019 u82 82) u116 116),Z4105,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R Z1865 u116 116),Z2722,Z3651⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3899,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1313 u58 58),Z2194,(R u57 Z3013 57)⟩,⟨⟨Z599,Z3974,Z599,Z599⟩,Z1470,Z2325,(R u64 Z3265 64)⟩,⟨⟨(R u1 Z830 1),Z4048,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u64 Z1626 64),(R Z2565 u58 58),Z3469⟩,⟨⟨Z1079,Z4126,Z1079,Z1079⟩,(R u37 Z1910 37),Z2784,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1097,Z4135,Z1097,Z1097⟩,(R u101 Z1933 101),Z2793⟩,⟨⟨Z441,Z3905,Z441,Z441⟩,(R (R Z1336 u82 82) u122 122),Z2203,(R u121 Z3027 121)⟩,⟨⟨Z611,Z3980,Z611,Z611⟩,Z1496,Z2340,(R u64 Z3273 64)⟩,⟨⟨Z871,Z4055,Z871,Z871⟩,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3505⟩⟩,⟨⟨⟨Z155,Z3778,Z155,Z155⟩,⟨(R u71 Z1167 71),Z4152,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2029,Z2841⟩,⟨⟨Z479,Z3928,Z479,Z479⟩,Z1373,Z2232,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z677,Z3999,Z677,Z677⟩,Z1514,Z2370,Z3325⟩,⟨⟨Z926,(R Z4074 u96 96),Z926,Z926⟩,Z1755,(R (R Z2644 u113 113) u116 116),Z3564⟩⟩,⟨⟨⟨Z261,Z3825,Z261,Z261⟩,Z1200,(R u57 Z2074 57),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z519,(R Z3945 u96 96),Z519,Z519⟩,Z1401,Z2256,(R u121 Z3149 121)⟩,⟨⟨Z728,(R Z4019 u96 96),Z728,Z728⟩,(R Z1547 u96 96),Z2418,Z3382⟩,⟨⟨Z977,Z4092,Z977,Z977⟩,Z1828,Z2661,Z3615⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3875,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1251 57),Z2156,(R u121 Z2941 121)⟩,⟨⟨Z571,Z3962,Z571,Z571⟩,Z1430,(R u37 Z2278 37),(R u64 Z3221 64)⟩,⟨⟨Z777,Z4036,Z777,Z777⟩,Z1595,(R Z2486 u128 128),Z3439⟩,⟨⟨Z1028,Z4110,Z1028,Z1028⟩,(R Z1870 u116 116),Z2753,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1104,Z4140,Z1104,Z1104⟩,(R u101 Z1937 101),Z2799⟩,⟨⟨Z450,(R Z3910 u96 96),Z450,Z450⟩,(R (R Z1340 u82 82) u122 122),Z2219,(R u121 Z3037 121)⟩,⟨⟨Z628,Z3985,Z628,Z628⟩,Z1501,Z2347,(R u64 Z3279 64)⟩,⟨⟨Z878,Z4059,Z878,Z878⟩,Z1712,Z2594,Z3510⟩⟩,⟨⟨⟨Z159,Z3784,Z159,Z159⟩,⟨(R u71 Z1174 71),Z4156,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2049,Z2856⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3932,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1389,Z2237,(R u57 Z3112 57)⟩,⟨⟨Z690,Z4004,Z690,Z690⟩,Z1518,Z2375,Z3333⟩,⟨⟨Z938,(R Z4078 u96 96),Z938,Z938⟩,Z1765,Z2649,Z3570⟩⟩,⟨⟨⟨Z287,Z3835,Z287,Z287⟩,Z1215,(R u121 Z2096 121),(R u57 Z2922 57)⟩,⟨⟨Z538,Z3949,Z538,Z538⟩,Z1406,Z2260,(R u64 Z3172 64)⟩,⟨⟨(R u71 Z745 71),Z4023,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1556,Z2432,Z3388⟩,⟨⟨Z991,Z4096,Z991,Z991⟩,Z1840,Z2666,Z3632⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3881,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1274 121),(R Z2167 u122 122),(R u57 Z3000 57)⟩,⟨⟨Z584,Z3966,Z584,Z584⟩,Z1440,(R u37 Z2294 37),Z3255⟩,⟨⟨Z797,Z4041,Z797,Z797⟩,(R Z1603 u96 96),(R u57 Z2497 57),Z3449⟩,⟨⟨(R Z1046 u5 5),Z4114,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1892 101),Z2766,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),Z4144,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u37 (R u7 Z1971 7) 37),Z2811⟩,⟨⟨Z454,Z3919,Z454,Z454⟩,Z1362,Z2223,(R u121 Z3041 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3990,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1505,Z2358,(R u64 Z3283 64)⟩,⟨⟨Z882,(R Z4065 u96 96),Z882,Z882⟩,Z1727,Z2616,Z3519⟩⟩,⟨⟨⟨Z163,Z3792,Z163,Z163⟩,⟨Z1187,Z4161,Z1187,Z1187⟩,Z2055,(R u64 Z2877 64)⟩,⟨⟨Z497,Z3936,Z497,Z497⟩,Z1393,Z2242,(R u57 Z3124 57)⟩,⟨⟨Z704,Z4010,Z704,Z704⟩,Z1533,Z2389,Z3339⟩,⟨⟨Z952,Z4084,Z952,Z952⟩,Z1791,Z2653,Z3578⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3857,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1229 u96 96),Z2126,(R u57 Z2926 57)⟩,⟨⟨Z547,Z3954,Z547,Z547⟩,Z1410,Z2265,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u71 Z751 71),Z4028,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1560,Z2457,Z3424⟩,⟨⟨Z996,Z4100,Z996,Z996⟩,Z1846,(R u37 Z2710 37),Z3642⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3896,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1310 u58 58),Z2191,(R u57 Z3010 57)⟩,⟨⟨Z596,Z3971,Z596,Z596⟩,(R Z1446 u96 96),(R u101 Z2311 101),(R Z3260 u128 128)⟩,⟨⟨(R Z808 u96 96),Z4045,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u64 Z1616 64),Z2547,Z3458⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z4120,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u101 (R Z1904 u69 69) 101),Z2780,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),Z4148,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u101 (R u71 Z1997 71) 101),Z2830⟩,⟨⟨Z458,Z3923,Z458,Z458⟩,Z1366,Z2227,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z663,Z3994,Z663,Z663⟩,Z1510,Z2366,Z3319⟩,⟨⟨Z919,(R Z4070 u96 96),Z919,Z919⟩,Z1734,Z2639,Z3531⟩⟩,⟨⟨⟨Z187,Z3818,Z187,Z187⟩,⟨Z1195,Z4165,Z1195,Z1195⟩,Z2060,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z506,Z3941,Z506,Z506⟩,Z1397,Z2252,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z720 7),Z4014,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1543,Z2406,Z3357⟩,⟨⟨(R Z969 u81 81),Z4088,(R Z969 u81 81),(R Z969 u81 81)⟩,Z1817,Z2657,Z3610⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3863,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1244 57),(R Z2142 u58 58),(R u121 Z2935 121)⟩,⟨⟨Z557,Z3958,Z557,Z557⟩,Z1423,Z2269,(R u64 Z3214 64)⟩,⟨⟨Z770,Z4032,Z770,Z770⟩,Z1566,Z2472,Z3433⟩,⟨⟨(R (R Z1020 u82 82) u116 116),Z4106,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,Z1866,(R u101 Z2729 101),Z3652⟩⟩,⟨⟨⟨Z386,Z3900,Z386,Z386⟩,(R Z1314 u58 58),Z2195,(R u57 Z3014 57)⟩,⟨⟨Z602,Z3975,Z602,Z602⟩,Z1472,Z2329,(R u64 Z3267 64)⟩,⟨⟨Z833,Z4049,Z833,Z833⟩,Z1627,(R Z2566 u58 58),Z3477⟩,⟨⟨Z1083,Z4128,Z1083,Z1083⟩,(R u37 Z1911 37),Z2788,Z3710⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
