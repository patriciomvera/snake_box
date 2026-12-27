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
private def s2320383 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1613893) (lf 17114800375) (lf 138552827412566)) (node (lf 119307817394325) (lf 1761367) (lf 3522841) (lf 119307817394325)) (node (lf 22542605918217) (lf 53332690034775) (lf 11275395112) (lf 22542605918217)) (node (lf 8120623145) (lf 62129722712109) (lf 13893009460) (lf 8120623145))) (node (node (lf 92919001391241) (lf 99135754527527676485861384) (lf 8523849851) (lf 92919001391241)) (node (lf 6936696433977169445004) (lf 53332287332377) (lf 3408201) (lf 6936696433977169445004)) (node (lf 12819226795) (lf 123710025212065) (lf 15033491552) (lf 12819226795)) (node (lf 33539064438813) (lf 8855504637150434525356) (lf 125356540198966) (lf 33539064438813))) (node (node (lf 927837191354318982) (lf 15906480269) (lf 139104999932092) (lf 927837191354318982)) (node (lf 123705863954585) (lf 136903762026649) (lf 3359067) (lf 123705863954585)) (node (lf 16174686353) (lf 13134550210374361710628) (lf 109961363914776) (lf 16174686353)) (node (lf 16980091053) (lf 132507192107217) (lf 14362894422) (lf 16980091053))) (node (node (lf 116558702772373) (lf 6107603027) (lf 8523751521) (lf 116558702772373)) (node (lf 29140078338053) (lf 68725987057749) (lf 3359091) (lf 29140078338053)) (node (lf 12617949332) (lf 66527500755045) (lf 13087604776) (lf 12617949332)) (node (lf 140200551866543) (lf 2056439) (lf 131954818023496) (lf 140200551866543)))) (node (node (node (lf 188423) (lf 55530236715013) (lf 17114783975) (lf 138553766936676)) (node (lf 972861642219094152) (lf 103367511432038939215052822) (lf 3522857) (lf 972861642219094152)) (node (lf 11812544678) (lf 140202833862875) (lf 12214919222) (lf 11812544678)) (node (lf 8120606745) (lf 62129722466349) (lf 131953475846196) (lf 8120606745))) (node (node (lf 900803498022609030) (lf 1794253) (lf 17114833147) (lf 900803498022609030)) (node (lf 10805829787) (lf 136903762043093) (lf 3342667) (lf 10805829787)) (node (lf 1450033) (lf 123709622460577) (lf 16107233392) (lf 1450033)) (node (lf 68723570810909) (lf 69826572574823) (lf 138550679928886) (lf 68723570810909))) (node (node (lf 11879587985) (lf 1958095) (lf 115457101795695841518534718) (lf 11879587985)) (node (lf 15100813469) (lf 136903761928345) (lf 3424613) (lf 15100813469)) (node (lf 3959857203) (lf 1933541) (lf 136349643374616) (lf 3959857203)) (node (lf 1564735) (lf 132507124990160) (lf 15436636262) (lf 1564735))) (node (node (lf 47832447000599) (lf 14430150867) (lf 8121098337) (lf 47832447000599)) (node (lf 1368103) (lf 68725718556701) (lf 3252619) (lf 1368103)) (node (lf 30239992635415) (lf 62129454243881) (lf 125355600674856) (lf 30239992635415)) (node (lf 12819341489) (lf 2056371) (lf 14227767375) (lf 12819341489)))) (node (node (node (lf 1237127) (lf 954875284611965122) (lf 16577650871) (lf 138555109113976)) (node (lf 50031738724379) (lf 48934106603593) (lf 3506485) (lf 50031738724379)) (node (lf 32438613270563) (lf 140202699579551) (lf 13422362631) (lf 32438613270563)) (node (lf 9224227824150620029098) (lf 132507057873125) (lf 102266795671606) (lf 9224227824150620029098))) (node (node (lf 9961593105864873607174) (lf 1925339) (lf 17114816747) (lf 9961593105864873607174)) (node (lf 10671579287) (lf 136903762043081) (lf 3473749) (lf 10671579287)) (node (lf 132503030849705) (lf 1013430876934635680) (lf 17046683655) (lf 132503030849705)) (node (lf 12685107357) (lf 140203773485287) (lf 125356808634426) (lf 12685107357))) (node (node (lf 29139004465171) (lf 53331750363153) (lf 1148555360443547838) (lf 29139004465171)) (node (lf 15100813457) (lf 14967087323) (lf 3359079) (lf 15100813457)) (node (lf 12550840499) (lf 108203214782563847118798918) (lf 100066027552796) (lf 12550840499)) (node (lf 12819325087) (lf 132506990543024) (lf 16912449603) (lf 12819325087))) (node (node (lf 118208171548823) (lf 12544200349672429731860) (lf 3350935) (lf 118208171548823)) (node (lf 56628540203047) (lf 139103053766813) (lf 3441021) (lf 56628540203047)) (node (lf 1107989974220161190) (lf 62129454227497) (lf 139649252048936) (lf 1107989974220161190)) (node (lf 12752126112) (lf 8121147495) (lf 125358553464916) (lf 12752126112)))) (node (node (node (lf 40133852209157) (lf 1646665) (lf 16712122584) (lf 40133852209157)) (node (lf 85837127663781805736230924) (lf 66526426882121) (lf 3522871) (lf 85837127663781805736230924)) (node (lf 90673421238059478307602444) (lf 53332690051153) (lf 14227767303) (lf 90673421238059478307602444)) (node (lf 1548349) (lf 132507057823949) (lf 13893025846) (lf 1548349))) (node (node (lf 1302663) (lf 15906513101) (lf 2072701) (lf 1302663)) (node (lf 8191210140627843104918) (lf 136904298930389) (lf 3408215) (lf 8191210140627843104918)) (node (lf 11879686289) (lf 1876069) (lf 100065759117336) (lf 11879686289)) (node (lf 12685058221) (lf 1974385) (lf 1695939) (lf 12685058221))) (node (node (lf 46732801155093) (lf 8265082710607389065360) (lf 8523849841) (lf 46732801155093)) (node (lf 55528894275619) (lf 1810525) (lf 3539303) (lf 55528894275619)) (node (lf 11363464594523139899412) (lf 108203214782563297027211302) (lf 138548935098396) (lf 11363464594523139899412)) (node (lf 17114325175) (lf 811091) (lf 116561655005256) (lf 17114325175))) (node (node (lf 1253401) (lf 119311307415701) (lf 3547567) (lf 1253401)) (node (lf 127005875364007) (lf 139103053717661) (lf 3506559) (lf 127005875364007)) (node (lf 3691421737) (lf 16040960235) (lf 139649520484396) (lf 3691421737)) (node (lf 811075) (lf 8523800631) (lf 138552693194836) (lf 811075))))) (node (node (node (node (lf 1589382) (lf 55530505183301) (lf 16712130791) (lf 138553498501216)) (node (lf 119307817394313) (lf 103367511432038939215151174) (lf 3522845) (lf 119307817394313)) (node (lf 89464347790445215167578120) (lf 69825498701915) (lf 11543830572) (lf 89464347790445215167578120)) (node (lf 8120623129) (lf 68726792478821) (lf 116560312827956) (lf 8120623129))) (node (node (lf 110511187435657) (lf 119311039013001) (lf 8389615675) (lf 110511187435657)) (node (lf 8117414157133615939724) (lf 66526426865737) (lf 3457353) (lf 8117414157133615939724)) (node (lf 12819226791) (lf 123710025179297) (lf 15301640199) (lf 12819226791)) (node (lf 68723570860077) (lf 9298226494919463764140) (lf 126456051843126) (lf 68723570860077))) (node (node (lf 11879456909) (lf 1712335) (lf 1139548160517701820) (lf 11879456909)) (node (lf 15100813471) (lf 136904298930377) (lf 3514795) (lf 15100813471)) (node (lf 8855234388183685070992) (lf 13134568224772871192612) (lf 116558433779736) (lf 8855234388183685070992)) (node (lf 16980091037) (lf 132507192107185) (lf 15033983072) (lf 16980091037))) (node (node (lf 116560313417877) (lf 5704933395) (lf 8389599345) (lf 116560313417877)) (node (lf 55528894341157) (lf 53332555767837) (lf 3391859) (lf 55528894341157)) (node (lf 1499191) (lf 57731273498697) (lf 109962437656616) (lf 1499191)) (node (lf 140200551833775) (lf 2023635) (lf 136352864600136) (lf 140200551833775)))) (node (node (node (lf 319495) (lf 55531042086981) (lf 17114783959) (lf 139653278580836)) (node (lf 972865490711134344) (lf 9076770979996205891734) (lf 3522861) (lf 972865490711134344)) (node (lf 11342758024) (lf 140202833862871) (lf 12483354682) (lf 11342758024)) (node (lf 8120508441) (lf 68726792429645) (lf 136351522422836) (lf 8120508441))) (node (node (lf 900812294115631238) (lf 1925325) (lf 16980599019) (lf 900812294115631238)) (node (lf 10805829783) (lf 119311441764505) (lf 3375445) (lf 10805829783)) (node (lf 62125695672361) (lf 1013431976714764448) (lf 16643981319) (lf 62125695672361)) (node (lf 68723570745373) (lf 69826438291503) (lf 139650191573046) (lf 68723570745373))) (node (node (lf 14027071633) (lf 53331750395977) (lf 140203773386943) (lf 14027071633)) (node (lf 10805780625) (lf 8265118743802991411352) (lf 3457381) (lf 10805780625)) (node (lf 3959873587) (lf 1876164) (lf 138548666662936) (lf 3959873587)) (node (lf 69823216705591) (lf 132507124990128) (lf 16107724912) (lf 69823216705591))) (node (node (lf 47832446984211) (lf 14698586323) (lf 3195139) (lf 47832446984211)) (node (lf 56627600613411) (lf 123709890978005) (lf 3449251) (lf 56627600613411)) (node (lf 93696104730988573316399126) (lf 57731273269289) (lf 126455112319016) (lf 93696104730988573316399126)) (node (lf 12819341473) (lf 1728691) (lf 14228774996) (lf 12819341473)))) (node (node (node (lf 1368199) (lf 1026932878649893058) (lf 2039929) (lf 139654620758136)) (node (lf 119857371906203) (lf 66526426882133) (lf 3522869) (lf 119857371906203)) (node (lf 58827831877675) (lf 8265145767599913156766) (lf 13422878792) (lf 58827831877675)) (node (lf 9224227824150620029082) (lf 139104396091627) (lf 13087719478) (lf 9224227824150620029082))) (node (node (lf 1187975) (lf 1053962173398220994) (lf 17114816731) (lf 1187975)) (node (lf 14966579355) (lf 119311441666201) (lf 3490133) (lf 14966579355)) (node (lf 16174686383) (lf 6913040483) (lf 17046757502) (lf 16174686383)) (node (lf 16980091067) (lf 140203773452463) (lf 13422362691) (lf 16980091067))) (node (node (lf 15944596496389) (lf 62127843385361) (lf 1148555359906676926) (lf 15944596496389)) (node (lf 8264866511433774596240) (lf 14832853203) (lf 3408231) (lf 8264866511433774596240)) (node (lf 12550856883) (lf 108203214782563847118798886) (lf 13087506460) (lf 12550856883)) (node (lf 17114325179) (lf 1007715) (lf 16913031292) (lf 17114325179))) (node (node (lf 118209782161559) (lf 12544182333624451366932) (lf 3449251) (lf 118209782161559)) (node (lf 100617059377319) (lf 139103322218709) (lf 3473789) (lf 100617059377319)) (node (lf 1107989974220161174) (lf 66527500738601) (lf 100067101294636) (lf 1107989974220161174)) (node (lf 12617908384) (lf 8121147447) (lf 126458065109076) (lf 12617908384)))) (node (node (node (lf 40134925950981) (lf 99135754527527676485877828) (lf 16712122584) (lf 40134925950981)) (node (lf 121508719730843) (lf 48934106505241) (lf 3359035) (lf 121508719730843)) (node (lf 11879702695) (lf 6510338129) (lf 14228185172) (lf 11879702695)) (node (lf 33539064504365) (lf 139104396091597) (lf 116560447045686) (lf 33539064504365))) (node (node (lf 1433735) (lf 14832738501) (lf 14020088513050138345532) (lf 1433735)) (node (lf 53328528777241) (lf 123709622493337) (lf 3473751) (lf 53328528777241)) (node (lf 16174686381) (lf 59930162520101) (lf 102264782405656) (lf 16174686381)) (node (lf 12685058205) (lf 62129856946257) (lf 14227767363) (lf 12685058205))) (node (node (lf 46732801187861) (lf 8855378520966094717072) (lf 8523849825) (lf 46732801187861)) (node (lf 29140078370853) (lf 53332555817045) (lf 3441003) (lf 29140078370853)) (node (lf 12617949362) (lf 135255904018630) (lf 139648446742556) (lf 12617949362)) (node (lf 17114325167) (lf 811059) (lf 117661166649416) (lf 17114325167))) (node (node (lf 13745439023113) (lf 990910679573217476) (lf 3211535) (lf 13745439023113)) (node (lf 1035923583082487942) (lf 8265136760400524181660) (lf 10200743943) (lf 1035923583082487942)) (node (lf 3691421721) (lf 15906726059) (lf 100067638165556) (lf 3691421721)) (node (lf 1614019) (lf 7986798679) (lf 139652204838996) (lf 1614019))))) (node (node (node (node (lf 78582687194285503361908741) (lf 55531042054213) (lf 16712130775) (lf 131956697071716)) (node (lf 720660063086346376) (lf 103367511432038939215151126) (lf 3391779) (lf 720660063086346376)) (node (lf 97318121824393) (lf 69825498701911) (lf 12080701492) (lf 97318121824393)) (node (lf 3557105689) (lf 68727060930661) (lf 117659824472116) (lf 3557105689))) (node (node (lf 110512261177481) (lf 972888033719779464) (lf 8523833403) (lf 110512261177481)) (node (lf 8117414157133615890572) (lf 48933972287513) (lf 3490121) (lf 8117414157133615890572)) (node (lf 16040452263) (lf 123710025113761) (lf 15301927012) (lf 16040452263)) (node (lf 33538661785629) (lf 1957999) (lf 131953610063926) (lf 33538661785629))) (node (node (lf 10805715081) (lf 1695943) (lf 139104060407996) (lf 10805715081)) (node (lf 10805813401) (lf 123709622395033) (lf 3375461) (lf 10805813401)) (node (lf 1466419) (lf 13134568226422339960868) (lf 117657945423896) (lf 1466419)) (node (lf 139100905971885) (lf 132507191877809) (lf 15301640259) (lf 139100905971885))) (node (node (lf 1237015) (lf 6107619411) (lf 8389599329) (lf 1237015)) (node (lf 55528357404677) (lf 68725987057693) (lf 3424627) (lf 55528357404677)) (node (lf 4228309031) (lf 57731273498665) (lf 116559507521576) (lf 4228309031)) (node (lf 140200551833759) (lf 2023603) (lf 138551887888456) (lf 140200551833759)))) (node (node (node (lf 581639) (lf 55531042021381) (lf 17114783927) (lf 136355548954736)) (node (lf 972865490711117960) (lf 1777753) (lf 3424565) (lf 972865490711117960)) (node (lf 96768366002312) (lf 123710025162911) (lf 1105987) (lf 96768366002312)) (node (lf 94905178124558541550665770) (lf 68726792429613) (lf 138550545711156) (lf 94905178124558541550665770))) (node (node (lf 24740957888517) (lf 1794243) (lf 16980599003) (lf 24740957888517)) (node (lf 12819112095) (lf 136904298930391) (lf 3391829) (lf 12819112095)) (node (lf 11879702701) (lf 1013431976714698912) (lf 16644104312) (lf 11879702701)) (node (lf 12685107381) (lf 140203907735783) (lf 13087752250) (lf 12685107381))) (node (node (lf 14027202705) (lf 62127843418185) (lf 1148555360443678942) (lf 14027202705)) (node (lf 123705863905425) (lf 8255168603) (lf 3506533) (lf 123705863905425)) (node (lf 3959840803) (lf 15839568068) (lf 92369446043676) (lf 3959840803)) (node (lf 12819325111) (lf 1085498367919390896) (lf 16643981379) (lf 12819325111))) (node (node (lf 47832447049751) (lf 1744981) (lf 3227907) (lf 47832447049751)) (node (lf 56628540153895) (lf 139103322218715) (lf 3219847) (lf 56628540153895)) (node (lf 105015642742935) (lf 66528037642341) (lf 136350717116456) (lf 105015642742935)) (node (lf 12752224432) (lf 137455463973042) (lf 117661971955796) (lf 12752224432)))) (node (node (node (lf 1630343) (lf 56630687899719) (lf 16712122584) (lf 139654889193596)) (node (lf 119859250970779) (lf 48934106603545) (lf 3473719) (lf 119859250970779)) (node (lf 128654538801323) (lf 9371950412022486253726) (lf 1105999) (lf 128654538801323)) (node (lf 9224218816401005428890) (lf 139104127639725) (lf 109963377180726) (lf 9224218816401005428890))) (node (node (lf 1302673) (lf 14027432133) (lf 17114816699) (lf 1302673)) (node (lf 12819095703) (lf 136903762043033) (lf 3539285) (lf 12819095703)) (node (lf 11879686313) (lf 7181492323) (lf 85772107743256) (lf 11879686313)) (node (lf 103916399665325) (lf 8855513644349823500462) (lf 13423370312) (lf 103916399665325))) (node (node (lf 29139004497941) (lf 132506252353737) (lf 1148553160883421374) (lf 29139004497941)) (node (lf 87650737709102135901454371) (lf 14832853147) (lf 3457383) (lf 87650737709102135901454371)) (node (lf 102266796671155) (lf 108203214755541699262988326) (lf 117658213859356) (lf 102266796671155)) (node (lf 12819292335) (lf 1007699) (lf 17046683715) (lf 12819292335))) (node (node (lf 963857191877664902) (lf 12544200349672429617172) (lf 3514795) (lf 963857191877664902)) (node (lf 127005338443943) (lf 139103322218653) (lf 3383707) (lf 127005338443943)) (node (lf 1107986125593821334) (lf 57731139051561) (lf 13087637548) (lf 1107986125593821334)) (node (lf 565315) (lf 8523800679) (lf 131955623329876) (lf 565315)))) (node (node (node (lf 40134926016521) (lf 99135754527523827993837576) (lf 2040024) (lf 40134926016521)) (node (lf 121506840682645) (lf 66526426882073) (lf 3440955) (lf 121506840682645)) (node (lf 16040468655) (lf 6510288977) (lf 14362001415) (lf 16040468655)) (node (lf 33539064504349) (lf 139104396091565) (lf 117659958689846) (lf 33539064504349))) (node (node (lf 1433759) (lf 15906480325) (lf 139105000063196) (lf 1433759)) (node (lf 10805829789) (lf 136903762026697) (lf 3490135) (lf 10805829789)) (node (lf 11879653521) (lf 13134568226422340206660) (lf 10201096216) (lf 11879653521)) (node (lf 16980091061) (lf 7584211025) (lf 14228676692) (lf 16980091061))) (node (node (lf 99516339658901) (lf 1728595) (lf 8523817073) (lf 99516339658901)) (node (lf 55528357437477) (lf 51133398294557) (lf 3441009) (lf 55528357437477)) (node (lf 103366241173652) (lf 135255433986214) (lf 98967321215016) (lf 103366241173652)) (node (lf 17114325151) (lf 679987) (lf 125357748158536) (lf 17114325151))) (node (node (lf 84628054144109948558278664) (lf 990910679573217428) (lf 3244303) (lf 84628054144109948558278664)) (node (lf 1035927981531652230) (lf 9298154428528259072156) (lf 10201653272) (lf 1035927981531652230)) (node (lf 8120623157) (lf 16040943787) (lf 13087703092) (lf 8120623157)) (node (lf 1630403) (lf 7986798647) (lf 125358687682646) (lf 1630403))))) (node (node (node (node (lf 1105927) (lf 46734143692805) (lf 16712130743) (lf 136354743648356)) (node (lf 972865490711134356) (lf 103367511405016791359471638) (lf 3408169) (lf 972865490711134356)) (node (lf 96768366002312) (lf 123710025195735) (lf 12214255623) (lf 96768366002312)) (node (lf 8120606761) (lf 62129722662957) (lf 123157382692916) (lf 8120606761))) (node (node (lf 110512261243017) (lf 12175328519692063703106) (lf 8255266875) (lf 110512261243017)) (node (lf 1302559) (lf 66526426767385) (lf 3244363) (lf 1302559)) (node (lf 16040583343) (lf 123709890961569) (lf 15436144742) (lf 16040583343)) (node (lf 68723570810925) (lf 62129856929895) (lf 136351656640566) (lf 68723570810925))) (node (node (lf 14026940553) (lf 1827023) (lf 2089087) (lf 14026940553)) (node (lf 10805813393) (lf 136904298930329) (lf 3391845) (lf 10805813393)) (node (lf 3691421747) (lf 15839568068) (lf 125354526933016) (lf 3691421747)) (node (lf 9298010295745849426076) (lf 132507057660081) (lf 15302418532) (lf 9298010295745849426076))) (node (node (lf 47830433718291) (lf 5839151123) (lf 8389533793) (lf 47830433718291)) (node (lf 55528894275589) (lf 51132995575837) (lf 3506547) (lf 55528894275589)) (node (lf 3691307031) (lf 62129454243913) (lf 117659019165736) (lf 3691307031)) (node (lf 9371806279240076607646) (lf 2056403) (lf 139651399532616) (lf 9371806279240076607646)))) (node (node (node (lf 1122439) (lf 125908377247941) (lf 16577781943) (lf 138554572243056)) (node (lf 32437539397651) (lf 53332287348821) (lf 3473717) (lf 32437539397651)) (node (lf 11812544648) (lf 140202833862815) (lf 1597575) (lf 11812544648)) (node (lf 94905178124558541550665754) (lf 59930162339885) (lf 139650057355316) (lf 94905178124558541550665754))) (node (node (lf 42334217805837) (lf 1925315) (lf 16980598971) (lf 42334217805837)) (node (lf 14966595743) (lf 123709622509721) (lf 3424597) (lf 14966595743)) (node (lf 11879702697) (lf 1013431976446263456) (lf 16912539772) (lf 11879702697)) (node (lf 12685107373) (lf 140203907735727) (lf 116560715481146) (lf 12685107373))) (node (node (lf 1220629) (lf 62128917192777) (lf 1148555360443678910) (lf 1220629)) (node (lf 15100813465) (lf 104576584825608357357961242) (lf 3539301) (lf 15100813465)) (node (lf 12282405043) (lf 1892455) (lf 98966515908636) (lf 12282405043)) (node (lf 12819325103) (lf 132507124760752) (lf 16644595832) (lf 12819325103))) (node (node (lf 100615985504407) (lf 12544200349672429731908) (lf 3252619) (lf 100615985504407)) (node (lf 56628540137507) (lf 139103053766869) (lf 3416479) (lf 56628540137507)) (node (lf 855784546461073558) (lf 62129454227529) (lf 138549740404776) (lf 855784546461073558)) (node (lf 12752224416) (lf 2023543) (lf 123159530176596) (lf 12752224416)))) (node (node (node (lf 1122313) (lf 8486466157489704943750) (lf 2040054) (lf 1122313)) (node (lf 1286173) (lf 53332287348809) (lf 3506487) (lf 1286173)) (node (lf 1417261) (lf 1843297) (lf 1695879) (lf 1417261)) (node (lf 9224227823600260169882) (lf 139104396091621) (lf 12214460470) (lf 9224227823600260169882))) (node (node (lf 1433745) (lf 14832771277) (lf 16846250171) (lf 1433745)) (node (lf 14966579351) (lf 123709622493385) (lf 3359063) (lf 14966579351)) (node (lf 132503030833321) (lf 6913024035) (lf 92369177608216) (lf 132503030833321)) (node (lf 139100906021045) (lf 9372022478413690945710) (lf 1597519) (lf 139100906021045))) (node (node (lf 46731190542357) (lf 132506252353681) (lf 8523849849) (lf 46731190542357)) (node (lf 55528357404707) (lf 14967070875) (lf 3506535) (lf 55528357404707)) (node (lf 1482805) (lf 108203214782563847118569510) (lf 125354795368476) (lf 1482805)) (node (lf 12819292319) (lf 1007667) (lf 17047249022) (lf 12819292319))) (node (node (lf 963870386419851398) (lf 121510599237829) (lf 3522821) (lf 963870386419851398)) (node (lf 127005875314855) (lf 139103053717709) (lf 3473791) (lf 127005875314855)) (node (lf 1107989974220062870) (lf 109412288176133265261609002) (lf 116559775957036) (lf 1107989974220062870)) (node (lf 680003) (lf 8523800663) (lf 136353669906516) (lf 680003)))) (node (node (node (lf 40134926082057) (lf 99135754527527676485877768) (lf 2056315) (lf 40134926082057)) (node (lf 121508719730837) (lf 53332287332425) (lf 3547567) (lf 121508719730837)) (node (lf 11745452199) (lf 123710025212121) (lf 14362402902) (lf 11745452199)) (node (lf 68723570860085) (lf 139104127393965) (lf 123157516910646) (lf 68723570860085))) (node (node (lf 1695903) (lf 15906611405) (lf 139105000063164) (lf 1695903)) (node (lf 10805829785) (lf 119311307448473) (lf 3539287) (lf 10805829785)) (node (lf 16174686377) (lf 13134568226422340206628) (lf 13087473688) (lf 16174686377)) (node (lf 12684992669) (lf 111225344864161882050265136) (lf 14362001475) (lf 12684992669))) (node (node (lf 117110136316053) (lf 5839167571) (lf 8523817057) (lf 117110136316053)) (node (lf 55528894308389) (lf 53332555767885) (lf 3482023) (lf 55528894308389)) (node (lf 12148162708) (lf 62129454243941) (lf 100066832859176) (lf 12148162708)) (node (lf 140200551866551) (lf 13651140118577370775602) (lf 126457259802696) (lf 140200551866551))) (node (node (lf 88520954929289) (lf 972894631594852500) (lf 3326223) (lf 88520954929289)) (node (lf 1384489) (lf 1826911) (lf 10470088732) (lf 1384489)) (node (lf 3691323417) (lf 1941613) (lf 109963242962996) (lf 3691323417)) (node (lf 1728707) (lf 7986667575) (lf 136353804124246) (lf 1728707))))))
set_option maxRecDepth 65536 in
private def p2320383 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123230bc1b902b5 0x6f421f447388e6 0x1866179843c891b 0x89c23684e9094d) (w 0xe5c1a444a78002 0x12b627784ac89d3 0x123c30dc4df0995 0x4237846c891f)) (q (w 0x11ac276847a88db 0xa237c0010062 0x13422dac5130b6a 0x187626284d189ea) (w 0x106230fc021021d 0x11d425946218582 0x12ce12f83de88eb 0x102311c401082d))) (q (q (w 0x18960ee813f0c3e 0x11fa313c0e90211 0xf7a238c03108e2 0x11e4249447f89c2) (w 0xa7614e85da8927 0x5ca314c0f706b9 0x53c0ad462b829e 0x126623c84988c5b)) (q (w 0xad4317c4050835 0x6de0db815a8c63 0x1052319c403082d 0xf9420b46358806) (w 0xaa420c463782be 0xf940ae42a9880a 0x4fc1e7463980be 0x18f609f810c8c77)))) (q (q (q (w 0x142e2d6850b0005 0xcc2264c4eb0991 0x17ac02045ad84aa 0xb2420e45eb8a36) (w 0x19060a8815a8c7f 0x15862b085010005 0xa321c135020d 0xa2e7c52d0b9e)) (q (w 0x4fc2e5c5290b96 0x6a4174843a8c8b 0x192612f82728c8f 0xd2a325c39d087d) (w 0x13bc263464d83f6 0x140c2ba8002898f 0x193e09780408aeb 0x212241c4790905))) (q (q (w 0x4c085406380c6 0x19460ea816e8217 0x5da329c0ad0081 0x19440ea865587ca) (w 0x137c258465181e6 0x74402046578996 0x1966247834083a3 0x196e0ec840d089d)) (q (w 0x22a32ec017021d 0xa32fc0cf058e 0x13ca29fc4fd0a7e 0x193400144f389be) (w 0x198630e83548c9b 0x10722bec57d0005 0x7140ad4663858e 0x8f411d843c8ccb))))) (q (q (q (q (w 0x48609080408ccf 0xa098c1310219 0x3cc020451b8a36 0x19ae0e681728cd3) (w 0x15f227fc4ff0005 0x154c27f457d8a0a 0x146e2de851a89ff 0xbe42a9c1c30881)) (q (w 0x14842e1800285f3 0x65405681208b7b 0x742090c0a90326 0x164c0014195839e) (w 0x164e2dc800283a3 0x12ba2dcc1230219 0x170e27884af89d6 0x19b6092811d0219))) (q (q (w 0xa12337c4250319 0x474020467184be 0x4cc02046738092 0x9c08746758282) (w 0xd1a33cc13f0cef 0x1bc02043918722 0x19f60de84408cf7 0x2bc33fc0490081)) (q (w 0x1a0e0d686408d03 0x1a16065813d03e1 0x64e0a981cd0325 0x25225bc4f5096d) (w 0x14cc00140b18162 0x1fc08345d78bae 0x1a1e21485d680ff 0x1052344c05904e5)))) (q (q (q (w 0x1cc0b9468b8586 0x1a3e10282748d1b 0x1052348c2050c91 0xa7c34746938562) (w 0xccc1c3833e8d1f 0x16c171868e8d2b 0x8141b783448d2f 0xb26164841a868b)) (q (w 0x1382145c0730515 0x9cc25984ab09ea 0x12ce199825f07f6 0x121a270c3330679) (w 0x8dc2224487898e 0xf8420b46998472 0x1a7607b81708d37 0x56204ac0b30129))) (q (q (w 0xccc1a840b3891e 0x11ec018469f842a 0x11e623c848088f7 0x102240c4f30995) (w 0xd52265c139025a 0x170c13844f3842a 0x81427045c38876 0x1a86074817489c3)) (q (w 0x1072351c3d504e1 0xcdc25346a58586 0x9c11246a7866a 0x9cc32b833c844b) (w 0x1aa612f8291040a 0x41a355c3e102e1 0x6ec0b046ad802e 0x57c1f5827e8d5f)))))) (q (q (q (q (q (w 0x5cc09186528d63 0x94410f465382ea 0x89e2548226843f 0x105a128c13503d9) (w 0xe6c21e44a9880e 0x1ace03282868737 0xc0613283010505 0x1ad60a4819f02b1)) (q (w 0xa1a2e0c5c10005 0x49408446b784be 0x92412183ce8d73 0x7c40ed86248d77) (w 0xf8422946258d76 0x118c2d2445388aa 0x1aee039808a88ab 0x78e0f181e50081))) (q (q (w 0x14da0f2c13d0c9d 0x15a229bc189030e 0x157a327c0e301b6 0x10235ec17d030e) (w 0x172a35fc1d703aa 0x1bc33446c188c6 0xa334c17302e2 0x14240e845c98b92)) (q (w 0xbf604b82fc83a3 0x14e2116c22d0005 0x79a361c17d0312 0x175a0f3c037006a) (w 0x3c03141d383a6 0xfa422840638022 0x10de21b81908d8b 0x126a23fc4f508fd)))) (q (q (q (w 0x11ac000449b89ea 0x11ae2e380028003 0x85a1dbc249076d 0x91c189421783fa) (w 0xc5612383148627 0x3f2109c1fb0425 0x9241da40fd8026 0x3ee00980fa876b)) (q (w 0x1d203bc01100ed 0x90c12c40758022 0x90e121825a84b3 0xaa014c00f0051) (w 0x7ec108402b801e 0x91e12386808423 0x18aa124c2490ce5 0xfc090425b880e))) (q (q (w 0x4860fc86a6807f 0xc2002c4770009 0x121406a403188fa 0xb3e26082ce81ab) (w 0xf7a1bbc4db06ed 0x13941ef447789c6 0xf7e27383de88fb 0x128a167c4f5059d)) (q (w 0x137c26a448589be 0x129626184a48947 0x35225ec4c30979 0x13bc23b40d589de) (w 0x11f6275847c88ef 0x1222245c49f0915 0x127c0024489893e 0x62768000800b))))) (q (q (q (q (w 0xa0fdc1fb0005 0x8bc00141ff83fe 0x7f60fe8002845f 0xa24fc5b70005) (w 0x143c11940038ba6 0x130628b85928467 0x7f210bc245042d 0x145424f41fd802a)) (q (w 0x8ce28b8232848b 0x1722235c52508d5 0x147c2e0449f8a4e 0xe29780028987) (w 0x10201fc039007d 0x37c2ab44d58982 0xa9c2a244db8a9a 0xa742a042998532))) (q (q (w 0x6f40ae42998532 0x50e01a8142853b 0xd24153c23d0421 0x37434a44df8696) (w 0xcb619685bc89c7 0x582272c3870689 0x101420b4161809e 0xd52275c60109cf)) (q (w 0x7fc1f644ed8666 0xfb61a780fa83ff 0x89e16d82df044d 0xed216fc2050681) (w 0xb8c13844ef823a 0x1a4a150c2a100ae 0x2d403a44f5880a 0xed2287c17102ea)))) (q (q (q (w 0x37419f451786f2 0x164e26783408a3f 0x16de258861b0681 0x172a2e0c4c70941) (w 0x75c265439d873a 0x40a2e3c1f303de 0x75c33a4487890e 0x174e0e085c68b93)) (q (w 0x18ae27b84a306a1 0x7e60fb81f908fd 0x98416d8303059d 0xb6e0de862c859f) (w 0x172a181c3f30af5 0x10f2339c46b072e 0x17240f74681872e 0xf641aa45c983e6))) (q (q (w 0xb3e04882ce8d27 0x192234ac4850961 0xf641374649852a 0xe3428f46a7867a) (w 0x4ec0dc81f28a3f 0x99413384a68d8f 0x5cc07c867a8d93 0x9ea07cc6bf02e2)) (q (w 0x54c335467b8426 0xd441dd821a8cd7 0x12ac25884d1090a 0xfec10a86a90c92) (w 0xeee1028333054a 0x1ac208ac11f0229 0x199c109411f83f6 0x9f411d82128c93))))))) (q (q (q (q (q (q (w 0x8ee25e84d68427 0xcf413ec65704dd 0x1aa625684b88ccf 0x9c612f82710506) (w 0x4f40f946b185c6 0xd52366c0c70d97 0x128c1a0821d0202 0x12e425d84c7090a)) (q (w 0x10b417784408203 0xd8c19981008973 0xf2408e83b68203 0x4761a3823507a2) (w 0xa0a11ac3d906a1 0x51435043c984be 0x1b3e03b808a8d43 0x5ca11dc23b0511))) (q (q (w 0xea434f46c58d8a 0x17c08f43a987ee 0x1a5634a8220823f 0x2be05580af0d89) (w 0x9ba34fc4a30961 0x170410d44ad895a 0x100c1ae45c1867a 0x1a410a86b686bb)) (q (w 0x6ec0ad46c587fa 0x1b4e34982828da3 0x7bc0f680af0491 0x102057c1d9081a) (w 0x11b236ac0c7017a 0x103c07c446d81b2 0x104037817681f3 0x5de09e812f0d7e)))) (q (q (q (w 0x7fa15bc2b70b59 0x63a0aac23302aa 0x2a433f418f8342 0x5be32a816e8153) (w 0x150a2d6c1fd0c51 0x22a314c05b00aa 0xa3420e402b8056 0xccc1af83528cab)) (q (w 0x52c0e5816a86a7 0x57c0dd80608cff 0xde41db406182b6 0x57e1e883cf024a) (w 0x1b5e2d2817b0b11 0x18620e82bd00c1 0x16062c0817b0b31 0x1b662ce817b0b09))) (q (q (w 0x9436dc0fd0219 0x6cc0f68195039e 0x43411183ce804b 0x2b40208123024e) (w 0x73e0f681f303ce 0x1b76199835f067d 0x1b7e0ed83af089d 0x16242c08195039d)) (q (w 0x27414e84610a0a 0x11040f681f30d9a 0x169204ec41d0386 0x70c01281cf08c2) (w 0xb0c2cf85990a12 0x3a43564599883a 0x11e424c816b00fa 0x142c25f81cb0296))))) (q (q (q (q (w 0x9402b80bb050a 0x153c12f8069060a 0x16142c085870b1e 0xaf414685050b06) (w 0x5ec20e82b10586 0x5ae0e681ec80fb 0xac600780130219 0x11e62c3817b0b3d)) (q (w 0x12662cd817b0b05 0x12fe2c7817b0b55 0x18620b83e500c1 0x7ba2a7c6230bad) (w 0xfe0ca8041007e 0x11e2020c68b0b79 0x11e629f80610d4a 0x10623c84070081))) (q (q (w 0x1b5c09f809d00f9 0x1a6c31983e508c2 0x111c22d858d082e 0x107203ec57b07f2) (w 0x1f4020409d857a 0x1f629f80610952 0x19c070802f0241 0x120c33881590132)) (q (w 0x12dc167847f0926 0xa842b984ab096a 0x6640e080bb05c6 0x142c0e785510292) (w 0x1b5c09f80250b32 0x107420185a308c2 0x116c02c85a9082e 0xc1404e849904be)))) (q (q (q (w 0x14242c0844707ee 0x19e0bd85070b2e 0x195403384f50b39 0x104254807d02f6) (w 0xfa020c53f00c2 0x100c012813d025e 0x16a420b81b307ca 0x14fc03085810a12)) (q (w 0x10942858421083e 0x14fc0bd84a90082 0x94030857c804b 0x18431184be804b) (w 0x9625480250a7e 0x5d201fc693050d 0x9fa020c0110026 0xef41a840618426))) (q (q (w 0x138426285c109a2 0x562033c2050666 0x1a9a03ec1a701c6 0x10ec27884af0992) (w 0x1a411d83508133 0x1b7204ec3fd042a 0x2ce1c380e30166 0x1a3a05dc4bd0999)) (q (w 0x386102824f0d2a 0x97c17480570b85 0xe9c08983768243 0xa1c25e83de834f) (w 0xd5406a84d2839f 0xff4077811101ae 0x3f206ac14b0666 0xca40f880ef8246)))))) (q (q (q (q (q (w 0x4fc084813f02be 0x8ee0bd85a88427 0xf3c11c804b04b1 0x57c084404b8796) (w 0x8ec2a5415f8782 0x9fe02386da8477 0x1ae41db822b04b2 0x9fa0afc15f07a2)) (q (w 0xf3c11c8259006e 0x12a4109815f0796 0x9409f841d0c66 0x2ec1a0415f8c46) (w 0xccc1b182050d8a 0x80c10484a68427 0xa860b3835484ff 0xb3e1b1833309e5))) (q (q (w 0xa9a194c36309d9 0x18dc1a5834904f2 0x6142af4279883a 0x5fc2ae42a782f6) (w 0x15ea153c2a70af6 0x169a1a8c58b0306 0xd461a8817b0312 0x1b72128c1c104a1)) (q (w 0x15721bbc0e3070e 0x162a1dec56d0312 0x5c21e0c18b030a 0x9ca1efc1cd02a6) (w 0x8d41434403840a 0xd9c10a84b709a2 0xccc1b1833e846b 0x17dc13485fe867f)))) (q (q (q (w 0x120e20085d688f3 0xd601a80210d9d 0x10ea237c01b08dd 0xd9c10d44818902) (w 0xe5421f44bf849e 0x13ce160841c89db 0xe9c10d824d0d91 0x12dc11a84a5050e)) (q (w 0x8d610a84c5099a 0x222126c4ad0941 0x9cc0328017009e 0x129423a8287043a) (w 0xd0426284cd096e 0x97c1998363040a 0x9ca044c291042a 0xa4410283550d3e))) (q (q (w 0x9ce199825f042a 0xdfc16c827d09c1 0x8141f0843f0882 0x85e00a8216874f) (w 0x15d21dec3c10779 0x1044145439d873a 0xf061fc867e8517 0x1b12250c36309c1)) (q (w 0xd7c1d444ad8522 0x138602086528753 0x1b221ddc3670775 0xa6c10941f783ee) (w 0x3861b780e08427 0x9fa04ec29b0139 0xfec04441f583ea 0x19e1b380668113))))) (q (q (q (q (w 0x38211ac3670469 0xe6408e40e1853e 0x9fe0a781d0823b 0x105211ac3fb0469) (w 0xdec21b43998906 0x10de09f81f2882b 0xe3427ac2050131 0xf3c11c83ca8a0f)) (q (w 0x7600e821e8797 0x87e21f823f0881 0x16122aec1790a71 0x5e42d3457387ee) (w 0xae41cc45818d7a 0x29605284fe8b0f 0x128207ec34f01f9 0x162e19982150cc2))) (q (q (w 0x1aba2cbc4110d19 0x24a2ccc4ff00ba 0x8541414093812e 0x12fe10a84be8b3f) (w 0x1a222d1c1b3087d 0xab430045ab840a 0x432301c6110c06 0x105a023c047009a)) (q (w 0x186c19e404d87de 0x18de25481d0867b 0x7fa324c64904f5 0xec424f41ff8466) (w 0x10d621a85d68763 0x19d20cac4c10329 0x130427046538982 0x1956260866889c3)))) (q (q (q (w 0x1afa0f1c4c103c5 0x130426546618982 0x174e26085d28997 0x3e22e4c4c10b91) (w 0x13042e340f98982 0x19a626086d48b8f 0x2a20bbc4c102ed 0x13040f240a98982)) (q (w 0xd3613b834c83cb 0x13061ba83650bbd 0x13042b183630ad5 0x15ae15285aa8983) (w 0x16ae008801302dd 0x173a057c0af0cb5 0x8cc0fd404d809a 0x154a107c34b041e))) (q (q (w 0xfbc2d6423385ea 0x123e247834287df 0x2ba1f8c3f1093d 0xa5c2ec40af8852) (w 0xa7c2ed44298bda 0x1952214c429051e 0x16f20f1c04103c6 0x8426a45538c32)) (q (w 0x177e043808d00e2 0xfe630a83f90b51 0x186606580bf09a9 0x3de07b81770219) (w 0xbe1c4802f0231 0x2be0ec85ab015d 0x16a21c4c1870099 0xe242b0465588ca)))))))) (q (q (q (q (q (q (q (w 0x1341f981d107de 0x163a026c04d07e2 0x173a1c4c04d0ae6 0xee41ce43ef856a) (w 0x3435b851c87e3 0xc141e440098012 0x17fc16085ec8793 0x40610281008583)) (q (w 0xccc102827d0681 0xd0602d86b084fb 0x147a145c1fd0515 0xcf21f9c33306ca) (w 0x6da19ec4b107a6 0x3b416741b782a2 0x814126821a87a7 0x8f41d0424d86de))) (q (q (w 0x174421081f886df 0xdac10a86d283f3 0x17427f451f852e 0x73c26982a08ae7) (w 0x8541b1833308ee 0xa861cf8442839f 0x9ca221c40f0d39 0x49c1e7427386c6)) (q (w 0xa442cf447789aa 0x1a8423f465b84be 0xca626883330652 0x164a338c0210119) (w 0xb40728019000a 0xf441c983b6800b 0x5fc2d04019879e 0x476115811c8727)))) (q (q (q (w 0x1a422c9c4e908d5 0x1acc19445a18522 0x168a194c215096e 0x3fc2c045a3885e) (w 0x19d617985bc8b03 0x16b202ec05d0af9 0xfec16745ad87ca 0x196e1fd865a859f)) (q (w 0xf4a139c3fb04e5 0xfdc1e443d387fe 0x69e21381a68793 0xd021fbc3630b15) (w 0xfec28f4341851e 0x161048004884f 0x78a0e7c3fb039d 0xa3c1e441e3881a))) (q (q (w 0x69e1c081a6851f 0xd021c0c3fb07ed 0x103c07b4341809a 0x9f61b1827c81ef) (w 0xe9a002c0530009 0x2c1aa405386c6 0x9c030400b801a 0x1860a4850a801b)) (q (w 0x10721d3c4a90b35 0xd361cb8681069a 0x96a1e4c17f0aa1 0x143c01e812300ea) (w 0x143a091c407029e 0x110212dc407029e 0xf6c1a143f78cea 0xf6e0a785968687))))) (q (q (q (q (w 0x5360a681110cdd 0x196a08ac37d0229 0x3ea1bec5a10d52 0xda427140fb8246) (w 0x19e10a80668247 0xda60a381490b21 0x11b21a2c0e30689 0xae42de440f81ce)) (q (w 0x138e0a7817088db 0x1682085c00f0215 0x8c41d0451f8cae 0x18741d442298452) (w 0x101c07d850e8463 0xd3c08e40fb829e 0x143e32c8158823b 0x15d22c5c5b70b41))) (q (q (w 0x49c02541c5838a 0x16de0f681f30c32 0x962315c62b0891 0x12c1e781f103ce) (w 0x189c1ac404b8796 0x12f4251828307b2 0xe9422484f909ee 0x6cc2d784250096)) (q (w 0x17b418282150b6e 0x101414682b10bde 0x4fc33183fd0bf6 0x58c3118417083a) (w 0xe9c2fa85d90be6 0x12e31f863309e6 0x79e2fc845b0bf5 0x100436f86190c49)))) (q (q (q (w 0x79c09f82b10d36 0xcfa0f3c6630bde 0x17d2141c2cf0c3a 0x12e02584f303ce) (w 0x125c25184bd084d 0x17d20f3c305092a 0xe3424042b189e6 0xd6606581f2867f)) (q (w 0x159425481790b35 0x15dc1f985f8874f 0x10060f986c7037a 0x1294081801d08dd) (w 0x135c03583ab0912 0xf0431580d509b2 0x79c182821507a6 0xb1c15a85ef0bda))) (q (q (w 0x14642dd85e9051a 0xccc1fa80dd06ea 0x16bc015842501da 0x7bc2cd8195016a) (w 0x17ec31f85d90b92 0x15dc09485650c46 0x2fc05380390276 0x29e0a081330bd6)) (q (w 0x17e422d86630bdd 0x188c2fd80a7037a 0xa72053c3a70b06 0x116c20085f90102) (w 0x17b41e984d3098e 0x17bc15a859b07ca 0x198c20e84a9082e 0x188c2fd863f0bb2)))))) (q (q (q (q (q (w 0x17cc05386330be6 0x15941d385830c66 0xe5c22d85f88103 0x198c24185ef0692) (w 0x13cc04085f1082e 0x652025c04b0562 0x2060f981ed0196 0x110a053c33f07e5)) (q (w 0xb5c04a40b58b5a 0x7bc0eb81e4812b 0x4cc0f6412983e6 0xac628f84e4853b) (w 0x11da0b5c1b302d5 0x2b605680450446 0x7cc05680ef0219 0x652056c13f03da))) (q (q (w 0x3be0f781f30282 0x31c33481950539 0x11020d8c1b101de 0x153a111c42f0366) (w 0x4e40ca429d88b6 0x1aea16bc1f303de 0x70427642b38566 0x7340a98190867f)) (q (w 0xe5e09383b68323 0x2040f7813d0329 0x115c29743a78366 0x142413f8040876f) (w 0xf4e32f852084ff 0x14fc25481890a59 0x116c1e9852c87e7 0x5bc0ec853308ae)))) (q (q (q (w 0xfcc009800f0022 0x1424297827f0a0a 0x62415d84fc87a7 0x14a434082b70c92) (w 0x110429981eb08ba 0x5bc1f483eb03b2 0x4413f850502ea 0xf4c17985090026)) (q (w 0x175c0ec85aa82eb 0x5d42de845f056f 0x105c29641758a12 0x12a4296417582ea) (w 0xfce0c4850485e7 0xfca1fac63d0a01 0x1424254852d04fe 0x33c119806287e7))) (q (q (w 0xf4c13f83f309fa 0xfa4020406382ea 0xbca020c50900c6 0x1042de850908be) (w 0x18e32585748083 0x1062848041056d 0x13fa0bac0c509fd 0x61c1fa42338386)) (q (w 0x14b422e8529001e 0x4c2068533080e 0x18f213fc5090082 0x6f41db42b7801e) (w 0x14b420685330c5a 0x14142848041080e 0x6fc2ba404184fe 0x9fe00982b6837f))))) (q (q (q (q (w 0x3c008805d0109 0x42c2804011818a 0x14fa02ec0410302 0x9fc29442b78306) (w 0xbce0bf853e84ff 0x149a1dbc17f0081 0x4c1ae43d386ba 0xd7602e852d002a)) (q (w 0x54009836b07a5 0x15d200ac05d0a5a 0x107429643d38c2e 0x8d425043f380ba) (w 0x8141c380e501ae 0x127c29285030426 0x1c31982790c86 0x4c007850d0a2a))) (q (q (w 0x1a4289805d0a5a 0xcf413740078082 0x4e0bd8504801f 0x4a034c3b70a01) (w 0x18cc24f4007800e 0x35e1a782168027 0x127a072c3ad093d 0xd3c1da421386b6)) (q (w 0x8d6204849e842f 0x127a19ec3b3093d 0x18d424f40f581ea 0x3e607c849e86b7) (w 0x130207bc0f7093d 0xd3c00c43ad869e 0xece1a785168033 0x3ea05ac0b5093d)))) (q (q (q (w 0xd3c27740fb869e 0x2b61a780ac876b 0x127a1a7c34f072d 0x174296435d86ba) (w 0x6d60da864080bb 0x9fa1cbc4df08d5 0x130c1468041000e 0xae42f582c3055a)) (q (w 0x14fc019803b0072 0x1a402e83f3058e 0x1741f982c70a7e 0x108c2838396800f) (w 0x142c001857505c6 0x6b40de81b909fe 0xa7c0bc857d0022 0x16f40208219002a))) (q (q (w 0xe42f58561000e 0x1a429f80330076 0x18fc02e40158332 0xc14027827084ff) (w 0x105c1f2848302ba 0x17400385bd053e 0xb8c10a804107fa 0x16f40ab801109fe)) (q (w 0x5e42be4007800e 0xd7431884c3000e 0x158402e8041002a 0x1a429f827f0b6a) (w 0xcc01d80390bd6 0x1a4279853e800f 0x1582003c00700ba 0x42c003401182f2))))))) (q (q (q (q (q (q (w 0xf5c1ee85c2800f 0x13c4351843a802b 0x564248847308ea 0xba402d81a9002a) (w 0xce0de81f2802b 0x65201cc00709a9 0x1c123403b800e 0x17600386528083)) (q (w 0x8b2034c0070491 0x1c330410b800e 0x656003822e82bb 0x132a0d4c00703f5) (w 0x1c2e941fb800e 0x8be00385c8845b 0x171a07cc00701f1 0x1c08f4247800e))) (q (q (w 0x5de0038176823f 0x792054c0070151 0x1c07b41e5800e 0x92600385de81ef) (w 0x1932138c0070c31 0x1c040427f800e 0x2b600380ac8103 0x6c2077c00701dd)) (q (w 0x1c16b41b1800e 0xb5e00383a68573 0x7ea003c0070251 0x4a615c8081017e) (w 0x46c05580490071 0x134401f404983de 0x2ec250403f896e 0x2ae10a83fb0d6e)))) (q (q (q (w 0x5ba05dc19d02b1 0x5740f8411b80de 0x2d4010815c82b3 0x6cc04040b581ee) (w 0x7b40ea827081ef 0x3cc03f419d845e 0x57203fc2710ca2 0x19cc2d1435d8c3e)) (q (w 0x7bc09780a8872f 0x6cc0b581cd0326 0x2fc02e40a9885e 0x13920c9c19d02d7) (w 0xba4283419d81ba 0xe9e06281f0839b 0x7b21dbc0cb0ce1 0x4a21ebc1350372))) (q (q (w 0xb0c2de4129835e 0xfce2c385bc8587 0x16f2064c0c90b79 0xb1c2de42ad855a) (w 0xaee15d85bc858f 0x16f218fc31f0b79 0xc2c2de42f585ea 0xc2618485bc8617)) (q (w 0x16f2187c30f0b79 0xc842de430d861a 0x95612a85bc8643 0x16f2192c3250b79) (w 0xb142de425784ae 0xabe15785bc858b 0x16f2191c3230b79 0xc9c2de40cf819e))))) (q (q (q (q (w 0xbae17585bc864f 0x16f2176c2ed0b79 0x30c2de4307860e 0x30606085bc8187) (w 0x16f2068c0d10b79 0xcc42de40cd819a 0xcae19585bc8663 0xc4a197c32f0b79)) (q (w 0xc5c12c4313862e 0xb2e18b82ca84b3 0x34a17dc31705f5 0xdc13840d3862e) (w 0xd161c38344862f 0xca21fac3fb0b3d 0xb1c20e432987f6 0x102615684188803))) (q (q (w 0xb0c20e4427880a 0x10ee06180388587 0x83a0c9c193045d 0x50a107c42b085a) (w 0x16c2cd4143807a 0x1126068815c8887 0x11ea018c2450061 0x914238446f848a)) (q (w 0x7de12281f688e3 0x7d2113c245044d 0x91425341f5848a 0x120c163841a848b) (w 0x6ec064822e8837 0x29e21180a688e7 0x165a23bc05f010d 0xea23dc02302ba)))) (q (q (q (w 0x6bc15c81ed01a2 0xae612b832e835f 0x120606180d10071 0x23e04780910489) (w 0x2460ae80d1000d 0xa1224ac1e503e1 0x8dc19741f783ee 0x3d409842378656)) (q (w 0x1cc18b84e081eb 0x6d42bc41318566 0x6d606f80dd0b1e 0x932142c2710119) (w 0x7b2126c25f042a 0x7b2159c13f0122 0x1c04880c303ca 0xc5e06781f08123))) (q (q (w 0x9c20fec1fd0425 0x30401c4213825e 0x840ac40c1819a 0x41e083849780fe) (w 0x127e23484610c25 0x129e303845d0c15 0x5da158c05b0561 0x5de1f28497020a)) (q (w 0x11ac059c19b0165 0x172c2be850b0aea 0xd2c0278135027e 0x2fc03780850352) (w 0x53c0a280b503ca 0x5dc087817702a6 0x5de16385ce828b 0x5140f181d90d09)))))) (q (q (q (q (q (w 0x1fe109807e828b 0x66e2548145093d 0xe20f1c35d03e1 0x5b6037816d0d0a) (w 0x41c0f281e90235 0x78a083c07f000e 0x5b20f1c07f0c8a 0x78a0b6c10701e6)) (q (w 0xb14045419b8336 0x4140ac4027804e 0x416083807f0042 0x17842fa82730c09) (w 0x178c22e85e682b3 0x129c0ac851b04e6 0x7c409f84df02b2 0x43a0acc04f01d2))) (q (q (w 0xb1c15d815903d2 0x51405a819b004e 0x2140458107000e 0x1e03f816d020a) (w 0xaba05ac1450bad 0x5b4082808b08be 0x1c26180b500fe 0x41404583ef016b)) (q (w 0x17fa03fc16d00fe 0x1c05a807f0952 0x1fe22d8608800f 0x2d6199836305bd) (w 0x170205dc1490175 0x2ca082c203071e 0x75c08d40b38292 0x48c06e8486820f)))) (q (q (q (w 0xa940e6411b86ca 0xa541c681208247 0xf441bc834e828b 0x3440f84159879e) (w 0x5b421d81f082db 0x66e33a864882db 0xbbc216826b0c91 0x92c00d824483c7)) (q (w 0x86c10e8337066a 0x1214180835500d6 0x12c425b84d1007e 0xffc12f826f0956) (w 0x6e1b5821501da 0x7b201fc0c300b9 0xfc0f640498092 0x3240f9403f83de))) (q (q (w 0x10ac1b7827a8407 0x9ae1fb844507ce 0xa12139c257079d 0xb5a011c05f0046) (w 0x6242be405f8426 0x1b0c2a442138a7e 0x1522142c15706a2 0xb5e0ab83bd0a6e)) (q (w 0x9ba142c2850af9 0x23a16ec26105ba 0x684212818f029a 0x98c1308244811f) (w 0x63e0cd8002829b 0x99423f82cd07e9 0x2bc2eb419b896e 0x9862368418815f))))) (q (q (q (q (w 0xe6a0e0c1c10ae9 0x4ec2ba426585ee 0xb3601282a68277 0xa3a116c22d0ae9) (w 0x19ba080c2150202 0xcba147c14b0396 0xcd40d342df8182 0xbbe17a84fe834f)) (q (w 0x3f217ac46d0839 0x11e12c8047006e 0xe94180c3cf0796 0x9631f802486bb) (w 0x1e41b7c2cb0839 0xa0613680250502 0xe9a1c7c627059d 0x15641c883cf069e))) (q (q (w 0x4741a08211008e 0xe3c30482790afa 0x85432d84bb0946 0x179418284470952) (w 0xa042a5826d004a 0xe5c304411d827e 0xb7e12a82de8423 0x34a1a0c15d03d9)) (q (w 0x412069c037007a 0x8442d841058496 0x92e13881f08423 0x175a1c7c1bd0af9) (w 0xaec08f43918816 0xe5e3638574823f 0xc2c2eb439b819e 0xe9e23b857c8617)))) (q (q (q (w 0x74202fc05f01ed 0xe2c0a640f7800e 0x524323847f0706 0x364073804d0846) (w 0x36625784f10956 0x2ec06c833b0c8d 0x12d4257849309e2 0x36621182e904ea)) (q (w 0xcaa073c127042d 0x6e42ba4149855e 0x4e609c8574829b 0x71a09bc1370ae9) (w 0xe7c2ba41b9822e 0x4d609a8574838f 0xe8a19dc1170741 0xe542ba4383822e))) (q (q (w 0x4b609685748717 0x15d21cac6650ae9 0x91c2ba41fb83f6 0x9461288574848f) (w 0x15d208ac1170229 0xf5c2ba433f867e 0x4a60948574873f 0x15d20a1c1170285)) (q (w 0xa842ba41af835e 0x8a608b82288543 0x9ea08bc11704d5 0x162a11ec23d047e) (w 0x10ac19f426b840a 0xb3c0b4853884f7 0x1344194847f0d6e 0xccc13784ab096e))))))))) (q (q (q (q (q (q (q (q (w 0x5a610a825f040a 0x152a137c3c90a69 0xf4a194c5a902fe 0x172a19fc41707ca) (w 0x119400143a188d2 0x5660ac81f08747 0x4321dec05b01b1 0xc6413e40fd81fa)) (q (w 0x97c32d82c70436 0x81410a80890522 0x133425284c5096e 0x2d606e8089816a) (w 0x14fa086c3930a8d 0xcfc2be421b82f6 0xc66310851a84fb 0x16721c9c6310c01))) (q (q (w 0x1fc30543c9800e 0x40614b810087a7 0xf5e0f7816b0101 0x18c400980b50985) (w 0xfbe28d85b5067e 0x158c182816106f9 0x6f41f785670ae2 0xeb428d86310c46)) (q (w 0x442be41618026 0x46200863702c2 0x6a0b0c4390421 0x11c40008227040e) (w 0xf04036806b08de 0xcdc19a83ab02c2 0x128c00e835506ae 0x79c32d84bb090a)))) (q (q (q (w 0xdac0768305042a 0x148c2e285690bfa 0x10a4008860b0bba 0x100431183b90a36) (w 0x18dc00983fd0c62 0xe3400a400189e6 0x15bc2a68011853e 0x193c03f81790ac6)) (q (w 0xea00ac1ad0afa 0x6e1eb80810282 0x18540da80110ab5 0x15f430585e70ae2) (w 0x146c00d81ad002a 0x188c0d8812909e6 0x4600084010c6e 0xa7c1ba82e10131))) (q (q (w 0x179c2b88319040a 0x108c22d86230906 0x5e42b74015871a 0x81414f83bc803b) (w 0x179c2ad831900ff 0x116c24185310baa 0x188c00e8015037e 0x142c00084010c6e)) (q (w 0x12a00ec1990022 0x15bc30a80b50396 0xeb400a85e50726 0x742be833f0026) (w 0x100431b86230772 0x664008850b0002 0x4200862307a6 0x67c0d1827c803b))))) (q (q (q (q (w 0x20400a833e8103 0x179c03f855a8133 0x116c02585310baa 0x7cc0f680c50392) (w 0x2642be80150276 0x5631183b90102 0x72c02581010025 0x17941c9856f0c2a)) (q (w 0x741e9801507f2 0x100400080110a16 0x18dc0b186230772 0xc0400940018c7e) (w 0x18fc31b8163024e 0x420e82c7027e 0x3d433683008023 0x58c00881f10106))) (q (q (w 0xb1c09f863f0c6e 0xf2a008c001083a 0x8412c822b069e 0x9c409f80fd02b2) (w 0x4400982c70496 0x431f841d027e 0x6311863702c6 0xb1a008c1ad0035)) (q (w 0x13a4001841d053a 0x5fc0e840018002 0x5407f80fa802b 0x614009857d0002) (w 0x5e40e8401b89ce 0x86000853e803b 0x6e000801b0a7d 0x55c00084a90599)))) (q (q (q (w 0x9b4000836e8097 0x1582025c04b09ce 0x1014165407f8036 0x107420b84a9015a) (w 0x12c2be81bd00fe 0x9b401080010026 0x15bc14084ea8097 0x12e010801b0096)) (q (w 0x17941b1835d0139 0x12a401283050b52 0x153c2b78601027e 0xccc15480210036) (w 0x96025851b0026 0x11c0ac80d30031 0x12a415e82f904ca 0x188c20e813f0d36))) (q (q (w 0x158400cc0130002 0x6c02580250a36 0x15a4107834c8037 0x101c1a3810c804b) (w 0x413b8673082e 0x6c00c80250772 0x14fc0c2857c808f 0x11c3398445037a)) (q (w 0x6401283b90002 0x15ba00cc41d0036 0x12a4012c32902be 0x15ba00cc0010032) (w 0x16a4300811d02fe 0x42a584a909ce 0x6428d854f0026 0x15a200cc01b0b26)))))) (q (q (q (q (q (w 0x9200dc00102be 0x423584a909d2 0x11e0dd8436804b 0x15bc0bd80c90afa) (w 0x42a585a90ab2 0x15f40bd85508097 0x97c02981bd0386 0x15540e1820280a7)) (q (w 0x9409f841700a6 0x11b428d82ad051a 0x158400080190a7e 0x4c25480190096) (w 0x614239857c8097 0x14e000854b0ab2 0x14fc0c282db0af9 0x14fa029c00100a6))) (q (q (w 0x640298001002a 0x9ac2ce40158096 0x15f419f80dd02fe 0x4c0c280570666) (w 0x146c15680010a7e 0xdd400a801908da 0x57a025c4a9004a 0x1aa425640538002)) (q (w 0x14c2b3855f0b42 0x12a429f801300ae 0xab428d80150096 0x9400c800108da) (w 0xc9c33e4015883a 0xb0c00a85b4804b 0x1842be40158032 0x6619f813b035e)))) (q (q (q (w 0x80a025c1ab0289 0xb0a029c13b037e 0x153c00a85b508b6 0x1fe0d5812280c3) (w 0x142c01d80d101dd 0x540cc8081007e 0x4840bf859c8077 0x4086834906fe)) (q (w 0x184152854f0842 0x6a01fc0150952 0xec10c803f04f2 0x6e20e82ad00c2) (w 0x15a401dc0c9008d 0x18410c82790aae 0xfc368826e807f 0x105c1f284a90002))) (q (q (w 0x6e2be801b0afa 0x6c254817b03a1 0x16fc06c85548037 0x57c26d403f8a3a) (w 0x124c00486b501b2 0x12ac25a84b703f2 0x164285803f0b42 0x14c2be8389035e)) (q (w 0x188c19f813b0032 0x542a784390002 0xce420e82ad054a 0x6030801b040a) (w 0x124c30d834300f9 0x38c1c684b50962 0xf64247807c8013 0x38c004856b07ba))))) (q (q (q (q (w 0x261c6820500b2 0x12b42b3803b0aa9 0x13140e884b702fe 0x4c1b184a100fe) (w 0xe34004857d0952 0x1074156801b0002 0x542a7842100c2 0x417a851a8003)) (q (w 0x842a7801508b6 0x10fc1f483948003 0x173a00ac3f1038a 0x103c01840198002) (w 0x75409681ec8037 0x860e0822d04e2 0x13fa011c0370045 0x36c01740318192))) (q (q (w 0xa5c25f402f8256 0xee20b85ce806f 0x172a01fc1bf09fd 0x7040f940478002) (w 0x11ec0984053826a 0x1f602e831680c3 0x1860a7841100c1 0x15ba041c0470ad9)) (q (w 0x134181409988ce 0x18e03183a0813b 0xccc1b182050b81 0x15f40be81d0815b) (w 0x3160c38560816b 0x61c0e880070ac1 0x6042b040c982fa 0x8bc0f981d1027e)))) (q (q (q (w 0x33c064857d037a 0x7440de82b28193 0x62c0c1857d0ac2 0x326064853f0312) (w 0x173a069c18b0a7d 0x41a064c0010192 0xabc12440d987da 0x44c12240c18182)) (q (w 0x1542c140db8222 0xc1c0a440ef80ae 0x3ee17884fe81eb 0x11f2080c1ad0829) (w 0x1aaa086c3ff0296 0x1240b9411187d2 0xa82024c14f09c6 0xc242eb411385ee))) (q (q (w 0x48e00c860c823b 0x173a093c0c90b95 0xb341a84131867e 0x2ae14880aa828b) (w 0xba0a4c2c505bd 0xa54090402f834a 0x55e148824c8243 0x73208dc12b0235)) (q (w 0xfec0cd41598356 0x45e13f811682bf 0x5a2044c3630111 0x10342eb416187f6) (w 0x5a621885d682c7 0x175a0bfc4330bad 0x77c2eb419b846a 0x68e22585d6833f))))))) (q (q (q (q (q (q (w 0x175a072c0e50bad 0x7642eb41ad875e 0x6d619e85d68363 0x175a0dfc3110bad) (w 0x7742eb41c383b6 0x72e0f085d6838b 0x175a0e6c3b10bad 0x114c2eb41d5861e)) (q (w 0x76e22785d683b3 0x175a0eec4510bad 0x111c18a41df889a 0x26e04d84fe83c3) (w 0x13fa0ddc1bb09fd 0x27c27f40c7818e 0x2f605e84fe813f 0x13fa051c0a309fd))) (q (q (w 0x25c0dc40a18142 0x25e04b82fa8373 0x2aa0f3c1ad03b5 0x1ec10e41f9870e) (w 0xa9410a83bb03f2 0x1334252820506ce 0x102203dc3870942 0x39c0ee41f98906)) (q (w 0x94c00d40e783be 0x2b4035806d01e2 0x22410a80ab0702 0x67c0ed401b8522) (w 0x1b6119844480d7 0x15f2044c17503e5 0x16042be40ad8d7a 0x7f2078c0ad0ada)))) (q (q (q (w 0xa0fec0e50336 0x80e00085cf08ae 0x42b080d30b9d 0x58c0d881dc840f) (w 0x26c16a82fc841f 0x26e19780b90576 0x3242cc810b05f9 0x115c0d840b9847e)) (q (w 0xf1c037809a8217 0x1634085831700fa 0x33c11f80c90172 0x7840d8409b8326) (w 0x21c05b807300fa 0xb4418f82fd013e 0x33c11f80c90136 0xa2c0f040878326))) (q (q (w 0x5740eb8257065e 0x26e15d80cf0362 0x26c03e806f074d 0x33c04382eb0576) (w 0x1f40378172810f 0x9ca04dc3e307d6 0xde404d815d03d2 0xf8c1f382d303fe)) (q (w 0x64c11f808707d6 0x640c0818703a2 0x762043c561040e 0x5b4190809b835a) (w 0x4fc10181b103e2 0xa204fc0870192 0xa61e7810f04ae 0x2de2d4817d0b19))))) (q (q (q (q (w 0xe205cc2550c75 0x7ca085c1c50386 0x173a0aec0310376 0xa20ebc1d1056e) (w 0xa604380b9027e 0x65409b827f0705 0x4de064823f010e 0xe0c08fc11f09bd)) (q (w 0xa409b86770736 0x32411f8087032a 0x2d605a80188053 0xef2014c09f0052) (w 0x27c05a4137840a 0x7a62408396816b 0x40eb8677023d 0x47c1c181e8823f))) (q (q (w 0x2d40848125013e 0x21c064823f06f2 0xa014c0290786 0x66c0ed40878192) (w 0xc8404d8480813f 0x5440e981008137 0x1ae0b1806a816b 0x406185839103bd)) (q (w 0x26e24081c30135 0x68a083c10700f9 0xcbc1e682d103c2 0xa41e841098052) (w 0x47e1b685ca8053 0x17e2092c1b103e1 0x5040f8415189e6 0x75e18581dc8283)))) (q (q (q (w 0x76a0f0c1d503c9 0xcba0f4c1b102c6 0x4540b841ff819e 0x19d42368116822b) (w 0xc7c20c41178002 0x28a0b8c48303be 0x106204ac32d012a 0x56c1f283e9004a)) (q (w 0x25a012c1bd03de 0x4f408540a38452 0x80e06886ca83bf 0x7b40f7812d0901) (w 0x31c0fd8340840f 0x12205ec247017a 0x1f2024c1b102c6 0x172108c1d903aa))) (q (q (w 0x5d40f781f3038a 0x52401542198376 0xae157830d00e2 0xcc2011c2bf0045) (w 0x1741ac41098212 0x28407d80b0843b 0x2160ba80a5010a 0x2861238449040d)) (q (w 0x1b2052c11d041d 0x33c07a406d85de 0xc4c0ee40b185da 0xefc1d281e881eb) (w 0x10602081ec81f7 0x7cc0f781c503f5 0x2f601f80bc823b 0x522103c10b03b5)))))) (q (q (q (q (q (w 0x1bc335414983aa 0x89e0c9807d0372 0x444107830b00e9 0x30c24080f30ca2) (w 0x79a03ac1b1000e 0x1aa079c4350396 0xf40a4406b886a 0x81400785068223)) (q (w 0x4540cb400f871a 0x58c21a806b033e 0x456093800280d7 0x2ae05581670701) (w 0x6ac0ac83d5001d 0x38c158400f85d2 0x19e1518066824f 0xae20a4c4010b9d))) (q (q (w 0x1dc01340cd819a 0x1de02385ce804f 0x17620a4c1490a7d 0xbca0acc2950536) (w 0x61429f41978802 0x153c2e7419f8802 0x1ac05280928357 0x6e40a1843502a6)) (q (w 0x7c40f78163044e 0x6aa035c0cf0362 0xc2c08440938302 0x7140858257019a) (w 0x33c08e40a5819e 0x17405240cd829a 0x24c2b040a5838a 0x4260d880ac8127)))) (q (q (q (w 0x33c0ea81fb03e1 0x4ec10b80f8823b 0xfa40b48139025a 0x7640e8820f024a) (w 0x33408480cf023a 0x336049853f0356 0xb1428d800f0b29 0x115207cc28d0576)) (q (w 0x4242cc80f9014a 0x6ac1b980930362 0x15ea052c46b019a 0x118c0d541098b32) (w 0x15fc1418584823b 0x3a4088802b01ca 0x1f40a082110266 0x7c40dd8589020e))) (q (q (w 0x4740c3810903de 0x33c1c680930356 0x29423580cd01ba 0x7541e281fe8057) (w 0x3e418b807d0422 0x1f42e540e58b4a 0x1ac0a7817300de 0xac23180e502c6)) (q (w 0x6ac2358373014a 0x14fc2b080cd0126 0xa4196402b8006 0x6ac0c5802a8053) (w 0xa612b80288057 0x7f2015c02b0ac1 0x10042ff406b86c2 0x33c24a406f8a8a))))) (q (q (q (q (w 0xa442a0407d8a8a 0x15241f982c30a86 0x24e068828d006a 0x173429581370bc5) (w 0xd415d82c70bee 0x4dc2a040a5804e 0x13ec1f982c30a86 0x24c05285490a7a)) (q (w 0x344101806f007e 0x6bc285830b0216 0x4c42be81d503ca 0xc8c20e854880df) (w 0x7540378495019e 0x1d424a406f88d6 0x5dc01a40938362 0x2ac00940a581a2))) (q (q (w 0xb0c2a185410157 0x15242a2853907e6 0xe34185810b014a 0xac0ea809300de) (w 0xe642a4406f88d6 0x1bc24a80cf0646 0x482037c1d50056 0x11c1f9859b070a)) (q (w 0x15f41a886d902f6 0x80c0cc814d007e 0x1bc185802b08d6 0x74c28584230216) (w 0x176c1af807e8127 0xb0c009815d0a36 0x17fc36c804707e6 0x5ec004859480ff)))) (q (q (q (w 0x146c02581bb0afa 0x173c004c3f30586 0x108c049820300fe 0x11ac0e9810b0a16) (w 0x754185802b03ca 0xc8c20e404b80de 0x2e2037c1d5092a 0x1bc2e74093835a)) (q (w 0x492025c02b0096 0x7540f2804b00ea 0xb1c01a404b8056 0x2ac29c406f81a2) (w 0xfcc2a285430a82 0x1bc1618047070a 0x48401f406f83f2 0xfcc36c84990012))) (q (q (w 0x2960fc8047070a 0x29419f800900fd 0x80c211808100de 0x714085850b03ca) (w 0x582004c1f903a6 0x1f42a1854105d2 0x176c17484f480df 0x48428d407d8bda)) (q (w 0xf4018806f00fa 0x85c146808103e2 0x106428583b506be 0x10d40b480130802) (w 0x240ec81dd083e 0xb0c1f984830002 0x260fc8047070a 0x7640f881690769)))))))) (q (q (q (q (q (q (q (w 0x6c403a820f0026 0x12c2e780010012 0x1a2004c46b0056 0x12e0f781ed0186) (w 0x79423182730b95 0x240d1810b038a 0x5f42c240698056 0x22037c5450792)) (q (w 0x794014807d8d82 0x42c068802b038a 0x118c004402980d2 0x1a0c18b828480d3) (w 0xa1203fc13f0826 0x76a040c413073e 0x8f433d40a587ce 0x73c28d825d0157))) (q (q (w 0x15040a58423001e 0x11ac2a285390a76 0x2ac1f180a48173 0x60c2ca800f0a36) (w 0xa641e680810172 0x7641858323064a 0x6b404980310136 0x1fc0b6831703e2)) (q (w 0x172c09f81fd00d6 0x24015846b00d2 0x4fc03e40098052 0xac0048075024a) (w 0xe440eb40098006 0xa620d85ce801f 0x11aa015c21f02a9 0x9ec0aa4069823e)))) (q (q (q (w 0x168c10f833a80d7 0x87c1bc833a80fb 0x2cc0e6407f887e 0x110403f81708103) (w 0x24e00480c90d0e 0x3c204ac2ef0129 0x3440f981390126 0x1102049c1b10216)) (q (w 0x7bc02581d90642 0x65419d404b8d0e 0x7cc10f81390137 0x42c04980d1091a) (w 0x2406486870096 0xa4153853e8127 0x2960048093037a 0x29204fc1b5013d))) (q (q (w 0x2404981bd015a 0xa420b82d6814b 0x58c04981bd0afa 0x15f40628009014a) (w 0xa60048093037a 0x12e101810b0095 0x5f42cd81270b29 0x33c003802700de)) (q (w 0x13c040815480df 0xabc0608101046e 0x1bc05883910616 0x1c06485cb0d0e) (w 0x8cc28580cf00a6 0x14fc02f804b037a 0x1be0e181c50292 0xa4037838f0095))))) (q (q (q (q (w 0x2ca037c46b0012 0x892040c17d0886 0x199c2bf8201058a 0x1614149825f00ce) (w 0x10f416c80810a36 0x66c19980d70766 0x4bc0ea81d903ba 0x1bc00781f103ca)) (q (w 0x33c02983870d0e 0x17c119850b0b96 0x52404e80c900d2 0x1c02581bd08d6) (w 0x3e01480090a7e 0xc2c01380350485 0xcc411c832b03aa 0x3c15d85530cea))) (q (q (w 0x1a1c29f8007019e 0x3e01480090192 0x2cc013c19b0075 0x70406485cb0afa) (w 0x8cc07781b30a16 0xd4201ac04b037a 0x12c0de80350826 0x83c0f08124806b)) (q (w 0x3c01a846a8077 0x2434380290076 0x19e1f98350806b 0xa401d804b037a) (w 0x2401a800f0d0e 0x3bc059857c806b 0x7ac04f806708d6 0x142c01a848100ea)))) (q (q (q (w 0x8cc00781c10366 0xa42e5804b037a 0x2600486870192 0x3e2d380010b49) (w 0x87c21f80a30881 0xd623380088053 0x3f201dc687087d 0x6fc0ee404b8b72)) (q (w 0x170410480da80cf 0xf54133831b031a 0x59c0b282870512 0x854082814b02be) (w 0xb3c25b849b0666 0x77c044406989a2 0x1be0ba823303de 0x173a03ac4670c21))) (q (q (w 0x172c040c4690c7e 0x19a049c0090cf2 0x1a1c09e81e50216 0x8fc04d40678722) (w 0x276343848d0cfa 0x7c402e813301b1 0x5e42d3805d8362 0x296232858c8147)) (q (w 0x1dc0ba805d0159 0xb2202ec5cb0126 0x2c62d380ab8906 0x17205cc4f30b35) (w 0xe202ec0090102 0x6c4138814101b2 0x7a434381b88073 0x64c01c81ad01e6)))))) (q (q (q (q (q (w 0x58c31f860d0103 0x15f40418179001e 0x20e055856c801f 0x1cc0d381f70bfd) (w 0xf7c0b7850b00ca 0xefc07480eb063a 0x83c1d282ff06a6 0x18fc308868703d2)) (q (w 0xb405881630362 0x4ac0bc802f0232 0x137400584670106 0x132425b84d10916) (w 0xd7c1bb84c5099e 0x38c0d2800f070e 0x3e199857d009a 0x1582016c1630101))) (q (q (w 0x742be402f8126 0x1ce0d6803880cb 0xe40c980f30371 0x1194307408182c6) (w 0x2ae0c3800e8107 0x194055802d0b11 0x24049805d005e 0x174007846908d6)) (q (w 0x3e049800908d6 0xb60e2821d0215 0x1760d082e5014d 0x742032c63f0245) (w 0x29e0de80490302 0x2ae2d4805d0b21 0x76401e817f0625 0xe403981db007b)))) (q (q (q (w 0x2ac0b181b100c2 0x29c04180110302 0x11ac2cc8065005e 0xbe00780930012) (w 0x42c02180170109 0x15cc0f781f30236 0x1242d380ed02ea 0x18e41034043837a)) (q (w 0x2d402180290046 0x6f410f807f0676 0x242358687091a 0x18fc2b6802f0772) (w 0x2403a8093001e 0xbc234802f0c7e 0x153c2b6400f8012 0x222014c06f0047))) (q (q (w 0x1c428781e50332 0xad4046808b009e 0x6c1108601002e 0x17441278205053e) (w 0x38c23385e50c22 0x2c26684a5070e 0xccc1bb84c509a2 0x51c0ba835f009a)) (q (w 0x13cc23385f8802f 0x16a200bc01700ea 0x264003801708ce 0x11ac00780090052) (w 0x36006810e802f 0x178c146829708f2 0x9a407a401b8bee 0x7c405f800d07c6))))) (q (q (q (q (w 0x240f183b70216 0x3540fa400d8d0e 0xa610a803702be 0x6c00682ab0bfe) (w 0x11ac1af83330012 0x362fb800f0bc6 0x19c2ff829700d1 0x242e685e3001a)) (q (w 0x13440058387001e 0x36235835f0666 0xa3415a80290581 0x120c27984190bb2) (w 0x2c0078009001a 0x11ac1af833309a2 0x2c05c85ce8017 0x69c027805b00a2))) (q (q (w 0x17c28583690166 0x1294262804d000e 0x11ac1bb84c9099a 0x15f403b8017034a) (w 0x1a5c0a8400b8046 0x119c00585e50c22 0xddc2668475002e 0x3c004846b00ee)) (q (w 0x1cc0f4400b8afa 0x169c26e80fa801b 0x4ac0bc824f0992 0x48c2f1838706ee) (w 0x3c00486870a9e 0x11ac00583650afa 0x3fc051860c802f 0x414e860e8037)))) (q (q (q (w 0x5d404085808047 0x15f4011860d0036 0x153c03a401b81fe 0x2c00b801b0047) (w 0x5f407b400b8012 0x342af40178016 0x172c343817d002e 0x3200bc57d0016)) (q (w 0x61c2c480ad0d0e 0x11a4005801701fe 0x1952006c00b0012 0x5e052800702fa) (w 0x61c00b84650add 0x24005800d014a 0x7b40b581ee8017 0x2c0de809d005a))) (q (q (w 0x7bc0ef81f2801b 0x55a00bc1750376 0x18c428d860105c6 0x119c127861109e6) (w 0x642e585b5002e 0x24007800b001a 0x22007c56108d6 0x3c00680178746)) (q (w 0x4402e850a801f 0x1844233860d0432 0x76c1ed803c8037 0x58c0d8803900e6) (w 0xa40c080aa8053 0x119430782190022 0x3fc2a7801b08d2 0x24005800d001e))))))) (q (q (q (q (q (q (w 0x2cc285400b88d6 0x2c10981aa801b 0x123400c809a801f 0x12a008c1bd043e) (w 0xcc0f6810b008a 0x6e0de8049027e 0x4600786870021 0x1582014c0c70215)) (q (w 0x4404d80d30036 0x6f410f848d0016 0x7ca005c687001e 0x172a007c1ed0052) (w 0x2400580190046 0x4400580168023 0x7f2008c0270017 0x6142ae400b8016))) (q (q (w 0x11a400585ca802f 0x183a005c0110012 0x3a008c6110002 0x2c01f8561026a) (w 0x2c05e801c801f 0x1aa007c00f0afa 0x32c085401983a6 0x158400dc05304a2)) (q (w 0x153c2d3401d8016 0x740bc800b0042 0x6c056401d8afa 0x6e00e800b0042) (w 0xac00ec2d101cd 0xec0e9838b0882 0xee414281ed0906 0x704343813500ee)))) (q (q (q (w 0x7404b40218ac2 0x7040578020803b 0x83c04f80408043 0x9a011c1b1048e) (w 0x7422040218042 0x120c01d81c70716 0x70416b86870002 0x600480ff0016)) (q (w 0x1a1c0008023002d 0x15f4010800b0382 0x600d800b001e 0x2c0e0868700c5) (w 0x382000c0010012 0x4d431f85e50cba 0x179200bc2e300b6 0x124423a86970c7e))) (q (q (w 0x5c2b780df0176 0x184400881290a16 0x1c05b401180b6 0x61c2c680110ade) (w 0x8ea003c58d0022 0x152c0c486110952 0x42c685f9000e 0x2c004846b001e)) (q (w 0x1e23485ce8003 0x10fc1ce800909e6 0x3e00581c10d0e 0x1a1c057801904a1) (w 0x1582008c4830382 0x44c2be8011030a 0x1c34381c10972 0x10fc1ce800f0a7e))))) (q (q (q (q (w 0x2c00486870382 0xe82000c0010006 0x2c0048131002a 0xd4000c0010006) (w 0x24000846500ee 0x1e40a285948003 0x1dc22f80008007 0x1dc22b85cb010e)) (q (w 0x36c14740078002 0x118400340098342 0x90404a400b8002 0x2c16185ce801f) (w 0x834105808e8023 0x3e34c800e802b 0xcea00bc4010435 0x88c220842b001e))) (q (q (w 0xc4177823300da 0x1802007c0070772 0x1c1d486030c5e 0x6600085cf08d6) (w 0x15f42e7800b002d 0x16c054800c802f 0x158c2ec85950026 0xdec0c8859c801b)) (q (w 0x168c0d9807d0752 0x131428584d1085e 0xe1c1dc86dd0166 0x11ac0718001000e) (w 0x100400686290026 0x1c235800f084e 0x62006c5cf0022 0xd1400984c509a2)))) (q (q (q (w 0x2c00685f90bca 0x173c2be846b002e 0x1802006c0070022 0xd6c15486dd0462) (w 0x400383870bca 0x173c23580e30022 0x142c0598012802f 0x45c00781b300aa)) (q (w 0x2c236853f002e 0x1c235800d09e6 0x1c22c857d0b9e 0x69c00a400d8002) (w 0x52c08684b3093a 0x6dc2ca850b084a 0x9402b80910392 0x3c0de815904be))) (q (q (w 0x179428885b30bb6 0x14fc2138011000e 0x2c00983330802 0x146c23585610002) (w 0x2200ac5cf001a 0x1674285826305ce 0x2440db840304ea 0x6f416e8057000a)) (q (w 0x16fc24d8475001e 0x131426686010a3a 0x81425082a500f6 0x109c1c3851b002a) (w 0xd7c19984010a7e 0x1584000800b0026 0x11ac00385cf001a 0xf8c1f0818e800b)))))) (q (q (q (q (w 0x2c002846d04c2 0x1c22c85cf0022 0x67c2e740058002 0x12004c00b000a) (w 0x362e7800b032e 0x342f282db0b29 0x4600880090afa 0x56c2d0814f0b39)) (q (w 0x3400781bd00ae 0x11d4200853f084e 0x11ac008819d099a 0x1074236851b000e) (w 0x242be800b000a 0x96c2d4400f8b9e 0x122408180e9001e 0x4400f819d099e))) (q (q (w 0x107429f846d0a36 0x242be84270802 0x3742e7800b001a 0x11ac00283710256) (w 0x1c0008459000e 0x16000800708ba 0x1e000846100ed 0x173c00084570229)) (q (w 0x101c1304009808e 0x1164000400b8b9e 0x1174004400d8012 0x9842e740098002) (w 0x8ec0e083f707c2 0x2400581310afa 0x173a005c005001a 0x46200800f8012)))) (q (q (w 0xeec36c400b8016 0x5ec00184270026 0x15f429f804700b2 0x10741dd86028007) (w 0x28400981c10bca 0x16402382c30006 0x15f4008800d0a7e 0x14235800f067e)) (w 0xe005851b0012 0x117c0014005800e 0x6a41a58001000a 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2320383 : (runProg 5 (evenMask 217) (s2320383,get4 s2320383 0) p2320383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h64 h66 h73 h81 h82 h96 h113 h116 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1712,(R u121 Z3026 121),Z4145⟩,⟨Z585,Z2170,Z3439,Z585⟩,⟨Z973,Z2383,Z3900,Z973⟩,⟨(R u28 Z1403 28),Z2757,Z4024,(R u28 Z1403 28)⟩⟩,⟨⟨Z184,Z1844,(R u57 Z3106 57),Z184⟩,⟨Z699,Z2236,Z3653,Z699⟩,⟨(R u71 Z1169 71),Z2465,Z3926,(R u71 Z1169 71)⟩,⟨Z1508,Z2802,Z4044,Z1508⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1941 101),(R (R Z3207 u122 122) u128 128),(R u71 (R Z333 u69 69) 71)⟩,⟨Z791,Z2265,Z3733,Z791⟩,⟨(R u96 Z1228 96),(R Z2565 u58 58),Z3948,(R u96 Z1228 96)⟩,⟨(R u96 Z1541 96),Z2888,Z4088,(R u96 Z1541 96)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u57 Z2070 57),(R u64 Z3272 64),(R (R Z488 u66 66) u73 73)⟩,⟨Z881,Z2341,Z3833,Z881⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z2649,Z3986,(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z1594,(R u121 Z2935 121),Z4110,Z1594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1728,(R u121 Z3036 121),Z4156⟩,⟨(R Z596 u92 92),Z2195,Z3515,(R Z596 u92 92)⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z2411,Z3906,(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨(R u28 Z1410 28),Z2769,Z4030,(R u28 Z1410 28)⟩⟩,⟨⟨(R Z189 u66 66),(R u101 Z1891 101),(R u121 Z3132 121),(R Z189 u66 66)⟩,⟨(R u71 Z733 71),Z2252,Z3670,(R u71 Z733 71)⟩,⟨Z1182,Z2479,Z3932,Z1182⟩,⟨Z1519,Z2811,Z4048,Z1519⟩⟩,⟨⟨(R u71 Z368 71),(R u101 (R u71 Z2000 71) 101),Z3237,(R u71 Z368 71)⟩,⟨(R u96 Z800 96),Z2269,Z3778,(R u96 Z800 96)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3957,(R u57 Z1242 57)⟩,⟨Z1553,(R (R Z2906 u116 116) u128 128),Z4094,Z1553⟩⟩,⟨⟨Z503,(R u121 Z2093 121),(R u64 Z3281 64),Z503⟩,⟨Z917,Z2348,Z3854,Z917⟩,⟨Z1355,Z2654,Z3993,Z1355⟩,⟨(R u96 Z1634 96),(R u121 Z2941 121),Z4114,(R u96 Z1634 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1760 u66 66),(R u121 Z3041 121),Z4165⟩,⟨Z609,Z2225,Z3569,Z609⟩,⟨Z1028,Z2427,Z3915,Z1028⟩,⟨Z1495,Z2780,Z4034,Z1495⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1901 101),(R u121 Z3142 121),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z742 71),Z2257,Z3712,(R u71 Z742 71)⟩,⟨Z1215,(R Z2487 u128 128),Z3937,Z1215⟩,⟨(R u96 Z1529 96),Z2843,Z4059,(R u96 Z1529 96)⟩⟩,⟨⟨Z446,Z2029,(R Z3260 u128 128),Z446⟩,⟨(R u96 Z804 96),(R u101 Z2304 101),Z3784,(R u96 Z804 96)⟩,⟨(R u121 Z1268 121),Z2615,Z3963,(R u121 Z1268 121)⟩,⟨(R u96 Z1582 96),(R (R Z2911 u116 116) u128 128),Z4099,(R u96 Z1582 96)⟩⟩,⟨⟨Z526,(R Z2140 u58 58),Z3328,Z526⟩,⟨Z935,Z2365,Z3876,Z935⟩,⟨(R Z1389 u92 92),Z2660,Z3998,(R Z1389 u92 92)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R u57 Z3001 57),Z4134,(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩⟩⟩,⟨⟨⟨Z156,Z1818,(R (R (R Z3101 u92 92) u122 122) u128 128),Z156⟩,⟨Z678,Z2231,Z3579,Z678⟩,⟨Z1102,Z2437,Z3921,Z1102⟩,⟨Z1500,Z2791,Z4040,Z1500⟩⟩,⟨⟨(R u71 Z327 71),(R u101 Z1934 101),Z3158,(R u71 Z327 71)⟩,⟨Z754,Z2261,Z3718,Z754⟩,⟨(R u96 Z1222 96),Z2541,Z3943,(R u96 Z1222 96)⟩,⟨(R u96 Z1537 96),Z2859,Z4084,(R u96 Z1537 96)⟩⟩,⟨⟨Z456,Z2059,(R u64 Z3266 64),Z456⟩,⟨Z873,Z2329,Z3792,Z873⟩,⟨(R Z1313 u58 58),Z2620,Z3978,(R Z1313 u58 58)⟩,⟨(R u96 Z1586 96),(R u57 Z2926 57),Z4105,(R u96 Z1586 96)⟩⟩,⟨⟨Z546,Z2158,Z3339,Z546⟩,⟨Z961,Z2374,Z3885,Z961⟩,⟨(R u28 Z1396 28),(R u101 Z2729 101),Z4016,(R u28 Z1396 28)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u57 Z3012 57),Z4138,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z1724,(R u121 Z3027 121),Z4151⟩,⟨Z590,Z2191,Z3458,Z590⟩,⟨Z993,Z2385,Z3902,Z993⟩,⟨(R u28 Z1404 28),Z2758,Z4025,(R u28 Z1404 28)⟩⟩,⟨⟨Z185,Z1862,(R u57 Z3112 57),Z185⟩,⟨Z702,Z2237,Z3656,Z702⟩,⟨(R u71 Z1172 71),Z2468,Z3927,(R u71 Z1172 71)⟩,⟨Z1509,Z2804,Z4045,Z1509⟩⟩,⟨⟨(R u71 Z363 71),(R u101 (R u71 Z1988 71) 101),(R Z3209 u122 122),(R u71 Z363 71)⟩,⟨(R u96 Z794 96),Z2266,Z3763,(R u96 Z794 96)⟩,⟨Z1231,(R Z2566 u58 58),Z3951,Z1231⟩,⟨(R u96 Z1542 96),Z2889,Z4090,(R u96 Z1542 96)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R u57 Z2074 57),(R u64 Z3275 64),(R (R Z491 u66 66) u73 73)⟩,⟨Z882,Z2342,Z3835,Z882⟩,⟨Z1341,Z2650,Z3987,Z1341⟩,⟨Z1597,(R u121 Z2937 121),Z4111,Z1597⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1729,(R u121 Z3037 121),Z4157⟩,⟨(R Z597 u92 92),Z2220,Z3534,(R Z597 u92 92)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z2414,Z3908,(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨(R u28 Z1414 28),Z2770,Z4031,(R u28 Z1414 28)⟩⟩,⟨⟨(R Z190 u66 66),(R u101 Z1892 101),(R u121 Z3136 121),(R Z190 u66 66)⟩,⟨(R u71 Z736 71),Z2253,Z3707,(R u71 Z736 71)⟩,⟨Z1195,(R Z2484 u128 128),Z3933,Z1195⟩,⟨Z1520,Z2824,Z4049,Z1520⟩⟩,⟨⟨(R u71 Z369 71),Z2022,Z3257,(R u71 Z369 71)⟩,⟨(R u96 Z801 96),Z2271,Z3780,(R u96 Z801 96)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3958,(R u57 Z1248 57)⟩,⟨Z1566,(R (R Z2907 u116 116) u128 128),Z4096,Z1566⟩⟩,⟨⟨Z509,(R u121 Z2096 121),Z3319,Z509⟩,⟨Z921,Z2356,Z3861,Z921⟩,⟨Z1367,Z2657,Z3994,Z1367⟩,⟨(R u96 Z1635 96),(R u121 Z2944 121),Z4115,(R u96 Z1635 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1761 u66 66),Z3052,Z4166⟩,⟨(R (R Z647 u69 69) u73 73),Z2226,Z3570,(R (R Z647 u69 69) u73 73)⟩,⟨Z1032,Z2430,Z3916,Z1032⟩,⟨Z1496,Z2781,Z4037,Z1496⟩⟩,⟨⟨(R u71 Z319 71),(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121),(R u71 Z319 71)⟩,⟨(R u71 Z746 71),Z2258,Z3713,(R u71 Z746 71)⟩,⟨(R u96 Z1217 96),(R u57 Z2490 57),Z3938,(R u96 Z1217 96)⟩,⟨(R u96 Z1530 96),Z2850,Z4079,(R u96 Z1530 96)⟩⟩,⟨⟨Z451,Z2030,(R Z3261 u128 128),Z451⟩,⟨Z806,(R u101 Z2307 101),Z3786,Z806⟩,⟨(R u121 Z1274 121),Z2616,Z3967,(R u121 Z1274 121)⟩,⟨(R u96 Z1583 96),(R u57 Z2923 57),Z4100,(R u96 Z1583 96)⟩⟩,⟨⟨Z529,(R Z2141 u58 58),Z3333,Z529⟩,⟨Z948,Z2367,Z3877,Z948⟩,⟨(R Z1390 u92 92),Z2662,Z4000,(R Z1390 u92 92)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R u57 Z3003 57),Z4135,(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩⟩⟩,⟨⟨⟨Z157,Z1839,(R (R (R Z3102 u92 92) u116 116) u122 122),Z157⟩,⟨Z688,Z2232,Z3589,Z688⟩,⟨(R u71 Z1161 71),(R u64 Z2443 64),Z3922,(R u71 Z1161 71)⟩,⟨Z1505,Z2793,Z4041,Z1505⟩⟩,⟨⟨(R u71 Z328 71),(R u101 Z1936 101),(R Z3183 u58 58),(R u71 Z328 71)⟩,⟨Z771,Z2262,Z3721,Z771⟩,⟨(R u96 Z1223 96),Z2548,Z3944,(R u96 Z1223 96)⟩,⟨(R u96 Z1538 96),Z2862,Z4085,(R u96 Z1538 96)⟩⟩,⟨⟨Z459,Z2060,(R u64 Z3267 64),Z459⟩,⟨Z875,Z2330,Z3805,Z875⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R Z2641 u113 113) u116 116),Z3979,(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨(R u96 Z1588 96),(R u57 Z2927 57),Z4106,(R u96 Z1588 96)⟩⟩,⟨⟨Z548,(R Z2164 u122 122),Z3384,Z548⟩,⟨(R Z966 u81 81),Z2377,Z3895,(R Z966 u81 81)⟩,⟨(R u28 Z1397 28),(R u101 Z2736 101),Z4017,(R u28 Z1397 28)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u57 Z3013 57),Z4139,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨Z61,Z1726,(R u121 Z3028 121),Z4154⟩,⟨(R Z593 u92 92),Z2193,Z3479,(R Z593 u92 92)⟩,⟨Z1002,Z2388,Z3904,Z1002⟩,⟨(R u28 Z1408 28),Z2764,Z4026,(R u28 Z1408 28)⟩⟩,⟨⟨Z186,(R Z1868 u116 116),(R u57 Z3118 57),Z186⟩,⟨Z704,Z2238,Z3658,Z704⟩,⟨(R u71 Z1174 71),Z2470,Z3928,(R u71 Z1174 71)⟩,⟨Z1517,Z2806,Z4046,Z1517⟩⟩,⟨⟨(R u71 Z365 71),(R u101 (R u71 Z1997 71) 101),(R (R Z3210 u122 122) u128 128),(R u71 Z365 71)⟩,⟨(R u96 Z796 96),Z2267,Z3775,(R u96 Z796 96)⟩,⟨Z1235,(R Z2567 u58 58),Z3952,Z1235⟩,⟨Z1544,Z2895,Z4091,Z1544⟩⟩,⟨⟨Z493,(R u57 Z2076 57),(R u64 Z3276 64),Z493⟩,⟨Z883,Z2345,Z3837,Z883⟩,⟨(R u28 Z1346 28),Z2651,Z3990,(R u28 Z1346 28)⟩,⟨Z1598,(R u121 Z2938 121),Z4112,Z1598⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1732,(R u121 Z3038 121),Z4162⟩,⟨(R Z598 u92 92),Z2223,Z3566,(R Z598 u92 92)⟩,⟨(R (R Z1021 u92 92) u116 116),Z2415,Z3913,(R (R Z1021 u92 92) u116 116)⟩,⟨Z1469,Z2771,Z4032,Z1469⟩⟩,⟨⟨Z264,(R u101 Z1898 101),(R u121 Z3137 121),Z264⟩,⟨(R u71 Z739 71),Z2255,Z3708,(R u71 Z739 71)⟩,⟨(R u96 Z1210 96),(R Z2485 u128 128),Z3934,(R u96 Z1210 96)⟩,⟨(R u96 Z1527 96),Z2837,Z4052,(R u96 Z1527 96)⟩⟩,⟨⟨(R u71 Z370 71),Z2023,(R Z3258 u128 128),(R u71 Z370 71)⟩,⟨Z802,(R u37 Z2290 37),Z3782,Z802⟩,⟨(R u57 Z1253 57),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3960,(R u57 Z1253 57)⟩,⟨(R u96 Z1580 96),(R Z2909 u128 128),Z4097,(R u96 Z1580 96)⟩⟩,⟨⟨Z512,Z2117,Z3321,Z512⟩,⟨Z926,Z2358,Z3868,Z926⟩,⟨Z1384,Z2658,Z3996,Z1384⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z4132,(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1773,(R (R (R Z3099 u116 116) u122 122) u128 128),Z4167⟩,⟨(R (R Z651 u69 69) u73 73),Z2227,Z3577,(R (R Z651 u69 69) u73 73)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2434,Z3919,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1498,Z2788,Z4038,Z1498⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1932 101),(R u121 Z3144 121),(R u71 Z320 71)⟩,⟨(R u71 Z748 71),Z2259,Z3715,(R u71 Z748 71)⟩,⟨(R u96 Z1219 96),(R u57 Z2499 57),Z3939,(R u96 Z1219 96)⟩,⟨Z1531,Z2855,Z4080,Z1531⟩⟩,⟨⟨Z452,Z2054,(R Z3262 u128 128),Z452⟩,⟨Z833,(R u101 Z2311 101),Z3789,Z833⟩,⟨(R (R Z1282 u73 73) u81 81),Z2618,Z3972,(R (R Z1282 u73 73) u81 81)⟩,⟨(R u96 Z1584 96),(R u57 Z2924 57),Z4101,(R u96 Z1584 96)⟩⟩,⟨⟨(R Z541 u73 73),(R Z2143 u58 58),Z3337,(R Z541 u73 73)⟩,⟨Z950,Z2371,Z3881,Z950⟩,⟨(R Z1391 u92 92),Z2663,Z4004,(R Z1391 u92 92)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u57 Z3010 57),Z4136,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨Z160,Z1842,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128),Z160⟩,⟨Z691,Z2233,Z3593,Z691⟩,⟨(R u71 Z1165 71),(R u64 Z2452 64),Z3923,(R u71 Z1165 71)⟩,⟨Z1506,Z2794,Z4042,Z1506⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1937 101),(R (R Z3205 u122 122) u128 128),(R u71 Z330 71)⟩,⟨(R u96 Z787 96),Z2263,Z3722,(R u96 Z787 96)⟩,⟨(R u96 Z1225 96),(R Z2562 u58 58),Z3946,(R u96 Z1225 96)⟩,⟨(R u96 Z1539 96),(R u64 Z2867 64),Z4086,(R u96 Z1539 96)⟩⟩,⟨⟨Z478,Z2064,(R u64 Z3269 64),Z478⟩,⟨Z877,Z2336,Z3828,Z877⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z2644 u113 113) u116 116),Z3981,(R (R Z1337 u92 92) u122 122)⟩,⟨(R u96 Z1589 96),(R u57 Z2928 57),Z4108,(R u96 Z1589 96)⟩⟩,⟨⟨Z568,(R Z2166 u122 122),Z3385,Z568⟩,⟨(R Z969 u81 81),Z2380,Z3896,(R Z969 u81 81)⟩,⟨(R u28 Z1398 28),(R u101 Z2742 101),Z4021,(R u28 Z1398 28)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u57 Z3014 57),Z4141,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z1727,(R u121 Z3029 121),Z4155⟩,⟨(R Z595 u92 92),Z2194,Z3509,(R Z595 u92 92)⟩,⟨(R (R Z1017 u82 82) u92 92),Z2409,Z3905,(R (R Z1017 u82 82) u92 92)⟩,⟨(R u28 Z1409 28),Z2766,Z4027,(R u28 Z1409 28)⟩⟩,⟨⟨Z187,(R u37 (R Z1888 u5 5) 37),(R u57 Z3123 57),Z187⟩,⟨Z705,Z2243,Z3665,Z705⟩,⟨(R u71 Z1175 71),Z2474,Z3930,(R u71 Z1175 71)⟩,⟨Z1518,Z2807,Z4047,Z1518⟩⟩,⟨⟨(R u71 Z367 71),(R u101 (R u71 Z1999 71) 101),Z3211,(R u71 Z367 71)⟩,⟨(R u96 Z798 96),Z2268,Z3776,(R u96 Z798 96)⟩,⟨(R u57 Z1239 57),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3954,(R u57 Z1239 57)⟩,⟨Z1551,Z2901,Z4092,Z1551⟩⟩,⟨⟨Z497,(R u57 Z2080 57),(R u64 Z3278 64),Z497⟩,⟨Z884,Z2347,Z3840,Z884⟩,⟨(R u28 Z1349 28),Z2653,Z3991,(R u28 Z1349 28)⟩,⟨Z1605,(R u121 Z2940 121),Z4113,Z1605⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1755,(R u121 Z3040 121),Z4163⟩,⟨Z605,Z2224,Z3568,Z605⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z2418,Z3914,(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨Z1470,Z2772,Z4033,Z1470⟩⟩,⟨⟨Z267,(R u101 Z1899 101),(R u121 Z3138 121),Z267⟩,⟨(R u71 Z740 71),Z2256,Z3710,(R u71 Z740 71)⟩,⟨(R u96 Z1213 96),(R Z2486 u128 128),Z3936,(R u96 Z1213 96)⟩,⟨(R u96 Z1528 96),Z2841,Z4056,(R u96 Z1528 96)⟩⟩,⟨⟨Z440,Z2028,(R Z3259 u128 128),Z440⟩,⟨(R u96 Z803 96),Z2299,Z3783,(R u96 Z803 96)⟩,⟨(R u121 Z1265 121),Z2594,Z3962,(R u121 Z1265 121)⟩,⟨(R u96 Z1581 96),(R (R Z2910 u116 116) u128 128),Z4098,(R u96 Z1581 96)⟩⟩,⟨⟨Z525,(R Z2138 u58 58),Z3322,Z525⟩,⟨Z932,Z2361,Z3875,Z932⟩,⟨(R Z1388 u92 92),Z2659,Z3997,(R Z1388 u92 92)⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),Z2999,Z4133,(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z1817,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128),Z141⟩,⟨Z652,Z2228,Z3578,Z652⟩,⟨Z1076,Z2435,Z3920,Z1076⟩,⟨Z1499,Z2790,Z4039,Z1499⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1933 101),(R u121 Z3149 121),(R u71 Z321 71)⟩,⟨(R u71 Z749 71),Z2260,Z3716,(R u71 Z749 71)⟩,⟨Z1221,(R u57 Z2503 57),Z3940,Z1221⟩,⟨Z1533,Z2858,Z4083,Z1533⟩⟩,⟨⟨Z453,Z2057,(R u64 Z3265 64),Z453⟩,⟨Z871,(R u101 Z2317 101),Z3791,Z871⟩,⟨Z1288,Z2619,Z3974,Z1288⟩,⟨(R u96 Z1585 96),(R u57 Z2925 57),Z4102,(R u96 Z1585 96)⟩⟩,⟨⟨(R Z545 u73 73),Z2154,Z3338,(R Z545 u73 73)⟩,⟨Z952,Z2372,Z3884,Z952⟩,⟨(R Z1392 u92 92),Z2722,Z4008,(R Z1392 u92 92)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u57 Z3011 57),Z4137,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨Z161,Z1843,Z3105,Z161⟩,⟨Z697,Z2234,Z3620,Z697⟩,⟨(R u71 Z1167 71),Z2462,Z3924,(R u71 Z1167 71)⟩,⟨Z1507,Z2799,Z4043,Z1507⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1939 101),(R (R Z3206 u122 122) u128 128),(R u71 Z331 71)⟩,⟨(R u96 Z790 96),Z2264,Z3724,(R u96 Z790 96)⟩,⟨(R u96 Z1226 96),(R Z2563 u58 58),Z3947,(R u96 Z1226 96)⟩,⟨(R u96 Z1540 96),Z2882,Z4087,(R u96 Z1540 96)⟩⟩,⟨⟨Z482,(R u57 Z2067 57),(R u64 Z3270 64),Z482⟩,⟨Z879,Z2340,Z3830,Z879⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z2648,Z3982,(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z1592,(R (R u57 Z2929 57) u58 58),Z4109,Z1592⟩⟩,⟨⟨Z577,(R Z2167 u122 122),Z3390,Z577⟩,⟨Z970,Z2382,Z3898,Z970⟩,⟨(R u28 Z1402 28),Z2753,Z4022,(R u28 Z1402 28)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u57 Z3015 57),Z4144,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2320383 ok2320383)
