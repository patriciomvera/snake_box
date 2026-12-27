import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2482633 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12214255623) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102266259726498) (lf 14832738501) (lf 7449976881)) (node (node (lf 1187857) (lf 116560447045686) (lf 1187857) (lf 1187857)) (lf 12550824099) (lf 6376104027) (lf 16846119099)) (node (node (lf 837756402579759250) (lf 15033172047) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356211759) (lf 6510321697) (lf 3211529)) (node (lf 12013838499) (lf 55531042021381) (lf 7047274569) (lf 3293515))) (node (node (node (lf 78582687194285503361908741) (lf 15033171975) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3154468903) (lf 5436448841) (lf 811059)) (node (node (lf 11879587985) (lf 125356808634426) (lf 11879587985) (lf 11879587985)) (lf 105015642742935) (lf 53332555816989) (lf 1153060609606910140)) (node (node (lf 8117414157133615939724) (lf 123159664394326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691372703) (lf 6913040483) (lf 3326231)) (node (lf 125905424130211) (lf 127008023060679) (lf 128108541542568) (lf 3375461))) (node (node (node (lf 40134925950981) (lf 109961632350236) (lf 40134925950981) (lf 40134925950981)) (lf 1450033) (lf 14295916691) (lf 974935)) (node (node (lf 1237015) (lf 13422362691) (lf 1237015) (lf 1237015)) (lf 7010609527555859234970) (lf 123709890928845) (lf 141304358887615)) (node (lf 14966579355) (lf 1441187619047702576) (lf 13134568226422339960868) (lf 3457321)) (node (lf 100616656707747) (lf 1044949476249747652) (lf 7315742821) (lf 3457393))) (node (node (node (lf 112710479126669) (lf 11274936360) (lf 112710479126669) (lf 112710479126669)) (lf 106114751733905) (lf 122609976631495) (lf 8523849851)) (node (node (lf 10738647176) (lf 16913031292) (lf 10738647176) (lf 10738647176)) (lf 8389107741) (lf 69825498701855) (lf 141304157438144)) (node (lf 123708011454623) (lf 1153027620231151776) (lf 108203214782563847118569510) (lf 3375425)) (node (lf 10920940892388331913224) (lf 1794243) (lf 138554371817676) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 12885426183) (lf 1204359) (lf 1204359)) (lf 3288686629) (lf 14832738445) (lf 1657385143260479536)) (node (node (lf 2214731785) (lf 126456051843126) (lf 2214731785) (lf 2214731785)) (lf 1540274) (lf 6107586587) (lf 1711436586065690684)) (node (node (lf 1286173) (lf 15435874383) (lf 1286173) (lf 1286173)) (lf 69823350956063) (lf 123710025212113) (lf 3326221)) (node (lf 15235080355) (lf 112713432342661) (lf 7047258153) (lf 3178833))) (node (node (node (lf 13221601413) (lf 15435874311) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 5436416017) (lf 2023635)) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (lf 1107986125593821334) (lf 68725987057693) (lf 2089087)) (node (node (lf 2214846487) (lf 139652339056726) (lf 2214846487) (lf 2214846487)) (lf 105015911309487) (lf 6913024035) (lf 3522845)) (node (lf 125905424130181) (lf 1646665) (lf 7315742763) (lf 3539301))) (node (node (node (lf 13490004101) (lf 117658213859356) (lf 13490004101) (lf 13490004101)) (lf 4362477615) (lf 8043744303020015894674) (lf 8523800631)) (node (node (lf 10671546515) (lf 1695939) (lf 10671546515) (lf 10671546515)) (lf 9224218816401005428890) (lf 123709890863261) (lf 9445881521099734106302)) (node (lf 1318945) (lf 1441187618913386528) (lf 128108474179749) (lf 3457325)) (node (lf 127005875314855) (lf 1044949476249747592) (lf 7315693645) (lf 3391859))) (node (node (node (lf 647199) (lf 123156577386536) (lf 647199) (lf 647199)) (lf 3959873587) (lf 999917328870719638) (lf 8523833451)) (node (node (lf 1310856) (lf 13893173320) (lf 1310856) (lf 1310856)) (lf 16980091067) (lf 123710025162911) (lf 3227907)) (node (lf 106113677893777) (lf 581699) (lf 9076870068535266394278) (lf 3506497)) (node (lf 97318121808009) (lf 1679437) (lf 8523735147) (lf 3506557)))) (node (node (node (node (lf 873787397950718084) (lf 13422878792) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365925) (lf 647239) (lf 1657384043480219696)) (node (node (lf 5436088337) (lf 12482797626) (lf 5436088337) (lf 5436088337)) (lf 1499191) (lf 14832853147) (lf 141304224768189)) (node (node (lf 85837127663781805736230924) (lf 17046683727) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823216705567) (lf 141302345474209) (lf 3260687)) (node (lf 1351717) (lf 125908377247941) (lf 860201) (lf 3277149))) (node (node (node (lf 188423) (lf 17046683655) (lf 188423) (lf 188423)) (lf 16040468655) (lf 123709085524113) (lf 2056371)) (node (node (lf 10403111059) (lf 13893107776) (lf 10403111059) (lf 10403111059)) (lf 94905178124558541550665770) (lf 68725718491165) (lf 14093884496544365527102)) (node (node (lf 4228112407) (lf 139653010145376) (lf 4228112407) (lf 4228112407)) (lf 140200551833775) (lf 15772475619) (lf 3359011)) (node (lf 30239321546787) (lf 5436416069) (lf 16846266603) (lf 3211631))) (node (node (node (lf 110512261177481) (lf 138548935098396) (lf 110512261177481) (lf 110512261177481)) (lf 4362477585) (lf 14765695186) (lf 17114783975)) (node (node (lf 14429708439) (lf 14362894422) (lf 14429708439) (lf 14429708439)) (lf 35738222026781) (lf 139103053717661) (lf 9408965512754617893054)) (node (lf 35736342732817) (lf 141300197744817) (lf 1044961022799544484) (lf 3424567)) (node (lf 8486285992611741450374) (lf 876623) (lf 893005) (lf 3408249))) (node (node (node (lf 1433745) (lf 139649252048936) (lf 1433745) (lf 1433745)) (lf 3959840787) (lf 9076798001593970114710) (lf 17114833147)) (node (node (lf 10404368998033204142098) (lf 125357748158536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472861) (lf 8265145767599913156766) (lf 3326211)) (node (lf 15100813457) (lf 1630403) (lf 9076870067985174806694) (lf 3227973)) (node (lf 1044931881915957384) (lf 5436448781) (lf 69826438291503) (lf 3408255)))) (node (node (node (node (lf 2483101701) (lf 14227767303) (lf 2483101701) (lf 2483101701)) (lf 11068532865974057336844) (lf 1695943) (lf 974899)) (node (node (lf 14026940557) (lf 13893058618) (lf 14026940557) (lf 14026940557)) (lf 11437512784544503578646) (lf 14698569883) (lf 141304224653501)) (node (node (lf 121508719730829) (lf 125358553464916) (lf 121508719730829) (lf 121508719730829)) (lf 106115691405487) (lf 9445746397716005126304) (lf 3211543)) (node (lf 2751766533) (lf 8412670172895966150788) (lf 128108608659625) (lf 3318163))) (node (node (node (lf 1237127) (lf 102265050841116) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 6107603027) (lf 1126035161941164210)) (node (node (lf 945853788618670227) (lf 125357211287616) (lf 945853788618670227) (lf 945853788618670227)) (lf 138001528627387) (lf 123709890977949) (lf 141304358985919)) (node (node (lf 12819112095) (lf 138553901154406) (lf 12819112095) (lf 12819112095)) (lf 9371810785588483047582) (lf 1876069) (lf 3326247)) (node (lf 56628540203047) (lf 128106595147973) (lf 16040943787) (lf 3342703))) (node (node (node (lf 1946296333) (lf 105564391079976) (lf 1946296333) (lf 1946296333)) (lf 4362477609) (lf 1761367) (lf 16577781943)) (node (node (lf 118209782210711) (lf 15302418532) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860061) (lf 9298167940976811278492) (lf 141304224555201)) (node (lf 10805829789) (lf 141300197728417) (lf 61029942616103) (lf 3391803)) (node (lf 10920940892388331929636) (lf 1794253) (lf 139104127639781) (lf 3539321))) (node (node (node (lf 1433759) (lf 13087719478) (lf 1433759) (lf 1433759)) (lf 1466515) (lf 794709) (lf 17114816747)) (node (node (lf 120407060603027) (lf 14227767375) (lf 120407060603027) (lf 120407060603027)) (lf 35738356244535) (lf 6510338141) (lf 3482023)) (node (lf 2886000675) (lf 46734412161093) (lf 57731273498697) (lf 3162443)) (node (lf 3959775267) (lf 100344827939109294114897932) (lf 140203773452463) (lf 10469212167))))) (node (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (lf 128654538793122) (lf 15906480325) (lf 7449944145)) (node (node (lf 1140957193) (lf 117659958689846) (lf 1140957193) (lf 1140957193)) (lf 12550824083) (lf 6241869907) (lf 9372081034554964132026)) (node (node (lf 981871590655615122) (lf 15034081376) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356211743) (lf 53332555735073) (lf 3227913)) (node (lf 15235063971) (lf 97926090784102505085681668) (lf 7047274537) (lf 3342667))) (node (node (node (lf 11074084997) (lf 15033491552) (lf 11074084997) (lf 11074084997)) (lf 7449468971) (lf 6510223437) (lf 13651140118577370775602)) (node (node (lf 14027071633) (lf 126456320278586) (lf 14027071633) (lf 14027071633)) (lf 855784546461073558) (lf 68725718605909) (lf 1153060609606779068)) (node (node (lf 990895282651873420) (lf 125358687682646) (lf 990895282651873420) (lf 990895282651873420)) (lf 140200686117047) (lf 7181475939) (lf 3244315)) (node (lf 15369281699) (lf 7896134315035445444742) (lf 128108541313192) (lf 3391845))) (node (node (node (lf 9740205138888510980100) (lf 10469629980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4362477615) (lf 14698602707) (lf 974903)) (node (node (lf 47832446984211) (lf 13423370312) (lf 47832446984211) (lf 47832446984211)) (lf 9224227824150620029098) (lf 139103322218709) (lf 141304358756543)) (node (lf 12819095703) (lf 1441187619047702560) (lf 125909316706469) (lf 3522857)) (node (lf 127004935774371) (lf 936859236700815496) (lf 8389501035) (lf 3482023))) (node (node (node (lf 112159850864772) (lf 13892911144) (lf 112159850864772) (lf 112159850864772)) (lf 97318457376912) (lf 122609976631447) (lf 8389615723)) (node (node (lf 1310870) (lf 17046683715) (lf 1310870) (lf 1310870)) (lf 12953559227) (lf 105784551419033653416149022) (lf 3162371)) (node (lf 10805813393) (lf 1153027620231053472) (lf 128108608413863) (lf 3408193)) (node (lf 97318121824421) (lf 1925315) (lf 138554371768524) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 12886007872) (lf 1335443) (lf 1335443)) (lf 7315267627) (lf 15906480269) (lf 13577299093589848621104)) (node (node (lf 3288473609) (lf 138550679928886) (lf 3288473609) (lf 3288473609)) (lf 1458340) (lf 14967087323) (lf 1711436586065559612)) (node (node (lf 51129505521691) (lf 15436734566) (lf 51129505521691) (lf 51129505521691)) (lf 34638576148527) (lf 141302345490653) (lf 3162383)) (node (lf 12013887651) (lf 125908377215173) (lf 7047258185) (lf 3244369))) (node (node (node (lf 13221798021) (lf 15436144742) (lf 13221798021) (lf 13221798021)) (lf 11879702699) (lf 6510223377) (lf 2023603)) (node (node (lf 1543675923) (lf 13087801408) (lf 1543675923) (lf 1543675923)) (lf 1107989974220062870) (lf 68725718556749) (lf 14093884496544902529118)) (node (node (lf 4228128799) (lf 125359358771296) (lf 4228128799) (lf 4228128799)) (lf 140200551866551) (lf 15504023779) (lf 3178785)) (node (lf 15369281669) (lf 44535120453701) (lf 7449960491) (lf 3359079))) (node (node (node (lf 110512261111941) (lf 123155772080156) (lf 110512261111941) (lf 110512261111941)) (lf 4362477609) (lf 1744981) (lf 7986798679)) (node (node (lf 12282159251) (lf 14227767363) (lf 12282159251) (lf 12282159251)) (lf 9224227823600260169882) (lf 139103322218653) (lf 9445881521099733975230)) (node (lf 35736342749213) (lf 106115691421873) (lf 130307497435301) (lf 3522861)) (node (lf 127005875298467) (lf 1044949476249731208) (lf 893029) (lf 3424627))) (node (node (node (lf 647215) (lf 125355600674856) (lf 647215) (lf 647215)) (lf 3691405347) (lf 1108007568553951382) (lf 8523833435)) (node (node (lf 32437673631771) (lf 116561655005256) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021021) (lf 140202833862815) (lf 3252619)) (node (lf 123705863938193) (lf 680003) (lf 8781695141208057757862) (lf 3522881)) (node (lf 792726454291169416) (lf 5436448837) (lf 8523735143) (lf 3539325)))) (node (node (node (node (lf 1089541) (lf 1695751) (lf 1089541) (lf 1089541)) (lf 11068316686594471133196) (lf 778319) (lf 1007735)) (node (node (lf 9731940489) (lf 13087752250) (lf 9731940489) (lf 9731940489)) (lf 34638307680295) (lf 14967070931) (lf 139105067180253)) (node (node (lf 121506840682651) (lf 17047347326) (lf 121506840682651) (lf 121506840682651)) (lf 69823216672815) (lf 1153045214564942032) (lf 3326223)) (node (lf 2751766563) (lf 125908377182341) (lf 7047028777) (lf 3211615))) (node (node (node (lf 319495) (lf 17046757502) (lf 319495) (lf 319495)) (lf 11745452199) (lf 941365585509941392) (lf 1859795)) (node (node (lf 12013723795) (lf 116561118134336) (lf 12013723795) (lf 12013723795)) (lf 94905178124558541550665754) (lf 105180088500219139439820828) (lf 14093884494345342271550)) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (lf 140200551833759) (lf 15504007331) (lf 3211559)) (node (lf 30239724216359) (lf 44535120437257) (lf 15906726059) (lf 3244399))) (node (node (node (lf 13490266249) (lf 139648446742556) (lf 13490266249) (lf 13490266249)) (lf 532529) (lf 14295908548) (lf 17114783959)) (node (node (lf 14429905047) (lf 15033172035) (lf 14429905047) (lf 14429905047)) (lf 68723839311931) (lf 139103053652125) (lf 141304359002337)) (node (lf 53330676293661) (lf 141300197744801) (lf 1062975421309026468) (lf 3473719)) (node (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 8389501029) (lf 3424633))) (node (node (node (lf 1695889) (lf 102266795671606) (lf 1695889) (lf 1695889)) (lf 1499315) (lf 712789) (lf 16980599019)) (node (node (lf 87421711769747) (lf 126457259802696) (lf 87421711769747) (lf 87421711769747)) (lf 16980091037) (lf 9371954918371161129118) (lf 3350935)) (node (lf 15101075617) (lf 1728707) (lf 1908841) (lf 3293509)) (node (lf 1044931881915941000) (lf 6241755205) (lf 110621361574202983892762670) (lf 3441023)))) (node (node (node (node (lf 4630585349) (lf 14228185172) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 1827023) (lf 1007715)) (node (node (lf 10805715081) (lf 116560715481146) (lf 10805715081) (lf 10805715081)) (lf 11437512780695877238806) (lf 9224371956933029675162) (lf 141304224522429)) (node (node (lf 846764701413228684) (lf 126458065109076) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115691405471) (lf 1153045214564843680) (lf 3227927)) (node (lf 6778331173) (lf 1630279) (lf 128108608430249) (lf 3342687))) (node (node (node (lf 1368199) (lf 105563585773596) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 5704933395) (lf 2023543)) (node (node (lf 46731190509587) (lf 126456722931776) (lf 46731190509587) (lf 46731190509587)) (lf 138001394393243) (lf 139103053766869) (lf 141304358953199)) (node (node (lf 14966595743) (lf 139653412798566) (lf 14966595743) (lf 14966595743)) (lf 9371806279240076607646) (lf 13134568226422340206660) (lf 3375401)) (node (lf 88859811084653856798556166) (lf 110514274869385) (lf 15772442795) (lf 3375473))) (node (node (node (lf 1946263557) (lf 11274838056) (lf 1946263557) (lf 1946263557)) (lf 3288670225) (lf 6376054807) (lf 16577650871)) (node (node (lf 7896026205551422750854) (lf 15435874371) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362575901) (lf 9298154428528259072156) (lf 141304291885280)) (node (lf 106113677910173) (lf 141300197630113) (lf 108203214782563847118798918) (lf 3440955)) (node (lf 89464347790445215167578120) (lf 1925325) (lf 139104127590605) (lf 3187075))) (node (node (node (lf 1695903) (lf 109963377180726) (lf 1695903) (lf 1695903)) (lf 12550856883) (lf 696393) (lf 17114816731)) (node (node (lf 120409073885339) (lf 14228774996) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244527) (lf 6510338129) (lf 3547567)) (node (lf 87650737709102135901454371) (lf 55531042054213) (lf 57731273498665) (lf 3195211)) (node (lf 7181131819) (lf 14027432133) (lf 1076488969238724782) (lf 10470088732))))) (node (node (node (node (node (lf 1335429) (lf 12482723847) (lf 1335429) (lf 1335429)) (lf 128655344124075) (lf 13758931085) (lf 7315726385)) (node (node (lf 2214731789) (lf 123157516910646) (lf 2214731789) (lf 2214731789)) (lf 12685041829) (lf 6241869851) (lf 2072701)) (node (node (lf 981886983952629915) (lf 15301640271) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823350956087) (lf 6510223393) (lf 3326217)) (node (lf 11476983971) (lf 117111747322053) (lf 860261) (lf 3440973))) (node (node (node (lf 13221568645) (lf 15301640199) (lf 13221568645) (lf 13221568645)) (lf 4228243495) (lf 5436448785) (lf 2056439)) (node (node (lf 14027202705) (lf 138550948364346) (lf 14027202705) (lf 14027202705)) (lf 1107989974220161190) (lf 68725718605853) (lf 1139548160517701820)) (node (node (lf 990895282853224588) (lf 126458199326806) (lf 990895282853224588) (lf 990895282853224588)) (lf 140200686117039) (lf 6778806307) (lf 3326235)) (node (lf 11342749829) (lf 8486430125394151096454) (lf 128108407095464) (lf 3424613))) (node (node (node (lf 9731907717) (lf 13892812828) (lf 9731907717) (lf 9731907717)) (lf 401455) (lf 14430134419) (lf 8523800679)) (node (node (lf 47832447049751) (lf 1695811) (lf 47832447049751) (lf 47832447049751)) (lf 9224227824150620029082) (lf 123709890928797) (lf 140204310257855)) (node (lf 14966579351) (lf 11806208975238779502624) (lf 130307766132933) (lf 3391789)) (node (lf 100617059377319) (lf 8560226109437932765320) (lf 8389501035) (lf 3539313))) (node (node (node (lf 385041) (lf 116559507521576) (lf 385041) (lf 385041)) (lf 105564995960976) (lf 118211661586583) (lf 8389615707)) (node (node (lf 1228936) (lf 17047249022) (lf 1228936) (lf 1228936)) (lf 106115557187741) (lf 140202833862875) (lf 3187075)) (node (lf 12953329821) (lf 1153027620096835744) (lf 131407143526567) (lf 3440961)) (node (lf 92919941079177) (lf 1925339) (lf 1957999) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 1597575) (lf 1597587) (lf 1597587)) (lf 4094042149) (lf 1695823) (lf 1657385143260282928)) (node (node (lf 5435957257) (lf 139650191573046) (lf 5435957257) (lf 5435957257)) (lf 12617924772) (lf 14832853203) (lf 14020088513050138345532)) (node (node (lf 85837127663781805736280084) (lf 16912449615) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216705591) (lf 123710025212065) (lf 3211535)) (node (lf 15235113123) (lf 117111478853765) (lf 7047258153) (lf 3342673))) (node (node (node (lf 882795696314450053) (lf 16912449543) (lf 882795696314450053) (lf 882795696314450053)) (lf 11879702695) (lf 101553310987325458780586000) (lf 2056419)) (node (node (lf 1812127763) (lf 109964048269376) (lf 1812127763) (lf 1812127763)) (lf 9076653868811560468630) (lf 51132995575837) (lf 14093884496544902529086)) (node (node (lf 6375612447) (lf 126458870415456) (lf 6375612447) (lf 6375612447)) (lf 140200551866543) (lf 15772459235) (lf 3211553)) (node (lf 1026913085091496068) (lf 4899528773) (lf 16040960235) (lf 3424615))) (node (node (node (lf 11342585993) (lf 125354795368476) (lf 11342585993) (lf 11342585993)) (lf 3288670225) (lf 5704933445) (lf 7986798647)) (node (node (lf 14429642899) (lf 14228676692) (lf 14429642899) (lf 14429642899)) (lf 1548349) (lf 139103053717709) (lf 9445881521099197104318)) (node (lf 53328528793629) (lf 106115691421857) (lf 1062977070778040516) (lf 3359031)) (node (lf 127005875364007) (lf 647245) (lf 8389501005) (lf 3252619))) (node (node (node (lf 9961593105864873607174) (lf 126455112319016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405331) (lf 1108003719927611542) (lf 8523833403)) (node (node (lf 32437539397651) (lf 117661166649416) (lf 32437539397651) (lf 32437539397651)) (lf 12953559197) (lf 140202699612375) (lf 3285391)) (node (lf 123708011454621) (lf 811075) (lf 9076843046387410583718) (lf 3547567)) (node (lf 1044931881915957412) (lf 6241787981) (lf 7449927727) (lf 3359103)))) (node (node (node (node (lf 872488965) (lf 1105999) (lf 872488965) (lf 872488965)) (lf 11068532865974057386020) (lf 909391) (lf 974947)) (node (node (lf 10805715085) (lf 109963645616186) (lf 10805715085) (lf 10805715085)) (lf 11437260579116744491030) (lf 16846151899) (lf 139105067180221)) (node (node (lf 121508719730843) (lf 117661971955796) (lf 121508719730843) (lf 121508719730843)) (lf 69823216672799) (lf 1013431976714698912) (lf 3424531)) (node (lf 55528088969251) (lf 7822338331541218279556) (lf 7047028777) (lf 3244383))) (node (node (node (lf 581639) (lf 92369446043676) (lf 581639) (lf 581639)) (lf 12819226795) (lf 1728595) (lf 1859763)) (node (node (lf 14161207443) (lf 117660629778496) (lf 14161207443) (lf 14161207443)) (lf 105016045559979) (lf 123709890978005) (lf 141304358985967)) (node (node (lf 10805829787) (lf 138553766936676) (lf 10805829787) (lf 10805829787)) (lf 7084410014100092207262) (lf 15772442787) (lf 3227943)) (node (lf 56628540153895) (lf 4899512329) (lf 16040943843) (lf 3285391))) (node (node (node (lf 7379454313395251101828) (lf 100066832859176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 401425) (lf 120960574963908) (lf 17114783927)) (node (node (lf 100615985488019) (lf 15033983072) (lf 100615985488019) (lf 100615985488019)) (lf 4094124061) (lf 9298167940976811344076) (lf 141304359002305)) (node (lf 53330676293649) (lf 106115557105825) (lf 1062977070777794724) (lf 3522871)) (node (lf 1384489) (lf 1695949) (lf 7315693645) (lf 3449251))) (node (node (node (lf 1302663) (lf 105565330604086) (lf 1302663) (lf 1302663)) (lf 1532083) (lf 794711) (lf 16980599003)) (node (node (lf 102815008792731) (lf 138551887888456) (lf 102815008792731) (lf 102815008792731)) (lf 1135012671898730652) (lf 9371950412022486253726) (lf 3391749)) (node (lf 123708011454609) (lf 1859779) (lf 7047274597) (lf 3227975)) (node (lf 1400875) (lf 5167947789) (lf 140203773485287) (lf 3473791)))) (node (node (node (node (lf 2483200005) (lf 14362001415) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 1958095) (lf 1007667)) (node (node (lf 11879456905) (lf 117660227125306) (lf 11879456905) (lf 11879456905)) (lf 11437512784544503480342) (lf 1810525) (lf 139104127525053)) (node (node (lf 990879889489084556) (lf 138552693194836) (lf 990879889489084556) (lf 990879889489084556)) (lf 140200686117051) (lf 1153045214430625952) (lf 3277079)) (node (lf 6778298373) (lf 56630687899719) (lf 128108474212521) (lf 3490145))) (node (node (node (lf 1630343) (lf 10469531676) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 14430150867) (lf 1040503)) (node (node (lf 46731190509573) (lf 138551351017536) (lf 46731190509573) (lf 46731190509573)) (lf 105015911211163) (lf 121510733455517) (lf 141304358953151)) (node (node (lf 10671579287) (lf 139654889193596) (lf 10671579287) (lf 10671579287)) (lf 1581121) (lf 13134568226422340206628) (lf 3408169)) (node (lf 88859811120685952352403462) (lf 128106595147913) (lf 9224444023324234498218) (lf 3408241))) (node (node (node (lf 5167620109) (lf 13087604776) (lf 5167620109) (lf 5167620109)) (lf 4362477585) (lf 52232641372183) (lf 25233899624)) (node (node (lf 10805764233) (lf 15436636262) (lf 10805764233) (lf 10805764233)) (lf 8389140541) (lf 1826911) (lf 141304291885248)) (node (lf 12953329823) (lf 869299194305052832) (lf 108203214782563847118798886) (lf 3522875)) (node (lf 10920940888539839889416) (lf 1794255) (lf 138554371817700) (lf 3219847))) (node (node (node (lf 1695919) (lf 12214460470) (lf 1695919) (lf 1695919)) (lf 12282388643) (lf 794697) (lf 17114816699)) (node (node (lf 102815008776339) (lf 14362001487) (lf 102815008776339) (lf 102815008776339)) (lf 35738356244511) (lf 6510338081) (lf 3383707)) (node (lf 11208532131) (lf 46734143692805) (lf 860263) (lf 3244363)) (node (lf 102816082649251) (lf 14832771277) (lf 1144045712696787118) (lf 11274616839))))) (node (node (node (node (node (lf 1597573) (lf 12483354682) (lf 1597573) (lf 1597573)) (lf 128655344099490) (lf 15906611405) (lf 1657385143260479568)) (node (node (lf 5435957261) (lf 125356540198966) (lf 5435957261) (lf 5435957261)) (lf 12617924772) (lf 6376087579) (lf 1711436586065690716)) (node (node (lf 981886983952621714) (lf 15302516836) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956079) (lf 12986944728738600452128) (lf 3178765)) (node (lf 12013854883) (lf 125907840344261) (lf 7047258185) (lf 3490125))) (node (node (node (lf 11074117765) (lf 15301927012) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 6510223433) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 139650460008506) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1107989974220161174) (lf 68725987057741) (lf 1153060608667254972)) (node (node (lf 2214846491) (lf 138552827412566) (lf 2214846491) (lf 2214846491)) (lf 140200686117023) (lf 7181492323) (lf 3391773)) (node (lf 15369314469) (lf 8486466157489704943750) (lf 1925227) (lf 3457381))) (node (node (node (lf 11342520453) (lf 116558702215196) (lf 11342520453) (lf 11342520453)) (lf 35737416622121) (lf 14698569875) (lf 8523800663)) (node (node (lf 10256777031044682629126) (lf 1597519) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 9224227824150619963546) (lf 139103322218701) (lf 9445881521099734106334)) (node (lf 14966841503) (lf 1441187619047604256) (lf 130307766132901) (lf 3440941)) (node (lf 127005338443943) (lf 1044945627757707400) (lf 8389501029) (lf 3359091))) (node (node (node (lf 647185) (lf 117659019165736) (lf 647185) (lf 647185)) (lf 1466419) (lf 1108007568553951430) (lf 8389615675)) (node (node (lf 10738647176) (lf 13422420040) (lf 10738647176) (lf 10738647176)) (lf 12685107357) (lf 140202833862871) (lf 3195139)) (node (lf 15100813469) (lf 565315) (lf 9076870068535266394310) (lf 3473729)) (node (lf 128104447402149) (lf 1053962173398220994) (lf 7449960551) (lf 3473789)))) (node (node (node (node (lf 1597603) (lf 13422362631) (lf 1597603) (lf 1597603)) (lf 7315365937) (lf 663631) (lf 1657385142991847472)) (node (node (lf 3288604689) (lf 105565599039546) (lf 3288604689) (lf 3288604689)) (lf 1540260) (lf 16846135515) (lf 1711436585126035516)) (node (node (lf 85837127663781805736280076) (lf 16913129596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 69823216705583) (lf 123710025113761) (lf 3244303)) (node (lf 8338730055520019054755) (lf 125907571875973) (lf 860233) (lf 3359063))) (node (node (node (lf 73735) (lf 16912539772) (lf 73735) (lf 73735)) (lf 12819243183) (lf 123709085556937) (lf 2056403)) (node (node (lf 82814444134824463330082835) (lf 12885549120) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1531963) (lf 68725718556701) (lf 14093884496544902398014)) (node (node (lf 6375596059) (lf 138553498501216) (lf 6375596059) (lf 6375596059)) (lf 140200551866527) (lf 15369789603) (lf 3277089)) (node (lf 1368103) (lf 44535120453641) (lf 15906726115) (lf 3457383))) (node (node (node (lf 13490069641) (lf 126454307012636) (lf 13490069641) (lf 13490069641)) (lf 401449) (lf 120960574963908) (lf 7986667575)) (node (node (lf 12282224791) (lf 14362001475) (lf 12282224791) (lf 12282224791)) (lf 4362575931) (lf 121510330736797) (lf 9445881518900173848766)) (node (lf 53330676293663) (lf 141300197744829) (lf 1062977070778040484) (lf 3408183)) (node (lf 6715398561535624495238) (lf 745551) (lf 1024109) (lf 3375481))) (node (node (node (lf 1302673) (lf 138549740404776) (lf 1302673) (lf 1302673)) (lf 3959840803) (lf 1108007568553853078) (lf 8255135803)) (node (node (lf 50031738724379) (lf 123158724870216) (lf 50031738724379) (lf 50031738724379)) (lf 16980123837) (lf 140202699579551) (lf 3318163)) (node (lf 12953329809) (lf 1614019) (lf 9076870068535266164902) (lf 3195205)) (node (lf 1044928033423917192) (lf 7315529805) (lf 8523735087) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 1695879) (lf 1409359877) (lf 1409359877)) (lf 11068532859376584917004) (lf 1712335) (lf 974931)) (node (node (lf 11879456909) (lf 12482895930) (lf 11879456909) (lf 11879456909)) (lf 11437512784544503578662) (lf 14967070875) (lf 141304224653533)) (node (node (lf 121508719763613) (lf 123159530176596) (lf 121508719763613) (lf 121508719763613)) (lf 106115691405495) (lf 1153045214564941984) (lf 3178773)) (node (lf 6778298403) (lf 8412634141899923931268) (lf 128108608659657) (lf 3277151))) (node (node (node (lf 1122439) (lf 100066027552796) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 5839167571) (lf 1728691)) (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (lf 105016045559963) (lf 139103322218715) (lf 141304358985951)) (node (node (lf 10805829783) (lf 139653278580836) (lf 10805829783) (lf 10805829783)) (lf 9371810785588751483038) (lf 8634112179769926238370) (lf 3309863)) (node (lf 56628540137507) (lf 114912455614661) (lf 16846282987) (lf 3309935))) (node (node (node (lf 1155085) (lf 102265856147496) (lf 1155085) (lf 1155085)) (lf 35737416572945) (lf 14765695172) (lf 16577781975)) (node (node (lf 118209782145171) (lf 15301640259) (lf 118209782145171) (lf 118209782145171)) (lf 8389107771) (lf 8265136760400524181660) (lf 141304358772929)) (node (lf 10625756950164884652048) (lf 141300197728433) (lf 1892455) (lf 3359035)) (node (lf 57727649128487) (lf 1679555) (lf 8389501005) (lf 3473785))) (node (node (node (lf 1433735) (lf 12214362166) (lf 1433735) (lf 1433735)) (lf 1466531) (lf 712777) (lf 16980598971)) (node (node (lf 102814874558611) (lf 139651399532616) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 1843297) (lf 3449251)) (node (lf 8265006124671624773776) (lf 1613893) (lf 7047274597) (lf 3342663)) (node (lf 3959808043) (lf 7315628109) (lf 140203773485231) (lf 3539327)))) (node (node (node (node (lf 4630814725) (lf 14362402902) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 1712209) (lf 811091)) (node (node (lf 14026940553) (lf 123157785346106) (lf 14026940553) (lf 14026940553)) (lf 93696104730988573316399126) (lf 68725987057755) (lf 1153060609606910172)) (node (node (lf 990895282853224602) (lf 139652204838996) (lf 990895282853224602) (lf 990895282853224602)) (lf 106115691372719) (lf 1859683) (lf 3293463)) (node (lf 11342749859) (lf 98530627489893313900199942) (lf 128108541542600) (lf 3514795))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 8781505959783715651750) (lf 14698586323) (lf 974951)) (node (node (lf 1243039678052057092) (lf 139650862661696) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 138001528610971) (lf 139103053766813) (lf 141304358887647)) (node (lf 12819095707) (lf 11806208975238779502624) (lf 13134550210374361710628) (lf 3424553)) (node (lf 96218610196643) (lf 128106595131529) (lf 1941613) (lf 3441009))) (node (node (node (lf 9887797112474236461060) (lf 109962437656616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751783081) (lf 103367511432038389123694614) (lf 2056315)) (node (node (lf 10738647176) (lf 16912449603) (lf 10738647176) (lf 10738647176)) (lf 68723839311901) (lf 69825498701911) (lf 141304291655872)) (node (lf 15100813471) (lf 1153027620231151792) (lf 108203214755541699262988326) (lf 3350935)) (node (lf 10920940892388331929608) (lf 1925327) (lf 130307833233612) (lf 3375485))) (node (node (node (lf 927837191354318982) (lf 13893025846) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282388627) (lf 1794139) (lf 16846250171)) (node (node (lf 120409073868947) (lf 14362992726) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956091) (lf 6510321745) (lf 3178761)) (node (lf 11476967587) (lf 55531042086981) (lf 7047274537) (lf 3260747)) (node (lf 129205167055019) (lf 15906513101) (lf 7449976913) (lf 11275395112))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x221a49fc2530681 0x15f449949418b0a 0x11d444249438b0a 0xe2c22749459106) (w 0x11f44768915128f 0xe2c477494988ea 0x248448b8477089e 0x15f444449499292)) (q (w 0x245423a89169297 0x248423b88ee929b 0x254623e88ec929f 0x15724a7c94f08ea) (w 0xa5a4a9c1b90bda 0x25560da855d0c42 0x80c1f1c3e30021 0x694008495782fe))) (q (q (w 0x1d3414c4959833e 0x1f4237ec6fd018a 0x25763f0895b8fc6 0x2586344895f8cba) (w 0x136a4b1c6670d11 0xbbc350496587ca 0x25a6261869e92cf 0xf4c37487cd0ef9)) (q (w 0x1c419a496b8002 0x131c1f3496d80de 0x13341f3496f896e 0x1bec3b549718976) (w 0x25d63e187a692e7 0x4374c6eb0dd1 0x1b9c3ee870c8dd7 0x3ac4bbc00100da)))) (q (q (q (w 0x444086805b01da 0x4463ea8764821b 0x25ee1a189798fa6 0x25f6001800b0359) (w 0x1d843a6c7ef0e99 0xcfc4c0c29712ff 0x260e326824b036a 0x1f3a4c2c7ef0f55)) (q (w 0x1f8c3f049878e9a 0xd0c4c4c7630fc3 0x1a2410583409317 0x1bec3ec498d8562) (w 0x1b43798712931f 0x1574310829a8de7 0xb9c14647138c9a 0x1f1e3e386229323))) (q (q (w 0x1a2a4c9c17100fd 0x11042284995895e 0x26663f787de932f 0x1d824cdc43d08cd) (w 0x6d42ae499d8fde 0x1d463ea8750933f 0x134435249a18fe6 0x269621e846a9347)) (q (w 0x18224d3c4dd0d55 0x26143e749a98bd6 0x14ac2cc85689357 0x26be3ea87d2935b) (w 0x1fb24d8c6770c71 0x1bec3aa49b38fde 0x1eb63ea87ac8eab 0xa223f6c99d0fd9))))) (q (q (q (q (w 0x26cc3dd499d84f2 0x26de3f087bc936b 0x1e724dcc43d08d9 0x26ee3b4879d8f3e) (w 0xd224c0c9810681 0x130c22849bd9312 0x270633886a0937f 0x11424e1c4d10d45)) (q (w 0x25fc14c49c5898a 0x13624e4c343138f 0x1f743bd49cb87ca 0x273603683d30e1a) (w 0x1eea4e7c30d0d5d 0x18ac14449d18fde 0x27560a0810293a7 0x1cea29ac5350c71))) (q (q (w 0xbe44c1473b8e9a 0x275e32986c69307 0x27662ce81a703dd 0x276e42c817310d1) (w 0x424eec6d3116d 0x1e92403c893100e 0x110405c47a58faa 0x277e2be865c9127)) (q (w 0x1972466c8cd0021 0x9d414349e18aee 0x279631886a493c7 0x15523a2c7e30e89) (w 0x263c32e45558716 0x25e41a3476b8ed6 0x11aa4c7c5850cba 0x5fc0d649e78ca6)))) (q (q (q (w 0x27ae319845293d3 0xf241e383fb0731 0x1bbe377871e8733 0xa1a38fc43f08a1) (w 0xb5445249ed84ee 0xc7416249ef85c2 0x27ce0cf828693e3 0x1ef44fac7e30f45)) (q (w 0x27e612f807e93ef 0x27ae1c589eb0aa1 0x1d223d1c95b0f45 0x256e3f387498f86) (w 0xf2237dc6fb0e51 0xa8a394c4170832 0x4e403f49fb863e 0xaaa4ffc22f13fb))) (q (q (w 0x27ec18f8a018c56 0x1fa501c1c513f7 0xdc41e3431b8636 0x281e0088a0586de) (w 0x282619186550d91 0x282e29085770a7d 0x1f9a506c38b0aa1 0x256c3444a0f8f86)) (q (w 0x1894162495b8432 0x1a2a509c2a71423 0x1dac1a44a158cce 0x282c3d189e0942f) (w 0x286e22084529433 0xe2c4f581a10022 0x287e2e98688943b 0x195c2364a218cc2)))))) (q (q (q (q (q (w 0x19f41654a238742 0x289e17c833e944b 0x1e9c32e86f90fad 0x28ae338869e9453) (w 0x1a7a516c1c903dd 0x1552517c4030802 0x1f8c3934555834e 0x28c6295854c8e4f)) (q (w 0x28ce21e865308d9 0x1fa51ac1a103dd 0x71403f4a37846a 0x28ee18b82a69473) (w 0x1fa3d5c9d10f55 0xd844e8c325064e 0x26cc3ef4a3d8daa 0x2872520c6af147f))) (q (q (w 0x12142834a1d8b3a 0xbc43514487890e 0x19d41f34a4389a2 0x10bc28e4a458ce6) (w 0x29263198450948f 0x292e16e85d30d1d 0x28da526c32b054d 0x28de16282c90272)) (q (w 0x137c3574a4f826a 0xc6e18c831a94a3 0x294e33b867d1279 0x134452ac43d08a1) (w 0x296618688be94af 0x1b4c27386530d95 0xcb4197807e94b7 0x297e32a82a694bb)))) (q (q (q (w 0x24ba530c1a70515 0xb3c4524a6385ba 0x9a417c82b294cb 0x1dee3bd83d294cf) (w 0x2702534c52f0a9d 0x17ac30349c18daa 0x29b61c5854c94d7 0x21aa537c61d0d15)) (q (w 0xc3414c4a719416 0x8c40f84a738c92 0x59c45b4a758476 0x18743574a7782ca) (w 0x19b41584a798c32 0x1acc30986b094f7 0x50424b84f28d63 0x22c04483468d67))) (q (q (w 0x288c319856c94fb 0x4fc0804a7f8742 0x2a0633086888203 0x2a0e16284970da1) (w 0x2a161d3859b0745 0x14f2543c42b0c21 0xe842364a898a42 0x211c420843d01a6)) (q (w 0x11f44278849106e 0x18fc320864308f2 0xf4a545c65d0c76 0x1fa372c6e50ef2) (w 0x19723bcc0a10462 0x11ec4204a8d8c7a 0x10f41d08847151f 0x139c069846b08de))))) (q (q (q (q (w 0x190c4278849106e 0x214c31d863f0c82 0xbbc3514a91951a 0x2a46548865c9527) (w 0x2a2e5488a8b1095 0x2a46024838d078d 0x20d44f5858d1099 0x14cc2b681c302fa)) (q (w 0x288c0668a910022 0x20fc3fd83a10cae 0x211c424843d0ae6 0x15f4427847908ea) (w 0x2a56545858f1082 0x153a2acc5590d59 0x15f44274a978342 0x26664cc87569533))) (q (q (w 0xd0a54dc3050681 0x33c03f4a9d8292 0x28740d48550953f 0x213441a852b0716) (w 0x11cc42385850b22 0x2a642b9883f0ff6 0x13a42228466943b 0x10c41c7807f0022)) (q (w 0x71c02983c9078e 0x20d4295856d0386 0x1fec2c28591109a 0xe842b98845107e) (w 0x2a6450e88490cae 0x28765458a951096 0x2a560d483930aa1 0x2a2c50e858f1081)))) (q (q (q (w 0xe2c2cb8550943b 0xbbc4e04a8b8a56 0x2a8621f84549533 0x2a8e09d80a100fd) (w 0x278a552c1a903dd 0x9841b149e385c6 0x16cc1f34aa782de 0xc5c1624aa9880e)) (q (w 0x1fbc3c74aab84f6 0x2a8625d8aa08f1f 0x2ab62bd81b503b1 0x2abe29e861b0d11) (w 0x246c558c4731249 0xa6a559c6590cb6 0xd0255ac0310066 0xbe43448ab79312))) (q (q (w 0x16640f64ab98cce 0x192452086889577 0x2ae2520c667061a 0xa5a55cc2530b9e) (w 0x15b255ec64d036a 0x14ac32b83a10b2e 0x2b0606982a8957f 0x264a561c0d301c5)) (q (w 0x941ca499382be 0x7bc2a785510806 0x2a5a562ca950352 0x154254bc52b0b32) (w 0x4f40834ac7871e 0x6cc18582969593 0x2b2e0d7855e8617 0x1bb61e986ed0efd))))))) (q (q (q (q (q (q (w 0xb3c1a0477f8f22 0x2b360e082a48f23 0x2234567c0d31445 0x2b4631f86431276) (w 0x2b4e4b78173148d 0x2b5617b824106b9 0x23da56bc3870a99 0x153a56cc47b15a2)) (q (w 0x34c1534adb8b32 0x2b7e31f893a95bb 0xa92569cad31261 0x172c29e4ae185ee) (w 0x2b22572c52115c7 0xfc0f04ac98162 0x2ba6069846c95cf 0x14ea575c62f0c4a))) (q (q (w 0x27d439e4aed8a42 0x1df63be83d295df 0x1cfa578c6431119 0x1cec0ef41118222) (w 0x9a417c81b5157a 0x2bd617c879095e7 0x1cfa57bc1a7050d 0x4440f0473f8faa)) (q (w 0x2be63eb865c8223 0x2bee36c84791261 0x19cc57d847915a5 0x23dc4728913148a) (w 0x1a9a569c67108f6 0xa921ffc3ff07fa 0x33405c4afb8392 0x18c4317895915fb)))) (q (q (q (w 0x291c0af81050516 0x25bc14482f30d22 0x11e423989311252 0x19dc33a86730c62) (w 0x291423d88f71066 0x256633888e51226 0x19c44b7c4731251 0x1e243ed870a948f)) (q (w 0x176c56b4aff80da 0x18b42b9858d126e 0x23dc4728913148a 0x19c44ac887108f6) (w 0xbe4561888c948b 0x1d941a483410292 0x197412c87d30dee 0x21c43178a4515b2))) (q (q (w 0x19dc45382d112b2 0x1bde3388ad3117e 0x291a37cc6f90e81 0x1bde33888530dee) (w 0xa223a0c0d301c9 0x1bde37b82f30c62 0xa224acc6430cb9 0x18bc2284a4585de)) (q (w 0x1bdc48f8971148f 0x19c4489867311ca 0x2b4e290855a92e3 0x1e9a386c70d00d9) (w 0x26dc30847a7941e 0x2bb256bc689141f 0x14c1e34ad986f6 0x2c063d3853c95db))))) (q (q (q (q (w 0xa3a581c6250549 0x18dc2294b0585da 0x18cc2b84b078516 0x2c2e16989629613) (w 0x2c3622986370519 0x2c3e15181e50515 0x287a588c3bb08a5 0x27f2589c66705a6)) (q (w 0x27f615482a70472 0x1a9258ac4d108a1 0x2bbc29e4b178b7e 0x2bbe290857b155a) (w 0x1a2a3c1c78307a5 0x2c6e3338b198952 0x11b4237844309e5 0x1a842468aa8963b))) (q (q (w 0x2aa631783730d46 0x2c7e32885330c71 0x1efa381c7cd0e05 0x183c3e9c7d30faa) (w 0x2c8e02981f09643 0x23b8c7cd0ee1 0x1aba371c7db0dc6 0x1440f84b258cc2)) (q (w 0x2c9e2dc820280a3 0x2a92594c0c108d5 0x14ac2b34aa58096 0x2cb62c8865c9657) (w 0x2cbe0e385f90ad1 0x2592598c4270c21 0x1894366496587b6 0x34c07346cd8d9e)))) (q (q (q (w 0x2cce218851a8d9f 0x2cd6198833300fd 0x16dc15281c90bf5 0x1b34365841d0c62) (w 0x9844fc4b378caa 0x2cee31786c69673 0x2cf6190831f00fd 0xd841b2814313f1)) (q (w 0x11bc2f289a693f3 0x195c1d0852b0ace 0x2b7e31e8ade934f 0x2cfe246848b08cd) (w 0x1ab25a0c14300fd 0x23ca5a1c2f70bca 0x37a5a2c57d0b1e 0x33c51c4b478196))) (q (q (w 0x11aa51cc2a7054a 0x30414d4b49819a 0x2d3608484da9697 0x227c45384df1139) (w 0x1904321888289bf 0x11e42398920969f 0x2bc631e8af096a3 0xb0616386310581)) (q (w 0x1c42163c45d0abd 0xfc070445d8f6a 0xf541ee84da8e23 0x195c1d0846e8f6b) (w 0x2d560d7829696a7 0x11ba5abc6610d15 0x146a234c4690c52 0x11a2237c41b082e)))))) (q (q (q (q (q (w 0x1b225acc0d109d2 0x1bc19d4b5b8bea 0x1f6c3954b5d80e2 0x11e4477472b8e16) (w 0x195c2b84b5f88f6 0x1cac0364b618a56 0x2d8e2c2853c8e57 0x1a1a5b2c1030589)) (q (w 0x2d9e3308a8d12ba 0x3a25b4c47b1159 0x16445464b6b80a6 0x2b9e57380e896db) (w 0xa925b7c0d308d1 0x2cdc36581c50c62 0x123c24586ca966f 0x2dc631886ca891f))) (q (q (w 0x36632d80d9054d 0x14525b9c9b30f9d 0x1ba43914b758862 0xb0a374c0f10002) (w 0x1fbc3e347238cfe 0x2dde297818e8f8f 0x1d5a4ffc0a113fd 0x1db43ae47578fde)) (q (w 0x1f5c4ba85408ebb 0x2dee28a890296f3 0x8fa373c6e70001 0x19f4368423f838e) (w 0x11740364b7d8caa 0x2bb61d08aec88bb 0x2dfe32b83a10acd 0x23fa5c0c4e70a2d)))) (q (q (q (w 0x14842ae4b8388e2 0x1fa5c3c5eb170b 0x105c5bd4b898862 0x106c3594b7b8836) (w 0x2c9e11b8b268d67 0xe8a1d2c3710749 0xdc41d343a386e2 0x13c620d84f0874f)) (q (w 0x14da27ac41b09e9 0x10742fe453786ea 0xe5e1b783968bfb 0x13ca224c3730891) (w 0x2d444a644f38836 0x74e01d81d2929b 0x17ea0e7c03b039d 0xec0e845fb883a))) (q (q (w 0x36e01c80da83a3 0x152219c4170865 0xdbc1ca4055806e 0x2a8e20d8aa2872b) (w 0x2df23bcc41d0ef1 0xc40634b7d8656 0x10b6207842c818f 0x10a1cfc035073d)) (q (w 0xd9c1c14043805e 0x138e20984e28707 0x6ea2f9c4150be5 0xcc0de41bb8066) (w 0x276602989d8837b 0x2a12539c26914e5 0x15dc5444a8586e2 0x2cbe3288b2e9513))))) (q (q (q (q (w 0x27824a9c64d12a5 0x9ec50949e18c7e 0x29fe32b8a7e9427 0xe624a4cb511291) (w 0xb3c4c14399940a 0x281603d8a4e9307 0x2a0a527c2dd1571 0x18f45684a838d02)) (q (w 0x2b160038ac49573 0x269a4fcc03913f1 0xb5408649a78b2e 0x63788000821b) (w 0x1b2010c6f50041 0x1c2c03646f18e1e 0x2be38a80ae80db 0xf4a0bdc73102f5))) (q (q (w 0x1e1c1fc43d38f02 0xfe63c283f88deb 0x188a385c7c90c45 0x1fbc0bd46238f96) (w 0x1c3e3e187ae82f7 0x1bd238ac7c30f81 0x1f8c3ac46f58f3e 0x863f180208e63)) (q (w 0x2ba385c7e30e15 0x1f5431140af8faa 0x1d2e3b6874a8c47 0x1b23a1c76d0e85) (w 0x1f743b7406d8fb6 0x1b9e3ee86e68eb3 0x1dd23b6c7dd0ef5 0x1f3438d476f8f9a)))) (q (q (q (w 0x1cd63e687348e37 0xf4a3b9c7990ee5 0x1d7c38243d38f32 0x1c263af87088e0b) (w 0x1c92390c75f0e41 0x1d7c39c47258ebe 0x63af80008e73 0x421bac3750021)) (q (w 0xf5c008436f86de 0xdce1b9801087af 0x421b8c3710021 0x231c00843e187c2) (w 0x1dd646480108ebf 0x423bdc8c30021 0x2394008478190ba 0x1e1e46c80108f0b))) (q (q (w 0x423ccc83f0021 0x2344008479f91ba 0x1f0645580108f5f 0x423e1c8790021) (w 0x235400847c991c2 0x3600683e68023 0xf9a003c00707cd 0x20341f3400f801e)) (q (w 0x10441b4839e87cf 0x1dd640b8774873f 0xe8a1d2c4190749 0x10641d343a38832) (w 0xdc601e8370874f 0xf9a3afc8150ebd 0x106454243e7902e 0x1dee408877a8f97)))))))) (q (q (q (q (q (q (q (w 0x1e123c0c7ff0f01 0x209c3c347859066 0x1e663fd87988f0f 0x1eba3cfc82b0f3d) (w 0x206c46647af903e 0x1f0640587c08f9b 0x1f223e1c8030f85 0x208c00847c9905e)) (q (w 0x1f5613489828023 0x11523edc0751409 0x343e647dd86de 0x1fbe07f83e08fc7) (w 0x15ae2b586270add 0x114a2b7c63708a9 0x198c3be47fb8c5e 0x1a3c34484a50962))) (q (q (w 0x32407e80b88fff 0x21aa07ec2830882 0x18ac508480d8b8e 0x205633e89f09023) (w 0xcac40dc67d0585 0x1fbc162481f84f6 0x100c22a47ef8d02 0xcac5124827880e)) (q (w 0x14b431c483f84f6 0x11ac32b83a490bb 0x11d447f487988d2 0x24c423a89289157) (w 0x23a423e89029187 0x23264558902918f 0x23362fa85310b79 0x138c04786f30f35)))) (q (q (q (w 0xd04345812d0902 0x25cc3f08b250686 0x1f3c3ec87d11366 0x170c4e648d18cc2) (w 0x20844bb48d58492 0x36a46cc8d31202 0x21a209ec13d0162 0x159a46ec92b0b1a)) (q (w 0xa5a470c6510bea 0x1bc13148e58c92 0x153c20183949307 0xb3c41c49f18aa2) (w 0x94c3084a0585b6 0x28960cd8ae49423 0x25da542c24f0c21 0x6640104ad183ee))) (q (q (w 0x2f402d837d0082 0x10600787e28043 0x2f6007800d0f31 0xdf6007800d100d) (w 0x1e423f1c40b0bbd 0x18cc23347918496 0x2d461d0856715cb 0x11a226fc4df14f1)) (q (w 0x108c4e64b8b8736 0x2e3e3198566971b 0x2e3a5c8c2770f91 0x1afe234846d0d7e) (w 0x17bc14b89a10d59 0x1f025c7c6490366 0x2e4e007800d000e 0x8625cac24f03c1))))) (q (q (q (q (w 0x5ea5cbc24d00b2 0x11c20bdc1f90a52 0x1c1be45299612 0x2c260c1863886fb) (w 0x1ab25ccc5210abd 0x29425cdc6450bd6 0x17a43b64a518c8e 0xd043f68b9a973b)) (q (w 0x17ea5cfc66d05fe 0x5f42a74ba18462 0x8ec2fe81cf0b5a 0xe842958abf0ace) (w 0x15b411d85fc9747 0x9cc1434ba58ace 0x2ea63368b9a974f 0x29425d5c1ab158d))) (q (q (w 0x8e40e84bad8cda 0x2ec64fb8608975f 0x3c003800d0f85 0x16b42fd4bb390fe) (w 0x2ede0cd853c976b 0x2ee633682ff14a1 0x242a05ec0070179 0x22c45c94bbb8ae2)) (q (w 0x2ef617986a29727 0x1a92020c0070081 0x18225dfc6730bb2 0x6bc2b44bc1936a) (w 0x2f0e29e81d90a3e 0x2f161c385970a99 0x14f25e3c3110d5d 0x1aaa2e0c5c10a46)))) (q (q (q (w 0xd0a5e4c5eb0c8a 0xbfc5d44bcb8fda 0x3c0068780979b 0x17942b44bcf800e) (w 0x2f3e4318bce97a3 0x17042a0837f0ed9 0xc3c2f786ac97a7 0x108c5ce4bd58cda)) (q (w 0x1f1a5cec6110c12 0x1aaa1b5c36b06da 0x1aba5ebc4150826 0x2f1a5ecc12b025a) (w 0xd025e3c66d0266 0x76217dc24705f6 0x165c5d14bdb8482 0x93c3044ba38cae))) (q (q (w 0x2f7e12781de97bb 0x18225f0c19b03b1 0x66c2e04be38b96 0xdcc1ba863897cb) (w 0x103c20a860e97cf 0x27764ee88be97d3 0x2fae36a86d91261 0x20ea5f6c2730511)) (q (w 0x1b7a5f7c2ef05e6 0x2fc635484f7067a 0x2fce1b5826910ed 0x77a5fac2ff0f21) (w 0x2fd200cc1d90032 0x19745fbc7d912e6 0xb440a9834297f3 0x2e74215870c97f7)))))) (q (q (q (q (q (w 0x65429e4b9d8c22 0xc54189870c832b 0x2ff630a865c862b 0x2a32020c8fb0081) (w 0x2fd43b28bff935e 0x300e26e86ae9803 0x3c003800d0f91 0x2bfc2164c05921e)) (q (w 0x2bfe3048611044e 0x195413983230549 0x2f4c2e4876c980f 0x14bc2a945c18b82) (w 0x64c0d881d88b93 0x2f4e2f3855a8327 0xd02604c4430c71 0x20944e64c0b92f2))) (q (q (w 0x1a22606c90511ae 0x165c2a74c0f8b9e 0x14940ca4c118a56 0x103c20a8606832b) (w 0x2ad655a88009827 0x184260ac2790f85 0xb5c6074c178122 0x297a60dc7e11833)) (q (w 0x1dfc2594a5f8646 0x1dfe18686ac8967 0x306260ec2691579 0x1f443f08c198cce) (w 0x14cc0e58568983f 0xc1c1a04c218cb2 0xb5c3444247848e 0x20f44e64c238cce)))) (q (q (q (w 0x9a41854c258ff2 0x309e2f9860e8617 0x2652093c1270565 0x762614c66705b2) (w 0xd0a10fc227043e 0x2252093c2fd024e 0x2482615c8a1157e 0x18e2616c8ef0742)) (q (w 0x2ea2223c44704f2 0x9a41868abd1342 0x173c1278ad69343 0x3c43928782985f) (w 0x3c615882b30b52 0xa22392c23b039d 0x174c5db4c3185da 0x1a244db86069867))) (q (q (w 0x25d43f38688986b 0x30de61985d312eb 0x182261cc7150c21 0x30f65408c3b936e) (w 0x181a61fc5f70d91 0x310635589b5936a 0x20e2621c62f08cd 0x26f43474c4585da)) (q (w 0x311e273899a937b 0x1d643804c498ca6 0x6c23c80430706 0x9b437343b5876a) (w 0x172c5774c4b84d6 0x313e0cd824f189b 0x314632d80d31371 0x2a7a629c2730551))))) (q (q (q (q (w 0x2cf415282a7039a 0x315630e86ac953f 0x145c28e84eb1711 0x2ce05980da9713) (w 0x2b8262bc70f0ea5 0x9ec51d4ae1835e 0x31660c282029477 0x316e14180f70589)) (q (w 0x1a2262cc23318b1 0x94c2e783451312 0x317e38a876698bb 0x3186181814f0685) (w 0x222a631c6230fc9 0xdba632c8730cce 0x152c3524c678726 0x69c1474c6988aa))) (q (q (w 0x31b631b845098d7 0x21e2088c1110691 0x15b2637c0c109ba 0x9dc6334c718a56) (w 0x319e1458b0704f2 0x22642ec85db06f9 0x317e62f834898e7 0x31d60d2819f100d)) (q (w 0x31de55e897f068d 0x5a463cc26106c9 0x31f619285fa98f7 0x183a3d5c7ab0ab5) (w 0x183a63fc4270b26 0xac1ca4c818f56 0x2e362158b8c9907 0x1142642c38d08a5)))) (q (q (q (w 0x940724c878976 0x14c431c4c8988a6 0x323606084689917 0x77a335c66b1399) (w 0x19a43354c8f8e22 0x1b4383805e8cd3 0x19ae641854c80db 0x2c7431b814701b1)) (q (w 0x156a06cc46908da 0xe52383cb9b0c36 0x14bc2a8854f0bb6 0x320e0c8828c963b) (w 0xa9a648c2dd0681 0xddc29d4b7196e2 0xc144c54c938786 0x15d45c34c959502))) (q (q (w 0x19142f58ad2970f 0x1f845404ad38aea 0x326621e8946992f 0x326e2e3858715ad) (w 0x3276012802b03dd 0x327e2f785e91399 0x2734650c6630d11 0x328246ac24911aa)) (q (w 0x186c34345c38b86 0x283e507868e9943 0x2dc609b813b16e1 0x2d2a651c61b0a75) (w 0x5544e64b4b9896 0xd041a48c610602 0xfdc24f877c98c3 0x1a2a652c68b0d12))))))) (q (q (q (q (q (q (w 0x5940714ca78cca 0x2e6c2f58bc09953 0x32b621489cc9957 0x32be3f889f50a75) (w 0x1afa5e0cbc10d59 0x9e440346bf8742 0x6c44bb4cb184ee 0x1e9c54049778366)) (q (w 0x32d62e988a09967 0x197265bc9ab0ac1 0x314265cc63f0b06 0x328c3444cbb8742) (w 0x123c63e86c6997b 0x2dc43bc4c7d8916 0xc8c32a836106be 0x22c046861096e3))) (q (q (w 0x32fe1668c6a8117 0x14ac55f872516fd 0x46c20480629983 0x56c03f4409823e) (w 0x163c2c28c2a82b7 0xf160f283c49857 0x164461581c910ad 0x56e0b4815a9857)) (q (w 0x3920b4c7350de1 0x1842661c0e9026e 0x1e8c29e4cc58f7e 0x33264ae8a80998f) (w 0x329a54fc659153d 0x2c0451044a5894a 0x1fc06782aa9603 0xaae130825f167a)))) (q (q (q (w 0x27b2653c2d50565 0x2cec23849ed8346 0x106420d841d0ca6 0x19ec3298c0888e3) (w 0x19dc3408c049677 0xa8e50082a29813 0x15b205ec8450179 0x14ac0d481a106e2)) (q (w 0x2c663308b189403 0x332e0f6809d03dd 0xaa2666c27d06e1 0x1aaa667c27d0396) (w 0x15d42f58a6b09f6 0x1f9c38a87df1366 0x107420d86c689f7 0x2e1e3228b8694d7))) (q (q (w 0xc5438684e10d5d 0x171c5444cd18c92 0x335618b835e99a7 0x334a66bc2350405) (w 0x2fb2659c5c71966 0x94c4594cd985da 0x337612988b499b7 0xb1266fc2dd1441)) (q (w 0x338633b827505d2 0x14f2671c2e70511 0x171c61e49f793ee 0x339e1f284d699cb) (w 0x1e12674c27713e5 0x7ca675c19f034a 0x12e0258ced8352 0xaa2677c5cf1501))))) (q (q (q (q (w 0x9f45664cf18392 0x7b401181f0959b 0x171c4ba8cd299e7 0x33de0c8828a99eb) (w 0x33e60e283310549 0x33ee0f68ccb04c9 0xaa267ec2790515 0xe5a67fc0390076)) (q (w 0x340622984510802 0x127429d87a70d1d 0x340e229845106ee 0xdca682c49d0d1d) (w 0xa2a683c19f034a 0x34262208d070c6e 0x18e23d5c7ab0c0d 0xf6c6734d0b8892))) (q (q (w 0xd7c192815a99cf 0xcac3644d0d86ca 0x50c1524d0f8cfa 0x1f843474d118552) (w 0x2e662bc8b989a27 0x334a51fca3f1751 0x16b42f04cd38322 0xd8412f815a9a2b)) (q (w 0x18dc233415b86be 0x71419482a49a2f 0xf41d1432984f6 0x1eb43f98ba88747) (w 0x34662e789348f5b 0x1a8268dc5c70d0d 0x16646384d1d8bb2 0x56c63d8b3c98e3)))) (q (q (q (w 0x172c12286089a3f 0x2a962ce8aa4848b 0xa924dac9b50d61 0x31c2690c31704f6) (w 0x153a691c1c90cb2 0x23c3064d258c4e 0x335c1644d278122 0x2c00183e50fde)) (q (w 0x80a07fc0ff0506 0xc6416487ef82fe 0x51c24984f299af 0x34ae1fd84329a53) (w 0xa32696c0db01cd 0x1f544534d2f835a 0xe2c2294d3185d2 0x34d604d80549a67))) (q (q (w 0x322469bccc301b5 0x34ee0d2828a9a73 0x76269ec48b09e9 0x2f4a69fc57f04b2) (w 0x2f4e3bb8783073e 0x2f4a6a0c18503a1 0x10e621c843b0002 0x189c11a823d0b79)) (q (w 0xf41d24bd38c4a 0xe9e01e83a6874b 0x32c23e5c03d0f95 0x19fc6044cb184ea) (w 0xdf644c837c9813 0x2332470c53111c1 0x2fac4ee48cd8cf2 0x1f6e03787da93bb)))))) (q (q (q (q (q (w 0x2f1257ec44515f9 0x196c5744bc58a56 0x2fae32a8cf895d3 0x2b62025c59d0095) (w 0x1a0407f45798af2 0x5ee137817a81ff 0x2c6a56cc5971981 0x16645004b1b85b2)) (q (w 0x2a965528ac49403 0x30924feccff13f9 0x194435f4ac59086 0x160028b1c8d7f) (w 0x255258ec46f1711 0xcc4bb49558c9a 0x2e262078b8c92ef 0x31f25c6c415193d))) (q (q (w 0x2fa457f4c2587ca 0x235612e88d495ff 0x17762ee83db0bc5 0x178e20c841d0ad5) (w 0x19f433c867b06f9 0x26fe21e89be98fb 0x317207fc00901fd 0x19ec6124c5d85ba)) (q (w 0x13ee32284fa984b 0x37a57fc03315fd 0x6bc5e84c9f809a 0x330653c8abc97a3) (w 0xcda395c72b02ad 0x3444152818f046a 0x1ed63da8b7a99f3 0x2d22253c4a70d1d)))) (q (q (q (w 0x2dee2738b49888a 0xd84117809d1681 0x1c8a5a0c03706ca 0x3ec16247238b66) (w 0x9dc60a4d438d02 0x174c0cd895a982b 0x48607d81209a8b 0xd726a3c3930add)) (q (w 0x1bc09f8d4984c6 0x46c25c810700f2 0x11e4442816d024a 0x9d460a8027034a) (w 0x12e6144899d051e 0x29425d8c5eb1761 0xc7440d4d4b96e6 0x353601584529037))) (q (q (w 0xa3c1448637182a 0x2cb225cc4b91102 0x1e944d7853d0c2a 0x176c5d94d4f8b22) (w 0x354633b8bbf0d4a 0xa224e5c3db1395 0xc344724d5384ea 0x48c04a806291cb)) (q (w 0x96400c4d55823e 0x355e20a870d0dce 0xa326acc6130d11 0x101c35149e593ca) (w 0x171c2a04d5b8d42 0x21ac2ba886c9abb 0x16242bf89329abf 0x19845284d5f9abe))))) (q (q (q (q (w 0x358633b89c294a3 0x2a326b1c7a31415 0x185414b4cc99992 0x163448c4d658c42) (w 0xe842244d6790ca 0x19fc2d686390ae2 0xa7430c82949ad3 0xa765d88a88852b)) (q (w 0xb7464889891441 0x3444194807e8c33 0x31ec18d815a8653 0x6bc4c0415b85ca) (w 0x134c25f800e85cb 0x261e4c3865c9303 0x14a25d8c26911ca 0x262454045298cae))) (q (q (w 0x2df443f4c7b9536 0x35b632a8a6a9ad7 0xbdc17c8c7d0da1 0x15dc5148a8898fb) (w 0x1ca602987289adf 0xa6a6b8c2511399 0xc8c36640ab8156 0xdf45be89129ae7)) (q (w 0xf5420e86670cc2 0x35d61ee83df0836 0x2322237c17308dd 0x10746b94d7796de) (w 0xa842b84d738836 0x1b346b684710c5a 0x244c485887f11fe 0x18f431f86430c82)))) (q (q (q (w 0x106420d841d0c76 0x106420d8d7688e3 0x6bc06085289aef 0x2af414b82991216) (w 0x14a620c841b083a 0x106420d86571335 0x239613488e49af3 0x107431686250ae1)) (q (w 0x6d45dd4d7b8832 0x18b420c841d035e 0x6943ba4bbb8c4a 0x1dd64ce828f19d2) (w 0x35f63ba82cd1441 0x1bca6bfc1b50529 0xbdc1a0415582aa 0x2b9657285709b03))) (q (q (w 0x6bc0da890b0cae 0x107423480c1052a 0xa226c1c4190836 0x9d46714d8585d2) (w 0x80c0bf828c9b0f 0x9d403e83df0586 0x362e17c8bfa9b13 0x2f26c6c65b15b9)) (q (w 0xf7c1ea82db1b0e 0x32c1544d8f87ba 0xf5420e8c7c9b23 0x266c47d4c7d8836) (w 0x106420d88c908f2 0x9cc1454d939206 0x365e4d7865c9b2b 0xcd26ccc2dd186d))))))))) (q (q (q (q (q (q (q (q (w 0x10743668a6b0cfa 0x29ae03e807b0836 0xdca6cdc185039d 0x68c0d58d9d8882) (w 0x368638180429b3f 0x1a8c261847311f5 0x194c19a88ff05d2 0x10743698a6b0d9a)) (q (w 0xcf403e807b0836 0x11e447d4a6b8ce2 0xba4133828c9b47 0xf741ea826906fa) (w 0x241a6d2c90f07be 0x25dc295801b0a7e 0x29f4328814f0ae2 0x6d4149890b068e))) (q (q (w 0x6440ec81e1035e 0x25cc3a189f51b4a 0x9b432e87d90fa2 0x1064206841d0c42) (w 0x190c12c8591118a 0xa4c29488c88527 0xa443218a6b1206 0x194c4554293921e)) (q (w 0x29ac481829318fa 0x364a149c90f0522 0x1972294c8c90ca6 0x261c14948ab8f9e) (w 0x2cb2149c6430b22 0x360c47f4a6b8c86 0x145426188fb08e6 0xd1c0a484170836)))) (q (q (q (w 0x1d3412c87d912e6 0x360e1828a6b0f9e 0x2eec44c8269052d 0x190c17989c31ac2) (w 0x369e21e84529b4b 0x23244838da98716 0x2f40a9898f118e 0xf741ef83d51b4a)) (q (w 0x368c481864304b2 0x1b7c4c38903060a 0x190c14989131b06 0xa4e19e890f0b22) (w 0x107433886550da1 0x106c5b748c78836 0x165c1e048c98832 0xb445cf838b1216))) (q (q (w 0x263c05e8913120e 0x144c0a481670da6 0x23a447d84c30a2a 0x23fc320847708e6) (w 0x106c1ea88991192 0x10641ee83df082e 0xa4c43f8d7704b2 0xe2c22b43c1921e)) (q (w 0x5244c78907130f 0x23a447d84c30a2a 0x232447f847708e6 0x35dc12c84170836) (w 0x106c5be89130c7a 0xa4c43f83c1083a 0xba41be43c1921e 0xf7c1ee83d505fe))))) (q (q (q (q (w 0x40c00582029b07 0x117439781570212 0x204c206807d00f6 0xf7c1ee8309060e) (w 0x18442658b16860f 0xc1c0a88091017a 0x13dc12c85910692 0x360c16182c51aee)) (q (w 0xbfc1be867704f6 0xf5417b88c71226 0x1f644b983df07ba 0x363c54687d70e2a) (w 0xf5417f837d0b22 0x231c48983df07ba 0xa4c43f83c105ee 0x5941ae4293921e))) (q (q (w 0xc2623a8902860f 0x243a1e0c24f03b1 0x360e14988b105de 0x363e27b89d31b25) (w 0x363c48186d908dd 0x40c66b82c49b1f 0xf7c4ce8ce313c6 0x364e13a83dd00f6)) (q (w 0xa4c4588d831b1d 0xf7c3f74293921e 0x35ec48547ef80fa 0x76430481af0bd6) (w 0x1d0c0c8824f0b9e 0x2a343eb87150fb2 0x33226bdc2930b22 0x303a6c1c5910b9e)))) (q (q (q (w 0x2e0a607c8990cce 0x106420d863b0c82 0x16442e789609707 0xb3414986671b1f) (w 0x1ec08380b71706 0x26741ee82af1592 0xf7403d82af020e 0x7645dd82c29707)) (q (w 0x2fb40c887ef10fe 0xdf413a8591051a 0xf7c1ee83d51706 0x93c1a04bbb849e) (w 0xdf46c988b11b47 0xf7c1ee83d51706 0xdf45dd82f7057e 0xf7c1ee83d51706))) (q (q (w 0x2eee3ec874312e6 0x22c46d2c2591921 0xafc6c98dab8526 0xf741ea8b8306fa) (w 0x2cb43ec897307be 0x364e4b98daa857f 0x364c6a4c1651a91 0x75403e8073057e)) (q (w 0x352215fcb2d0fb2 0x22c2039c07d00e6 0xafc17b807305ba 0xa4c0ea8b2d1776) (w 0x190c6b5891280e7 0xafe20d841d0c7a 0xf545c1837d00e6 0x23ea039c3df07ba)))))) (q (q (q (q (q (w 0x2d5c24e84af08a2 0x26740814bbb8526 0x1ce1ee807b00e6 0x242c30481b51aad) (w 0x19442e781930602 0x244c5be86d110fe 0x2dc05e8bbb02a2 0x106c20e80a901ee)) (q (w 0xadc2c888c51026 0x1f5c38a87430576 0xd2409587d10fc2 0x2cb43ec89730682) (w 0xf545c1837d057e 0x1cc16683df07ba 0xdf215bc2590526 0xf741ea8b8305ce))) (q (q (w 0x22c215dc07307be 0xaec08182b705c6 0xf545c1837d00e6 0x1ce1ee807b07be) (w 0xade2e684b10d1d 0x226215dc8c911fd 0xa4c1668aab05ae 0xd3c36848c980e6)) (q (w 0x332431d84711226 0x10745f685cf12c2 0xa4c6ba85910836 0x35d46c744719192) (w 0x3562555c2931193 0xd043b187e10b9e 0x18f448986d105ee 0x106c20e8aab0c76)))) (q (q (q (w 0x11c445882590526 0xa4c23888b105ba 0x232416e829288e3 0x119c47f48c98526) (w 0x106420d88c90c82 0x232623886250c5e 0x1a0c6b986d71aed 0xa4c34283dd07be)) (q (w 0xf7646488b108e2 0x11c41718d7b174d 0x2df448988c91162 0xf7620e841b07ba) (w 0x1f8416682e3181d 0x21fc3218b2d0fa2 0x363a238c29307ba 0x226414986670c86))) (q (q (w 0x226416b83dd10fe 0x11c414346838526 0xb02464c68304ea 0x23243f78d7b19ae) (w 0x1a0c13a88151226 0x1ce03983df08e2 0xfb404886651399 0x170c34483010606)) (q (w 0x324434786110692 0x204c20685cf05ba 0x1f644b98591118a 0x1f5c38a87d10fc2) (w 0xf7443f8643165a 0x1cc45882590526 0xa4e2e6868e80e7 0x15cc2c7872911d1))))) (q (q (q (q (w 0xf7603988630cba 0x14f2238c5990bc5 0x15c42b9851f19ee 0x106420e81c90bc6) (w 0x1a0e139807310c6 0x15d43f7c63f12c1 0x1a0a464c5c71aea 0x1e94464890b0cb2)) (q (w 0x35d42e386890fca 0x1a0c53089068d07 0x1a0e139807310c6 0x232612985cf1879) (w 0x2562555c5eb1879 0x2e0e4d78b7d8b0a 0x21fc2e386890fca 0x25741ee4bbb8d06))) (q (q (w 0xafe2e782bf0d12 0xd043b289af07b9 0xfcc4e6495d84a6 0x1a3c094825d0492) (w 0xa641a08343197a 0x1d344b989f50fc2 0x2df43e787d90fa2 0x2314409840d0b0a)) (q (w 0x303e2e3868310fe 0x19844898c7d12b9 0x1a0c43f82bf0c26 0x22643338bba857f) (w 0x2cac485495d857e 0x106420e85730afa 0x1a2c24288d49657 0x1f841598341024e)))) (q (q (q (w 0x17345ddc75712e6 0x25843e787d90fa2 0x241c595864312b2 0x199c13482f912ba) (w 0x204c20682bf1132 0xafe341887f118a 0xafa039c07310c5 0xfb465642bf85ba)) (q (w 0x1a3c30889530256 0x198c3328c910692 0x25cc3f087150c36 0x258448588e9130a) (w 0x1f3c3ec87d10fae 0xf742b985990b3a 0x17842e782530a9e 0xf54341887f034e))) (q (q (w 0x2314409840d07be 0x18ec313868500e6 0xd2215fc2dd057e 0xc0c46a89cd182e) (w 0x303c34783f30602 0x27d43f087150a76 0x186c331866512e6 0x1f643e887d70c3a)) (q (w 0x16143218b7d12c2 0x171c4628813081a 0x1a0c43f82bf120e 0xf1454542bf85ba) (w 0x178c20c84170716 0x1f921e2c0730b32 0x1cc2c28d7d17fe 0x1cc0d38c6687bb))))))) (q (q (q (q (q (q (w 0x23ec1ee8907102e 0x11e4237890287e7 0xfce15f88b107e6 0x1ed21eec3dd120d) (w 0x1b6c0b984f70896 0x2c14354868507e6 0x22c403983dd034e 0x319c47d43f3857e)) (q (w 0xf7440b81a707e6 0x1b5c23743dd80e6 0x244c15f88b10a52 0x18d42b842bf87ba) (w 0x106420e81c9054a 0x69414743dd80e6 0x243c177877487e7 0x244a206c073057e))) (q (q (w 0x107617b82ff118e 0x2b72237c08d0c1d 0x22622f1c65b04f6 0x19c433b891305fe) (w 0x241a331c2bf121e 0x15f42c2890b078a 0xd1420e887e878b 0x107615f890f144e)) (q (w 0xd0416d8ce31089 0xf546048d8905ee 0xafc48782e904ea 0x1f644b988b104a6) (w 0x25cc33183408d07 0xd02331c8b10fb2 0x19641ee477585f2 0x1aa45e683371216)))) (q (q (q (w 0x2264458807d00f6 0x35b434d8288866f 0x21fc13983371226 0x94c16786630eea) (w 0x1f3c4d986831132 0x103445887d912e6 0x2fb21eec2bf121e 0x54c422866385e6)) (q (w 0x19c46b686d31206 0xb3c19b841d1226 0x25cc3e789b3055e 0xafc48782530fb2) (w 0x69c2ef43379162 0x302417486a5050e 0xf5413983371132 0xafc487807307be))) (q (q (w 0x10762388072866f 0x1074485857d1351 0x1aa419c82c318b2 0x302403e807b07be) (w 0x22c412982bf07aa 0x244c369852880f7 0x1c541ef85df00f6 0xba413a83d50fae)) (q (w 0x1a8c2df82bf121e 0xf5460482e90d4a 0x1ee19b82bf121e 0x226403ec25315e9) (w 0xf7419b887f00f6 0x1f644b9840d1162 0x106c261851280f7 0xcde15f890f082e))))) (q (q (q (q (w 0x242c489857d1519 0x23fc4cd8d790ca6 0x1ec20c841b0612 0x11dc4df88fe8613) (w 0xf5615f890f0612 0xf5447483c51519 0xc2419b86d31226 0xafe03d82bf121e)) (q (w 0x2df443f84730575 0x1cc394859d120e 0x1ce15f88fb00f6 0x23ec039847b11d1) (w 0x133405e4073857e 0x301203dc4d10976 0x247442884cf097a 0x220426888368577))) (q (q (w 0xe3c1b742bf9116 0x172c2c48bb68613 0xf162c4853c866f 0x18e219bc615066d) (w 0x2efc5d243d5892a 0x171c61a43dd8a56 0x10365008aba87bf 0x46c0928491020d)) (q (w 0x51c0a1846a820f 0x1fe039807e882f 0x28f218dc0730635 0x1cc51b441980e6) (w 0x107603989928837 0x27f2238c0731551 0x1cc51c452980e6 0x1ca603989f88d07)))) (q (q (q (w 0x29723dac07313a1 0x1cc59a481380e6 0x211603989fe902f 0x3a431c0731679) (w 0x1cc006400f80e6 0x1e0398006801b 0x36243fc073153d 0x1cc68f40d980e6)) (q (w 0xaae03982aa9133 0x2ce2458c0731a19 0x1cc5a048c580e6 0xca60398328918f) (w 0x26020adc07302b5 0x127422b407380e6 0x23ee0be81ce91d3 0x102474c37711d1))) (q (q (w 0x132c42948ff897e 0x132c42349039262 0x25c44e14907922e 0x243e5b88a089217) (w 0x11b2489c613143d 0x244a01ec039007a 0x9ec31c49138fca 0x2606007877a92bb)) (q (w 0x115a4aec67d12b9 0x9ec5264993871a 0x274629786389353 0x28aa4fcc6d51485) (w 0x27fe26689fd8bb6 0x3400780070f3d 0x34007836e946f 0xe4c1c883e71473)))))) (q (q (q (q (q (w 0x1c00780108723 0x3c3d74a3d801a 0x27f2521c007001a 0x9fc66649fd898e) (w 0x29762228638949b 0x290a54fc2eb0589 0x29b455085d90bb6 0xaea554c52b0716)) (q (w 0x31c255dc44b00f6 0x23c256ec1c9149a 0x28f2595c58f0b0a 0x2b7431c4b35899a) (w 0x2b762cc852b152a 0x293259cc67910b9 0x18d40e4856d19e6 0x18fc3208924967b))) (q (q (w 0x2dc62ec85529683 0x243e36a8671121d 0x2ffe2fa85310ae1 0x30262b887cb0ad1) (w 0x303e33886d30d8d 0x37a60bc04701c9 0xa8c1548b3d108a 0x21d2422c0470392)) (q (w 0x222259ec8bf0c92 0x1a2263ec6450c92 0x13c43684c3b9876 0x32f60b180e8995b) (w 0x32f2666c04f00fd 0x33c03f4cbd809e 0x205c15282a7039a 0x21741c84cd799fe)))) (q (q (q (w 0x28d60e08a3499e7 0x343667f88170d05 0xe4268fc67b0721 0x3c3c34d49897a) (w 0x1fa6abc007001a 0x11141b94d6b82c6 0x9241a04d6d871e 0x13403f42498602)) (q (w 0x35ce07180e901a2 0xf1c0e180cd0611 0xe840298abf0d7e 0x33407243098b32) (w 0x35d60128d008d7f 0x1fa6bbc04f01cd 0x2d6a6bcc16f02ba 0x7241554b5b8cf2))) (q (q (w 0x35ee1c984528557 0x21146388a4d0551 0x7344fd48458392 0x16440ec49fb9af2) (w 0x19e433d800e98e3 0x134c03081249afb 0x362607b80b880c3 0x31441d2805301c9)) (q (w 0x19cc6454d8f81a6 0x14cc0cf8cf89b27 0x340267cc1c904e6 0x47a6d5c28b034a) (w 0x25cc1a0407380e6 0x2fec3f68bb89b5b 0x8c02a47ed85fe 0x1c5e37187169b5f))))) (q (q (q (q (w 0x2292667c659199d 0x20e26d8c9271772 0x1bc26d9c8491772 0x227a6dac14b02a2) (w 0x36e66718db797ea 0x22826ddcbf51149 0x36c466f89231772 0x1f3c3e889b30fc2)) (q (w 0x294423c89149b7b 0x36fe1668da294a3 0x2fb26e0c479108d 0x92c1a44dc3859a) (w 0x2fb41748db69b8b 0x52c0a886f29b6f 0x12942e18dc50f06 0xb845ab4dc785be))) (q (q (w 0x6ac3e04dc98952 0x8f46044dcb8346 0x8cc0e84dcd86ea 0x46a6e7c2ad0586) (w 0xb0a083c107027e 0x3332156c2ad030a 0xab46e74ccd806e 0x226044872a855b)) (q (w 0xd041a182570e55 0x35061198d409b9f 0x36ca6e8c1531b89 0x2fb26d9ca1d16e6) (w 0x12c46e34dd385d2 0x2ebe5d78c529bab 0x375e0d581a30021 0x37a0acc1591ad5)))) (q (q (q (w 0x1f726b5c04d02c6 0x26cc5e647dd86e6 0x6943d74dd98f9e 0x6943e64ddb833e) (w 0x377e1458ddd833e 0x37860cf81a50f81 0xd0404782430e55 0x6940084de38686)) (q (w 0x172c5444de5833e 0x1f442e38d129bcf 0x18dc5268ae89a27 0x13f627e8342949b) (w 0x1f644d989730d5e 0x9ec1564ae98f9e 0x7840a48710855b 0x1ee03d88468e23))) (q (q (w 0x54c6f4c2db1b89 0x38c04d85289bd7 0x196c069809b81ca 0x37be139894d1bdb) (w 0xa1a6f8c4751229 0x2c644244df385d2 0x25cc6e24df5924e 0x21246fa81530fd6)) (q (w 0xa2467182cd08ea 0x11d44334df59bda 0x37e61258b9e9bef 0x1f026fdc4751169) (w 0x6ac0d1838b1436 0x37fe23c88b29bfb 0xb125fbcbf71971 0x1ec2284d299a52)))))))) (q (q (q (q (q (q (q (w 0x1ee225843d1b26 0x37d2554caa91245 0x37426fac27b1b0a 0x198c1448db3059a) (w 0xb341444dd184e6 0x294417f889a9c03 0x33fc0d187dc94a3 0xac31484411b7a)) (q (w 0x294422b828b08a2 0x380423c8b57093a 0x36c413987d10fc2 0x37b46e887cf1366) (w 0x37d43ec897304e6 0x15cc2c68aa894a3 0x11d432e892511da 0x11043d74aa988fa))) (q (q (w 0xe2c0d581a308a6 0x1974476858d1246 0xa2c6d8c47d08ea 0x29441398ded129a) (w 0x9cc6f68df694a3 0x11e448d4a5194a2 0x126624c84489b7b 0x37b26e8c1f5031d)) (q (w 0x1f846774df584e6 0x37d46fd4e038fa2 0x21a2528ca511c0b 0x36dc3b289af165a) (w 0x37544254db790d2 0x1f846dc824716ae 0x24043ec87d112e6 0xa24166882111a6)))) (q (q (q (w 0xe2c50d80109b73 0x253c46e81a30356 0x36dc4978db90cba 0x9cc6fa8def0516) (w 0x29465288869116e 0x300a06cc0d301b1 0x14b42de4c038cda 0x36e601b80e49b6f)) (q (w 0x14c1c5859d078d 0x16645008a2c9bab 0x392516c1c90cb2 0x3644a64def8196) (w 0x381e32d894c81b3 0x67c683836f08a5 0x3941458d3b0072 0x37bc6fa894d1c13))) (q (q (w 0x362705ca5104e6 0x29447058053074a 0x367468040d99c0e 0xdc145819f034e) (w 0x37326cec053008e 0xca4065807f19f2 0x7243418c531a22 0x367406c86591bea)) (q (w 0x382c01b8047009a 0x382206cc27314a2 0xca61398d9d1bde 0x230a528c0cb0f09) (w 0x36606c82731bda 0x3622629cd4d1a01 0x95c00c4cf9888a 0x1c746258d1188ba))))) (q (q (q (q (w 0xda427080c70e32 0x29e401884150be2 0x25546b2855f04da 0x1d340da8abd1afe) (w 0x1d0c3e789b3130a 0xdec6b14d4d8fb2 0x372c1464d6393c2 0xc1417f88729b13)) (q (w 0x37360d587c29b97 0x381e0d581a30f01 0x35362c183051a99 0x33063a689b31981) (w 0x25da705c47d11d5 0x25de14b82990186 0x494352840b00c5 0x1c7468886e69c1b))) (q (q (w 0x4cc2f880c70e32 0x35fc4aa826b04da 0xc140da8abd1982 0x26c2099c9850e9a) (w 0x3594163426b84ea 0x6d42c18cc11afe 0x1caa163c9850e9a 0x5f439240918122)) (q (w 0x36922f8c56d0ace 0x33e238cc7d912e6 0x9d46c2471d819a 0x1c76141871c9363) (w 0x270a014c029072d 0x186c66349c38dbe 0x331e0d18dcc9983 0xc601880330529)))) (q (q (q (w 0x5524c5c98b16ad 0xb7c4c5414f829e 0x25cc16d834282ab 0xb6c1a0498b8fb2) (w 0x5441a34cf98496 0x25cc67c4d1184ae 0x12ec59a4d858fb2 0x345e3158d16966b)) (q (w 0x9d438e8cc70519 0x383e23c88809b9b 0x18dc6944e1181b2 0x1ace5a98a230d66) (w 0x1ab426e85e515c9 0xa640d7861d14f2 0x32e2572c657052a 0x6ac3cf4d299a9a))) (q (q (w 0x3045724d4d8346 0x38561d08b531c27 0x68c0d58da50f91 0x385e38e8275051a) (w 0xa6270cc0190085 0x2ca613386371652 0x246a70dcba31c15 0x1acc7054e1d9a52)) (q (w 0x1d3453c82990182 0x19dc32e87cf1366 0x26cc3a68e148d67 0x1acc26e8e0b1c2b) (w 0x1ace32e87cf060a 0x30426e8b531c15 0x226c3368a730d5e 0x1f3c3a689b30d66)))))) (q (q (q (q (q (w 0xbcc70d8d670cba 0x116406c8e1d060a 0xc1438c8b2c8d67 0x384423c86b3123a) (w 0xe6401583c68d67 0x38863158b289c3f 0x1acc711c47910c9 0x37a2359cdc1129a)) (q (w 0x38726e0c7d912e6 0x197270dc4591c36 0x386c6b38e1d9b82 0x3640a98479129a) (w 0xa5a359c6b31c22 0x1acc7114c5598aa 0x386e0da88e48d67 0x21e4511888f1176))) (q (q (w 0x202c22280cd0e3a 0x389636f8bbc9c47 0x37fa5c2c1b51709 0x2e2c2af46b38d66) (w 0x160c6bf8d650182 0xe6c6464b8b836a 0x6d42c185610e26 0x389e0688468991b)) (q (w 0x1ab2714c13f0205 0x21ea5c6cb8d0cd2 0x114c1c58e2b88fa 0x38be2c6865c9c5b) (w 0xe2c718c47d10bd 0xc145744e3388a6 0xb1c3e74e358cc2 0x34a61828d291972)))) (q (q (q (w 0x38b4443858d1c39 0x295c21e883702a6 0x2ca460188389c6f 0x1ec3a689b304ea) (w 0x287442787cf0cae 0x3614596407b94ae 0xc14694807b1653 0x1ee06c86b31c6e)) (q (w 0x38ca601c0710671 0x262c4f04e37887a 0x262e0a98e3710d6 0x9dc3c0838d1c61) (w 0x21b432b8d9304f2 0x114c52b88351316 0x114425d84cd179e 0x1ec42a8305087a))) (q (q (w 0x365a03dc6b301b2 0x2d5c44387e50b1a 0x114424e82dd1c5a 0x385a4c5c43d1116) (w 0x36946dd4e1785ce 0x1f644b98e171b77 0x24e270bcb2d060a 0x384a716c93319be)) (q (w 0x38b4709ca230742 0x9d4173828d18a6 0x26cc3a6843d060a 0x36ec3e887e10f9e) (w 0x34a418287d912e6 0x38d26ddce17165a 0x214450e8e1785ba 0x12a40aa4dbb9b76))))) (q (q (q (q (w 0x11f447a4e2d82a6 0x122c23383a11c6f 0x114c4e58401180a 0x38b449c865708a2) (w 0xc146948dbb0212 0x1acc06c843d1316 0x35bc436498b80f6 0x60c31c85d30cae)) (q (w 0xa340c8802b0f02 0x1c7413a82e70cfe 0x384c4364183887a 0x27843a689b310be) (w 0x2d5c71a87df08fa 0x21ac0c1885705a6 0x12f424e8bcf1c66 0x20d42288453099e))) (q (q (w 0x215443783051c5a 0x36421e807b1316 0x11d4441407b8d66 0x22720c1c07b01b2) (w 0x262e6d98bfb08ea 0x21226d9c6df1ac1 0xba46d98cf908ea 0x13443178e249b67)) (q (w 0x25cc6d9898b162a 0x1acc6948aa90fb2 0x60e0c1830500f6 0x262e50e8d4b1091) (w 0x60e03d81831bed 0xb9c1468e171b61 0x2a2c4a74aa984ea 0x22741698e351b62)))) (q (q (q (w 0x385c32e4aa99552 0x249c55489230b1a 0x262a554cd29124a 0x249c55486611c5a) (w 0x262e4a2830508ea 0x2aa60a982df0685 0x1ec0c1898b1bed 0xdba03dc6b301b2)) (q (w 0x38a4164418384ee 0x19841b5498b8586 0x2fbc4e1436b91be 0x270e0848b150c5e) (w 0x2b64545817d157d 0x11f42c688ad1172 0x216465c865d1176 0x22ec70a8c529a53))) (q (q (w 0x38845c58d89051a 0x10f459284dd1c46 0x2e2e4d989850e9a 0xb0c01581ff12ad) (w 0x1c7413a867f051a 0x2e2c17b830d111e 0x12f45ab8b93059a 0x1144229849d099e)) (q (w 0x34a43e787d10fc2 0x21644058875087a 0x1acc4e18dfb117a 0x21e238ec0d900f6) (w 0x362407e80cd09e6 0x9d421e880b1bfa 0x384c50588ba9387 0x1f443a689b313ea))))))) (q (q (q (q (q (q (w 0x34042c6865d0f9e 0x64401589c31172 0x36443a8275051a 0x2e2e21e845306ee) (w 0xe2c6a5c47d1159 0x12ec1748b8a9b13 0x21e25c5c43d08a2 0x30426e88bb16a6)) (q (w 0x9a453986af157a 0x26cc5c5888f0cda 0x163432e87cf0e9a 0x202c43a8d891172) (w 0x2e2e21e845301b2 0x27a2637cc6f0d5d 0xa34161802b1386 0xc3444782e904ea))) (q (q (w 0x2e4c3398b8b05ee 0x114422984bb099a 0x216406c8875087a 0x1ec6fd86b300f6) (w 0x1f443f08dc89387 0x37ec41d88bd1a52 0x364359871d1386 0x1d0c099407b80f6)) (q (w 0x32e43e787d9058e 0x2d7a099c3050b06 0x1ace48b894d1746 0x1d34060846515c9) (w 0x1c441a3471d9366 0x1c74388c24b0336 0x50c54f471d860a 0x227c05a80db027a)))) (q (q (q (w 0x33e45fa87111096 0x18bc31b8885060a 0x1f644b987430e3a 0x24ac46e865d0f9e) (w 0x22dc099892d0d66 0x208406c888510d2 0x2d603d890111a6 0x2d7a388cd850cb9)) (q (w 0x26cc3a683051c26 0x253445b865d0f9e 0x24b405a86b311ba 0x21a445b89170266) (w 0x234c41080d9110a 0x2d7a05ac07b1202 0x26cc59284dd1c2a 0x3694359c3050ec2))) (q (q (w 0x21a4099892d060a 0x24bc48088d31042 0x221405a8917129a 0x2d603d88b701b2) (w 0x227a099c71b018d 0x2fd44258dbf1ac2 0x19743ec897319f2 0xc1445b85910dbe)) (q (w 0x2d443480d9110a 0x23ba05ac07b116e 0x173c63d471b8b2a 0x24bc434824b05ba) (w 0x1ec44288b7016a 0xbcc147407b81b2 0x6943e140b5906e 0xbcc4ce871d833e))))) (q (q (q (q (w 0x21e205ac837016a 0x111406680e500a6 0x27a638a860e9387 0x2a7e20a84130d61) (w 0x33a44ce83f30f81 0x26746ee828e95cb 0x24644f0891a9717 0x6bc26e89d91c2a)) (q (w 0x1d344d988e50d5e 0x19b45fd8ae90ec2 0xbcc17488471136 0x25344758b8b059a) (w 0x11e4459830508fa 0x2842574ce1100f6 0x28462c385cb084e 0x26cc4b984fd1649))) (q (q (w 0x1fa27ec7df0fd6 0x5da694ccbd1986 0x35860748cc30142 0x13e42808bcb1649) (w 0x198418284fd0d16 0x2204459891d05ba 0x13e606c8ae908f2 0x18dc13a8b151409)) (q (w 0x3822574c2cd0512 0x39464280cd182a 0x251421e8e2b00a6 0x367406681829797) (w 0x3a40718037008e 0x60e4bd8a1c806f 0x25ee14581a71b55 0x270a6c4c13b09e5)))) (q (q (q (w 0x367470440098012 0xe942b181f29387 0x6946428d6103d6 0x11ac01e836f01ba) (w 0x270c31582771a2e 0x12ec01b8d890012 0x10f452b845308a2 0x13e403d894f01bb)) (q (w 0xa6453984de88d7 0xd0c3b0874d1366 0x39407480c10292 0x2f2c182846b00a6) (w 0x26c406e80d915d2 0x25ea235c4f900f6 0x137e6ce8e090882 0x694315803d06dd))) (q (q (w 0xa3c144899d19d2 0xbd201ec43d08a6 0x122c00489c304ea 0x100401e811709b2) (w 0x10f42298451006e 0x33a40d287c88013 0xb3416e828f133a 0xf623a8926806f)) (q (w 0x1274574cd0908a1 0x14c0728b570072 0xf4182894f09fa 0x11ac0048037128a) (w 0x11ae27c807b01b2 0x321a27ec5990aa1 0x3746fd4945887e 0x2f2e03d84f908d6)))))) (q (q (q (q (q (w 0x11ac5e580091bf5 0x42235c07b09f2 0x9d4674899d1a76 0x14b45b844f985d2) (w 0x7bc12082e496e3 0xb960d2804703e6 0x24b25e5ccfd0021 0x15cc2cd89591bb2)) (q (w 0x26746f2828e990f 0x1dd26c4c2f31ac3 0x6bc120829712fe 0x9a40d389d903e6) (w 0x82c29d497f80a6 0x27d453d844d0682 0x1f443ab87c712e6 0x15dc4ac87cf0fb2))) (q (q (w 0x19b41d0892d0a42 0x212c168897f1256 0x9a45af8c871b12 0x221418284f9113e) (w 0xb944bf8399129a 0x14c6c4884b05a2 0x227c1348b5f190e 0x2214182807b09f2)) (q (w 0x11ac48b88b701b2 0x26144d987068417 0x11c69c42e58bd6 0x342413c82770022) (w 0x3044e4444d9046 0x367407480e50292 0x281418280dd089a 0x9a46c488b70416)))) (q (q (q (w 0x221403d84f9113e 0xa52105c0d908d6 0x1d344d9892d0ab2 0xd0c4ac87610d66) (w 0x86c0a480c111a2 0x240469480e901ca 0x198418288231042 0xa560a480e88437)) (q (w 0x86c42584af02aa 0x2d7c4a6805314c6 0x24bc48b830508e6 0x86e31a828a82ab) (w 0x364442815500f5 0x556235820b116e 0x1f845ab849d08a1 0x174c64a44f98fe2))) (q (q (w 0xe2c074892b0292 0x22144a7845300a6 0x2453188231a12 0x22dc105892f02aa) (w 0x55606c807b08d6 0x34fa105c7b1184d 0x11e448f446b836a 0x242a2acc1551262)) (q (w 0x114a359c2f30dbe 0xe2c58687079b3e 0x23462c689589047 0x23dc411890b926e) (w 0x54c6e0883308fa 0xe2c3838a8a92ff 0x11f447b890b0e0f 0x24ec6f48765135e))))) (q (q (q (q (w 0x214c0a9897f1a62 0x20cc43885590d66 0x22fc49880d9111a 0x33ac14740d982aa) (w 0x37449446b3933a 0x36423c891f08ea 0xa3a06cc1551262 0x27b43c280dd8356)) (q (w 0x242e52a88c29067 0x11f421e8d3311ed 0x19724bfc9311186 0x24438858d1a26) (w 0xb744bf89371186 0x22fc06c893d0ab2 0x1274485400982aa 0x260aa85590012))) (q (q (w 0xe0a06cc4bf0241 0x10ec3e341218ee2 0x10ee2e18d7082ab 0x1a922acc7050f19) (w 0x5403648c38bb6 0x230e26988c280db 0x242e10b81f50585 0x224bfc2751be5)) (q (w 0x29a24e4c33d0d52 0x2f443564a638346 0x29a63a689b311ca 0x76a545c43100fd) (w 0x196457d4b0d8086 0x2f460d38e0695f7 0x309e41a81a50f31 0x321e42b82e71069)))) (q (q (q (w 0x32560cd85cb0539 0x2d92689c5cf1555 0x2d9662c83e50cfe 0x34c62f5857519c9) (w 0x156a251c4a30d15 0x265269cc36906da 0xb74677499585be 0x544128834499df)) (q (w 0x67c3e44d7185b6 0x36764ce8bd09b13 0x35726cfc2e912fe 0x25d61bd85c712ea) (w 0x18b42998d3b17cd 0x3a40678ccc9b57 0x2ac26d8c41d01c6 0x94c5f14db39bea))) (q (q (w 0x36ee02680e897c7 0x2d426e0c0d101cd 0x71c1324b518cae 0x387c2188c9d03e6) (w 0xe8457683c90732 0x3a264ec0530b36 0x161c4ba4dc982ce 0x35407980b892eb)) (q (w 0x3ce13887c681ab 0x3252138c2dd1191 0x4b46e747c78afe 0x77a464c2470686) (w 0x14ea64ac02f0066 0x6ea6e7c36706da 0x37ce1588dd982f2 0x2f8c2e585e51785)))))))))) (q (q (q (q (q (w 0x1d8c4fa82590336 0x1d9c38a87650e7e 0x4b43954bc38b12 0x3400389809bfb) (w 0xc0058d2e9303 0x177c2d982751316 0x10c2ac842c9a5f 0x2b0632d8ac09c0f)) (q (w 0x9c26cbcd970f7d 0x146a138c5eb0afa 0x91c3348bc909ba 0xb6c0a581510292) (w 0xfbc6c388511bd2 0x183c30488a5083e 0x26cc4b98715179a 0x17ac3e787d90fae))) (q (q (w 0x24342bf82591972 0x9c4437882d11be 0x1aa419e86dd1392 0x1f443f08cee848f) (w 0x222334cb2d04e3 0xb744b04089805e 0x1984435880d0b0a 0x217c6fa8ba2901b)) (q (w 0x3826239847b10ce 0x1aa4334886d101a 0x23243574669848e 0x1f3c3ec89b312e6) (w 0x23262398926901b 0x9d432c82a701a6 0xbfc18288a51116 0x136a708c93905ee)))) (q (q (q (w 0x145c28d847f07fa 0x11cc379879b09c6 0x13dc22581091a22 0x13740a4890d105a) (w 0x344623d88f488ff 0x78470ac191051d 0x2f642f7847f0112 0x272427b86ad0d5e)) (q (w 0x1d0c3e789b3121a 0x9641a38341059a 0x164432e87d912e6 0x172c30d8bb69c2f) (w 0x19743e889f51c2e 0x30446884e178b22 0x18440f085bf0322 0x17bc23f80910112))) (q (q (w 0x13dc35686af17b2 0x26cc486882d1392 0x1f5c38a87430f9e 0x1f644b98259068e) (w 0x22223fc5910cba 0xa640f081b30252 0xa344458191052e 0x229413a82db17da)) (q (w 0x24d423f861d0cda 0xd041a382cd1c2e 0x1b744e484f71c22 0x24e448686a9067a) (w 0x1f3c3a68259048e 0x19743ec874312e6 0x91e334886f0b22 0x269a108c21103c1))))) (q (q (q (w 0x724492447f81a6 0x9ec55985e3054a 0xf8a334c4730896 0x3345d28d3b0386) (w 0x14ac55f89a704ea 0x220c43d86570742 0x19a444488871006 0x269e23d84730d52)) (q (w 0x228c6e58c2b1139 0x15cc2be8585134e 0x1f944d989af0cba 0x19844ca84730fbe) (w 0x91c18282ff05ee 0x9c6138865c934f 0x2254559c0531b91 0x19a623d86691072))) (q (q (w 0x20dc44182e71b99 0x1614334888710e6 0x269c23982710afa 0x272417b82ff060a) (w 0x25cc49f4271848e 0x94c55b8cee8cd3 0x9c613889a785ba 0x32ba55bc6590549)) (w 0x146a657cb9b0a42 0x23226e6c149083e 0xc14452888b0bc6 0x2f1c2f705fe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(2,76473118411316372855619747),(3,128657491853445),(4,139653010686070),(6,128657491853459),(7,128657491853475),(8,1008895386771816544),(12,10920940892388331929605),(16,15384967403577018654725),(20,1026932878649893005),(24,170428463505415),(27,138549807030333),(30,138552827412577),(32,1053962173800874068),(33,1188989885118226436),(37,1031434827398979717),(40,8560194570494699421841),(42,900812294115631236),(48,9334975842585475784849),(54,1582216129874555527191914881294342),(57,76473192013618142252343450),(61,9371954901325374808182),(62,175926223003703),(63,95668115996806),(68,29017097570010325697396745),(69,1657384043479703561),(72,237708971168539468246924099590),(77,135252212596886),(85,93696104699460626340290579),(87,127242468005662085500534803),(89,963870387829194903),(90,1139510772624703516),(94,1053962173263609884),(99,1252047977422446610),(106,7748456767557026947219),(108,76472638611309125105328268),(109,963870386419851410),(110,15369470085),(120,234973840395912376422046390803157348393671558875545618),(121,124826092412243085021896723),(126,117110539018387),(127,120409141239955),(128,860289793879400594),(131,57733144700127760042049676),(134,3166831055063687135480225824754870399061327878),(136,257511175429753319072771342344),(144,14647093138680357363716),(147,792376530320781445275872280607),(153,1787976333079535634),(158,117659959255191),(167,123616244075262640916799494),(170,124826092412243085223149587),(172,95668317429894),(173,9445602263283052814470),(180,10883930309550351187974),(189,15237474508083852247075),(193,5755676919062046441500),(201,10920940896237092413475),(202,13134568226422339739683),(221,10847144907794660253730),(222,10847144912193109418018),(231,819750800968704162),(232,1035923583082487970),(233,1035927981531652258),(261,7951615726585443342104535396384814),(264,89464532510098527183249416),(269,1859748),(271,10920972448372451778596),(287,71939609518613187676946601),(290,1657385142992019503),(291,9297915687713920163905),(292,1441187618913443887),(309,1139545960823275707),(312,9297731039029686345793),(329,1711436584052170812),(330,1114145),(334,38387379737915390433820708),(337,104465886920854),(341,74357461171357093333377158),(342,5071211536932491250450796930990230),(347,1711436583045398557),(349,9298212976966775767068),(351,8154280603887161753628),(352,855787295844155546),(355,1022576860198392391532963881001),(370,124826276879687122061672510),(381,11806208974139200757801),(387,869299194305052829),(388,636378257737113098487508312198),(389,11437512782895236112425),(394,118479416146543790589607942),(397,869299743993495686),(404,14295687337),(411,195721056526377),(437,15238145581817094758450),(439,887298196832829572),(440,109412279795844),(441,950348591616016516),(442,1022406185653944452),(446,1053962173263855674),(449,11953868503918762827780),(456,1053968221517553861),(458,954875284611965060),(459,1026932878649892996),(460,70126110207819738898301060),(463,179226167279687),(465,14362935495),(466,15436677319),(467,15436792007),(474,436890949927436297),(480,1333122667058085924),(482,13134568224772870971428),(489,14942340130748496445506),(490,9076816020391130185906),(491,923326993851793540),(494,5152358511344900926109019029422268),(495,37783433363964287234211900),(496,986377388634980484),(497,1058434982672908420),(499,128657491853447),(505,12617851013),(508,126941195970631135958433804),(511,1153060606855192764),(516,6936696433977169412228),(518,74357461333482831091122322),(523,1108003719927554207),(524,77078355922231999834751110),(525,619026846056096037842839535750),(526,123706736386182),(534,12396644407632368042000),(537,114912656949392),(540,2194621922103783093433431190290740097091464054401415561220),(541,4237311743859676034839742205316217551051800582),(547,1126035161941237907),(548,981902380739747986),(550,67707742064249569673551968),(558,14794640053176776130566),(564,122060220711062),(565,10920936398135492943908),(567,13577299091387066753033),(568,1153060606989271211),(575,7748452466112024125848207685009526),(579,12986944727088527310875),(583,9445881518899032973502),(588,963886882651070610),(593,14020088513048997437500),(594,1711436583984922653),(595,14020088505352818630716),(601,2150173130585465956269840052797468),(604,869298094390616118),(623,117111411589289),(625,12913153249393756520478),(632,1008928926708973726),(633,1144037465621479582),(634,1144036915530088606),(636,14131165342639391219772),(637,115154870340786686197014625),(638,8523427210626449350820),(660,9076622340864248823952),(666,9224480051569819533475),(667,1053968771944571042),(682,8707908163812835532969),(684,2760969),(693,1071984270166769830),(695,120960574849203),(700,13134568225872584286281),(736,7971868418978875625020946746196004),(737,208915598762044),(740,1062975419295498403),(750,16913375460),(753,9297731038477715775551),(760,609136625549358428175966994597),(761,13503584176538450182190),(765,131407344877742),(766,139654017663150),(780,4686036000205347209264),(785,15532708014095745040434),(817,16980041885),(820,238048629997628),(821,584377824689863854081204355237),(833,74355948493304303560294534),(856,1720444884026638398),(857,139650594578558),(863,14429610120),(870,1153061708313116862),(871,118209782218888),(881,14351864145614343290884),(882,14352044320389790793794),(883,14499438098204019703812),(884,1825580282690812405835944039596036),(885,14647012050793696116740),(886,14794766178158820032578),(887,3318039),(888,14610172612439680614406),(889,15089787958356128956422),(890,129661279064764051601522700),(891,139105066270805),(892,3481897),(893,3547421),(894,124825944698659113875685407),(897,3252489),(898,3350793),(899,1040457422299799686),(900,3350797),(901,15385134061506068627506),(902,14462598659850004201478),(903,3481959),(904,4353900011494989701149),(905,886458763938104537794700689430),(906,3481969),(907,10219793473103403728900),(908,1697925783357997097),(909,1008916274740985897),(910,819748051988135990),(911,14765744341),(912,3350807),(913,8744815141316982169778),(914,1076460377775333538),(915,3416349),(916,77378373745318368484974736),(917,237708063293524588113074192390),(920,3416379),(922,3252519),(924,3350823),(925,2548009),(927,3449129),(928,14429905032),(929,3547433),(930,3416365),(932,3481901),(933,3547437),(934,3383607),(936,3449143),(938,3547447),(939,3383611),(940,3219781),(942,3547451),(943,89070240825423),(949,21542912104),(950,14499618272979467206722),(951,3252551),(952,3252549),(953,3318085),(954,11806208974139200823344),(956,1076457628526428294),(957,900808995714924616),(958,14610298737421724516418),(959,115457101795695841518247991),(960,756693807639068712),(961,15053020595190753755202),(962,1144003375592931454),(963,1026909785281298532),(967,3383639),(968,1441187619047694377),(972,729668911339962396),(974,3514721),(975,1035916984536039526),(977,3088741),(978,3449189),(979,3121509),(981,292187098716354298092433571910),(982,1616862092127092795),(983,963859390498111574),(986,1148524020670529670),(992,864780198695960640),(993,819744202422255670),(995,572013784303271977),(996,1134996176338190460),(997,128107467563177),(998,954852191243370580),(1001,3088753),(1002,3800322045599231057952),(1005,9224218816401005355167),(1006,8117526748223073468548),(1008,3416445),(1009,130307833233549),(1014,4685909891719199416349),(1015,4612235516962535170108),(1021,16846069956),(1023,980563363679057017564230549533),(1027,837758600931737658),(1030,4203863353638538796680184242219358723833561094),(1032,1112493574183149722),(1033,1148522920890466438),(1034,9408708775686597656730),(1035,1148522920622030982),(1037,9408708775686597656746),(1039,1148521271623344298),(1041,1031441426146623622),(1043,130306423800013),(1049,1144040212051148926),(1055,1148520721598988442),(1058,609136625549371930727639335046),(1070,9224480051571094864050),(1073,869299743725060230),(1084,8191322758109069492358),(1087,8523265057399155851398),(1097,959364587500781715),(1100,77378373745326065670398086),(1109,27649818728),(1112,77380661164111953040482438),(1121,9335178527111715979421),(1122,869292046204256390),(1123,9445602263832204599433),(1124,138552827412565),(1126,1148547663124029610),(1128,206714964467753),(1130,517249968732870609721648218422389837643782),(1132,554626153516774707917492453380),(1134,1026943871617933408),(1136,1148547113166889158),(1138,1396185707433091110),(1140,14294949957),(1149,819750800968704165),(1151,76473192162263870943240276),(1153,9372085521654668328988),(1155,9335047913369357680668),(1157,49851120914809299493349127284106493964),(1159,9408978994413086105734),(1161,1891580570959126588),(1183,175926223028284),(1184,125356540239926),(1185,15436906601),(1186,16980336853),(1187,1031445275242807497),(1188,1031447474735857874),(1189,126456051867702),(1190,15034138836),(1191,15034138824),(1192,117661166739542),(1193,13208337187768711438383),(1194,886458763938104537795170590761),(1195,6420237143906712600708),(1196,25233784887),(1197,37783433354932895166529548),(1198,9408947487359112798391),(1199,25569443944),(1200,4612235522460361752636),(1201,1711436585125773371),(1202,1135036313546424476),(1203,1153060609606910145),(1204,9445872513899808170197),(1205,2150158270771006118228631549427716),(1206,864796144299327633),(1207,139652339056725),(1208,16980598910),(1209,3547457),(1210,37783433323421443348201508),(1211,3456776133506369915429661558438447164485140484),(1212,3088705),(1213,959382182774063273),(1214,125355601207443),(1215,16980074660),(1216,1053962173263970376),(1217,97318457376927),(1218,3383655),(1219,125908847075529),(1220,3121473),(1221,619035913036677177452637946002),(1222,63144820948320800601846590331884625970),(1223,4353886500696107647008),(1224,102816283918493),(1225,120960574890117),(1226,14020088513048594620445),(1227,14765695123),(1228,3121467),(1229,1108007568553976006),(1230,1540243),(1231,886400735498763035597200613417),(1232,572013781484757033),(1233,9335178530960543547549),(1234,1108007568553975958),(1235,69827377504318),(1236,1148553157460549782),(1237,3088743),(1238,9076870067985375895718),(1239,3449209),(1240,2072763),(1241,3383679),(1242,38387453542906633067823166),(1243,3121521),(1244,1108003720128938134),(1245,2892097),(1246,37782916774043986845630496),(1247,139103322169557),(1248,1148557009039663292),(1249,117109935120530),(1250,123709354033309),(1251,11843341154166113714198),(1252,123153826103361),(1253,1135036313747824796),(1254,2150158270771006118235229424582662),(1255,115457101795695840444506167),(1256,9224480048271284650147),(1257,2023612),(1258,1004422574141300882),(1259,9445881521099197104343),(1260,125907571646630),(1261,756693254527254568),(1262,1157564200911634496),(1263,25233899623),(1264,25233776741),(1265,12953542820),(1266,1139540462862303396),(1267,1148539965200285846),(1268,1914090321751965744),(1269,1044961021927170212),(1270,15369470115),(1271,138550947848221),(1272,70126147164364328548991108),(1273,103366039773347),(1274,3416421),(1275,13614183572338788548644),(1276,9408979025750845300893),(1277,8523265057398015049862),(1278,9445881522747860590797),(1279,9445881522747860492493),(1280,74357461333478982599090322),(1281,869295345141883030),(1282,102265050898493),(1283,70125113858429536483459204),(1284,9445881521099196866743),(1285,1603338098971279396),(1286,8560320698775009566884),(1287,37782916828102027123327024),(1288,1657380194719703105),(1289,7010609527556194648214),(1290,1711436584052031547),(1291,4353900011494855540768),(1292,531481387657101348),(1293,14295793811),(1294,25234210844),(1295,1711436586065633340),(1296,1711437685778587708),(1297,1040449725517078678),(1298,1603338648861581353),(1299,96716463916148333144834080),(1300,23958831208),(1301,1153061709319864540),(1302,8523427186985137225864),(1303,1153060609606656197),(1304,1062977070912282820),(1305,1148536116775272598),(1306,8560320675132556468360),(1307,1053968771273293926),(1308,8634058123378244501636),(1309,1107991623756079254),(1310,1053965472738410592),(1311,1715941283929243707),(1312,38388006945223344514359351),(1313,1053962173935091798),(1314,16980123826),(1315,16846127317),(1316,15235514581),(1317,1711436584656273473),(1318,118209782374532),(1319,68723839295543),(1320,9371770237246837391486),(1321,138001259675772),(1322,14765711573),(1323,139102651064477),(1324,9371810715761507786807),(1325,9408979025751650787518),(1326,9224480046622352752787),(1327,1148524020133937302),(1328,15369388201),(1329,129757943210147),(1330,1135009369000779837),(1331,94905178138069340432818202),(1332,562187348620351752458918858312450883149879),(1333,25233383465),(1334,8707908163813708046537),(1335,1711436584052031539),(1336,107602810417660974915190820),(1337,1396185707433091094),(1338,1076487866035806344),(1339,88521222914112),(1340,1720444882952634419),(1341,94905362591999278646181930),(1342,1441187619047350281),(1343,8560329699926144762006),(1344,1711437685778645052),(1345,631423777755086811763161129138),(1346,1657384043480219689),(1347,13577290084191100600337),(1348,1603340847884836900),(1349,8301976196004015489158),(1350,25233973352),(1351,109961632456732),(1352,1044952225028817029),(1353,1153060609606779073),(1354,8560320698775009304709),(1355,1062976521021759651),(1356,140204713017537),(1357,11806488200064943972400),(1358,1441240395807178812),(1359,210015244378174),(1360,139102919499972),(1361,1004400035360940166),(1362,8560320698772056490117),(1363,1153027620230996113),(1364,11806479210458210877469),(1365,38388006945228844958187568),(1366,89464311135655545251635236),(1367,940942028867007175288410308644),(1368,126458199326805),(1369,123708548391069),(1370,1396215947962236935),(1371,1040435979809603750),(1372,1144032516946600055),(1373,1053963823134769180),(1374,11437445230550093021225),(1375,1040457422434017446),(1376,118209782366374),(1377,14429905056),(1378,386269332112014665571836854288),(1379,8560320698774203957381),(1380,119859250946199),(1381,108205022599511867673821254),(1382,1107989974220087459),(1383,1040449725517078711),(1384,12961311744026692613809543955792052228),(1385,1612358492500041798),(1386,869298092913451057),(1387,37783433354957086570020912),(1388,69823915659915026832359586),(1389,8707903660214080315556),(1390,619044377104023640624369950889),(1391,17047535735),(1392,1107986125592977447),(1393,1603338648727339044),(1394,105565734117440),(1395,10921193124754260041764),(1396,120960574627974),(1397,138003139313847),(1398,8560329699926145007785),(1399,32644797613767974040444964),(1400,17047142519),(1401,257522660409556646080314417160),(1402,1441187618846335024),(1403,125906699305129),(1404,28455125096),(1405,1040435979809603753),(1406,118209446625427),(1407,61146678563863869729240144123164606480),(1408,314474552895314696800511164452),(1409,1130507972357013670),(1410,12953354397),(1411,14295793828),(1412,9224480037823776596131),(1413,1711436585125814331),(1414,49186790657690541945617043362850930692),(1415,7010587004609315913865),(1416,959382182841344137),(1417,1711436584656052283),(1418,139102516822173),(1419,1139548159443697773),(1420,14020097521897922068509),(1421,1711436584387567645),(1422,633902377437140868958155702406),(1423,9408965504506401276067),(1424,1697917539638181936),(1425,1044945626281091238),(1426,14093884498194169839678),(1427,16040419490),(1428,531460494318706717),(1429,15302459497),(1430,25233899561),(1431,9408884439714182324393),(1432,13577290084191100805168),(1433,9445746397714729664657),(1434,9335106466769972928608),(1435,77380661402821425928528041),(1436,9408947492308190380210),(1437,1148542164492017842),(1438,1144019870683160640),(1439,1108007019066613958),(1440,15436791927),(1441,14094388937636923261046),(1442,15436677225),(1443,100616052564104),(1444,135254830145683),(1445,7971754542700766831703168538165252),(1446,9298154428528259072029),(1447,14362787959),(1448,8781695141207789461705),(1449,1040453574143320214),(1450,11437733491713040113714),(1451,1711437685778513980),(1452,123709488152735),(1453,9445881518899972595902),(1454,1144019321196298385),(1455,15034024021),(1456,8781690636508180562086),(1457,1603340847750594596),(1458,3854123346672438561614850438693010),(1459,572025879401398364),(1460,109964048375872),(1461,13490266272),(1462,25233973289),(1463,122060220711095),(1464,1139539913710534820),(1465,3137913),(1466,8302034753246343725201),(1467,8449410519962276364451),(1468,13909331477518141128740),(1469,1148553160010948755),(1470,25233760311),(1471,8781695141208057897161),(1472,9445881507354093740192),(1473,28253659191),(1474,886400735498763035597401940009),(1475,1612358492500041766),(1476,262472608100405034160608231430),(1477,116560850395220),(1478,4259615215969683404606217514387188813565919238),(1479,38387896057571878250078249),(1480,1135005522187026556),(1481,1053962173263904832),(1482,1333122667058069512),(1483,90673421238055629412868113),(1484,108203214751036998446268454),(1485,1720444884832018494),(1486,4103509997918718048664726944687801635594027014),(1487,4685936901222000189488),(1488,131407344877745),(1489,76775312972733532064891048),(1490,76775866397583089350754502),(1491,12617965732),(1492,1720444883556614203),(1493,1044961022799585413),(1494,14093884482798926413883),(1495,74357424268861746055495830),(1496,4686004476656820346918),(1497,1053962173263822902),(1498,131407546204334),(1499,13134568226422340206633),(1500,14093884482798926438459),(1501,324047161981408834963733096024566796890998408252637190),(1502,1153060609606779037),(1503,1139539913710731452),(1504,314473646569911892749278756912),(1505,97025373867120370291056681),(1506,1062976521022054601),(1507,14093884494341919203351),(1508,1720444884832018526),(1509,1008896487357186144),(1510,1720444883556638779),(1511,1053962173263708200),(1512,125905155538984),(1513,1112518866104737967),(1514,1720444884563222575),(1515,1720444884832141391),(1516,14093884496544901898271),(1517,10921269685947455553572),(1518,1657385143260479529),(1519,1333122667058085896),(1520,10920940921525859852326),(1521,1657385142992019521),(1522,1603340298196131881),(1523,75566940325728392431321220),(1524,202317119479856),(1525,1148518522240229545),(1526,1540279),(1527,139100905013276),(1528,141295767789633),(1529,15237830327094399754299),(1530,1441221704109482025),(1531,572013781887442985),(1532,4686004476657223032873),(1533,11806353092076257107997),(1534,25233784931),(1535,9408947492308324499622),(1536,572014331643256873),(1537,9371810785588482916497),(1538,1135035763589218428),(1539,140200686051494),(1540,74357719596934553090203814),(1541,1697892797807820848),(1542,564532698138107373520033136656),(1543,9408979023553500029150),(1544,1062976521022021796),(1545,202317388120143),(1546,100067571695670),(1547,11342626949),(1548,25502392379),(1549,229256563998779),(1550,11437445230550361497641),(1551,25301065787),(1552,1071984270166646947),(1553,208915598770235),(1554,77380661402825826055708865),(1555,6088155213235491242012),(1556,1711436583582261277),(1557,8523364138240560668730),(1558,8523404677778193956936),(1559,4612235514761900949545),(1560,12953469085),(1561,13134644787616005505065),(1562,37783433363966486458794044),(1563,37783433336941040001056809),(1564,1914089222240337968),(1565,37783433363966486458630192),(1566,38388006954238243303292976),(1567,77380661420849021597499567),(1568,314473646569911892749279019088),(1569,1130538761300140230),(1570,869298644414054428),(1571,9408947486809692741830),(1572,1148541614467752134),(1573,14499438109751106387972),(1574,3800484172986323378212),(1575,56631627276329),(1576,118211795796151),(1577,1026937827123331237),(1578,945879886451055143739527192614),(1579,2941239),(1580,15704875175),(1581,9224227824150619857043),(1582,563017027993190432),(1583,1661864000654540832),(1584,3568263527607189239452275158109090302256349190),(1585,14056968488198980911154),(1586,1135009372893569078),(1587,125908376912006),(1588,626473226191728028211454902437),(1589,15369470121),(1590,14765695155),(1591,63474998036789785775437818688744964119),(1592,1333091880732508196),(1593,9335119980317432561722),(1594,837762450497617978),(1595,255035295425001064963810598944),(1596,9445602263832808652945),(1597,38388006945207401595723824),(1598,126456052047991),(1599,13577299087540454031401),(1600,292187098568775839153142677552),(1601,12617924645),(1602,117112082866309),(1603,851272692442398748),(1604,117112082448517),(1605,9224480051571229081778),(1606,7261870228034970567592403802710057),(1607,89466414285183267916554278),(1608,1441220604597878832),(1609,7221052862712165347956814435360866),(1610,1333122667527872519),(1611,1878070871991353404),(1612,1031445275377049801),(1613,37783433323418694569132080),(1614,571997215223566944517259526313),(1615,92919471194257),(1616,1711436585126092892),(1617,13134635782615975370820),(1618,8032775075259351722838073734086716),(1619,94905178124557991190700058),(1620,12953297046),(1621,38387896264764402700894256),(1622,5172633493308538213648956292317342),(1623,314473646200949986928343154750),(1624,12013568058),(1625,4686036001307274739748),(1626,1026922978011357242),(1627,113945612425733335698423846),(1628,25233776681),(1629,1040449725718405303),(1630,13490167953),(1631,15369314365),(1632,13909399033711776538660),(1633,1302664),(1634,1891571224103485488),(1635,1031424381300129846),(1636,572025879401398332),(1637,1044928033423917201),(1638,110512596828297),(1639,127005875265686),(1640,65139919988403118505392991128179048454),(1641,1603372185442639973),(1642,9445602263834016800944),(1643,9408947490106079854736),(1644,12953510045),(1645,116561118134321),(1646,117660629778481),(1647,1711437685778587713),(1648,139100973129882),(1649,12550815901),(1650,38388006954236044078710832),(1651,1058469072567173276),(1652,12617851043),(1653,1144007225158811774),(1654,8560320671284265549957),(1655,208915733127233),(1656,9076838516396282683542),(1657,619044377030187124733630783666),(1658,4612235514213554421796),(1659,1458213),(1660,1441187619047546909),(1661,8560154036998541459620),(1662,1343635),(1663,135252212596871),(1664,1026937827123331204),(1665,527425929953274229507226353724),(1666,1711489362825150524),(1667,950352441181880454),(1668,117112149713030),(1669,619044376919506660841263349906),(1670,9408947463717465170064),(1671,9445881518900173562039),(1672,138551887888469),(1673,4686036001857164771376),(1674,138554506059980),(1675,122060220711091),(1676,138553766813796),(1677,1711436586065633372),(1678,9445872513899741094076),(1679,9408970009756571443397),(1680,1107991623756079270),(1681,1040457421293019305),(1682,1112518865903722660),(1683,1657385143259897873),(1684,905319193150292102),(1685,114912388489360),(1686,7896026206651404140680),(1687,5071189253408354293524805956468892),(1688,4686036001307274739760),(1689,125908377288905),(1690,900812295256481924),(1691,963870385950048392),(1692,13208400242012188368963),(1693,11946762373),(1694,1144036915731415198),(1695,10920936398134553395236),(1696,126455314186407),(1697,8080529691580627828893),(1698,37783433323407697774977036),(1699,1031445275242553477),(1700,8634107672321068671133),(1701,109964048474176),(1702,1035953819450753126),(1703,1896074823529209892),(1704,626466878999124637136822124598),(1705,1540283),(1706,8117486230120816656516),(1707,1053967671761666148),(1708,1711436585864364092),(1709,1153060609606656188),(1710,13134644787616005259300),(1711,126459139391593),(1712,123157920161888),(1713,463926292661215268),(1714,1396170314471628838),(1715,1026937274548166740),(1716,2743314286153865868487395965566553130943168658),(1717,92919269867665),(1718,69218936223259250874663046),(1719,531484136570658852),(1720,1441187619047448593),(1721,968369588738982022),(1722,8412674679794329755785),(1723,110511657238673),(1724,106114550341766),(1725,125908377288837),(1726,140204578537635),(1727,11437445230550092947478),(1728,1441256888481579056),(1729,69827377463337),(1730,1697892797807665181),(1731,1532061),(1732,9297920212206147895420),(1733,11806353092076055748637),(1734,118210252169394),(1735,1035946126090887337),(1736,1107986125593821331),(1737,9335160516013486391474),(1738,1499300),(1739,24764137576),(1740,37783433336941040001097769),(1741,819750801170038951),(1742,125906699198504),(1743,139103590375464),(1744,1787968635558502404),(1745,1441187619047702569),(1746,1441220604597878825),(1747,14430150852),(1748,125908511531209),(1749,74357461324476731347845254),(1750,1950094376940568624),(1751,900812295524974729),(1752,1013420429359300742),(1753,126456118952021),(1754,119686534126683053747314694),(1755,9224444023324234522794),(1756,1228935),(1757,11342708881),(1758,126458065109089),(1759,1441255788969967657),(1760,118208238706824),(1761,1499197),(1762,1441187618913329184),(1763,517282369375152203173858713549940847779846),(1764,15100780680),(1765,837769594772398143),(1766,1153045214563803169),(1767,1603340847951945795),(1768,8338730053320861573163),(1769,16980074679),(1770,1031441426146705577),(1771,1031447471044313184),(1772,10847144907794861588519),(1773,963863240063991894),(1774,954856040809250900),(1775,954860988880011348),(1776,864784048261840960),(1777,6490608781232529167146916451155974),(1778,1008899236337696864),(1779,195719982784548),(1780,1441187617638187037),(1781,1441205211434917917),(1782,14429905074),(1783,12282126472),(1784,117661972045908),(1785,427443504456250335922409810196876501516327),(1786,1761463),(1787,117659019255848),(1788,4685936901222000189481),(1789,117660629868608),(1790,237713202408908119448901255174),(1791,116561118240832),(1792,1458237),(1793,207266465685564),(1794,105565397983296),(1795,29017208385604196312883204),(1796,9371986446863731171368),(1797,116561655111764),(1798,626473225859542490555991851140),(1799,116560447152182),(1801,63476924917700150610175988407841833015),(1802,1540133),(1804,6004246906456364983595830488465417),(1805,11437553339481406758953),(1806,4353900011493580341277),(1808,93699942342874822175342647),(1811,122060220711071),(1813,109963377385526),(1815,206716105695273),(1816,109962437861416),(1819,138551887888481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482633,get4 s2482633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2322708c6690fb1 0x1dbc6da4e179bea 0x25cc1cf83430492 0x19743e787d905ca) (w 0x71c2b542e58afa 0x2d64218807f14ea 0x24e42cd83a10792 0x14c6e4885105ca)) (q (w 0x11cc23d892711ea 0x20b44e48e171116 0x178e2f1882f121a 0x214423d8ab311e9) (w 0x9c44e485e305b6 0x2d645454247848e 0x2afc1d083c9038e 0x5441a4427180a6))) (q (q (w 0x84a417c25d0bc7 0x91a109c28d0322 0x11cc44e4a8b9ba6 0xbfc17b82731b1a) (w 0xfbc2164b599516 0x77a6e4c6090c1e 0x1ff412c8e178b22 0x228a70fc02f0066)) (q (w 0x11cc2be889d1856 0x9c443d4c2b8cba 0x163c4a0894b1106 0x272432e84730ae6) (w 0x26c443942719006 0xbfc1238b591007 0x1c8c3f14941860a 0x19dc3528d51024a)))) (q (q (q (w 0xbac6a181670996 0x19723f1c275106e 0x1dac1a0494b9c22 0x30561398c1496b3) (w 0xa2119c2331b35 0xbb44e94029880a 0x35461778ce8880b 0x2d6a5ffc65117fd)) (q (w 0x19544d44b5b8ca2 0x27f636989fc9353 0x327a59ac4c31669 0x194c5bd4c9f82de) (w 0x12e617684b896f7 0x13f24aec65512b9 0xbac06c44fd8a56 0x2cce0b88b3281b3))) (q (q (w 0x35ba06ac27f01a9 0x196466b4d6f8c7e 0xaae32c82aa99af 0x21122bdc57b1709) (w 0x196456e48458b32 0x1b6041806c95bb 0x2e3a048c40f0121 0x19245d84b858626)) (q (w 0xa762ba829c971f 0xb1a313c6271b55 0xf946b442c78c8e 0x25de32789768c8f) (w 0x10ea5c6ca9f1719 0x185c21c443b85ba 0x185e33889f88873 0x34324fcc59b15d9))))) (q (q (q (q (w 0x19342bd4aed8caa 0x211632c88448af7 0x353a036c02f00d9 0x93c3e34bb18b8e) (w 0x1136139844c8f8f 0x191a326c64d1919 0x90c21d46478a62 0x10de21b84388877)) (q (w 0xd0c1a0808f1bf9 0x32360848a048873 0x217c436847f10d5 0x15f42c288670cda) (w 0x11cc615847b0b22 0x1d944d989af0cba 0x250412983410ec2 0x24fa23fca8b191a))) (q (q (w 0x2a2c6468c2b9282 0x248c0e489d89a1b 0x163c6fa8db311da 0x2a34239857d0b0a) (w 0x11fc6868765135e 0x30ac3318a0488ff 0x2872545ca8b048e 0x1d944d782470cc6)) (q (w 0x30aa23fc47f1516 0x9c442a4a8b85b6 0x17bc0d98c5484e3 0x9c262ac9b30e9a) (w 0x9c632e859108fe 0x34364368af71285 0x21ac4918c9d11e1 0x327457b8e08993b)))) (q (q (q (w 0xba423d844b1a1a 0x16142be859104ea 0x34360e18d6c993b 0x26bc2398c9d0cb9) (w 0xcf45458c9d8eca 0x2a2e12389c90d52 0x21cc3ec82d10cd1 0x2a2c23f894104e2)) (q (w 0x16446c28a8c9a9f 0x37cc4724d699282 0x34326b6c2690cda 0x276470989f90076) (w 0x227445088951146 0x2b4063403b90ae 0x2f1c39b86ef0566 0x19b45398bd51ada))) (q (q (w 0xb9401d86ef84d2 0x2a7c2398b7d08f6 0x1d5c4d989af0062 0x30ac3b087650e9a) (w 0x2a2c6a78d6905b6 0x300c70642e59282 0xa3408f802701ea 0xbac33b8275024a)) (q (w 0x20dc0b384cb0fc6 0x11fc4e486a9067a 0x18423f1c24705ca 0x84604880890422) (w 0x4a45ec861d0531 0xd041a382111517 0x1d0c38a8031153e 0x1d344d98c5512e6)))))) (q (q (q (q (q (w 0x2a343e787d90fae 0x25043f180318b22 0x96417289c909ee 0x16fc0c889e48423) (w 0x244044861103c2 0x2f541a3812d059a 0x1d0c38a86af101a 0x1f5c33689b312e6)) (q (w 0x132c2c887cf0fb2 0x200443e827110e6 0x13dc4a08247106e 0x964172847f1392) (w 0x250412c80310422 0xc617289c909ee 0x34ec4ce8ce90f31 0x94c1a082cd04ea))) (q (q (w 0x25041728031106a 0x8461758d52825b 0xcf464e8247025a 0x4b612389c90d52) (w 0xa3a172c07d1071 0x215c4ce847f98ea 0x94c1a082cd059e 0x1f8e09680311282)) (q (w 0x15f401d82cf0ddd 0x19741388b7d08f6 0x1d5c4d989af08e6 0x1f8c3b087650e9a) (w 0x18f44a08031025a 0xee31e82468063 0x4b6003800f17cd 0xd22138c0b70931)))) (q (q (q (w 0x63429b449985b6 0x196467845bb8b76 0x22443368bf28ddf 0x203606989268fc7) (w 0x362239cc7390f71 0xbdc67c47b9834a 0x279657081d89283 0x3c2570c1ab0515)) (q (w 0x92c30c40f187ee 0x14c0238d008c33 0x113e1c8844e978f 0x115a5eac02b06dd) (w 0x174c5804bf38726 0x300e12581109603 0x1d343368c6f14e5 0x11046804c2b9366))) (q (q (w 0x29a63248a6898df 0xe4263ac09f0865 0x66c6014c9d8d02 0x33c633f885c9807) (w 0x17162eb85c50f05 0x9d44c8449f893e 0x19cc33a844e8f07 0x16cc164444f8c5e)) (q (w 0x343626e8e209323 0x3ac2708a79194d 0x15d465744e18cda 0x32be2f58be294f3) (w 0x353e2ce81a713d5 0x35a633b82e90d49 0x3632657c575195d 0x361644e8d6d84e6))))) (q (q (q (q (w 0x24626c4c03b1239 0x2bec48d4247848e 0x25826b3c5771ace 0x9d46b38d9b8ba6) (w 0x18f401d889b1102 0x198418282ff05ee 0x91c6c482dd1b12 0x18f44e442478c7a)) (q (w 0x226c6e988809393 0xbfc18282470062 0x6cc5458088848f 0x92c0ec834703c2) (w 0x2a7c2c6863d0336 0x20e4613897e9517 0x359c108847e9acf 0x1842108c99d19d2))) (q (q (w 0x161462e82531b9a 0x1984354833d0dba 0x13743f387150ba6 0x28843ef89b3164a) (w 0x1f3223fc91d0c7a 0x16144a54c5d8196 0xb6c48c894b8c7a 0x24726b3c031048e)) (q (w 0xc448c82470c32 0x2a2c33188808c33 0x211c12389c909ee 0x1f3c4d9874d1ace) (w 0x19743ec874312e6 0xc448c863d0b1a 0x11fc4e446198c32 0xb740188919048e)))) (q (q (q (w 0x2e2a123c031123a 0x2194123847f85e6 0xc46b388470c32 0x1866335854e848f) (w 0x9d457b82dd10dd 0xb4c42b466b859a 0x19ae3358cbf10de 0x2642532c2dd14c9)) (q (w 0x6fc0c749918cfe 0x9bc0fc8a7a837f 0x2f5c330890c84df 0x128e33284a29517) (w 0x26f2149c4ab0525 0x16e462c44ab8b9e 0x1c26384878c97af 0x359e467881d1399))) (q (q (w 0x27526c4c1ab0519 0x1b8436549d5892e 0x37362e786089b57 0x13c26b3c8fd1acd) (w 0x24ba6f9c141092e 0x2f826fec8510992 0x340964be18b12 0x6240058d0a825b)) (q (w 0x4b61f3812c8313 0x8de2dc82370bf5 0x356c35085ad0259 0x1b24351848f1a17) (w 0x382617c888a891f 0x2f8a706c5370c71 0xbe44424e118f7e 0x15f42ae4e13913e))))))) (q (q (q (q (q (q (w 0x28bc2ed8a308abb 0x1b7e27b86de9463 0xa92710c27319fd 0x15fc5124e238656) (w 0x389609c8334944b 0x303c714c23d0669 0x296c2738b810272 0x171c4de4a5b8ca6)) (q (w 0x38b624a84f4981f 0x48e0918095023d 0x94c5f18d190c11 0x1f843b0898c9a33) (w 0xb743a7874d0e62 0xfb4259498d8cce 0x12ce20385e087db 0xbe458d89891551))) (q (q (w 0x114c6a484509313 0x352631f89de9553 0x38ce18082431921 0x2e3271ac5cb1add) (w 0xa925c6c4210852 0x16042af4e3984e6 0x221cec641073a 0xa922c0c1711af2)) (q (w 0x1f420c0c17d0302 0x19743e787d91776 0x29a5ddc2d30cce 0x5f40d681e303ca) (w 0xa9c1548cff102e 0x1954139811d1592 0x4763d38540814f 0x13c424a83e51c19)))) (q (q (q (w 0x388408b8ae883c7 0x322a706c65517da 0x29c44364c8b8cf2 0x1d406a836e94e3) (w 0x3566be8b0880eb 0x1b84584c5b50d8d 0x27d43e889e09c43 0x78c7104a0b9416)) (q (w 0x224c33c80d70c72 0x33fc03a836f001a 0x336413980d50056 0x12f426284d10caa) (w 0x114c5f68115099e 0x1a3c3338cb480eb 0x1d414540d58d16 0xdbc3fd407584e6))) (q (q (w 0x4b400383e7001e 0x133c03a8c8b001a 0x1d61398655097a 0x2aa206bc2731a75) (w 0x195413980751672 0x205c65e894e80eb 0x45632a8cff0302 0x2f9c3fdc02301d1)) (q (w 0xa2c32a8cff022a 0x10f45f68117098a 0x9cc03a862f0882 0x22f416b888e80eb) (w 0x33044b0411594ca 0x2aa60d1837294cb 0x115459c8d1f0c71 0x33062018456996b))))) (q (q (q (q (w 0x6b40c0833102b1 0xf641fd80a71c1a 0x33fc03a8029072e 0xac14482e70caa) (w 0x205a053c2730516 0x33fc1458181197a 0x6b268fc65504e6 0x1d40538d1f15d2)) (q (w 0xa2c015865519fe 0x110465a40a784e6 0x29c0d1854317aa 0x9cc67f828b00ea) (w 0x6ac55440a78caa 0x1d405384568a87 0x29e2e98aae80eb 0x17c2554c2f91839))) (q (q (w 0x66c42c4ae98ca2 0xe46dc4c1d9172 0x32d669b80e48073 0x22f444785d312c5) (w 0x190c4b049639172 0x2f861278be09a3f 0x197269bcd590cb9 0x16243d289af066e)) (q (w 0x36e64ee86a2866f 0x28a2706c6770d45 0x177a514caaf1ab2 0xb121ecc3d907ca) (w 0x14b41038203046a 0x88c3564aaf8c5a 0x1972111c30f0562 0x8d4100430f8b0a)))) (q (q (q (w 0x2d6c0bf8201856a 0x16146ae42b5919a 0x29861398a609c43 0x235224cc1530931) (w 0x12941a083430296 0x18442f680909c77 0x4bc3574e3d8c12 0x3742097c3110566)) (q (w 0x1d5414b82b1035e 0x388a188c2690eba 0x9ec55b4dd18caa 0xd043008a80956f) (w 0x26cc4b987e10d5a 0x18f43e787d90fa2 0x26bc5b646018cc2 0xb0c11b86c89c47))) (q (q (w 0x1dc43c54e3f8cfa 0x390e170868e9c83 0x5c402a4e458b9e 0xa2c07180e50356) (w 0x2cf659e80089c8f 0x32d2724c43d1a05 0x318c3464e4b804a 0x327633f8c9c98c7)) (q (w 0x1dfa726c2e71075 0xc34615477f8cda 0xe0c3b987369c9f 0xfd42a04737837a) (w 0x4b21fac5d50432 0x251422885d58c52 0x1c00687dc9ca3 0x19721f3c3e7001e)))))) (q (q (q (q (q (w 0x2de60cd858516f2 0x18dc2e589c310e2 0x115c1bb84510882 0x26fc49489370c82) (w 0x394e26184570716 0xdc40e1858510d5 0x16444a188e10ad2 0x33fc6d84e558ae6)) (q (w 0xcc422886290c6e 0x216462788ba99ff 0x29c272bc8b910ea 0x1d944fa873f03c2) (w 0x395c129833f0ec6 0xfc1df83bb11c2 0x6440718cb50292 0x8e43ee818f033e))) (q (q (w 0x33fc06d833500ee 0x26fc72a8a9305d2 0xe2c1bb84411492 0x1a8c16685b3071a) (w 0x1b2417b86c709d6 0x18dc72889690b5a 0x18a43698457070a 0x25c472984c308a2)) (q (w 0xcfe33c8c3e80ef 0xefe1c683851471 0x1b2c19f85091639 0x23542f1433f8cf2) (w 0x170c25282b7139a 0x14241818e3a8a13 0x25ea2f1c249056e 0x4c406348d584f2)))) (q (q (q (w 0x392a063c29b052e 0x25a668084530006 0x29ec07580ed15a1 0xc6a4bdc66d0566) (w 0x26fe1b2835f02de 0xe4c0d5821b0aa5 0x28e62548e448437 0x11b2538c3231ad9)) (q (w 0x1d02568c445019a 0x9dc29a4b1d80a6 0x114c1dc8ad106de 0xefc6be843d190a) (w 0x266c56884ed0f82 0xee4642880b0ca6 0x14d621e8453070a 0x19743e887e11a35))) (q (q (w 0x190c29a88bf0cc2 0xee445c8c5110ea 0x127421e84530716 0x14ac56d45358ae6) (w 0x14c2cd81ee95b7 0x22d46d488ac987f 0x2cf267fc47508fa 0x2cf61d08acf11c2)) (q (w 0x22ec31f8c1d1431 0x14d41bb83bf167a 0x10f42288453097a 0x33fc45a88ad1172) (w 0x754405847508fa 0x322a29ac8bd09ee 0x36843d9480b8ca2 0x14d629a8dfe8f67))))) (q (q (q (q (w 0x161e2e385870a75 0x2cf64928c9911e5 0xd0464cc2f71ad9 0x25645a0888904b2) (w 0x1f944b989af0cba 0xb7c499858d0fd6 0x174c0cd8a2899ff 0x24cc2c682df19fe)) (q (w 0x27d40cd80a69453 0x8940444cff8fc2 0xd040ec81e10256 0x1a22044c74312e6) (w 0xfb2112c68b093e 0x1a3c30886650a06 0x1f842e785c312c2 0x19743eb87150fa2))) (q (q (w 0xe4c550800687db 0x18c4618449f977e 0x346e2e38cc88a07 0x2b7c0044d7d8b0a) (w 0xacc4cc86889b43 0x37fe23c892c9333 0x23c0eb81691bb1 0xa5c1588127043a)) (q (w 0x1d543ae87750686 0xbe4134864312e6 0x1a243028774811f 0x6ea0b4c66705a6) (w 0x16a43b68733165a 0xac4242822102f2 0x5a43b087570566 0xfdc17c8269052e)))) (q (q (q (w 0x23c3f586890d16 0x199c16986430cba 0x121408580f082d3 0xd0c4b0868b015a) (w 0x1f8414c82b3024e 0x1d343ab8973011e 0x190c3e787d90fa2 0x199c16982f904d2)) (q (w 0x2b44c68168815b 0x236c414826905f2 0x35ac57640f19212 0x2492085c0cb04fe) (w 0x5e623a803f0e82 0x54c2c882590222 0x6ec6e98c8c8377 0x9cc67b8663109e))) (q (q (w 0x24b443688bb0dc2 0x12a40a984aa8377 0x876514893883af 0x2c0658baf054d) (w 0x1a6c22843f784e6 0x246c4158bed1a12 0x16ec41f44ab88f2 0xbd44d4895d0162)) (q (w 0x6943cf899d0882 0xa2c03a81a7033e 0x246c13984ab0b53 0x13dc0dd44ab88f2) (w 0x353414541bb8956 0x9cc0ea8a2907ee 0x6946f7879e8957 0x2bb40268d95033e)))))))) (q (q (q (q (q (q (q (w 0x22ec13984ab10da 0x36f2255c9390caa 0x12ae255884f00ea 0x18e40f18b090a6d) (w 0x3424530819f00de 0x19544158aed1b1e 0x300a0f1c2730516 0x3534499858d02f2)) (q (w 0xa2c0f1886d07ee 0xb6c0a9865509ee 0x36f41398663109e 0x24ec0dd84ab12e2) (w 0x1aa46d041799176 0x228a0bcc4f702f2 0x33fc5fa89391362 0x19743ec87d112e6))) (q (q (w 0x353443689330b1a 0x2fb41458329059a 0x22ec49d8adf04e6 0x78e018891a8377) (w 0x6ee49d88bb0376 0x18a40f18d331c8d 0x22ec1398a6107ee 0x32c49d8179125a)) (q (w 0x130c10e44ab8376 0xca44cb884f10da 0x12ac1238441138a 0x24ec0bc892d1176) (w 0x12d41c841bb8376 0x195459c845108a6 0x11042a1828a843b 0x24b4139882b043a)))) (q (q (q (w 0x249210ec1bb02f2 0xe944798c4708ee 0x1aa40bc892d00ee 0x21b203bc1bb0caa) (w 0x1dc49c8a290b52 0x9cc03a884f043a 0x246a03bc1bb1176 0x23ca03bc0771b66)) (q (w 0x474510417988f6 0x1954229893b06ee 0x6042c685d30c52 0x8c6a6879f1266) (w 0x21b416c81910196 0xa2c07180e9063e 0x5cc6d88329109e 0x24b448d88f319b2))) (q (q (w 0x20ac23a847308ee 0x37d4492807704e6 0x6ee1398a44823b 0x47608e893900ee) (w 0x228c03b82e317d9 0x8ac1014077823a 0x8765d887e4823b 0x3912115c5ef0489)) (q (w 0x91632e87d10fc2 0x267467483f30f3d 0x14de13b82888957 0x18dc13b8bd508a5) (w 0x1b222d4c28f0512 0xb8466445bb8ca6 0x1cce13a8af68c0b 0x20ac23c85a91235))))) (q (q (q (q (w 0x1fec3cf45a9933a 0x5cc147828904ee 0x16a64ce85a9125a 0x1d06037809d1a59) (w 0x1d7633a8673146d 0x109437a801f0431 0x117402d84b104aa 0x1e6c0fd80010eda)) (q (w 0x9bc11187930f2e 0x26cc3a584e314f6 0x3ac07680ef0eae 0x26643ef87eb0fd2) (w 0x199c1348a811482 0x20a4212c30d0b9e 0x23ca22ec90911b6 0x82450746f588fa))) (q (q (w 0xe2c49989431aba 0x246c21e845306ee 0x3bc5c486f508f2 0x29ec1118ca703f6) (w 0x1d5c4d987a509c2 0x12a451c87df0fca 0x20a463e830d08ba 0xbb442782cd11b6)) (q (w 0x199c03b888904d2 0x24e42e782e31146 0x7ee49285a905de 0x266c1ac83bb01d1) (w 0x272c1df848b184a 0x246c21e845108a6 0x24ec329882b08f2 0x1bd427b892503f6)))) (q (q (q (w 0x8262d482ed05de 0x30941fe833f146d 0x2ccc5c0851b0f6a 0x1b5c329882b02e6) (w 0x312426d422389ce 0x146c61283a507fa 0x139c0b98b810446 0xbb4104892d0dae)) (q (w 0x24ec32985a905de 0x11d40fdc92503f6 0x2cb44364209925a 0x11dc47980e900a6) (w 0x5cc34487e5135e 0x173c0fd864f0412 0xbbc45189390cce 0x22242d482cd05c6))) (q (q (w 0x347451b41fb80ee 0x82626384b70eba 0x273a10bc057042d 0xc4c62a42238cda) (w 0xcfe2e78a848627 0xe2c3b28b831265 0x10f4427845317f6 0x2494479891b14ae)) (q (w 0xbe423a847d08f2 0x222445180f11272 0xd660fd88bb00ee 0xddc4e18b7910d9) (w 0x265c22884570c6e 0x130c03b88890c86 0x1dc44480f11272 0x298a1ddc1fb1176)))))) (q (q (q (q (q (w 0xe444e185a30bb2 0x25143cf86370716 0x265c5f9845108ae 0xeec499845d8986) (w 0x1dc44480f11272 0x296a1ddc1fb1176 0x1dc49d89710da6 0x22ea270c93903f6)) (q (w 0x1f20f1c1fb03c6 0x138455845a992f2 0x3c41dd81e31236 0x22ec03b88891146) (w 0x13861ac892d03f6 0x153c0d3859110d9 0x1f2327c52d0ae6 0x1a74327c64f0ed6))) (q (q (w 0x138425b8209146e 0x78c49d89fd0da6 0x222407889390c86 0xeec0fd88bb00ee) (w 0x78e4518359125a 0x2224104c5a916f9 0xd660fd88bb00ee 0x228c0f183bb9266)) (q (w 0x24e422e83ba83c7 0x22ec03b888901e2 0x193c49943bb83f6 0x131c25b8359146e) (w 0xc449d86d31456 0x24e432183bb1236 0x1dc44488a301e2 0x78c2df81fb1176)))) (q (q (q (w 0x2d142aa886c86b3 0x2cf21ddc5730b22 0x246c496847508fa 0x1dac5fd445d9bfe) (w 0xeec22e84d1109e 0x37fc48d85cb1266 0x3c449c864305f2 0x24b42df80771112)) (q (w 0x78c1ac81fb1176 0x338c42740f19146 0x9d416e825303ae 0x75e0fd88bb01e2) (w 0x178a0f1c2f70531 0x1f843ec897305be 0x24410543598fa2 0xa4c25183030eda))) (q (q (w 0x368c12483490b86 0x1c541ac82dd0062 0x1f443eb89730fc2 0x20a459685910fb2) (w 0x2224321890911b6 0x7ec45d81d700ee 0x213c55981788417 0x136a0bcc1d7125a)) (q (w 0x154459d8b75070e 0x8b4297841d04ca 0x139c5bd81f30f3e 0x69c4ec80531a76) (w 0x15cc4a18b45124a 0x4241ac865d08e6 0x236c415882902f2 0x190c07882751212))))) (q (q (q (q (w 0x24b434280771112 0xc449d844b03ae 0x82a0bcc1fb1176 0x22ec0bc886d04b2) (w 0xfb46e2417983f6 0x1f641ac897305ba 0x20a412c8b2d0b22 0x2224321890911b6)) (q (w 0x5e40fd88bb00ee 0x213c17384aa83af 0x82e0eb886d01e2 0x19744a18d4f1689) (w 0x75c436820b06b2 0x236c41481791236 0x1dc44486431212 0x371a03bc1fb1176))) (q (q (w 0x26c449c41799c66 0x33b203bc0f100ee 0x5945b540f1808e 0x13fc28289bc83af) (w 0xc5c13d82c283f7 0xa044ea82c48417 0xa0c4ea42658016 0x99459382c30582)) (q (w 0x99633e86c90d96 0x1f644b980890691 0x1ce42f942838cba 0x10762be87ee8777) (w 0x2a4a22ec0310f99 0x161430744ab8daa 0x155637b84aa89c3 0x178e13a82e31029)))) (q (q (q (w 0xe922d1c5570b45 0x155c2cf43a58aae 0x16862ab85a08b3f 0x1da1d3c557074d) (w 0x14c403b452b8a56 0x15962b280768a63 0x1da327c5571285 0x15b403b45678ace)) (q (w 0x15a62b480768adb 0x1da2b5c56b00ed 0x155c0e945718ae2 0x17ee2ab85fa83a7) (w 0x1da0e8c55703a1 0x196403b45978b2e 0x166e2cd80768cb3 0x1da2ccc59900ed))) (q (q (w 0x194403b46578cae 0x7260e480768ca3 0x1da299c53300ed 0x17e403b45f58bea) (w 0xe861d080768bf3 0x1da0e5c1cb00ed 0x158c03b41c38386 0x71e0e380768ac7)) (q (w 0x1da0e6c1cd00ed 0x2afc03b46f59446 0x1d7653f80768e73 0x1da3cbca9700ed) (w 0x2cbc03b479b963e 0x1fbe5b080768f3f 0x1da11fc23f00ed 0x238403b47fb9746))))))) (q (q (q (q (q (q (w 0x20a64668076902b 0x1da415cc2100ed 0x2f1403b484f9822 0x2226616807690db) (w 0x1da43fc87f00ed 0x2e9403b48a395b2 0x23365bf80769177 0x1da46dca0100ed)) (q (w 0x155c6af48e1959e 0xf761ee807691e7 0x1da206c40d00ed 0x191c03b490996a6) (w 0x246e2ab8d408c8f 0x1da492cc0900ed 0x27e403b4845908a 0x24ce56e8076925b))) (q (q (w 0x1da49ccbff00ed 0x27ec03b493b96b6 0x25764d680769287 0x1da4d6c5571681) (w 0x335c03b43098612 0xaae1558076938b 0x1da4e7cd9300ed 0x32ec03b49f9999e)) (q (w 0x17c62f8807693f7 0x1da156c5570559 0x13f403b49fd945a 0x1c1e383807689fb) (w 0x1da500cd2300ed 0x1bbc03b4a2395f6 0x189e31380768ddf 0x1da514cb5100ed)))) (q (q (q (w 0x29a403b4a2d9786 0x28c65188076946f 0x1da52dc5571769 0xad403b4a699916) (w 0x29fe61f8076856b 0x1da54bc5571c7d 0x155c72b480b9016 0x2ace56d80769563)) (q (w 0x1da55fcae900ed 0x155c11b4077956e 0xfde2ab83f6846f 0x31da2abc5571741) (w 0xf9a55bc26905f2 0x2b6627b8acf966a 0x117256dc2e91c19 0xf5c1f083e315b2))) (q (q (w 0xcf431e86a90012 0x2aec3ee445d8072 0x2f9a55dc03907c6 0xe43e18c150caa) (w 0x1f04177828695b3 0x15aa56ec63108ba 0x105c4624adf8386 0x18dc315836506c2)) (q (w 0xb544bd44178072 0x2ba611b865092f7 0x255a57dc22d039d 0xe403f49578072) (w 0xc6e01c831a80ff 0x106a20cc0390831 0xe4551441b8072 0x1de601c87789547))))) (q (q (q (q (w 0x1ed2341c0390d05 0xe440947b58072 0x205e01c88169027 0x21e2431c03910c5) (w 0xe41eb48798072 0xdce01c837287af 0x281a1f1c03907c5 0xe41f04a078072)) (q (w 0xdd601c837487c3 0x2f9a1b7c03906dd 0xe46334b098072 0x21fe01c887e963f) (w 0x341a44cc0391131 0xe44584b2f8072 0x231601c88c49163 0x21120adc03902b5))) (q (q (w 0xe44a148458072 0x2cce01c8d729287 0xc2259ec0391af1 0xe415543098072) (w 0x243e01c890e8557 0x34223eec0390fb9 0xe44114b418072 0x2d1601c8d289047)) (q (w 0x189a383c0390e0d 0xe461546278072 0x26fe01c89be96a3 0x393a5a9c03917a9) (w 0xe40ac4b5b8072 0xefe01c83be82b3 0x16022a1c0390a85 0x195c31c40398072)))) (q (q (q (w 0x7f40df4581887a 0x28403f41bf8502 0xd84116813703fb 0x20ac5a182a48503) (w 0x1cec69f4b438396 0x1fa5b0c1b5157a 0x70c0084b75819e 0x24b439c8ad1071e)) (q (w 0x11cc4a688890cae 0x1b2a5bcc8ef122e 0xc6c1624b7b8f6a 0x24ac23d8b7896ff) (w 0x2de648b830f13be 0x2e0617e814b0685 0x343a175c2eb1345 0xe946284b838caa))) (q (q (w 0x9f431c4b1d963a 0x10325c4c5330cb2 0x19640e489330882 0x2e8659a8450881b) (w 0x2e8e49782ef1ac1 0x190c03e897916f1 0xa640608c8896f3 0x1f45bc87610e9a)) (q (w 0x221470980110c86 0x99c31b827304ee 0xba444f8ba3116e 0xa2c4978cfd1ac2) (w 0x2bb40268dee96f3 0x1bbc31f8009174b 0xa146f28ba30196 0x2df2377cb791ac2)))))) (q (q (q (q (q (w 0x8244424baf92f2 0x2de40d3892b0dde 0x22dc6b082e9113e 0x1d92377c92f1746) (w 0x2e8e03e8b79866e 0x89c2f9801b0f65 0x2f942a0808d0766 0x18445f181e103b2)) (q (w 0x1f443df874313ea 0x92c4ac83370fb2 0x1aa4434819b0b1a 0x190c37780090b96) (w 0x92c2e58aef067a 0x2ed637788690336 0xcf4498863d00f5 0x198c497407b8dde))) (q (q (w 0x1d0c4f287909787 0x92c32e87d912e6 0x37b4490864113cb 0x66c2c689b1113e) (w 0x24bc13986ef10d2 0x2ed4442807b0caa 0x11142a1828a80f7 0x190429589210c72)) (q (w 0x9cc49786710c7e 0xbdc5944bb58caa 0x9cc37788691b1a 0x24ac5da8bc31096) (w 0x9cc5704b2980f6 0x2ca6594894c95c3 0x190c2d4c5a91659 0xa325e1c89f176b)))) (q (q (q (w 0x9d42228bc58a86 0x19445eac26b05d2 0x165c1d14be78a56 0x8cc36085690ae2) (w 0x9c416282c908e2 0x9d4174826b17ce 0x14ac3288bb5113e 0x1ec49586ef10d2)) (q (w 0x2ca4442892f0ce2 0x194c5ea892e84d7 0x157c4d589de88e3 0x21a42c18ad10736) (w 0x362400886530dde 0x2534238851f0a5e 0x24ac497827505d2 0x9ac0da864300f6))) (q (q (w 0x2ca444286ef10d2 0x21a459488851786 0x217459a426b8dde 0x11c6338865314aa) (w 0xe7242ec65507ed 0x7dc02182b10c36 0x6437188d90dfe 0x1cc437c870f0326)) (q (w 0x52c0a8874f0ea6 0x6d43ea8af3157a 0x21744428e1304d2 0x92c41088d30b06) (w 0x2a444f82cf10d2 0x14ac3288638873b 0x11042388921073a 0x1ec49586ef04f2))))) (q (q (q (q (w 0xe76135892f0ce2 0x86c1c9869d0add 0x1b8e49782770022 0x11542ed86330aa5) (w 0x2a845b88b35147a 0x1bfe49781ab0726 0x2af43a6876100f9 0x68c145473184d2)) (q (w 0x212c1ce86e30022 0x9ac37f892f05e6 0x22121cec07b1256 0x21a41ce8bed176a) (w 0x253a1cec89f0dde 0x37a403f81491aee 0xb143b281ff027a 0x1aec35e873f0b7a))) (q (q (w 0x33c440586a108d6 0x2cd442585d90a5a 0x3f42388c6909a2 0x6440d180110882) (w 0x2fb46c4828d110a 0x9ac1ce827505d2 0x1bbc434892f0ce2 0x24c203dc07b1256)) (q (w 0x1dd203dc07b1392 0xe8456840fd85a2 0xe765a9845284d7 0xa3c31b847184ee) (w 0xbbc4ce8a450d77 0x24bc03d88b70dc7 0x22c1c08e068dff 0x1d0c4fa81e10a82)))) (q (q (q (w 0x2db423d87d90fa2 0xcdc3df86110336 0x24c23eac24f0b22 0x1ec45b892f0aaa) (w 0x1f522aac6ff122e 0x66c2e5854106fe 0x2db43e889f50b22 0x245c37788690fab)) (q (w 0x422aac5550dfe 0xbbc4ce89ed01ba 0x155449588d9925e 0x41a2aac07b116e) (w 0x22c449d8419012e 0x339c6278a771b0e 0x243c6ad85df110a 0x24c437b89dd1382))) (q (q (w 0x245c37788690faa 0xbbc4ce85550dfe 0x22dc46c892b125e 0x1cec539407b80f6) (w 0x15560a383608833 0x1bbe13b82790021 0x18e237fc2d700f5 0x14bc1ba473b8a56)) (q (w 0x236659d83908fab 0xe2c6ea8da7074d 0x10041fe83ca921f 0x24be4a180e28797) (w 0x2cf44318b0f01bd 0x250e1398a03193e 0x199c49889a9113d 0x21a40cd8c371602))))))))) (q (q (q (q (q (q (q (q (w 0x24bc2bb85211286 0x2522497c92b00f6 0x1e405c81050922 0x5f417181d10022) (w 0x2b844a1828b0512 0xa8c6b6892f19b2 0x9cc15386590c52 0xc7c59e80e28173)) (q (w 0x101451d40b98172 0xb5c170889f1096 0x1f4205cc07b0172 0x3334074431f99fe) (w 0x148443f8071129e 0x5bc43f4405986e 0x237461b84050a42 0x37944348dd71256))) (q (q (w 0x33c06582730516 0x212c17080b901a6 0x82a202c07b19b2 0xc5c1718dd116ca) (w 0x199c330889f1262 0x33c66c84050cbe 0x9cc03d80b90196 0x2f5c1f28cac8173)) (q (w 0x37cc6d5420b98b2 0x35b4067820b107e 0xcac4d48dd10417 0x199c004889f0caa) (w 0x1ec34286130cbe 0x82a202c0b904e6 0x1a1433e89a90656 0x82e32a80b900f6)))) (q (q (q (w 0x25cc4908c991b49 0x1a244b087eb0c82 0x22dc202807b05ba 0x24be03d85cf0172) (w 0x32c17a815901bd 0x2b840278011133a 0x24bc2ca88dd11de 0x1a144e281cd0396)) (q (w 0x82c05c827300f6 0x33dc4f2401190d2 0x21a4008863f0b06 0x195405c88b704e6) (w 0x2f2a008c20b113e 0x1b3a105cae1034e 0xca41e1894d0146 0xe6c1bb83ad11de))) (q (q (w 0x18fc026855f0a76 0x26143d285770a42 0x174c34487df0fca 0x2bb40e0820b1256) (w 0x9cc0d780110392 0x1ec05c88b705ba 0xbd41444011880a 0x3744069894d00ea)) (q (w 0x9cc32a80110552 0x4603d86850172 0x44498863d0011 0x306c3a740118172) (w 0x33fc3f840b98cc2 0x1c1c111892b11ba 0x2e45398abd08b6 0xb8c44f8269061a))))) (q (q (q (q (w 0x25344a78e010512 0x190c004807b1262 0x2484008888510d2 0xaa66c3884a8417) (w 0x15a41d183bd1969 0xb1c35685e50ae2 0x221dec9b30c86 0x4444286431862)) (q (w 0x24ac46e8d9a880b 0x245a3a7c07b0cc2 0x1ec24e84af14aa 0x197439c871a925f) (w 0x1a2c3f289af1972 0x212c170874f125e 0x1984321820b080a 0x2214434807b1262))) (q (q (w 0x2d7c48b44058022 0x2a0238dcb1f0e72 0x1f7c00084a50b8a 0x1c6c49083bd0186) (w 0x23945398abd0362 0x375c582884b0172 0x4c37f830d0e9e 0x9e413a86ef113e)) (q (w 0x101431a82670c56 0x198448088d31042 0x190c004807b1262 0x6008888510d2) (w 0x9d444f80b911c9 0x22242f8401380f6 0x14ac2b9859513c6 0x32e432e889f0cae)))) (q (q (q (w 0x1f943a689af11ca 0x1164497868b0fbe 0x190c00480130416 0x21a403d89310cc2) (w 0x40d78011110a 0x2c144ce8dd68027 0xb8400940b985da 0x2403d80b91096)) (q (w 0x4e00888850c86 0x2e3c17082a9113d 0x1ec00988dd0e9e 0x4444286431262) (w 0x227a000c001035e 0x2e64f18013884a 0x24044698821034e 0x221432180091262))) (q (q (w 0x1ec17080010022 0x2a240c880b88363 0x20840d8892b0ba6 0x190c004890111a6) (w 0x1e9422c8011110a 0xb84497868b0fca 0x2e603d89310cc2 0x245c44f827509bd)) (q (w 0x20842cd8b5f084a 0x2214321890111a6 0xb8422c80010022 0x82e05c807b1262) (w 0x234c41082750025 0x1ec17086431202 0xaa623d89168027 0xe621dec8ef09be)))))) (q (q (q (q (q (w 0xe8413581b11386 0x4c69d83bd00a6 0x116405c86570416 0x44988011110a) (w 0x81c53a823e8027 0xd3459e835505c6 0x3a414489cb0016 0x2d0422684511386)) (q (w 0x24342859b129a 0x42400888850c86 0x4029801300f6 0x69c659892a8173) (w 0x32d20d8c07b0322 0x14c05c81b119fa 0xb8400980010022 0x4c4a7893100f6))) (q (q (w 0x2c144ce8de48027 0x24009884b05da 0x400888850c86 0x227c13a8e008003) (w 0x206a004c07b05ae 0x227c10a827503ea 0x25843ec86670e96 0x173c2c8824f165a)) (q (w 0x1ec1768b050322 0x221400480010c86 0x26bc0b440138022 0x1dd44c68765157a) (w 0x208444f8e1304d2 0x2214004890111a6 0x2e6125807b0022 0x84a0d8ca6b10d1)))) (q (q (q (w 0x1cac161808503ea 0x371471982f70606 0x1f644b9874b1b4a 0x19f413a82e70362) (w 0x4c45b824b0172 0x1ec48088210212 0x221443480090002 0xadc0bc40018022)) (q (w 0x1f643e889730fc2 0x240446988210362 0x2214434800900f6 0xb8c14440138022) (w 0x227c05cc275010b 0x173c03d86890cce 0x2403d87d10fc2 0x44258013116e))) (q (q (w 0x22144348643165a 0x9d408040018022 0x2cec3658b490936 0x194c33d84ed0886) (w 0x4060c889e28027 0x1ec5a08d0508a1 0x1a3c03d41798fc2 0x82e17189be8363)) (q (w 0x84e147819116c5 0x212c2578179122d 0x186c4fa821305ce 0x5e603d8667113e) (w 0x1a240bc87d1061d 0x5e603d86430362 0x5e43f289af061d 0x2400888850c86))))) (q (q (q (q (w 0x2d0422840098002 0x5e62ce8ac68023 0x209c2f081191395 0xe4c10d8455005a) (w 0x69c1458637051e 0x11c0bc88ef0552 0x69c14586350dde 0x6000807b0d0a)) (q (w 0x449585d30011 0x257c347400180f6 0x1ee2e985850013 0x1a3c3f289af13bd) (w 0x1f443f28d368233 0x16142e78cff066e 0x7c25781208363 0x14f434782b70ffe))) (q (q (w 0x186c4fa87e10a76 0x161432e89610fa2 0x4862f28570803f 0xfac1c18e410859) (w 0x9dc0cf828a8427 0x8fe33089608437 0x3642154c1a30b91 0x195454b434d84fe)) (q (w 0x47a1aac27b0656 0x284a091c1230836 0x1dd21ccc137026a 0x18045b643bd85a6) (w 0xc42202c2d305fe 0xc3451b4311861a 0x104420a855a884b 0x9645908cb8889b)))) (q (q (q (w 0x126e2c18415081e 0x1eaa2adc305153d 0x198462046018a42 0x1bbe2098415081e) (w 0x1bfe32b83a10ad9 0x1c6e31786731741 0x3c00680070ebd 0x1ffe01888f88e9f)) (q (w 0x244240dc5db10d9 0x105432f86710d56 0x96427048218826 0x1b6636c800089c3) (w 0x20b6c16d0001 0x1b4c00046d78dae 0x130e26180008da7 0x2265c4cb0001))) (q (q (w 0x59c000416b82d6 0x1316262800082cf 0x2217c42f0001 0x132400044c7898e) (w 0x130626080008993 0x2285c50b0001 0x139400044e789ce 0x13ae275800089cb)) (q (w 0x2274c4e90001 0x10c4000450d8a1a 0x143e28780008863 0x20b9c1730001) (w 0x144400044b5896a 0x12de25b80008a23 0x20b0c1610001 0x5d4000415f82be))))))) (q (q (q (q (q (q (w 0x5c60b8800082eb 0x228ec51d0001 0x145c00045138a26 0x146628c80008a2f) (w 0x228ac5150001 0x13dc27840018a36 0x13ce27b84f289e3 0x135228dc4f70dc1)) (q (w 0x13dc26b44d589ee 0x136627b84d889af 0x1b6a0bbc4f702ed 0x130c48344f789ee) (w 0xe603880388db7 0x1dfa111c6490445 0x4e41cc46e18c92 0x8460ea82108733))) (q (q (w 0xc4a3bfc2d11701 0x4544b143138c92 0x4be336812e9097 0x2d42434c6671331) (w 0x171c00f48858c92 0x222616f8e3a803f 0x303244fc1730a39 0x161444b88610e66)) (q (w 0x1aac609866d0b22 0x1f3c3eb89b30e2a 0x1a40338413082a 0xf441e783cd00d6) (w 0x5e43af48b78c7a 0x69c6a8852b04f2 0x16144308c0d15ee 0x1ac03480670b22)))) (q (q (q (w 0xbbc1e883cf079a 0x10f4238828e91a7 0x359c47c8a45133a 0x1b64238c47508f2) (w 0xf34035806900ce 0x237617783d1079e 0x1ac034806708e1 0xbbc1e883cf079a)) (q (w 0x23be26186a288e3 0xffc3a749018e36 0x147428b84950ce6 0x1b1a1ffc2ef1526) (w 0x26d4488849589ce 0x1a8446985bf0b5a 0x131c25b874f0ce6 0x195c1b082f707fe))) (q (q (w 0x23e42398d6702e6 0x105420784711202 0x1ac03480670826 0xbbc1e883cf079a) (w 0x12dc3a748d391ba 0x114a46ec6a31ab6 0xe8421e8815077e 0xbdc5168340920f)) (q (w 0x270c49d886104a6 0x115c1668637077e 0x130c480899708a2 0x241c47e84750da6) (w 0x22bc3838945120a 0x2f8a483c91111a6 0x21f248bc585082a 0x1efc4d78b7d1bda))))) (q (q (q (q (w 0x1d3c40d8905122e 0x359c1d08443102a 0x1a4033863708e6 0xf441e783cd00d6) (w 0x27da490c8d3115e 0x6442c289170b96 0x241446988af0516 0x19c431c851f0a56)) (q (w 0x244448388f91242 0x13b41c4874e922f 0xe842338815078e 0x1d7c02484731ace) (w 0x248448b827904ee 0xf34035806900ce 0x23e448883d1079e 0x11cc47e4389920e))) (q (q (w 0x234c01888ae920f 0x251427984c2922f 0x11b44cd814514aa 0x23e435483a1087a) (w 0xa9a236c389122e 0x2a7c060887d05ee 0x1e3c4d9845f0ab6 0x21842c6865d0f9e)) (q (w 0x18dc21a84411386 0x156e31e84130822 0xefc3f68cb1139d 0x114c6428ac50986) (w 0x19c2ad8b1508a2 0xf3c1e6806b00d2 0x1c1c482894507a2 0x234c457891711f2)))) (q (q (q (w 0xe261c4846d11fa 0x23e422884750985 0x18a432b88fd08e6 0x1fb62738b6e88db) (w 0xe844fd88f908f2 0x190443e89111ace 0x26bc32e8959151a 0x218448284e10f7e)) (q (w 0xe242b9859b0b2e 0x19c20a840f08da 0xf3c1e6806b00d2 0xe2646988af07a2) (w 0x1a82236c47911f1 0x22dc4d985bf1042 0x2086177863d0f9e 0x359c45bc4c314a9))) (q (q (w 0x11ec23b88f908fa 0xf34035806900ce 0xe2447383d1079e 0x234e23d88f88713) (w 0x359a48bc47711f9 0x15f41c4492189ce 0x14841298c809257 0x12ac4c388af120a)) (q (w 0x103c23988f90986 0xe2432584150822 0x245c473892b0ce2 0x155427a464b91fa) (w 0x155248bc4b70a1a 0x245c3518e2d0276 0x14ea09dc64b05de 0x24141bb85210aee)))))) (q (q (q (q (q (w 0x1a7c2df898708ae 0x11dc4fa88e70e36 0x130c17f86b10fe2 0x105417487ff112e) (w 0x23e22aac3890826 0x155448086b188e6 0x244447e813b115e 0x156c482413b8c96)) (q (w 0x239c22889870c52 0xc447c855b88ee 0x4ec36c850b115e 0x4ee47e864b1222) (w 0x130c369855b1221 0x94c62f86068ab7 0x244451585bf0afa 0x52448082cd0aaa))) (q (q (w 0x103c261855b0a2e 0x15563588389082a 0x5cc1ff84c30d61 0x4ec2aa88af0db2) (w 0x4ee47e847511fa 0x22ba1ffc9851155 0x126c1c4447188e2 0x362a2aac86108e2)) (q (w 0x127444b85071376 0x295443e89b102a6 0x23e452b8b1d158a 0x19c209840f08f2) (w 0xf3c1e6806b00d2 0x155409d838907a2 0x16b44eb447188e2 0x25c454c84e711ba)))) (q (q (q (w 0x1b64177813b1222 0x131c353455588e2 0x24ac410865c8ab7 0xe2436c85550c8a) (w 0x22dc47c455588e2 0x22bc238813b0062 0x36b43e246458aaa 0xb34129860f0c97)) (q (w 0xbdc11e8a5b0d42 0x1b4c27386cb0d8e 0x191448886710ca6 0x4ec20a840f0afa) (w 0xe242aa88af08e2 0x145c05185128277 0x163c1d088e68147 0x29bc0f143898afa))) (q (q (w 0xb7c3a687e10d96 0x2b143e787d10cf2 0x131432189590e9e 0x21f424e84c1096a) (w 0x1a403380d314aa 0xf441e783cd00d6 0x279c060813b121a 0x194c4cd8389087a)) (q (w 0x11c61d0846683c7 0x277c1c4865708cd 0x1aac3f989af151a 0x78c48886610c7a) (w 0x243421e8413082a 0x130463a41e38276 0x5cc28b800101d2 0x78e0f188af0742))))) (q (q (q (q (w 0x104420785c70c01 0x155609d890d082a 0x18fc2aa8d331819 0x266c1c481e3074a) (w 0xf34035806900ce 0x78e21e83d1079e 0x15f448885cf0ddd 0x78c31d86570ca6)) (q (w 0x29b20f1c13b121a 0x239a1c4c5970a56 0x18062be87070b1e 0x18ee30085851209) (w 0x181a322cd970c0d 0x243420a840f0b9e 0x1d3e31d8d970276 0x78e0f188fd0c82))) (q (q (w 0x2442410c1a30ebd 0x19c31e86411242 0xf3c1e6806b00d2 0x2dcc54648ab87a2) (w 0x2c7a46ec13b1516 0x139c4884917834e 0x19c23b8d6711ba 0xf3c1e6806b00d2)) (q (w 0x210a490c8ab07a2 0x117c17080c11952 0x186c30f878f186a 0x173c30387ab0f76) (w 0x104c20a8411081e 0x2182209c13b121a 0x104c457849b1baa 0x1c1c6d488fd074e)))) (q (q (q (w 0x18ec455892111ce 0x171c322441383c6 0x104c4828415081e 0x78c455813b121a) (w 0x104e290844c83c7 0x78a226c17301c5 0x1aa436e41e38c76 0x126e09d81e308bf)) (q (w 0x103c2e385850c0d 0x191609d890d082a 0x2fa412c891710c1 0x1c543228c0d0c02) (w 0x1ac03480670fae 0x22bc1e883cf079a 0x2362300c63b0cba 0x1e3e21e880b0a56))) (q (q (w 0x1e3c16f83df1209 0x9cc03a8453158a 0x190c6b3887d087a 0x1804309863f0c82) (w 0x22bc24d89110c76 0x1a40338415081e 0xf441e783cd00d6 0x237203ac13b121a)) (q (w 0x1b5c488863d0c76 0x1d7a03ac1e300ea 0x104a0f1c27904ee 0x238447343df8aee) (w 0x359c43e843d08fa 0x1d3c31f86410c86 0xf34035806900ce 0x1d603a83d1079e)))))))) (q (q (q (q (q (q (q (w 0x14ac0d385990a9d 0x21f44558b6e8937 0x19046b383a10c86 0x1ac03483cd079e) (w 0x180631f83d100ce 0x2762236c07508d9 0x100c007463b8392 0x228c2a785510886)) (q (w 0x14ac40a8467157e 0x194c1d083090b2e 0x153c0d5875e8613 0x22ec46685ad14c6) (w 0xe842cb852b04d6 0xf3c2398d670cae 0x19c0358069079a 0x23e423d88e707a2))) (q (q (w 0x1fcc4d789df00ea 0x1fd438a8645181a 0x180436b89111516 0x11e409d847b11ce) (w 0xf3c034807511f2 0xf44033806b079a 0x1d3c09d86dc8e9f 0x4ec16e890c8ebf)) (q (w 0xa323c7c74f115e 0x9d41738d891042 0x306425788971086 0x18343de87e10d1e) (w 0x105420785cf04a6 0x1d3c457813b121a 0x194c23c84e71692 0x23e42398d670ebe)))) (q (q (q (w 0x1a41e683cf00ea 0x1e3c1e8806700d6 0x18365b7887c881f 0x15544d783a112b2) (w 0x180432285850f7e 0x359c273847b11ce 0x1a41e683cf08e6 0x1d7c1e8806700d6)) (q (w 0x155603a88f908f2 0x19c2aa840f1819 0xf3c1e6806b00d2 0x11e4218440f87a2) (w 0x34403f8ccd0792 0xe8403a88f91212 0x333421883c88aab 0x155423684e900fe))) (q (q (w 0x1ce429588cd0476 0x33f22aac5970742 0x1d43584601834e 0x234a2aac55511fa) (w 0x1d3e47386b180ea 0x6ac41045558aaa 0x1e3e27586cc8ebf 0x22ac27386ef1221)) (q (w 0x161409d890d0b8e 0x359c23c8555120a 0xf3c03a88f908e6 0x19c0358069079a) (w 0x2df443e46ef87a2 0x239c1d086ef16de 0x19c239847b1ace 0xf3c1e6806b00d2))))) (q (q (q (q (w 0x26bc03a88f907a2 0x155448286450f7e 0x191668b828a8aab 0xf7c43081a71819) (w 0x1fd43aa870f0c9a 0x1a403384150fee 0xf441e783cd00d6 0x35fa377c5550c7e)) (q (w 0x24142c6841318ae 0x1b2c3af886105ee 0x119c3178445165e 0x1bbc54589110ca6) (w 0x155431f840f0276 0x191430684690182 0x183665c85548827 0x191621881750001))) (q (q (w 0xd8c068c0d11189 0x1bbe029817301ce 0x1f3c5964755881e 0x160c0da8561130a) (w 0x155431f84150822 0xbb420b8af68ebf 0xf7c4218c0d02da 0x1fd43f0870f1852)) (q (w 0x244444b8a8b0fe2 0x21843aa87b50636 0x1a403386450ebe 0xf441e783cd00d6) (w 0x1d447c813b121a 0x21f42aa863f081e 0x1d43ff44179bea 0xedc26d85128eab)))) (q (q (q (w 0x14bc59d8551070e 0x8b40e98b4504ee 0x69c2ce89d903e6 0x37d4209840f0276) (w 0x155403a886100a6 0x105c45787551222 0xf7c2bb83fe83a7 0x1832207c5550c7e)) (q (w 0x74c2c181b5196e 0x37d443e840f181a 0x1a403384150822 0xf441e783cd00d6) (w 0x74e3a785550c7e 0x30a457b82ed1085 0x239c025889703c6 0x69c35888c513c6))) (q (q (w 0x4ec486860d10c2 0xf7c606807511f2 0xf341e780690c7e 0x15541e8806700d6) (w 0x12c3aa88ae8097 0x1fcc3f0870f135e 0x244454587f10fea 0x4ec0e984e909ce)) (q (w 0x23e448385550c7e 0x1b32025c46d00ea 0xd8412f8aa314b6 0xbbc36a8a9906be) (w 0x1a624983d480cf 0x34007800708b9 0x1a4c227406b9726 0x117452287c080eb)))))) (q (q (q (q (q (w 0x19d43398631001a 0x133422a413b92e2 0x19cc1c8813b03a7 0x1a09dc6750c5e) (w 0x19d4339862f03a6 0x74c0d1813a83a7 0x19d41c8862d0aa6 0x2b7203ac0750ce6)) (q (w 0x19cc006800f000e 0x2da209dc9710cea 0x78e17781d38062 0x26cc35784dd0a25) (w 0xbfc5fa847d0ec2 0x78c44d88eb1166 0x18c4143869105de 0x100431e86770cbe))) (q (q (w 0x18b42a983fb070e 0x25c403a813b0bb6 0xe1c0e9897083c7 0x18b409d85db0aa6) (w 0x74e318828705de 0x22cc5598cdb173d 0xbbc0e9889b10ca 0x19dc3188287059a)) (q (w 0x4ec2ed807512e2 0x2e2c432413b83c6 0x78e03c898283a7 0x1021e6c1490a39) (w 0x19d42ed807508f6 0x6bc71c43cf8ce6 0xfc663874303b6 0xf1c17b830d0f8a)))) (q (q (q (w 0x2f441278cab0c12 0x17ac1e7877b0afa 0x3c003837107ba 0x31cc349854b001a) (w 0x16fc2ed86950a8e 0x19cc33b865f0c4a 0x6444b886710cea 0x26745a943cf8276)) (q (w 0x68c1e7862d0a9a 0x1f321e8c2ef0276 0x6ac1eac1a3133a 0xf7609d807505de) (w 0x331c2398aeb1485 0xdc43bd85971342 0x6ac4ce880707ae 0x19d433986770346))) (q (q (w 0x3674177813b12e2 0xf741e882ef0276 0xf7e36c855a87a3 0xf461ee847b07a1) (w 0x25721eec58f10bd 0x5f40e843fb8392 0x436025810c83a3 0x1df2207c04b0de1)) (q (w 0x12c38644118096 0x105602586f28827 0x1bb220bc04b0ed9 0x12c372444f8096) (w 0xf4e02583d288db 0x2732249c04b0b81 0x12c18a44e98096 0x15560258b9c862b))))) (q (q (q (q (w 0x32922adc04b18c1 0x12c66845c18096 0x10de02584368c1b 0x36d2348c04b0e55) (w 0x12c0a746938096 0x1a560258976829f 0x1b2358c04b1bc5 0x12c21d406d8096)) (q (w 0x10e602584388877 0x1712372c04b12d5 0x12c5dd45c58096 0x1bc602588888ddb) (w 0x25ea284c04b0a11 0x12c14146f38096 0xfb602583ec8507 0x5a2056c04b0159))) (q (q (w 0x12c04441698096 0xd6602583588113 0x892047c04b011d 0x12c00f42258096) (w 0x23ac2ca8bf8803f 0x1d433b80311136 0xf44035886d0c7a 0xf3c339867512e2)) (q (w 0x69c01888648097 0xc45fb889a8e1b 0x1d433b870d0096 0x21d2025c9710276) (w 0x1f3c3a68e1b07ee 0x25c431281d51972 0xf5c1e88677111e 0x25c4339867500d6)))) (q (q (q (w 0x2162386c3d10096 0x12c09d870d034e 0x11ec459470d87a2 0x1c3443688ad00ea) (w 0x19cc33a897100d6 0x12e02583d1079e 0x12a03ac1ab0275 0x12e09d80750346)) (q (w 0x1a4413980811389 0x32e417e8881123e 0x371417d83bd17ea 0x1f944b989af1922) (w 0x92c40c868b0fd6 0x42448e866705ba 0x1d626284cb093a 0x131403a8d871135))) (q (q (w 0x4ee2e78b6680eb 0xf3e6c483d50519 0x24521e8c2e704ea 0x1f344058475088a) (w 0xa340c881a316c2 0xf5613482f91b12 0x6ac5b8838f1c15 0xf5413c82770f9a)) (q (w 0x135417986631102 0x1e6a1eac0750082 0x81c4d782771972 0x199c169868b0fca) (w 0xf9425f848d0576 0xaee084889b093a 0x101c20082a9040d 0x226c15d83d507b6))))))) (q (w 0x14144f48752840f 0x16f455b8aa90bca 0x132c33182071102 0x96429683d11136) (w 0x12fc02085d90b22 0x154c04b09a6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1153043564357484640),(2,76473118411316372855619747),(3,128657491853445),(4,4612217502564025598012),(6,128657491853459),(7,128657491853475),(8,14765695145),(9,77380661312748335815909532),(12,10920940892388331929605),(15,37783285749461706376445981),(16,15384967403577018654725),(20,125357748953229),(24,8523522113),(27,138549807030333),(28,139648782442614),(29,138546988621889),(30,138552827412577),(32,1053962173800874068),(33,1188989885118226436),(37,16980599013),(40,8560194570494699421841),(42,900812294115631236),(48,9334975842585475784849),(51,9408978994413220208743),(52,1108009768114151602),(53,9335106463470297022591),(54,2804112281281264459785),(57,76473192013618142252343450),(58,8154167998503314792489),(59,855786745819873382),(61,563014831386099772),(62,175926223003703),(63,11678236816),(66,12953542834),(68,71946574880161486195829882326192758812),(69,1657384043479703561),(71,8782585447488825119798252865511430),(72,29017208250474767954706438),(77,135252212596886),(81,1153043565162668128),(83,114861087508177387602280484),(85,93696104699460626340290579),(86,933444572316472748785891991558),(87,127242468005662085500534803),(89,963870387829194903),(90,1139510772624703516),(92,1581243),(94,1053962173263609884),(99,767606849055217928368432660498),(104,968380034636390551),(106,14020552418997270446140),(107,12282306693),(108,9335038892430503157900),(109,963870386419851410),(110,15369470085),(120,1044961019443880069),(121,124826092412243085021896723),(126,11806208973589176516637),(127,120409141239955),(128,12953542693),(131,57733144700127760042049676),(133,1148518521636102291),(134,386576056282922745696479318973018689110022),(136,257511175429753319072771342344),(138,138551351525437),(140,4612217502563958489148),(142,128654740119714),(144,9076816006643677257830),(145,75565981140086301851361434),(147,792376530320781445275872280607),(150,9224480051020600803506),(151,945881095376874730880709836831),(153,1787976333079535634),(157,69827377823836),(158,117659959255191),(167,15089873537195483340806),(170,124826092412243085223149587),(172,11678261405),(173,1153027620029669533),(175,10805829728),(176,106113677910112),(179,10805813344),(180,7626953571580080311196115892887558),(181,88521223315552),(182,106113677893728),(184,10805715040),(185,12953329760),(186,106113677795424),(187,7084274890716363227233),(188,8449626709787021705349),(189,15237474508083852247075),(192,1107989974220054691),(193,5755676919062046441500),(196,619044376624340740161607622819),(201,10920940896237092413475),(202,13134568226422339739683),(216,68726255222825),(221,16980123831),(222,10847144912193109418018),(223,8338770590665645785251),(225,92919941062758),(227,96218610196582),(228,100616656707686),(229,100616522457190),(230,100617059360870),(231,819750800968704162),(232,783718705347731559),(233,116560849698856),(235,110513871986845),(241,11879645343),(253,37782916796570781411147824),(254,97318457319582),(256,105016045428898),(259,347129557279444544167198407289083087298601),(260,55529699762231),(261,140750441898160),(264,1139514071159619612),(265,29017319088586640263872516),(267,11068681511150039679012),(269,1384611),(270,1715940184283226148),(271,10920972448372451778596),(273,1720444882952609847),(274,123324453689205225219964988),(277,1657394488840855599),(281,100067035119783),(283,16040419431),(287,4686036009554082070588),(290,563014831587426333),(291,125358553686081),(292,1441187618913443887),(306,77380661402803833608298652),(309,1108003719323213926),(311,11585127269531161944099),(312,117661972979867),(320,77378373754336014241161367),(321,2393581853775686486846005777301532),(329,1711436583582408764),(330,1114145),(334,4685959440113609343012),(337,104465886920854),(340,42374274382317256287790591891546316841),(341,869295345276100710),(342,5071211524843159262822410688315495),(346,77380661357792576413147238),(347,1711436583045398557),(351,8154280603887161753628),(352,855787295844155546),(355,124826276812123779050692649),(370,11806753962471073439772),(373,9335178530960543539357),(381,11806208974139200757801),(387,869299194305052829),(388,636378257663294596995278618726),(389,11437512782895236112425),(391,25233899621),(392,589406613808621345643270464608943951274039),(393,1860056468783751209),(394,14462819345579271913478),(397,106115691405456),(399,13909408038711806361641),(404,14295687337),(411,28253659177),(415,1657393389329055785),(422,135252212498579),(426,9445881487010913771623),(428,113945870481970540329541638),(437,15238145581817094758450),(439,108312768168068),(440,109412279795844),(441,116009349562500),(442,124805442584708),(446,1053962173263855674),(449,11953868503918762827780),(452,1062975420436652134),(456,1053968221517553861),(458,954875284611965060),(459,1026932878649892996),(460,846779546565091487),(462,959382180425121938),(463,179226167279687),(464,118210990497894),(465,14362935495),(466,13423403111),(467,14362927207),(474,436890949927436297),(477,10884146518071693852718),(478,11806479192865622122544),(479,1053962173867958469),(480,1333122667058085924),(482,13134568224772870971428),(485,1044956623343788168),(486,1153042464845332513),(487,1031440875518312532),(488,1031440875451031636),(489,1824016129241743426),(491,112710814679172),(492,15906668763),(494,109962437926952),(495,9335115463521987952736),(496,120407396073604),(497,129203489095812),(499,1053963273715228876),(502,2535593385740900812993588327882780),(505,12617851013),(506,881503981245039526145455161380),(507,1107986124922576999),(508,126941195970631135958433804),(509,9076870066882777260134),(511,24093048936),(514,572025876515348521),(516,6936696433977169412228),(518,75566313294067420150177894),(519,1783450743219552262),(520,1783483732595408962),(521,1765436344710070278),(522,1841997538375368710),(523,1769972933713297474),(524,1337638912277274646),(525,75564800543957035869487248),(526,563017030879207484),(530,8377244302933504330179503731466295),(534,12396644407632368042000),(535,114912724066400),(536,114912455172192),(537,114912656949392),(539,3991974965117418985082538755479856008296185860),(540,6490608786370463900509091517399046),(541,7707625161601091249870353375412230),(547,1126035161941237907),(548,981902380739747986),(550,12953239648),(551,1806001730732261442),(558,9334782164709875376193),(559,141304157175935),(564,122060220711062),(565,10920936398135492943908),(566,1751958535203815490),(567,13577299091387066753033),(568,9076798001593970139238),(575,1139527265299963988),(579,12986944727088527310875),(583,633902378470293669814797303986),(585,973128469113632278444939690020),(586,77380661420849021799030880),(588,1441205211434975261),(589,129757741391974),(591,76473007690320083976421509),(593,1711436583985127484),(594,1711436583984922653),(595,14020088505352818630716),(597,1148557009979408577),(601,138554371817693),(602,121510733455456),(603,139103053766752),(604,106115087179830),(608,121510330736736),(609,139103053717600),(610,121510330343520),(611,139103053652064),(612,121509793472608),(613,139103053258848),(619,8154442781860312612961),(620,9298154428527721807969),(623,117111411589289),(624,13577299089739947188265),(625,12913153249393756520478),(626,140202699612256),(627,140202699579488),(628,262470491963644309505084358662),(629,140202699120736),(632,1004422578033639521),(633,1144036915529629793),(634,1144036915530088606),(635,141304291885153),(636,14131165342639391219772),(637,115154870340786686197014625),(638,1031432078150107238),(641,16845906077),(644,63144820480361631993182179440556482566),(645,141302211256416),(646,122610378874976),(647,122609573568608),(648,141302076547168),(649,1153043565163184224),(650,999920077515260000),(651,1153043565162791008),(652,9445732885816805687392),(653,141304157175905),(654,1153042464845856864),(660,9076622340864248823952),(661,15369789542),(664,15772442726),(665,15235047526),(666,9298023790596242014249),(667,1540259),(673,125908242702482),(682,500916747792812261799893371812118893150214),(683,131407344443495),(684,2760969),(685,435579043897361967101744708191226041860102),(686,13208400242012121219110),(689,128106460668006),(690,131406874599526),(691,9076870068534930620518),(692,9076870068534930358374),(693,1071984267951915110),(694,9076843043636752203878),(695,120960574849203),(696,9076870065234516426854),(700,13134568225872584286281),(701,13208364209366676987945),(704,9224389968582357172326),(707,13134644785966536532036),(715,128108474212454),(716,128108473950310),(717,128106594902118),(719,128108407095399),(720,128108406833255),(721,128106527785063),(724,531460494117494825),(733,9445881521099197046974),(736,980563363679120083354256949308),(737,208915598762044),(738,1837537374759501890),(740,1062975419295498403),(746,9224425999028509573298),(750,16913375460),(753,140200686084250),(760,609136625364764877852272533606),(761,13503584176538450182190),(762,140203773485158),(764,140203772993638),(765,131407344418919),(766,139654017663150),(768,15369314451),(770,572025879401398301),(774,7951650389209365051915210374381574),(779,1148557007496159389),(780,71335183677961896250147016),(785,15532708014095745040434),(787,1022414983290568806),(797,1031434827868741734),(802,9445732875370438467680),(803,40878568383358127486684235780257366118),(805,1661864000788856880),(806,886458768070675113715790438441),(807,15301681255),(808,17114783846),(811,16577650790),(812,16577388646),(817,16980041885),(820,238048629997628),(821,1135033004541321256),(833,9076653868811560493200),(840,29015916919841163728519174),(841,14610114065644726231046),(842,51509349569727833335590680667038547972),(856,792310641760670112782133460998),(857,139650594578558),(861,117110606291090),(863,14429610120),(870,1153061708313116862),(871,118209782218888),(873,141304359002208),(875,141304358510688),(876,141304224292960),(877,1139532208202743836),(879,141304291393633),(880,1720444884026351671),(881,16980287681),(882,262470491963644302907209203716),(883,14499438098204019703812),(884,1825580282690812405835944039596036),(885,14647012050793696116740),(886,20771581015987041608426772020129579014),(887,77379185460617603014008928),(888,7708107968794513469805570184945670),(889,427415755685924351888863156867471505408004),(890,968389382095683686),(891,139105066270805),(892,3481897),(893,3547421),(894,124825944698659113875685407),(895,8560307181928007909478),(897,3252489),(898,3350793),(899,125908377215078),(900,2760973),(901,15385134061506068627506),(903,3481959),(904,4353900011494989701149),(905,886458763938104537794700689430),(906,3481969),(907,10219793473103403728900),(908,1697925783357997097),(909,139105066983520),(910,819748051988135990),(911,14765744341),(912,3350807),(913,8744815141316982169778),(914,1076460377775333538),(915,3416349),(916,77378373745318368484974736),(920,3800322047248767049769),(921,125906699378857),(922,3252519),(923,16949360856853033301863918540675104772),(924,1031442525658071142),(925,9224480048271284650086),(927,3449129),(928,7896026215997387194513),(929,3547433),(930,3416365),(932,3481901),(933,3547437),(934,3383607),(936,3449143),(939,3383611),(940,3219781),(942,8560257634633176498278),(949,21542912104),(951,3252551),(952,3252549),(953,3318085),(954,11806208974139200823344),(956,131403519107230),(957,900808995714924616),(959,1441187618846138397),(960,756693807639068712),(961,12550701213),(962,1144003375592931454),(963,1026909785281298532),(967,9445881514498905596000),(968,1441187619047694377),(971,1062975417483550822),(972,729668911339962396),(973,9408965492959381577830),(974,3514721),(975,9408884436961980653670),(977,3088741),(978,3449189),(979,3121509),(982,1616862092127092795),(983,963859390498111574),(985,1652860646737387524),(986,140200686117008),(988,1135000025904070780),(992,864780198695960640),(993,819744202422255670),(995,69825901404201),(996,1134996176338190460),(997,128107467563177),(998,954852191243370580),(1001,3088753),(1002,125909316288644),(1005,9224218816401005355167),(1006,990909026882699396),(1008,3416445),(1009,15237848374478862467139),(1014,1148536115768516704),(1015,8781681621611203313766),(1021,76775239122699144586920038),(1025,139100435202102),(1027,837758600931737658),(1030,1135007721545760854),(1032,1112493574183149722),(1033,140200551866512),(1034,1148547113166618726),(1035,140200551833744),(1037,1139536613565079654),(1039,1148521271623344298),(1041,125908377215164),(1043,130306423800013),(1044,1148547663123529830),(1045,1071984266945257574),(1047,1441187618913230865),(1049,1144040212051148926),(1055,1148520721598988442),(1058,1031424931324412006),(1061,14020660528482568585280),(1063,1062975419631042662),(1070,1148518521568911463),(1073,106115691372688),(1076,37782916638933249178353690),(1078,1062975419899781222),(1084,999917328870736022),(1087,869295345343004774),(1090,1022603459961061694091452440631),(1097,959364587500781715),(1100,9445602263833748250781),(1103,1153042464846127200),(1105,69218936178212807294337126),(1112,9445881489759759892637),(1115,139102651064416),(1117,76775866397583089014980710),(1121,9335178527111715979421),(1122,106114751733918),(1123,9445602263832204599433),(1124,138552827412565),(1126,8781695138458540515430),(1128,206714964467753),(1130,959382182773989523),(1133,74357387276285060783947878),(1138,1396185707433091110),(1140,14294949957),(1143,9445872513898264363104),(1145,125355600715879),(1149,819750800968704165),(1151,76473192162263870943240276),(1152,1153060607123488864),(1153,9372085521654668328988),(1157,49851120914809299493349127284106493964),(1159,1031441426146467943),(1161,1891580570959126588),(1163,15369674921),(1165,94019519832167),(1170,74357719574409954863661158),(1174,968384433957970022),(1177,75566313294082264026914918),(1180,1148547110884655206),(1181,1153061708111528038),(1183,175926223028284),(1184,1441256888481423389),(1185,106115154387094),(1186,16980336853),(1187,1031445275242807497),(1189,572012682375839804),(1192,117661166739542),(1193,13208337187768711438383),(1194,886458763938104537795170590761),(1195,783720354480799876),(1196,25233784887),(1197,37783433354932895166529548),(1198,9076870066881837711462),(1199,25569443944),(1200,4612235522460361752636),(1202,1135036313546424476),(1203,1153060609606910145),(1204,8412679185043895681206),(1206,864796144299327633),(1207,139652339056725),(1208,16980598910),(1209,3547457),(1210,37783433323421443348201508),(1212,3088705),(1214,125355601207443),(1215,16980074660),(1216,1053962173263970376),(1218,3383655),(1219,125908847075529),(1220,4612122903329330618397),(1221,619035913036677177452637946002),(1223,4353886500696107647008),(1224,8744815140217403359386),(1225,120960574890117),(1226,14020088513048594620445),(1227,14765695123),(1229,1108007568553976006),(1230,1540243),(1231,886400735498763035597200613417),(1232,572013781484757033),(1233,9335178530960543547549),(1234,1108007568553975958),(1235,69827377504318),(1236,140200283398294),(1238,14362271847),(1239,3449209),(1240,2072763),(1241,3383679),(1243,3121521),(1244,1108003720128938134),(1246,37782916774043986845630496),(1248,1148557009039663292),(1249,117109935120530),(1250,1148518522239975526),(1251,11843341154166113714198),(1255,9335160516012076843110),(1256,9224480048271284650147),(1257,2023612),(1258,122606016749714),(1260,125907571646630),(1261,756693254527254568),(1262,1157564200911634496),(1263,25233899623),(1264,25233776741),(1265,12953542820),(1266,4989925902354242246334129958625316),(1269,1044961021927170212),(1270,15369470115),(1271,138550947848221),(1272,70126147164364328548991108),(1273,103366039773347),(1274,3416421),(1276,100616253915238),(1278,8449433037409314996326),(1279,9445881522747860492493),(1280,1031433178601300070),(1282,102265050898493),(1283,8560194562796574277764),(1284,9445881521099196866743),(1285,56631627382820),(1286,8560320698775009566884),(1287,37782916828102027123327024),(1288,1657380194719703105),(1290,1711436584052031547),(1291,4353900011494855540768),(1292,531481387657101348),(1293,14295793811),(1294,25234210844),(1295,1711436586065633340),(1296,1711437685778587708),(1297,855784546461098086),(1298,195719982784553),(1299,96716463916148333144834080),(1300,8781695136259517259878),(1303,1153060609606656197),(1304,77380587633865029775368294),(1305,1148536116775272598),(1306,8560320675132556468360),(1308,208915598680093),(1309,1107991623756079254),(1311,1715941283929243707),(1312,38388006945223344514359351),(1313,1053962173935091798),(1314,16980123826),(1315,16846127317),(1316,15235514581),(1317,1711436584656273473),(1318,118209782374532),(1319,68723839295543),(1320,9371770237246837391486),(1321,138001259675772),(1322,14765711573),(1323,139102651064477),(1324,9371810715761507786807),(1325,131407545745511),(1326,9224480046622352752787),(1327,1148524020133937302),(1328,15369429161),(1329,129757943210147),(1330,933444572906957731772242559012),(1331,94905178138069340432818202),(1332,9408947492306915049574),(1336,140202162528439),(1337,1396185707433091094),(1340,38387896264763852810911806),(1341,94905362591999278646181930),(1342,1441187619047350281),(1343,905316444975431782),(1344,1711437685778645052),(1345,631423777755086811763161129138),(1346,1657384043480219689),(1347,13577290084191100600337),(1348,1603340847884836900),(1350,25233973352),(1351,109961632456732),(1352,1044952225028817029),(1353,1153060609606779073),(1354,8560320698775009304709),(1356,140204713017537),(1357,11806488200064943972400),(1358,1441240395807178812),(1360,139102919499972),(1362,8560320698772056490117),(1363,1153027620230996113),(1364,11437445232199628939305),(1365,38388006945228844958187568),(1366,89464311135655545251635236),(1367,69219378841521582345830554),(1368,8412580088806843932736),(1369,1062975417483559014),(1370,1396215947962236935),(1372,1144032516946600055),(1373,7859042638813111222300),(1374,11437445230550093021225),(1376,118209782366374),(1377,14429905056),(1379,8560320698774203957381),(1380,119859250946199),(1381,108205022599511867673821254),(1382,1107989974220087459),(1383,9335106463470901100640),(1385,1612358492500041798),(1386,869298092913451057),(1387,37783433354957086570020912),(1388,9408965466568954773558),(1389,140754468700347),(1391,8781695123062290407526),(1392,15369429125),(1393,1603338648727339044),(1394,105565734117440),(1395,10921193124754260041764),(1396,140204310388907),(1398,1148518522240180368),(1399,32644797613767974040444964),(1400,17047142519),(1402,1441187618846335024),(1404,28455125096),(1405,819752450236145826),(1406,118209446625427),(1407,61146678563863869729240144123164606480),(1408,38388006927212796845719588),(1409,1130507972357013670),(1410,12953354397),(1411,14295793828),(1412,9224480020230516654212),(1413,1711436585125814331),(1414,49186790657690541945617043362850930692),(1416,959382182841344137),(1417,1711436584656052283),(1419,1139548159443697773),(1420,14020097521897922068509),(1421,1711436584387567645),(1423,15369674916),(1425,1044945626281091238),(1426,14093884498194169839678),(1427,16040419490),(1429,15302459497),(1430,25233899561),(1431,116009819480210),(1432,13577290084191100805168),(1433,118209178312864),(1435,77380661402821425928528041),(1436,9408947492308190380210),(1437,1148542164492017842),(1438,12953436321),(1439,1108007019066613958),(1440,14295916713),(1441,63475626845951724394519941797177639014),(1443,100616052564104),(1444,135254830145683),(1445,7971754542700766831703168538165252),(1446,9298154428528259072029),(1447,14362787959),(1449,108312969625746),(1450,11437733491713040113714),(1451,1711437685778513980),(1452,4353900011494989856816),(1453,1022603459961061694095210537015),(1454,1144019321196298385),(1460,109964048375872),(1461,13490266272),(1462,25233973289),(1464,1139539913710534820),(1466,100616992120976),(1467,8449410519962276364451),(1468,21542772777),(1469,77380661420849020725108880),(1470,25233760311),(1471,75564985015906321535549584),(1473,1153061708312830135),(1474,4686022464116690903081),(1475,1612358492500041766),(1476,1126015367845797990),(1477,116560850395220),(1478,519972560543174244632928595670747008188422),(1480,1135005522187026556),(1481,1053962173263904832),(1482,1333122667058069512),(1483,90673421238055629412868113),(1484,108203214751036998446268454),(1485,1720444884832018494),(1487,4685936901222000189488),(1489,454899300452196393),(1490,1148518522240180371),(1491,12617965732),(1492,1720444883556614203),(1493,1044961022799585413),(1494,14093884482798926413883),(1495,21542772791),(1496,1896084169378045988),(1497,1053962173263822902),(1498,35738087776297),(1499,13134568226422340206633),(1500,14093884482798926438459),(1502,1153060609606779037),(1503,1139539913710731452),(1504,314473646569911892749278756912),(1506,1031440325762498706),(1507,1026937827123077257),(1508,1720444884832018526),(1510,1720444883556638779),(1511,1053962173263708200),(1512,125905155538984),(1513,1112518866104737967),(1516,14093884496544901898271),(1517,10921269685947455553572),(1518,1657385143260479529),(1519,1333122667058085896),(1520,162734499242022),(1521,1657385142992019521),(1522,1603340298196131881),(1525,1148518522240229545),(1526,1540279),(1527,139100905013276),(1528,141295767789633),(1529,125908847075461),(1530,1441221704109482025),(1534,25233784931),(1536,572014331643256873),(1538,1135035763589218428),(1539,140200686051494),(1541,1697892797807820848),(1543,37782658519626954911907872),(1546,12013568054),(1547,11342626949),(1548,25502392379),(1550,1026926279431553061),(1551,25301065787),(1553,208915598770235),(1555,6088155213235491242012),(1559,4612235514761900949545),(1561,13134644787616005505065),(1563,37783433336941040001056809),(1564,1914089222240337968),(1565,37783433363966486458630192),(1566,38388006954238243303292976),(1569,1130538761300140230),(1570,869298644414054428),(1573,14499438109751106387972),(1574,3800484172986323378212),(1575,56631627276329),(1576,118211795796151),(1577,1026937827123331237),(1580,15704875175),(1581,9224227824150619857043),(1582,7822243735055235055700),(1585,2535603293493341052535310234648626),(1586,1135009372893569078),(1589,15369470121),(1590,14765695155),(1591,1026937826451808388),(1592,1333091880732508196),(1593,9335119980317432561722),(1596,9445602263832808652945),(1597,38388006945207401595723824),(1599,13577299087540454031401),(1601,12617924645),(1602,117112082866309),(1603,851272692442398748),(1607,89466414285183267916554278),(1608,1441220604597878832),(1609,7221052862712165347956814435360866),(1610,1333122667527872519),(1611,1878070871991353404),(1613,37783433323418694569132080),(1614,1130529414847176891),(1616,1711436585126092892),(1617,13134635782615975370820),(1619,94905178124557991190700058),(1623,1657394488773746753),(1624,12013568058),(1626,117659959181448),(1628,25233776681),(1630,13490167953),(1631,15369314365),(1632,130306893586637),(1633,1302664),(1634,1891571224103485488),(1636,572025879401398332),(1637,1044928033423917201),(1638,110512596828297),(1641,1603372185442639973),(1642,9445602263834016800944),(1644,12953510045),(1645,116561118134321),(1646,117660629778481),(1647,1711437685778587713),(1648,139100973129882),(1650,38388006954236044078710832),(1652,12617851043),(1653,1144007225158811774),(1655,208915733127233),(1657,619044377030187124733630783666),(1658,4612235514213554421796),(1659,1458213),(1660,1441187619047546909),(1661,8560154036998541459620),(1662,1343635),(1663,15385147564608570490921),(1664,1026937827123331204),(1665,527425929953274229507226353724),(1669,633901773896685379813031510194),(1670,93699683926294667008131127),(1672,138551887888469),(1673,4686036001857164771376),(1674,138554506059980),(1675,122060220711091),(1676,13577938670708035747905),(1677,572025879132938300),(1678,9445872513899741094076),(1679,4612235516962534817847),(1680,1107991623756079270),(1682,1112518865903722660),(1683,1657385143259897873),(1685,114912388489360),(1687,5071189253408354293524805956468892),(1688,4686036001307274739760),(1689,125908377288905),(1690,900812295256481924),(1692,13208400242012188368963),(1693,11946762373),(1694,1144036915731415198),(1697,8080529691580627828893),(1698,37783433323407697774977036),(1699,1031445275242553477),(1700,3080295),(1701,109964048474176),(1703,125908377215145),(1704,139101174309027),(1705,1540283),(1706,8117486230120816656516),(1707,1053967671761666148),(1708,1711436585864364092),(1709,1153060609606656188),(1710,13134644787616005259300),(1713,463926292661215268),(1714,1396170314471628838),(1716,139104060407995),(1718,14429962423),(1719,59380540940324),(1720,1441187619047448593),(1722,8412674679794329755785),(1723,110511657238673),(1725,125908377288837),(1726,69827377799228),(1727,11437445230550092947478),(1728,1441256888481579056),(1729,69827377463337),(1730,855786196063404090),(1731,1532061),(1732,125906699305093),(1733,11806353092076055748637),(1734,118210252169394),(1738,1499300),(1740,37783433336941040001097769),(1741,4612235522460093292604),(1742,125906699198504),(1743,139103590375464),(1745,1441187619047702569),(1746,1441220604597878825),(1748,125908511531209),(1751,900812295524974729),(1755,9224444023324234522794),(1756,76473782453557430646997056),(1757,11342708881),(1759,1441255788969967657),(1760,118208238706824),(1761,1499197),(1762,1441187618913329184),(1764,911225422741639634535168999440),(1765,837769594772398143),(1766,1657393389731905584),(1767,1603340847951945795),(1769,16980074679),(1772,10847144907794861588519),(1773,963863240063991894),(1774,954856040809250900),(1775,954860988880011348),(1776,864784048261840960),(1779,195719982784548),(1780,1441187617638187037),(1781,1441205211434917917),(1782,14429905074),(1783,12282126472),(1784,117661972045908),(1786,1761463),(1787,117659019255848),(1788,4685936901222000189481),(1789,117660629868608),(1790,9298154421375527026716),(1793,207266465685564),(1794,105565397983296),(1795,29017208385604196312883204),(1796,9297978736455878959163),(1797,116561655111764),(1798,1153060607593251003),(1799,116560447152182),(1800,1891572323615285313),(1802,1540133),(1803,1333091880732508168),(1804,6004246906456364983595830488465417),(1806,4353900011493580341277),(1807,162738995732487),(1808,1603350193599184932),(1809,28253872169),(1810,7084410014100092207265),(1811,122060220711071),(1812,8818408463377465000094),(1813,109963377385526),(1815,206716105695273),(1816,109962437861416),(1817,1441220604597821487),(1818,6913040420),(1819,138551887888481),(1820,135252682399910),(1822,61146678563865986087186138034604310534),(1825,1711436585126035485),(1826,208915598639133),(1828,532378596804780461578703880252),(1830,864795044853841948),(1832,76473782516625423455584434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2482633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176415482071051 0x12fc26983d10082 0x56407142078096 0x23ac39c81cd01a6) (w 0x220423a847d122a 0x20643ef874d02d2 0x1a2c3f289af1196 0x127403a82d30cce)) (q (w 0x176436f86a080eb 0x134c17982070082 0x247402584cb097e 0x2be203ac33d00ea) (w 0xfc403642a98c82 0x1c540f082190c22 0xbf415486f90e92 0x92c16782fb0682))) (q (q (w 0x1c24216406d8b22 0xfc423b847500be 0x7843088083002a 0x1d1439f87150432) (w 0x1b43b187650ece 0x562c8824b059e 0x1d8c4fa8bfd0a7d 0x32d202fc765135e)) (q (w 0x2eca036ca55132e 0x1422041c4c1096a 0x356430483ed0452 0x1f443eb87e10e2a) (w 0xb741a4812b0b9e 0xaee33884aa8553 0xbee1c187710821 0x11c217ec2ef051d)))) (q (q (q (w 0x321eac657087a 0x10460258bbf1186 0x18e2238c6531671 0x2672255c2730cb2) (w 0x12bc72244d585da 0x10fc25a89468a0b 0x14fe6fa8af08a5b 0x314c0748d75160d)) (q (w 0x13c4318d8c8e13 0x1cae0b98ac28e1b 0x14fe320853f1251 0x135a3a4c5910cba) (w 0xba46b480ff07a2 0x24542f288cc8e9f 0x1d5625b80408ea7 0x1d7e25b84c700d5))) (q (q (w 0x48e34080fb0245 0xb343b6c6db0d45 0x18f43b5834119f2 0x91c02582590b22) (w 0x151c4bf47719166 0x195c5a4477d9ad2 0x142c22e8477122a 0x17645b886a10346)) (q (w 0x1df4263875f072a 0x226c13a82e91b12 0x12c2c888b31802 0x23ac23e859711d6) (w 0x19641fd450b8b2e 0x194c27386ca87f7 0x1df64af8b1a8ebf 0x1eae36384e50081))))) (q (q (q (q (w 0xf3a3ddc9ed0f99 0x24721e7c27505c6 0x174c6b747c585de 0x276455289f08fff) (w 0x202e29581a70b32 0x208648e82ef1715 0x226c44080ad12b1 0x2064465827504e6)) (q (w 0x190c53289589087 0x1a8c6ad875490c3 0x1db23aac6710da6 0x1184278476d8da6) (w 0x1b1c47d8a691272 0xcbc19682070bbe 0x1a843518d5b1a16 0x21943288677091e))) (q (q (w 0x1d2c10b811a840f 0x2df44c787d90292 0xcac15e88810c86 0x85e2e581f505ee) (w 0x44c231802301c1 0x338436889570892 0xa340c8821718b6 0x29a448c81ff19b6)) (q (w 0x1041e885f51052 0xcf434b84bf09a6 0x19dc423865104ea 0x23ec3234113923a) (w 0x28445c588eb051a 0x22045be87d70e2a 0x246440f832d016e 0x16cc53487231322)))) (q (q (q (w 0x1db432882750bb2 0x247408986770d4a 0x8d40398202816f 0x247433b82750592) (w 0xb34167889b05ba 0x2de71a80b680e7 0x10240378bed0672 0xf440c880271232)) (q (w 0x1cc4c886a1051a 0xb2411a833d0212 0xb7448e867704ea 0x1ce16682cf1136) (w 0xb3403980950835 0x9d416e891d0cee 0x2da039c2cf1136 0x1c40ac40958212))) (q (q (w 0x81a05bc2cd0236 0x220419c8095189e 0x1b6c0378071067a 0x9d414681910212) (w 0xf941e88919123a 0x44e48e866310ca 0x246205bc073016d 0x44c5de8bbf012a)) (q (w 0xa340c880610082 0x42416e891d0422 0x56407d82af059a 0xce413a867d016e) (w 0x186038806f067a 0x1cc05b841b01b1 0x1ce07d8d430d02 0xf1204ac35916f9)))))) (q (q (q (q (q (w 0x184c30d830f0f46 0x171c5d887e50d0e 0x36631e8b24816f 0x22cc440835912b1) (w 0x2064465831d0656 0xb0c57486cc81f7 0x2cfa089c67d0d96 0x16920acc6570742)) (q (w 0x5e43e641ff8742 0x81e31a827904ee 0x14f4544851f0955 0x8d63218880842f) (w 0x139c23342bd8cba 0xce61d18566865f 0x356c2ef83e509ad 0x10264b882bb1532))) (q (q (w 0x25e04b897d020d 0xd8419387b5118a 0x41e0b28b051162 0x102648f84091239) (w 0x11d44408a711229 0x30643f289af16fa 0x246448f81070812 0xe46bb4107855e)) (q (w 0x1026139887f01a6 0x24542048b7d1101 0x13ec23a89af11d6 0x172c60c87e508fa) (w 0x102631e866d0d52 0x4bc15980ef0aa9 0xcdc3ad87bf0fe6 0x172c134830d170a)))) (q (q (q (w 0xb5431e866d0b0a 0x2fb4440441b849e 0x102441088650836 0x102648c88191196) (w 0x9cc44c809710fd 0x5941b08365160a 0x1ca40f480de812f 0xa7404b8b5d04c6)) (q (w 0xd840c88241045e 0x211c0b28b0506ca 0x172c08386a90812 0x220204bc2af1232) (w 0x6446ee88610216 0x41e23f891d051e 0x1d946b682f70f21 0x2e8c19b89151102))) (q (q (w 0x41c432819b002a 0xb3c2c285cb108e 0x74c5bc8de8820f 0x91c48f810702a6) (w 0x25e48c80971166 0xbdc085cd6d1229 0x9cc4f28cf90c82 0x35bc44087650ca2)) (q (w 0x21940cd8ba3066e 0x172c1238b8b123e 0x247a0e9c9190b0a 0x246408381e9848e) (w 0xa7617f894a820f 0x18fc5114409859e 0x26bc19b865d10ca 0x41a20dc2730b0a))))) (q (q (q (q (w 0x2192083c8b303a6 0x1d5449d8c4f00ce 0x6c1d9821280cf 0x7842a086110116) (w 0x74e2e5819b049e 0xd7c1b081611189 0x1d0c4fa81d28767 0xcdc3ec87d10f7e)) (q (w 0x118e2c28a8d03a7 0x19c2d68a091101 0x247c4b88a990eaa 0x24741d9886508c6) (w 0x19c10e8c1880cf 0x19e1d988650336 0x87616b86671a3d 0x74e2c281d30cb9))) (q (q (w 0x123e07680ef0dc9 0x2edc27486fd0f41 0x123c653861b0cde 0x17402d81f903ee) (w 0x1d6c3a38219042a 0x134e16a82690336 0x150400d80c50d29 0x1d443d281e10532)) (q (w 0x139c48a84d30e7e 0x1db42d385ad0d8e 0x24744b88a990eaa 0x190c6278651043a) (w 0x1ed4440808104d2 0x232c231891f0646 0xbdc2c285cb1032 0x41c127819b00ce)))) (q (q (q (w 0x3322269c919012e 0x247c2c285cb05ae 0xd9227dc8651042 0xc9c3da88c502ea) (w 0x19c269886509f6 0x19e48c8097020e 0x25e1918d1f1101 0x41e33385850b96)) (q (w 0x24740838cc9123d 0xb342c285cb05de 0x7245608914820f 0x220431f864104e6) (w 0x1d944d789590cba 0x6bc66544d38682 0xeac1d48b990b3e 0x18440c8819d0426))) (q (q (w 0x27d438a8a890a76 0x1f3c3e887d7130a 0x18fc04085850b96 0x336c26940818a42) (w 0x161417b81071166 0x219403382cd1232 0x18fc04089de820f 0x22041398a2315da)) (q (w 0x102448f84d305f2 0x24642c288b319b6 0x41c4328067059a 0x258420d82348103) (w 0x30643f285850b96 0x204177891d0cce 0x19c1668919020e 0x41e23a810a8103))))))) (q (q (q (q (q (q (w 0x20423a8df51229 0x42e3e288b28103 0x25cc3f0807d1832 0x377a11ac7d90fa2) (w 0xeae02980e5019a 0x22043218235061d 0x20603389190102 0x172c5d1821d0215)) (q (w 0x41c109410b8b0a 0x150443483b105ee 0x148c29287a5091e 0x17402c805b0c42) (w 0x351461b8c2f0fca 0x211c48e86671832 0x206446582ed05de 0x66c16685850b96))) (q (q (w 0x84e0858881049e 0x24742f289710d91 0x1e4460c860905ee 0x247c3b287e50f7e) (w 0x35bc20483370cb2 0x42c44082131166 0x19c040819b049e 0x19e48c85850b96)) (q (w 0x8dc41f80b113a9 0x2e0c32a89a9166e 0x9d45118d31123e 0xcac4d3891e8103) (w 0x6c4432808105ee 0xb8c48e88b319b6 0x246416682e905ce 0x288a040c0671136)))) (q (q (q (w 0x2c613a832b06aa 0x337c085c9b11239 0x247c54687d10fc2 0x226c48c85850162) (w 0x2c6459808100ce 0x18242f28b8303d1 0x2c443283370f7e 0x16142e588b319b6)) (q (w 0x2c6033889b1232 0x8b448f87c700ed 0x23141318b8310ca 0xd841cc80a10ef2) (w 0x204058831719aa 0x206033889b1232 0x186c1c187590c19 0x109c211842b0036))) (q (q (w 0x18440f08bb70a82 0x1fcc189874313ea 0x1f3c3ec87d10f7e 0x172c2318a8d066e) (w 0x2c6127819b0b0a 0x17cc1c187730f6d 0x150421384230036 0x18240f0821f17ca)) (q (w 0x1efc3a189f50c22 0xcdc0e987d90fa2 0x190c2c285cb12b2 0x6c6627824f0336) (w 0x84e40c81e98162 0x8d6171831d0765 0xd0416d8061108d 0x2472030c2f71026))))) (q (q (q (q (w 0xb3417483410552 0x25643ec89731716 0x232c11a88b319b6 0x84c43285851032) (w 0x25445942359102 0xb9c171891d108e 0xc4e40c88cb05d2 0x350c0a085bb09e1)) (q (w 0x211c08982c50bca 0x1c5424c80610c12 0x25643ec87d712e6 0x19f4440827504a6) (w 0xd7c0a088c480c3 0x22cc2f1831d0226 0x16142e5823500c2 0xc4c109886504ea))) (q (q (w 0x33a408e40619102 0x1f6c09a867f0582 0x9d41af8361118a 0x211c302810a8227) (w 0x91c459410b82b6 0x2194030891f0216 0x226c04088810426 0x24642e5858500ce)) (q (w 0x19e263869e80c3 0x145c040c3fd0001 0x66c1258c4c8217 0x4d60b380e8823b) (w 0x29fc67e81c30f99 0x56e29581a702f2 0x84e02582e90d41 0x129a11ac2e31135)))) (q (q (q (w 0x3743e642c18b8a 0xbe43984313933a 0x199c16b8c2e8707 0xc4e4f683128733) (w 0x3a4661822d03f9 0x154401280f11016 0x3c62958599034e 0x11f40fec15b11d5)) (q (w 0xfb450b43b380c2 0xb744ac864306b2 0x1d9c0fd8c3887db 0x247c49d82f71b4a) (w 0x164412782dd1992 0x7ee2e783b310ca 0x13c4158def0f99 0x21fc57085e50b2e))) (q (q (w 0x220461d88eb04e6 0x87433382d7084e 0x22cc1e7889b0732 0x93c03085cf03f6) (w 0x7ee1d988650b22 0x1a7c35082f309ad 0x7ec48e804b0bb2 0x7ee03083db07ca)) (q (w 0x22ec0208b3f0025 0x195c1d085971036 0x11d423e891511d6 0x7ec030852b05e6) (w 0x24540ac88ea8027 0x356c020847508fa 0x18402580130d46 0xf3c44d401383f6)))))) (q (q (q (q (q (w 0x3364440821d03f7 0x24742e785910837 0x1841d988650026 0x271410e8880894f) (w 0x247c6c38cbd1136 0x22cc42182dd1992 0x23ac2e78591094e 0x2194009891d08fa)) (q (w 0x1d4c30444a78766 0x28e43f3871508ea 0x23ac2cb84a7108e 0x4c48e85cf08fa) (w 0xecc432824f0b22 0x2cb2009c0610a56 0x165c46689150c82 0x1942f943b38a56))) (q (q (w 0xf4c3c487b7085a 0x170c15b8a8108da 0xecc3e887e1094a 0x232c19f86090bca) (w 0xb842c8824f0752 0x26bc6ac8b2c8767 0xecc3de87bf0fc2 0xece009806105c2)) (q (w 0xe8459d88150081 0x190448f8273122a 0x256432e8a8d1102 0x57c714446d8b22) (w 0x145c36586c705d2 0x12dc27287551526 0x129e030804b07ca 0x176435082b5109d)))) (q (q (q (w 0x14ac23642b58096 0xecc48e881b0b2e 0x22ca236c061108e 0x1a8444d82ef17ea) (w 0x134e030804b0426 0x22cc1748bf51135 0x10425b8a930d46 0x18402584d30bb2)) (q (w 0x194415a87aa89a7 0x18242f284d3123e 0x1f643eb89730e2a 0x2474025881b08da) (w 0x211c00980610766 0x1dc21d9c591049e 0x22cc15a891f05fe 0x226c25b82ef0082))) (q (q (w 0x12c109869f0d42 0x16fc2e7886d123a 0xad603080130766 0x18415a815b10c9) (w 0x10943158d3a856b 0xd0444d87610cda 0x1a8c18282db05d2 0x12dc44088b319b6)) (q (w 0x17640208a6105fa 0x166455989f11462 0x211c009852b034e 0xece030804b056a) (w 0x22cc1748c011135 0x12c2c78a930d46 0xbbc285446d80c2 0x1042ec86190d42))))) (q (q (q (q (w 0x219423684c7096e 0x184295804b0766 0xece15a88eb0026 0x11b62e782e1047d) (w 0x211c31e83b3123a 0xece15a88eb0b1e 0x197c44d80fb0ebd 0x190c2e78961043a)) (q (w 0x176c03340fb85c2 0x129c36385f50082 0x220407d891d0096 0x139c475858f108e) (w 0x4c1d9891f0ca2 0x3ee6fa8061056a 0x23ac07d84771229 0x1b6c5de40fb856a))) (q (q (w 0x245215ac1090096 0x150c4328445002a 0xa2c44d8191034e 0x22cc42186391b0e) (w 0x562e781090a56 0x5600a82ed0625 0x3ec15a891d0b1e 0xece32880610026)) (q (w 0x3ec15a80151239 0x5603086510026 0x13ac28e816b00fd 0x16b440a86c7076e) (w 0x2acc2a884030bc2 0x164443281a70f3e 0xecc4758597002a 0x3ec15a852b0ca2)))) (q (q (q (w 0x219200ac0610026 0x5ae2c8858f03fa 0x33220fec5cf0835 0x173c0fe88b305ba) (w 0x3ec15a891d02d6 0x5448f80610026 0x7f666c82bc802b 0x220443285e507f5)) (q (w 0x336c1de80751876 0x25cc4d781fd1166 0x30640b587eb0fca 0xf4444d866705ae) (w 0x371203ac91d0b9e 0x22041fd8865079a 0x1f944b989af12b2 0x1a242f2841f0fd6))) (q (q (w 0x336c16e8c3b15ae 0x5ac48e85cf1166 0xad403a80150cbe 0x140c030801301f6) (w 0x3ec15a8075002a 0x1472009c0610026 0xf3c0304015883e 0x226c00a839880eb)) (q (w 0x5cc009857d00ea 0x247c1918106802b 0xb5c10e8aab1102 0x7ec12785cf0afa) (w 0x211a03ac01300c2 0x1f443f08e4507a2 0x258207dc49d0cba 0x3ec44d866705ae)))))))) (q (q (q (q (q (q (q (w 0x15f40308075002a 0x562e780130c7e 0x1d62ab878f1189 0x1d407dc17306c5) (w 0x1f944d781fd12ca 0x69c4f1889b1832 0x4c2be801510ca 0x15f404b868500c2)) (q (w 0x226c3338cbf0b9e 0x5443281a713c6 0x3ea03ac01300c2 0x2aac5d4824105ee) (w 0x32fc2e78075123e 0x226c60c87df1366 0x5443281a713c6 0x1d603080130afa))) (q (q (w 0x181c26e841f0a25 0x23aa04bc5eb1792 0xd8c23b87b50862 0x3ee273850f122a) (w 0x3ec05187b50d99 0x184430382410bca 0x25c48f889f083e 0x199c2e7857d00ea)) (q (w 0x1f9c38a87df1366 0x69c4f1889b1832 0x4c030801510ca 0x245410383aa80eb) (w 0x1d423e847511d6 0x18400a8865034e 0x1d61778312802b 0x560308015123a)))) (q (q (q (w 0x28bc26b87ed0891 0x172424685a30772 0x68c42e869f14c6 0x9cc32a852f0c72) (w 0xcc452d40978096 0x10403486cb0d8e 0x14bc04b85d90bb6 0x195442e8ae10f9a)) (q (w 0x37e4440891f04e6 0x22cc00988650706 0xbcc166804b002a 0x18418982e91136) (w 0xf6c1ca8b7080d3 0x24542738468812f 0x23ac1d2847708fa 0xa640d780c113b2))) (q (q (w 0x1d8448f874d052e 0x3f413482f9173e 0x226c0348a611102 0xb3417982e9108e) (w 0x4c31f80610626 0x18600a88b319b6 0x1f644b982a91921 0x18448e80698cba)) (q (w 0x18fc00a88b319b6 0x206446580130afa 0x211406589fc8027 0x3ee261869e80c3) (w 0x202a083c0cb1285 0x26bc14b89df035e 0x1f43b087650e9a 0x22fc17c844b15e2))))) (q (q (q (q (w 0x223413486b305de 0x5ae0ea8d9f114e 0x18d413b8a950f09 0x7ee30081a70516) (w 0x1e1400280531469 0x7ec48f816b15c2 0x23da002c601034e 0x24a20b5c59d08f6)) (q (w 0xd2c23c84730dde 0x7cc03e88bf06ae 0x23dc3f5805312e6 0x1acc0d3847b1832) (w 0x33ea0fdc88d02d6 0x6fc1ac89df0386 0x214c45f87850a5e 0x9d46c389e31a76))) (q (q (w 0x238c41881fb114e 0x22340b58601034e 0x5ac00241bf95e2 0x28d402989f0800b) (w 0x6fc57087850a5e 0x112c0b58005127a 0x247a002c601034e 0x160d38005163e)) (q (w 0x24dc3338af11b35 0x365435982cd000a 0x15cc1458275114e 0xbbc10488be82d7) (w 0x1449b816b127a 0x229c6ca888d0d66 0x289a0b5c28b04ea 0xa5c3a68761052a)))) (q (q (q (w 0x330c46241bf85f2 0x9040d781bf117e 0x5ac0f981ef15e2 0x22344538785008e) (w 0x3654133827504ee 0x1acc1668cfd0516 0x6fe1d48c5282d7 0x3a4494847502e5)) (q (w 0x5ac67580e5019a 0x140df88f700a6 0x24f20dfc16b1682 0x214c0bb84c3012a) (w 0x265c07481170072 0x20c402980e50192 0x5ac67586b311c6 0x6fc45f8005126e))) (q (q (w 0x2d04629888d15e2 0x326194800502d6 0x72449482731581 0x5ae31f864115e2) (w 0x3240dfc47b123d 0x7ee17786b283df 0x7f60028585126d 0x1b3c06980390a51)) (q (w 0x7f40b5895e840f 0x4d442984af1c86 0x7bc47b805308f2 0x24dc2e980c9123e) (w 0x52450b4005800a 0x7f40b580e90413 0x14c09a885305b6 0x23dc48f847904a6)))))) (q (q (q (q (q (w 0x7ec45f80c903de 0x324a002c005127a 0x1542064c41f0bfe 0x4d60d3838b0a56) (w 0x33ea0b5caf10cb9 0x1034220823111b6 0x72449983fb0b32 0x167450641ef8cb2)) (q (w 0x7f659e80e883f7 0x26743c281ab1609 0x240c6dc429593da 0xaf62f9860a856b) (w 0x20da1a5c27914b9 0xbbc44743838972 0x6a40bc439585d2 0x25fc17e888e82f3))) (q (q (w 0x2a5456f83e08353 0x223a1ccc52b0b32 0xb8c72643ab988a 0x361c41a43ab8756) (w 0x8d445943b390ae 0xede29a883a846b 0x15ac2b388fb1a49 0x380c50e43bd8a56)) (q (w 0xf3e6a98838879b 0xf3416b83cd059a 0x309c17e43cd90a2 0xbbc4ce88351aa2) (w 0xcec0a180e2881b 0xd841b2822f1362 0xa4417781730db2 0x106e1e684750d52)))) (q (q (q (w 0x20e2234c031108d 0x36fc14682750f22 0x130c4cb44a7860a 0x11a622e846909a7) (w 0xac12384c308ad 0x2514123402b8356 0x2c0bf81a31316 0x9d433b802b08d2)) (q (w 0x36fc2538bf51072 0x25cc18283cd08ea 0x106c41d8a1d0fb2 0x19b413481268057) (w 0x25fc16688390d62 0xc143fc819f19d2 0xa3c1668438824f 0x239411186e1044e))) (q (q (w 0xc143fc897f1072 0x309c2698246844f 0x20d40938227034e 0x1d5c4d989730056) (w 0x28743e787d90e9a 0x11d41e6841b1076 0x193c3ae8b2a8057 0x70c37f41278ae6)) (q (w 0xe341b942278a66 0x90c207438d8882 0x10c4000424384a2 0x205c3af425182e2) (w 0x38921e6c4e704a2 0x106e40b8813047a 0x145a218c17100fd 0x1d7c36380a30836))))) (q (q (q (q (w 0x12c12340a38ca6 0xdca20dc44b0dee 0x57c03f44398882 0x194c197415f82e2) (w 0x9cc43f432f887a 0xdd42fe892488d3 0x694560832307c6 0x9cc5118107033e)) (q (w 0x72432c846900e2 0x7ac0268468894f 0xaae0e482ab094e 0x39a253c48b09e1) (w 0x9bc37944fb80a6 0x13443182a28a07 0xf9a0f2cd9503ca 0xf8c1f083d709b2))) (q (q (w 0x144e0b980e88a17 0x365419481071bb9 0x14a627a8514820f 0x14d63bd84770f5d) (w 0x41e08384790a25 0x32c01180530a69 0x365408381e501a6 0x3a2083cd95033e)) (q (w 0x2bb20f2ccc30862 0x11c02687af04fa 0x14d619482468863 0x41c45a892914c2) (w 0x35c30087ae8aab 0x7ac05080e88aaf 0x7040d0843115da 0x15542ab800b04fa)))) (q (q (q (w 0x14c1d383c68863 0x29fc1a68dda878f 0x155432a83c70392 0x155e0b880e8878f) (w 0x2bb402688ed08fa 0xf1e1e382730aaa 0x24942f2864b17c5 0x9cc511862705ee)) (q (w 0x155432a81c9069a 0x10c449183c70ae6 0x16960838cdd116a 0x376c0f580a50785) (w 0x167c02987cb15da 0xd341e384310b4a 0xb22e2c5550caa 0x37bc1e187af0132))) (q (q (w 0x2bb42e281c103ce 0x16942cf805304e6 0x10c41e387cb0aaa 0x155413f8ba4805b) (w 0x79c69d836e83cf 0x3652016c273005a 0x249a016c02d033e 0xb3c44e82dd1362)) (q (w 0xb608388b5005a 0x29320b8c17101cd 0x37b401680d3182e 0x186c159402d805a) (w 0x18a434141e78c42 0x1dac1a143c38c6e 0xa9c0e88658878f 0x4e407144318546))))))) (q (q (q (q (q (q (w 0x1e4139828b0862 0x9cc04d40cf819e 0xe601c81768137 0x2b0410382391999) (w 0x4e6139865b1ada 0x8e403f8ccd02e1 0x4e44b741718542 0x33c29f847b11ee)) (q (w 0x115c1bb8a188273 0x1ffc49e84750986 0x24a4320828b0322 0x229a11cc2731bda) (w 0x64414482e913ca 0x19646f689290c82 0x68c49b858d0472 0x1d2211cc2730516))) (q (q (w 0x163411c893d063e 0xb3414581a3126e 0xa8a11cc2730512 0x24dc0d78ae114a2) (w 0x23da150ccff03b2 0x16542c189370e0e 0xbdc15042a38b1a 0x25cc3e8824b1b4a)) (q (w 0xb343a487d90e86 0x2d4c22b42a18322 0x24f423a84d30986 0x24a411c82a30542) (w 0x247c1448ded0516 0x4e613988710272 0x8e647687071245 0x32150c3a30ae1)))) (q (q (q (w 0x26a151c5db0bb2 0x68c56c831f8196 0x9cc145829115c2 0x1a8a218c6710caa) (w 0x2314028453f8da6 0x3062028c32110c6 0x16740f94555947e 0x1f7c241868c8b4b)) (q (w 0x120e3ad87570c46 0xacc242848918c5 0x9a428144838906 0x1d22242c05b00b2) (w 0x130c224448996da 0x61449c8461094e 0x8040c5800b0f36 0x17d441486c7028e))) (q (q (w 0x19cc1f286511276 0x514279400b8d3a 0x51e1d086f51336 0x7ea0c2c577078d) (w 0x166c113418b8a5e 0x80619582ac83f7 0x130c228838d08ad 0x9cc597828a844f)) (q (w 0x1b6447742ad8882 0x51e21e8146871b 0x1460e4859b00a1 0xd7a224c13700fd) (w 0x34f428e42818502 0xc8443180a504a2 0x1cac1b083650646 0x333436740a582e6))))) (q (q (q (q (w 0x1186025873a8643 0x552281c04b0d45 0x160c4cf415584da 0x9040ef45c58c86) (w 0x1d3455480ac8b93 0x9b405540ad8f9e 0x5c00e81dc8157 0x7636989fe802f)) (q (w 0x2d4a0eec735081d 0x9b6674828f09aa 0x197226ac5b90ae1 0x14fa2dcc643015a) (w 0x31b44e1453f8996 0x169602985a48bc7 0x190c4b085cd0dd9 0x173633382f904d2))) (q (q (w 0x35922ffce191c2d 0x1d344a981b90602 0x94440941b9930a 0x182e1ac8b2c8c0f) (w 0x328a306c7431c2d 0x16143e8896113ea 0x51a30cc30f0b8e 0x129c36641478cae)) (q (w 0x16ee03c83250b76 0x125c0a0c14109e1 0x7f602781fc892f 0x36a278c6d91201) (w 0x1ed2311c441087a 0x189e273875f0c8a 0x177a323c1c71645 0x18b429886a11ab6)))) (q (q (q (w 0x19fe64e8cf28c97 0xf9c26888270d4d 0xe3431786730cea 0x291a340c4d10db2) (w 0x25145c9468789a2 0x1a364d184d11982 0x1a32214c4290c21 0x2cbc146468d8d0e)) (q (w 0x1a5622a856f0882 0xe5c0d28c6d0519 0x22e423188590d2a 0x22fc34683db177e) (w 0xea434086870a7e 0x2efc5c9439789a2 0x12c45043db9186 0x3c1b946818cee))) (q (q (w 0x2efc55084550822 0x7aa208c4d1093e 0x9b434a4687838e 0xa3413b87dc84db) (w 0x35541c8854b01f2 0x2efc461849f0822 0x3e602589a309a2 0xe5e179847d072d)) (q (w 0x2e2a208c6731a39 0x1a36459849f85e2 0x140c461841111fd 0xcdc66246958096) (w 0x1b64213824f0b96 0x21942ca8919002a 0x1a5423e86d88d2f 0x22cc178868d0d2e)))))) (q (q (q (q (q (w 0xf4444d4397872e 0x336444087fb1342 0x247c36c8475122a 0x2e2c45988650daa) (w 0xf4645982f111d6 0x17bc211801b0e6d 0x182430881e10a82 0x66c0588be1032a)) (q (w 0x206424f8865049e 0x1f643a185850b96 0x1f5c38a87d113ea 0x247c31e86d9061e) (w 0x385454444238daa 0xc3c3e889f50846 0x18f41e889190b96 0x22cc17886d5123e))) (q (q (w 0x564598397002a 0x13441e8ca551bf5 0x336425c4423802a 0x12e60d88870893f) (w 0x2074058468d926e 0x1a3423a892310ce 0x108c30b826d093e 0x5426880f914aa)) (q (w 0x1a5612a8a868d1b 0x13c4268852d07b5 0x118c42c43db8e36 0x22e41138ce90d2f) (w 0x1c6c3b682b507b6 0x54084868d09e2 0x9b4058885e856b 0x23dc40784d1093e)))) (q (q (q (w 0x22b407c88f10c2e 0xbcc00a8397056a 0x11441568696802b 0x216207cc3d113ba) (w 0x21d40f484511682 0x3e634d880901f2 0x22b2136c66d0621 0x154c45a838b08ee)) (q (w 0x18cc21e84410a86 0x13545bb42b588a2 0xf8c1d185a30396 0x154c1c8838b0726) (w 0x110421f85430a9e 0x9cc3198629087a 0x1a6434d82b48623 0x39207cc0f91172))) (q (q (w 0x3ea15ac0e31a6a 0xe5e02588ad08fa 0x17642ed871f1725 0x3e434f43d18d3a) (w 0x11042a1855287b7 0xf441c58d330c66 0xf4434d8396893f 0x12c22583db093e)) (q (w 0x1114238439787a2 0x329c137848e87a3 0x21521edc2d50cda 0x2192238c88b016a) (w 0x21bc433883514ae 0x83c1068a88893f 0x83e401888a841b 0x31637580c5081d))))) (q (q (q (q (w 0x2d6a206c1d50819 0x309c147440f887a 0x26bc50e44d5933a 0x287c30bc7e509e3) (w 0x1034428866705ae 0xdfc21b440d909a 0x13521bdc52106f6 0xd8221bc1d519d2)) (q (w 0x135617781730db2 0x177a346c36f0aa1 0x19145bd469787c6 0xc5637383148c8b) (w 0x26f2303c6070d95 0x1d8234cc4a902a6 0x182234ec2490372 0x1fd44fa8715041a))) (q (q (w 0xc3453d420d8fe2 0x1f3c4ac46b184d2 0x13a42f28d268d67 0x128c17b83030da2) (w 0x32441a485c30526 0x25cc3f087151c66 0xb743ec87d10fae 0x90a367c2530b9e)) (q (w 0x120421d41338266 0x2d5c1a18bd90bae 0x198411f80d91536 0x26cc16e8643060a) (w 0x1f843ec89730f9e 0x1b5c1b140d98fa2 0x1f4c598423f82e6 0x301426580bc8487)))) (q (q (q (w 0x10ec2638dfc8877 0x39144db8dcc8877 0x26dc34744818b22 0x344a2ebc5cf067e) (w 0xb042ad46e5849e 0xb742e182250cca 0x19ec2728644844b 0x341b842c18dae)) (q (w 0x15a22adc00f000e 0x195c2d6857103fe 0x10f438441ff8a62 0x139c051464582e6) (w 0x199626186a48147 0x62a376c2e119fd 0x110421c83a311b6 0xcdc708418b887a))) (q (q (w 0x6ac2cb8ac68ddf 0xb4e16985cc8de7 0x17361298585142d 0x2c3237bc5cb1509) (w 0x6bc09046fd837a 0x1d344d988e50d5a 0x26844ac83a10f9e 0x5043684121861a)) (q (w 0xb1416182371506 0x1cc62df8bdc8283 0x5c0558717017d 0x10b420a878c802f) (w 0x1be43eb89588157 0x1be63a686b2817f 0xe9238bc6d30025 0x10f432989b91a66))))))))) (q (q (q (q (q (q (q (q (w 0x5743bc85ba8e6f 0xaec1b0835f167a 0xaee33886d505de 0x2c14183819117b5) (w 0x1c54398430785da 0xfc2e445bb8fae 0x17fa2e4c0df06ba 0xe7c21587770e0a)) (q (w 0x1f5c38a8c7f0c1e 0x11d40da858312b2 0xd4180841504ae 0x11d41cf87770606) (w 0x160c37c403588fa 0x1f643a1803484af 0xd62c186430cba 0x190c01a83ff0ac1))) (q (q (w 0x1aca01ac1b50b06 0x95c01a8955130a 0x34cc15a40358b06 0x22ca15ac43d1af6) (w 0x1aca03ac2b500ea 0x150c22943018b06 0x23b41c583ff960e 0x15ec23c8923122a)) (q (w 0x1ddc39080c70152 0x190c23e8561073e 0x261423a85c50c42 0x95c0da85830602) (w 0x247416685c08153 0x75415a80750626 0xe7c3b785271a72 0x1f443f0847d08ea)))) (q (q (q (w 0x2a42e2861b12b2 0x158412b87130182 0x160c0da8301130a 0xd623c80350c86) (w 0xd448c8a33126d 0x2a432684dd0d56 0x1c4c30d839b0182 0x26cc2e2857b0ac2)) (q (w 0x190c12b8301130a 0xd623c81b50b06 0x2fa03ac25b08dd 0x160c4ac40a98b06) (w 0x17fc2ac8dc8817f 0x158403a860f075e 0x1f3c3eb89850e2a 0x160c321824f017e))) (q (q (w 0x2f7c0548035036a 0xd60da85830152 0x296203ac39711dd 0xc1c42940a985f2) (w 0x1b4c03a8ab0817f 0x113445988bd0ce2 0x22f203ac1d50522 0x323a063c9dd0dae)) (q (w 0x160c0b9823f0482 0xa6c06087d90e86 0x2af417b81b50c86 0x8fe13487cf0e9a) (w 0x8fc12bc4731169 0x31c366807509ce 0x239455480350bca 0xa6c0608abd05ee))))) (q (q (q (q (w 0x6d413487cf0e9a 0x24f203acc1f0c86 0x239403a80a909aa 0x1d3455e82f7036a) (w 0x1d660f82690f9e 0x31e1b4836d0abd 0x1f643a1877d017d 0x6d403a82f711ca)) (q (w 0x2af405486430b06 0x2fe13487cf0e9a 0xbdc3ec8743060d 0x2af40548583047f) (w 0x6d43e7874d04d2 0xc0623c8074856b 0x127412680170219 0x64422a81d902f6))) (q (q (w 0x17241478b530292 0xbbc4ce863704ee 0xa4455a830b148a 0x31c14d80c105ee) (w 0x9a455e80a9130a 0x6d43a688e5123e 0x24f415a88530602 0x1f643a186fb017e)) (q (w 0x6d43e7874d11ca 0xf0200bc6430b06 0x2c7c49a40a9836a 0x247405481910336) (w 0x2a632185830efa 0x1d3455e82f70575 0x5c3e7807504d2 0x307439b8dfa817f)))) (q (q (q (w 0x160c0ea824f03b2 0x2fc45980c1036a 0x9a43a6829b1552 0x5c0548643036a) (w 0x1f3c3ec874300ea 0x108a054c07508f2 0x2aa41db883b08f2 0x2a403a87cf0e9a)) (q (w 0x1d3411f8abc817f 0x4360da87cf04d2 0x10f44dc8b1101c9 0x211c42088490ca6) (w 0x11e423e8475021a 0x9a43a6829b0182 0x190c2c181b50f9e 0x1d400b80a9017e))) (q (q (w 0xffc1c9836e802f 0xc4c054c99d13da 0x190c00b865c817f 0x68c5a940178b06) (w 0x5cc0718b1f019a 0x2dfa086c43d08a6 0x5ee09e80db00de 0x216211fc5eb0069)) (q (w 0x114a126c875005a 0x2a4450342b586de 0xe84029859b03f6 0x167a15dc65704d6) (w 0x7ae0f581ed00a6 0x1e603c815d1665 0x38a180c7ad170d 0xff42194307819a)))))) (q (q (q (q (q (w 0xa2a185c0010a2e 0x17ea1b4c1a704ea 0x345419c4393847a 0xebe5a087088673) (w 0x21e0cb6b122e 0x98418d44238866 0x44e171820b0226 0x189a105c32b1445)) (q (w 0x194427383a11886 0x194c24a42618dae 0x48e25f81228637 0xa02130c2610ff5) (w 0xc5c6908a3b05c6 0x10ae4be8cfc862f 0xdea237c259181d 0x6446ca437b8702))) (q (q (w 0x85e1568217092b 0x356c20884b71725 0x6d443b42ad8d46 0xb4441452790b6) (w 0x31e29380c68ab3 0x37120a7c14f0449 0x1e9c1e2422585ba 0x10da1e2c5c7143e)) (q (w 0xb7467f45278756 0x15ee11e815e8ac3 0x28944fa87d11439 0x6444bf459f909a) (w 0x28743e889f51bce 0x167c41a840d1072 0x11e436c459f909a 0x2f423c84b68b83)))) (q (q (q (w 0x140c2088d5b0b8b 0x12c19e8bef0b82 0xc741b0459f8b3e 0x173c10e88390756) (w 0x167c428833d02e6 0x10722e0c57d0dae 0x20e416686670b9e 0x301c52f83170502)) (q (w 0x20dc13986550646 0x1b5c2cf88510b82 0x1e6218bc85308f2 0x3764f6899d01ba) (w 0x17062cf85cf10a1 0x2e6c3f8820d192d 0x8362bb86610bd6 0xbdc27d80d106b9))) (q (q (w 0x5cc3e3820d106a 0x55409786e881a3 0x120c43487571366 0x9a43ef819d032e) (w 0xeac5408b01061a 0x1cac41b80d1059a 0x11cc23d88491082 0x148419e883d0ff2)) (q (w 0x170431f857708f2 0x167c42883170cc2 0xb3430b8a8081a3 0x1704068884d01ba) (w 0x3462cf8851062e 0x33c6b681711581 0x1b3a0b8c273005a 0x214c32f865309ce))))) (q (q (q (q (w 0x20f43fc80310d12 0x20dc50e87d10fc2 0x20ec2e7845902e2 0x34441d82dd01a2) (w 0x11cc424420d951e 0x83623c820d062f 0x214c36983cd062d 0x834428841b0062)) (q (w 0xb21e6c0d11076 0xf34547448388e6 0x34ba1e6c83708f2 0x356c25b843b0822) (w 0x21441748adb0d42 0x106c41a8aa91072 0xf3450e87cf0e9a 0x20ec01888530da6))) (q (q (w 0x167e106885101a2 0x60c12e81290d21 0xbe413487750532 0x25cc3e7874d0ff2) (w 0x8420c1ca1d0fb2 0x60c41c825d85d2 0x18fc2cf857d0d3a 0x20ec1e6820d10a2)) (q (w 0x2f20c1c47901a2 0x1a846ad84910b66 0x18ac40882c30d46 0x11e436943cd8d92) (w 0x179417b83cd0b3f 0x1d345548839006a 0x60c1668a1d0f9e 0x20ec18288530836)))) (q (q (q (w 0xf36106885101a2 0x29f4094847902ad 0x312c3968d7f068e 0x160c00c81df157a) (w 0x1fe41e68259036a 0x25cc3e7874d107a 0x20d450e87d90e86 0x20ea094c0d11076)) (q (w 0x34c0a041df940a 0xd5419582010da6 0x106c01888530caa 0x60c0ef827b059a) (w 0x34441d820d10a2 0x972094c129106e 0x4a41068851055e 0x34441d8183140a))) (q (q (w 0x135c273831681a3 0x112c01888530916 0x1b1c2fa85c48253 0x19443518d5b0252) (w 0x34420d803110a6 0x4a601888530b3e 0x10ec2d6831b062d 0x19c43428479096e)) (q (w 0x1b544e086a30daa 0x12dc05e41418ce2 0x12c28184111ab6 0x77e36c80a48307) (w 0xac42486570241 0x11ec42081df106e 0x1a8c25b843b0a62 0x19b431e868501a2))))))) (q (q (q (q (q (q (w 0x21342c2814110a6 0x1b640c1840d106a 0x484424420188f2 0x21040ef88370056) (w 0x804316862508f6 0x504429866d0c7a 0x103441a884d0b0a 0x20e423c86d90306)) (q (w 0xc5a015c1291076 0x16340ec81af1582 0x92c24a8431109a 0x1f643a1803110a6) (w 0xac5f78273143a 0x48424188348243 0x48403e88368243 0x20e450e87d912e6))) (q (q (w 0xae4d8802b17de 0x27d461985d31941 0x11c07441218fc2 0x7ec1358a06808f) (w 0x2e52094c59b00a6 0x3a441a8141807e 0x11ec420810116d6 0x3740b9884d0b0a)) (q (w 0xec41d83ab08f2 0x306441c87d90e86 0x214450e87d10fc2 0x11e436b403b8056) (w 0x20e4171831d04ca 0xac42887e11832 0x349a080c0d10ca2 0x1edc0ab80650be6)))) (q (q (q (w 0x113c1e9812b0e5e 0x170c648834908f2 0xb7412984a30526 0x40441d41578b9e) (w 0x20f401d885302ae 0x25cc015885101a2 0x1c543e887e10fb2 0x85a015ca1d0fae)) (q (w 0x1f9442687a50b0a 0x214c15c8cef03de 0x9d441d820b1446 0x10dc17488510b9e) (w 0x210201dc02b108e 0x16142c7884d026a 0x34601588470ae6 0x1a1421b836905e9))) (q (q (w 0x1dd44bc8a1c8203 0x94c41c81ef106e 0x404428897f0096 0x211c21b82cd034e) (w 0x1dd2080c83b0056 0x1d941a04135975e 0x9cc51182f709e2 0x94c41c8135106e)) (q (w 0x10dc166885105d2 0x406080884d1076 0x94c01d83ed106d 0x20ec41e87f905ea) (w 0x1a14068802b086e 0x10f437a403b8202 0x92c2c882a881a3 0x4063ec89731b4a))))) (q (q (q (q (w 0x20f43fc82e910a2 0x9d41448a1d0056 0x6bc67b81d88307 0xbdc32c8273054a) (w 0x164403e8791106e 0x28743ec874312e6 0x20ec0c188390496 0x3ea01dc03b106a)) (q (w 0x11dc42441838da6 0x14b442083a5065e 0x60c00e85d9017a 0xec025802b108e) (w 0x20e41748b16803b 0x26cc38a8bcd0c12 0x17ac50e87cf0fae 0x15f4129801d10a6))) (q (q (w 0xec015804b0db6 0x94c034401d9076 0x7be31f857d017b 0xec015883d0ff2) (w 0x7641d801d10a2 0x21745a380cf0071 0x6ac0f08799007e 0x7431f81910346)) (q (w 0x160c50e87d90e86 0x20ec41a824b0076 0x214200eca611b2a 0x64414682e903de) (w 0x6d441c81d904ea 0x1fe42c1824b1552 0x1d34015803b107a 0x28743ec87430f9e)))) (q (q (q (w 0xe600e88371076 0xe441a836905c9 0x1f644b9801d106e 0x2c1a00ec83b143a) (w 0x14ec01cc19106ee 0xec29085770a7a 0x213450e87d113ea 0x172c0158847003a)) (q (w 0x7f200ec01d109a 0x11042a1403b80e2 0x7f66ca845303f7 0x8061c58a1b07fd) (w 0xeaa105c27713a1 0x1f443f0833d1832 0xf3a106c01d143a 0x1f443f085cf1846))) (q (q (w 0x372106c20d143a 0xcf4106885117de 0x2fb441b40dd803a 0x1fe421b88350162) (w 0x2c606e884d0056 0xb341778a8110a1 0x1f8400e85cb0162 0x3744268a1d0fa2)) (q (w 0x301c0d78be08163 0x28743ec8743003a 0x2c442980dd109a 0x2c40f488368163) (w 0xcf420685268163 0x20d200ec0dd003a 0x374426801d0162 0x285200ec7f90056)))))) (q (q (q (q (q (w 0xeec0de402b85b2 0x2f8410f8be5032a 0x1f643e8874313ea 0x1224058c5cb0336) (w 0xcdc6b787bf0c12 0x66c2c685cb049e 0x6562c98b3081bb 0x20c422581e901b9)) (q (w 0x1eca0dec00510e2 0x150404585f30702 0x2f940cd85cb0dde 0x2ab40f081b30b1a) (w 0x1d0c4fa871503b2 0x5ac3ec87d10fae 0x4e444683a90b1a 0x92c0cd81bd123e))) (q (q (w 0x5ae49b800510e2 0x144a0d9c16d0039 0x11e400288710282 0x66c3ec8743117e) (w 0x14438858d0e92 0x6f600284b88283 0x5ac49b888d0282 0x50414880dc8283)) (q (w 0x50649b800510e2 0x1443881bd01b9 0x23dc0df844b126e 0x267441940dd8282) (w 0x5ae06e82ef0283 0x11aa0a0c14101b9 0x1d0c13a82e91906 0x32e403a87d9114e)))) (q (q (q (w 0x11cc47b89290ff6 0x21c406e847908f6 0x5ac45f8139111a 0x11dc47b4075800a) (w 0x130c52a89871252 0x5ae06e8075123e 0x6f647b8da91251 0x247c0b5847d08ea)) (q (w 0x247a03ac0dd00ea 0x11e423e8475037a 0x92c0a7416b81ba 0x22fa0a7c2251c66) (w 0x74002813919b2 0x6442c88088837b 0x1e0c11282dd0496 0x238c41880ad114e))) (q (q (w 0x24f43a487d912e6 0x223400e816b00ea 0x2b60028871037a 0x2b445f82ed0529) (w 0x1d22056c0dd003a 0x21c403a893d183e 0x50417188a7000a 0x238c418835881bb)) (q (w 0x22fc00288710e92 0x2b403a893d01ba 0x1d409c888c80eb 0x1600280dd117e) (w 0x65203ac4270bad 0x2dd2056c24f0b9e 0x57c07480e3009a 0x4e6262801c81bb))))) (q (q (q (q (w 0x19644998a950315 0x28042cc81c90a56 0x4a632b81288283 0x1bc20b5c38f1259) (w 0x92415b85090606 0x38a0c5c7650fca 0x59c00e4195918e 0x6fe3868206837b)) (q (w 0x2b8a0e4cbd10515 0xb0442f42078322 0x145c1fe84db08f6 0x219c32984e70002) (w 0xbb436b844b08e6 0x11cc433420d85de 0x17942b98a29043f 0x97623d885f0bd6))) (q (q (w 0x21ac375819d0925 0x138c13087950f26 0x217c12e847310ce 0x1ff442d85eb08f6) (w 0x1b8414887e50f4a 0x1374137863d025e 0x3b407789b30446 0x1d5c333830d0566)) (q (w 0x9a42578b570fbe 0x11cc395886684bb 0x21bc002825d10aa 0x7416689db041a) (w 0xbbc171885705da 0x196c0df420d90b2 0x320dfc27314e2 0x9e45a483d109da)))) (q (q (q (w 0x11e4106425d8ca6 0x3524184886a841b 0x181c42a809506b2 0x11ec273885f02e2) (w 0x194c3fe885b08f2 0x35b2130c67d10ce 0x98417a42658656 0xc4002833d10de)) (q (w 0x9860848473041a 0x2152135cdf510cd 0x1f644b9826b00fa 0x25642be85f484d7) (w 0x12dc2638855179e 0x217c36380a302e2 0x11e423d84e70da6 0xba420d885704d6))) (q (q (w 0x219c329833d04c2 0x834018800508e6 0x293c6fa88548147 0x98664382f310de) (w 0x11cc43380a3003a 0x98442c40a3841a 0x2582106c01d05da 0x261c43585d30b0a)) (q (w 0x11d423b84c510be 0x199c10688670c82 0x7464382f310de 0x8360518865059a) (w 0x834084868505e9 0x219a130c2af067a 0x21ba137c64114aa 0x28c4328261116e)))))))) (q (q (q (q (q (q (w 0x1b2417b8b5884f7 0x1b4c0c185ad04a6 0x21ac2c2829d000a 0x115c4c38629077e) (w 0x217c38d8451128a 0x9bc13d886708ee 0x28c43282cd0986 0x2a0c1c26110de)) (q (w 0x295434d826b13c2 0x9844378945077e 0x10f4699886b08a6 0x11f442f847510ce) (w 0x2e05188650306 0x2ae40a382ff0309 0x34cc435800b000a 0x217c433843d128a))) (q (q (w 0x60c0a9847d08ea 0x2194166826110de 0xbd2005c20d0146 0x11dc43341478212) (w 0x215c13a8ded0307 0x2c920c2c85f0016 0x1426e830509f2 0x219c066825d10f2)) (q (w 0x1104229840108ee 0xba443782cd132e 0x190c42f800b10ae 0x28c432818510aa) (w 0x98618289a684bb 0x114c6bd820b06dd 0x19f40c1843d0ca6 0x219412e8261000a)))) (q (q (q (w 0x215c174886f0146 0x61442a885f0016 0x14ec4748a4a8307 0x186c3e889f50fc2) (w 0x174c2c5896112b2 0x2194166818310d6 0x215c174886f0146 0x2154321885f0016)) (q (w 0x7bc3834183830a 0xbec29d418590d6 0x1a24258819d0c36 0x27d42e98a4b014e) (w 0x9763f084a50b86 0x190432e87d1030a 0xb343fe885b10ce 0x21bc10680a310ca))) (q (q (w 0xea4005885705d2 0x256412e87d0830b 0x37d46d4885510d6 0x834166885b030a) (w 0x2c42b82e910de 0x28c43281830752 0x34cc0fd89ea8017 0x2c2b9858510d6)) (q (w 0x2e05188650306 0x19120c1c7e11471 0x217c23b8867021a 0xb3420e8706821b) (w 0x173c33380a310ca 0xbbc43782e310ae 0x7a0c2c00b10b2 0x83442d83a90c86))))) (q (q (q (q (w 0x2154166818510d6 0x2c42c82ef10de 0x3654669886a830b 0xec43f420d8402) (w 0x614106825d84e6 0x1f943d280a310ca 0x21bc17188571832 0x616005885905de)) (q (w 0x43642f847d0219 0x21940058859030a 0x644710400b8146 0xc444040a386ee) (w 0xedc42c418590ea 0x22b405688bc841b 0x12dc2638b92815b 0x10423d898084d7))) (q (q (w 0x9ee0cd8d6284df 0x2cca149c2471171 0x1c6c07d429582be 0xa9c0e68448853b) (w 0x70c0c742a9854a 0xae61718360855f 0x21ec3e1843d1909 0xc3444242c19106)) (q (w 0xb960e6856885b3 0x3ec2ed85d9159d 0xc2625e801c85eb 0x7218bc2df0039) (w 0xd3c153432f897e 0x8cc2de43558196 0xeee66c801c871f 0xf3629781a31419)))) (q (q (q (w 0x155a1e7c0d313f1 0x49400e43d1809e 0x4f609e80e087a7 0xfb621f84b508a1) (w 0x295c491847502cd 0xff6369852882cf 0xff436f832b0279 0x1c8c049809914ae)) (q (w 0x102c07a8d5700c6 0x59c092811f004e 0xbac70682750246 0xb3c45086810f06) (w 0xb342688015067a 0x2d4c58240f59232 0xbb4144827904ee 0xbb4144863708a6))) (q (q (w 0x36654680d91172 0x48e00a80f51535 0x1d94092c9af1659 0x112c00a824b0246) (w 0x24d200ac0050c92 0x209446b801501b2 0x2ef206cc591000a 0x146426e82230d02)) (q (w 0x14265816d0db2 0x2464308841f08f2 0x34ba091c0050526 0x11cc4914167896e) (w 0x23940d781ff02db 0x1f3c3a68d2f1142 0x4240ea823f16da 0x1a8c25b838d1232)))))) (q (q (w 0x1b643508d5b0bbe 0xbae18d816c8447 0x177c2d68223000a 0x246436c86a11ab6) (w 0x66410c4223871a 0x1d5c3a5848507b6 0xc3413487cf0fb2 0x93c5e085e916da)) (w 0xc341f483df0b7e 0x19cc33a86811aae 0x209446b822312e2 0xccc5910c86)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1153043564357484640),(2,2080894),(3,128657491853445),(4,4612217502564025598012),(5,12684951592),(6,128657491853459),(7,128657491853475),(8,14765695145),(9,17181605972),(10,628950012927738455594614841385),(11,56628808704041),(12,10920940892388331929605),(14,1277980),(15,37783285749461706376445981),(16,15384967403577018654725),(20,125357748953229),(21,1711436584052023325),(22,12282306646),(24,8523522113),(26,60480052191273),(27,138549807030333),(28,14294753317),(29,13490462865),(30,138552827412577),(32,1053962173800874068),(33,1188989885118226436),(35,11342708869),(37,16980599013),(40,7416460417374965014630),(42,900812294115631236),(47,1445712661769125924),(48,1031424931324297318),(51,9445872513899808006240),(52,309520676970324806273966931974),(53,9335106463470297022591),(54,120960574734472),(57,42041277739344567266812877476182106173),(58,37782769222624239585558569),(59,855786745819873382),(60,118210453381279),(61,563014831386099772),(62,175926223003703),(63,11678236816),(64,9445732886366360174688),(65,8634071639123921993782),(66,12953542834),(68,71946574880161486195829882326192758812),(69,1657384043479703561),(71,8782585447488825119798252865511430),(72,29017208250474767954706438),(74,37782658402533364264574982),(75,76473229091780815112929412),(77,16510279830),(81,1603389780313219173),(82,9445638295379881943136),(83,114861087508177387602280484),(84,15369674940),(85,237708971094869592689223008262),(86,111230473464384518787432489),(87,127242468005662085500534803),(88,933444874880140202899581354025),(89,963870387829194903),(90,1139510772624703516),(91,563005484932866084),(92,1581243),(94,37783285762979102328365062),(95,15369470036),(98,14456693229382109350876470473903882244),(99,108205576227021756977438787),(100,7221035530642633479064664073322577),(103,12282298527),(104,968391031363125350),(106,14020552418997270446140),(107,12282306693),(108,76775202220179603153412137),(109,963870386419851410),(110,100616992268384),(120,1031440874242875494),(121,124826092412243085021896723),(122,9335079408330447945789),(124,77682818922113507938435136),(125,9445872513899808071776),(126,11806208973589176516637),(127,120409141239955),(128,113945870563035884049211398),(131,12953510057),(133,1153043564156158048),(134,959376684746080296),(136,257511175429753319072771342344),(137,140750441898153),(138,138551351525437),(140,4612217502563958489148),(142,463926291318890537),(144,15385147564608570753065),(145,4259943270771577521817079890148175215057100848),(146,28253798441),(147,1026938923681759337),(148,968384432145727590),(150,9224480051020600803506),(151,945881095376874730880709836831),(153,25994303419136985457115142),(154,3726535069854417215536),(156,121510329843740),(157,69827377823836),(158,963870386554101896),(160,9224403478279714316390),(163,1135012671898730525),(167,7708107968795288233056665516449798),(170,124826092412243085223190547),(171,63145794518837358695753517029285961756),(172,995415928602173542),(173,8449563659392238010452),(175,11678261344),(176,106113677910112),(179,344407298506353647170002022642316704186464),(180,7626953571580080311196115892887558),(181,8449577170191120375910),(182,125358687682645),(184,968384433084956758),(185,12953329760),(186,106113677795424),(187,7084274890716363227233),(188,1031448572972048517),(189,5071132297587339363195239940677778),(192,1107989974220054691),(193,229256563793949),(194,954868686333665334),(196,619044376624340740161607622819),(197,1039907414366845372771453870086),(201,10920940896237092413475),(202,1153027620096704649),(204,344403642236840150962783835466833995309085),(212,139099227291706),(216,567509084023480361),(217,106113677393948),(220,15237479035874547523631),(221,16980123831),(222,10805313564),(223,968384433756758134),(225,92919941062758),(227,96218610196582),(228,125906027954216),(229,100616522457190),(230,100617059360870),(231,819750800968704162),(232,783718705347731559),(233,531480287810060329),(235,110513871986845),(238,1328587180855132166),(239,9334957830937624633440),(241,11879645343),(242,11678056544),(243,11585001168741595570202),(244,454909745544110086),(245,8412508024065846706279),(247,4612149935372925149190),(253,125908377297061),(254,125908377174199),(255,71637525808820345906708582),(256,15369674953),(259,1603372184033337442),(260,5940383073669472550960),(261,1126035162142490787),(262,9298023796643555967004),(263,100063880101942),(264,1139514071159619612),(265,1153060608667328699),(267,881488873694053897099654529125),(269,1384611),(270,563009334029017143),(271,117659019157544),(274,1441220604597706784),(275,1139527817203302496),(277,1657394488840855599),(281,100067035119783),(282,954867030489038906),(283,16040419431),(284,7896165786350122614856),(287,69825901027369),(289,13909331477517872734256),(290,563014831587426333),(291,125358553686081),(292,1441187618913443887),(294,864738411750539304),(296,1153043563887599712),(299,117660629770304),(302,110513872101478),(304,69827377504311),(306,140202162479287),(309,9335106465118758371392),(310,71949049537185222856844536933918400567),(311,1053962173800874184),(312,117661972979867),(317,463926292661215273),(320,9445602264933595406487),(321,2393581853775686486846005777301532),(329,1026937276158959716),(330,118209178312800),(334,1153060608667197536),(336,74357719574409956944035942),(337,1139541013222342803),(340,74355948493304303023423590),(341,106115154387046),(342,633901773896608792778828939328),(343,68310876614821645363994726),(346,959382180223664260),(347,1711436583045398557),(348,1153027620231143584),(349,968391031363280998),(350,61151911480014601473173887797296496686),(351,8154280603887161753628),(352,64382015238985243584692278),(355,124826276812123779050692649),(361,37782769082997806790533126),(364,124829523921028038829498423),(370,74357719601438150637248614),(373,633902378359559152275366346837),(378,77380587633863379769794656),(381,262470492258837264976979705860),(382,16980123812),(384,4685936921013343707174),(387,14429716627),(388,121510733455388),(389,9445732874818468053088),(391,25233899621),(392,8707894644217726034088),(393,125908309999700),(394,2576029446791558767948389159059460),(395,85770296107069),(399,16510279827),(400,7933005275837200859294),(404,14295687337),(407,139103053766684),(411,28253659177),(412,5111776358256964473278114748235878),(415,1657393389329055785),(421,1126035161941205139),(422,135252212498579),(426,77682560577622833787977875),(428,113945870481970540329541638),(436,15369461929),(437,15238145581817094758450),(439,108312768168068),(440,109412279795844),(441,116009349562500),(442,124805442584708),(445,59485062437019941692223391714836234246),(446,1053962173263855674),(449,106115086336028),(452,1062975420436652134),(455,619041959436878880845826687143),(456,1053968221517553861),(457,131407344558183),(458,139100905013306),(459,9335083942722575769664),(460,589328677783647228240642326630),(462,959382180425121938),(463,179226167279687),(464,118210990497894),(465,14362935495),(466,13423403111),(467,14362927207),(469,103908144267292),(471,1026937826451988640),(473,92362869375004),(474,436890949927436297),(475,9298023757608678400028),(477,12953509916),(478,4827797863493787298636242756108390),(479,1053962173867958469),(480,14295572640),(481,950363987262120080),(482,37783433323428589301211172),(483,4353900011494989856800),(485,1044956623343788168),(486,1044961021927170211),(487,118209782243430),(488,13490069600),(489,990895282853085212),(490,999917329072070758),(491,112710814679172),(492,15906668763),(493,427415756497255400472092983257965246070788),(494,109962437926952),(496,120407396073604),(497,129203489095812),(499,1053963273715228876),(502,14698586208),(505,12617851013),(506,881503981245039526145455161380),(507,1107986124922576999),(508,126941195970631135958433804),(509,1071982617677865062),(514,572025876515348521),(516,69825766891579),(519,1022603460071742158537467846711),(520,1153060608600219836),(521,1765436344710070278),(522,1841997538375368710),(523,1769972933713297474),(524,1337638912277274646),(526,563017030879207484),(529,77379443728549280107069536),(530,8377244302933504330179503731466295),(532,13577290084189489987601),(533,15302197395),(534,12396644407632368042000),(535,114912724066400),(537,114912656949392),(540,117112149655684),(547,1126035161941237907),(550,12953239648),(558,9334782164709875376193),(559,141304157175935),(560,9335160512713541959782),(561,572012684456394793),(564,106115154182246),(565,10920936398135492943908),(566,572025880072486941),(567,37782658519626954911850528),(568,819723305526558748),(575,1139527265299963988),(576,4612181464967155097629),(577,12282306645),(578,52174774864004437523367522917486272518),(579,12986944727088527310875),(583,2150123604822501335320604474130436),(587,122609909063777),(588,1441205211434975261),(589,129757741391974),(591,6198664502404840751132),(594,1711436583984922653),(595,1004424227301081185),(597,1126024165750923366),(601,138554371817693),(602,121510733455456),(603,139103053766752),(608,121510330736736),(609,139103053717600),(610,121510330343520),(611,139103053652064),(612,121509793472608),(613,139103053258848),(617,139102516306016),(618,139101174480992),(619,8154442781860312612961),(620,9298154428527721807969),(623,117111411589289),(624,13577299089739947188265),(626,140202699612256),(627,140202699579488),(628,262470491963644309505084358662),(629,140202699120736),(633,1144036915529629793),(634,1144036915530088606),(635,141304291885153),(637,110512261300374),(638,1031432078150107238),(641,1153060608197492924),(642,208915598581789),(645,76170185678365949615439969),(646,122610378874976),(647,122609573568608),(648,141302076547168),(649,12953124960),(650,999920077515260000),(651,1153043565162791008),(652,9445732885816805687392),(653,141304157175905),(654,1153042464845856864),(661,15369789542),(662,1031444725486919776),(664,15772442726),(665,15235047526),(666,1026921331696853057),(667,1540259),(671,9408979025749167284320),(673,125908242702482),(682,572025879065509947),(684,117659086274614),(685,128657491853511),(686,13208400242012121219110),(688,15385147564608570531881),(689,128106460668006),(690,131406874599526),(691,9076870068534930620518),(692,9076870068534930358374),(693,1071984267951915110),(694,9076843043636752203878),(695,120960574849203),(696,9076870065234516426854),(700,13134568225872584286281),(701,131404458631264),(704,9224389968582357172326),(707,13134644785966536532036),(715,128108474212454),(716,128108473950310),(717,128106594902118),(720,128108406833255),(721,128106527785063),(722,1031434827398979748),(724,531460494117494825),(732,309516444327918033228047654918),(733,1697987359029395497),(742,531480285729488928),(746,9224425999028509573298),(750,16913375460),(753,120960574627986),(760,609136625364764877852272533606),(762,140203773485158),(764,140203772993638),(766,139654017663150),(767,732940296198286741161600401424),(768,15369314451),(770,572025879401398301),(773,309520675568286682230196248582),(774,1950085029682266120),(780,563014831385903164),(785,959382731321753751),(797,1031434827868741734),(802,8412683688642851905632),(803,8560194570495102099558),(805,9445872501804575981670),(807,15301681255),(808,17114783846),(811,16577650790),(812,16577388646),(817,16980041885),(818,9335178530960543547488),(820,238048629997628),(821,1135033004541321256),(831,609135718375319831090558361778),(832,139105066057786),(833,9076653868811560493200),(835,6494042136800291520614),(838,70126147164337937719640196),(841,14610114065644726231046),(842,1657384043480358929),(843,8744783623814426804356),(844,37782916796561984982482973),(856,11585127268431583174698),(861,117110606291090),(863,14429610120),(870,1153061708313116862),(873,141304359002208),(875,141304358510688),(876,141304224292960),(879,141304291393633),(880,1720444884026351671),(881,16980287681),(882,4686036001857164771369),(883,14499438098204019703812),(886,15385147564608570335261),(887,495453140393926697),(888,7708107968794513469805570184945670),(889,1031448572971753574),(891,1657381844255637545),(894,221520354177198895020525615021308211457289020239904772),(895,8560307181928007909478),(897,3252489),(899,125908377215078),(900,1026937827123331232),(901,15385134061506068627506),(903,3481959),(904,4353900011494989701149),(906,3481969),(907,1148557007428255828),(908,1697925783357997097),(909,139105066983520),(910,819748051988135990),(911,14765744341),(914,1076460377775333538),(915,3416349),(916,77378373745318368484974736),(917,118210453495904),(921,125906699378857),(922,3252519),(924,1031442525658071142),(927,3449129),(928,7896026215997387194513),(929,3547433),(930,3416365),(933,3547437),(934,3383607),(935,5132034006641240828010318250385492),(939,3383611),(954,11806208974139200823344),(956,131403519107230),(957,900808995714924616),(959,1441187618846138397),(960,756693807639068712),(963,1026909785281298532),(971,1062975417483550822),(974,3514721),(978,3449189),(983,963859390498111574),(988,1135000025904070780),(989,8449563652243869171796),(992,864780198695960640),(993,819744202422255670),(995,69825901404201),(996,1134996176338190460),(998,954852191243370580),(1002,125909316288644),(1006,990909026882699396),(1008,3416445),(1009,15237848374478862467139),(1014,1148536115768516704),(1015,8781681621611203313766),(1023,68726389776420),(1025,139100435202102),(1027,837758600931737658),(1029,1031440874243145830),(1030,1135007721545760854),(1034,1148547113166618726),(1037,1139536613565079654),(1040,954869235217039444),(1041,125908377215164),(1043,130306423800013),(1045,1071984266945257574),(1047,1441187618913230865),(1061,14020660528482568585280),(1063,1062975419631042662),(1070,1148518521568911463),(1072,37782916828106973583433764),(1073,106115691372688),(1076,37782916638933249178353690),(1078,1062975419899781222),(1084,999917328870736022),(1087,869295345343004774),(1097,959364587500781715),(1103,1153042464846127200),(1105,69218936178212807294337126),(1115,139102651064416),(1121,9335178527111715979421),(1122,106114751733918),(1124,138552827412565),(1126,8781695138458540515430),(1128,206714964467753),(1130,959382182773989523),(1138,1396185707433091110),(1143,9445872513898264363104),(1145,125355600715879),(1149,819750800968704165),(1157,49851120914809299493349127284106493964),(1159,1031441426146467943),(1161,1891580570959126588),(1163,15369674921),(1165,94019519832167),(1183,175926223028284),(1184,1441256888481423389),(1186,16980336853),(1189,572012682375839804),(1192,117661166739542),(1193,13208337187768711438383),(1196,25233784887),(1197,37783433354932895166529548),(1198,9076870066881837711462),(1200,4612235522460361752636),(1203,1153060609606910145),(1204,8412679185043895681206),(1206,864796144299327633),(1208,16980598910),(1209,3547457),(1210,37783433323421443348201508),(1214,125355601207443),(1215,16980074660),(1216,1053962173263970376),(1218,3383655),(1219,125908847075529),(1220,4612122903329330618397),(1221,619035913036677177452637946002),(1225,120960574890117),(1226,14020088513048594620445),(1229,1108007568553976006),(1230,1540243),(1234,1108007568553975958),(1238,14362271847),(1239,3449209),(1240,2072763),(1241,3383679),(1246,37782916774043986845630496),(1249,117109935120530),(1251,11843341154166113714198),(1255,9335160516012076843110),(1257,2023612),(1260,125907571646630),(1265,12953542820),(1271,138550947848221),(1272,70126147164364328548991108),(1273,103366039773347),(1274,3416421),(1276,100616253915238),(1280,1031433178601300070),(1283,8560194562796574277764),(1285,56631627382820),(1287,37782916828102027123327024),(1291,4353900011494855540768),(1295,1711436586065633340),(1296,1711437685778587708),(1297,855784546461098086),(1300,8781695136259517259878),(1303,1153060609606656197),(1306,8560320675132556468360),(1308,208915598680093),(1312,38388006945223344514359351),(1313,1053962173935091798),(1314,16980123826),(1315,16846127317),(1316,15235514581),(1319,68723839295543),(1321,138001259675772),(1322,14765711573),(1323,139102651064477),(1331,94905178138069340432818202),(1336,140202162528439),(1337,1396185707433091094),(1340,38387896264763852810911806),(1348,1603340847884836900),(1350,25233973352),(1353,1153060609606779073),(1354,8560320698775009304709),(1357,11806488200064943972400),(1358,1441240395807178812),(1360,139102919499972),(1363,1153027620230996113),(1367,69219378841521582345830554),(1369,1062975417483559014),(1370,1396215947962236935),(1373,7859042638813111222300),(1374,11437445230550093021225),(1380,119859250946199),(1381,108205022599511867673821254),(1382,1107989974220087459),(1383,9335106463470901100640),(1385,1612358492500041798),(1386,869298092913451057),(1389,140754468700347),(1392,15369429125),(1394,105565734117440),(1395,10921193124754260041764),(1398,1148518522240180368),(1399,32644797613767974040444964),(1402,1441187618846335024),(1405,819752450236145826),(1406,118209446625427),(1407,61146678563863869729240144123164606480),(1409,1130507972357013670),(1411,14295793828),(1412,9224480020230516654212),(1413,1711436585125814331),(1417,1711436584656052283),(1420,14020097521897922068509),(1423,15369674916),(1427,16040419490),(1429,15302459497),(1430,25233899561),(1431,116009819480210),(1438,12953436321),(1439,1108007019066613958),(1440,14295916713),(1441,63475626845951724394519941797177639014),(1443,100616052564104),(1444,135254830145683),(1445,7971754542700766831703168538165252),(1446,9298154428528259072029),(1447,14362787959),(1449,108312969625746),(1450,11437733491713040113714),(1451,1711437685778513980),(1460,109964048375872),(1461,13490266272),(1462,25233973289),(1466,100616992120976),(1467,8449410519962276364451),(1470,25233760311),(1476,1126015367845797990),(1477,116560850395220),(1478,519972560543174244632928595670747008188422),(1480,1135005522187026556),(1481,1053962173263904832),(1482,1333122667058069512),(1483,90673421238055629412868113),(1485,1720444884832018494),(1491,12617965732),(1492,1720444883556614203),(1493,1044961022799585413),(1494,14093884482798926413883),(1496,1896084169378045988),(1497,1053962173263822902),(1498,35738087776297),(1500,14093884482798926438459),(1504,314473646569911892749278756912),(1506,1031440325762498706),(1507,1026937827123077257),(1510,1720444883556638779),(1511,1053962173263708200),(1512,125905155538984),(1513,1112518866104737967),(1518,1657385143260479529),(1522,1603340298196131881),(1525,1148518522240229545),(1526,1540279),(1528,141295767789633),(1529,125908847075461),(1530,1441221704109482025),(1536,572014331643256873),(1538,1135035763589218428),(1541,1697892797807820848),(1546,12013568054),(1548,25502392379),(1550,1026926279431553061),(1553,208915598770235),(1559,4612235514761900949545),(1563,37783433336941040001056809),(1565,37783433363966486458630192),(1566,38388006954238243303292976),(1575,56631627276329),(1576,118211795796151),(1577,1026937827123331237),(1580,15704875175),(1582,7822243735055235055700),(1586,1135009372893569078),(1589,15369470121),(1590,14765695155),(1591,1026937826451808388),(1592,1333091880732508196),(1593,9335119980317432561722),(1596,9445602263832808652945),(1597,38388006945207401595723824),(1601,12617924645),(1602,117112082866309),(1608,1441220604597878832),(1610,1333122667527872519),(1613,37783433323418694569132080),(1623,1657394488773746753),(1624,12013568058),(1626,117659959181448),(1628,25233776681),(1632,130306893586637),(1633,1302664),(1638,110512596828297),(1645,116561118134321),(1648,139100973129882),(1650,38388006954236044078710832),(1652,12617851043),(1657,619044377030187124733630783666),(1658,4612235514213554421796),(1659,1458213),(1660,1441187619047546909),(1662,1343635),(1664,1026937827123331204),(1665,527425929953274229507226353724),(1670,93699683926294667008131127),(1672,138551887888469),(1675,122060220711091),(1676,13577938670708035747905),(1677,572025879132938300),(1679,4612235516962534817847),(1685,114912388489360),(1687,5071189253408354293524805956468892),(1688,4686036001307274739760),(1693,11946762373),(1697,8080529691580627828893),(1698,37783433323407697774977036),(1699,1031445275242553477),(1700,3080295),(1701,109964048474176),(1703,125908377215145),(1704,139101174309027),(1705,1540283),(1707,1053967671761666148),(1708,1711436585864364092),(1709,1153060609606656188),(1710,13134644787616005259300),(1718,14429962423),(1719,59380540940324),(1720,1441187619047448593),(1725,125908377288837),(1726,69827377799228),(1728,1441256888481579056),(1729,69827377463337),(1730,855786196063404090),(1732,125906699305093),(1733,11806353092076055748637),(1738,1499300),(1740,37783433336941040001097769),(1742,125906699198504),(1743,139103590375464),(1745,1441187619047702569),(1746,1441220604597878825),(1751,900812295524974729),(1755,9224444023324234522794),(1757,11342708881),(1760,118208238706824),(1761,1499197),(1762,1441187618913329184),(1765,837769594772398143),(1766,1657393389731905584),(1767,1603340847951945795),(1769,16980074679),(1772,10847144907794861588519),(1773,963863240063991894),(1774,954856040809250900),(1776,864784048261840960),(1780,1441187617638187037),(1781,1441205211434917917),(1782,14429905074),(1784,117661972045908),(1786,1761463),(1787,117659019255848),(1794,105565397983296),(1795,29017208385604196312883204),(1796,9297978736455878959163),(1797,116561655111764),(1798,1153060607593251003),(1799,116560447152182),(1802,1540133),(1803,1333091880732508168),(1806,4353900011493580341277),(1807,162738995732487),(1808,1603350193599184932),(1809,28253872169),(1810,7084410014100092207265),(1811,122060220711071),(1813,109963377385526),(1815,206716105695273),(1816,109962437861416),(1817,1441220604597821487),(1818,6913040420),(1819,138551887888481),(1820,135252682399910),(1822,61146678563865986087186138034604310534),(1826,208915598639133),(1828,532378596804780461578703880252),(1832,76473782516625423455584434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2482633 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc12780d90245 0x743eb87151366 0x16444ac87cf0d52 0x48e23c891881b3) (w 0x88e3b287e5029d 0x24218dc6430249 0xc0c2c8833f0316 0x1efc6e283411c66)) (q (w 0x209446b831b0eca 0x24649a82dd0496 0x24d404881250445 0x246321882511ae) (w 0x246423a80d11245 0x11f423c80c111e2 0xbe43b0874d0532 0x190c13480170eea))) (q (q (w 0x25f40bf898a8317 0x321425d828d035a 0x248c21e8a5714aa 0x11e4478891908ea) (w 0xba434081d508fa 0x62c45082750122 0x11e429f417f8496 0x3d42258247000a)) (q (w 0xb6c167801d0d02 0x1a8207ac091059a 0x1b4c56d8d5b02ce 0x59e17486770a7e) (w 0x541ec8cc11a5d 0x1414984c30cca 0x75433b82e902ce 0x24407a817f067a)))) (q (q (q (w 0x542d488a0802b 0x66406c40158c86 0x2a4c353865f12e2 0x5445c82ef0db2) (w 0x142d682ea8123 0x664339866d12ce 0x12dc00e89191aae 0x24426584c3098e)) (q (w 0x5445c86d905de 0x3663188b028123 0x144918a71110d 0x3d631e86410c86) (w 0x14c0d286bf0f0d 0x321410d850a82cf 0x1a1423c8919087a 0x35440b382fc82ff))) (q (q (w 0x394066817f126a 0x5fe029851303ae 0x24645b5847b11e1 0x26743c3418b8782) (w 0x6661f9828f033e 0x1fda0ebc4e70009 0x27641d142238cd2 0x239432b81af0ad6)) (q (w 0xd043b0874d084a 0x14ac1fd8253030a 0x1ab45e685e50b32 0xcf417f866d0c7a) (w 0xbfc1118865048e 0xd047118764830b 0xb3c17f818504b2 0x226c1748312830b))))) (q (q (q (q (w 0x1502111c91d030a 0x4a175c3eb07de 0x88c48c846317e2 0x1cc6c08d428447) (w 0x226c1748b8a80e7 0x24741118865030a 0xcf436e8012830b 0x6160c286850d52)) (q (w 0x1264111c6630039 0x3664009891d0da6 0x2c459686130c2a 0x66c3b288811ade) (w 0x206419b81e90dde 0x94c2c28185000a 0xb2058c9190b96 0x1c5c440830388ea))) (q (q (w 0x2c44328185000a 0x17340a987168637 0x24640c280050c86 0x7218dc31b05b6) (w 0x2c4432831b08fe 0x190c01688808637 0x232c40c80690c82 0xc6c1c6c91d04a6)) (q (w 0x24642c280b110ca 0xa9c0e58c5c8163 0x220418dcae1054a 0x232c40c858f05a6) (w 0x247444d86310ca2 0x4c35c80b10096 0xf060c280050cfa 0x22041fd8c7110c9)))) (q (q (q (w 0x1fac4b9874315ea 0x6bc5858cdb0322 0xe1c2b485bf0aa2 0xf04475859710da) (w 0x10444d852b0ca2 0x12c48e86790cf6 0x19f400986b50162 0xe1e0c28005067a)) (q (w 0xe32179c2f30039 0x382c0c280050e2e 0x24521e0c8eb0b1e 0x256432088810fda) (w 0x1b4c48e810100d2 0x1446588190026 0x23ac12c858f030a 0xf7e1e088651c16))) (q (q (w 0xfa60c287170009 0x4044ac82651101 0xe8c2c788cb1032 0x21941f4891d07be) (w 0x382c0c280050782 0x27e43e6410191d6 0xd2c255846515c2 0xf7c1d1852b0ca2)) (q (w 0x40444d85b91102 0x20641f4891d1196 0x382c2c783c110ca 0x61400280b1070e) (w 0x18ec432410191d6 0x1f32132c641165a 0x245422287390396 0x5a444082650956)))))) (q (q (q (q (q (w 0x1f7c3f2874d135e 0xe1c46588191832 0x2c429581010de6 0x110c10541699136) (w 0xd2c40a87cd0082 0x1bcc2cb86510742 0x1b4c6f882658a56 0x140b4891d1036)) (q (w 0x4041c380b1030a 0x176424d41698026 0xcac2b48c590466 0x9c467082c90d82) (w 0x165c40d82e904ca 0x14ac32882750c72 0x2c40ad810084cb 0x92c2c8806882b7))) (q (q (w 0x20640ad886500d3 0x5a4132891d1196 0x2c41c381010026 0x4063218185000a) (w 0xc6a0adc2e70039 0x9d408088810656 0x614002865102d2 0x232c0f741018162)) (q (w 0x1b4c48e81011032 0x5a60c280050026 0x4042be8dd30719 0x81404b851a84cb) (w 0x68451a8b770b3a 0x2bb40268beb0382 0x13430087cc809b 0x61400280b101ae)))) (q (q (q (w 0x5a419e82650026 0x68c6ca404d84e6 0x14570885d0f9a 0x40402680b1030a) (w 0x17643a787ba809b 0x25e13a82e91b12 0x230c04b80730081 0x2c41298499003a)) (q (w 0xba413a867d02d2 0x3522020c185000a 0x4040208765135e 0x160c1258a168083) (w 0x10428d40738c7e 0x1060b4833d0026 0x23ac3a68b5513b1 0x2c403e847d0ec2))) (q (q (w 0x219417c82690c7e 0x404020889b002e 0x106026888102d2 0x3702026c4030bc1) (w 0x2a4a04bc8c502ba 0xa9a058c6d90cea 0x35e1398e390502 0x12080c6d30009)) (q (w 0x11641d1415d89ca 0x11420b4c02d1402 0xdfc05541858c52 0x14ec308814b0157) (w 0x172c12985cd0af2 0x18ac14541c18a42 0xa062ec8db684cb 0xb9e1298c0b16f9))))) (q (q (q (q (w 0xc6e29587070541 0x1ff442d82d310ad 0xc5c347438790de 0x35f218bc49d098a) (w 0x104459438d859a 0xf7e01880408783 0x37621f4c2731445 0x10411a42218442)) (q (w 0xfae1718732846b 0xa02058c4b70161 0x10e422842818ce6 0xfee41083c087df) (w 0x1bca1fec1a70b49 0x110446a43ff8a56 0x6360c68aae8817 0x2f12206c6610d59))) (q (q (w 0x162437b441b8c6e 0x5c622c8170884b 0xaa217dc36705f5 0x12c17a42a98cb2) (w 0x109e31f855c85eb 0x39420c3c1870311 0x2843a04189948e 0x8762c8821c8863)) (q (w 0x2f7207cc44b01f1 0x17640ff44378b22 0x10ee127848083ff 0xab2221c57f0dc9) (w 0xb7c34c42ad8096 0x9b6324826c8893 0x1212207c649081d 0x9f45a1444f85aa)))) (q (q (q (w 0x32630180c884fb 0x12232c5910bfd 0x1954002447f8cfa 0x121632980048903) (w 0x12244c6790009 0x1944002448b8cf6 0x125636a80048927 0x1224dc6b70009)) (q (w 0x1b0c002432b8656 0x12c636280048947 0x12191c3230009 0xc7400244b98d7a) (w 0x12f62fc8004863b 0x1225fc4ef0009 0xccc00244c589da 0xcc619880048667))) (q (q (w 0x12192c3250009 0xcb40024327864e 0x136e2fb8004865b 0x12271c5f50009) (w 0x13ac00244e58dae 0x13ae366800489cf 0x12276c6c90009 0x1b1c00244ef8d96)) (q (w 0x16368800489e3 0x17f227ac6a909e9 0x1aa427944f98d52 0xcee354833a89e7) (w 0x1b7a27bc6a909ed 0x3dc00e45098d52 0x133e267801c81ef 0x72176c2ed0039))))))) (q (q (q (q (q (q (w 0x134400e42f185e2 0x5960b2801c89a3 0x720b1c1630039 0x132400e4117822e) (w 0x132e265801c8993 0x7208fc11f0039 0x424082401d8236 0x40e0848102820b)) (q (w 0x135a08dc10909b1 0x4240bb44d78212 0x13c41c984ee8213 0xe4e186855482ef) (w 0xe8a26cc4db09e1 0x138c278857103ae 0x124074450b8a62 0x18e413882c48a4f))) (q (q (w 0x5160a284f28a53 0x13b2279c13908ad 0x40c165452f8656 0xc26184871e8a7f) (w 0x73a0bbc15d02ed 0x11422aac32d0656 0x75c4d245578272 0x5141ea455d890a)) (q (w 0x11e46f840d181a2 0xf5629584aa828b 0x15e624584891aad 0x15fe193832500fd) (w 0x164e5a08c53160d 0x167643780351115 0xad22cfc147050d 0x3c00685a586e6)))) (q (q (q (w 0x1c222d4c4b5000e 0xdd42b845b382e6 0x1c2ad800f001a 0x14be240852e86eb) (w 0x16e60eb84851335 0x16f60eb848509e1 0x170624584891301 0x156c0eb848508cd)) (q (w 0x221c00a88b88b87 0x171616e8008802b 0x31ba2e4c03f0a25 0x52457340038006) (w 0x92c3ec8a170e86 0xb340c8858d0cba 0x270c144828b10de 0x162c1e345d7926a))) (q (q (w 0x321407488f50292 0x372c3e4802505a2 0x9dc2298557114a 0x175c31b827304ea) (w 0x9649a83df0c7a 0x222a168c0f7023d 0x162e17b830507d2 0x24d22ebc14916d5)) (q (w 0x175c1e345e98b0a 0xd04657858a8be7 0x1c543ec8973006e 0x162e31e865d0fae) (w 0x162a2fac02907a5 0x162e2f4893504a6 0x2ee44528deb02b5 0x9cc5f68ded124e))))) (q (q (q (q (w 0xa2c13a88a48bef 0x249c21e82d918a6 0x21bc2fb888b08ea 0x1f644b987cf1366) (w 0x18f42f4858b0cba 0xc01245f7848e 0x961d482470bee 0x249a2fbc44b08c5)) (q (w 0x222c23a811d01a2 0x22940ad830917da 0x17dc1258bf50932 0x1f644b9802511ea) (w 0x17a42c5886f0cba 0x9631e8247126a 0x248c433881d03d1 0xf1a08ec2470896))) (q (q (w 0x1344479815305b6 0x11d408e8a5501a2 0xc1412389450c7a 0x26bc5be886a878f) (w 0xc143b08765058e 0x24c04c83c8858f 0xb3416d83d300c6 0xb1c1a383410292)) (q (w 0x94c18285a1074e 0x18c049813c8133 0xb3416d83d3023e 0x18e1a383410292) (w 0x24e2b883b90ad1 0x199414685ad02fa 0x17a08fc2270e36 0x2c2c880150336)))) (q (q (q (w 0x47404c8063023e 0x29241bb8385077e 0x61452a899318da 0xf1c261825308ae) (w 0x251419e8291060a 0x74c4504063848e 0xba400585911802 0x266123844b0c7a)) (q (w 0x47c44381911415 0xefc04c8bed051a 0x6146368a4906ee 0x91c4a284c308ae) (w 0x1424706409980c6 0x12645fa84d110e6 0x163432e87d912e6 0x2fb442a88870496))) (q (q (w 0x18c123863d067a 0x2eb449140638132 0x22841398ded05fe 0x26cc4d78e2f002a) (w 0x54c6f487610eca 0x18c17482f30016 0x18e31e833d0132 0x292422b811f077d)) (q (w 0x56406840998986 0x142435140d194aa 0x18e0318024823b 0x172c54d82171005) (w 0x1c6c16d840904a6 0x1f444fa87d912e6 0x47e31e85850cba 0x31b465786290131)))))) (q (q (q (q (q (w 0x47c179830908a2 0x161432e87d70e2a 0x27ca04cc4c30c7a 0x91c261822718da) (w 0x4f61948886823f 0x26cc357845b14e6 0x29543b089230e9a 0x94c17f866d0682)) (q (w 0x47c16682e91142 0x91c04c84c30c7a 0x14c2698cb48133 0x26741f9845c823f) (w 0xb342e6421799d2 0x18f45b582170292 0x11d415d8922844f 0x89e04c8247044e))) (q (q (w 0x271a163c4d114a9 0x2284060834304d2 0x85c4d880e5059a 0x248c163815300a6) (w 0x91c443830508ea 0x17ca04cc0990c7a 0xbfc10742c78c7a 0xb1e2bb82c7060a)) (q (w 0x26416382cd042d 0x14d40128063044e 0x11dc6c2406380c6 0xbfc17b8dd3112a) (w 0xc140318025041e 0x2954491409985fe 0x11f423b84c3041f 0x1d944d78e2f11e2)))) (q (q (q (w 0x94123863d19f2 0x217a10bc09900c6 0x10f4597886708ee 0xa34001c00318a6) (w 0x89e12382e904ea 0x89a163c2db127d 0x85e0318025042e 0xca421e82d910f5)) (q (w 0x11d444a885f11da 0xb1c3b0824708fa 0x23c423b820e844f 0xb6c11384c31296) (w 0x37b4491420f848e 0x5423b822784e6 0x1d944d78e2f11e2 0x83c31e833d19f2))) (q (q (w 0x2640318025042e 0x1144317811c8133 0xbcc12384d1067a 0x4740de83d2823b) (w 0x134417984570052 0x9412380630132 0xa62fa84f2804b 0x1f22031c6471679)) (q (w 0x2660e1860107fe 0x21bc2c289350afa 0x27642c788f50b22 0x16444378585126a) (w 0x4a208ec58f11ea 0x26447a416b82d6 0x24d44ec893510de 0x249a04cc86f11ea))))) (q (q (q (q (w 0x13941b1420f88ee 0x12f413142178646 0x38da131c4ed06c6 0x11407442d984ba) (w 0xa9c0e580cb0f92 0xc8c32c82731c72 0x15c2022c46902de 0x124c2718489071e)) (q (w 0x19b468686ae85ff 0x99c14c80c10aba 0xd0e2d685de8613 0x221a173c2f905cd) (w 0x38244524347949e 0xe3e0eb84ee870b 0xe9e44582d710e5 0x282a1dcc2791721))) (q (q (w 0x32141bb83b919ee 0x4dc49a862308a6 0xca45b58d4f01ca 0xb34147413780a6) (w 0x10f464283b8878f 0xf0449388f50516 0xcf423c847508fa 0x116e23c891c8813)) (q (w 0x222a22ec4e71c4d 0x11a63208643005a 0x126631a8bab0771 0x1426191848109d9) (w 0xa3c023811718d9 0x9cc1a34535834a 0xbcc49a82751142 0x9e43c381a5051e)))) (q (q (q (w 0x54435458b84ee 0x162e19e82730b16 0x6b466683310301 0xaa2293c52701d2) (w 0x58e0b1807f0662 0xd345a381cd1999 0xd362c8886a8553 0x354a111c2231269)) (q (w 0x190410445a182b6 0x37b46ca89230a4e 0x33c125858b069a 0x21ac00a822305ba) (w 0x10144504209867a 0x88c2c5828902b6 0x88e19e886b002a 0x5411184810411))) (q (q (w 0x248a104c86b067a 0x542c58ded08ee 0x21ac10488f1067a 0x228419483468413) (w 0xa24179893502b6 0x248a111c58b0412 0x12041a3440588ea 0x228449a82230526)) (q (w 0xcf4144815b05e6 0x56c14442238b16 0xd1e2c58a4f1142 0x17a649a82f30511) (w 0x34ec0cf831f0f0d 0x67c3c3431f8516 0xc7c44341a5834a 0x8242f48223068e)))))))) (q (q (q (q (q (q (q (w 0x37b420242098b16 0x88e19e801504e6 0x224c276813f0209 0x69434d85b50196) (w 0x36545f684810c72 0x26c44b88b4104e6 0x41625d84cd1aae 0x2f1c14c80c101c9)) (q (w 0x190c6c587610e9a 0x414443826905f2 0x24d401289b11142 0x88c4358b410412) (w 0x137c0cf8166820b 0x248c45082750516 0x4fe10484751312 0x59e240832b054d))) (q (q (w 0x21ac082813f0279 0x7bc29841058446 0x235c412843d0c72 0x175c4de413d8896) (w 0x173c05e8b2b10d6 0x248c320825300d2 0x82416d88d7104a 0x130c49a849d0896)) (q (w 0x51c147413f820a 0x9dc13a8b5303df 0x75c5a48453027a 0xcf409f843d090a) (w 0x355c26189350412 0x4142608579096a 0xc1454e80e8827b 0xca45a08887178e)))) (q (q (q (w 0x19741a6820905b6 0x1fac3f28973135e 0x24d409e863d16ae 0xb6c24e81050986) (w 0x6140c041058412 0x4f66ca845716a6 0x235c412806910d5 0x44012863d0896)) (q (w 0x414008413f820a 0xfc23a81e48023 0xd043b2873f03c2 0x6042c882f70662) (w 0x10ac0c8845716a6 0x92c00a84811b2a 0x2954491801110d6 0x41410482db067a))) (q (q (w 0x11cc0204011827e 0x248a082c2270022 0x25640d780c1024e 0x26bc14b829908e6) (w 0xb1c3b087650e9a 0x221c32182f904d2 0x440208209020a 0x25fc4ce81a4820b)) (q (w 0x374c00a412785d2 0x414450812710d6 0x35b40b64105867a 0xcf414980150656) (w 0x10200ac0110082 0x4400a886b0906 0x23c469d8128824f 0x9d41ac847b1a92))))) (q (q (q (q (w 0x11cc491801510d6 0x41449a8127110e 0x209446b82090082 0x3b409940158022) (w 0x299c3ba877f0532 0x190c17c826908e6 0x21aa093c66705b6 0x248c0168d6d1282)) (q (w 0x1fac4b98127110e 0x3543ef874d0eae 0x5445084af05b6 0x440208105126a) (w 0x10423988250412 0xf6426b40118022 0x1060ba8c78802b 0x35e191848101ad))) (q (q (w 0xfa2082c68509ed 0x146595886b00a2 0x1644093c5cf0c09 0x193c2c880508267) (w 0x125a028c0111172 0x11fc27584ed090a 0x13bc11b8492827f 0x5b623f84eb0586)) (q (w 0x6560b981950a25 0x221a0d2c09d1b5d 0x1d0c5ca41e597da 0x22e2104c9590fb2) (w 0x822111c0110a26 0x21ac2c8828f0322 0x794111803f0332 0x17ac240818083cb)))) (q (q (q (w 0x9743c388631b2a 0x23c406583d10092 0x11dc61d80e301d2 0x37d44358923049e) (w 0xb340b9810700a2 0xb8c45086670b9e 0x12600888b903ca 0x221c10e818b10d5)) (q (w 0xb8c2e788a10092 0x4445c817303ca 0x2cb40bf886a8093 0x11f447884751246) (w 0x12400888b901ea 0x66472282ec80a3 0x1f443f080111172 0x248c52a849d00a2))) (q (q (w 0x12423c891908ea 0xb3417180d481eb 0xa2413b81ac81ab 0x321407a80d5051e) (w 0x23c452a843d093a 0x11d423e89191246 0x12400888b908f2 0x12602887d10fc2)) (q (w 0x22e402486e31269 0x22e2028c1230022 0x12449a80110376 0xb542658a9281ab) (w 0x228419d809112e2 0xd940f1822f1362 0x1b64177817309aa 0x24d400888b900a2)))))) (q (q (q (q (q (w 0x35444381d50092 0x24d4177819880a3 0x21ac00888b90092 0x15fc277401180a2) (w 0x16bc2d688cc8093 0xa609c802880a3 0x2462f2803509c5 0x157206ac57f09d9)) (q (w 0x12f40af40d381a6 0x1de195807681eb 0x2264b980890691 0x145402b84a31215) (w 0x11fc20f83d30a3a 0x212c21283ab04ea 0x1f943df87471832 0x93c05b8bb1093a))) (q (q (w 0x442e98685037a 0x48e6e1887480af 0x15e42c8c1d00ad 0x29a0bfc47f0a5d) (w 0x92c04487a90fd6 0xa3a053c2dd0336 0x124c42a80cf0a4e 0xb742e987ff10c2)) (q (w 0x38540c0c0110016 0x2c0de847b10be 0x4402b8585014e 0x31b464181808317) (w 0x62c1e081390052 0x15c2c280a70016 0x142a014c1bd0022 0x1a8a02bc4930912)))) (q (q (q (w 0x96414140a785e6 0x222c40680e08303 0x7845be8473007e 0x1ea44fa87430fa2) (w 0x381a0c5c2590b1a 0x1c540f086110116 0x2cb43ec87d70e86 0x14f41bf83810c2a)) (q (w 0x66612c858d0a82 0x11cc4458171124d 0x179427041e596fa 0x75c00085bd083e) (w 0xea40c581988413 0x442e5819b1a22 0x295432089268317 0x62c1e081d30272))) (q (q (w 0x4401481bd117a 0x40426580a68317 0x62e0c580a792e2 0xa40c580a710dd) (w 0x249c32081d28053 0x145c2bd84ee8317 0x4044b881d70b7a 0x4460e80b68333)) (q (w 0xf0401484af0447 0x122404885bc844f 0x16e443a84c10ab6 0x2461f680d314aa) (w 0x190411bc44b03a5 0x88c24e8a55116a 0xaf2111c011044e 0x1ec40218065011a))))) (q (q (q (q (w 0xccc19040658e02 0x9ec57788ad10ea 0x9ac11e84e302be 0x75c2de819909de) (w 0x25c423988b5090a 0x4042e5824f0336 0x1b9c33780f2844f 0x123c38081e7082e)) (q (w 0x1740fc84770086 0x8540f082f700b6 0x1d0c2768b970432 0x169c2d687570e96) (w 0x15040c487a10f52 0xddc5178641086a 0x22d4636818508a2 0x22a4404809108ae))) (q (q (w 0x172c127819b0b1a 0xe5416684c301f6 0x40411383c111de 0xa411188bd12e2) (w 0x8a405540438022 0x1e946d18e1f0a76 0x1f9461d89730e86 0x52c30986150fd6)) (q (w 0x243478a0f02a2 0x11ec12c85c708de 0x24616f84af0b1a 0x441e080430052) (w 0x11cc4b889268157 0x124c67c82f709da 0xcdc6b785e50eca 0x16340cd85cb0dde)))) (q (q (q (w 0x11fc1c240f38022 0x121417b8d6d09de 0x26bc0f288f481f7 0x3ec1a0847b0eca) (w 0x82207dc1d704b2 0xd040af87670e2a 0x13c427782f7047a 0x75c16d80fb12e2)) (q (w 0x4412c80f3090a 0xf0402180290156 0x3ce04888c88157 0x119c17b862f0009) (w 0x1d9468883a119f2 0x1bbc19b8d6f0bca 0x12140eb819b0b96 0x4042c4809101e6))) (q (q (w 0xf0402180290156 0x13042d440918022 0x18547248b4e8157 0x163422581d301e7) (w 0x74a07dc2df0b8e 0x36540c88bb11226 0x4416f844b01f6 0x3ee04880430052)) (q (w 0x62a0a8c44b0361 0x626225888b01a6 0x2d3c67c82f70279 0xddc0cd81d300be) (w 0x130c2698a5508ae 0x163422581510312 0x10c014801101f6 0x12dc5e740438122))))))) (q (q (q (q (q (q (w 0x219c0b888548123 0x11ec320864310be 0xf0425785850b8a 0x174c02188590052) (w 0x34c43340fb8022 0x25405e88550c82 0x161422587fd10b6 0x4402188590052)) (q (w 0x16f410f402981f6 0x1a846ad85df0b5a 0x4044b883c10016 0x34e021802910de) (w 0x404069800b11dd 0x10c014886f12e2 0x10e0de8b6a8053 0x34e32086430499))) (q (q (w 0x75c14a851109b1 0x18c465a80e90156 0x2d041458bc708a2 0x3ee67e832904ca) (w 0x4f623d80431159 0x11ec0a8c2e1003d 0x34c4548011027a 0x13ea09ec02903aa)) (q (w 0x8f471283350286 0x12140eb85bd09de 0x2b9417482570287 0x22f44b8847b115a) (w 0x4f61e08029027a 0x1f443f085050085 0x22f423d830f115a 0x75406980110202)))) (q (q (q (w 0x120c09e41718052 0x4f61e0802902e2 0x7cc023845d0ef1 0x166c09483a11452) (w 0x108a0b8c1d700a6 0x131c11e8e2512da 0x75c0cc85bd09de 0x6260808971090a)) (q (w 0x4f40148de101f5 0x12140eb8b4901f7 0x102c07d418b916a 0x13aa07dc13d0052) (w 0x2ac286832d09b6 0x2b94036814702be 0x10c029811f16d6 0x4040a888bc823f))) (q (q (w 0x62c22c8043023e 0x22a400880fb0752 0x4f401481d501a6 0x143428884ee81a7) (w 0xf0c5e38c6d01d2 0x71419880d90d06 0x34c24080dd00e2 0x1ea069c029027a)) (q (w 0x1ee25782df169e 0x23b206cc15b051d 0x6f45b5847b08e6 0xa4008848300f6) (w 0x2bfa03dc8c901a6 0x157c1a28d710296 0x324002839b05ee 0x14ec68c837f0bca))))) (q (q (q (q (w 0x26144b987a50e2a 0x1f7c3f587e50fce 0x94c2ba8e45141e 0x4429082dd0ba6) (w 0x36444a40dd895e 0x218416980950322 0x161443d880f1182 0x18c423f859e812b)) (q (w 0x1c740b8863f01ba 0x39143f289af16fa 0x2540298043095e 0x75c5a48459005a) (w 0x1ec16e85d3090a 0x44069847b0052 0x1fac2bb808e812b 0x225458982d30cce))) (q (q (w 0xb7443d880f1182 0x92441781c0811f 0x1c5402183c702e2 0x1f5c3dc897313ea) (w 0x16145be87d90fa2 0x20b4445847b11ea 0xb45a4809508d2 0x1ec22c848503ae)) (q (w 0xf0406980290022 0x1ee0a181888087 0xba44bf899d1bb5 0x25cc03e8473113a) (w 0x156204acb7d0fb2 0x34c1e0809508e6 0x25601480430022 0x116401689b100f5)))) (q (q (q (w 0x10c4b88101012a 0x17745e940438052 0x122426d84eb09e2 0x2ac0af85110a1a) (w 0x2d045e3845101d2 0x2f203dc0430052 0xd9c00f40958b0a 0x134c2f1401f8c32)) (q (w 0xa4021807b0986 0x10e04e80e88053 0xae203dc2ed0329 0x2ac523409d863a) (w 0x15fc13140d38912 0x191406d40dd8926 0x5cc071806f0076 0x574220810281b7))) (q (q (w 0x13bc31c82c509ce 0x1394171847f04ea 0x122427184ec81f7 0x139403d411f8926) (w 0x12bc05b413d8052 0x50e0cd84e50026 0x50a0a8c42b01b5 0x443218029046e)) (q (w 0x10c2bf4143827a 0x5cc005836106ca 0x50e01484e50286 0x145c217815d1809) (w 0x57e0b984e5113e 0x11cc12881d7124d 0x50c01484e51a22 0x5c40a8891c82e3)))))) (q (q (q (q (q (w 0x50c014857f0522 0x2d340eb808082a3 0x11cc0af892702b2 0x4f40b9891d1a22) (w 0x21bc0088c4f023e 0xa427281510286 0x10ac06d80dc8103 0x1394627808101a6)) (q (w 0x5cc008886f0522 0x21a2040c1430052 0x149402d805d091e 0xf146a286210a46) (w 0x200443b807b049e 0xc8c1d3887318ca 0xa427282f7063a 0x440cd85d30102))) (q (q (w 0x20c67a811e80bb 0x11cc28e8c650026 0x5cc2728883013a 0x3b4057407b85c2) (w 0x1943738d850176 0x16c2398975005e 0x187c1b685230a4a 0x3040ed87e50c42)) (q (w 0xf144ad8cf50026 0x34c15381af143e 0x5fc1398e390cbe 0x75c03d84810a12) (w 0x182420f85e509d6 0x1bb439e87bd067e 0x16342e984e5049e 0x17409e82e10336)))) (q (q (q (w 0x17601480810022 0x2154191800b06c1 0xa4272817300ba 0x10c03f405d8102) (w 0x12040f18e39045a 0x1394191817306c6 0xa4040805d1116 0x88407581dc80bb)) (q (w 0x19615882b303ee 0xd841af81610ef1 0x1740ba8dba80f7 0xe3a03fc0290afe) (w 0x11ec48e4081890a 0x139c5b5830a8107 0x5cc5538363118a 0x17403f80af89ca))) (q (q (w 0x1614008405d8052 0x1a846ad834280ff 0x13ac28686a28177 0x25c4272836100f6) (w 0x5d4021836480f7 0xa4272807b0afe 0x17401482ef00ba 0x10e23c83c08053)) (q (w 0x4843e8405d8052 0x36e23c802880f7 0x12a443a807b12b1 0xa442c80110b1a) (w 0xa410688bd1c0a 0x1f44079865c80f7 0x16342e982dd0ac2 0x37603d805d0022))))) (q (q (q (q (w 0x11f40b1852711d9 0x174c3ff844908ea 0x36546f681910496 0x1ec0148011019e) (w 0x37606e82730902 0x3ae319843d0541 0x222c416844b03d1 0x37b401e40ed8022)) (q (w 0xa406e80ed04e6 0x254008403d80ba 0x190c3fe885b0896 0x21bc0058bed10aa) (w 0xf602e807b007a 0x21d202ec47903d1 0x3814008880903d2 0x220a03dc02901b6))) (q (q (w 0x6c45f682bf14aa 0x1a1423c84750782 0xf4008802905e6 0x1a8400a86a2812b) (w 0x121c08740159ab6 0xbec02c808d0942 0x6c1fa8be5076a 0x1c9c3a289f50f3a)) (q (w 0x4443b1876900be 0x163423e84791bd2 0x66c04a815305b6 0xa4008807b0496) (w 0x54c16d85cc80b3 0x11d442a849f0c86 0x10c225800b17da 0xf434280290022)))) (q (q (q (w 0x115201ec05910b2 0x166550856f0baa 0x340202fc1af053d 0x114203dc4df0a6a) (w 0x3a2046cb6b022e 0x2b942288bc7022e 0x25623c83c11682 0x190c43080390c31)) (q (w 0x2d0403d40398b0a 0x305408b828880f7 0x1ec5b58c8508a2 0xe65a080110072) (w 0x229409a83031115 0x10c01b80390b42 0x172c01e809504a6 0x2d201bc0290022))) (q (q (w 0x8445f682cf05ce 0xdc01e801105e6 0xe41798ae48073 0x173201bc037007a) (w 0xe616d81530c7e 0x273c006407b8022 0x1b41e58cb50166 0xaec5a089451986)) (q (w 0x11e41e0832901ca 0xa403d84930b36 0x1ee01e8053006e 0x111c0f8856509e1) (w 0x42408d80a10916 0x1b41e58cb5094e 0x2dac19482bb1986 0x124c2cd84790782))))))))) (q (q (q (q (q (q (q (q (w 0x14c03d851b0072 0xdc01e80290022 0x190c016887a8073 0x54c2e6847d0c82) (w 0xa4008803905b6 0xdba01bc037007a 0x22d406689c304ee 0x2d042298c8508ea)) (q (w 0x14c23c83c101ca 0xdc01e80290073 0xde01480371a96 0xf6029816501d1) (w 0x109c46281af03d5 0x13b427785e5097e 0x121401b80110a42 0x10540a6850680f7))) (q (q (w 0x14064877709ba 0x157c2f2839b073e 0x15d41d48521084e 0xd6c6e040958c7e) (w 0x2540d781eb118a 0x14c014801100f6 0x1a5a03dc485006e 0x354420383f3133a)) (q (w 0x25c44b38a9305de 0xad204ac037092a 0x2d04066821b190a 0x28e448e892701ca) (w 0x2a243d284750fca 0x28623c85cb00a6 0x7ac13480c100bd 0xd4c1a8889b01ce)))) (q (q (q (w 0x41c44082f7063a 0x2b2c0f5405f806e 0xa1c23383570736 0x1ec318862f0936) (w 0x1e744a9869500be 0x1d344c287a50e2a 0x1f7c3f287e70fd2 0x24542548a39090a)) (q (w 0x4c1fd88191102 0x15d42e580530a42 0x64408384790c7e 0xdc01e80950142) (w 0x17e01484750022 0x33f410d8c8506dd 0x64402f8b41160e 0xdc01e80950142))) (q (q (w 0x35202fc0110052 0x25c405d803b13a6 0x17c0058037092a 0x1f9461183b28077) (w 0x148414782070f4a 0x2c00885750b96 0x1ee02f803b10de 0x11d44328e4910cd)) (q (w 0x21bc03d82e108f2 0x172c02f85210076 0xee01480110aea 0x172c01d819b1add) (w 0x38c4014403b8022 0x314a02fc0950076 0xdc52282fd0c6e 0x54627838280f7))))) (q (q (q (q (w 0xbbc06b805f00f6 0xa4008849512e2 0x46a02fc0370076 0x266c26285930802) (w 0x1ee014848514aa 0xa3c23c800311d5 0xe01b802905da 0x1ec2058bc71969)) (q (w 0xc23c88eb1682 0x41c02f803b074a 0xa3a001c029006e 0x11f4001407b85da) (w 0xec0148e310052 0x66c3ff88f48007 0xec02f800308fa 0x2202001c0110052))) (q (q (w 0xcfa01dc865020e 0xcdc05b87bf09fe 0x7fa02fc58d0336 0x19414f4095839e) (w 0x97c031406584d2 0x18e2cd8b6b167a 0x3a446286871679 0x1e66298bc700f2)) (q (w 0x18c7058b4112a2 0xc014847508f2 0x1aec14440a1806e 0x11e443280b38856) (w 0x28601480a10016 0xf4c00e84911591 0x6b4011802701be 0xa246a9828f04ee)))) (q (q (q (w 0x5200ec2ed02ca 0xdc014897105de 0x160413b8094802b 0x13c41938325094e) (w 0x2a4c06b85df09da 0xbbc3258d5b0176 0xdc014897112ce 0x2840ea80030926)) (q (w 0x75400e80368047 0x125400a40278142 0x9c014845b006e 0xdc24a8022802b) (w 0x8c022888a8047 0xdc00a844b0362 0x17c05080110006 0xe01480110142))) (q (q (w 0x124c29884e30ad1 0x8e2d583da802b 0xb2013cb410119 0x22b404788951772) (w 0x1f7c4d9815b004e 0x441668a2108fa 0x8c37040278006 0x8e134830d0d62)) (q (w 0x35441f9899d0b49 0x5c452402985de 0xb617182ef0016 0x10f413b839d05f9) (w 0x21bc4328867148a 0x2c5f68854806f 0x8e16a8022808b 0x2d04031807911d9)))))) (q (q (q (q (q (w 0x97421e888280bf 0xb7468d407988a6 0x38e2046c0030022 0x8ec27c408f8396) (w 0x14646680510dfe 0x6dc385870f06f5 0xc0453c87f10fea 0x19b432485cb1752)) (q (w 0x15d429082690006 0x8bc19d40958022 0x5cc26a836503c6 0xc52050c6d905de) (w 0x5540cb819d04aa 0x148467a8d311736 0x4450f87df1366 0x2d600186490cc2))) (q (q (w 0xc3418080330129 0xfe204ac0110006 0x28205bc4ad0842 0x38d400840a19362) (w 0x6bc12081ea8177 0x19b418683011782 0x1fc31e80110b96 0x42064c0030bd6)) (q (w 0x11cc126405d80ba 0x22c00d8e0681ab 0x10940f0854105d6 0x1f443df874313ea) (w 0x172c46883370fb2 0x93c008819b00fe 0x22b401c88588037 0x6a201cc003004a)))) (q (q (q (w 0x4a405d81910192 0x35441f9877b0f5e 0x26740018475004a 0xda06bc03905de) (w 0x11d44ce80d708f2 0x32201bc03905de 0x44c05d88a50322 0x23d400184f700c6)) (q (w 0xde01c803710de 0x41c4ce83f30f85 0x37da05dc2ef1aa2 0x2ec42f8855037e) (w 0xdc001863d0072 0x2ee083888a8073 0xdc01c88bd10de 0xf0201bc003004a))) (q (q (w 0x22b445a847901a2 0x4400187c7004a 0x183201cc03708ea 0x1743ec802f0066) (w 0xbe127801111a2 0x11e444085370581 0x26740dd802f08ea 0x344009403385de)) (q (w 0x23d427b892708f2 0x1f1c23a80390066 0xce0018011006e 0x34ec023850f1a2d) (w 0x14c1d081290792 0x22a404a82570b36 0x2b941ca88ad0066 0xc01288bd10b2))))) (q (q (q (q (w 0xf04261806c806f 0x22b40198053006e 0xc01288bd10b2 0x3541e040378522) (w 0x9443a88590652 0x1dea01bc0370006 0x26741f9872909f6 0x1b640208d5102e6)) (q (w 0xdc019803985de 0xa4400180a10083 0x2daa02ec0370066 0x21bc01b803302e6) (w 0x2ea02ec05d11ea 0x10602e80370082 0x21bc00581df10a9 0xdc02e804110be))) (q (q (w 0x37d412b40378066 0x17600d88750083 0xc0128033006e 0xa742d6809280db) (w 0x3e46ca83bf02fa 0x115c4c98a491612 0x130c38d82890e3e 0x754215806d0782)) (q (w 0x196413988bd115a 0x94019801b10ea 0x4400180370f8e 0xbbc5f680a080db) (w 0x97444540938006 0xcc04988f50036 0xc01b87c703aa 0x11f400dc06d0022)))) (q (q (q (w 0x130c63684de8067 0xde1d4847b0782 0xc03f822b0021 0x2164019803680db) (w 0x6c0018025117a 0xbbc0148b8a804b 0x2b3c23d8b8a8053 0x35441f983d707c6)) (q (w 0xbbc4ce80b10036 0xde01280330126 0x21bc23d83af1239 0xea40198173006e) (w 0x118a012c0250036 0x6c012847b08fa 0xa2a00dc0030022 0x9d43d284530146))) (q (q (w 0x9c50f81470fca 0xf043428b41059a 0x6c001866108f2 0x31ec38e40258022) (w 0x267414782dd04a6 0xc0128ae517da 0x9600d80110b96 0x6c03f808d10b1)) (q (w 0x91c1c68ae4804f 0x9c001801b0022 0x155c170801e8067 0x18f400880331682) (w 0x9c01280030036 0xce23d83c0803f 0x314c2ab827503dd 0x6c3428b4109be))))))) (q (q (q (q (q (q (w 0x7c01983a9004a 0x13dc009401f804e 0x9e3428479004b 0x23b402383070ef5) (w 0x1ac44f18894806f 0x70c299818f03ea 0x1d5c01b8277033e 0x287c05a87df08e6)) (q (w 0xc00d86610022 0x2dac43d88c1101e 0xa2201bc10702e6 0xb3416b83f31962) (w 0x5cc5b588eb006e 0x7c001801b004e 0x24e00e801e806f 0x18f46728ad50819))) (q (q (w 0x287c3ef89b300fe 0x44001801b0cc2 0x23ec18c835c812b 0x215c2b8817d15f6) (w 0x147c1c0837f0046 0x440c882071c42 0x7c00d800300fe 0x215400587fd10b6)) (q (w 0x24c04a85e5051e 0x215405a86570742 0x26cc3d288670e56 0x1f7c3f284730eae) (w 0x6c3308011143e 0x216c00f81730006 0x72049c00b0ffa 0x217c432809305c2)))) (q (q (q (w 0x6c0018027006e 0xb846814037803e 0xf6031803d0a42 0x225423a839300bd) (w 0x21ec34284f70226 0xc00d8b41007a 0x41c00885cb00fe 0x172c5a0803d0b66)) (q (w 0xf600d807f0022 0xdc01e800b0165 0x9540324037803e 0x3bc5c680c11936) (w 0x1374434812f10f2 0x18f4520830d04d2 0x1d5c3a680370752 0x1e946e787df1366))) (q (q (w 0x1b42e5807f0fca 0x198450f87e70e2a 0xf600880030036 0x1ec07180cd1bb9) (w 0x2b4c1d6858680bf 0x6c00180110a42 0x1f943d287df130a 0x2cbc157837280cb)) (q (w 0x7d43198637088a 0x1f7c3ab86b1007a 0xc00d8661143e 0x8d45c5403d8022) (w 0x198450f8065007a 0x17c023803b1032 0x4400d802702e6 0x11ec23b89150006))))) (q (q (q (q (w 0x17c170801f006e 0x11ec23b891502e6 0x6c0138037003e 0x18dc4b4403d8006) (w 0x11f408384df0c8a 0xf400f80370752 0x11ec0868864807b 0xdc01e805f8752)) (q (w 0xcc02e401f803e 0x9c00f808d0782 0xce001807f0036 0x1e2c38187350df9) (w 0x16c29285ef085a 0x30f439e83f1010e 0x347c6a28c2f186e 0x1fc2e582e10dda))) (q (q (w 0x93c0cd801b0cc2 0x44001801f0f8e 0x7c0ea801c806f 0x1e946ae40338066) (w 0x287c61787e50762 0x198401982e1006e 0x6c013801f0336 0x9e001801100fe)) (q (w 0xce43a8df51169 0x1e4229843d11d9 0x1f943d28e2106ee 0x66c019801d1472) (w 0x6c0ea808d0f8e 0x11f4017802700fe 0x11d40088003003e 0x18f4013844b03a6)))) (q (q (q (w 0xe00f80110006 0x312008c0cb0899 0x96c214401b8186 0x7e2198518803b) (w 0x201a013c38310e9 0x14e4001402f933a 0xde38380028067 0x160201ec31d01f5)) (q (w 0xc295827508fe 0xa340fd863880b7 0x176001827508fe 0x228a032c1830fa1) (w 0x1b60018597079a 0x69c300821b0d19 0xc2958599152a 0x1fe054800280f3))) (q (q (w 0x2c58c81250fc9 0x18f403f82cd05da 0x179421d408780f2 0x152457e83a3077a) (w 0x114c56483e30a96 0xa1424e80ab00e2 0x10e417682e30016 0x68c05f83ef00aa)) (q (w 0xfb4289844d0356 0x80403c8087163e 0x32c2038c0030896 0x2f440d585cf043a) (w 0xbb44ce8289051e 0x9e001833d004e 0x1644043c5cf0011 0xb84321807f0016)))))) (q (q (q (q (q (w 0x164403a407f8952 0x12a403f885510f6 0xc100802705c2 0x10e41428638804f) (w 0x34c0d581a3017e 0x1e4013807f963e 0x14ac22580710926 0x1b471840278006)) (q (w 0x832036c47510ce 0x1e403682610266 0x11f4383887a80db 0x2162036c00300da) (w 0x1bc27a407184c2 0x295428e85171a56 0xfb409c81bd09e6 0x1c42c8846c811b))) (q (q (w 0x1a442a40718c7a 0x23403888751002 0x18f4036870708be 0xc01380790896) (w 0x217c2c7838680db 0x2c02e807190b2 0x2b470f814e8127 0x25cc3a187e10e2a)) (q (w 0x25643ec87d10fae 0x25671580930b22 0xa5c14d82290035 0x25840d7861d0032) (w 0x22d416685e501d6 0x64c6e6801d0c72 0x1c5413a805b00ba 0x1f5c447874d0e86)))) (q (q (q (w 0x2cb410e87cf0fb2 0x14ac40488ad0b9e 0x164412786430926 0x387c034401b8006) (w 0x6c4ac87d90e86 0x112c32180930b22 0x6e00184930a56 0xd2c1058d7b06e1)) (q (w 0x1a45a785b9087a 0x6c43a880110aa 0x14ac225809501a6 0xc01b849300f2) (w 0xbfc2a285668037 0xe441d1801d89c6 0x14ac09c84f314aa 0xfb401b849300f2))) (q (q (w 0x8cc29f405d8006 0x1794002831b09ce 0x1c546d2860905ee 0x92c3f587e712e6) (w 0x18e4220805b0b9e 0xc295849304ea 0x115c00e8390800b 0x16c1d18005062e)) (q (w 0xdc24980790a56 0x1741f680d30b9e 0x1b400d40058006 0xdc71b401b804e) (w 0x78420c88a4803b 0x64401f80c105c6 0x2c7c289844d017e 0x23d42ca844b003a))))) (q (q (q (q (w 0xc03c886f006e 0x124c23e807e803b 0x14ac225824f003a 0x23d403c886f1116) (w 0x19fa00ec003006e 0x35ec22988a50772 0x249c21e8657081e 0x23467c876108ee)) (q (w 0x117c182847d07da 0x1e4437803711ea 0xe42013c003117a 0xc295855305fe) (w 0x23d402d820e80d3 0xc242c0405b806e 0x11dc3a689b3124e 0x22941c28af50ec2))) (q (q (w 0x9c23e80d300b6 0x23d400e88bd04b2 0x190c03c803710de 0xc295801b1116) (w 0xc0058d9c8037 0xa00ec00b174e 0x69c00140278716 0x1b62a7800280b7)) (q (w 0xa03fc54d0005 0x152c001408d8a92 0x2562ed80028127 0xa051c1a30005) (w 0x68400140a98356 0x2b62a380028157 0xa059c5510005 0x31ac00140b58bb2)))) (q (q (q (w 0x30663980028177 0xa061cb1f0005 0x35ec00140c58722 0x3364f880028193) (w 0xa068c8230005 0x367c00140d597a2 0x36e5f9800281af 0xa06ec66b0005)) (q (w 0x63400140e599e6 0x3a62a1800281cf 0xa075c4fd0005 0x228c00140ed930e) (w 0x3ce2cb800281df 0xa07dc84f0005 0x14ac00141098f2e 0x43e5598002821b))) (q (q (w 0xa088c95d0005 0x1fbc00141138b32 0x47e40d8002822f 0xa090cae10005) (w 0x243c00141259b12 0x4be0bc80028253 0xa099c80b0005 0x1804001406180c2)) (q (w 0x4e61098002826b 0xa09ec3990005 0xc4c00141438a5a 0x12e0258002829b) (w 0xa078c0f10005 0xc44001414f872e 0x556208800282a3 0xa0acc3890005)))))))) (q (q (q (q (q (q (w 0xff4001415f88c2 0x59620d800282c3 0xa0b8c0330471 0xa8c00141758a06) (w 0x5f61ff800282f3 0xa0b4c1690005 0x2fc001417f86d2 0x60e48b8002817f)) (q (w 0xa0c4c20b0005 0x7f4001418b8402 0x63e1568002831b 0xa0c9cd4f0005) (w 0x72400141418282 0x65e1f58002832b 0xa0ccc3cd0005 0xa04001419b9a8e))) (q (q (w 0x67e17a8002833b 0x2620d0c3d50005 0x5ac00140338066 0x5ae24c80028133) (w 0xeea001c7d50005 0xaac00e8591024e 0x7342db84f8803b 0x1964086856d0ace)) (q (w 0x7600e801a8347 0xf5c3ee811b01a5 0x4840658b0907c2 0xc8c71c82a70396) (w 0xeec1398659003a 0xb64008401d8036 0x4846ca80a30f92 0x7600d801d0237)))) (q (q (q (w 0x68441385b10bc1 0x3cc0cc817d0872 0x234229419982b2 0x28c21c81a10346) (w 0x4846f68d950746 0x312046c2730332 0x68e0d084550912 0x434245843f0955)) (q (w 0x15cc03a85c0834f 0x51c062807f099e 0x1224069849d0966 0x10e40d081a308fe) (w 0x1146ca82cd0146 0x69c0b481210512 0xa44086808d0332 0x37b4107404584e6))) (q (q (w 0x74022819911ea 0xf7200dc01b04e6 0x474546401d8b22 0x47c05a83e6808b) (w 0x1d626181590286 0x12c0a081510341 0x25405a812c811b 0xdac1338084825b)) (q (w 0x1f3c5b640858fc6 0x18f403c885b010a 0x165438c8a8c810b 0x21dc18280371182) (w 0x214454807910b6 0x233a042c01b11be 0x9cc4608ded08ee 0x2140a0c01b006e))))) (q (q (q (q (w 0x15b43928566810b 0x11f44604143821a 0x22a20a8c01b006e 0x874448803d000a) (w 0x17400e885b0b9e 0x21dc46f803700f2 0x214249810d0036 0x3cc00a400582a2)) (q (w 0x71c088401b80ae 0x160a08004807b 0x15e27c823103d9 0xad202ec6e30009) (w 0x1604064834b04ee 0x12c0868657087a 0x2d40354085800a 0x11d40b8406b812a))) (q (q (w 0x12042c08508fa 0x2ac02b4111916e 0xf941f0813d0386 0x2d4c03f40578226) (w 0x15c035810f0212 0x36c269810d0226 0x372c38840578986 0x3e417482f30016)) (q (w 0xfbc1f68537033e 0x4441d18057003a 0x214261807501b6 0x15e02e80050c7a) (w 0x3241a581890569 0x14025810d087a 0x23b202ec0570926 0x2d417f406b88ea)))) (q (q (q (w 0x66c1f04075821a 0x111c0af818900ff 0x12c086843f0976 0x3a404a8068810b) (w 0x12c22a80590882 0x1d42498085018a 0x11f44c0405980f2 0x1d40428059099a)) (q (w 0x17401b80790746 0xde02b8493000a 0xdc08083ed033d 0x1fa01bc00500ae) (w 0x12ec5c4815f04fe 0x15e32c804b087e 0x23402cc04b0259 0x1402b865904e6))) (q (q (w 0x17c407d4005806e 0x195c08680f30742 0x4340798050806f 0x11e4002802480a3) (w 0x15e02d810e804b 0x2c4ce80d5051d 0x2cf4023836e80bb 0x16c0e381c30166)) (q (w 0x140868133026a 0x1a60028042808f 0x2ea03cc3df1179 0x2a417e407f85de) (w 0x23623c814c810b 0x1a401282ef000a 0x124c25e803c804b 0x156c0078142807b)))))) (q (q (q (q (w 0xbc40aa86a3065e 0x2ae08f80f30096 0x14a2023c113008d 0x179423f831d119a) (w 0x87421b889b1962 0x25643eb87150b9e 0x43448e88650b22 0x5f407982ed0926)) (q (w 0x382a062c479000a 0x2a43e440c9800a 0x36e4ce8537051e 0x383c06284790191) (w 0x3160238025000a 0x247443280651659 0x32623c80050c86 0x31406480051c1d))) (q (q (w 0x93c1214047808e 0x2ecc5e7898112b2 0x2ae055832f003a 0x12340c4808507c1) (w 0x16fc05584d7088e 0x259c54981551ab6 0x12c24a82ef00fe 0x124c002810d008e)) (q (w 0x80a012c069004a 0xb241968555002a 0x59422280f70a52 0x13405940478a6e) (w 0x233401b80a309c6 0xde079810d01de 0x18e4002815b008d 0x11e249810d08fe)))) (q (w 0x2392026c47b10f5 0x7b43ef81af0e9a 0x2ec44d83571832 0x16c1e08013032e) (w 0x22d404c88ac80d3 0x133 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1153043564357484640),(1,15234908292),(2,1744998),(3,128657491853445),(4,4612217502564025598012),(5,12684951592),(6,128657491853459),(7,128657491853475),(8,106115154206816),(9,17181605972),(10,1058473466921992294),(11,56628808704041),(12,10920940892388331929605),(13,9445791402919644151904),(14,13423149161),(15,633892403614589549385635463264),(16,15384967403577018654725),(17,63477005789805021559965134690178875396),(18,12214648929),(19,14295834821),(20,139101174308948),(21,1711436584052023325),(22,7121294485148759023671),(23,846778995399753786),(24,8523522113),(25,1134975282663981096),(26,60480052191273),(27,76170259640996925048602726),(28,1139516819939000392),(29,954869229512212520),(30,96218609860710),(32,105565397884992),(33,14228652129),(34,206725098496124),(35,70124597421665160610496540),(36,77380476935380689034018942),(37,2072827),(38,109963377287222),(40,1067471322676715622),(42,900812294115631236),(43,15839076454),(44,1139545961561538738),(45,1384613),(46,1376296),(47,106114146967592),(48,100616656453734),(49,110513871986790),(50,207266331238429),(51,9445872513899808006240),(52,70125519718313909386117175),(53,117661166739528),(54,129757943185572),(56,76169706198144516138393640),(57,463906499773931552),(58,76473228952152731842232422),(59,842273746773327974),(60,1135023667215851644),(61,12953354268),(62,175926223003703),(63,16980123817),(64,9445858983856384753760),(65,138552693194825),(66,16980123781),(67,563014831587426364),(68,8782540878925962670389389932396572),(69,1657384043479703561),(70,14228619361),(71,1107989974220038246),(72,76473192162259470480310312),(73,15906414757),(74,16980484301),(75,968380034636390536),(76,7084310888722358403136),(77,16510279830),(78,1153027620029595774),(80,9334921796091949080672),(81,1351843),(82,9445638295379881943136),(83,139096677416988),(84,1351813),(86,15906709669),(87,869299193029574752),(88,139102919336032),(89,127558517031076),(90,16980484331),(91,1039902277133142335741650771980),(92,1581243),(93,1540265),(94,37783285762979102328365062),(95,1540180),(96,1139541012483883066),(97,1745060),(99,108205576227021756977438787),(102,8560307180278673342596),(103,12282298527),(104,14295834812),(105,138003004506208),(106,11074158632),(107,16980074536),(108,12550701084),(109,16912973948),(110,138542827675688),(114,75566940505900419368132786),(115,1022420481452892314),(116,14161322130),(117,107763482263654),(118,14765695177),(119,7933005275287042408550),(120,116559575031910),(121,15638012006),(122,1076448830084137056),(123,102814740275228),(125,129755862302822),(126,11806208973589176516637),(127,120409141239955),(128,141304223744096),(129,981871590588432413),(130,141295768019041),(131,12953510057),(133,1153043564156158048),(134,1859686),(137,15637749862),(138,138551351525437),(139,1071974922103079014),(140,4612217502563958489148),(141,1135013221251383398),(142,16912449641),(144,1499269),(145,105557411733558),(146,12617924741),(147,69827377823773),(148,117111478624359),(151,124258304204933),(153,116559575302246),(154,1384595),(155,9298118390382504935527),(156,140754468831419),(157,69827377823836),(159,77380033961302096868261985),(161,74357498087362688529481830),(162,14363033697),(163,1135012671898730525),(166,14228619348),(167,1139527816599543872),(170,140754468823228),(171,63145794518837358695753517029285961756),(173,12685107228),(174,122610244370528),(176,13490323625),(177,55314924013425935224979484),(178,14161510546),(179,842273747578830974),(180,109963445084262),(181,1135034662936535164),(182,77379443665492290066333822),(185,12953329760),(186,140754468700348),(187,633900867054692662054654632032),(188,139104127500435),(189,5071132297587339363195239940677778),(190,13489971302),(191,1532073),(192,292185284884727354350849261596),(193,1745065),(194,16577691861),(195,75566940505900969257918627),(197,1745097),(198,14295793847),(199,9445872482010748682304),(201,14295834793),(202,11946573864),(203,12953542825),(205,120960574709893),(206,139104194748586),(208,137453047832678),(210,900817243528798345),(217,106113677393948),(220,15237479035874547523631),(222,10805313564),(223,968384433756758134),(225,92919941062758),(229,100616522457190),(232,783718705347731559),(235,122609975935072),(262,9298023796643555967004),(263,138552827412553),(264,1139514071159619612),(267,7121267467951457419360),(270,563009331009085481),(274,1441220604597706784),(281,100067035119783),(287,69825901027369),(290,563014831587426333),(296,1153043563887599712),(299,117660629770304),(310,8782842961082180524517151495118903),(311,1053962173800874184),(312,117661972979867),(318,7748489605218716289179136627228774),(330,118209178312800),(340,74356354321664028827607142),(343,68310876614821645363994726),(347,1711436583045398557),(360,8117414171977224183836),(370,74357719601438150637248614),(374,12953559068),(377,16980090908),(383,584378731273421983326170759270),(398,106115691405438),(401,106115691372670),(412,5111776358256964473278114748235878),(421,1126035161941205139),(426,77682560577622833787977875),(428,113945870481970540329541638),(439,108312768168068),(440,109412279795844),(441,116009349562500),(442,74357719610440953254690918),(446,1053962173263855674),(449,106115086336028),(450,9297996782744185086015),(457,572025879065485367),(458,139100905013306),(465,14362935495),(466,13423403111),(469,103908144267292),(475,9298023757608678400028),(480,14228652116),(487,118209782243430),(488,13490069600),(491,112710814679172),(495,14228119617),(496,120407396073604),(497,129203489095812),(502,14698586208),(507,1107986124922576999),(509,116559574958164),(516,1134997274373136449),(521,1765436344710070278),(526,563017030879207484),(536,963870387694878865),(540,117112149655684),(541,563010432735191069),(545,572025879065493545),(547,1126035161941237907),(551,6368991072266166685358399179300870),(559,141304157175935),(562,89470250856639041773027344),(565,10920936398135492943908),(568,819723305526558748),(575,16845856894),(576,16577388670),(578,16577650814),(581,16846119038),(585,16576921702),(586,141304224292990),(594,1711436583984922653),(600,135804652871806),(603,139103053766752),(604,141303821623422),(606,131403384602726),(609,139103053717600),(612,121509792972828),(616,139103053717532),(617,139102516306016),(618,139101174480992),(625,131407411134566),(626,141300197212256),(627,122606217838688),(628,262470491963644309505084358662),(631,9445859000900962992254),(632,9445859000902036996222),(634,1004422578033639551),(649,12953124960),(651,1153043565162791008),(667,1540259),(685,128657491853511),(689,128106460668006),(691,9076870068534930620518),(693,1071984267951915110),(703,106115691053182),(718,9297978760649094578279),(720,1531932),(721,128106527785063),(733,1697987359029395497),(734,9445858996502446194784),(737,70730204196261326381629536),(738,4612217502564025598017),(740,12952797193),(773,309520675568286682230196248582),(812,16577388646),(841,14610114065644726231046),(876,141304224292960),(888,7708107968794513469805570184945670),(897,3252489),(906,3481969),(917,118210453495904),(929,3547433),(934,3383607),(939,3383611),(957,900808995714924616),(960,756693807639068712),(983,963859390498111574),(992,864780198695960640),(993,819744202422255670),(996,1134996176338190460),(998,954852191243370580),(1008,3416445),(1027,837758600931737658),(1045,1071984266945257574),(1047,1441187618913230865),(1087,869295345343004774),(1124,138552827412565),(1165,94019519832167),(1196,25233784887),(1200,4612235522460361752636),(1203,1153060609606910145),(1206,864796144299327633),(1209,3547457),(1218,3383655),(1226,14020088513048594620445),(1230,1540243),(1238,14362271847),(1239,3449209),(1241,3383679),(1265,12953542820),(1271,138550947848221),(1283,8560194562796574277764),(1291,4353900011494855540768),(1308,208915598680093),(1313,1053962173935091798),(1316,15235514581),(1321,138001259675772),(1350,25233973352),(1370,1396215947962236935),(1373,7859042638813111222300),(1374,11437445230550093021225),(1382,1107989974220087459),(1389,140754468700347),(1394,105565734117440),(1412,9224480020230516654212),(1427,16040419490),(1430,25233899561),(1439,1108007019066613958),(1445,7971754542700766831703168538165252),(1446,9298154428528259072029),(1447,14362787959),(1449,108312969625746),(1451,1711437685778513980),(1460,109964048375872),(1466,100616992120976),(1481,1053962173263904832),(1497,1053962173263822902),(1498,35738087776297),(1510,1720444883556638779),(1511,1053962173263708200),(1526,1540279),(1548,25502392379),(1576,118211795796151),(1590,14765695155),(1608,1441220604597878832),(1610,1333122667527872519),(1624,12013568058),(1628,25233776681),(1648,139100973129882),(1660,1441187619047546909),(1662,1343635),(1672,138551887888469),(1700,3080295),(1701,109964048474176),(1705,1540283),(1708,1711436585864364092),(1709,1153060609606656188),(1718,14429962423),(1729,69827377463337),(1738,1499300),(1757,11342708881),(1766,1657393389731905584),(1780,1441187617638187037),(1786,1761463),(1797,116561655111764),(1803,1333091880732508168),(1806,4353900011493580341277),(1807,162738995732487),(1810,7084410014100092207265),(1813,109963377385526),(1819,138551887888481),(1820,135252682399910),(1822,61146678563865986087186138034604310534),(1826,208915598639133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2482633 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x26403180f10199 0x44c034847308f6 0x141ef805b021a 0x4d40e183e280c7) (w 0x21ec002817d0266 0x18c44085e108f6 0x44c0598403000a 0x18e02b805b021a)) (q (w 0x24740ea847b0065 0x18e0318033800a 0x141e082ed0299 0x1ec4ce80d480d3) (w 0x26741b8409985da 0x7640d7856b0157 0x1ec0c880a30152 0x1d0c38a8dcd0bca))) (q (q (w 0x164412787d90fae 0xbb431e8099165a 0x17e02f885e8133 0x45c06f862502f5) (w 0xf8c1f0837106ea 0xbc17682d107ae 0x764658803f035e 0x64405180a903c2)) (q (w 0x127430485e500f6 0x4ec2e78c19049e 0x1d0c3f0871500be 0x2a343ec87d10fae) (w 0x6cc04c857301e6 0x14407d402f85da 0x11cc45688b500bf 0xbc00283df08f6)))) (q (q (q (w 0x1ee012806300d2 0x11cc45680ef1169 0x28c1ef809988f6 0x14034802f00f6) (w 0x2192017c063004a 0x2cb402e40699b06 0x2d5c3f289af0c7a 0xbc1708069095e)) (q (w 0x17a017c00500c6 0x26445688b50146 0x36a02fc47b08e6 0x9b43e4406985da) (w 0x278c67e88a513de 0x17240f0407b80d2 0x5f40b5807b0322 0x1ee3a1810d01e6))) (q (q (w 0x113c1bc85d1016d 0x2292011c30d0046 0x23d401080230172 0x26bc3ab89b300f6) (w 0x93c3e787d90fa2 0x20b4034811d008a 0x21bc002891d11be 0x18c01780791116)) (q (w 0xce2010c025000a 0x70c1b7817d052a 0x2cc2018133026a 0x44c02d8057007a) (w 0x124c0128005021a 0x2a440340238042 0x267429b828f043a 0xbe2e782ed0706))))) (q (q (q (q (w 0x256401b84731105 0x12bc72287e5135e 0x26bc4ac804d0b22 0xbc2578e450fca) (w 0x4c02e809d0b22 0x11600284e502e6 0x124c29b80ab0285 0x55a031c17d01e6)) (q (w 0x1f8438a888f1122 0x1f5c333807992e6 0x2cb44b087d90fa2 0xb34005815b0b22) (w 0xf0401b8b4f00c6 0x8401180450b9e 0x32031c005004a 0xb441d184c905fe))) (q (q (w 0x2c24056834b088e 0x9d4092828d008e 0x6f4249810d08fe 0x1e43eb40478a6e) (w 0x2cb410e87d90fa2 0x173c1e0864300e2 0x940108023008a 0xf040268063000a)) (q (w 0x940108023008a 0x11a038c063000a 0x8c031807102b6 0x182a023c0250042) (w 0x219c44188cf103a 0x132031cb4f116a 0xdc00e80090c86 0x173c170847300c6)))) (q (q (q (w 0x1141e08047095e 0x1401280210046 0x247401b88c8803b 0x24746888033000a) (w 0x76010801d000a 0x86025809500cd 0x124c0a180f304dd 0x5542ad800f0142)) (q (w 0xbbc03f80b10042 0x95a007c0050db2 0xf04018805700a2 0x740028025001e) (w 0x3c1e0803116d2 0x8e00e8005004a 0x9d456d84b700b1 0x43413b82ae8067))) (q (q (w 0x111c0bc403780b6 0x389400f40458096 0x12dc0ae84ef12da 0x1141b7817d000e) (w 0xf40198205006e 0x2d401184930202 0x16c02b80eb012a 0x74007804b021a)) (q (w 0xc402f4007804a 0x1c002800f0782 0x4e200fc025003a 0x17942dd40238066) (w 0x57434f84f10cba 0x190c080804b096e 0x8cc0ce40338b22 0x2e4a00ac4e3002a)))))) (q (q (q (q (q (w 0x8443a88590066 0x3d427840338202 0x12c25b815d0a2e 0x5201bc1010926) (w 0x40403a801b0ac6 0x2ecc5da837c802b 0x540198037179e 0x124c08080210046)) (q (w 0x740078007003e 0x9440244007804a 0x3e272848b02ba 0x196408684bd05c9) (w 0x5a40298060802b 0x6f406580e28037 0x28c1ef820d0f82 0x4845f68d9505da))) (q (q (w 0x7600380050036 0x1c5f682ed0085 0x2dd404d401f800a 0x196407983d1002a) (w 0x8e1768b68802b 0x60404487eb1ab1 0x16442e780150046 0xb3400e801f049e)) (q (w 0x36540c8801b0016 0x1c5f682ed0782 0x58c0714015800a 0x543e480cf0196) (w 0x6c0908d950146 0x560038273003a 0x5343e6834f011d 0x48432c80050026)))) (q (q (q (w 0x26cc13e8a06803b 0x74257868b0fbe 0x1964079804f0552 0x21fc0b7806f0242) (w 0x7e170866104e6 0x4c0a683550039 0x761398659000a 0x11ec2398df511d9)) (q (w 0x7e31e801d003e 0x72c06584730f5d 0xc8c6b68e39054e 0x196400e811b003e) (w 0xf0200ec12104e6 0x7400283df0082 0x267406a8286803f 0x59c0a340238016))) (q (q (w 0x9613980cb133a 0x179441583710acd 0x43407980250876 0x8c00f81210cb2) (w 0xf0425782730036 0x23b200dc005003a 0x11ec239877b079e 0xf04090801b004a)) (q (w 0x1600f8005003a 0x72c29b8077028d 0x1409080250f92 0x1c00a801d003e) (w 0x26c06580e8800b 0x68432c80159b2a 0x1600380050096 0x32c2003c44102c9))))) (q (q (q (q (w 0x1741c180a9002e 0x2fb405d828f0512 0x4fa00dc00505da 0xc7416182c5164e) (w 0x7613a82e308fe 0x7e029809702c1 0x1742c180650cb9 0x1400d863f003e)) (q (w 0x6fc016888a8047 0x8c31f80db003e 0x62c0a24023800a 0xb8422140238046) (w 0x142be81268067 0x3c5a640378036 0x75c24285170216 0x8c27281730036))) (q (q (w 0x12bc1708118801f 0x173c00d84e50026 0x26b400280230316 0x140c58037001e) (w 0x247400f88c88037 0x232200fc01b0316 0x17ac00f859d0e56 0x8c00d818b123a)) (q (w 0x3c464401f800a 0x6c00f818b123a 0x62c177808c801f 0x10c42bf401b801e) (w 0x14dc1b980a10b86 0x2674052815506ca 0x2c404284d50072 0x1b640b9802105de)))) (q (q (q (w 0x3e00783a90036 0x2d3200dc20f11e9 0x121428b810b167e 0x554048401f83ae) (w 0x225423d889a8047 0x1740cb800f0726 0x11ec01d403d800a 0x30c007803d10f6)) (q (w 0xe0a01dc05d00b6 0x1401d823f0066 0xee0078e368067 0x17401d84790051) (w 0xee0078d108053 0xfec01d847b0071 0x17402d80290186 0x14dc3e140298066))) (q (q (w 0xe61778085133a 0xa40ea80350b3a 0xa600285eb0066 0x3c23c80c31c15) (w 0x15fa019c05d00b6 0x1740b980af1b76 0xba019c0330052 0x1f8451c82ed1aa6)) (q (w 0xcc2c189590fa2 0xbe0078e2b000a 0xbc0ea802d01b5 0x302016c0050066) (w 0x14dc1f0801d002e 0xbbc0428967133a 0xa4016804b092a 0x222a00ec0050066))))))) (q (q (q (q (q (q (w 0xbc00e802d8072 0x114c25880e4803b 0x10e414283630002 0x2fc0d28055013e) (w 0x144c1f680a30152 0x3c22580d30186 0x201a017c4e502e6 0x14dc14780a9002e)) (q (w 0x13940b9809d133a 0x12bc0434039800a 0x18fc01c82cd05da 0x75401780130b06) (w 0x3c026800509ca 0xcc0ea802f0026 0xe6014801d09ca 0xe94034801f0035))) (q (q (w 0xbc01c8173001e 0xa400e84e503aa 0x290a00dc0050066 0x267429b877b08ee) (w 0x5546ad80b10b7a 0x6c02582ef010a 0xcc00780350bca 0x14014801d09ca)) (q (w 0x5da00dc039005a 0x4a00ec00507ca 0x11d423c88ed18a2 0x6c00783a508fa) (w 0x1dea00fc005020a 0x23d4177899d0a6e 0xa600d8121001e 0x1aa00fc01f08fa)))) (q (q (q (w 0x7c1918d6d001e 0x2d4a00fc47d0036 0x30c008818d0146 0x332008c01f0036) (w 0x8b42d1800303a2 0x120410b82a507ee 0x5cc00880370646 0x9cc0078121020e)) (q (w 0x3e002801f0036 0x4400f86d90105 0xa200dc00f0052 0x6c009800f08f6) (w 0x24c22a400f8022 0x134414686a5000e 0x2008c2f30096 0x3c6a540018292))) (q (q (w 0x216409488ac8027 0x6e23e800f000a 0x18fc0048501142d 0x1412985cf0afa) (w 0x1a1400d80dd0013 0xedc16e80088037 0x912004c00f0d0a 0x24254857d0c7e)) (q (w 0x2aea004c0050036 0x134413b82790336 0x1022008c0090022 0x9c229844101d2) (w 0x3c0048011117a 0x4600480111c6e 0x22f40a985831c39 0x14004863f0022))))) (q (q (q (q (w 0x4dc71b401b801e 0x14004801b10de 0x240a780d08013 0x342004c013001e) (w 0x217a009c1930016 0x1cc009847d0306 0x44004815305b6 0x60c42c4009800a)) (q (w 0x2f44374011801e 0x216c00384510986 0x112c008800b0ffa 0x60c2be863f0012) (w 0x48c2214007800a 0x140078007047e 0x2af4098829a8023 0x107415b861d09d2))) (q (q (w 0x64406c82e1094a 0x6d470b81d90116 0x1f643a187cf0e9a 0x179c2f687d10fc2) (w 0x2cb43eb87150c12 0x93c2be85cf0c7e 0x2c22009c005000e 0x365424080a307ee)) (q (w 0x4c43a801b8242 0x1f8460c888f04ea 0x60c31f8b2d0fa2 0x34c00388091152) (w 0x3c00280090022 0x2f2008c00f117a 0x114470f8015018e 0x12744c28743030a)))) (q (q (q (w 0x173c2e287cf0fb2 0x15f431f844b0cba 0x37a2009c0050306 0x107c2d084f50002) (w 0x183c45280cf1bea 0x17ac22f8bcd1116 0x15f400483ed047e 0x4c00382590306)) (q (w 0x25cc3e789b30022 0x143eb87150fb2 0x2d2c0704001801e 0x37a40a581490826) (w 0xfc06c82db105e 0x385c00c88a50322 0x6d400b81b908d6 0x1c12c857d0c7e))) (q (q (w 0x4400988df105a 0x1d0c4b987cf0e9a 0x6a00ac0050fb2 0x34c00a888b04e6) (w 0x4c0c180090002 0x1c65c80050022 0x1640364001800a 0x31b452485a301d2)) (q (w 0x130c076818508a2 0xfb40c1800109a6 0xf02000c0050012 0x11e4003c001001e) (w 0x4623980068013 0x22f2009c00f1159 0x3c43a4015801e 0x6e00788588033)))))) (q (q (q (q (q (w 0x1a00fc00f111d 0x15f40024027895e 0xb60da80048053 0x1a017c00f1169) (w 0x18fc002403388f6 0xde2f68004806b 0x1201cc00f0f81 0x11ac002403b9236)) (q (w 0xfe4ca8006807b 0x1a020c00f15c9 0x413840078062 0x600081868063) (w 0x452021ce3d0009 0x35240024045801e 0x1261fb8004808f 0x12026c23f0009))) (q (q (w 0x3c0c74017802e 0x1460078146809f 0x92002c59d0009 0x2b34584400f801e) (w 0x9613981210902 0xd64378887305ee 0xadc40288910cbe 0x9c16e802b007e)) (q (w 0x1f644b98007026a 0xd432e87d10fc2 0xcc47a402b8052 0x222c07e824102c2) (w 0x1f644b9802b114a 0xae01480350cba 0xb341d580270d1d 0x64401681d8807f)))) (q (q (q (w 0x6c5f6828d0032 0x9c72240538082 0x6c1278052804f 0x7c13a803f0082) (w 0x1f443a187e11832 0x542e780470fb2 0x2ad402140158052 0xa2c1c282670b9e)) (q (w 0xd402d8d9502fe 0x1f3c3a682530052 0x5402387d70e2a 0x173c021403f8256) (w 0x2401f8e1f10de 0x37450b83410256 0x25cc1298029006a 0x1f5c38a87d90e86))) (q (q (w 0xaa01ac015008e 0x5402d8d9502fe 0x1f8401a802710de 0x10a015c0470fa2) (w 0x324400482250256 0x1f5c38a89730b9e 0x1f643a1802b192a 0x541298029008e)) (q (w 0x222c0c8803c806b 0x9d40ad8bed051a 0x6446ca8384807b 0xf402280890682) (w 0x94c01480350012 0x11c3ec874312e6 0x119201ac02b002a 0xb434987030066))))) (q (q (q (q (w 0x754002888b006e 0x94c0148743192a 0x1f8401382db105e 0x1f644b98de90fa2) (w 0x5401a802b008e 0xec01882ca800b 0x35b415280030c72 0x14090800f0902)) (q (w 0x754003827514a6 0xbdc3e887e1004e 0x25cc015803519f2 0xe00a80470fb2) (w 0xc0288bed0709 0xac01a802719f2 0x1f643e889730fc2 0x6a001c015008e))) (q (q (w 0x4443340058082 0x1a8425c80e70696 0x3dc0bc8ce10592 0x9d4092878101fe) (w 0x25cc03e821110ae 0x1400380470fb2 0x2fb4025868508e2 0x1600182f30a6e)) (q (w 0x7c3a1827500a5 0x6402380170fb2 0xc1798bed0052 0x220a002c005049e) (w 0x24053400f8022 0x160018005000e 0xe409780330025 0x4d40ca863504ee)))) (q (q (q (w 0x5c1ca40138036 0x1340048101009e 0xba009c0130006 0x4c00c8df50022) (w 0x2c01181748027 0x4444e400b8042 0xd0417b808100fa 0x12c02387d912e6)) (q (w 0x94c00480030202 0x4c003800505b6 0xd0417b8081001e 0x11c3ec800f92e6) (w 0x1c08080d70096 0x1416d82530012 0x4d401280030026 0x24080804b0016))) (q (q (w 0xd0417b8003000e 0xb6c02387d912e6 0x2e0098253000a 0xc080804b001d) (w 0x1c00282db0012 0x4c12980470fb2 0x139c0068102801f 0x5b4670815502ba)) (q (w 0x404010827505d2 0xa940008b08801b 0x4842408049003a 0x754006800f04e6) (w 0xd0417b80810016 0x243ec810112e6 0x1c12982db008e 0xc02580050026)))))))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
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
  intro h22 h28 h44 h56 h58 h60 h64 h74 h76 h90 h92 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2482633 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1070 u69 69) u86 86),(R u101 Z1936 101),(R u56 Z2863 56)⟩,⟨⟨Z334,Z4041,Z334,Z334⟩,(R u121 Z1279 121),(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨⟨(R Z646 u69 69),Z4118,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1558,(R u44 Z2448 44),Z3352⟩,⟨(R u65 Z845 65),Z1732,(R u60 Z2655 60),Z3668⟩⟩,⟨⟨⟨Z61,Z3925,Z61,Z61⟩,(R u7 Z1141 7),(R u56 Z2023 56),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z368 71),Z4059,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1384,Z2333,(R Z3206 u122 122)⟩,⟨⟨Z702,Z4140,Z702,Z702⟩,Z1585,(R u57 Z2490 57),Z3430⟩,⟨Z894,Z1799,(R (R Z2695 u120 120) u124 124),Z3775⟩⟩,⟨⟨⟨Z157,Z3968,Z157,Z157⟩,Z1182,(R u121 Z2100 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z493,Z4079,Z493,Z493⟩,Z1494,Z2366,Z3246⟩,⟨(R u71 Z746 71),(R (R Z1628 u28 28) u64 64),(R Z2567 u58 58),Z3512⟩,⟨Z945,(R Z1865 u108 108),(R u56 Z2754 56),Z3829⟩⟩,⟨⟨⟨Z288,Z3988,Z288,Z288⟩,Z1225,Z2207,(R u57 Z3106 57)⟩,⟨⟨(R (R u76 (R Z594 u74 74) 76) u108 108),Z4100,(R (R u76 (R Z594 u74 74) 76) u108 108),(R (R u76 (R Z594 u74 74) 76) u108 108)⟩,(R u22 Z1520 22),Z2392,(R (R Z3316 u120 120) u124 124)⟩,⟨Z794,(R Z1655 u92 92),Z2619,Z3614⟩,⟨(R Z996 u28 28),(R u101 Z1898 101),(R (R Z2803 u86 86) u120 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u22 Z1077 22),(R u101 Z1940 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4045,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u122 122),(R u37 Z2294 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z652,Z4122,Z652,Z652⟩,Z1563,Z2463,Z3380⟩,⟨(R u65 Z853 65),Z1751,(R u56 Z2660 56),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3929,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1149 7),(R u56 Z2030 56),(R u121 Z2937 121)⟩,⟨⟨Z387,Z4065,Z387,Z387⟩,(R Z1391 u92 92),Z2345,Z3211⟩,⟨⟨(R u7 Z710 7),Z4146,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1590,(R u57 Z2503 57),Z3458⟩,⟨Z906,Z1818,(R u37 Z2710 37),Z3783⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3972,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u56 Z1191 56),Z2112,(R u57 Z3012 57)⟩,⟨⟨(R u76 Z520 76),Z4084,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1498,Z2370,Z3259⟩,⟨Z758,(R (R Z1632 u28 28) u64 64),Z2583,Z3531⟩,⟨Z952,(R Z1869 u108 108),(R u56 Z2765 56),Z3835⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3992,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1248 57),(R Z2218 u108 108),(R u57 Z3116 57)⟩,⟨⟨(R (R (R u76 (R Z598 u74 74) 76) u92 92) u108 108),Z4104,(R (R (R u76 (R Z598 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z598 u74 74) 76) u92 92) u108 108)⟩,(R u90 Z1533 90),Z2415,Z3321⟩,⟨Z798,(R u37 (R u1 Z1672 1) 37),Z2642,Z3618⟩,⟨Z1008,Z1905,(R u56 Z2808 56),Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u22 Z1094 22),(R u37 (R u7 Z1971 7) 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4051,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1341,(R u101 Z2311 101),Z3188⟩,⟨⟨Z678,Z4130,Z678,Z678⟩,Z1569,Z2477,Z3386⟩,⟨Z864,Z1755,(R u60 (R u56 Z2665 56) 60),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3937,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1165 71),Z2055,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z424 65),Z4069,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1469,Z2349,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z722 7),Z4152,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1597,(R u121 Z2525 121),Z3477⟩,⟨Z919,(R u44 Z1829 44),(R u101 Z2734 101),Z3820⟩⟩,⟨⟨⟨Z186,Z3978,Z186,Z186⟩,(R u22 Z1196 22),(R (R (R Z2166 u74 74) u108 108) u122 122),(R u121 Z3036 121)⟩,⟨⟨(R u76 Z526 76),Z4088,(R u76 Z526 76),(R u76 Z526 76)⟩,Z1503,Z2374,Z3263⟩,⟨Z772,Z1641,(R Z2591 u122 122),Z3575⟩,⟨Z966,(R u37 Z1880 37),(R u56 (R u22 Z2769 22) 56),Z3859⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3998,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1254 57),Z2222,(R u121 Z3132 121)⟩,⟨⟨(R Z621 u5 5),Z4108,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1542,Z2430,Z3327⟩,⟨(R u76 Z802 76),(R u101 (R u65 Z1698 65) 101),Z2646,Z3635⟩,⟨(R Z1021 u92 92),(R u37 Z1909 37),Z2824,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3921,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z1102 22),(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z364 71),Z4055,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1364 u28 28),(R u101 Z2320 101),Z3199⟩,⟨⟨Z698,Z4134,Z698,Z698⟩,Z1581,Z2485,Z3424⟩,⟨(R u22 Z876 22),Z1763,Z2677,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3964,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1172 71),(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z436 u74 74),Z4073,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1477,Z2359,Z3241⟩,⟨⟨(R u71 Z739 71),Z4160,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1604,Z2541,Z3506⟩,⟨Z935,Z1847,(R u101 Z2742 101),Z3825⟩⟩,⟨⟨⟨(R u22 Z261 22),Z3984,(R u22 Z261 22),(R u22 Z261 22)⟩,(R u56 Z1200 56),Z2170,(R u121 Z3040 121)⟩,⟨⟨Z538,Z4092,Z538,Z538⟩,Z1510,Z2379,Z3306⟩,⟨(R u76 Z785 76),Z1648,Z2601,Z3591⟩,⟨(R Z992 u28 28),(R u101 Z1891 101),Z2784,Z3864⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4037,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 (R u90 Z1271 90) 121),(R u60 (R u44 Z2235 44) 60),(R u121 Z3142 121)⟩,⟨⟨Z632,Z4114,Z632,Z632⟩,Z1554,(R u44 Z2436 44),Z3335⟩,⟨(R u1 Z823 1),Z1723,Z2650,Z3661⟩,⟨(R u22 Z1028 22),Z1931,Z2850,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3906,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1072 u69 69) u86 86),(R u101 Z1937 101),(R u56 Z2865 56)⟩,⟨⟨(R u7 Z335 7),Z4042,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1280 121),(R u37 Z2281 37),Z3155⟩,⟨⟨(R Z647 u69 69),Z4119,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1559,Z2450,Z3353⟩,⟨(R u65 Z847 65),Z1734,(R u60 Z2656 60),Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3926,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1145 7),(R u56 Z2025 56),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z369 71),Z4060,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1388 u92 92),Z2335,(R Z3207 u122 122)⟩,⟨⟨(R Z703 u74 74),Z4141,(R Z703 u74 74),(R Z703 u74 74)⟩,Z1586,(R u57 Z2493 57),Z3445⟩,⟨(R u90 Z899 90),Z1813,(R (R Z2698 u120 120) u124 124),Z3776⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3969,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u22 Z1184 22),(R u121 Z2102 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z509,Z4080,Z509,Z509⟩,Z1495,Z2367,Z3247⟩,⟨(R u71 Z748 71),(R (R Z1629 u28 28) u64 64),Z2577,Z3515⟩,⟨Z947,(R Z1866 u108 108),(R u56 Z2755 56),Z3830⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z3989,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R (R Z1231 u86 86) u120 120),Z2209,(R u57 Z3110 57)⟩,⟨⟨(R (R (R u76 (R Z595 u74 74) 76) u92 92) u108 108),Z4101,(R (R (R u76 (R Z595 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z595 u74 74) 76) u92 92) u108 108)⟩,(R u90 Z1527 90),Z2404,Z3317⟩,⟨(R u76 Z795 76),(R Z1657 u92 92),Z2630,Z3615⟩,⟨Z997,(R u101 Z1899 101),(R (R Z2805 u86 86) u120 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z1080 22),(R u101 Z1941 101),(R u56 Z2882 56)⟩,⟨⟨(R u7 Z340 7),Z4048,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R u90 (R Z1338 u74 74) 90) u92 92) u122 122),(R u101 Z2304 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z656,Z4123,Z656,Z656⟩,Z1564,Z2464,Z3382⟩,⟨(R u65 Z854 65),Z1752,(R u60 Z2661 60),Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3930,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1158 71),(R u56 Z2031 56),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z389 1),Z4066,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1392 u92 92),Z2346,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z713 7),Z4147,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1592,(R u121 Z2516 121),Z3469⟩,⟨(R u90 Z910 90),Z1819,(R u37 Z2716 37),Z3784⟩⟩,⟨⟨⟨Z183,Z3973,Z183,Z183⟩,(R u22 Z1193 22),Z2117,(R u57 Z3013 57)⟩,⟨⟨(R u76 Z522 76),Z4085,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1499,Z2371,Z3260⟩,⟨Z761,Z1634,Z2586,Z3534⟩,⟨Z958,(R Z1870 u108 108),(R u56 (R u22 Z2766 22) 56),Z3837⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3993,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1250 57),(R Z2219 u108 108),(R u57 Z3117 57)⟩,⟨⟨Z602,Z4105,Z602,Z602⟩,Z1536,Z2418,Z3322⟩,⟨Z799,(R u37 (R u1 Z1677 1) 37),Z2643,Z3619⟩,⟨(R Z1017 u92 92),(R u37 Z1906 37),(R u56 Z2811 56),Z3879⟩⟩⟩,⟨⟨⟨⟨Z35,Z3918,Z35,Z35⟩,(R u22 Z1097 22),(R u37 (R u7 Z1973 7) 37),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z361 71),Z4052,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1352,(R u101 Z2313 101),Z3192⟩,⟨⟨Z682,Z4131,Z682,Z682⟩,Z1571,(R Z2482 u108 108),Z3390⟩,⟨(R u22 Z865 22),Z1758,(R u56 Z2666 56),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3938,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1167 71),(R Z2060 u120 120),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z427 65),Z4070,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1470,Z2351,(R Z3236 u64 64)⟩,⟨⟨(R u7 Z723 7),Z4153,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1598,(R u121 Z2529 121),Z3500⟩,⟨Z922,Z1831,(R u101 Z2736 101),Z3821⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3979,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u56 (R u22 Z1197 22) 56),(R (R (R Z2167 u74 74) u108 108) u122 122),(R u121 Z3037 121)⟩,⟨⟨(R u76 Z529 76),Z4089,(R u76 Z529 76),(R u76 Z529 76)⟩,Z1504,Z2375,Z3293⟩,⟨Z774,Z1642,(R Z2592 u122 122),Z3577⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),(R u22 Z2771 22),Z3860⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4034,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 (R u90 Z1265 90) 121),(R u60 (R u44 Z2226 44) 60),(R u121 Z3136 121)⟩,⟨⟨Z626,Z4109,Z626,Z626⟩,(R u90 Z1545 90),Z2432,Z3328⟩,⟨(R u76 Z803 76),(R u101 (R u65 Z1703 65) 101),Z2647,Z3639⟩,⟨(R Z1022 u92 92),(R u37 Z1910 37),Z2832,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3922,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z365 71),Z4056,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1365 u28 28),Z2325,Z3200⟩,⟨⟨(R Z699 u74 74),Z4135,(R Z699 u74 74),(R Z699 u74 74)⟩,Z1582,(R Z2486 u108 108),Z3425⟩,⟨(R u22 Z877 22),Z1765,Z2683,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3965,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1174 71),(R u57 Z2074 57),Z2999⟩,⟨⟨Z447,Z4074,Z447,Z447⟩,Z1483,Z2361,Z3242⟩,⟨⟨(R u71 Z740 71),Z4161,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1605,(R Z2562 u58 58),Z3508⟩,⟨Z940,Z1848,(R u101 Z2745 101),Z3826⟩⟩,⟨⟨⟨(R u22 Z264 22),Z3985,(R u22 Z264 22),(R u22 Z264 22)⟩,(R u56 Z1201 56),(R u44 Z2177 44),(R u121 Z3041 121)⟩,⟨⟨Z545,Z4093,Z545,Z545⟩,(R u22 Z1514 22),Z2380,(R (R Z3311 u120 120) u124 124)⟩,⟨Z787,Z1652,Z2615,Z3593⟩,⟨Z993,(R u101 Z1892 101),Z2796,Z3866⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4038,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1274 121),(R u60 (R u44 Z2237 44) 60),(R u121 Z3143 121)⟩,⟨⟨Z635,Z4115,Z635,Z635⟩,Z1555,(R u44 Z2440 44),Z3339⟩,⟨Z833,Z1726,Z2651,Z3663⟩,⟨(R u22 Z1032 22),(R u101 Z1932 101),(R Z2855 u120 120),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3907,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1073 u69 69) u86 86),(R u101 Z1938 101),(R u56 Z2872 56)⟩,⟨⟨(R u7 Z336 7),Z4043,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u90 Z1319 90),(R u37 Z2285 37),Z3158⟩,⟨⟨(R Z649 u69 69),Z4120,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1560,(R u44 Z2453 44),Z3359⟩,⟨(R u65 Z849 65),Z1749,(R u60 (R u56 Z2658 56) 60),Z3674⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3927,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1146 7),(R u56 Z2027 56),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z370 71),Z4063,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1389 u92 92),Z2339,(R Z3209 u122 122)⟩,⟨⟨(R Z704 u74 74),Z4142,(R Z704 u74 74),(R Z704 u74 74)⟩,Z1588,(R u57 Z2497 57),Z3449⟩,⟨(R u90 Z904 90),Z1814,(R (R Z2699 u120 120) u124 124),Z3778⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3970,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u56 (R u22 Z1186 22) 56),(R u121 Z2106 121),(R u57 Z3010 57)⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,Z1496,Z2368,Z3256⟩,⟨(R u71 Z749 71),(R Z1630 u64 64),Z2579,Z3528⟩,⟨Z948,Z1867,(R u22 Z2762 22),Z3832⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3990,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1232 u86 86) u120 120),Z2211,(R u57 Z3111 57)⟩,⟨⟨(R (R (R u76 (R Z596 u74 74) 76) u92 92) u108 108),Z4102,(R (R (R u76 (R Z596 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z596 u74 74) 76) u92 92) u108 108)⟩,Z1529,Z2411,Z3318⟩,⟨(R u76 Z796 76),(R Z1658 u92 92),Z2633,Z3616⟩,⟨Z999,(R u101 Z1901 101),Z2806,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u22 Z1087 22),Z1958,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4049,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u90 (R Z1339 u74 74) 90) u122 122),(R u101 Z2307 101),(R Z3183 u58 58)⟩,⟨⟨Z675,Z4128,Z675,Z675⟩,Z1566,Z2465,Z3384⟩,⟨(R u65 Z856 65),Z1753,(R u60 Z2662 60),Z3696⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3935,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u71 Z1161 71),Z2033,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z398 1),Z4067,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1393,Z2347,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z714 7),Z4148,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1594,(R u121 Z2519 121),Z3470⟩,⟨(R Z913 u86 86),(R u44 Z1820 44),(R u101 Z2729 101),Z3787⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3974,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u22 Z1194 22),(R u44 Z2119 44),(R u57 Z3014 57)⟩,⟨⟨(R u76 Z523 76),Z4086,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1500,Z2372,Z3261⟩,⟨Z762,Z1635,(R Z2588 u122 122),Z3572⟩,⟨Z961,(R u37 Z1873 37),(R u56 Z2767 56),Z3854⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3994,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1251 57),(R Z2220 u108 108),(R u57 Z3118 57)⟩,⟨⟨Z605,Z4106,Z605,Z605⟩,(R u90 Z1538 90),Z2420,Z3324⟩,⟨Z800,(R u37 (R u1 Z1678 1) 37),Z2644,Z3620⟩,⟨(R Z1018 u92 92),(R u37 Z1907 37),(R u56 Z2813 56),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3919,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u22 Z1098 22),(R u37 (R u7 Z1974 7) 37),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z362 71),Z4053,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1362 u28 28),(R u101 Z2316 101),Z3193⟩,⟨⟨Z688,Z4132,Z688,Z688⟩,Z1572,(R Z2483 u108 108),Z3405⟩,⟨Z868,Z1760,(R u60 Z2667 60),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3960,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1169 71),Z2064,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z428 65),Z4071,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1475,Z2356,Z3239⟩,⟨⟨(R u71 Z733 71),Z4156,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1600,(R u121 Z2532 121),Z3501⟩,⟨Z926,(R u44 Z1833 44),(R u101 Z2738 101),Z3823⟩⟩,⟨⟨⟨Z190,Z3982,Z190,Z190⟩,(R u56 (R u22 Z1198 22) 56),(R (R Z2168 u74 74) u122 122),(R u121 Z3038 121)⟩,⟨⟨Z531,Z4090,Z531,Z531⟩,(R u22 Z1508 22),Z2376,Z3294⟩,⟨Z778,Z1646,(R Z2593 u122 122),Z3579⟩,⟨Z970,(R u101 Z1889 101),(R u22 Z2772 22),Z3861⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4035,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 (R u90 Z1268 90) 121),(R u60 (R u44 Z2229 44) 60),(R u121 Z3137 121)⟩,⟨⟨Z628,Z4112,Z628,Z628⟩,(R Z1550 u86 86),Z2434,Z3330⟩,⟨Z804,(R u101 (R u65 Z1704 65) 101),(R u56 Z2648 56),Z3645⟩,⟨Z1023,(R u37 Z1912 37),Z2843,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3923,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z366 71),Z4057,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1366 u28 28),Z2329,Z3204⟩,⟨⟨(R Z700 u74 74),Z4138,(R Z700 u74 74),(R Z700 u74 74)⟩,Z1583,(R Z2487 u108 108),Z3427⟩,⟨(R u22 Z883 22),Z1773,Z2689,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3966,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1175 71),(R u121 Z2093 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z458,Z4077,Z458,Z458⟩,Z1487,Z2362,Z3244⟩,⟨⟨(R u71 Z742 71),Z4167,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1606,(R Z2563 u58 58),Z3509⟩,⟨Z943,Z1854,Z2748,Z3827⟩⟩,⟨⟨⟨(R u22 Z267 22),Z3986,(R u22 Z267 22),(R u22 Z267 22)⟩,(R u56 Z1202 56),Z2188,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨(R u76 Z577 76),Z4094,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u22 Z1515 22),Z2382,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u76 Z790 76),(R Z1653 u92 92),Z2616,Z3596⟩,⟨(R Z994 u28 28),(R u101 Z1895 101),(R (R Z2801 u86 86) u120 120),Z3868⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4039,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1276 121),(R u60 (R u44 Z2240 44) 60),(R u121 Z3144 121)⟩,⟨⟨Z637,Z4116,Z637,Z637⟩,Z1556,(R u44 Z2442 44),Z3341⟩,⟨(R u65 Z840 65),Z1727,(R u60 (R u56 Z2652 56) 60),Z3665⟩,⟨Z1060,(R u101 Z1933 101),(R Z2856 u120 120),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3908,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1074 u69 69) u86 86),(R u101 Z1939 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4044,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),(R u37 Z2291 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4121,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1562,(R Z2459 u64 64),Z3372⟩,⟨(R u65 Z851 65),Z1750,(R u56 Z2659 56),Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3928,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1148 7),(R u56 Z2028 56),(R u121 Z2936 121)⟩,⟨⟨Z386,Z4064,Z386,Z386⟩,(R Z1390 u92 92),Z2343,(R Z3210 u122 122)⟩,⟨⟨(R u7 Z707 7),Z4145,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1589,(R u57 Z2499 57),Z3452⟩,⟨(R u90 Z905 90),Z1817,Z2700,Z3780⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3971,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1187,(R u121 Z2109 121),(R u57 Z3011 57)⟩,⟨⟨(R Z515 u12 12),Z4083,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1497,Z2369,Z3258⟩,⟨(R u71 Z751 71),(R (R Z1631 u28 28) u64 64),Z2580,Z3530⟩,⟨Z950,(R Z1868 u108 108),(R u56 Z2764 56),Z3833⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3991,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1235,(R Z2217 u108 108),(R u57 Z3112 57)⟩,⟨⟨(R (R (R u76 Z597 76) u92 92) u108 108),Z4103,(R (R (R u76 Z597 76) u92 92) u108 108),(R (R (R u76 Z597 76) u92 92) u108 108)⟩,(R u90 Z1532 90),Z2414,Z3319⟩,⟨(R u76 Z797 76),(R u37 (R u1 Z1666 1) 37),Z2641,Z3617⟩,⟨Z1000,(R u101 (R Z1904 u69 69) 101),(R u56 Z2807 56),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3915,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u22 Z1091 22),(R u37 (R u7 Z1962 7) 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4050,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u122 122),(R u101 Z2310 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z676,Z4129,Z676,Z676⟩,Z1568,Z2470,Z3385⟩,⟨Z859,Z1754,(R u60 (R u56 Z2664 56) 60),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3936,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1163 71),Z2048,(R u121 Z2940 121)⟩,⟨⟨Z410,Z4068,Z410,Z410⟩,Z1447,Z2348,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z720 7),Z4151,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1595,(R u121 Z2523 121),Z3472⟩,⟨Z917,Z1825,(R u101 Z2732 101),Z3789⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3975,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u56 (R u22 Z1195 22) 56),(R (R Z2164 u108 108) u122 122),(R u57 Z3015 57)⟩,⟨⟨(R u76 Z525 76),Z4087,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u22 Z1502 22),Z2373,Z3262⟩,⟨Z768,Z1636,(R Z2589 u122 122),Z3574⟩,⟨Z964,(R u37 Z1879 37),(R u56 (R u22 Z2768 22) 56),Z3858⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3997,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1253 57),(R Z2221 u108 108),(R u57 Z3124 57)⟩,⟨⟨Z609,Z4107,Z609,Z609⟩,(R u90 Z1539 90),Z2427,Z3326⟩,⟨(R u76 Z801 76),(R u101 (R u65 Z1692 65) 101),Z2645,Z3633⟩,⟨(R Z1020 u92 92),(R u37 Z1908 37),(R u56 Z2815 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3920,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u22 Z1099 22),(R u101 (R u71 Z1988 71) 101),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z363 71),Z4054,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1363 u28 28),(R u101 Z2317 101),Z3198⟩,⟨⟨Z694,Z4133,Z694,Z694⟩,Z1580,(R Z2484 u108 108),Z3412⟩,⟨(R u22 Z871 22),Z1761,Z2676,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3963,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1171 71),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z431 65),Z4072,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1476,Z2358,Z3240⟩,⟨⟨(R u71 Z736 71),Z4157,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1603,Z2537,Z3505⟩,⟨Z932,Z1845,(R u101 Z2740 101),Z3824⟩⟩,⟨⟨⟨Z247,Z3983,Z247,Z247⟩,Z1199,(R (R (R Z2169 u74 74) u108 108) u122 122),(R u121 Z3039 121)⟩,⟨⟨Z535,Z4091,Z535,Z535⟩,(R u22 Z1509 22),Z2377,Z3300⟩,⟨(R Z780 u12 12),Z1647,Z2594,Z3589⟩,⟨Z977,(R u101 Z1890 101),(R u22 Z2773 22),Z3862⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4036,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 (R u90 Z1270 90) 121),(R u60 (R u44 Z2231 44) 60),(R u121 Z3138 121)⟩,⟨⟨Z631,Z4113,Z631,Z631⟩,Z1553,Z2435,Z3333⟩,⟨Z808,Z1712,(R u60 Z2649 60),Z3651⟩,⟨(R u22 Z1025 22),(R u37 Z1913 37),Z2847,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3924,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1139 7),Z2011,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z367 71),Z4058,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1367,Z2332,(R Z3205 u122 122)⟩,⟨⟨(R Z701 u74 74),Z4139,(R Z701 u74 74),(R Z701 u74 74)⟩,Z1584,Z2488,Z3428⟩,⟨(R u90 Z892 90),Z1787,(R (R Z2694 u120 120) u124 124),Z3763⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,Z1177,(R u121 Z2096 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4078,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,Z1489,Z2365,Z3245⟩,⟨(R u71 Z745 71),(R Z1627 u28 28),(R Z2565 u58 58),Z3510⟩,⟨Z944,Z1860,Z2753,Z3828⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3987,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1213,Z2196,Z3105⟩,⟨⟨(R (R u76 (R Z593 u74 74) 76) u92 92),Z4099,(R (R u76 (R Z593 u74 74) 76) u92 92),(R (R u76 (R Z593 u74 74) 76) u92 92)⟩,Z1516,Z2388,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u76 Z791 76),(R Z1654 u92 92),Z2618,Z3613⟩,⟨(R Z995 u28 28),(R u101 Z1896 101),(R (R Z2802 u86 86) u120 120),Z3873⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4040,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1277 121),Z2276,(R u121 Z3149 121)⟩,⟨⟨Z644,Z4117,Z644,Z644⟩,Z1557,(R u44 Z2446 44),Z3351⟩,⟨(R u65 Z843 65),Z1729,(R u56 Z2654 56),Z3666⟩,⟨Z1064,(R u101 Z1934 101),(R u56 Z2862 56),Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
