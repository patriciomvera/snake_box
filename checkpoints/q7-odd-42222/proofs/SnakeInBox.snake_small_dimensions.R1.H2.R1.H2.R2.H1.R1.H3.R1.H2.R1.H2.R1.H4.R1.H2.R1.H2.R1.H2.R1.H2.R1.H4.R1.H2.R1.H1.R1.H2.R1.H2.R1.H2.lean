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
private def s2482633 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 68723570860061) (lf 108203214755541699262988326) (lf 3342687)) (node (lf 10805764233) (lf 581699) (lf 69826438291503) (lf 14362001415)) (node (lf 125355601207458) (lf 14832738445) (lf 16980598971) (lf 123157785346106)) (node (lf 16040583343) (lf 68725987057741) (lf 3162383) (lf 17046683732))) (node (node (lf 9740205138888510980100) (lf 69823350956087) (lf 7047274537) (lf 3342703)) (node (lf 6375596059) (lf 127008023060679) (lf 1007735) (lf 548892)) (node (lf 127005875364007) (lf 5436416017) (lf 139105067049149) (lf 139650862661696)) (node (lf 106114751783081) (lf 140202833862815) (lf 3211559) (lf 106114751783081))) (node (node (lf 1433745) (lf 140200686117023) (lf 128108407095464) (lf 3539321)) (node (lf 53330676293661) (lf 936859236700815496) (lf 1859795) (lf 13087604776)) (node (lf 1044931881915957384) (lf 1108007568553951430) (lf 141304358985951) (lf 16912449603)) (node (lf 12617924772) (lf 141302345490641) (lf 3359035) (lf 12617924772))) (node (node (lf 14027071633) (lf 11806208975238779502624) (lf 7315693645) (lf 229383)) (node (lf 15235063971) (lf 1053962173398220994) (lf 16577781975) (lf 12214460470)) (node (lf 11068532865974057336844) (lf 6107586587) (lf 141304157438144) (lf 14362992726)) (node (lf 1531963) (lf 15772475619) (lf 3162443) (lf 1531963)))) (node (node (node (lf 2483101701) (lf 8389107741) (lf 9076870068535266394278) (lf 3391845)) (node (lf 32437539397651) (lf 1728707) (lf 140203773452463) (lf 15301640199)) (node (lf 56628540153895) (lf 647239) (lf 16846250171) (lf 139650460008506)) (node (lf 35737416622121) (lf 68725718491165) (lf 3326223) (lf 138552827412566))) (node (node (lf 900812294115631238) (lf 69823216705583) (lf 7047258153) (lf 3457393)) (node (lf 12819112095) (lf 1646665) (lf 1007715) (lf 1695772)) (node (lf 1384489) (lf 123709085524113) (lf 1153060609606779068) (lf 1597519)) (node (lf 3959873587) (lf 9371954918371161129118) (lf 3408169) (lf 3959873587))) (node (node (lf 1695903) (lf 140200551866543) (lf 16040960235) (lf 3391869)) (node (lf 12953329823) (lf 745551) (lf 2023543) (lf 11274977320)) (node (lf 3959775267) (lf 1108007568553853078) (lf 9445881521099734106302) (lf 13422420040)) (node (lf 11437512784544503578646) (lf 1153045214564941984) (lf 3350935) (lf 11437512784544503578646))) (node (node (lf 10109185075051814371347) (lf 141300197744829) (lf 8389501029) (lf 12214255623)) (node (lf 8338730055520019054755) (lf 7315529805) (lf 2056315) (lf 123157516910646)) (node (lf 7449468971) (lf 16846135515) (lf 3252619) (lf 15302516836)) (node (lf 7010609527555859234970) (lf 13134568226422340206628) (lf 3293515) (lf 7010609527555859234970)))) (node (node (node (lf 188423) (lf 16980123837) (lf 9076870067985174806694) (lf 3359079)) (node (lf 14631026843) (lf 55531042086981) (lf 7449944145) (lf 16912449543)) (node (lf 88859811120685952352403462) (lf 1695943) (lf 1711436586065690716) (lf 12885549120)) (node (lf 401449) (lf 123160135155916) (lf 3277079) (lf 138553498501216))) (node (node (lf 1179789) (lf 106115691405495) (lf 7047028777) (lf 3391859)) (node (lf 12819095703) (lf 5436416069) (lf 13651140118577370775602) (lf 15301640220)) (node (lf 10920940892388331929608) (lf 5704933395) (lf 69827243663423) (lf 14362001475)) (node (lf 1499315) (lf 6510338129) (lf 3440941) (lf 1499315))) (node (node (lf 5435957261) (lf 7084410014100092207262) (lf 16846282987) (lf 3506557)) (node (lf 15100813457) (lf 1679555) (lf 974903) (lf 126455112319016)) (node (lf 102266259726498) (lf 794711) (lf 9408965512754617893054) (lf 123158724870216)) (node (lf 105015642742935) (lf 1859683) (lf 3473729) (lf 105015642742935))) (node (node (lf 10256777031044682629126) (lf 141300197728433) (lf 130307833233612) (lf 1597575)) (node (lf 6778298403) (lf 100344827939109294114897932) (lf 8389615675) (lf 139650191573046)) (node (lf 11879702695) (lf 14967070875) (lf 3350935) (lf 16913129596)) (node (lf 9224218816401005428890) (lf 130307497435301) (lf 3244369) (lf 9224218816401005428890)))) (node (node (node (lf 1237127) (lf 35738356244511) (lf 57731273498697) (lf 3211631)) (node (lf 2214846491) (lf 112163609419970) (lf 13577299093589848621104) (lf 11274616860)) (node (lf 100617059377319) (lf 5436448841) (lf 1711436585126035516) (lf 123158187999296)) (node (lf 35737416572945) (lf 105784551419033653416149022) (lf 3522845) (lf 139653278580836))) (node (node (lf 647199) (lf 106115691372719) (lf 128108474212521) (lf 3408249)) (node (lf 35736342749213) (lf 110514274869385) (lf 2023603) (lf 100066832859176)) (node (lf 97318121824393) (lf 1761367) (lf 14093884496544902398014) (lf 15301640259)) (node (lf 12282388643) (lf 53332555735073) (lf 3408183) (lf 12282388643))) (node (node (lf 3288604689) (lf 1581121) (lf 7315742821) (lf 3408255)) (node (lf 1335331) (lf 1925327) (lf 7986667575) (lf 105565330604086)) (node (lf 4094042149) (lf 794697) (lf 141304224555201) (lf 139651399532616)) (node (lf 1107989974220161174) (lf 7181492323) (lf 3227973) (lf 1107989974220161174))) (node (node (lf 118209782210711) (lf 1153027620231151776) (lf 8523735147) (lf 1105999)) (node (lf 11342749859) (lf 14832738501) (lf 8255135803) (lf 12482895930)) (node (lf 12819226795) (lf 68725987057755) (lf 3383707) (lf 15033172052)) (node (lf 35738222026781) (lf 1062975421309026468) (lf 3211615) (lf 35738222026781))))) (node (node (node (node (lf 1335431) (lf 4362575901) (lf 108203214782563847118569510) (lf 3490145)) (node (lf 10738647176) (lf 811075) (lf 110621361574202983892762670) (lf 14362402902)) (node (lf 1368103) (lf 8707854109071898083468) (lf 17114816747) (lf 125356808634426)) (node (lf 1450033) (lf 68725987057693) (lf 3211535) (lf 123159664394326))) (node (node (lf 11342585993) (lf 69823350956079) (lf 860261) (lf 3375473)) (node (lf 6375596055) (lf 7896134315035445444742) (lf 974947) (lf 1597468)) (node (lf 6715398561535624495238) (lf 6510223377) (lf 139104127525053) (lf 13422362691)) (node (lf 106114751733905) (lf 140202699612375) (lf 3227943) (lf 106114751733905))) (node (node (lf 1302663) (lf 105015911309487) (lf 1925227) (lf 3187075)) (node (lf 53330676293649) (lf 1044945627757707400) (lf 1859763) (lf 109962437656616)) (node (lf 1044931881915941000) (lf 999917328870719638) (lf 141304358985919) (lf 16913031292)) (node (lf 1499191) (lf 123710025113761) (lf 3391803) (lf 1499191))) (node (node (lf 14027202705) (lf 1441187619047604256) (lf 893029) (lf 1105948)) (node (lf 11476983971) (lf 1679437) (lf 16577781943) (lf 13893025846)) (node (lf 3288719399) (lf 104576584825608357357961242) (lf 3187075) (lf 15033172047)) (node (lf 94905178124558541550665770) (lf 15504007331) (lf 3195211) (lf 94905178124558541550665770)))) (node (node (node (lf 4630585349) (lf 12953559227) (lf 8781695141208057757862) (lf 3424613)) (node (lf 50031738724379) (lf 1859779) (lf 1076488969238724782) (lf 15301927012)) (node (lf 56628540137507) (lf 778319) (lf 16846119099) (lf 12885450816)) (node (lf 4362477615) (lf 105180088500219139439820828) (lf 3424531) (lf 139652339056726))) (node (node (lf 1946296333) (lf 69823216705567) (lf 860233) (lf 3482023)) (node (lf 14966595743) (lf 44535120453701) (lf 1007667) (lf 688156)) (node (lf 57727649128487) (lf 941365585509941392) (lf 1139548160517701820) (lf 1695939)) (node (lf 3691405347) (lf 9371950412022486253726) (lf 3424553) (lf 3691405347))) (node (node (lf 1695919) (lf 140200551866527) (lf 15906726115) (lf 3416479)) (node (lf 15100813471) (lf 876623) (lf 1040503) (lf 117659019165736)) (node (lf 7181131819) (lf 9076798001593970114710) (lf 9445881521099733975230) (lf 13893173320)) (node (lf 11437512780695877238806) (lf 9445746397716005126304) (lf 3375425) (lf 11437512780695877238806))) (node (node (lf 1237015) (lf 141300197744817) (lf 8389501005) (lf 12214919222)) (node (lf 1351717) (lf 5436448781) (lf 8523849851) (lf 125356540198966)) (node (lf 7449468967) (lf 14832853147) (lf 3285391) (lf 15435874383)) (node (lf 9224227824150620029098) (lf 13134550210374361710628) (lf 3342667) (lf 9224227824150620029098)))) (node (node (node (lf 319495) (lf 138551351550138) (lf 1908841) (lf 3408231)) (node (lf 51129505521691) (lf 55531042021381) (lf 7315726385) (lf 16912539772)) (node (lf 96218610196643) (lf 1827023) (lf 1711436586065690684) (lf 13893107776)) (node (lf 4362477585) (lf 138553297944780) (lf 3293463) (lf 139653010145376))) (node (node (lf 1671309) (lf 106115691405487) (lf 128108608659657) (lf 3424627)) (node (lf 14966579351) (lf 44535120437257) (lf 2056439) (lf 15435874332)) (node (lf 10920940892388331913224) (lf 14698602707) (lf 69826438225983) (lf 14362894422)) (node (lf 1532083) (lf 6510338081) (lf 3457325) (lf 1532083))) (node (node (lf 2214731785) (lf 9371810785588751483038) (lf 16040943787) (lf 3539325)) (node (lf 15101075617) (lf 1794253) (lf 8523800679) (lf 138549740404776)) (node (lf 128654538793122) (lf 712777) (lf 141304359002337) (lf 125357748158536)) (node (lf 135802505322663) (lf 6913040483) (lf 3522881) (lf 135802505322663))) (node (node (lf 12282224791) (lf 141300197630113) (lf 138554371817676) (lf 13422362631)) (node (lf 2751766533) (lf 14027432133) (lf 8523833451) (lf 105565599039546)) (node (lf 12819243183) (lf 14698569883) (lf 3449251) (lf 17046683727)) (node (lf 9224227823600260169882) (lf 1062977070778040516) (lf 3342673) (lf 9224227823600260169882)))) (node (node (node (lf 1368199) (lf 69823350956091) (lf 57731273498665) (lf 3244399)) (node (lf 2214846487) (lf 125358017388738) (lf 1657385143260282928) (lf 12214255644)) (node (lf 127005338443943) (lf 6510223437) (lf 141304224768189) (lf 125357211287616)) (node (lf 4362477609) (lf 140202833862875) (lf 3178785) (lf 138553901154406))) (node (node (lf 647215) (lf 106115691372703) (lf 128108541542600) (lf 3424633)) (node (lf 53328528793629) (lf 114912455614601) (lf 2056419) (lf 102265856147496)) (node (lf 792726454291169416) (lf 52232641372183) (lf 14093884496544365527102) (lf 15302418532)) (node (lf 12550824099) (lf 6510223393) (lf 3424567) (lf 12550824099))) (node (node (lf 5436088337) (lf 11806208975238779502624) (lf 8389501035) (lf 3441023)) (node (lf 2886000675) (lf 1794243) (lf 17114783975) (lf 12214362166)) (node (lf 7315365937) (lf 6376104027) (lf 141304291885280) (lf 688207)) (node (lf 1107986125593821334) (lf 15504023779) (lf 3293509) (lf 1107986125593821334))) (node (node (lf 963870386419851398) (lf 1153027620231053472) (lf 8523735143) (lf 1695879)) (node (lf 125905424130211) (lf 15906480325) (lf 17114833147) (lf 13893058618)) (node (lf 16040452267) (lf 68725718605909) (lf 3211529) (lf 15301640276)) (node (lf 68723839311931) (lf 1892455) (lf 3244383) (lf 68723839311931))))) (node (node (node (node (lf 1597603) (lf 8389140541) (lf 128108608413863) (lf 3514795)) (node (lf 1269787) (lf 1614019) (lf 140203773485287) (lf 15033171975)) (node (lf 30239321546787) (lf 1695823) (lf 17114816731) (lf 126456320278586)) (node (lf 4362477615) (lf 68725718556749) (lf 3244303) (lf 125358687682646))) (node (node (lf 13490069641) (lf 69823350956063) (lf 7047258185) (lf 3408241)) (node (lf 10805829787) (lf 8486430125394151096454) (lf 974931) (lf 13422362652)) (node (lf 8486285992611741450374) (lf 101553310987325458780586000) (lf 1153060609606910172) (lf 13423370312)) (node (lf 97318457376912) (lf 140202699579551) (lf 3309863) (lf 97318457376912))) (node (node (lf 1433735) (lf 105015911309471) (lf 7315742763) (lf 3219847)) (node (lf 10625756950164884652048) (lf 1044949476249747592) (lf 1728691) (lf 11274936360)) (node (lf 1400875) (lf 1108007568553951382) (lf 141304358887615) (lf 17046683715)) (node (lf 11437260579116744491030) (lf 1153045214564942032) (lf 3440955) (lf 11437260579116744491030))) (node (node (lf 7674638256168252833928) (lf 1441187618913386528) (lf 8389501005) (lf 11274616839)) (node (lf 12013854883) (lf 5436448837) (lf 16577650871) (lf 12214501430)) (node (lf 7449485359) (lf 14967087323) (lf 3195139) (lf 15034081376)) (node (lf 94905178124558541550665754) (lf 1876069) (lf 3244363) (lf 94905178124558541550665754)))) (node (node (node (lf 4630814725) (lf 139101174472891) (lf 9076843046387410583718) (lf 3457381)) (node (lf 10404368998033204142098) (lf 1613893) (lf 1144045712696787118) (lf 15435874311)) (node (lf 56628540203047) (lf 909391) (lf 9372081034554964132026) (lf 13087801408)) (node (lf 4362477609) (lf 139103322218715) (lf 3211543) (lf 125359358771296))) (node (node (lf 1946263557) (lf 69823216672815) (lf 860201) (lf 3539313)) (node (lf 12819095707) (lf 4899528773) (lf 811091) (lf 14362001436)) (node (lf 10920940892388331929636) (lf 5839167571) (lf 1153060608667254972) (lf 688195)) (node (lf 3691405331) (lf 1843297) (lf 3457321) (lf 3691405331))) (node (node (lf 927837191354318982) (lf 140200551833775) (lf 16846266603) (lf 3441021)) (node (lf 123708011454623) (lf 12175328519692063703106) (lf 974951) (lf 123156577386536)) (node (lf 102816082649251) (lf 5839167561) (lf 9445881521099197104318) (lf 13422461000)) (node (lf 11437512784544503480342) (lf 1153045214564843680) (lf 3408193) (lf 11437512784544503480342))) (node (node (lf 47832446984211) (lf 141300197744801) (lf 139104127639781) (lf 12483354682)) (node (lf 2751766563) (lf 6241755205) (lf 8389615723) (lf 126456051843126)) (node (lf 7449600047) (lf 14967070931) (lf 3318163) (lf 15436734566)) (node (lf 9224227824150620029082) (lf 13134568226422339960868) (lf 3490125) (lf 9224227824150620029082)))) (node (node (node (lf 581639) (lf 1564735) (lf 7047274597) (lf 3424615)) (node (lf 10478164998020239958042) (lf 97926090784102505085681668) (lf 1657385143260479568) (lf 17046683655)) (node (lf 100616656707747) (lf 1958095) (lf 1711436586065559612) (lf 12885590080)) (node (lf 532529) (lf 1826911) (lf 3244315) (lf 126459138850916))) (node (node (lf 385041) (lf 106115691405471) (lf 128108608659625) (lf 3252619)) (node (lf 14966841503) (lf 114912455614661) (lf 2023651) (lf 16912449564)) (node (lf 92919941079177) (lf 119861130453186) (lf 14093884496544902529118) (lf 15033172035)) (node (lf 1466531) (lf 6510321745) (lf 3522861) (lf 1466531))) (node (node (lf 3288473609) (lf 9371810785588483047582) (lf 9224444023324234498218) (lf 3359103)) (node (lf 123708011454609) (lf 1925325) (lf 8523800631) (lf 139649252048936)) (node (lf 128655344124075) (lf 794709) (lf 141304359002305) (lf 126457259802696)) (node (lf 855784546461073558) (lf 7181475939) (lf 3547567) (lf 855784546461073558))) (node (node (lf 14429708439) (lf 869299194305052832) (lf 1957999) (lf 13422878792)) (node (lf 6778331173) (lf 14832771277) (lf 8523833435) (lf 13087752250)) (node (lf 16040468655) (lf 9224371956933029675162) (lf 3482023) (lf 17047347326)) (node (lf 1548349) (lf 1062977070778040484) (lf 3440987) (lf 1548349)))) (node (node (node (lf 1630343) (lf 35738356211759) (lf 860263) (lf 3285391)) (node (lf 4228128799) (lf 1630279) (lf 1657385142991847472) (lf 12482723868)) (node (lf 127005875314855) (lf 5436448785) (lf 139105067180253) (lf 126456722931776)) (node (lf 3288670225) (lf 140202833862871) (lf 3211553) (lf 139653412798566))) (node (node (lf 9961593105864873607174) (lf 140200686117047) (lf 128108541542568) (lf 3449251)) (node (lf 53330676293663) (lf 128106595147913) (lf 2056403) (lf 105564391079976)) (node (lf 1044931881915957412) (lf 118211661586583) (lf 14093884494345342271550) (lf 15435874371)) (node (lf 1548467) (lf 12986944728738600452128) (lf 3473719) (lf 1548467))) (node (node (lf 11879456905) (lf 1441187619047702576) (lf 8389501035) (lf 3473791)) (node (lf 11208532131) (lf 1925315) (lf 17114783959) (lf 13087719478)) (node (lf 7315365925) (lf 6241869907) (lf 141304291885248) (lf 1695828)) (node (lf 1107989974220062870) (lf 15772459235) (lf 3227975) (lf 1107989974220062870))) (node (node (lf 1319063) (lf 1153027620096835744) (lf 7449927727) (lf 688135)) (node (lf 15369281699) (lf 13758931085) (lf 16980599019) (lf 12482936890)) (node (lf 12819226791) (lf 51133398294557) (lf 3227913) (lf 15435874388)) (node (lf 4094124061) (lf 108203214782563847118798918) (lf 3277151) (lf 4094124061))))) (node (node (node (node (lf 13020446854) (lf 68723839311901) (lf 9076870068535266394310) (lf 3375461)) (node (lf 32437673631771) (lf 1630403) (lf 140203773485231) (lf 15033491552)) (node (lf 30239724216359) (lf 663631) (lf 17114816699) (lf 138550948364346)) (node (lf 401455) (lf 68725718556701) (lf 3260687) (lf 126458199326806))) (node (node (lf 13490266249) (lf 69823216705591) (lf 7047258153) (lf 3441009)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 974899) (lf 647196)) (node (lf 8486322024707295297670) (lf 123709085556937) (lf 1153060609606910140) (lf 1695811)) (node (lf 105564995960976) (lf 8265145767599913156766) (lf 3326247) (lf 105564995960976))) (node (node (lf 1433759) (lf 140200551866551) (lf 7449960491) (lf 3375485)) (node (lf 10625756967207516225552) (lf 647245) (lf 1126035161941164210) (lf 13892911144)) (node (lf 3959808043) (lf 1108003719927611542) (lf 9445881521099734106334) (lf 17047249022)) (node (lf 11437512784544503578662) (lf 1013431976714698912) (lf 3522875) (lf 11437512784544503578662))) (node (node (lf 1812127763) (lf 106115691421873) (lf 1024109) (lf 11275395112)) (node (lf 15235080355) (lf 6241787981) (lf 25233899624) (lf 117659958689846)) (node (lf 3154468903) (lf 14832853203) (lf 3227907) (lf 15301640271)) (node (lf 105016045559979) (lf 13134568226422340206660) (lf 3260747) (lf 105016045559979)))) (node (node (node (lf 73735) (lf 16980091067) (lf 9076870068535266164902) (lf 3539301)) (node (lf 12483543195) (lf 55531042054213) (lf 7449976913) (lf 15436144742)) (node (lf 88859811084653856798556166) (lf 1712335) (lf 2072701) (lf 109964048269376)) (node (lf 3288670225) (lf 139103322218701) (lf 3227927) (lf 126458870415456))) (node (node (lf 5167620109) (lf 69823216672799) (lf 7047028777) (lf 3359091)) (node (lf 14966579355) (lf 44535120453641) (lf 811059) (lf 15033171996)) (node (lf 89464347790445215167578120) (lf 6107603027) (lf 2089087) (lf 1597524)) (node (lf 3959840803) (lf 6510338141) (lf 3522857) (lf 3959840803))) (node (node (lf 1187857) (lf 140200551833759) (lf 15906726059) (lf 3473789)) (node (lf 12953329809) (lf 1695949) (lf 974935) (lf 125355600674856)) (node (lf 129205167022243) (lf 712789) (lf 9445881518900173848766) (lf 117661166649416)) (node (lf 93696104730988573316399126) (lf 1153045214430625952) (lf 3440961) (lf 93696104730988573316399126))) (node (node (lf 47832447049751) (lf 106115557105825) (lf 139104127590605) (lf 12886007872)) (node (lf 55528088969251) (lf 7315628109) (lf 8389615707) (lf 138550679928886)) (node (lf 11879702699) (lf 16846151899) (lf 3326211) (lf 16912449615)) (node (lf 9224227824150619963546) (lf 130307766132901) (lf 3178833) (lf 9224227824150619963546)))) (node (node (node (lf 1122439) (lf 35738356244535) (lf 7047274597) (lf 3457383)) (node (lf 10478164998020239958028) (lf 125907840344261) (lf 1657385143260479536) (lf 17046757502)) (node (lf 127004935774371) (lf 1712209) (lf 14020088513050138345532) (lf 117660629778496)) (node (lf 401425) (lf 69825498701855) (lf 3326235) (lf 138553766936676))) (node (node (lf 647185) (lf 140200686117051) (lf 128108608430249) (lf 3375481)) (node (lf 1318945) (lf 128106595147973) (lf 2023635) (lf 17046683676)) (node (lf 128104447402149) (lf 5704933445) (lf 14093884496544902529086) (lf 15033983072)) (node (lf 12550856883) (lf 6510321697) (lf 3359031) (lf 12550856883))) (node (node (lf 5435957257) (lf 9371806279240076607646) (lf 1941613) (lf 3383707)) (node (lf 1008911880453079184) (lf 1794255) (lf 7986798647) (lf 102266795671606)) (node (lf 7315267627) (lf 696393) (lf 141304358772929) (lf 138551887888456)) (node (lf 1107989974220161190) (lf 6778806307) (lf 3195205) (lf 1107989974220161190))) (node (node (lf 14429905047) (lf 1153027620231151792) (lf 7449960551) (lf 1695751)) (node (lf 6778298373) (lf 15906513101) (lf 8523833403) (lf 109963645616186)) (node (lf 11745452199) (lf 1810525) (lf 3547567) (lf 14362001492)) (node (lf 4362575931) (lf 1044961022799544484) (lf 3277149) (lf 4362575931)))) (node (node (node (lf 1122313) (lf 35738356211743) (lf 7047274537) (lf 3309935)) (node (lf 6375612447) (lf 98530627489893313900199942) (lf 1657384043480219696) (lf 12885426204)) (node (lf 127005875298467) (lf 6510223433) (lf 139105067180221) (lf 138551351017536)) (node (lf 4362477585) (lf 123710025162911) (lf 3277089) (lf 139654889193596))) (node (node (lf 1302673) (lf 140200686117039) (lf 128108541313192) (lf 3473785)) (node (lf 35736342732817) (lf 128107132035269) (lf 2056371) (lf 11274838056)) (node (lf 1044928033423917192) (lf 122609976533143) (lf 141304358985967) (lf 15436636262)) (node (lf 1548453) (lf 123710025212065) (lf 3522871) (lf 1548453))) (node (node (lf 11879587985) (lf 1441187619047702560) (lf 8389501029) (lf 3539327)) (node (lf 11476967587) (lf 1925339) (lf 17114783927) (lf 109963377180726)) (node (lf 11068532865974057386020) (lf 6241869851) (lf 141304291655872) (lf 14362001487)) (node (lf 9076653868811560468630) (lf 15369789603) (lf 3342663) (lf 9076653868811560468630))) (node (node (lf 1237129) (lf 565315) (lf 8523735087) (lf 1106004)) (node (lf 15369314469) (lf 15906611405) (lf 16980599003) (lf 117660227125306)) (node (lf 16040452263) (lf 68725718605853) (lf 3326217) (lf 16912449620)) (node (lf 8389107771) (lf 108203214782563847118798886) (lf 3318163) (lf 8389107771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7043d0c0f9000d 0x1e960ca825c8f47 0x1e523d3c4230dd5 0x1bb23d4c423083a) (w 0xd443bc47ab883a 0x11f41ff47ad8eee 0x12bc0e347af821a 0x1a3d8c10907fe)) (q (w 0x37c0a982dd85ba 0x1bc2db81c88f67 0x192c31c45798af2 0x139c3dbc6490f6b) (w 0x144a3ddc5130f73 0xb7c1c947bd89e2 0x1f0610885268f7f 0xb342b386350bc9))) (q (q (w 0x10412847c38002 0xe3c17047c5807e 0x15dc2e947c7871a 0x1f2e315860c8f93) (w 0x42b3c5690acd 0x159432285828ad3 0x21c3e6c001007a 0x25c04a802d0112)) (q (w 0x18ec31e85ce812b 0x16da3e7c25f012f 0x1f462e585b78cae 0x1922308c6570c21) (w 0x1f4e2e686498c96 0x78c289815704b9 0x1f5e2bb86408fab 0x15c601e85710b11)))) (q (q (q (w 0x135c1ff84af0395 0x1f6631784b08b13 0x14523edc0d10099 0x195c32347dd870e) (w 0x12c428a862f0fbf 0x1f8632b85ca8c5f 0x16ea3f1c10907fd 0x1f9632d85bb8c7a)) (q (w 0x125a3f3c3950a69 0x184431b47e988f6 0xf6c21a84088fd7 0x1fbe31e863a8fdb) (w 0x19523f8c501098d 0x15dc2df47f38cae 0x185631e86148b7f 0x188a32ac7e10ca9))) (q (q (w 0x192431246238fe6 0x180e30286028fc3 0x149a3fac7d304c9 0x19142f147f789f6) (w 0x1fe601e82cd0b06 0x2423fdc2270a71 0x13742a347fd815e 0x10e407f813e8fff)) (q (w 0x1af406986cc9003 0x201606980829007 0x1a403c5530e31 0x182a336c6f50cda) (w 0x1074273460b8c7a 0x1cbe39780068deb 0x702404c41709cd 0x1f5c273480b8366))))) (q (q (q (q (w 0xbcc14d45d38ba6 0x164a3ebc2c50586 0x6d40e0456d8ada 0x8240fe87068b27) (w 0x203e11b81ec901b 0x1822408c0f90381 0x205631288138c96 0x182240bc1a10099)) (q (w 0x18ac2d946098f6a 0x15dc2cc45b38c9e 0xc3c18882c48aef 0x1ed611c81d48b33) (w 0x77240cc0a90099 0x1ed411c881b8972 0x8d402647b58232 0xa1414382c2903b))) (q (q (w 0x1522410c007103f 0xfaa411c23d09be 0x4ea412c3d3082e 0x6e40ed48278226) (w 0x18ac3274829822a 0x5842d985129057 0x20b625981ec8b67 0x174c132482f83b2)) (q (w 0x20ce23485129063 0x13841a3483589d6 0x141c0f948378542 0x20ee10b825a9073) (w 0x183427385750c7d 0x20fe27d8524907b 0x1492420c11d027d 0x762421c2fb05f2)))) (q (q (q (w 0x4fa422c4df049e 0x5e4026484781f6 0x212e08c804c9093 0x50a426c23103b1) (w 0x132427c14101ba 0x191a428c23f0482 0x215629c88538fe6 0x215e27e84ff05c1)) (q (w 0x76242cc327079d 0x2a4424485b848e 0x212605281ed03e2 0x1e7a40ec2331039) (w 0x1a42ec5010a0e 0x89c390485f8372 0xe7426e854a90c3 0x132432c55310c7))) (q (q (w 0x762124c2490496 0x8143c8424b89be 0x6a410b81e490cf 0x178e2f182cc90d3) (w 0x1fda435c3df07e9 0x11ec24a47f78aaa 0x135411381c890db 0x5fc0ba814090df)) (q (w 0x129c25585388283 0x21ce27b81e290e3 0x14ee29e84a10a75 0x14f602a805304c5) (w 0xa8441b84c10819 0x21de056808e90eb 0x154243cc4eb0a25 0xa8a43dc1ed06e2)))))) (q (q (q (q (q (w 0x127a43ec2a7086e 0xf4c1f4487f8646 0x220e1aa86aa9103 0x158e2b185e10599) (w 0x178602f81750099 0x1a92442c4cb09cd 0xa84355888786ae 0x1a6c1ce80770692)) (q (w 0x133c26886b30d5a 0x221435b84c9099a 0x222e10885289113 0x1aba444c88909cd) (w 0x1aca444c8891106 0x1f7c2e0488d883a 0x223e110825c8fbf 0x1aaa448c0730099))) (q (q (w 0x45c0034893869e 0x1ac434c83db081a 0x1a8c3318423085a 0x1ab427082a10826) (w 0x2236444888d1126 0x2224446842b0d49 0x223610887f69113 0x2ae055805f0099)) (q (w 0x9ea405c20b1015 0x24244ac0cf0346 0x8c40f6489786d6 0x4240964899836e) (w 0x12a4289489b8836 0xd3c3c3489d87d2 0x1394450c77d113f 0x1f4c12e48a389c6)))) (q (q (q (w 0x135442a85128fa7 0x71a42ac4f1044e 0x1032452c4d70212 0xf6c27082a10866) (w 0x22a603b81da914f 0x217e03b885f03b5 0xfa23edc0cb0fb5 0x1002455c5170952)) (q (w 0x15ac2f348ad8206 0x179e2fb856b859a 0x75a2fbc1f704b9 0x1dc41b48af822a) (w 0x1334268879d0de2 0x1f1c06988589163 0x206040813a9167 0x22d610a818304e9))) (q (q (w 0x1d6245bc29707e5 0xfd245cc3571162 0x1dc0ec48bb886a 0x22fe266879c917b) (w 0x75a459c8b30f25 0x118c1f448c1842a 0xd1a462c3d31187 0x12f425988c780ee)) (q (w 0x232e1e983e69193 0xb32466c8130b51 0x134437845e58bca 0x234610b85f6919f) (w 0x16aa469c0ff0381 0xd543c945ab8c7a 0x22ca46bc55911ab 0x215c27e88d706aa))))) (q (q (q (q (w 0xd5c3ac87470eea 0xbd429648b389f6 0x2dc42c42f785ee 0x236608e81d691af) (w 0x4fa46dc16f02a9 0xd1c0898303056e 0x1e8403e80070062 0x147c42c87db01a2)) (q (w 0xc9c01387a30a36 0xd3c3c9878b0f8e 0x12fc25e84b306aa 0xd5c3ac869709fa) (w 0x13ec3a3877510ae 0xc0e1a7878a8063 0x190c2c047a189f6 0x22da3d1c03d0bde))) (q (q (w 0x104c214879908de 0x1d1c3ba88570976 0xc436a83570eb2 0x217c37847c789f6) (w 0x97409682170206 0x15cc2ba85cf0b5a 0x139c0cd863b0c7e 0x12f425987c71172)) (q (w 0xc436a87470d2e 0x140438481f901d6 0x216627d88b30e42 0x1e822bac5750b59) (w 0x16b627d86b710b2 0x15cc458863b09cd 0x9941a785cf0f16 0xd5c3ac84bd0f8e)))) (q (q (q (w 0x634280870903f2 0xc436a88b30e42 0x139a018c8d709f6 0x146c0e0457389a2) (w 0x7023d0c5ad097e 0x1e4a2d6c4bf0b5a 0x148435b83550062 0x1dd442b87a10b5a)) (q (w 0x13ec1ab87590e8e 0x148627d87810063 0xf22d6c3d307f9 0x20ac30645838b06) (w 0x1e863f0849e8c1b 0xa3c46547c78a26 0x215e30683e89057 0x20623dec1fb0f79))) (q (q (w 0x20660ed81d902fa 0x106c44d88cd07d1 0x17ac166485987a6 0x13c41c185148bd7) (w 0xd2419983a890bf 0xf8c26343a9868e 0x18d42be48b189b6 0x18ec31e86268afb)) (q (w 0x1762459c49d0c77 0x13ac29c45d98c6a 0x22e62298152916f 0x139a465c3db080d) (w 0xb543df48cd885a 0x153c259854c8f7f 0x19601180648a9b 0xf322a7c0770105))))))) (q (q (q (q (q (q (w 0x93c02648d78652 0x47424548dd849a 0xc5425f845103ae 0x114626f854d0a96) (w 0x151a46fc1a3102d 0x8e402648e1897a 0x2c440b42398476 0x1f9a40bc27904fa)) (q (w 0xf6c203834908ea 0x22fa3f3c4e10542 0xd941a048bf8996 0x11d429b48e386ce) (w 0x10ac3aa48e5842a 0x1cc42548e7883a 0xa6a425c1d903ae 0x1344373429b850a))) (q (q (w 0xd3c3c148e9899e 0x132c46748eb86aa 0x7bc25f81e8919f 0x7be19d840083d3) (w 0xe4a19dc61d0b0d 0xd222c3c2cf05ae 0x145230ec4e10542 0x12dc1a448ed89d6)) (q (w 0xc3c1e643438686 0xe7c1a143498626 0x12142a448ef80ea 0x1604321859a91e3) (w 0xd5c1aa87508b37 0x166e2cd803c91e7 0x221247ac3570e1d 0x1dc1a148f7885a)))) (q (q (q (w 0x46425f81d691f3 0x152a228c4510a96 0x7621b4c36906ca 0xf1a03cc4e500f2) (w 0x159c2ca48fb8652 0x72a2b3c08d0002 0x1f622cac06b0206 0xf7c07447d98cae)) (q (w 0x170632b85c091fb 0x1d922e3c5d50b8d 0x15940004657878e 0x137c28385508acb) (w 0xcee19d803c91ff 0x240627082a1080d 0xffa481c39d0791 0x241e23d890587a6))) (q (q (w 0x195e189830f0cad 0xa9245cc17b1171 0xa1c15142a5850e 0xa9e14382a68547) (w 0xeaa1d3c313074d 0xc5424643ab8626 0xcd61448334891b 0x49a3d6c8eb0f59)) (q (w 0x6c09141278036 0x122e18a848a8247 0x1ea092c01b0249 0xc3c195407b8032) (w 0xa600b8028861f 0x2aa14cc2850531 0xc542f040ab8626 0x178612388fe8657))))) (q (q (q (q (w 0xc92038c01100e1 0x5414f4325860e 0x860078020853f 0xe6214ac27f0529) (w 0xc3424143998616 0x43e009810e8907 0x2002088c0130221 0x6a44374801804e)) (q (w 0x21f6143887c90df 0x1eba440c4171101 0x133440447af89ae 0x20be0db882e9013) (w 0x1f5a43ac4e110e9 0x12442447d7903e 0x2126285887a903f 0x1f9a40bc019102d))) (q (q (w 0x7f404a47e78866 0x62b78000812b 0xf22b7c5850079 0x162c034403d8b02) (w 0xb362f482cc80d3 0xd8a178c5ed05e1 0x18c425843638bea 0x12c631984b08b03)) (q (w 0x18a22c2c62b0c2d 0x1814178458b8c56 0x170e32585c285e3 0x1a22c0c64b0b01) (w 0x18f425840698c7a 0x16d62ea85b48963 0xf22d7c5d50b5d 0x19142eb403d8c86)))) (q (q (q (w 0x159632285648bab 0x17722ebc6450bc5 0x18d42c745dd8c6a 0x168e31a85a28b1f) (w 0xb322edc5ff0bb5 0x17242bf42cd8bfe 0x165e2e485968aff 0x22d3c5c90b4d)) (q (w 0xa2c00340018b92 0xa1614280068517 0x1a168c2d1000d 0xa1c00342898512) (w 0xb6e16d8006850f 0x1a2e4c729000d 0x1c9400345e38e56 0x17b636080068bd3))) (q (q (w 0x1a2fac747000d 0x1a8c00345ff8e76 0x185e39f80068c0b 0x1a314c733000d) (w 0x1b74003462b8e1a 0x18ce3a180068c63 0xb82003c737000d 0x19c41704005800a)) (q (w 0xc24140829e85c3 0x178e33d85e2853f 0xa8a152c3110549 0xc4415342a38622) (w 0xa1e00e8286854f 0xb822e4c6790b91 0xc4443e42e18cf6 0x17a633a85e88c6b)))))) (q (q (q (q (q (w 0x17d22f6c6670bd9 0x1a2c2ff45f58d2e 0x181633186048bff 0x18a230bc68f0c2d) (w 0x19fc39746298d06 0x18ae337862a8c7b 0x18ca318c66b0c61 0x1a1c00346338d26)) (q (w 0x190e021881e800f 0x102e20584b5081d 0xdfc1c484ed0bc9 0x1b3a207c5190a26) (w 0x12e4416464588be 0x198e283880e8c97 0x132c45f811f0be9 0x6dc12388388ccf))) (q (q (w 0xd1427082a48ce3 0xd443b046758686 0x115233dc7650cf3 0x180233fc48507c2) (w 0xd6c1cc80590ae2 0x97c12e8515013e 0x1fcc3e48649116e 0x13ac31b86410c72)) (q (w 0x62c22d87f886b7 0x1e3421486cc8d17 0x136c24284068d47 0x1b7626a81c68d83) (w 0xa62386c03f0349 0x1c961fb83f505f6 0x1ca610181f70d39 0x127a395c0f51189)))) (q (q (q (w 0x51c3e6472f8322 0x1cde002863c8e67 0x19b239dc0050c09 0x6342fb473f800a) (w 0x1d0e26083408bef 0x18ca3a3c2a1080e 0x1f9429b480f836a 0x1354083847f038e)) (q (w 0x20b6002862a903f 0x63e0c7802b02c1 0x14da41cc3d30801 0x175a43dc4d308f6) (w 0x195443d487d88f2 0x13dc10d88bf84ba 0x5d60ba848a918b 0x48c22480dd07e9))) (q (q (w 0x229c203817f091a 0x1232475c2a107b6 0x23fe203840d02fe 0x21ea484c1b10381) (w 0x5f4092490b89ee 0x205640a8496921b 0x243e37180050c61 0xfa2488c4490915)) (q (w 0x8942b7491381ea 0x10443b649158446 0x20b6389882c922f 0x246627e846d0a55) (w 0x242c48dc623092d 0x10cc1f9491d88f6 0x8ac29c491f852e 0x11641ea83e89243))))) (q (q (q (q (w 0x11ec269853488b3 0x195632a825e9247 0x17b2492c21b1215 0x11d42044927800a) (w 0x249e36389269253 0x11641f682910bad 0x8a423f85369257 0xc6c43e492d89ee)) (q (w 0x4ca43ec49f092e 0xc2c29a40ed81da 0x27c29c492f861a 0x28c490409f813a) (w 0x10cc475492189ee 0x64424b48eb89c2 0x24ce0c881309263 0x125a49ac0f50259))) (q (q (w 0x3d422c493788c6 0xa2414584c69273 0xc1c186849c9277 0x201e4038720927b) (w 0x24fe2aa85590f25 0x157a4a0c2110d3d 0x157e29783ad04b2 0x4c24a1c21b0bed)) (q (w 0x250a4a2c12d0012 0x97a4a3c6410f92 0x160a4a4c1f90182 0x21f624f887d0646) (w 0x160a077c0ef07d1 0x1cda4a5c22f045a 0x1fbc44247378eba 0x18ca4a6c9430b9e)))) (q (q (q (w 0xc924a7c771000a 0x125c24f816b0f46 0x254611e81d68f47 0x175a4a9c4df0362) (w 0x116622c892b08c2 0xfe2230c1110261 0x11dc1fe492b87be 0x255619984c688ef)) (q (w 0x1fe24abc09704b9 0x25663b387390d12 0xfd24adc4670a25 0x3ba4aec3db0866) (w 0xc3424a40ef87ae 0x16c24f495f860e 0x258e0ff895a92c3 0xe2a125c23d0495))) (q (q (w 0x89c29b438b8bce 0x25960d488a48bcf 0x19244b1c4f112c5 0x47c20449678c72) (w 0x9724b4c4e307c6 0x1fe20c4c1890446 0x12724b5c6610d42 0x2640f2496d8906)) (q (w 0x13c410087dc8133 0x5ac0b2812c92df 0x86404c825e82cb 0x1c0c45386f68133) (w 0x1d44150878292e3 0x22943f2890a92e7 0x1f1a3f2c1a9044e 0x17aa4bac4670322)))))))) (q (q (q (q (q (q (q (w 0x794222808d0b2e 0x5fc091408d83c6 0x25de23489128b2f 0x1f2e3e5864f0a25) (w 0x25ee4bb897988d2 0x125a4bec58b093d 0x260643c897f8fc2 0x14d4311c6230929)) (q (w 0x261625e83409307 0x15923fac7f50a31 0x21624c3c1ab035a 0x262607a819108c6) (w 0x22424c5c1b103b5 0x8e40eb81d90242 0x263625585369123 0x23022dec5850b79))) (q (q (w 0x6dc42648c18206 0x263e14682c0909b 0x26460bb80e302a5 0x264e10f80bd04bd) (w 0x1bba4cac4b10c99 0x10324cbc6d709e2 0x11bc39f499987b6 0x9f24cdc6fb08da)) (q (w 0x8fc245499d8346 0xc7c217849c933f 0x26860358342885f 0xfae1f5801f131d) (w 0x20a27ac4f50ff1 0x13d24c7c131003e 0xa641f944f389e6 0x131405a807889eb)))) (q (q (q (w 0xd1e1a183470752 0xea643d84a907f9 0xfdc1fa846f0531 0x81412e49a387be) (w 0xb0414683e6934b 0x241e20a8906934f 0x1054269847b0b59 0x26a632488788b5b)) (q (w 0x1f1e22f84250f8d 0x26ae23f84790ff1 0x1fe44d6c4ed0a25 0x26b2345c18b0d16) (w 0x1e8428c445b88b6 0x26b625483e68f43 0x264c10e80c30ff1 0x17924c9c25d04ca))) (q (q (w 0x145428982ef06f2 0x26be27785148bcb 0x26c61ed83df024d 0x26ce43d847b1235) (w 0xf9a4dac3210ff1 0x14da4dbc6591026 0x4143e6491b9236 0x11a43814105820e)) (q (w 0x26e63f584028f9b 0x26ee266842109cd 0x151a4d6c9ad0a25 0xda61b28369133e) (w 0x15602a8057093d 0x24024cfc2090d39 0x26f61ed88a70b2e 0x25c6215842312e1))))) (q (q (q (q (w 0x10b44b8811d0d75 0x26fe2d1856e92e3 0x22424e0c7b710f1 0xdfc4d7489189c6) (w 0x215e42b883486ff 0x8e4026807303b9 0x7920eec1a30342 0x3f42c949af83fa)) (q (w 0x1374470834a9387 0xd2e1888313062a 0x238628284dd12a9 0x25560bc817d01d1) (w 0x142e280850b129d 0x1cea0eac81b03a9 0xa1c206473b8d52 0x4fa07dc3db01f6))) (q (q (w 0xa1a40dc13d00ba 0xa404149c58372 0x6e408f81da8053 0x21b41d88534938f) (w 0x191c3f9841508f6 0xffa1d8c64f0b16 0x191c30883d3082a 0xc4c2a3486d88f6)) (q (w 0x134c43649c9862a 0x241e269890690db 0x252c2c183970a71 0x117c44049cb89aa) (w 0x273e1188276939b 0x1c524e8c2271215 0x65438b49d3832a 0x275e102883493ab)))) (q (q (q (w 0x14040d9820f03d9 0x276e22f898093b3 0x20424eec2df0721 0x120429b4811836a) (w 0x21e24efc4d30446 0x6e445749e188ce 0x117c3e589cc915f 0x4f440d81a6939b)) (q (w 0x6400d81da93c7 0x279e07c828893cb 0x27724f4c335098d 0x91c2a449dd85aa) (w 0x2c40eb49eb8a0e 0x106441c49ed83b6 0x214e429890a9073 0x1324f7c4c50681))) (q (q (w 0xa8a4f8c23900f2 0x196c48542a3803a 0x119c3cb46158c2a 0x13ac22f851093e7) (w 0x27de236852693eb 0x125a4ccc4351331 0x14ea0c3c463030e 0x6dc0eb46238c46)) (q (w 0x138c4cc49f98462 0x12d41fa4999823a 0x16c02c849a93f7 0x27fe06f815293fb) (w 0xb02500c23303e2 0x1ec0414a03867e 0x281e01f8023140b 0x11da1d5c3650755)))))) (q (q (q (q (q (w 0x11de2ef85eb053e 0x11da504c0e30249 0x11de19783310002 0xa9a152c01d0549) (w 0x7431a42a7803a 0x142e284850a8c6b 0x1b0239fc6fb0e7d 0x140c33f46c187c2)) (q (w 0x201e49f88068cff 0x233a321c03f0c85 0xf6c48f46678cce 0x231e27288c6923f) (w 0x26f220cc4191055 0x7fc4cf482b8866 0x806100885e927f 0x206207dc43501f5))) (q (q (w 0x1a9c4b5481993ca 0x1ec626b87b090bf 0x26aa082c0130209 0xb7c1b4496b861a) (w 0x1e8e49e87a286d3 0x102a345c19f0d15 0x1cfa49ec311062a 0x267e28385030a0a)) (q (w 0xec21b4c50506d1 0x4c3d143b189a6 0x24a608189288f47 0x3124d5c8711149) (w 0x161c32b49bd8b36 0xe061c085189417 0x28363cc82210dd5 0x16ca507c1b50c61)))) (q (q (q (w 0x2052508c46901ea 0x128c466481588f6 0x10b430587ef07d2 0x1b7611386dc9427) (w 0x14a250ac4a10a25 0xfb217fc52705fe 0x18244124a1788be 0x27064e08884904b)) (q (w 0x286625784a3038d 0x286e36484290ef5 0x2876271811f03ad 0x7160e684a70389) (w 0x1b8a0e6c8151101 0x137c4e444a78bc2 0x85c4cf8550902b 0x20f4440499f842a))) (q (q (w 0x9c2cc4a1f882e 0x288611e854c8b33 0x13ac39f85e10ee9 0xc4c167831509e2) (w 0xd22511c2d705b2 0x23e433d434981a6 0xc4c18a8a208cf7 0x12ec0e884109443)) (q (w 0x1d842a688150696 0x133c3ba876d0dc6 0x132426584cd09a2 0xd2e1888313062a) (w 0x19ee18883130cf5 0x104236ec1a90db9 0xc4418a84bb0966 0x289e08481c4944b))))) (q (q (q (q (w 0x1042061c0c30ae1 0x1db427087438e86 0x1ac0e281030212 0xc4418983150686) (w 0x12444b81ec9453 0x139445e4a2b8366 0xb3c101873a945b 0x267a517c2d705b2)) (q (w 0x267e18982cf062a 0x1d94518c3550eb9 0x28d6102897a9467 0x15344e4850704a1) (w 0x12c0248313062a 0x28de07181229393 0x273406e80e1122d 0xc4418a87690202))) (q (q (w 0x15f4010491781d6 0x1d841a7875c9473 0x154c4e484dd1477 0x1dc40e18a3304b2) (w 0x28f631b84e69393 0x1d8251fc4d11199 0x16dc3ae834f1452 0x1dd41108a3f0c6e)) (q (w 0x137c2a849c99392 0x28a6189831509f6 0x28fe188831311f1 0x27264e486e31476) (w 0x28ee16b80490121 0xd22520c4710a55 0x28c651887650ab2 0x1c4a521ca0103d9)))) (q (q (q (w 0x27263b889c91462 0x27fe02582d913fd 0x40c23d8a250ed9 0x644233812d092e) (w 0x162c32085af01d6 0x272421688850c7e 0x10b423389c0944b 0x1bec278895a9463)) (q (w 0x291623387ba92b7 0x64412e4a47885a 0x292e0cd89a49493 0x132c26884a70ee9) (w 0x1462253c313062a 0x178a526c4650712 0x28fc3b04a4f81fa 0x22640ff86fa947f))) (q (q (w 0x226651d89c903ea 0x293c48b84c91489 0x288c21681291212 0x9a42a849179392) (w 0x2704264834b0eea 0xc5448b84670f76 0x2724511842d0626 0x288c523434b9132)) (q (w 0x285248bc9c91133 0x9742e6864908ce 0x132c3ba8551042a 0xc4c18a89170992) (w 0xd2c389819b1392 0x27241a58713040a 0x226410289c88697 0xd043b045cd9392))))))) (q (q (q (q (q (q (w 0xc4418985cd099e 0x17361a584b3097a 0x143451085570cf5 0x272428782d705b2) (w 0x14362e687130696 0xd2c1058a251211 0x17843ba85cd0e26 0xc4e18a83130a1a)) (q (w 0x19240fa820b12b5 0x1b8c26888cd0c72 0x291a1a5c9c90626 0x1bec4e484f109a2) (w 0x1bec0ff83130dc6 0xd2c0e0450d9392 0x7a22e6c50d0366 0x17344ff8a251402))) (q (q (w 0x14340d986630eea 0xd2e51d82d90696 0xb9c02d84ef0ff1 0x116c289821d043e) (w 0x269428c849f04ca 0x19dc1828467040a 0x19043e4842d0e4e 0x18fc2c586390c92)) (q (w 0xc4c37184d1119a 0xd2c389819b1392 0xd2e23285188627 0x104c21585990e95) (w 0x143618986c709ce 0x1eea2e6c4351279 0x19e432b45e1899a 0x94a32bc07d00ee)))) (q (q (q (w 0x195c4c581d509be 0x1242c385e3022a 0xc4c363850f0096 0x195e10981c08b0f) (w 0x161e12c81e10b0d 0x19e60ca84671301 0x1eea33dc47b1301 0x1cfc2338a23094e)) (q (w 0xb6416b82cf0b0e 0x1b1c08e893c8b0f 0x10743b647618626 0x161e2c384130ec2) (w 0x1fbc3b0c4230ae5 0x1b8c22f85130c9a 0x1edc28648998b0e 0x129e23384a70a26))) (q (q (w 0x9742e787ef0a19 0xbb43fc47b7832a 0x146404d819f0316 0x72412e825f135a) (w 0x16dc3e488130c92 0x1d8431b86410c72 0x1c9c33b83050846 0x245e22f85870dc6)) (q (w 0x13ac3ba899f0f6d 0x161c37184a70942 0x1bec2788898894f 0x232c3b647b7894e) (w 0xc4418a8413083a 0x14541af868a9133 0x19240f2825d0132 0x1194465c5c10f92))))) (q (q (q (q (w 0x1eec31b86410c72 0x1da444c84d10ae6 0x13c40d482170f6e 0x19dc18284a70df6) (w 0x129e2c386e30e4e 0x129a189c3130d8d 0xb9c4da44a7840a 0x146424f87af013a)) (q (w 0x13b427789a504ca 0x1f24324858b0952 0x1eec3b6874b0c22 0x18dc32086390c7e) (w 0x143420984350872 0x11cc233819507ea 0xb3c2c386e301fe 0x1c9c33b830505b2))) (q (q (w 0x132425a850f0626 0x992253c205094e 0x87c34587f912c2 0x245c28c82ed043a) (w 0x204c324858b07ce 0x12a427684ef0f92 0x190431c863f0956 0x108c26887610f76)) (q (w 0x117c3938677060a 0x161c37184a70ed2 0xd243b242ed840a 0xbb4389875d06aa) (w 0x34c1d68a0a860b 0x14bc28783050ab6 0xd22182c2ed0e26 0xbb43898a330aae)))) (q (q (q (w 0x1042176c3050eea 0xc5408e81d70986 0x178a182c3130622 0xbb43b882111022) (w 0x28a43ba43118626 0x127218ac2150436 0x6dc45e434980ae 0x86c37d44a789ca)) (q (w 0x1dc427d85010eea 0xc5437144c385da 0xbb43b8883b04c2 0x854517825c862b) (w 0x83c167850b1456 0x1c4c0ca82ed0ee2 0x972264c6410f92 0x1c4c32087c90986))) (q (q (w 0x13b610b825c8987 0x94c3b684e30609 0x12c024852f124a 0xe42182c6fb0e26) (w 0xc143ba88150aa6 0x7dc26184ed0dc6 0xb3c26486fb032a 0x1f2431b87f305ae)) (q (w 0x1dc418887130c82 0x30435442d785da 0x13ec40a85530eca 0x7dc18283150eea) (w 0x1f2431b87f303c2 0xbb43b881950c82 0x3fc23841e18e26 0x142c107852b0382)))))) (q (q (q (q (q (w 0xb3c0d881e10df6 0xbb43b8831305b2 0xc162e6831283c3 0xc143b6841d0fd1) (w 0x14bc12a81eb1322 0x142c025804905b2 0x1c4c0ca82ed059e 0x1dd42a98a328093)) (q (w 0x162c16c84710092 0x83c0d982cf0c7e 0x14a422b82ed0ee2 0xb3c285820f0a56) (w 0x1260f082ed0ee2 0x1bec025c19511a1 0xb5c0f086e30092 0x19043e483110e26))) (q (q (w 0x1b8c1a78a3e8093 0x166421c87690ec2 0x1263ae80490626 0x1d7402483570e95) (w 0x7860db81da8093 0x95623184271225 0x952167c42707d1 0xdbc26342558946)) (q (w 0xf6c48c88fe85af 0x136024804c85b3 0x1f6a176c0491039 0x12440c43058092) (w 0xc4e024884a8623 0x214218ac049102d 0x12412444c38092 0x132602488dc8493)))) (q (q (q (w 0x1211cc0490471 0x12444840058092 0xd1e02483468a17 0x772286c04913e1) (w 0x12446f41dd8092 0x161e06e81228093 0x166600c801b03a9 0x216a2e6c0050bd1)) (q (w 0xf7c26345e3836e 0x1aa6237883e8cef 0x1a363c0050c2d 0x1431446e3800a) (w 0x1aa61c786a88df7 0x1d4a389c1190099 0x1e1a393c42b0846 0xfe23a5c4cd099e))) (q (q (w 0x18d4204475d88da 0x154c2a347658822 0x1354376476989f6 0x25fc289476d89a6) (w 0x1dd61d385508ee3 0x35a3dbc0250099 0x45442340d78082 0x279426483128fb7)) (q (w 0x1fa608f840c8627 0x17fa40ac30511ad 0x62c12e4817800a 0xa5c1fb418b843a) (w 0xb0c08b82849033 0x10d41508027114e 0x20ee0128082903b 0x20fe06780c90099))))) (q (q (q (q (w 0x772423c50311e1 0x1cc42241dd823a 0x212e216812c908b 0x218c0c088150991) (w 0xd0c00e85530ed2 0xe7403b8345097a 0x1fa61f187e8902b 0x149a428c7c904b9)) (q (w 0x138c4e3485b8a02 0x2e405f856e90c7 0x22661aa87769123 0x15c245ec18d04c9) (w 0x22f42f580b9017e 0x2376103837f08b6 0x77c0f581770249 0x77c07181ea91bf))) (q (q (w 0x1ede00b87b683bf 0x26f20efc1df11bd 0x5dc504405380a6 0x78448681d891bf) (w 0x85452448f1836e 0x245e10186aa921b 0x1a486c1f51219 0x1c4c0ea491981fa)) (q (w 0x204431447138b32 0x1fcc492493d841e 0x3e4314495b8c6e 0x25fe07c863c92c3) (w 0x35e05480d704a5 0x231a4cfc4631101 0x97a4d6c4c5138a 0x1f2429c83b38766)))) (q (q (q (w 0x26d631b86410fe6 0x22f20efc1b703bd 0xd443bb49c58406 0x272610781c0938f) (w 0x1dc47881e101ba 0x1eb4478c1b709ca 0x26d427349f187f6 0x1aac21084eb040e)) (q (w 0x8541aa86c90efe 0x6dc272807703b2 0x1dea4f8c9f10f5a 0xaf415c880907ee) (w 0x37406b8083136a 0x76448b863d01ce 0x13dc10d81b11316 0xd1c15283550dfa))) (q (q (w 0x1eb41fd84e500ee 0xd4436540d793e2 0xf4c20d8976922f 0x27c60c688c492ef) (w 0x35c4ffc3550e29 0x81c4ef835a81af 0x7643c8821509d6 0x1e0c272807711e2)) (q (w 0x6dc342876307f6 0x26ec1a786370fe6 0x1c6436686af0ef2 0x251c4dd435b81ae) (w 0x1b3438c835b0e02 0xd543be40d781ae 0x23c603b87ac86b7 0x1dc1a38863050d))))))))) (q (q (q (q (q (q (q (q (w 0xd6c4a3c7ad09c6 0xdcc19a4a0181ae 0x28260a280e886e7 0x35c50089470f1d) (w 0xd1e03b834681af 0x94a4a3c3dd08a9 0x10c022859903c2 0x2082021c0190036)) (q (w 0x11601384390fb6 0x21020f0c7eb0801 0x474271843501f6 0x1fae27287ac81f7) (w 0xd1c420c829050d 0x1fac06b87ad00ee 0x35c3c088d501af 0xcec0cc894481af))) (q (q (w 0x16342c88987068f 0x1204140839700e2 0x6b44388011061a 0x289c3d88a190802) (w 0x18442db8109114a 0x19042d786370fe6 0x20241478824872f 0x88410d86d68fd7)) (q (w 0x235607e85ec904b 0xe5e2108221072d 0x26ae2db87f31355 0x412500c3590e99) (w 0x1b60e381c900da 0x16342c883470ac9 0x6b4051848100e2 0x26ac51387b10356)))) (q (q (q (w 0x16dc1108109114a 0x6cc3f840a38c22 0x289c50c81ee820b 0x16dc08484211356) (w 0x16c4de41ab8c22 0x101c06e859680b7 0x3f431841ef881a 0x4400981c4868f)) (q (w 0x2f605e80c28023 0x972061c20304bd 0x1f242c6c18d0406 0x140449d45918c82) (w 0x12e44f747f18366 0x27be1aa86e49357 0x11d43a14a0b81ae 0x12ac4388537072a))) (q (q (w 0x13840e281c90206 0xe5e1cb89ba838b 0x7123a1c0fd0c2d 0xa8430e81c580d6) (w 0x28864a2802090e3 0x1df2511c8eb1401 0x16dc4384397872e 0xd5436448718fe6)) (q (w 0x19043e489c4944b 0xce451183969453 0x286c51484e6872f 0x3041aa87ad072e) (w 0xe5e4418a0b01ae 0x28924c6c98d038d 0x4244824397872e 0xe5e1cb89fe920b))))) (q (q (q (q (w 0x100c2c4829d1341 0x2422c4c1090842 0x7c419980ad815a 0x38406f84c703d6) (w 0x6cc10787f10382 0x13cc29b40e18a02 0xd6436f496b92d6 0x27fe2c888cc9343)) (q (w 0x71641b82a10389 0x7c241bc3590ead 0x28a056c1eb015a 0x18dc32081ab0b5e) (w 0x28e11084211376 0x1de43d688eb11e5 0x1a8c2c884e68357 0x1e3c11086af0356))) (q (q (w 0x1ba436687190146 0x1d8c39a868501ae 0x163c03840a3872e 0xe5e21887508357) (w 0x18c2061c0c10185 0x2044318458f81f2 0xc2c29d4a23841e 0x2044315453b861a)) (q (w 0x28ae408863c9453 0x21c43bd88090ef9 0x14e408183951002 0x172c2db87f30dba) (w 0x1bf427b8949136a 0x28ac0fa820f0d56 0x8841ac87ad0e9a 0x282c05183550e2a)))) (q (q (q (w 0x1f241d988b69013 0xece32386530fe6 0xebc1db8655116d 0x13ac11083b30a2a) (w 0x1b9438a877f040a 0xebe06b880906aa 0xfda1d9c7cf1111 0x204400343b7886a)) (q (w 0x1d723e7c20f0cab 0x256c3c7475d87ba 0x202620984370ae6 0x60c0e387d109d9) (w 0x3fc40081430206 0xf9a3e8c0270352 0x21cc19b825d02ae 0x17043ec87c91026))) (q (q (w 0x15cc31b86410c72 0xa843c783d3082e 0x7e43e8878d09ee 0x6a447988090d5e) (w 0x1ba411087cf0e02 0x7e43e887d70f5a 0x23cc40480270d5e 0x88405187cf0e02)) (q (w 0x1de438c80d70dd2 0x1fcc1d44157875e 0x213a19bc47b0c22 0x15cc00381830826) (w 0x19343e487ef111e 0x1abc1c388ed0ca6 0x1de4479802710ce 0x35c37480a30f22)))))) (q (q (q (q (q (w 0x35e1d781570e32 0x1e020abc61912d9 0x35e06b879306aa 0x17d21d4c4290ae5) (w 0x270c2fa43af9022 0x1f462ec82948f9f 0x17ca198c3310fb1 0x6cc4e447d98afe)) (q (w 0x96429780d69013 0x219e07e886a909f 0x1fcc36e89290a6d 0xca4026486b8b6e) (w 0x223e010812e90e3 0x235245bc4e311b1 0x118c0e648d581fe 0x119c33d41cd81ea))) (q (q (w 0x11ec20a89da91b3 0x25261bd85149253 0xa06140828307f9 0x27823eec2070fb9) (w 0x64c130495b840a 0x10c414828892db 0x10e2728077118e 0x25b610180bf12d9)) (q (w 0x139403b88410085 0x26d607c86328087 0x20224e4c0eb133d 0x1f2c50b49e191aa) (w 0x17b23e5c28f08be 0x24ea505c07710c6 0x227a517c4bb07c6 0x28ce12c852f0086)))) (q (q (q (w 0x20a49bc195126d 0x13843a34a3b80ea 0x10dc15087d68e8f 0x10943e54a3f804e) (w 0x2916421829a8f97 0x19e245fc19b117d 0x107c0e64679840a 0x3c0098130839b)) (q (w 0x9fc14183e6948f 0x293e06d810e84ff 0x3b42304a5183c6 0x113c0d980ac81db) (w 0x1f64192446188e2 0x13944544a538042 0x11ec20e86789153 0x248c1ca83cc8cf3))) (q (q (w 0x2fc05b818909e6 0x1ad44e282030172 0x127424b831705d2 0x18fc3f987c90b16) (w 0x26ec23d86370c82 0x1d043b7841f0336 0x213c33c86d30d22 0x62629782590aba)) (q (w 0x13ce31c864912b5 0x3c0294679919a 0x108c10287ba80a7 0x191627586cf0c8a) (w 0x1b2c3618a0b11d5 0x19143a0c34f06ae 0x62429786790da2 0x19e61a787888c8b))))) (q (q (q (q (w 0x6cc27181d900ee 0x86c11087070dde 0xe4a505c79b042a 0xd5c3ab4a5585ea) (w 0x296610186b494af 0x66c0c48a0b04ba 0x10b427386410f92 0x4ca0c4c6450da6)) (q (w 0x1dc3f3415d82ba 0x75c08e87868c8b 0xd3c0db88a3094e 0x23fc08b82dc8fcf) (w 0x138415083db114e 0x1bac33586e70dbe 0xd3c29787e70dda 0x25c437f4a0b86ae))) (q (q (w 0x108c5058705104a 0x1fbc2738413083a 0x13ac3ee834f0c9a 0x624110821b042a) (w 0x13ce27984e68fbb 0x107434d87e70d39 0x86c11087dd09e6 0x1e92279c189042a)) (q (w 0x1f4c4ad47dd8f92 0x13cc3e9c205032a 0x209627181d689e7 0x256e43d83d3136d) (w 0x1c1c37784a70cf1 0x129e10a821b0442 0x19e24dbc7dd0c81 0x282e29782590086)))) (q (q (q (w 0x97c0c585dd1121 0x190419b87c9053e 0xcde20e84e70c6e 0x1340a0811b0815) (w 0xa8416288ef0652 0x1ad419b879b086e 0xd5c3c48757004e 0x213c50586ef069e)) (q (w 0x129c349876f0d22 0x5060c484f314b2 0xb1408d88ef10e1 0x62601388a70542) (w 0x67c253c0bf04c9 0xcbc1be836289e7 0x24402387b2865f 0x166440480df05b6))) (q (q (w 0x140410789d903d6 0x8540a08363836e 0x28b41a786fe86fb 0xdf410d82150362) (w 0x1274174832486fb 0x10b40984599892e 0x4c332819b0d27 0x25c438247b3801e)) (q (w 0x139c1a7841d0dfe 0x2834004845890e3 0x3b419788eb0042 0x11ec29885330dda) (w 0x1b6c29786df0b32 0x15f42c186b90336 0xf42f789150b46 0x1b8433482250446))))))) (q (q (q (q (q (q (w 0xd3c37383570442 0x16bc3f7884f075a 0x162c31c88130c82 0x21421684e70c7e) (w 0x86c36b86b913b2 0x271405f8221042a 0x10b427386410f92 0x1b7a004c2210d72)) (q (w 0x1e9c3d586e70312 0x139c1a784130856 0x2201ec66b109e 0x5041be86d71446) (w 0x1a62004c2210436 0xdf434d4085885a 0x139a004c2210012 0x2410180ed936e))) (q (q (w 0x108c4f086ce8313 0x1dc49e4223885a 0x13418280230106 0x228c122824313ca) (w 0x6dc427834f0fce 0x6240a08223083a 0xb4c16f8a408313 0x270c0f880ad112e)) (q (w 0x2024122860501be 0x7d40db850106c6 0x6240a0800901da 0x8960d88a0e8447) (w 0x20420bbc177146d 0x138c3f442438422 0xcbe26d884685a7 0x1aa21bec4df0bc5)))) (q (q (q (w 0x6e450e45318aa6 0xede1ed83b68a67 0x287a2c1c0d111ad 0x137c40a45e3899a) (w 0x77627181dc8cd7 0x16a20dc41b1209 0x8b440f405b860e 0x12d625a8a2e89c7)) (q (w 0x25aa036c4d900d9 0x129423b44d98a76 0xc4e26f831288ef 0x284a20dc4d70835) (w 0x6440e644a588be 0x135e26b8588839b 0x1b3a196c32d08ed 0x13dc36186d10c8a))) (q (q (w 0x10b420e84230d96 0x139c1a7887106ae 0x172c2e787f30fde 0x1ca4004819504ba) (w 0x243d244778312 0x6260c487290b13 0x1d3c3c2811d1001 0x14bc12c80431466)) (q (w 0xd3c20e84230856 0x6242e787ef110a 0x214111404388ee 0x66c34c40858086) (w 0x624394825c8313 0x62604280430012 0x1b2c1ca84750e8d 0x14e429b86d10d86))))) (q (q (q (q (w 0x24941ab8413085a 0x21c41a7888509ee 0x172c2e787f30fde 0x21600480850312) (w 0x7d40c4c8110c09 0x214111c19504ba 0x2222042c0090086 0x2142e784778fde)) (q (w 0x80c2c440438086 0xf601e86b8810b 0x16dc23f81071319 0x10c01e46458fe6) (w 0x1ea201ec4e7085a 0x1d4a354c6d111a6 0x1e9e3678785147e 0x1aa43d388d30e81))) (q (q (w 0x10b40d9820f06ae 0xa22354c423083a 0x1aa42734741822e 0x1aa62e787ef069e) (w 0x2160a0852f010a 0x1b5c32081f90fb9 0x2140218009007a 0x10b42c888848f4f)) (q (w 0x294436e45918012 0x1d023d5c1a909ee 0x1c1440081c50036 0x1aec37f87030dee) (w 0x79403380708037 0x1eac49085a50ada 0x6a427b886f125a 0xd5c19b801b00e3)))) (q (q (q (w 0x4429d834f0ec2 0x16dc2e087f30fde 0x80c2c485cb0b9e 0x2404287a70b22) (w 0x214021869a810b 0x14c0ae849e8087 0x12ac0e4405380b6 0x98c029809b013e)) (q (w 0x162c008853b04ba 0x1fcc32287c90b5e 0x18dc320863f0b6e 0x24021842d110a) (w 0x66c042884f075a 0x4411186988023 0x1aa4021c009010a 0x1c2029c1410a5e))) (q (q (w 0xd5c20e801b03ee 0xd3c273803d0ec2 0x16dc2e087f30fde 0x14c02185cb0b9e) (w 0x2626580090022 0x24ea008c4cb0281 0x80c132401b800a 0x10e2d38620807b)) (q (w 0x4b2029c2150b19 0xbbc04640719182 0x2362348856810b 0x17aa0aec4d510d5) (w 0xde40e2c46b08ba 0xcde22781f08447 0x14aa1bcc41512b5 0x28b222ec501041e)))))) (q (q (q (q (q (w 0x14ae37f84ab8362 0x1dea29dc0110efd 0x22dc3be41418282 0x1eea2b6c4171436) (w 0x6cc2b6858988d2 0x132c00886fd0dca 0x13ac110821b042a 0x50429d82050a76)) (q (w 0x132c42741418996 0x1bf41b186e48a77 0x86c11081410012 0x108c0764141842a) (w 0x80c3bd80ed8996 0x2435580090282 0xcde28483368283 0x21ca2b6c11301d1))) (q (q (w 0x1dba0d7c1af0292 0x25222c8c92f09d6 0xe141a545a589de 0xe1623387f48697) (w 0x1fe22d3c4531321 0x1ff22f5c7310d02 0x15842a5462186e2 0x1aa623384968ac3)) (q (w 0xe9a2f5c75f0bd5 0x24d23a0c0af06e2 0x39c4f447a7884e 0xb86170801a81cf) (w 0x5ee229817b0915 0x24da3d5c2170ddd 0x10741ff47e78c4e 0x1fa612381d687ff)))) (q (q (q (w 0x942395c41f0e55 0x60412847fd8152 0x240c0548769102b 0x1da626e8865073a) (w 0x125a40fc45f0fe9 0x211e0ca893713e6 0x170c32485cb0fa9 0x13c410285b90b6e)) (q (w 0xb9e173838a8b73 0x26921c5c4cd0de9 0x178a2e1c21d030a 0xc8426c47d588c6) (w 0x6c40eb43198632 0x34441f80d68643 0x1904465863889b3 0x7ec27884e70c6e))) (q (q (w 0x146427887cc909f 0x3f414447cd8a2a 0x2196234889c90af 0x7ba435c21712c9) (w 0x3d435e486f89b6 0x13443dd48718e36 0x1e9e0c887a69183 0x139a465ca1509cd)) (q (w 0x109c30587ef04aa 0x235e280852884ab 0x227644e8a151079 0x8a40f181690a6d) (w 0x8a621184e682d3 0x37c0f3817902a1 0x6a06fc67f065e 0x1d7447083f908de))))) (q (q (q (q (w 0x5462118a168037 0x1a2a01ec0c10079 0xdfc12e825f0172 0x19fe106885a83cf) (w 0x8ac0f280a10a71 0x78c0818a088143 0x6a42e385bf038e 0x1fa626f87e88457)) (q (w 0x23da412c1b71049 0x5ec2a4485b8fde 0x17c2482c50703d6 0x82428c45d98bb2) (w 0x145a490c467122b 0x13dc2f3492d932a 0x1fe434584a68bcf 0x129e22d837f149a))) (q (q (w 0x2934253821f03cd 0x224399468b8316 0x13dc0f28873010e 0x9dc06782ec8e67) (w 0xe0c490492f84fa 0x252611e84aa926b 0x22ea14dc2fd0535 0x10dc09f42fd87b6)) (q (w 0x204c4bb48bb804e 0x186e51c861a92b7 0x22ae40986491155 0x109622f842507cd) (w 0x66c12e82150955 0x139c2b9874b0dda 0x194c32687c90fde 0x259610387950852)))) (q (q (q (w 0x259423480f51139 0x22763ca8429040e 0x192440980f510c9 0x1454111851290cb) (w 0x13bc1dc82e68447 0x116c3dd8519093e 0x162c31c864908ce 0x2702173c4e70c7e)) (q (w 0x259621183b988be 0x1f7e0f287df0a25 0x293a4b5c3550f1d 0x58c02c812b137e) (w 0x97c0e381e30132 0x1f242df85c709da 0x16610b81a909a2 0x7ec289849309d9))) (q (q (w 0x2334087412b89e2 0x36c22285d70b42 0x7940f1835f02ce 0x71c09585cb0b82) (w 0x145417782170352 0x139c02c86530a26 0x36e27881fb09a2 0x19c1af80930109)) (q (w 0x26412f87bb0a2a 0x16432481c903ca 0x18e42db85c10f92 0x6a426886370c82) (w 0x16627881fb042e 0x85c02c85b901b5 0x1dac39e868d0352 0x2161ad878e80cf)))))))) (q (q (q (q (q (q (q (w 0x24e1c180c10709 0x1df204cc0f90c2d 0x1e74087c71d0012 0x1d0c44e86d08257) (w 0x1c740d881c10132 0x2663cd86b30426 0x26412384ab113d 0xa9204cc77d0256)) (q (w 0x1dc1ce83430cd6 0xbbe52282c082c7 0x1e3c04c81631141 0x1d5204cc12b06b6) (w 0x1dc041802506ae 0x6c45168239019e 0x2663be80990d1e 0x2282095c34f0ef9))) (q (q (w 0x8ec02440998132 0x54a0b1c27d04f2 0x1294326415382de 0xe162ac896a82df) (w 0x185a222c8110c2d 0x11fc0c344939386 0x1e1c0138a3a830f 0x1241ab834f0eaa)) (q (w 0x192449045a18d1e 0x1b4421484e70c72 0x1acc1c384d10b42 0xe143cd80990dda) (w 0xe163be827904ea 0xe14249c4930f29 0x168626e8548870b 0x1df41c280d312d5)))) (q (q (q (w 0x16e610489c0870b 0x1e6a2e3c1b311a5 0x13dc2c483cd0ab2 0x20c3ce81fd0576) (w 0xe7c12088ef0e0a 0xaee06982350162 0x1e6c3ce838713e9 0xb12335c5590aae)) (q (w 0x18c2c18083067e 0x5cc02687b7087a 0x192415d866b04fa 0x1e1c3aa84e70c72) (w 0xf94347834f06ae 0x1acc06986d10852 0x13441ad878f0efa 0x11141c280990dda))) (q (q (w 0x17450242bb8926 0xcdc521433f807e 0x6cc4048235112e 0x13fc27e86c6866f) (w 0xbc40068160870b 0xb41c48197063a 0x52c00085d70676 0x5a42fc85fd0c02)) (q (w 0x16d41cc8873035e 0x22404585c10fe6 0x191c3298651010e 0x6a443c88550fbe) (w 0x6113846709e2 0xd6c3b5873d0d1a 0x1bb435981f50eda 0x1e6c10587050132))))) (q (q (q (q (w 0x29520a5c2bb0422 0x34c48183cd06d2 0xd6c3c78557073a 0x1e7426e82bb0422) (w 0x4ae09587870296 0xe341c289f70d8d 0x13dc3fd414b871e 0x8b6116864482d3)) (q (w 0x1da215dc4670e5d 0x2643ce85210aa6 0x43a178c79b0256 0x25c025410f8256) (w 0x1df4178889e863b 0x1bb43828067021e 0x1e3c095871d0132 0x10b436842f186b6))) (q (q (w 0xf7420983f501fe 0xcec2e9804a8677 0xe340a586c70a46 0x1e74298855305e2) (w 0x19c3cd84d1021e 0x4ac38e80990dda 0x19e382835b0f1e 0x264376831d0ec1)) (q (w 0x19c3ca812b0e3a 0x22ac31c40678e0a 0x65404986b2821f 0x24e095871d040a) (w 0x19043e482070d15 0x55a0a5c6390c92 0x169410f85d700b6 0x62c132845b0696)))) (q (q (q (w 0x52c10280091492 0x18fc3e486490b16 0x233421686410c72 0x13443b5873d0d1a) (w 0x1c7404980990dda 0xa5c1c941578256 0x69c1fb88e111f6 0x185c0b883df060a)) (q (w 0x2004013839d0286 0x1ea4473878701fe 0x52c273834f0826 0x1cf4347868d0d66) (w 0x134403381b30ed6 0x1e3c28780990dda 0x1c74004879d0126 0x66c0ab40938256))) (q (q (w 0x4ac38e80930da2 0x113c05640938efa 0xbfc293838d0d8e 0x83c0d9855311ae) (w 0x19c049879b0a02 0x1c743be80090f3a 0x50a033c0850256 0xeec3fa4085804e)) (q (w 0x18840f64093876a 0x18840f440998376 0x15242a580991172 0x10c24140998a0e) (w 0x4ae20e85e08087 0xc0abc0090c79 0xbc4402866e85e3 0x1a1c1a1839d0d2e)))))) (q (q (q (q (q (w 0x18f41a783550d06 0x7400b80030032 0x5e2aa888a8007 0x5a00cc4230939) (w 0x82c331401d8062 0xfec21f42f18366 0xa961fd82a4860b 0xa9a19dc3fb0875)) (q (w 0xf6c03342a787f6 0xda61f0806686b7 0x19a1c2c3fb0f51 0x10340334389880e) (w 0xf76204806687b7 0x19a1f0c40b00cd 0xfec09344078822 0x10261fd848a824f))) (q (q (w 0x19a092c3fb0249 0x10dc033440b8866 0x104621a8066881b 0x19a219c4e100cd) (w 0x474033443589b6 0xf8e1f18066823b 0x19a21bc48500cd 0xa84033443b8912)) (q (w 0x47e08f80668543 0x19a08bc11700cd 0x46c0334405880a 0x48609080668237) (w 0x19a21ec8a700cd 0x22c4033443f90ea 0x12164758066888b 0x19a244c6c100cd)))) (q (q (q (w 0x2574033448b92d2 0x136e48f80668927 0x19a270c97300cd 0x20ac033450b8a16) (w 0x160e47f80668a63 0x19a2ebc90100cd 0x187403342d985b2 0x17f61fd88de8bc3)) (q (w 0x19a299c53300cd 0xb4c03346018eca 0xcbe197806685a7 0x1d2a30bc7ed00cd) (w 0x2074033461d87f6 0x7760ee80668c8b 0x19a331c86300cd 0xfec0ef41ef83de))) (q (q (w 0x3ee07d806683bf 0x19a1dbc3b700cd 0x22dc033466b9332 0x12d625a80668cdf) (w 0x19a341c74700cd 0xfec488415d82ba 0x37e06f80668d0f 0x2412345c8bb00cd)) (q (w 0xbf4033468d87f6 0x1a3e437806685fb 0x5ea033c82500cd 0xfec0ba417b87f6) (w 0xfee10788d682eb 0x18c411284df1275 0x89627d84d10006 0x55c31582110381))))) (q (q (q (q (w 0x7f43994697897e 0x1b060bd84348d67 0x132091c1710245 0xc176404d8006) (w 0x2ae00180aa85db 0x130a195c0030655 0xc12444c38006 0x132600184c88493)) (q (w 0x19d211cc0030471 0xc16846758006 0xa26001828885a3 0x208216ec00305b9) (w 0xc16d46c78006 0xa2e001828a85b7 0x24ea142c0030509 0xc28546d18006))) (q (q (w 0x1436001850c8a17 0x122376c00313cd 0xc41f40498006 0x191600186448e0b) (w 0x1fc20eec00303b9 0xc022471d8006 0x38600180e0808b 0x24ba25ac0030969)) (q (w 0xc00d47338006 0x1cf600188568037 0x58a26cc00309b1 0x68c03240038006) (w 0x6ec0a6856c80cb 0x29c02f804c829b 0x75a0b1c27902e2 0x6ee08f848b11ca)))) (q (q (q (w 0x1eb421e8117000d 0x1cc0ea456d8ea2 0x1d1e13580490e87 0x9ea3a5c4c30a95) (w 0xd5c2b647558472 0x1de411486f50f1a 0x86405c825e8adb 0x97e26f89ea8433)) (q (w 0x1a3b2c7050105 0x15b23b4c7910486 0x15b6268804b012e 0x1ba23b5c1b5000d) (w 0x195410787010ada 0x15b63c887690e32 0x15b426f88f11051 0x1c64003853b0f26))) (q (q (w 0x9542e7456d8ed2 0x186a3b4c04b0cab 0xacc0b584830016 0x4b449c83ed00ae) (w 0x204c24f89370266 0x190431c86270b5e 0x10a40c6857304aa 0x118c29786cd01ea)) (q (w 0x964268856d01ae 0x3d40c6846310b2 0x28a0b5c56d0d9a 0x15b412c87930996) (w 0x16bc03885f68147 0x63427386410f92 0x40c478898a80e3 0x2dc2a7476d89be))))))) (q (q (q (q (q (q (w 0x934127825b0f6e 0x23cc2e78a2d042a 0x1db409685ab0f5a 0x6c407a8429031a) (w 0x28c35787790406 0x15b4366816b0dd2 0x1dc33182248147 0x1e4426684cf0f06)) (q (w 0x28b410a89fe816f 0x1abc0d8856d0d9a 0x233205bc7ad016e 0x896268816b863a) (w 0xa5c371425b8e02 0x2b4003814f11e6 0x2384082873d0036 0x1e4410781b309f6))) (q (q (w 0xf7c003401b89ba 0x28c3c687ad0036 0x2dc374825b0ef2 0x12a00dc56d0d9a) (w 0x6a445285b70b96 0x6c29d87928147 0x2b60fc84ec8037 0xfb402a829314a5)) (q (w 0x18e42d788130266 0x3d447b83570c82 0x10b412a8627093e 0x743c940b78322) (w 0x1de400d87190f22 0xfb414880b6803b 0x204c21680f508c6 0x1b3405bc8f70c72)))) (q (q (q (w 0x7600e87790ada 0x1e4410889c3000d 0x1c6400e878d029f 0x2774238401d8036) (w 0xc440387f705fe 0x15b436680b70f26 0x1e44108801d0ef2 0x6c38c814f0f1a)) (q (w 0x7603980288037 0x1eb2014c3df0515 0x166c06340b78956 0x14dc2408095013e) (w 0x191c32987f30aee 0x364331838712de 0x1cd434280070ef2 0x6c26584eb0ec6))) (q (q (w 0x8c411c8701009e 0x96435780b7042a 0x2560d8824b0f26 0x25204fc2090d5d) (w 0xb7c3ba409591e2 0x158205bc9910b4e 0x1cc05b86710e82 0x141c1be82470956)) (q (w 0x137c04a801b0a1e 0x31e08f8006816f 0x108403880eb0cad 0x6c436680c7099a) (w 0x6c28780950e32 0x2de05b870109be 0x2de05b8115000d 0x137c05b88f103b5))))) (q (q (q (q (w 0x132c06b40b78362 0x25604a80b70f26 0x13ac3c686a30b11 0xe1c3bc40b78036) (w 0x10f41cb40c78036 0x19343f789bb09ce 0x82405b80c70a2a 0x13ac26887ad0d5e)) (q (w 0x1ba4366801b0f26 0x13840f7414f812a 0xd6c20984311016 0x26ec27387010866) (w 0x19342db87ef0dba 0xce406385150c8e 0x13ac26880d70f5a 0x1ba4366801b0f26))) (q (q (w 0x8240a78103012a 0x2da0a7c01b0d5e 0x1e4c00d814f013e 0x2de04a86e909a2) (w 0x1c020a7c1a90c5d 0x3fc000c80b0002 0x1e4c3b187350d0a 0x25437484d101ae)) (q (w 0x76e00d8209016e 0x11a444080eb0001 0x1cd434281db0f1a 0x1ba426880d70ec6) (w 0x19343058339012a 0x13ac10480c70a2a 0x1de2000c01b0f26 0x2dc20680c791e6)))) (q (q (q (w 0x76c3eb40d78002 0x35c06380270542 0x1eb405b83390002 0x27c00d40018d5e) (w 0xdd40d98876813f 0xe8c19988e10a96 0x202a05bc4dd0a0a 0x82c39940c781d6)) (q (w 0x76e08b868a81af 0x108c12dc7b90a31 0x1ba4268837d88d2 0x1abc1c3809f012a) (w 0xfda1cbc01b0ef2 0x124c244800505f6 0x1d4427088e10816 0x41a783570f06))) (q (q (w 0xf7c48c87790ed6 0x600383970f1a 0x146432687ef0de9 0xe1c0008467000f) (w 0x134404f86af0ef2 0x600d80950dd2 0x95431c864d1195 0x6e211846710ca)) (q (w 0x103c00683870fa1 0xf9c1f48519149a 0x18e425488130c92 0x3621184e70f76) (w 0xc9204ac475080d 0x27e17282950bb2 0x1a321cbc4eb0f75 0xe8e0db824709be)))))) (q (q (q (q (q (w 0x29e05380a5105d 0x1c1408c80810f69 0x8ae113822a8103 0xff20aec22702b9) (w 0x26ea1fec309061a 0xc34183819b1166 0x13ac4c1440f8842 0x10c6185830d060e)) (q (w 0x120621982a107b5 0x1d6a270c0050b91 0x11bc26d453b8012 0x13ec29a87728ac3) (w 0x15b6185830d09d2 0x22bbc19b0031 0x155c00045598ab2 0x154e2a980008aaf))) (q (q (w 0x2193c3270001 0xe74000438f871e 0xe6e1cd8000873b 0x21d0c3a10001) (w 0xe7c00043c18782 0xefe1df8000873f 0x2194c3290001 0x34c00043c38786)) (q (w 0xe361c6800081a7 0x2066c0cd0001 0x35400040cb8196 0x346068800081ab) (w 0x21e7c3cf0001 0xf2400043c5878a 0xf2e1e580008793 0x21e3c3c70001)))) (q (q (q (w 0xeb41d34001879a 0xe461d68390874f 0x13621d6c3ad0ab5 0x13540b443cd8082) (w 0x136626a85e682d3 0x29a032c0cf00c9 0x7e410c40a78152 0x33e26a822c8153)) (q (w 0x1f7a050c4f70141 0x117c00641f989e2 0x79e10381e6801b 0x256210cc0d3079d) (w 0x108c37c86c50b8e 0x14d44af84f7085a 0x18dc31f87f30b16 0xe401b830b061a))) (q (q (w 0xb2c16482c70076 0x90c2e4422d8996 0x1d6a2adc42d0d8a 0x166e2ac858986aa) (w 0xdbc27e82f709c1 0x84444583cf0792 0xdbe1ce854685ef 0x115c22486230ee6)) (q (w 0x138427e85270ab6 0x85417b838f071a 0x17ac069843304f2 0xc1c2c4875b069e) (w 0xe401b830b061a 0xb2c16482c70076 0x138217bc59b0422 0xc2e29482ff071a))))) (q (q (q (q (w 0x1d9c2b9863b0031 0x1584362842d0336 0xb4c27081170dc2 0xa8419984810912) (w 0xbdc388830d060e 0xd3c3af401987c6 0x6d4222801905a7 0x1d6c3b984fb0b92)) (q (w 0xbdc00487108033 0x1d6a00cc0190eb6 0x23e2222c75f069e 0x1d6c1aa84e1873a) (w 0x1b843b985eb0542 0x139c2b98885099e 0x1d9c2bb86270fde 0x104c206840b0d8a))) (q (q (w 0xdc18683070032 0xb24163803b0072 0x6617b87110596 0x1fcc22b856d0a4d) (w 0x8442658637045a 0x1d241ab875a845b 0x17aa00cc01905ef 0x107400c455b873a)) (q (w 0x166e29d87108adb 0x1ffa2d3c6111479 0x22341ce830b0892 0x84422287730a42) (w 0x14b2185c5890ab2 0x8b4273452d871e 0x156418584d30ada 0x166c116c5890032)))) (q (q (q (w 0x134e428862c8617 0x149c0fa8195093a 0x151c10a81810d0e 0x13742a9839d0a96) (w 0x1074185877309f6 0x1624222830d060e 0x6600c822d0e22 0x1861e480610789)) (q (w 0x1dca116c0fd0b91 0xdc26584cf0ab6 0xb24163803b0072 0xf4c1fe430b8596) (w 0x117c211849487fb 0x643b7830d060e 0x15b620b83fc8ab7 0xd6c07f841107e9))) (q (q (w 0x1b8418588f88bb3 0x133c2f582a109a2 0xec01c82c70592 0x179e26682cb006e) (w 0x12311c11d1001 0xfd41fb833305f6 0x12241a0868f0a62 0xa84322840b06b6)) (q (w 0x219c2e4462f89ba 0xd6c2c185d70892 0x17ac21982a10816 0xe416382c9069e) (w 0x1d2416580370076 0x1fbc37a875b06ae 0x162c2ad89590cb6 0x155c3b985910cba)))))))))) (q (q (q (q (w 0x641ab87490bce 0xb2401c875b06aa 0xb2c01b803b058e 0x64102876e8bcf) (w 0x1a9a31dc5e70e22 0x18943248519070e 0xc1c23381950936 0x1c4400c876f061a)) (q (w 0xc1e31d875b0bce 0xca224dc8f90dc1 0x1343db82c506aa 0xa843ad85e100ea) (w 0x1edc19482c48bc3 0x1624162c39f009a 0xd6c2eb817f0bc2 0x111420582a1087a))) (q (q (w 0xe842a6444585ee 0xe7421887728bc3 0x643b7845f0616 0xd5422287670846) (w 0xb243ad834f0bd6 0xdc01d8039058e 0x1d84370430b8596 0x1d24150830b11f2)) (q (w 0xdc1a783570bd6 0xb24163803b0072 0x189c3f7875b0596 0xc2e22287670ab6) (w 0x41e483270725 0xc1c00c833300fa 0x1f41e444318686 0x27ec22b851106ee)))) (q (q (q (w 0x15b436289590872 0x16fc324858509ae 0x164432f86590cba 0xd0426e877309d6) (w 0xc3447c86e10862 0xb1c01d8039006e 0x643b782cb0592 0xd0c18584cd060e)) (q (w 0x1b1407f89588863 0x16fc2c284d70ada 0xdc186865f0cba 0xb24163803b0072) (w 0x111618584cd0596 0x10a41fe85bd144d 0x8b436282150ece 0xd0425e86ed0a96))) (q (q (w 0x11142c8877309ba 0xc2c26683070032 0x10c424d834300d6 0x15b44ad861287fb) (w 0x643b7822d0ece 0xc2a116c30b099a 0x25bc42f44319376 0xec01c82c70592)) (q (w 0x1be4222c2cb006e 0x1d6c484820b0937 0x1dca26bc0190ede 0x100c2c8810312a2) (w 0x135c32386110fe6 0x133400c830d0612 0x26bc30b0362 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1153043564357484640),(1,9445602263833748250784),(2,128657491853475),(3,4612217502563958489148),(4,8523522113),(6,309520676859617323532547489821),(8,138546988621889),(11,1148557009979408577),(12,2072655),(13,68726255222825),(14,7379521880585344901264),(16,1188989885118226436),(20,1876195),(24,139105066270805),(30,1441205211434975261),(33,10884146518071693852718),(34,125907571761321),(36,106114751733918),(37,175926223003703),(38,11678236816),(41,1441256888481423389),(42,1657384043479703561),(44,7646777936416987484418694655172614),(45,29017208250474767954706438),(48,1153043565162668128),(50,936854836707729548),(51,855786745819873382),(52,15532527832722422546451),(54,421964591918609231565097876458729044574212),(56,4989925902354242246334129958625316),(60,968378385771675807),(61,117659959279767),(64,7121267467952061710497),(66,1044945626281091236),(70,38388006927212796845719588),(73,37782916796570781411147824),(74,9076816006643677257830),(75,3088705),(76,9445881518896952344763),(79,29017319088586640263872516),(80,945881095376874730880709836831),(81,3800322047248767049769),(83,846779546565091487),(84,1441187618846138397),(85,122607426191521),(86,11806208973589176516637),(91,9445881507903849586903),(94,123616244075262640916799494),(97,1441205211435089949),(99,12953542693),(101,10805829728),(102,106113677910112),(103,1860056468783751209),(104,10805715040),(105,12953329760),(106,106113677795424),(107,140750441898160),(109,62480003658384018352044946061995204614),(111,77380661357792576413147238),(112,139104731455675),(115,75566940505900966976217251),(118,572012682375839804),(119,13134568226422339739683),(125,1031424931324297318),(130,1139545960823275707),(135,933444572538004834249670623268),(136,10847144912193109418018),(139,92919941062758),(141,96218610196582),(142,100616656707686),(143,100616522457190),(144,100617059360870),(145,819752450236145826),(146,783718705347706983),(147,819750800901554279),(149,563017030879207484),(160,15301861441),(165,933444571431029033247564865542),(166,8338770590665645785251),(167,2535603293492972090626739244851255),(168,1603350193599184932),(169,128654740119714),(171,10872676417),(174,8377244302933504330179503731466295),(177,77378373754336014241161367),(178,10920972448372451778596),(180,1720444882952609847),(181,531460494117494825),(183,1715940184283226148),(186,131407344443495),(187,100067035119783),(189,16040419431),(195,1657394488840855599),(196,12617850908),(197,1441187618913443887),(199,90673421238055629412868113),(213,1787976333079535634),(215,11585127269531161944099),(221,63475626845951724394519941797177639014),(226,15053106174029839581250),(230,69825901404201),(234,104465886920854),(237,905316444841205862),(238,869295345276100710),(239,5071211524843159262822410688315495),(240,113945612398711187842842662),(243,63144820480365259176496424994962907142),(244,855787295844155546),(247,609136625364764877852272533606),(252,37782916638933249178353690),(256,1711436584387567645),(268,1153042464846127200),(273,1010273924621969205002758537276),(274,35738087776297),(276,25233899621),(277,589406613808621345643270464608943951274039),(278,11073609769),(284,106115691372688),(289,139101174309027),(292,140200551866512),(293,1148524020133937302),(298,28253659177),(301,4612217502564025598012),(303,1153061708312830135),(319,1603340847951945795),(320,13208400242012188368963),(322,1613986),(323,1630370),(324,1728674),(325,1859746),(330,11953868503918762827780),(332,13691846853),(333,15302434957),(335,179226167279687),(336,118210990497894),(337,14362935495),(338,13423403111),(339,14362927207),(349,1657393389329055785),(354,70125925753889800685207648),(358,14942340130748496445506),(359,13134568224772870971428),(360,1679522),(361,14361993295),(363,9076816020391130185906),(364,5152358511344900917096870495879270),(365,1794210),(366,1925282),(368,9224480051020600803506),(371,20771581015989459902792361546885636124),(374,106115691405456),(375,633901773896604297976167841928),(376,140200686084250),(379,1638479),(382,1062975417483559014),(383,1153060609606656188),(385,139652339056725),(386,128106527785063),(387,2105423),(389,835663),(391,114912656949392),(392,9076622340864248823952),(393,1148518522240180368),(394,77378373745318368484974736),(396,519972560543174244632928595670747008188422),(398,207262304395319),(400,135252682399910),(402,12396644407632368042000),(403,114912724066400),(404,114912455172192),(405,131403519107230),(406,32702258914241896325796158089501491219058447663108),(407,1153061708111528038),(408,124826092412243085223149587),(410,14631485651),(411,626473226486880425994043752635),(413,128108407095399),(415,963870387694993553),(417,122060220711062),(419,125906296545334),(420,13577299091387066753033),(421,1711436583582408764),(429,15369789542),(433,139100973129911),(436,15772442726),(439,77380661420849021799030880),(441,14363025563),(444,38387896264763852810911806),(446,563014831386099772),(447,1711436583984922653),(448,14020088505352818630716),(450,15301681255),(452,9076870068534930620518),(453,3080295),(454,139103053766752),(455,139103053652064),(456,121510666272865),(459,4686036009554082070588),(460,12913153249393756520478),(461,140202699612256),(462,140202699579488),(463,122609976205408),(464,140202699120736),(465,9445881487010913771623),(467,1004422578033639521),(468,206714964467753),(469,1144036915731415198),(470,141304291885153),(471,139650594578558),(472,115154870340786686197014625),(473,292768064666337308),(475,1031432078150107238),(476,572025879132938300),(479,122610378874976),(480,141302211158112),(481,122609573568608),(482,1153043565163184224),(483,999920077515260000),(484,1153043565162791008),(485,9445732885816805687392),(486,139648782442614),(487,1153042464845856864),(493,9076843043636752203878),(494,9076870068534930358374),(496,1071984267951915110),(497,15235047526),(501,7221052862712165203837777665622025),(509,140754468700347),(510,8191322753161132507215),(511,13208400242012121219110),(514,128106460668006),(515,9076870065234516426854),(516,131407344418919),(517,128108474212454),(518,128106594902118),(519,56630150963241),(520,128108473950310),(524,13134568225872584286281),(525,13208364209366676987945),(530,13134644785966536532036),(535,13577299087540454031401),(536,25233580073),(537,16577650790),(538,17114783846),(539,140203773485158),(541,140203772993638),(542,1031442525658071142),(543,8560257634633176498278),(546,1711436583582425147),(552,77380661402821425928528041),(556,7971868418978875625020946746196004),(557,208915598762044),(558,139104060407995),(560,75566608509545837246251195),(571,3448860),(576,8560307181928007909478),(577,13503584176538450182190),(578,76775239122699144586920038),(580,1148547113166618726),(581,1071984266945257574),(582,139654017663150),(585,1062975419631042662),(589,1711470121371476047),(594,1896084169378045988),(595,517282369375152200151507248507221616861190),(597,14429962423),(600,15532708014095745040434),(602,15235170406),(609,140200686117008),(612,140200551833744),(617,1661864000788856880),(619,9076667379609502548047),(620,1720444884026351671),(621,1062975419899781222),(624,1148536115768516704),(625,4686022464116690903081),(630,11806208974139200823344),(633,1441187618913230865),(634,8707908163813707972808),(645,869295345343004774),(646,7932969247040450445456),(656,16980598910),(661,855786196063404090),(662,9445872506201146097760),(664,69218936178212807294337126),(665,104465886896230),(669,8523472961),(670,1441187619047350281),(678,1153061708313116862),(679,118209782218888),(681,141304359002208),(683,141304358510688),(684,141304224292960),(687,141295767789633),(688,1139536613565079654),(689,14352044320389790793794),(690,14499438098204019703812),(691,1825580282690812405835944039596036),(692,14647012050793696116740),(693,14794766178158820032578),(694,1612353544697716815),(695,14610172612439680614406),(696,15089787958356128956422),(697,25233784887),(698,3481897),(699,13577299089739947188265),(700,124825944698659113875685407),(702,3252489),(703,3350793),(704,15385134061506068627506),(705,76775866397583089014980710),(706,3481959),(707,819750800968704165),(708,794703),(709,3481969),(710,1441187619047546909),(711,100066900877366),(712,1720513604644421711),(713,12617810083),(714,11437733509858740068402),(715,1076460377775333538),(716,911225422741639634535168999440),(717,12885942351),(720,9445881521099197046974),(721,3252519),(722,1711436583985127484),(723,24093048936),(725,3449129),(726,1612358492500041798),(727,3547433),(729,37783433354932895166529548),(730,3547437),(731,3383607),(732,572025879401398301),(733,3449143),(736,3383611),(737,1441220604597821487),(739,125906699378857),(740,1327183),(742,1053962173263970376),(745,21542912104),(746,3219781),(747,8781695138458540515430),(748,129757741391974),(749,3318085),(750,3252551),(752,9445881514498905596000),(753,59380540940324),(754,8032775075259351722838073734086716),(756,13423099976),(758,11275616296),(762,17046978686),(763,1441187619047694377),(766,94019519832167),(767,15302148196),(768,74357719574409954863661158),(769,3514721),(770,1327132),(772,3088741),(773,3449189),(774,3121509),(776,3383655),(778,1616862092127092795),(779,9076870066881837711462),(781,1652860646737387524),(782,14362271847),(784,1826971),(785,1031434827868741734),(788,14362624086),(789,12886229056),(791,77077470609135697128767590),(792,12215140406),(793,16912760956),(794,128107467563177),(798,1327188),(801,9224218816401005355167),(804,3416445),(805,1112493574183149722),(810,21542772777),(811,1135012671697338532),(817,100616253915238),(819,17047019639),(821,1031433178601300070),(822,12483575866),(823,855784546461098086),(824,1148520721598988442),(826,999917328870736022),(827,9224480048271284650147),(828,138552827412565),(829,38388006945228844958187568),(831,1153060608667033787),(833,8781695136259517259878),(835,131407545745511),(837,905316444975431782),(841,1333091880732508168),(843,1139548705441202303),(852,1657393389731905584),(857,3501389872573015421419716306220483021105053700),(864,140204310388907),(867,127556839030920),(872,137455463710882),(878,1396185707433091110),(886,14161354917),(890,25233899623),(893,1053962173935091798),(898,12953436321),(902,97318457376927),(905,7010586999660775391376),(910,139104731226274),(914,1044961022799577252),(915,15302459497),(916,12482781245),(917,195719982784553),(919,1657384043480219689),(923,128657491853396),(925,128657491853340),(926,15369658533),(927,1053962173263855674),(929,104465886920863),(931,9482495749231985631398),(933,77380661420849020725108880),(938,9445602261084499345552),(942,1139539913710534820),(944,25233760311),(946,106114550251656),(948,454899300452196393),(952,37783433363966486458630192),(976,37782916828102027123327024),(977,61146678563863869729240144123164606480),(978,175926223028284),(979,162734499242022),(981,9297978736455878959163),(983,13208337187768711438383),(984,886458763938104537795170590761),(985,162738995732487),(986,869295345141883030),(987,110512596828297),(988,25569443944),(989,4612235522460361752636),(990,1711436585125814331),(991,16913359069),(992,1153060609606910145),(993,2150158270771006118228631549427716),(994,864796144299327633),(995,37783433323418694569132080),(996,3547457),(997,37783433323421443348201508),(998,14020552418997270446140),(999,139653346197630),(1001,69827377504318),(1002,6913040420),(1004,2760969),(1005,8560320675132556468360),(1006,238048629997628),(1008,3121521),(1009,886400735498763035597200613417),(1010,572013781484757033),(1011,1891572323615285313),(1012,1148520721599053990),(1013,463926292661215268),(1015,3449209),(1017,3383679),(1019,1148557009039663292),(1020,2150158270771006118235229424582662),(1022,7084410014100092207265),(1024,125907571646630),(1025,756693254527254568),(1027,1157564200911634496),(1028,16980074660),(1029,12953542820),(1030,138550947848221),(1031,16912900220),(1032,12617851043),(1033,3416421),(1034,8818408463377465000094),(1035,1053967671761666148),(1036,8560320698774472695972),(1037,1044928033423917201),(1039,37782658519626954911907872),(1041,9445881521099196866743),(1043,6494042136800291741832),(1044,1107986124989816982),(1046,1053962173263904832),(1048,4353900011494855540768),(1049,1711436586065633340),(1050,1711437685778587708),(1051,138551887888481),(1052,108203214751036998446268454),(1053,110511657238673),(1054,23958831208),(1056,1107994922022412438),(1057,1153060609606656197),(1058,140200014921887),(1059,13577938670708035747905),(1060,631423777755086811763161129138),(1061,1333091880732508196),(1062,1107991623756079254),(1063,170160791682970799638740713947170217541638),(1065,1715941283929243707),(1066,38388006945223344514359351),(1068,32644797613767974040444964),(1069,28253872169),(1070,138001259675772),(1072,9371810715761507786807),(1074,15385147564608570490921),(1075,129757943210147),(1076,94905178138069340432818202),(1077,11437445232199628939305),(1078,1715941283929563174),(1080,1026926279431553061),(1081,94905362591999278646181930),(1084,1711437685778645052),(1085,1720444884832018494),(1086,4103509997918718048664726944687801635594027014),(1087,13577290084191100600337),(1088,1603340847884836900),(1089,794652),(1090,25233973352),(1091,13422469148),(1092,3080220),(1093,1153060609606779073),(1094,140204713017537),(1095,49186790657690541945617043362850930692),(1096,119686534126683053747314694),(1097,712732),(1098,1153027620230996113),(1100,14362091606),(1101,89464311135655545251635236),(1105,16577388646),(1106,11437445230550093021225),(1108,118209782366374),(1110,108205022599511867673821254),(1111,1107989974220087459),(1114,869298092913451057),(1116,16040419490),(1118,1441187618913329184),(1119,38387896242224961335820329),(1120,4612235516962534817847),(1121,1603338648727339044),(1122,4685936901222000189488),(1123,118211594469559),(1124,138003139313847),(1126,25233899561),(1127,17047142519),(1128,1441187618846335024),(1130,15369281576),(1132,4686036001857164771376),(1133,128655344148651),(1134,517282369375152203173858713549940847779846),(1136,1148542164492017842),(1137,1108007019066613958),(1140,14362787959),(1142,1711437685778513980),(1146,109964048375872),(1147,25233973289),(1148,122060220711095),(1150,8449410519962276364451),(1155,1612358492500041766),(1156,12617965732),(1157,1720444883556614203),(1158,1441256896803119145),(1159,1053962173263822902),(1161,13134568226422340206633),(1162,1711436585126035485),(1163,117659019255848),(1165,314473646569911892749278756912),(1166,38387379737915387816665136),(1168,208915598639133),(1169,1720444884832018526),(1170,1720444883556638779),(1171,1053962173263708200),(1172,4686036001307274739760),(1173,1062975419295498403),(1174,2535603293493341052535310234648626),(1176,1657385143260479529),(1177,1333122667058085896),(1178,208915598680093),(1179,1657385142992019521),(1180,1603340298196131881),(1182,1139528366019649622),(1183,12483272765),(1184,139100905013276),(1185,1441221704109482025),(1186,10920940892388331929605),(1187,9224444023324234522794),(1188,140202162528439),(1189,118479416146543790589607942),(1190,572014331643256873),(1191,1135035763589218428),(1193,140200686051494),(1194,8338788606713825362083),(1195,1697892797807820848),(1196,564532698138107373520033136656),(1200,117659086921814),(1201,25502392379),(1202,69827377799228),(1203,25301065787),(1206,1441187619047448593),(1207,1711436583582261277),(1210,4612235514761900949545),(1212,1607853794636111932),(1213,37783433336941040001056809),(1214,1914089222240337968),(1215,11342749780),(1216,38388006954238243303292976),(1218,1130538761300140230),(1219,14499438109751106387972),(1220,56631627276329),(1223,89466414285183267916554278),(1224,15704875175),(1225,3568263527607189239452275158109090302256349190),(1227,1135009372893569078),(1229,9335119980317432561722),(1230,9445602263832808652945),(1231,195719982784548),(1232,109963377385526),(1233,9335097462318087569571),(1234,1441220604597878832),(1235,7221052862712165347956814435360866),(1236,1878070871991353404),(1237,122060220711091),(1238,14429905075),(1239,94905178124557991190700058),(1240,1031449121452834983),(1241,38387896264764402700894256),(1242,138549807849596),(1244,113945612425733335698423846),(1245,25233776681),(1246,237708063293524588113074192390),(1248,572025879401398332),(1249,15369470115),(1250,1441187617638187037),(1251,14362091604),(1252,195724143550565),(1253,65139919988403118505392991128179048454),(1254,4612235514213554421796),(1255,9445602263834016800944),(1256,1720444883556589623),(1257,12885590065),(1258,117660629778481),(1259,1711437685778587713),(1260,139100973129882),(1261,38388006954236044078710832),(1263,14093884496543895527471),(1264,139103590375464),(1265,8560154036998541459620),(1270,1107986125593821343),(1271,12214607926),(1272,4685936901222000189481),(1275,9445872513899741094076),(1276,1107991623756079270),(1278,1657385143259897873),(1280,13422567508),(1281,67405547480326508163293320),(1283,963870387158122641),(1288,37783433323407697774977036),(1290,1711436585864364092),(1291,13134644787616005259300),(1292,1396170314471628838),(1296,6004246906456364983595830488465417),(1297,1139513522277130294),(1298,11275083816),(1299,11437445230550092947478),(1300,105565734117440),(1301,12617850964),(1302,118210252169394),(1304,69827377463337),(1306,37783433336941040001097769),(1309,118208238706824),(1315,1333122667527872519),(1316,1441187619047702569),(1317,1441220604597878825),(1318,1711436583045398557),(1319,10847144907794861588519),(1321,29017208385604196312883204),(1323,138551887888469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482633,get4 s2482633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b426b840f0e21 0x8b6272830b0842 0x139403b88290b91 0xca406a8000881f) (w 0x8e408c832089af 0x103c362450d8a1a 0x1d4024422d845a 0x34c041827b081f)) (q (w 0x16f6183855b804e 0x100c30886371199 0xc3418484210212 0x11122dfc30b099a) (w 0x1be42c886590c92 0x16f426182ed0ee6 0x1dbc26b85bf0d8a 0x1334183875b0032))) (q (q (w 0x111611686e10616 0xa5c15a83930789 0x6d41ef88e107ee 0x20040a18171024e) (w 0xc1c00c80ff0872 0x1b14013822d07fa 0x1c4429d87730616 0x105c2d342b5888a)) (q (w 0xc1e18584cd0ada 0x108408489b90861 0x1b841838959056a 0xdc1868309045a) (w 0xb24163803b0072 0xbdc18584cd0596 0x3fc405849a845b 0x643b784310d8a)))) (q (q (q (w 0x13342b689590eb6 0xec16382c90072 0x166c18582cb006e 0x196c32485850fde) (w 0x1dcc2c886590cba 0x133400c822d073a 0x16243ad82d30616 0x2ac343854c8033)) (q (w 0x223413b82790342 0xb5a01bc2110aaa 0xca4160403986da 0x20b400281568077) (w 0x13f400286968157 0x23d2116c52109fe 0xb1e10882b58012 0x1fcc29c83950789))) (q (q (w 0x86c4a183590b96 0xb1c37e874d0e2a 0x12fc0e0851b0422 0xbe4265850109d2) (w 0x12ec1fc82f3052e 0xb1e290822d08de 0xfe414b82b50a41 0x84425d822d08de)) (q (w 0x231215ac4bf0382 0x1b2438a82fd13a6 0x7d410882b50dfa 0x148428084bf0382) (w 0x8b6163822d08de 0x1c3215aca2b0d91 0x84448442c7808e 0x11bc1ab87368593))))) (q (q (q (q (w 0xc82165c4fd09fe 0xd1c2d7812f0206 0x854113862d003e 0x6444d984970586) (w 0xb2c2f4841d11aa 0x1414382d908f6 0xfbc4cd851d07e2 0x12cc22b846f0a3e)) (q (w 0x13fc27e850109d2 0x8b4075852109f6 0x12ec14283f2803f 0x7e11680fd003e) (w 0xb2e11680fd0c79 0xd1c1a788c90df5 0xa1c2f4840b0fca 0x140407e866d05a2))) (q (q (w 0x8b429084ff09fa 0xb2c00f822d11aa 0x8b62ac852c803f 0x7e1658357003d) (w 0x185a165c42b0d85 0x37409242d1823a 0xb4e00c856e824b 0x15aa16bc0190ae1)) (q (w 0x642b142d98032 0xb3600c82cc85e7 0x1fe217bc01908b1 0x644a543078032) (w 0xc2e00c887c8613 0x1792186c0191325 0x644e543478032 0xcb600c832c86db)))) (q (q (q (w 0x22421f8c0191379 0x6405e43f38032 0x1b600c806c817b 0x1f0a1fec01911b9) (w 0x640e244318032 0x111600c884e838b 0x129a0f3c01903cd 0x6435944598032)) (q (w 0xb9e00c82e68937 0x36a02cc01900b1 0x640a540db8032 0x88e00c82228297) (w 0x1162006c0190019 0x285424b82e702da 0x18e431f86490b16 0x814132809d08ce))) (q (q (w 0x5e27d80168033 0xb9e0d888a3098d 0x22a2253c3871241 0x146e46781b10cce) (w 0x147601282391459 0x1dc0698083135a 0x133c28d878a8a3f 0x7601f801c8a37)) (q (w 0xb12296c51b09cd 0x10f415083430242 0x10b4296412180ee 0x1ddc23a85d6858b) (w 0x14ee1c687368a5b 0x2ae1c6838f0155 0x132c2e9858d0d55 0x20222b1c715085a)))))) (q (q (q (q (q (w 0x55a1f7c45d07de 0xa643ae815781fa 0x1bf41f7838f0156 0x102c2168715129a) (w 0x2ae205874d06b2 0x152a168c8a305a1 0x8021f7c4dd073a 0xe6c39b42018f72)) (q (w 0x270c31e445d8a8e 0x1dfa2b6c20b0ad7 0x2004392456f8422 0x15c61ad80ff0822) (w 0x1dfc2c4c2111455 0x14a417f853a8b23 0x1d8229dc4fb0aa6 0x1824167459b8296))) (q (q (w 0x144425084a90452 0x129622f84a50c9a 0x1c54372814b0ae5 0x19f43968237048e) (w 0x7ac360854c8b7b 0x238a2dfc5070a96 0x11022e4c4330542 0x134437245d38542)) (q (w 0x2ce05983c88bcb 0xe4217cc2f90725 0xbfc2f3c47105be 0x1dfc2908017111a) (w 0x25243bb45eb8f02 0x1fbc3b083510dca 0x1e042f589630c9a 0xf3441d45eb8ef6)))) (q (q (q (w 0x18260d8850b00ee 0x1ddc30487610dc9 0xec41a887ef0e9a 0x118c4b1864d06b2) (w 0xec626584f70a5e 0x2840f2808b0615 0x9542e286270cb6 0x118c0d4822709c6)) (q (w 0x7f426584f70846 0x22a44e3430b8322 0x6c41648101023e 0x1b240e6830b0dca) (w 0x1cb41d8877f0b22 0x17ac355877b0cfa 0xad432a89c48617 0xc2c38a86ab0182))) (q (q (w 0x12ac3bb42b58ef6 0x163426782150617 0x173c21a81b100e2 0x1da412a85e30dca) (w 0x28ac3c086c901ea 0x1dec21184630282 0xec60a0878080e3 0x3b60fb821b01d9)) (q (w 0x139c36484cd0cdd 0x6c421187ef04aa 0x1c5403886aa89c7 0x262401b86c880e3) (w 0x27a01bc53b065e 0x127c02a800b0566 0x3d40c8813307da 0x33402442b388c6))))) (q (q (q (q (w 0xaca2f5c27704f2 0x18e431385af1026 0x2214159c2550c82 0x208c37246098846) (w 0x223429d80370892 0x1b2430487810a42 0x258a01bc77f0bd6 0x1b2407a803702de)) (q (w 0x13c446040378bd6 0xacc273416f83fe 0x22c21842b38846 0x15e430344318112) (w 0x12a427c8913060e 0x5240a38431135e 0x5840af802f005a 0x6a407a85c50b62))) (q (q (w 0x1bc036414983fa 0x4cc0e483ed0016 0x5242d585bb0c16 0x11242a3839d0eee) (w 0x223429d86ab0886 0x10d40b7877f0a42 0x13c0d484d11312 0x1e0411e84c30dca)) (q (w 0x118c33e872d0c12 0x3d401b82150846 0x1dec15a80710322 0x118c0ff89c080db) (w 0x1b242c887810846 0x12406a827c80df 0x1b2403782410986 0xad4038803700da)))) (q (q (q (w 0x230437240378ef6 0x108c231806d847a 0x27043c0406f89e2 0x118c108877f00de) (w 0x1dda037c1f50846 0x133c0d8811d1152 0x15cc27386e5099a 0x1c612e85cf0fde)) (q (w 0x20e419d81031035 0x3dc04f82ab0552 0x22041f3849f01d6 0x18fc30888130b16) (w 0x108c23186370c72 0x13e1e984cd009e 0x1bc38a89d300e1 0x7d43bd8423042a))) (q (q (w 0x1bd2037c6c9006e 0x19bc18984cd009e 0x1c410b86e50362 0x1c544e980ed0f02) (w 0xdc0fa877b0846 0x1792027c06f0d92 0x108c23187bb09c6 0x1dfc27889630c9a)) (q (w 0x1dec037804f0422 0xc2a027c03703ea 0x20a431e406f86a2 0xd443bb84e500ee) (w 0x1c52027c04f0d92 0x12c4b180718ade 0x190431c87c90c92 0x1f4024827a8293))))))) (q (q (q (q (q (q (w 0x209c382407d80ea 0x18f403e808304de 0x8a203ec027037e 0x13c37284d10292) (w 0x1c2027c0370ef6 0x108c231876902de 0x854037809e80e3 0x10c41f681f90562)) (q (w 0x12bc1ea83d70c16 0x1934017802b005a 0x258c508897b12ea 0x844355877f09e2) (w 0x108c231867d0e5a 0x1b940c880f503ea 0x14842a4409f80e2 0x125c10a877f08ea))) (q (q (w 0x193431385f712c6 0x95445187810b9e 0x27c38a85e301da 0x3d40c880710dca) (w 0x108c2318037009e 0x188433840378ef6 0x97c26f845102f6 0x6cc33789290f02)) (q (w 0x91c3e98780809f 0x6c364804f042a 0x82c3bf871513a6 0x1bf43bd81f5041e) (w 0xe8c337401b806e 0x2022027c1b3048e 0x275c3bf807192fe 0x1e0444286390c92)))) (q (q (q (w 0x1bf43bd8423009e 0x13e38a801b006e 0x125c23a825f0761 0x13c36482550c4e) (w 0x108c231871513a6 0x13e01b86fd0ef6 0x5c43c081cd00cd 0x1240d2825f0d92)) (q (w 0x9e4053805f0656 0x6c0278231139e 0x6e01b86fd0ef6 0x12a414a85d506d9) (w 0xc7c18d83230016 0x127c099891307da 0x196c06785af1026 0x18dc32086390c4e))) (q (q (w 0x118c304888504aa 0x13e0c880f50846 0x120c14a85db0c3d 0xfb418f831b0016) (w 0x125c09981651272 0x189c2d78813093e 0x95415986410c72 0x134421184630ae6)) (q (w 0x27e4c4819101ea 0x29e33e804f809e 0x33e10582370bd5 0x83c12e80190efd) (w 0x19043e48a2b03ea 0x33c38a89d30ae6 0x1b24211867d0e5a 0x1c52067c6e5014e))))) (q (q (q (q (w 0x82c3bf86ab0b36 0x3b633e872d041e 0x19043e4803d0d55 0x52637281950ae6) (w 0x16fc13b80af0091 0x52438a82f1046e 0x1b240d98423019e 0x33e37280ed014e)) (q (w 0x14240f4881102a5 0x9e40248643014a 0x222a0a4c1b304ee 0x1dfc280867f066e) (w 0x54e35581490b72 0x1e040a981410e29 0x29c36480ed019e 0xdc37e801b0dca))) (q (q (w 0x6e3bd84630846 0x201bc38f0a49 0x33e1e480a785ea 0x16bc40983eb0265) (w 0x2112076c6410c72 0xe7c00041538362 0xf44203415f819a 0x45c31e41a58206)) (q (w 0x149a0f4c0ff0d16 0x1bf212fc01f041e 0x7141c0426f8416 0x28e10b80a2838b) (w 0xa5627881ff12e9 0x6c1ac81e90e99 0x1744049897c8557 0x1e0419782151496)))) (q (q (q (w 0x10b40c882051382 0x24e23382ab0d92 0x11d4205848b0c79 0xc7c37287710e9a) (w 0xa540b784f103fe 0x24c38a856d0dfa 0x10b40c8801b08ce 0x1492049c2ab0d92)) (q (w 0x1dfc00f846d0722 0x6c16a82df0126 0x1cdc47180b68127 0xa8420585610b06) (w 0xd643bb874d0866 0x24c00d835b06a2 0x2de2b686fc8127 0x162c1a8852d092d))) (q (q (w 0x102c35589350c9e 0x1dfc23383590e9a 0x1b240c8842d0126 0x24e00d835b0556) (w 0x175c3bb84cf1199 0x120a155c35b0816 0x17bc30f8325006a 0x293443c82f3059a)) (q (w 0x18e4324837f08b6 0xaec24b84750556 0x10b40c882a90e5a 0x285446642ab8412) (w 0x189431386490fde 0x24c00d82090556 0x238424487368557 0x1e040d887770542)))))) (q (q (q (q (q (w 0x139c44286e5099e 0x2052159c42d0ae6 0x152c2a3820f0196 0xe6c29d888b0792) (w 0x6c00f82df071a 0x149c06f8492856b 0xaca06fc01f08da 0x1dfc2b0840b06b6)) (q (w 0xace00d86ab0556 0x1bf410889430e29 0x6c00f825f0a4e 0x83c4a186fc85e3) (w 0xe3444585290e2a 0x7c178846d0e6e 0x37c22e42f18036 0x11d41788781086a))) (q (q (w 0x18fc3e4858b092e 0x7c2b082b30c82 0x24c00d82ab0efe 0xaae21681910d56) (w 0x37c3c0821b0ac5 0xe3410887370e2a 0x97c29285270dfa 0x119c26d877f003e)) (q (w 0x6c04982ab08ae 0x37c0f486c881bf 0x104439240df8036 0x6c06f835b01fe) (w 0x83c4a686fc8557 0x10ac44585290e2a 0x2aa159c01b003e 0x11b427a85270422)))) (q (q (q (w 0xacc1c7838d0e6e 0xd6c00f82ab0d92 0x37c3a680930036 0xaae08f863c8157) (w 0xe5a159c1b11152 0x2ac3bf84670412 0x1d3421586ab0996 0x16f41f740ab81be)) (q (w 0x1eec0b784e90dfa 0xbc610484d108ce 0x10dc39b846f006d 0x1dfc00f82b50a8e) (w 0x10ac35586e505e2 0x1e0421a839d0e9a 0x6c06f80930156 0xd4c3bb40938566))) (q (q (w 0x24e06f874d0126 0x6a055c317079d 0x2ac14a40df8ada 0x24c20e80df0dfa) (w 0x8f403740ab81a6 0x5bc33d86e50f02 0x644233841d03fe 0x1be049801b016e)) (q (w 0x18e432489210d55 0x1bc055837709ce 0x1be04984cd083a 0x2ae0ba85e10091) (w 0x2ac05bc0d304f5 0x24c03786c90f7e 0x119c20e806d0a1e 0x202c37e84f1127e))))) (q (q (q (q (w 0x6c03786c901fe 0x85405b406d8126 0x1e0433d890b0306 0x1fcc49f846700da) (w 0x202c37e89630c8e 0x107403786c901fe 0xf12036c01b0126 0x248c24a8395062e)) (q (w 0xca43a640ab88f6 0x1ddc13d83530986 0x153205bc39d0786 0x11d405b80610986) (w 0xc5c24f84950306 0x1b405587810432 0x1fcc2788467083a 0x258c327858b0c8e))) (q (q (w 0x1b2407f880b0dfa 0x1b6049801b00de 0x10e4042826700f9 0xd443a687771456) (w 0x1b2407f806d06b2 0x15aa036c01b00de 0x1b43bf806f8422 0x138419a406d8036)) (q (w 0xc1415b88430722 0x1494433892b06ce 0x137c1ef84c701fa 0x1a1a03ec01f0362) (w 0xe42a58547049a 0x1f4236846f0e6e 0x6c426f863d07be 0x28c4f886e50f02)))) (q (q (q (w 0x1b438a80930d92 0x83c37e81f5003e 0x1c4a01cc01b0ad6 0x104023817900fe) (w 0x1f646d81550276 0x1f416a82990eb9 0x18f408a880111fa 0x3fc2b5820f0362)) (q (w 0x1ddc1ce834280fb 0x1d34152835306b2 0x724081806b1002 0x172c3c085b7038e) (w 0x2b40d48217118a 0x1bf401c807d0dca 0x15ac0fa820f0d56 0x274c04984cd0036))) (q (q (w 0x269200dc06d0e2a 0x139c32087c90032 0x274c00d877f0073 0x1074266806d0e2a) (w 0x6e33e872d0126 0x71c37a81030ae1 0x172c2e785b70fde 0x1c8410b88cf0096)) (q (w 0x1bc40d483af0422 0x1b609489e10e12 0x17d44d180270fb5 0x1d62036c0ff00da) (w 0x21621c807d86ae 0xd541a7855b0f15 0x12c390827104ce 0x194c01387c90286)))))))) (q (q (q (q (q (q (q (w 0x3fc1ab89630eb2 0x24e3788085075e 0x52c37a811713c5 0x1c842fa83df029a) (w 0x24c384880b0d6e 0x21407f87450d2a 0x1b2049c8cf0de2 0x9c392406d810a)) (q (w 0x24c2fa83df0fb6 0x3fc042806d0f3e 0x6c4454406d8f02 0x133c467811d0f16) (w 0xd5c3c04085899a 0x28e10883ae8127 0x2ae03684630f31 0x2b603684230f31))) (q (q (w 0x153c03b83cd0621 0x2b404287b8816f 0x1e0435b8387122a 0x37e036879908d2) (w 0x1bc42b9809709d9 0x80c0ca81bd016e 0x3841d787210e12 0x21406f879f0146)) (q (w 0x1adc1a7878b015a 0x24c3ac80270f02 0xc5c24789a6812f 0x386042883c81bf) (w 0x1c84384831d0ae5 0x53a051c0a31012 0x1844384832d09e2 0x146439086471016)))) (q (q (q (w 0x28c3cf83870b36 0xa4c07585f501b2 0x3841f383e90522 0x1bc41e986b70156) (w 0x1d1434a84e50866 0x21403687990f02 0xaa404b83af03ea 0x1f43c08303015a)) (q (w 0x233c273406d8f02 0x216272850c80fb 0x1bca04bc4830931 0x19b2051c20f0422) (w 0x202435d86f30486 0x2b60d087048157 0x36634e820b0d3d 0x1812070c26f0e29))) (q (q (w 0x10fc393414d8486 0x12020a7c413070a 0xb4a0bac3e3022e 0x20bcc193030a) (w 0xfba0c2c0d10652 0x64e1ce81850992 0x132412481810ff9 0xfbc2a380610792)) (q (w 0x7c0a041a189ba 0x32c02641bd8062 0x8c3aa40cb81a2 0x142a124c13b0102) (w 0x1234300426f8362 0x22a411e82dd0516 0x1040d8866f01f2 0xa2e08e88a304de))))) (q (q (q (q (w 0xa2c09d802304dd 0xe9a0eec11d03ba 0x1fc0ea426f86ca 0x1d1c09d80230472) (w 0x45403b86288517 0x21431442958516 0x6c414a80830046 0xa2c08c8705022a)) (q (w 0x4541a6863c810b 0x9c2f480850516 0x46438281150106 0xd4419442958516) (w 0xa9c14285e90582 0x21408a81dd0672 0xa54039804d00fe 0x2141a9828b0232))) (q (q (w 0x206056808080ff 0x1cc0e888950099 0x1241338742810b 0x1fc04080030492) (w 0x46403f80848007 0x9c04140858006 0x8c09c8754815b 0xe001808100fe)) (q (w 0x20a03fc1af0935 0xe04280810006 0x4d4011823903a9 0x1ed43b240818006) (w 0x4d64bf8002810b 0x4e62f483530c51 0x9d2124c23b0e85 0x4643b24267837e)))) (q (q (q (w 0x4dc16181388233 0x1dc1538115050a 0x466001811903ba 0xb04194823904cd) (w 0xa14314834d0bd2 0x4641248049026a 0xc06981dd054e 0x4d41aa800301f2)) (q (w 0x46403b80848233 0x1dc0138138810b 0xc07c80850102 0x45407c813e8007) (w 0x18a40dc83128103 0x243bb40858046 0x4663c580030e2e 0x1143bb83570e9d))) (q (q (w 0xc4c0118080808b 0x8e0d886290232 0x180423a84d3126d 0x6c433784b5042a) (w 0x104c08c84df023a 0x1c5c02287850046 0xb0208ec00313aa 0xc4c4b0813b00c6)) (q (w 0x47419d80270c6a 0x8e08c8023008a 0x6c401181150c51 0x13c44bc83e68047) (w 0x4d620a83d308be 0x154a09bc2850045 0x127c15f82ef0776 0x1f24313833b04c2)))))) (q (q (q (q (q (w 0x183c30584fb0102 0x118c09a83e70f12 0x22bc10a828d032a 0x1bfc20b83d3054e) (w 0x21426f81b90fd2 0x4640118137022a 0x1e1408e80030e2e 0x7dc37f4023808a)) (q (w 0x1c5c0dc81150fd2 0x11601181190006 0x1bfc102871d0f11 0x137c011804503ee) (w 0x8e00187170232 0x2102022c0d10105 0x20601184e500ee 0x20a40408289118d))) (q (q (w 0x8e01184e500ee 0x1bf436484f7117d 0x3740e081f50012 0x8544f68289023e) (w 0x6c425b81d9048a 0xc4400e408180e6 0x1cc0d884b7007e 0xf4c0f089ba803b)) (q (w 0xae415e83f70f32 0xd3c3c588f9053a 0x47c06e87810842 0x7404186670512) (w 0x40c05a80810daa 0x12dc4f6831103b2 0x1cc01f81b10982 0xd14181401d82a6)))) (q (q (q (w 0x740e980b500e6 0x22a4181401d82a6 0x760a981b1003a 0x54c00e84ab0605) (w 0x76409288a2803b 0x743c0408183aa 0x55c0a0401d82a6 0x1bf44f88662810b)) (q (w 0x7d4004863d0d92 0x1cc0d880850382 0x1bf2042c245003a 0x2d60fa800913e2) (w 0x1f2432489df07f9 0x190431c846b0fe6 0x23dc27583970c6e 0x1aac05a820f0efe))) (q (q (w 0x1cb433e86c9085a 0x228c0e081f50012 0x132c04281d90102 0x1cc02381b1003a) (w 0x2dc0be87b6803b 0x6c427284ab1152 0x1343db804480e7 0xc0a022c1d102fa)) (q (w 0x146c1ab875900e6 0x258a039c781003a 0x21b441a408190a6 0x2d621c8142810b) (w 0x12c4323835d0a2d 0x24b2068c5c50b82 0x3440f2835f06c2 0xac0d4807e81a3))))) (q (q (q (q (w 0x23dc162402b805a 0x456206817480ff 0x9da08cc24703bd 0xeac1e7411d82c6) (w 0x8ec11c8063030a 0x147c13c827d047a 0x1edc2a7413581a6 0x4e600f8528826f)) (q (w 0x14d429b822f0731 0x54e0d683308287 0x55e26884210fc5 0x9c0568595027d) (w 0x21ac02c413f8872 0xb4a02cc6370b6e 0x16427341638b46 0x9c05a405989a2))) (q (q (w 0x1eec2328444816b 0x13c410b81a909a2 0x5f6510869282eb 0x1ebc086821d1431) (w 0x2332086c6110b6e 0x16bc34941ad8296 0x1684137854c83a3 0xe9a023c047047e)) (q (w 0x74e1b880af815e 0xe741f784d70985 0x101c0bb81ea83ab 0xd044d584c1097a) (w 0x7c38141dd8866 0x13f44fb41df8a02 0x8be04f86d483c3 0x8aa11cc19710fd)))) (q (q (q (w 0x6bc218422b89ee 0x8ee0fe84f7135e 0x5660ad81591101 0x20cc0adc4770c99) (w 0x53435a84f103fe 0xa44196414d8d62 0x9e2122c3d3051e 0x92610880d30ab2)) (q (w 0xc22133c4d70e95 0x4342e5426f8aca 0x56424b428b8316 0x196432e88130b16) (w 0x6a4113887282b3 0xa3e31b8572851b 0x1544183847513f9 0xd2c2d28215043e))) (q (q (w 0x170c4d2826508b6 0x18fc3e486490b16 0x119c10286410c72 0x6ac0bc4295832a) (w 0x34c2ab827a82f3 0x1cec1c786b48357 0x24843f086a8854f 0x64446c42b3885a)) (q (w 0x13bc0e2830c856b 0x716102845b0446 0x155c282839b04cd 0x99e00282868447) (w 0x112420385d307b9 0x68215bc3690866 0x82443241a1873a 0xaf612a87e68573))))))) (q (q (q (q (q (q (w 0x5d215fc0ff1031 0x108c418417583f6 0x118c39741fb832a 0xb0e088888e8583) (w 0x1b7429b81030129 0xa8431b85b70fe6 0x25611387e50ae6 0x5ec42480af0aa1)) (q (w 0x24c2057c1ed03d6 0xb5c2f942d388ae 0x18fc2b942ef864a 0x16dc14742f18aea) (w 0xc0e2a9801a85e7 0x1c14064832b008d 0x84400b827904ee 0xb4a00bc4fb0aaa))) (q (q (w 0x5f2023c63f0b16 0xa7c19185df0afe 0x18fc2c5842f093a 0xd4408484210ae6) (w 0x5410e82d70332 0xd4414f85df043e 0x1084179401586b2 0x19042d780148333)) (q (w 0x5621084d109ce 0x134400a85a70805 0xa3a00ac1090842 0x66400a87b10c22) (w 0x1bc38a40158842 0x666210828e80df 0xd1a10ec3511131 0x1bc2b5877f03ea)))) (q (q (q (w 0xa7c2ee83d90502 0x18e4324835906a2 0x100c0ab84a90ae6 0x108408481990c22) (w 0x1dec1aa801509a2 0xd540cc86110836 0x1be0ce8348802b 0x15ca0abc42105e1)) (q (w 0x1f642cc41998842 0x1bc24e82af02fa 0x18fc308858b0806 0x13440c881990c6e) (w 0x55c00a81090842 0x42421081571266 0x1be10b8860802b 0x55e38a85570035))) (q (q (w 0x66640385570e3d 0x34c0d58183131d 0x1ac32085af0842 0x85408484d10396) (w 0x6a431b85b7114a 0x6ae1a78716833b 0x15340ab839d033a 0x21ac00a84750332)) (q (w 0x16dc45282150dba 0x259c08481a90c6e 0x1bc124879e82af 0x85408486dd02ae) (w 0x6a431b85b7114a 0x55e1aa806f92ce 0x4242db86dd0f01 0x1dfa0abc63702ae))))) (q (q (q (q (w 0x66626884210402 0x16dc4528215002d 0x55c31b806f0352 0x6642db886b0e2a) (w 0x1bc1aa863700de 0x1344273806f1106 0x11ec00a40178842 0x1b6401186bc80df)) (q (w 0x4f4013833a82af 0x1854483413b8276 0xf2417a830e827b 0x10220cec0010333) (w 0xc3c00041cb8302 0x5240d182ec8403 0x75206bc20b01ae 0x10d41ce82a1130a))) (q (q (w 0x13741b741498aae 0x756220848a8347 0xea0a4c1490909 0xf1c15085c905f2) (w 0x14e43db8329072a 0x85411982ed046a 0x694096403b81a6 0x9e40c183c101da)) (q (w 0x82c01d827503ba 0x1fcc150843301a6 0xee32085af0c6e 0x27e4426820b0239) (w 0x66c40f40ed8462 0x7761498244834b 0xbfc0f0838d1059 0x8c37342358a52)))) (q (q (q (w 0x2f605e81c4848b 0x14ca0e2c2051179 0x183416742318462 0x32a140c45f1066) (w 0x18e4444428f8302 0xabe358872b1026 0x204c4cf80eb1011 0x53434e88890c72)) (q (w 0xabe35882af0d32 0xe32167c3550ab1 0xbfc169c73b06aa 0x2504167813903c2) (w 0xabe157801f04b2 0x1a7406c823704f1 0x964069846702de 0x10742ab82af0d6a))) (q (q (w 0x13c4233812a82df 0x3b408e869d03ea 0x137c11e89530496 0x1ad40b7869b0362) (w 0x1adc1aa8557055e 0x4764e1860481db 0x4ae15784670d69 0x21ec32c81591351)) (q (w 0x56620b84eb08f6 0x854056840f04e9 0x34c0e681590d32 0x54c050856682b3) (w 0x3440fc85c10fe6 0x6a432380f701e2 0x36443c808d044e 0x147c34d815903ea)))))) (q (q (q (q (q (w 0xd3c1ab86ad0d4a 0xf4c12c86a10cc2 0x4ac266841706aa 0xabc35a80ed09d6) (w 0x7d40ad8878811b 0x4ac04686b1023a 0x23615786b501da 0x7425580451151)) (q (w 0xa5200ec1b10046 0x1adc27484dd073a 0x1a8433080090a26 0x1a6c44486390c92) (w 0x1a7c2338339003a 0x23434f8205011a 0x34600486b6808b 0x1ab2022c045110d))) (q (q (w 0xd5402280ed869e 0x154c0c980ec808b 0x1ad40de80090d6e 0x4ae046869f008a) (w 0x221a0acc34f0045 0x4ae34d83550256 0xe3415381e108c1 0x83c1fd852705fe)) (q (w 0x21ac34e815b8d6a 0x18dc2db81bd0d32 0x1adc2a9812b1112 0x1ad4046869f0012) (w 0x26c1f8416f808a 0x13b40e483b3033e 0x16dc33082170352 0x222432087c90c6e)))) (q (q (q (w 0x62610781888327 0x107414581930d3a 0x11435a84cd02de 0xd54046869f0256) (w 0xdac227873a8257 0x7ac294852705fe 0x5be2a484b90c96 0x5bc0c9c3550aa5)) (q (w 0x1a7400a8475042a 0x222431b85b710d6 0x1adc0de812b03ea 0x1ad4046869f0442) (w 0xd54062416f808a 0x289c131853d0136 0x4c445289870b3a 0x66c0848421128a))) (q (q (w 0x16dc350866102de 0x19042d787c90c6e 0x23434f86991112 0x4c6394869e8137) (w 0x4642a98077015d 0x1adc26f83a3048e 0x6dc0fa81bd0012 0x11435a812b0262)) (q (w 0x26c34d808d0d3e 0x1140c486b48137 0x1a7c09587290136 0xe740764045811a) (w 0x2435b83650722 0x151c21b82d2811b 0x10d429482ff011a 0x1140de80090d6e))))) (q (q (q (q (w 0x23600486b70326 0xa9c22481a301d9 0x13ec2878355071a 0x15543fb85290aaa) (w 0x1cf4173409b89f6 0x2be1ad801f0592 0x78417f838d0e75 0x4d2076c01f0272)) (q (w 0x10cc04a41198ab2 0x46434d88930d5a 0xa9c1b483570d4a 0x143c0228529071a) (w 0x26c35b84f70996 0x53434c86b10846 0x4ae1aa855901da 0x1a6c44980950d59))) (q (q (w 0x12cc1ab86a50232 0x13dc265812b0976 0x1ac4211809b0d6e 0x1564076814d0d32) (w 0x23434f869d06aa 0x18144868532811b 0x222432087c91282 0x1a6204ac08d008a)) (q (w 0x1a6a04ac09502b2 0x19043e480950096 0x2344a0869d1112 0x2340c48698811b) (w 0xbfc1b3873a812b 0x83c28083fb03c2 0xd6c21a81050326 0x26e358808d008a)))) (q (q (q (w 0x224c3568485110d 0x70c02286b10136 0x1a7a04ac0950252 0xd542ac855301a2) (w 0xbfc2f3815a8137 0x83c04d83fb0a4e 0x26e04685010a1e 0x1c7204ac09507ca)) (q (w 0x234107809b1386 0x11404a869b1146 0x9c08a86c6811b 0xec34c4095881a) (w 0x50c3568475022a 0x1814118869b1126 0x13ac31b87f3008a 0x4434f84cb0d6a))) (q (q (w 0x204c17b85f9011a 0x1a8421188890c72 0x1ac41ab86a5018e 0xd54288811d06f6) (w 0x44275869f01b2 0x19244b1869d08ce 0x23435a88890c72 0x2641aa85568023)) (q (w 0x258c34e820b046e 0x10d404686b50c92 0x120c4fe403b808a 0x167c30f80c5006a) (w 0xd5416c82cd013a 0xd2c22d89a504ca 0x119c10281950b4a 0x26401d869e8133))))))))) (q (q (q (q (q (q (q (q (w 0x11435080110d6e 0x19043e4808d0d6a 0x18fc2c586390c92 0x10b400c40119112) (w 0x19043e48a4b031a 0x4600886aa8033 0x133420e81950071 0x1160da86768077)) (q (w 0x120c016861b0265 0x63c0b085af02ca 0x189c2d88641092e 0x27c12a84e706ae) (w 0x13440c880f5084e 0x118438481fd1312 0x115c22182d50022 0x7843cc806d0daa))) (q (q (w 0x442046c5210a4e 0x59449c80ef0086 0x18e42d788130f4e 0x10e23180f50c82) (w 0x178c313849700fe 0x10a4231819104aa 0xae4008407f81ea 0x1e7c16284290c72)) (q (w 0x1c2410587ce8133 0x2643cc801112de 0x1e7c16286390c92 0x120c149861a8133) (w 0x118c15e83ed00aa 0x41c214893901ea 0x162c096889b0266 0x18e431f85af1026)))) (q (q (q (w 0xaa4214807d0c82 0x3d43c080730de2 0x1e6403686d5031a 0x26e036822e80fb) (w 0x26410883550231 0x1f4390806d0daa 0x8241c3810e8133 0x3d42148469058a)) (q (w 0x11c204ec06d0daa 0x149c17f838d011a 0xc410885590a52 0x264378809d0f3e) (w 0x1e6403e87210022 0x26c03f403186aa 0xc43cc806d0daa 0xc404987588063))) (q (q (w 0xc410887ce8063 0x1fe3e7803080fb 0x13cc1f9857d02f9 0x4340088203138a) (w 0x19043e485af0336 0x10844dd81090c6e 0xd3c3ac878b090a 0x1b54018869506ae)) (q (w 0x1f439080730de2 0x2f2018c78100da 0x1f60e285c3031a 0xc43cf89670589) (w 0x82c384806d0daa 0x1a540a5407f80fe 0x1b436a82c50e8a 0xc43cf807f0e42))))) (q (q (q (q (w 0x1cc37840318022 0x1b403f87210062 0x116410f81e68063 0x173c326818b149a) (w 0x1ce28e80b680db 0x1b0a03fc0eb1185 0xbd41c983570446 0x13741ce80010792)) (q (w 0x8442ab834f0d96 0x24e1a786ca811b 0x11ec23a84130d06 0xbda04cc3570d86) (w 0x17e4367856901ee 0x1b2c1cc81490bf6 0xd5c3618099069e 0x182c33286bf08f6))) (q (q (w 0x28426c81c30c9a 0x5a41ca81af0996 0x794044808b0fe6 0x191c2e084f1044e) (w 0x2660d4838711da 0x1b0c1a7851f0d95 0xc404c86b906ae 0x7d4401808d0da6)) (q (w 0x84410586bb0022 0x1394039408d8d7a 0x232039c1b11292 0x1924253408d86aa) (w 0xe2c31786ce8133 0x7435c859b0296 0xd541ab839d0d86 0x26e36586650d7e)))) (q (q (q (w 0x1b4a04ec2470955 0x23400480310136 0xa94331409b869e 0x30c2f684e1003a) (w 0x1b2c2558077042a 0x27c02586b8813f 0x10da04fc6410f92 0x1ae44938573083a)) (q (w 0x68400e838d071e 0xe742a986c30a8e 0x1aec04f835506ae 0x96404d820f037a) (w 0xc41a786cb09ba 0x236008808d0012 0x1b2204dc6491269 0x24372408d811a))) (q (q (w 0xe3c416409f8db2 0xd5c2e640b7871a 0x3d43f540bd8e6e 0x3160a0871a8187) (w 0x9e2063c11701d1 0x5dc22a40d18416 0x3b63f788cc81b3 0x1e12077c38d08c1)) (q (w 0x40c15b8105869e 0x16dc23087030dba 0x4a403788f70c6e 0x11c4294838d0ef6) (w 0x41e2ac852705fe 0xc4086c1a30209 0xbfc2388449020e 0x41e3bd85590a4e)))))) (q (q (q (q (q (w 0xac11d80f302c1 0x18dc32085c10b6a 0x11e447b82270352 0x8b422b81911236) (w 0x77c40b822705c6 0x41c29084fd09fe 0x10b426886890e72 0x3ce1aa877a8057)) (q (w 0x1f62e7864d00f9 0x16a083c4d101d9 0x87c21682bb00da 0x189c45e825d0b86) (w 0x1a2439c81070b9e 0x16e3cb8205031a 0x1e5c02d80ed00f9 0x16e26886890e72))) (q (q (w 0x149a036c2030021 0x154c1fd82ff01de 0xc203ec20f0a02 0x3cc12c807d018a) (w 0x5ac381405b80b6 0x4202dc4d100b6 0x156444584e90056 0x1f602d871b0422)) (q (w 0x1f0401884490219 0x205c01584fd09ee 0xe3c1c680110ef6 0x1c6c2ac821100fa) (w 0x2524375402b80b6 0x133c26880310f0a 0x20442ff407d8996 0x3be1ce803081db)))) (q (q (q (w 0xa8a083c7dd0cbd 0x10cc08183e11002 0x172c2db815d0dba 0xb440ca809f04ba) (w 0x249423a841106b6 0x86c27b84cb0a6e 0x41c364814104b2 0x216c2e7409f8436)) (q (w 0x86c04f819b04ba 0x83c2b5409f83ee 0x41e3bf809f0dfa 0x43617282e907d9) (w 0x1dec304855f0035 0x1c437e4107820e 0x1dfc08386c9013e 0x9642ae801a80e3))) (q (q (w 0x1c6038850f0a5e 0x154c01ec03d0021 0x128c51a801b0efe 0x178c02188cd0942) (w 0x13c15e80f50b9e 0x1c4018867d04aa 0x1dec23181950846 0x1b941a880228087)) (q (w 0x1b2403880310606 0x304181409f8086 0x1c401884d103f6 0x4404f82030ef6) (w 0x134401186e4813f 0x1cb433e8039099e 0x27c060c77f032a 0x1dec21180430d92))))) (q (q (q (q (w 0x27e15581d68087 0x19f421581750dca 0x1bf425f84350e5a 0x150c021801f0efe) (w 0x1c401885070036 0xb4442586c8820f 0x1f242d788d10dca 0x1ef44e980eb0ca6)) (q (w 0xf7422b83f70206 0x1d3420584db052e 0x1bf41ad8435020e 0x1dfc28185050e6e) (w 0x6c29f8043003e 0x1c401882590a0e 0xc418180c0820f 0x1d342158a0100e2))) (q (q (w 0x1b9427087768183 0x6401c8573099e 0x19f400d85530efe 0x10ac03880310e5a) (w 0x1b24500874d0336 0xc0c018410f8182 0x274372411180e2 0x1cb433e80190ae6)) (q (w 0x1dfc08782a30856 0xc406086c90222 0x663a68a0100e2 0xb9c19e86630c79) (w 0x1b9408782a306b6 0x1cb400c86fd00b2 0x1b2433e81110efe 0x41c500842b0182)))) (q (q (q (w 0x1b2200cc74d0086 0x16626788cd0c46 0x1643bb82ab0879 0x16dc3f780db0dca) (w 0x19f44b186470c9a 0x1bf402180190e5a 0x1cdc199804480b3 0x10d415084890c7a)) (q (w 0x154c4e3809d8816 0xc402c877f0ac2 0x64083804300e2 0x11b42ec40598036) (w 0x91c1ee899102ee 0xdcc4ec81f10a8a 0x102c2b0820f013a 0xd6c21a81b3098e))) (q (q (w 0x10c0f48018813b 0x63421680388183 0x1cb433e80c10d92 0x6c02c809d0efe) (w 0xc402181070032 0x27a00cc4d100e2 0x6cc00c86e5048e 0x1c4018843500b2)) (q (w 0x19f4396803a8033 0x6c2a9877f0032 0xf201cc0710062 0xe2a01cc039032a) (w 0x6401c85cf0fde 0xe617d84728033 0xee02480c91475 0xf62ac84ff1115))))))) (q (q (q (q (q (q (w 0xc2021c5530061 0xce415140598736 0xbba038c0230cd6 0x127c05c809d8522) (w 0x6540fd841907ce 0x251a04fc3d308c6 0x255c3b040c188da 0x10e415f40c9832a)) (q (w 0x41e0fa896481b7 0x62087c0190e29 0x59c52741118012 0x38600c80e0823b) (w 0xf2095c20b0b8d 0x13f4060403d871a 0x4b62c8810e8183 0x14da05ac0ff0169))) (q (q (w 0x102c090413189d6 0x4e621382c08243 0xffa00ec3390039 0x3940734143899a) (w 0x17e02f833e81cb 0xad2073c1910565 0x7c11a4149883e 0x56e1068336829b)) (q (w 0x6ea0aec4d50455 0x124406f41618372 0x596216817c81bf 0xc20b3c5070061) (w 0x1374018416989be 0x5be281803082d7 0xc20bac5050061 0x1554018417d886a)))) (q (q (q (w 0x6362a080308313 0xc20c7c2470061 0x8dc0184193847a 0x68621d8030833f) (w 0xc20d1c3a50061 0x93401841af849e 0x6e611f8030836f 0xc20ddc2410061)) (q (w 0x10dc01841bd890e 0x77e2ab8030838b 0xc20f3c3a10061 0x152401841e98a9a) (w 0x7de2a5803083e3 0xc20fdc5470061 0x14bc24640318aa2 0x86e2978256841b))) (q (q (w 0xeb210fc52f04a5 0x72c0fb42218a5e 0x89c04041cb83f6 0x101c07782a28103) (w 0x88e1b481c503f6 0x72a115c18f03e1 0x255410f41cb80b2 0xb9a10fc1d713da)) (q (w 0x6e4026422d86b6 0x5437741b98376 0x5a4115422f8da6 0x3bc0b581fa8457) (w 0x3bc0b583408463 0x6dc0f8423584ce 0x16c38d41b782d2 0x81412d405b8dd6))))) (q (q (q (q (w 0x5d40b78234846f 0x80c3d2423d897a 0x90608b8632847f 0x200421686d3083a) (w 0x10b436984230f2e 0x1b4a123c42b0eae 0x1d5c3cb88010482 0xfc04842418da6)) (q (w 0xb7c226821503e6 0x11cc12e8213034e 0x38c43380db03ea 0x18cc01481b51386) (w 0x5c40c1871f0872 0x2cc05640e3816a 0x9c416f839306aa 0x36c1fa89c308e6))) (q (q (w 0x12438289b1024e 0x2d407f880102e2 0x1e22059c0030872 0x77c13d40db86a6) (w 0x36420341278326 0x3660be81c502de 0x1c1a0d3c44908e1 0x3bc0fb424b8f56)) (q (w 0x1bbc0ff86d6849b 0x93e1aa877e83ff 0x2002129ca570efd 0x19043e4825301c6) (w 0x38e12c824709ce 0x45c1ab868b0ead 0x62c0718797013e 0x18fc3e488130b16)))) (q (q (q (w 0x139c05f86410c72 0x1bbc12381951062 0x18cc348824f02b2 0x444da806d0efe) (w 0x134401186ee81c7 0x280c1e34257899e 0x194019829b0602 0x4ec089804d0652)) (q (w 0x45403a80b30092 0xce0698027015a 0x26d43bf863304a6 0x19e412b80e30e3e) (w 0x7c2026c77f06aa 0xf22032c19302d2 0x3e42ff407586ee 0x38e1a780188167))) (q (q (w 0x1fbc4dd811f0bfd 0x1b3c10a85f70b9e 0x1e1401184ab1152 0x1e12071c1b101c6) (w 0x15cc081806b029e 0x1fbc0e381c9069e 0x8fc2e585cf0b6e 0x1bac26882170352)) (q (w 0x38e00c801101c6 0xd8a089c0b31011 0x44c367805b031e 0x96406280e30e06) (w 0x63c255810481c7 0x6412c80c500b6 0x1b3c0ac801880b7 0x2543a940c580b6)))))) (q (q (q (q (q (w 0x1b3c0a583570716 0x1bac1a7878500b6 0x640718797018a 0x16e34487390022) (w 0x2a40e4808902f1 0x6a41a7886909da 0x13c410184d1042e 0x12ac02986ce8153)) (q (w 0x2a437587850046 0x16dc2e086530f92 0xe1c10187cd0c8e 0x38c3cb805b0e06) (w 0xd3c34480110032 0x3544ce40198032 0x16e23385b880a7 0x7a40f8816b03a5))) (q (q (w 0x5ec0be40a982ce 0x59c0f481eb03ee 0x1c6c0598032818b 0x1e142ff850f0032) (w 0x2334367877b069e 0x1c6c03e83570ea6 0x1dea03ec77b0032 0x1f204cc0110132)) (q (w 0x1dec1aa80990c72 0x7d410587cc80fb 0x22a4082877a8133 0x6c4164810101ba) (w 0x1f43cb80190e36 0x56c33f40b38252 0x42071c50107f6 0x38c381802b03fa)))) (q (q (q (w 0x1c6c07985590492 0x1bac03e87970032 0x844076402b8166 0x6438d807d0f2e) (w 0x7da00cc02b0d9e 0x11242eb402b8372 0x684065407d8896 0x19e0c780668167)) (q (w 0x88a076c1670455 0x1e22079c17d02de 0x1d841a786ef003a 0xc5c23a8576820b) (w 0x44e07780010462 0x7da08ac1bd036d 0x3bc11883c9051e 0x12920a5c0430a42))) (q (q (w 0x441c3801910e2 0x15c04b414f821e 0x15ec30c8021006a 0x1b640d781368043) (w 0x32c06188590e1e 0x7dc05b8181038a 0x5ac07782310296 0x3d4290834f0e2e)) (q (w 0x43c02184630322 0xd600c814f0e3e 0x1ecc1f3816d0139 0x1f242d7860b1492) (w 0x128c329864d0ee2 0x1e8405f80b90942 0x117c0d2825b0a32 0xe1c21483570336))))) (q (q (q (q (w 0xd40088057840e 0x1e2204bc019021e 0x8540f8834f0a42 0x11d42e7817d0b1a) (w 0x118c15e82550bc6 0x27600c842901ea 0x12ac0fb81670495 0x1d5a05bc16b042a)) (q (w 0xd5c2e787ef020a 0x3bc0cd80b704ba 0x17442c58112816f 0x8540c0825d0196) (w 0x2dc29081fb03ee 0x2740b580ef0406 0x4404b80190336 0x19e204bc10f006a))) (q (q (w 0x12f4018409d80ae 0xa842c68341042a 0x178c23a85cf14ae 0x3d423182bd04aa) (w 0x15c04e816b01de 0x4404b8043084e 0xd600c810f006a 0x1b0c365801d0d71)) (q (w 0x8dc1ab84cf09a2 0x4408783870846 0x6423480350d7a 0x11241188092803b) (w 0x23429382ff08e2 0x1b4c0218521021e 0x55a00ec035003a 0x3201ac4cf09a2)))) (q (q (q (w 0x6400883570412 0x7409480350e16 0x94405880ac801b 0x8c40fb81810ffa) (w 0x6ac02bc16b01de 0xd5c3878a29041e 0x74006871f0a42 0x129c008400d821e)) (q (w 0x1c7c11486390c92 0x4a401a80190086 0x5640064035803a 0x36087801d006a) (w 0x6043fe87c50401 0x52c11881f7071e 0x10c290816b01de 0x1e60d78078806b))) (q (q (w 0xe1c10388e906f9 0x7400c81590022 0x1e8a049c679001a 0x1004130896d0172) (w 0x37c018829d042a 0xf9c423829108ea 0x18443e4860b0b16 0x191c329864d0c9e)) (q (w 0x65420a89210f42 0x641e9820508d2 0x166c0084097870e 0x27636f86730e46) (w 0x25c25f81670cad 0x1d842c78095099a 0xe1c490864d0fde 0x8c04e80270022)))))))) (q (q (q (q (q (q (w 0x24c0b580ef0672 0x640068357003a 0x62c279809e812f 0x162c008806d012a) (w 0x18e431f87c91026 0x1d5c21187610c82 0x95c34886ef06ae 0x24c19c8023012e)) (q (w 0x43c006801d0032 0xd602b803480db 0x12c1a7893d0dfd 0x15e3b086410f92) (w 0x43c02b834f0489 0x740368019001a 0x324511803480af 0x7dc10a80110406))) (q (q (w 0xce40b580ef0046 0x1b4290804300ae 0x36006801d0032 0x7c200ec19f01a1) (w 0xd60be816f038a 0x77c00d83870949 0x4400c800d01ea 0x20c077807a80af)) (q (w 0x6e4031805d0002 0x23413c827d0376 0x340ef805701a6 0x1644a740578386) (w 0x77c10c83c9064e 0x3bc3c4405d81a6 0x77c52b834f030a 0x6e43bf8057001a)))) (q (q (q (w 0x29a031c057001a 0x1e242e4839301de 0x1dfc52b834f00ba 0x644c4803501a6) (w 0x77c03180570da6 0x10c40fc4035801a 0xf541eb802d005e 0x6441408a11095e)) (q (w 0x265c33486db0022 0x67c0c981ff0dae 0x11a401a800d042a 0x6a017c01901ea) (w 0x15e0ef86e7069e 0x1594295808900d1 0xd3c3e5800f0042 0xa0c1ea83d7005a))) (q (q (w 0x4bc32684af095a 0x16cc4e6801b00d6 0x76408188330502 0x3b40d8832109d2) (w 0x3bc02b816900ca 0x189424b847503d2 0x77c0c882b90b52 0x82407a842908d2)) (q (w 0xd400c802f0022 0x23413c4021801a 0x34c01086b90326 0x8601a800d03be) (w 0xbe3c4834f0efd 0x8437781930956 0x58a010c00d006a 0x7940a3811d010e))))) (q (q (q (q (w 0x156c0cc403583c6 0x15e069889502be 0x9e413b80cd0655 0x18e06a8a0680bb) (w 0x6e4010819301de 0x8f40fd4065801a 0x193c2c5849508ea 0x41bb83170a32)) (q (w 0x18c0b58061019e 0x64c01081df0846 0x19400681b901aa 0x44104801908d2) (w 0x192403a80988003 0x7a423a86a90c4a 0x9e40c1804903ce 0x8400681df04f6))) (q (q (w 0x34c00c84230002 0x5ac1264001801a 0x18e03181b880c3 0x94a032c3570efd) (w 0x6e403180ef030a 0x34010800103be 0x79c02b802e80c7 0x77c069827b0092)) (q (w 0x34010800100c6 0x600680210006 0x69a010c4230031 0x14a202bc52705fe) (w 0x9e402e81e9077e 0xcfa02ec52103be 0x35413e80570462 0x77c02e81930372)))) (q (q (q (w 0x8440008521001a 0x43a000c001001a 0x176000800d86aa 0x14a2027c355009d) (w 0x18e17f85270bce 0x4ea034c103039d 0x68c0a180490206 0xf4c0f881f708ea)) (q (w 0x1b60b5805d0032 0xe5416b80bb0779 0xa7c01880df0bbe 0x50c2008475053a) (w 0x133420a82a907a6 0x1241398a3a8063 0x1b401881030276 0x17401380010032))) (q (q (w 0x844031403182d6 0x17400081890a42 0x193449a877e80c7 0xd5423188810c16) (w 0x6a4035806880db 0x9ac37e80830276 0x1b9410a819f04da 0x4ea034c05d0006)) (q (w 0xd04138829d115a 0x12fc25e818d0382 0x1ebc11c80690062 0x1844305858b0c06) (w 0x193432786510b6e 0xe0c49a816b0c8e 0x4b433e86e50eee 0x118c01383d30036)))))) (q (q (w 0xc1aa84cd082a 0x44031806d01d6 0x41a8801900ba 0xc451280008063) (w 0xc407a85e28063 0x1d32018c01908c6 0xd64000803106aa 0xc37240318002)) (q (w 0xed415d405d8d92 0x3d412a84a50c4e 0xd40e740698852 0x2543bb40358352) (w 0x41a883551402 0xc60008a250062 0x1a40008063049d 0x600080190062))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1867902),(1,12953510057),(2,128657491853475),(3,4612217502563958489148),(4,8523522113),(6,1572961),(8,28),(10,60480052191273),(11,56628808704041),(12,1867876),(13,2097236),(14,1153027620029595774),(15,16980599013),(16,1867881),(17,12282306646),(20,1876195),(21,77380476935380689034018942),(23,16913186940),(25,5111699595092757300398989782024277),(26,234991013185143973934279498391940976430590197139374086),(27,9445872513899808006240),(28,138554371817669),(29,968380034636390536),(30,139102919336032),(33,141304223744096),(34,1126035162142490787),(35,1697987359029395497),(36,106114751733918),(37,175926223003703),(38,16912818300),(39,454916892369690630),(41,9445602263832808530016),(42,1657384043479703561),(43,9445872513900009521340),(44,122610244370528),(45,69827377823773),(46,106108509667368),(47,117659959435409),(48,9445858983856384753760),(50,16912449609),(51,842273746773327974),(55,69825901027369),(56,1031434278112927846),(57,968384433756758134),(60,968374537145278590),(62,8744815164408538407014),(63,1603372184033337442),(64,572025879065485367),(66,4686036001307274739750),(70,12684951592),(74,118210990252134),(77,229256563793949),(80,945881095376874730880709836831),(81,139100905013306),(84,77380033961302096868261985),(85,1139500869973655592),(86,110512261300374),(87,1139536612759625830),(89,1076448830084137056),(90,125907571703977),(94,128657491853512),(96,1139541563380900010),(98,77379443665492290066333822),(99,68310876614821645363994726),(101,11678261344),(103,1153043564156158048),(105,12953329760),(107,140750441898153),(108,584378731273421983326170759270),(109,138552827412553),(112,12684263482),(113,1153060605781336251),(114,9224480042224239042723),(115,563010432735191069),(119,122609975935072),(121,77379923325862104066211936),(125,1031424931324297318),(131,103912372674661),(134,13134550210373220933668),(135,1572948),(136,1040449),(138,9445858994851031670910),(139,92919941062758),(140,9334957830937624633440),(141,96218610196582),(143,100616522457190),(144,8449577170192059646048),(145,819752450236145826),(146,783718705347731559),(147,7121267467951457419360),(149,125907034923177),(150,11342413908),(152,14093884498194169970750),(154,9445638295379881943136),(155,7933005275837200859294),(156,202316918161449),(157,8412508024065846706279),(158,4685936921013343707174),(159,6288114014424768709399889293271090),(160,15301861441),(164,572025879065493545),(166,77380587539267444615675968),(168,1603350193599184932),(169,124826092412243085223190547),(171,864738411750539304),(174,8782842961082180524517151495118903),(176,7748489605218716289179136627228774),(178,89470250856639041773027344),(179,16845856894),(180,16577388670),(181,16577650814),(186,16846119038),(187,100067035119783),(190,16576921702),(194,1153043563887599712),(195,1657394488840855599),(196,141304224292990),(201,106115691372670),(206,9445732874818468053088),(207,106115691405438),(208,131403384602726),(213,117660629770304),(214,309520675568286682230196248582),(220,106115691053182),(226,131407411134566),(229,633900867054692662054654632032),(230,69825901404201),(232,1950085029682266120),(234,71939498883188589514219622),(237,905316444841205862),(238,59485062437019941692223391714836234246),(239,141300197212256),(240,1153060608600219836),(243,122606217838688),(247,609136625364764877852272533606),(252,37782916638933249178353690),(253,9445859000902036996222),(262,131407344418943),(269,7047494005754975993983),(270,1753185),(271,40878345170381785257816047982138908799),(272,141304156643425),(274,35738087776297),(278,1126025815018365030),(279,9297978760649094578279),(280,9445858996502446194784),(282,70730204196261326381629536),(285,427415756497255400472092983257965246070788),(288,9297717515585212448808),(289,139101174309027),(291,16912449641),(292,139101174480992),(298,28253659177),(301,4612217502564025598012),(303,1153060608667328699),(307,128657491853511),(311,2576029446791558767948389159059460),(319,1603340847951945795),(322,1613986),(323,1630370),(324,1728674),(326,11585127268431583174698),(332,13691846853),(336,118210990497894),(338,13423403111),(348,15385147564608570335261),(353,221520354177198895020525615021308211457289020239904772),(355,11879645343),(356,139101174423716),(357,109962437926952),(365,1794210),(366,1925282),(368,9224480051020600803506),(382,1062975417483559014),(383,1153060609606656188),(386,128106527785063),(391,114912656949392),(394,77378373745318368484974736),(396,519972560543174244632928595670747008188422),(400,135252682399910),(402,12396644407632368042000),(410,14631485651),(429,15369789542),(436,15772442726),(441,14363025563),(444,38387896264763852810911806),(452,9076870068534930620518),(453,3080295),(454,139103053766752),(456,121510666272865),(468,206714964467753),(475,1031432078150107238),(476,572025879132938300),(484,1153043565162791008),(485,9445732885816805687392),(493,9076843043636752203878),(494,9076870068534930358374),(497,15235047526),(505,14610114065644726231046),(509,140754468700347),(514,128106460668006),(515,9076870065234516426854),(517,128108474212454),(518,128106594902118),(520,128108473950310),(530,13134644785966536532036),(537,16577650790),(576,8560307181928007909478),(581,1071984266945257574),(585,1062975419631042662),(597,14429962423),(620,1720444884026351671),(633,1441187618913230865),(645,869295345343004774),(655,968384433756758112),(664,69218936178212807294337126),(684,141304224292960),(693,15369470036),(696,125905424138342),(697,25233784887),(702,3252489),(704,15385134061506068627506),(706,3481959),(707,819750800968704165),(708,139101174308948),(709,3481969),(710,1441187619047546909),(713,12617810083),(715,1076460377775333538),(721,3252519),(726,1612358492500041798),(727,3547433),(731,3383607),(736,3383611),(747,8781695138458540515430),(756,13423099976),(757,9445602264933595422816),(758,11275616296),(766,94019519832167),(772,572012684456394793),(773,3449189),(776,3383655),(779,9076870066881837711462),(782,14362271847),(788,14362624086),(789,12886229056),(792,12215140406),(793,16912760956),(798,1327188),(804,3416445),(817,100616253915238),(822,12483575866),(826,999917328870736022),(828,138552827412565),(867,127556839030920),(872,137455463710882),(886,14161354917),(893,1053962173935091798),(914,1044961022799577252),(926,15369658533),(927,1053962173263855674),(992,1153060609606910145),(995,37783433323418694569132080),(996,3547457),(1002,6913040420),(1015,3449209),(1017,3383679),(1028,16980074660),(1029,12953542820),(1030,138550947848221),(1031,16912900220),(1033,3416421),(1046,1053962173263904832),(1049,1711436586065633340),(1051,138551887888481),(1066,38388006945223344514359351),(1070,138001259675772),(1085,1720444884832018494),(1090,25233973352),(1093,1153060609606779073),(1098,1153027620230996113),(1100,14362091606),(1105,16577388646),(1108,118209782366374),(1114,869298092913451057),(1116,16040419490),(1120,4612235516962534817847),(1126,25233899561),(1130,15369281576),(1137,1108007019066613958),(1140,14362787959),(1142,1711437685778513980),(1146,109964048375872),(1156,12617965732),(1157,1720444883556614203),(1159,1053962173263822902),(1163,117659019255848),(1165,314473646569911892749278756912),(1166,38387379737915387816665136),(1168,208915598639133),(1171,1053962173263708200),(1172,4686036001307274739760),(1178,208915598680093),(1210,4612235514761900949545),(1213,37783433336941040001056809),(1216,38388006954238243303292976),(1229,9335119980317432561722),(1232,109963377385526),(1242,138549807849596),(1249,15369470115),(1250,1441187617638187037),(1252,195724143550565),(1254,4612235514213554421796),(1256,1720444883556589623),(1260,139100973129882),(1261,38388006954236044078710832),(1271,12214607926),(1280,13422567508),(1283,963870387158122641),(1288,37783433323407697774977036),(1291,13134644787616005259300),(1298,11275083816),(1300,105565734117440),(1301,12617850964),(1304,69827377463337),(1315,1333122667527872519),(1321,29017208385604196312883204),(1323,138551887888469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2482633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x5f41b481c507b9 0x18e223823a8063 0x1a62f480950c51 0x89c146806309b1) (w 0x5c38340638352 0x1b61058211011a 0xee2031c1fd00c5 0x1d60008019040a)) (q (w 0x83203dc11f0641 0x175c03e848102fe 0x16042c281dc80fb 0xde432c865d0216) (w 0x1354231890b027a 0xf4c0d4800109ee 0x86a041c019082a 0x92413e82c702e6))) (q (q (w 0x21e2ac821101a6 0x15c0c084fd0419 0x65c13740578002 0x21ec0a980f101ee) (w 0x1fcc1e989cd1252 0x13ac00c88330c8e 0x20a044c00109aa 0x4113813d0026)) (q (w 0x38c12440838032 0x62043c559010e 0x60c09d40938faa 0x4f448d80978206) (w 0x6423184f7044e 0x423d80210996 0x13e02780188133 0x294a04ec34f02ad)))) (q (q (q (w 0xfb408680550016 0x16bc40981390266 0x95432086390c4e 0x3d401084630752) (w 0x2aa005c1910032 0x25404980eb0132 0x50412185e90c52 0x2894006800106a2)) (q (w 0x1c1c075809880ab 0x88404a80d70126 0x1d5c00083510f12 0x15600680550da6) (w 0x24e12180030c61 0x1b0c35c8073122d 0x4265800d0126 0xc377409380aa))) (q (q (w 0x24c38f86d30133 0x156000814100aa 0x1904007801303a1 0x64400c83a9009e) (w 0x22a444c400f93de 0x6c4164810101ba 0x3e1a88129001e 0x4e11083550035)) (q (w 0x402a800d001e 0x20c04a81aa801f 0x28a4051870f0e16 0x40a0871f0d7a) (w 0x274087404f821e 0x13e02780010282 0x34c18a80ad0bd1 0x8442ac80530486))))) (q (q (q (q (w 0x20e027800f00ab 0x3c0e18001010e 0xcc33c4093809e 0x13c0078633136a) (w 0x1dfc04987570da6 0x20c04c40338126 0x1ae2041c033009e 0x1b0c369808d0232)) (q (w 0x3c02780330106 0x22a408f862a8067 0x1b64027c1ab0362 0x6401981cd0016) (w 0x43c0008141001e 0x15c0ea81008107 0x9240438909026a 0x15e00082110ab2))) (q (q (w 0x2c3778073005d 0x3c26580570eae 0x401981cd0252 0xd64005c0830032) (w 0xbe1ab810e801f 0x401081870031 0xbe017800a8067 0x84400583571455)) (q (w 0x15c48e86ba8107 0x85407181830106 0x8442ac824904fa 0x4010801908c6) (w 0x194017800f01a6 0xd64304400f8016 0x64005800f06ae 0x1d435e400b8002)))) (q (q (q (w 0x28a2007c00b0042 0x2c00c8141020e 0x4a007c00f0002 0x272404b402f8a1e) (w 0x193430580851252 0x400584eb1066 0x3e40ed40578032 0x82402b840d0d8e)) (q (w 0x15e0058011004e 0x514146880b0ded 0x3e408b83e301d2 0xd3c2e08069036a) (w 0x6441980890c8e 0x19cc000800b09d6 0xc02b86df0e46 0x1d6104801080d3))) (q (q (w 0x2c02b874d00d2 0x22d40984057801e 0x1fcc01084cb13b6 0x2c27588330c8e) (w 0x9d2034c0190002 0x37409185870466 0xa4403186bb080e 0x1fc0a883d10526)) (q (w 0x4010801901d6 0x199435f800f0016 0x17b2031c6b9011a 0x1a423a80630b26) (w 0x22421982a10022 0x182c365851f0d72 0x19341a785c10fe6 0x13ac00c88330c8e)))))) (q (q (q (q (q (w 0x3c06980010016 0x1d404686650d7e 0xbc02b86c30d92 0xd202bc00b0002) (w 0xc6403587c7032e 0x7e405086750116 0x215411381a9072a 0x16dc02b82a90996)) (q (w 0x9fc32387f30b82 0x118c010864d0c16 0x20cc327858b0066 0x64000800b09d6) (w 0x16b415684248067 0x2c000801907a6 0x193430586470c22 0x1bb40638288806b))) (q (q (w 0xcc0a284c1098a 0x20cc32385c1051a 0x64000800b09d6 0xcc0708a2a8067) (w 0x19f42758833006a 0x64005801100ba 0xd5c1a987770002 0x44104800f00ae)) (q (w 0xd5c364400f8016 0xb0a007c057001e 0xc942f8857d0b46 0x14401683d708fe) (w 0x25ec4c085a905d6 0xae44608a1112ea 0x13ac01084630412 0x7340c880f50016)))) (q (q (q (w 0xb600c8001001e 0x1934158860b142d 0x824016883312ea 0x3c07a84eb0022) (w 0x64010800b005e 0x198c2f440018002 0x3e18783ca8017 0x18e200cc3e50001)) (q (w 0x119c12d40218136 0xbe21c8000805b 0x2019c0ff0001 0xfd4000403587f2) (w 0x15e237800080a3 0x2031c0fd0001 0x11b4000406987ee 0x1d64cd800080d7))) (q (q (w 0x203fc9c30001 0x235400040838e4a 0x22639e8000810b 0x2045c3b70001) (w 0x102c00040938a62 0x25e2498000812b 0x204cc35b0001 0x185c000409b85fa)) (q (w 0x27e2088000813b 0x2050c5710001 0x97c00040a781f6 0x2b609080008157) (w 0x2058c56b0001 0x784000401f803e 0x2d605a8000816f 0x205cc13f0001))))) (q (q (q (q (w 0x114000407180e2 0x2ee0a68000808b 0x2057c0af0001 0x30400040bf8256) (w 0x30e11680008183 0x200cc0190481 0x10b416540018052 0x32612388848053)) (q (w 0x33602b806b05c1 0x2641ed85970711 0x3cc04a803081a3 0x27608d809c81ab) (w 0x35e04c806b01b1 0x25a066c01f0199 0x26404a82a103de 0x25403e40d98866))) (q (q (w 0xcc04d407d8132 0x23403f85ec8137 0x45c142806881bb 0x37e04c80a10066) (w 0x22a070c1110e3d 0x38e1218033050a 0x3ae10883550161 0x272009c00d0026)) (q (w 0x37a04ec17d0342 0xd5450040df813e 0x1b2401088cc81db 0x27bc1aa84d10efe) (w 0xb6a078c0df0022 0xbfc1c88367008a 0x7c0c482111116 0x34009817d01e2)))) (q (q (q (w 0x71401c80688027 0x24c2eb80d900c6 0x1b7a01cc0950132 0x45c16e40d986ae) (w 0x1a417d84730142 0x26c0198099013e 0x4a41ab801880d3 0x1f404b40198efe)) (q (w 0x1c3c0498716812f 0x1b22049c357069e 0x233406e409f9462 0x23b432687ef0996) (w 0x44104809f070e 0x18c04b406980d2 0xd3c049870f0e2e 0x574319409386ae))) (q (q (w 0x444058707101a 0x25c0318632812f 0x18ca04bc099101e 0x25c320409f80fe) (w 0x1a407086ef0192 0xe41a786e680d3 0x248432687ef0ae6 0x15cc06c842d070e)) (q (w 0xe1c490864d0fde 0x6c06e842d0022 0x1a040d6409783be 0x1c5c36586e70e62) (w 0x134406c40a191d2 0x28401c802904b6 0xe1c2338209069e 0x37c04b810f0022))))))) (q (q (q (q (q (q (w 0x19e2014c01300d2 0x295c00c877f0072 0x6603480290efe 0xa600f8057006d) (w 0x5f406880950179 0x2dc1338005010e 0x844071803d0052 0x1f40d540058ab2)) (q (w 0x1408780090136 0x2447a80190026 0x640098005021e 0xfec1c680cc806f) (w 0x6d406340398366 0x55414280330132 0x5f4021809d0072 0x26c045806b006e))) (q (q (w 0xde00980190066 0x1408780090125 0x260098019006e 0x11a01cc0390155) (w 0x14940fd84e708ea 0x10c00f838d00b2 0x302023c42d09a2 0xc60e2803102ee)) (q (w 0x1b6435e80471059 0x7ea023c0430052 0xe3402c83c90166 0x15e021817d003e) (w 0x35c06a84050061 0x89439f40318086 0x11c02b8927121e 0x10c01480390062)))) (q (q (q (w 0x1401b800902fa 0xaa002c0130032 0x77c0ba8059030a 0x1c401380a68013) (w 0x18f4134807a8027 0x66451801b0162 0x191c3f981610d8d 0x9400c83870a2a)) (q (w 0x6c428588a3012a 0x2a012c20909d6 0xd5c1a7874f00ee 0x132c00c80250017) (w 0x3a42298154804b 0x18cc031811f0916 0x142c0208099012a 0x295c04f820b0362))) (q (q (w 0xd3c314402b8032 0x64c2558321023e 0x228c00c802b004a 0x444027810e8033) (w 0x2140e040258032 0xa1c1c4402b811a 0x25407384750916 0x4c01588a30132)) (q (w 0x6408783870362 0x2e00c810f0016 0x47c03f80670425 0x64012800b0c66) (w 0x32005c0050022 0x36002800b015e 0x2024009c11f043d 0xcd404486d100ae))))) (q (q (q (q (w 0x228c04c800d015a 0x7c06181b1015e 0x70200cc0050016 0x4c31540258112) (w 0x2240d888a30132 0x6fc01240138222 0xae0d8801f0186 0xac01a80570199)) (q (w 0x4c02180290532 0x640068025041e 0x7c05781b10186 0x1445180990016) (w 0x2a2005c9d1000b 0x67c0f581ed1172 0x360d9820b02ce 0x4e013803b0169))) (q (q (w 0x374210802109cd 0x1400884cd0026 0x1cc03686ee8033 0x64266809f0026) (w 0x52200cc21d000a 0x107402d40218412 0xe4a012c011000a 0x5ac1e480cf0012)) (q (w 0x640ef80d301de 0xe1c10480068013 0x119c00881df0036 0x2430e80050032) (w 0x19e2003c005004a 0x4e003877f0026 0x4c117851f0cf1 0x64003877f08f6)))) (q (q (q (w 0x2433c4013800a 0x1e00380130efe 0x17c0dc400981d6 0x1fc1448087046a) (w 0x15409a80b704fa 0xa4108803d0492 0xaa4004855901a6 0x79c0ce4007800e)) (q (w 0x1c44a827b0092 0x1d5a004c0d303be 0x238c1c9401381b6 0x3bc0b583c9019e) (w 0x1bdc1ab86fc8033 0x37405f80070102 0xd5c02e4027800a 0x9e00380270dbe))) (q (q (w 0x9c03780210d35 0x1c41b4021800a 0x9c1aa8588804f 0x1c52b402781ba) (w 0xac1ab80548057 0x8406e8027025a 0x84403f8630804f 0x4a400a822f0057)) (q (w 0x1423d8021004e 0x17ac02981b88043 0x1c076402783be 0x2450381b88063) (w 0x9c10880d30032 0x77c06e8007054a 0x2601880050042 0x18e432489350021)))))) (q (q (q (q (q (w 0x1400484210ae6 0x27a013c0071342 0x24013812900da 0x5c03a4037800a) (w 0x1f0403f82db001a 0xdc00f81890422 0x3600280090042 0x34015c02b0ddd)) (q (w 0x5c336400d804e 0x77c069801d00fe 0xe1c016401d800a 0x133400e81f50022) (w 0x140ef801b0842 0x2400d800701b2 0x76010800d03be 0x1c15280190025))) (q (q (w 0x340ef801d01a6 0x1bea009c0050042 0x8c403f85e906a6 0x84405b82ff007a) (w 0x5423a8013003e 0x340ef8009000e 0x7401580050042 0x1416f81ca8013)) (q (w 0x84403f85e8801b 0x20a009c0070eae 0x5c41828001024a 0x64c0b4812703ae) (w 0x1c00180d3004a 0x1401880090362 0xc42ac80648007 0x4a003c0030026)))) (q (q (q (w 0x1c00d800306ae 0xd54003c10f0007 0x4e1a780068013 0x1b6200ac0030e3d) (w 0xc35e40198006 0x7618280048037 0x12010c387000d 0x4240024025883a)) (q (w 0xae0018716804f 0x12003c357000d 0x11f4002402d899a 0xde48580048063) (w 0x1201cc0031059 0xc514403b8bfa 0x1061c58004807b 0x12023c0030c55))) (q (q (w 0x5c002404980de 0x13e00180ba802f 0x12001c0030425 0x844904005845e) (w 0x18e432480110043 0x13200ac0150082 0x10431c86490042 0x192400880210da6)) (q (w 0x592026c0410c72 0x9c1f9857d000e 0x4a400286ef0062 0x65401285af148e) (w 0x1924010820309e6 0x19043e489c50c72 0x54008804d0082 0xec1b981f2800b))))) (q (q (q (q (w 0x12ac0eb8001098e 0x6cc42e800502d2 0x192401081290222 0x442c682150c72) (w 0x10432087c9009a 0xc04f4005802a 0x19240088021000a 0x6a001c0410c72)) (q (w 0x4c3734005807a 0xfc05c800e800f 0x12dc1ba808f014a 0x1ac01c800d00b2) (w 0x83c00f802d0a4a 0x16dc0d4801b0066 0x1fcc00580430052 0x1405180410c6e))) (q (q (w 0x3e00180090032 0x14401a802f0531 0xa4000800f0a46 0x18dc3f9800b0086) (w 0xc00280a30082 0x2400c801b0066 0x140098022800b 0x5c05140058036)) (q (w 0x1240048043009e 0xaa005c0050006 0xdc00982150956 0xc023807f0146) (w 0x18dc3f9800b0032 0x32c09b400f8082 0x14408a8079003a 0x18c01c80cd066a)))) (q (q (q (w 0x114014800d0002 0x7c0b480430da2 0x6c400281290006 0x3c004800b0032) (w 0x12c00986fe8003 0x1f2412e821500c2 0x10c00f80410c82 0x80c0ca80090006)) (q (w 0x1c00081110022 0x1f2412e821500c2 0x240018043003e 0x190408880110406) (w 0x1600081950082 0x276402c81e70121 0x10c0d9820f018a 0x75c07286d0800f))) (q (w 0x140d88169001a 0x97410a8061000e 0x2432080430f92 0x4440ca82030082) (w 0xc00f80110002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2482633 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1510,Z2618,Z3757⟩,⟨(R u76 Z577 76),(R u37 (R u1 Z1672 1) 37),Z2824,Z3923⟩,⟨(R (R Z913 u66 66) u86 86),(R u101 Z1940 101),(R u121 Z3138 121),Z4058⟩,⟨(R u71 Z1175 71),Z2343,Z3382,(R Z4139 u106 106)⟩⟩,⟨⟨(R Z163 u12 12),Z1560,(R u60 Z2656 60),Z3825⟩,⟨(R u7 Z720 7),Z1799,(R u57 Z2919 57),(R Z3966 u78 78)⟩,⟨Z961,(R u56 Z2030 56),Z3194,Z4078⟩,⟨Z1213,Z2418,Z3500,Z1213⟩⟩,⟨⟨(R u71 Z321 71),Z1589,(R (R Z2699 u120 120) u124 124),Z3864⟩,⟨Z774,(R Z1866 u108 108),(R u121 Z2942 121),Z3986⟩,⟨(R Z1021 u92 92),(R Z2217 u108 108),Z3240,Z4099⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),Z2469,Z3589,(R (R (R u90 Z1336 90) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1630 u64 64),(R u56 Z2765 56),(R Z3897 u78 78)⟩,⟨(R u65 Z847 65),(R u101 (R Z1904 u69 69) 101),(R u121 Z3039 121),Z4039⟩,⟨(R u22 Z1102 22),(R u37 Z2294 37),(R (R Z3316 u120 120) u124 124),Z4117⟩,⟨Z1447,(R u121 Z2525 121),Z3661,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u22 Z1520 22),Z2642,Z3776⟩,⟨Z605,(R u101 (R u65 Z1703 65) 101),Z2850,Z3927⟩,⟨Z926,(R u37 (R u7 Z1971 7) 37),(R u121 Z3149 121),Z4064⟩,⟨Z1187,Z2349,Z3390,Z4145⟩⟩,⟨⟨(R Z190 u66 66),Z1568,(R u60 Z2662 60),Z3829⟩,⟨(R u71 Z739 71),Z1818,(R u57 Z2923 57),(R Z3970 u78 78)⟩,⟨Z970,Z2055,(R Z3207 u122 122),Z4083⟩,⟨(R u57 Z1248 57),Z2432,Z3509,(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z331 71),Z1594,(R u101 Z2729 101),Z3874⟩,⟨(R u76 Z790 76),(R u37 Z1879 37),Z2999,(R Z3990 u106 106)⟩,⟨(R u22 Z1028 22),(R Z2221 u108 108),Z3259,Z4103⟩,⟨(R Z1364 u28 28),(R Z2484 u108 108),Z3613,(R Z1364 u28 28)⟩⟩,⟨⟨(R Z410 u10 10),Z1636,(R u22 Z2771 22),Z3905⟩,⟨Z859,(R u37 Z1908 37),Z3105,Z4043⟩,⟨(R u7 Z1145 7),(R u101 Z2310 101),Z3322,Z4121⟩,⟨Z1494,(R Z2563 u58 58),Z3668,Z1494⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u90 Z1539 90),Z2646,Z3784⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1729,(R u56 Z2865 56),Z3935⟩,⟨Z943,(R u101 (R u71 Z1997 71) 101),(R (R Z3179 u58 58) u64 64),Z4068⟩,⟨(R u56 (R u22 Z1195 22) 56),(R (R Z2377 u78 78) u106 106),Z3427,Z4151⟩⟩,⟨⟨(R (R (R (R Z294 u66 66) u69 69) u78 78) u86 86),Z1580,(R u60 Z2667 60),Z3835⟩,⟨(R u71 Z748 71),(R u44 Z1829 44),(R (R u57 Z2929 57) u58 58),(R Z3974 u78 78)⟩,⟨(R Z995 u28 28),(R u57 Z2074 57),Z3226,Z4087⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u44 Z2440 44),Z3530,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z1600,(R u101 Z2740 101),Z3878⟩,⟨(R u76 Z802 76),(R u101 Z1890 101),(R u60 (R u57 Z3003 57) 60),Z3994⟩,⟨(R (R Z1070 u69 69) u86 86),(R u60 (R u44 Z2229 44) 60),Z3263,Z4107⟩,⟨Z1384,Z2488,Z3617,Z1384⟩⟩,⟨⟨(R Z515 u12 12),Z1647,(R (R Z2802 u86 86) u120 120),Z3914⟩,⟨(R u22 Z871 22),Z1931,(R u57 Z3112 57),Z4049⟩,⟨(R u71 Z1161 71),(R u101 Z2317 101),Z3328,Z4129⟩,⟨Z1498,Z2586,Z3691,Z1498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1556,Z2650,Z3820⟩,⟨(R u7 Z707 7),(R (R Z1760 u66 66) u106 106),(R u56 Z2882 56),(R Z3960 u78 78)⟩,⟨Z948,(R u56 Z2023 56),(R (R Z3184 u58 58) u64 64),Z4072⟩,⟨Z1199,Z2404,Z3458,Z4157⟩⟩,⟨⟨(R u7 Z315 7),Z1584,Z2689,Z3859⟩,⟨Z761,Z1848,(R u121 Z2938 121),Z3982⟩,⟨Z1002,Z2170,(R Z3234 u64 64),Z4091⟩,⟨(R u121 Z1276 121),Z2450,Z3574,(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z342 7),Z1606,(R u56 Z2754 56),Z3882⟩,⟨Z811,(R u101 Z1896 101),(R u57 Z3015 57),Z4035⟩,⟨(R u22 Z1087 22),(R u60 (R u44 Z2240 44) 60),Z3306,Z4113⟩,⟨(R Z1390 u92 92),(R u57 Z2499 57),Z3635,(R Z1390 u92 92)⟩⟩,⟨⟨Z538,(R Z1655 u92 92),(R u56 Z2808 56),Z3919⟩,⟨(R u90 Z892 90),(R u101 Z1936 101),(R u57 Z3124 57),Z4054⟩,⟨(R u71 Z1169 71),Z2332,Z3341,(R Z4133 u106 106)⟩,⟨Z1503,(R Z2592 u122 122),Z3752,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u22 Z1514 22),Z2619,Z3762⟩,⟨(R (R (R u76 Z597 76) u92 92) u108 108),(R u37 (R u1 Z1678 1) 37),Z2832,Z3924⟩,⟨Z917,Z1957,(R u121 Z3142 121),Z4059⟩,⟨Z1182,Z2345,Z3384,Z4140⟩⟩,⟨⟨(R u76 Z184 76),Z1562,(R u60 (R u56 Z2658 56) 60),Z3826⟩,⟨(R u7 Z723 7),Z1813,(R u57 Z2920 57),(R Z3967 u78 78)⟩,⟨Z964,(R u56 Z2031 56),Z3204,Z4079⟩,⟨Z1225,Z2420,Z3501,Z1225⟩⟩,⟨⟨(R u71 Z327 71),Z1590,Z2700,Z3866⟩,⟨Z778,(R Z1868 u108 108),(R u121 Z2943 121),Z3987⟩,⟨(R Z1022 u92 92),(R Z2218 u108 108),Z3241,Z4100⟩,⟨Z1341,Z2470,Z3591,Z1341⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1631 u28 28) u64 64),(R u56 (R u22 Z2766 22) 56),(R Z3898 u78 78)⟩,⟨(R u65 Z849 65),Z1905,(R u121 Z3040 121),Z4040⟩,⟨(R u7 Z1135 7),Z2299,Z3318,Z4118⟩,⟨Z1469,(R u121 Z2529 121),Z3663,Z1469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u90 Z1527 90),Z2643,Z3778⟩,⟨Z609,(R u101 (R u65 Z1704 65) 101),(R Z2855 u120 120),Z3928⟩,⟨Z932,(R u37 (R u7 Z1973 7) 37),(R u121 Z3150 121),Z4065⟩,⟨(R u56 Z1191 56),Z2351,Z3405,Z4146⟩⟩,⟨⟨(R u22 Z261 22),Z1569,(R u60 (R u56 Z2664 56) 60),Z3830⟩,⟨(R u71 Z740 71),Z1819,(R u57 Z2925 57),(R (R Z3971 u78 78) u106 106)⟩,⟨Z977,(R Z2060 u120 120),(R Z3209 u122 122),Z4084⟩,⟨(R u57 Z1250 57),Z2434,Z3510,(R u57 Z1250 57)⟩⟩,⟨⟨(R u71 Z332 71),Z1595,(R u101 Z2732 101),Z3875⟩,⟨(R u76 Z791 76),(R u37 Z1880 37),(R u60 (R u57 Z3000 57) 60),Z3991⟩,⟨(R u22 Z1032 22),Z2222,Z3260,Z4104⟩,⟨(R Z1365 u28 28),Z2485,Z3614,(R Z1365 u28 28)⟩⟩,⟨⟨Z493,Z1641,(R u22 Z2773 22),Z3906⟩,⟨Z864,(R u37 Z1909 37),(R u57 Z3106 57),Z4044⟩,⟨(R u7 Z1148 7),(R u101 Z2311 101),Z3324,Z4122⟩,⟨Z1495,(R Z2565 u58 58),Z3670,Z1495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1550 u78 78) u86 86),Z2647,Z3786⟩,⟨Z656,Z1732,(R u56 Z2872 56),Z3936⟩,⟨Z944,(R u101 (R u71 Z1999 71) 101),(R (R Z3180 u58 58) u64 64),Z4069⟩,⟨(R u22 Z1196 22),(R (R Z2380 u78 78) u106 106),Z3428,Z4152⟩⟩,⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),Z1581,Z2676,Z3837⟩,⟨(R u71 Z749 71),Z1831,(R u121 Z2935 121),(R Z3975 u78 78)⟩,⟨(R Z996 u28 28),(R u121 Z2102 121),Z3231,Z4088⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u44 Z2442 44),Z3531,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R u7 Z339 7),Z1603,(R u101 Z2742 101),Z3879⟩,⟨(R u76 Z803 76),(R u101 Z1891 101),(R u57 Z3010 57),Z3997⟩,⟨(R (R Z1072 u69 69) u86 86),(R u60 (R u44 Z2231 44) 60),Z3293,Z4108⟩,⟨Z1385,(R u57 Z2490 57),Z3619,Z1385⟩⟩,⟨⟨(R u76 Z525 76),Z1652,(R (R Z2803 u86 86) u120 120),Z3915⟩,⟨(R u22 Z876 22),(R u101 Z1932 101),(R u57 Z3116 57),Z4050⟩,⟨(R u71 Z1163 71),(R u101 Z2320 101),Z3333,Z4130⟩,⟨Z1499,(R Z2588 u122 122),Z3696,Z1499⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1557,Z2651,Z3821⟩,⟨(R u7 Z710 7),(R (R Z1763 u66 66) u106 106),(R (R u56 Z2883 56) u64 64),(R Z3963 u78 78)⟩,⟨Z950,(R u56 Z2025 56),Z3188,Z4073⟩,⟨(R u56 Z1200 56),Z2411,Z3469,Z4160⟩⟩,⟨⟨(R u7 Z316 7),Z1585,(R (R Z2694 u120 120) u124 124),Z3860⟩,⟨Z762,Z1851,(R u121 Z2939 121),Z3983⟩,⟨(R Z1017 u92 92),Z2188,(R Z3235 u64 64),Z4092⟩,⟨(R u121 Z1279 121),(R u44 Z2453 44),Z3575,(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1627 u28 28),(R u56 Z2755 56),Z3883⟩,⟨(R u1 Z823 1),(R u101 Z1898 101),(R u121 Z3036 121),Z4036⟩,⟨(R u22 Z1091 22),(R u37 Z2278 37),(R (R Z3311 u120 120) u124 124),(R Z4114 u106 106)⟩,⟨(R Z1391 u92 92),(R u121 Z2516 121),Z3639,(R Z1391 u92 92)⟩⟩,⟨⟨(R Z545 u73 73),(R Z1657 u92 92),(R u56 Z2811 56),Z3920⟩,⟨Z894,(R u101 Z1937 101),(R u121 Z3132 121),Z4055⟩,⟨(R u71 Z1171 71),Z2335,Z3352,(R Z4134 u106 106)⟩,⟨Z1504,Z2594,Z3753,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u22 Z1515 22),Z2630,Z3763⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),Z2843,Z3925⟩,⟨Z919,Z1958,(R u121 Z3143 121),Z4060⟩,⟨(R u22 Z1184 22),Z2346,Z3385,Z4141⟩⟩,⟨⟨(R u76 Z185 76),Z1563,(R u56 Z2659 56),Z3827⟩,⟨(R u71 Z733 71),Z1814,(R u57 Z2921 57),(R Z3968 u78 78)⟩,⟨Z966,Z2033,(R Z3205 u122 122),Z4080⟩,⟨(R (R Z1231 u86 86) u120 120),Z2427,Z3505,(R (R Z1231 u86 86) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),Z1591,(R u37 Z2710 37),Z3868⟩,⟨(R Z780 u12 12),(R Z1869 u108 108),(R u121 Z2944 121),Z3988⟩,⟨Z1023,(R Z2219 u108 108),Z3246,Z4101⟩,⟨(R Z1362 u28 28),(R Z2482 u108 108),Z3593,(R Z1362 u28 28)⟩⟩,⟨⟨Z386,(R (R Z1632 u28 28) u64 64),(R u56 Z2767 56),Z3899⟩,⟨(R u65 Z851 65),(R u37 Z1906 37),(R u121 Z3041 121),(R Z4041 u106 106)⟩,⟨(R u7 Z1139 7),(R u101 Z2304 101),Z3319,Z4119⟩,⟨Z1470,Z2541,Z3665,Z1470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1530,Z2644,Z3780⟩,⟨(R Z621 u5 5),Z1712,(R Z2856 u120 120),Z3929⟩,⟨Z935,(R u37 (R u7 Z1974 7) 37),Z3155,Z4066⟩,⟨(R u22 Z1193 22),Z2358,Z3424,Z4147⟩⟩,⟨⟨(R u22 Z264 22),Z1571,(R u60 (R u56 Z2665 56) 60),Z3832⟩,⟨(R u71 Z745 71),(R u44 Z1820 44),(R u57 Z2926 57),(R Z3972 u78 78)⟩,⟨(R Z992 u28 28),(R u57 Z2067 57),(R Z3210 u122 122),(R Z4085 u106 106)⟩,⟨(R u57 Z1251 57),Z2435,Z3512,(R u57 Z1251 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1597,(R u101 Z2734 101),Z3876⟩,⟨Z794,(R u37 (R Z1888 u5 5) 37),(R u60 (R u57 Z3001 57) 60),Z3992⟩,⟨Z1060,(R u44 Z2225 44),Z3261,(R Z4105 u106 106)⟩,⟨(R Z1366 u28 28),(R Z2486 u108 108),Z3615,(R Z1366 u28 28)⟩⟩,⟨⟨Z509,Z1642,Z2784,Z3908⟩,⟨(R u22 Z865 22),(R u37 Z1910 37),(R u57 Z3110 57),Z4045⟩,⟨(R u7 Z1149 7),(R u101 Z2313 101),Z3326,Z4123⟩,⟨Z1496,(R Z2567 u58 58),Z3677,Z1496⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1553,(R u56 Z2648 56),Z3787⟩,⟨(R Z675 u10 10),Z1734,(R (R u56 Z2880 56) u64 64),Z3937⟩,⟨Z945,(R u101 (R u71 Z2000 71) 101),(R (R Z3181 u58 58) u64 64),(R Z4070 u106 106)⟩,⟨(R u56 (R u22 Z1197 22) 56),Z2382,Z3445,Z4153⟩⟩,⟨⟨(R u7 Z305 7),Z1582,Z2677,Z3854⟩,⟨(R u71 Z751 71),Z1845,(R u121 Z2936 121),(R Z3978 u78 78)⟩,⟨Z999,(R (R Z2112 u73 73) u106 106),(R Z3232 u64 64),Z4089⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u44 Z2446 44),Z3534,(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z1604,Z2748,Z3880⟩,⟨Z804,(R u101 Z1892 101),(R u57 Z3012 57),Z3998⟩,⟨(R (R Z1073 u69 69) u86 86),(R u60 (R u44 Z2235 44) 60),Z3294,Z4109⟩,⟨(R Z1388 u92 92),(R u57 Z2493 57),Z3620,(R Z1388 u92 92)⟩⟩,⟨⟨(R u76 Z526 76),(R Z1653 u92 92),Z2806,Z3916⟩,⟨(R u22 Z877 22),(R u101 Z1933 101),(R u57 Z3117 57),Z4052⟩,⟨(R u71 Z1165 71),Z2325,Z3335,Z4131⟩,⟨Z1500,(R Z2589 u122 122),Z3737,Z1500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1558,(R u60 (R u56 Z2652 56) 60),Z3823⟩,⟨(R u7 Z713 7),Z1765,(R (R u56 Z2884 56) u64 64),(R Z3964 u78 78)⟩,⟨Z952,(R u56 Z2027 56),Z3192,Z4074⟩,⟨(R u56 Z1201 56),Z2414,Z3470,Z4161⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1586,(R (R Z2695 u120 120) u124 124),Z3861⟩,⟨Z768,Z1854,(R u121 Z2940 121),Z3984⟩,⟨(R Z1018 u92 92),Z2211,(R Z3236 u64 64),Z4093⟩,⟨(R u90 (R u74 Z1320 74) 90),(R Z2459 u64 64),Z3577,(R u90 (R u74 Z1320 74) 90)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1628 u28 28) u64 64),(R u22 Z2762 22),Z3884⟩,⟨(R u65 Z840 65),(R u101 Z1899 101),(R u121 Z3037 121),Z4037⟩,⟨(R u22 Z1094 22),(R u37 Z2281 37),(R (R Z3312 u120 120) u124 124),(R Z4115 u106 106)⟩,⟨(R Z1392 u92 92),(R u121 Z2519 121),Z3645,(R Z1392 u92 92)⟩⟩,⟨⟨(R u76 (R u74 Z573 74) 76),(R Z1658 u92 92),(R u56 Z2813 56),(R Z3921 u106 106)⟩,⟨(R u90 Z899 90),(R u101 Z1938 101),(R u121 Z3136 121),(R Z4056 u106 106)⟩,⟨(R u71 Z1172 71),Z2336,Z3353,(R Z4135 u106 106)⟩,⟨(R u22 Z1508 22),Z2615,Z3754,(R u22 Z1508 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1516,Z2641,Z3775⟩,⟨Z602,(R u101 (R u65 Z1698 65) 101),Z2847,Z3926⟩,⟨Z922,(R u37 (R u7 Z1962 7) 37),(R u121 Z3144 121),Z4063⟩,⟨(R u56 (R u22 Z1186 22) 56),Z2348,Z3386,Z4142⟩⟩,⟨⟨(R u76 Z187 76),Z1566,(R u56 Z2660 56),Z3828⟩,⟨(R u71 Z736 71),Z1817,(R u57 Z2922 57),(R Z3969 u78 78)⟩,⟨Z969,Z2048,(R Z3206 u122 122),Z4082⟩,⟨(R (R Z1232 u86 86) u120 120),Z2430,Z3506,(R (R Z1232 u86 86) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z1592,(R u37 Z2716 37),Z3873⟩,⟨(R Z783 u12 12),(R u37 Z1873 37),(R (R u121 Z2945 121) u122 122),Z3989⟩,⟨(R u22 Z1025 22),(R Z2220 u108 108),Z3258,Z4102⟩,⟨(R Z1363 u28 28),(R Z2483 u108 108),Z3596,(R Z1363 u28 28)⟩⟩,⟨⟨(R u1 Z398 1),Z1634,(R u56 (R u22 Z2768 22) 56),Z3900⟩,⟨(R u65 Z853 65),(R u37 Z1907 37),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4042⟩,⟨(R u7 Z1141 7),(R u101 Z2307 101),Z3321,Z4120⟩,⟨Z1475,(R Z2562 u58 58),Z3666,Z1475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u90 Z1533 90),Z2645,Z3783⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z1726,(R u56 Z2862 56),Z3930⟩,⟨Z940,(R u101 (R u71 Z1988 71) 101),Z3158,Z4067⟩,⟨(R u22 Z1194 22),Z2369,Z3425,Z4148⟩⟩,⟨⟨(R u22 Z267 22),Z1572,(R u56 Z2666 56),Z3833⟩,⟨(R u71 Z746 71),Z1825,(R u57 Z2927 57),(R Z3973 u78 78)⟩,⟨Z993,(R u57 Z2070 57),Z3211,(R Z4086 u106 106)⟩,⟨(R u57 Z1253 57),(R u44 Z2436 44),Z3515,(R u57 Z1253 57)⟩⟩,⟨⟨Z334,Z1598,(R u101 Z2736 101),Z3877⟩,⟨(R u76 Z801 76),(R u101 Z1889 101),(R u60 (R u57 Z3002 57) 60),Z3993⟩,⟨Z1067,(R u60 (R u44 Z2226 44) 60),Z3262,Z4106⟩,⟨Z1367,(R Z2487 u108 108),Z3616,Z1367⟩⟩,⟨⟨Z512,Z1646,Z2796,Z3910⟩,⟨Z868,(R u37 Z1913 37),(R u57 Z3111 57),Z4048⟩,⟨(R u71 Z1158 71),(R u101 Z2316 101),Z3327,Z4128⟩,⟨Z1497,Z2580,Z3689,Z1497⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1554,(R u60 Z2649 60),Z3789⟩,⟨(R Z678 u10 10),Z1750,(R (R u56 Z2881 56) u64 64),Z3938⟩,⟨Z947,Z2011,(R Z3183 u58 58),Z4071⟩,⟨(R u56 (R u22 Z1198 22) 56),Z2392,Z3449,Z4156⟩⟩,⟨⟨(R u7 Z306 7),Z1583,Z2683,Z3858⟩,⟨Z758,Z1847,(R u121 Z2937 121),(R Z3979 u78 78)⟩,⟨Z1000,(R u44 Z2119 44),(R Z3233 u64 64),Z4090⟩,⟨(R u121 Z1274 121),(R u44 Z2448 44),Z3572,(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z341 7),Z1605,Z2753,Z3881⟩,⟨(R Z808 u78 78),(R u101 Z1895 101),(R u57 Z3014 57),Z4034⟩,⟨(R u22 Z1080 22),(R u60 (R u44 Z2237 44) 60),Z3300,Z4112⟩,⟨(R Z1389 u92 92),(R u57 Z2497 57),Z3633,(R Z1389 u92 92)⟩⟩,⟨⟨(R u76 Z529 76),(R Z1654 u92 92),(R u56 Z2807 56),Z3918⟩,⟨(R u22 Z883 22),(R u101 Z1934 101),(R u57 Z3118 57),Z4053⟩,⟨(R u71 Z1167 71),Z2329,Z3339,(R Z4132 u106 106)⟩,⟨(R u22 Z1502 22),(R Z2591 u122 122),Z3746,(R u22 Z1502 22)⟩⟩⟩,⟨⟨⟨Z141,Z1559,(R u56 Z2654 56),Z3824⟩,⟨(R u7 Z714 7),Z1787,(R (R u56 Z2885 56) u64 64),(R Z3965 u78 78)⟩,⟨Z958,(R u56 Z2028 56),Z3193,Z4077⟩,⟨(R u56 Z1202 56),Z2415,Z3472,Z4167⟩⟩,⟨⟨(R u71 Z320 71),Z1588,(R (R Z2698 u120 120) u124 124),Z3862⟩,⟨Z772,Z1856,(R u121 Z2941 121),Z3985⟩,⟨(R Z1020 u92 92),Z2214,Z3239,Z4094⟩,⟨(R u90 (R u74 Z1331 74) 90),Z2465,Z3579,(R u90 (R u74 Z1331 74) 90)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1629 u28 28) u64 64),(R u56 Z2764 56),Z3886⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),(R u121 Z3038 121),Z4038⟩,⟨(R u22 Z1098 22),(R u37 Z2285 37),(R (R Z3315 u120 120) u124 124),Z4116⟩,⟨Z1393,(R u121 Z2523 121),Z3651,Z1393⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R u37 (R u1 Z1666 1) 37),(R u56 Z2815 56),(R Z3922 u106 106)⟩,⟨(R u90 Z905 90),(R u101 Z1939 101),(R u121 Z3137 121),Z4057⟩,⟨(R u71 Z1174 71),Z2339,Z3359,(R Z4138 u106 106)⟩,⟨(R u22 Z1509 22),Z2616,Z3756,(R u22 Z1509 22)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
