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
private def s2482633 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 69823216705567) (lf 8389501005) (lf 13892812828)) (node (lf 10403094675) (lf 7315529805) (lf 16980599003) (lf 14227767363)) (node (lf 35736342749213) (lf 14967087323) (lf 3293463) (lf 35736342749213)) (node (lf 4362477615) (lf 1859683) (lf 3408241) (lf 4362477615))) (node (node (lf 13221666949) (lf 1630403) (lf 140203773485287) (lf 14227767336)) (node (lf 14295474325) (lf 1695943) (lf 1153060609606910172) (lf 116561655005256)) (node (lf 12013887651) (lf 68725718491165) (lf 3359031) (lf 12013887651)) (node (lf 3691405331) (lf 130307766132901) (lf 3375485) (lf 3691405331))) (node (node (lf 1155085) (lf 8412634141899923931268) (lf 13651140118577370775602) (lf 15033172022)) (node (lf 10404368998033204142098) (lf 14698602707) (lf 141304358756543) (lf 15436734566)) (node (lf 88859811084653856798556166) (lf 139103053652125) (lf 3195205) (lf 88859811084653856798556166)) (node (lf 94905178124558541550665770) (lf 7047274597) (lf 442375) (lf 94905178124558541550665770))) (node (node (lf 1695903) (lf 647245) (lf 8523800631) (lf 139650460008506)) (node (lf 8117414157133615890572) (lf 1108007568553951430) (lf 3285391) (lf 125359358771296)) (node (lf 11068316686594471133196) (lf 9371950412022486253726) (lf 3342687) (lf 11068316686594471133196)) (node (lf 12685107357) (lf 15638249700) (lf 15033491552) (lf 12685107357)))) (node (node (node (lf 1204359) (lf 140200551866527) (lf 8389501005) (lf 125354795368476)) (node (lf 7748434236364146507923) (lf 14832771277) (lf 17114816699) (lf 15033172035)) (node (lf 53330676293649) (lf 14698569883) (lf 3277089) (lf 53330676293649)) (node (lf 3288670225) (lf 15504023779) (lf 3539313) (lf 3288670225))) (node (node (lf 188423) (lf 55531042086981) (lf 7315726385) (lf 15435874344)) (node (lf 47832447049751) (lf 6510223437) (lf 2089087) (lf 126457259802696)) (node (lf 2751766563) (lf 139103053766869) (lf 3522871) (lf 2751766563)) (node (lf 1466515) (lf 1044961022799544484) (lf 3473789) (lf 1466515))) (node (node (lf 112159850864772) (lf 7896134315035445444742) (lf 2056419) (lf 17046683702)) (node (lf 102815008776339) (lf 1744981) (lf 9445881521099197104318) (lf 17047347326)) (node (lf 10920940892388331929636) (lf 1826911) (lf 3162443) (lf 10920940892388331929636)) (node (lf 9224227824150620029082) (lf 7047274537) (lf 1105984) (lf 9224227824150620029082))) (node (node (lf 2214731785) (lf 1695949) (lf 16577781975) (lf 647232)) (node (lf 4228128799) (lf 1108007568553853078) (lf 3482023) (lf 126459138850916)) (node (lf 3288719399) (lf 6510321697) (lf 3391845) (lf 3288719399)) (node (lf 138551150198940) (lf 16040960235) (lf 15436144742) (lf 138551150198940)))) (node (node (node (lf 1597603) (lf 1441187619047702576) (lf 138554371817676) (lf 442408)) (node (lf 10537312403) (lf 15906611405) (lf 1711436586065690716) (lf 15435874371)) (node (lf 10805813393) (lf 53332555816989) (lf 3326247) (lf 10805813393)) (node (lf 4362477609) (lf 15504007331) (lf 3375481) (lf 4362477609))) (node (node (lf 1237127) (lf 125907840344261) (lf 1657385142991847472) (lf 524342)) (node (lf 14429708439) (lf 101553310987325458780586000) (lf 14093884496544902529118) (lf 14228774996)) (node (lf 15369281699) (lf 139103322218709) (lf 3350935) (lf 15369281699)) (node (lf 103366039732372) (lf 108203214755541699262988326) (lf 3408255) (lf 103366039732372))) (node (node (lf 647199) (lf 44535120453641) (lf 1728691) (lf 12482895930)) (node (lf 1286173) (lf 990909030104334484) (lf 141304291885280) (lf 126458065109076)) (node (lf 3959775267) (lf 123710025195735) (lf 3293515) (lf 3959775267)) (node (lf 4362575931) (lf 7047258185) (lf 1695751) (lf 4362575931))) (node (node (lf 5436088337) (lf 1794255) (lf 8523849851) (lf 15033172032)) (node (lf 12819112095) (lf 712777) (lf 3326217) (lf 139653412798566)) (node (lf 7449468967) (lf 141302345490653) (lf 3359079) (lf 7449468967)) (node (lf 69823350956091) (lf 9224444023324234498218) (lf 17046757502) (lf 69823350956091)))) (node (node (node (lf 4630585349) (lf 565315) (lf 7449927727) (lf 1597480)) (node (lf 1220741) (lf 647239) (lf 139105067180253) (lf 17046683715)) (node (lf 11208532131) (lf 68725987057741) (lf 3522857) (lf 11208532131)) (node (lf 1450128) (lf 13134568226422340206628) (lf 3473785) (lf 1450128))) (node (node (lf 40134926016521) (lf 125907571875973) (lf 974899) (lf 647222)) (node (lf 87970997764232) (lf 6107603027) (lf 14093884494345342271550) (lf 15034081376)) (node (lf 30239321546787) (lf 139103322218653) (lf 3473729) (lf 30239321546787)) (node (lf 11437512784544503578646) (lf 9076870068535266394278) (lf 10469212167) (lf 11437512784544503578646))) (node (node (lf 1302673) (lf 936859236700815496) (lf 974935) (lf 123157785346106)) (node (lf 6936696433977169445004) (lf 6376054807) (lf 3187075) (lf 125358687682646)) (node (lf 128654538793122) (lf 140202833862815) (lf 3342673) (lf 128654538793122)) (node (lf 4362575901) (lf 860201) (lf 14228185172) (lf 4362575901))) (node (node (lf 14027071633) (lf 1925339) (lf 8523833403) (lf 17046683712)) (node (lf 12819095703) (lf 1794139) (lf 3260687) (lf 12819095703)) (node (lf 16040452267) (lf 1013431976714698912) (lf 3244399) (lf 16040452267)) (node (lf 69823350956079) (lf 8389501035) (lf 10469507100) (lf 69823350956079))))) (node (node (node (node (lf 1106053) (lf 69823216672815) (lf 1024109) (lf 116558702215196)) (node (lf 10403111059) (lf 5167947789) (lf 16980598971) (lf 14228676692)) (node (lf 53330676293663) (lf 14832853203) (lf 3326235) (lf 53330676293663)) (node (lf 35737416622121) (lf 6913040483) (lf 3441009) (lf 35737416622121))) (node (node (lf 13221798021) (lf 1728707) (lf 140203773452463) (lf 14362001448)) (node (lf 14295408773) (lf 1827023) (lf 1153060609606910140) (lf 117661166649416)) (node (lf 15235113123) (lf 105180088500219139439820828) (lf 3408183) (lf 15235113123)) (node (lf 3959840787) (lf 130307497435301) (lf 3391869) (lf 3959840787))) (node (node (lf 1946296333) (lf 1630279) (lf 2056439) (lf 15301640246)) (node (lf 102815008792731) (lf 14430134419) (lf 9445881521099734106334) (lf 16912449615)) (node (lf 88859811120685952352403462) (lf 8265136760400524181660) (lf 3227973) (lf 88859811120685952352403462)) (node (lf 94905178124558541550665754) (lf 57731273498665) (lf 1105974) (lf 94905178124558541550665754))) (node (node (lf 1695919) (lf 745551) (lf 7986798647) (lf 548928)) (node (lf 1302559) (lf 999917328870719638) (lf 3318163) (lf 126458870415456)) (node (lf 11068532865974057386020) (lf 1843297) (lf 3490145) (lf 11068532865974057386020)) (node (lf 16980091067) (lf 15638249672) (lf 15301640199) (lf 16980091067)))) (node (node (node (lf 1335431) (lf 105015844126878) (lf 139104127639781) (lf 126454307012636)) (node (lf 10537312403) (lf 14832738501) (lf 16846250171) (lf 15033983072)) (node (lf 10625756950164884652048) (lf 9224371956933029675162) (lf 3211559) (lf 10625756950164884652048)) (node (lf 401449) (lf 15772459235) (lf 3359091) (lf 401449))) (node (node (lf 319495) (lf 55531042021381) (lf 1657385143260479568) (lf 16912449576)) (node (lf 10256777031044682629126) (lf 6510223433) (lf 69827243663455) (lf 138551887888456)) (node (lf 55528088969251) (lf 121510733455517) (lf 3359035) (lf 55528088969251)) (node (lf 12550824099) (lf 1062975421309026468) (lf 3539325) (lf 12550824099))) (node (node (lf 112160656171140) (lf 8486430125394151096454) (lf 2056403) (lf 12482773050)) (node (lf 120409073868947) (lf 120960574963908) (lf 9445881518900173848766) (lf 117661971955796)) (node (lf 10920940892388331929608) (lf 69825498701911) (lf 3195211) (lf 10920940892388331929608)) (node (lf 9224218816401005428890) (lf 860261) (lf 1105987) (lf 9224218816401005428890))) (node (node (lf 3288473609) (lf 1679555) (lf 139654554501334) (lf 1695808)) (node (lf 6375612447) (lf 9076798001593970114710) (lf 3547567) (lf 138553766936676)) (node (lf 7449485359) (lf 53332555735073) (lf 3424613) (lf 7449485359)) (node (lf 1564735) (lf 15906726115) (lf 16912449543) (lf 1564735)))) (node (node (node (lf 873787397950718084) (lf 1441187619047702560) (lf 1957999) (lf 12482723880)) (node (lf 14295408787) (lf 15906480269) (lf 1711436586065690684) (lf 15436636262)) (node (lf 15100813469) (lf 68725718605909) (lf 3408169) (lf 15100813469)) (node (lf 3288670225) (lf 15772442787) (lf 3408249) (lf 3288670225))) (node (node (lf 1368199) (lf 112713432342661) (lf 1657384043480219696) (lf 548918)) (node (lf 963857191810515078) (lf 123709085524113) (lf 14093884496544902529086) (lf 14362001487)) (node (lf 15369281669) (lf 123709890928797) (lf 3375425) (lf 15369281669)) (node (lf 34638307680295) (lf 108203214782563847118569510) (lf 3441023) (lf 34638307680295))) (node (node (lf 647215) (lf 44535120437257) (lf 1126035161941164210) (lf 13893058618)) (node (lf 51129505521691) (lf 120960574849172) (lf 17249059068) (lf 138552693194836)) (node (lf 129205167055019) (lf 140202833862875) (lf 3342667) (lf 129205167055019)) (node (lf 35738222026781) (lf 7047258153) (lf 1105999) (lf 35738222026781))) (node (node (lf 9731940489) (lf 1925327) (lf 8389615723) (lf 15301640256)) (node (lf 10671579287) (lf 794709) (lf 3162383) (lf 139654889193596)) (node (lf 7449600047) (lf 141302345474257) (lf 3424615) (lf 7449600047)) (node (lf 35738356211759) (lf 1941613) (lf 10469310492) (lf 35738356211759)))) (node (node (node (lf 11074117765) (lf 581699) (lf 8523735087) (lf 13422362664)) (node (lf 14295408773) (lf 778319) (lf 141304224653501) (lf 17047249022)) (node (lf 11476967587) (lf 68725987057693) (lf 3391789) (lf 11476967587)) (node (lf 1466419) (lf 13134550210374361710628) (lf 3539321) (lf 1466419))) (node (node (lf 9740205138888510980100) (lf 125908377247941) (lf 1007715) (lf 1695798)) (node (lf 1269787) (lf 14430150867) (lf 141304358953199) (lf 15301640271)) (node (lf 30239724216359) (lf 139103053717709) (lf 3506497) (lf 30239724216359)) (node (lf 11437512780695877238806) (lf 9076843046387410583718) (lf 10470088732) (lf 11437512780695877238806))) (node (node (lf 1433745) (lf 8560226109437932765320) (lf 974903) (lf 125356808634426)) (node (lf 8117414157133615939732) (lf 52232641372183) (lf 3195139) (lf 126458199326806)) (node (lf 128655344099490) (lf 140202699612375) (lf 3440987) (lf 128655344099490)) (node (lf 8389140541) (lf 7047028777) (lf 14362001415) (lf 8389140541))) (node (node (lf 7674638256168252833928) (lf 1053962173398220994) (lf 8255135803) (lf 13422362691)) (node (lf 14966579351) (lf 6241869851) (lf 3326223) (lf 14966579351)) (node (lf 12819226791) (lf 1153045214564941984) (lf 3285391) (lf 12819226791)) (node (lf 69823350956063) (lf 8389501029) (lf 10469531676) (lf 69823350956063))))) (node (node (node (node (lf 1204357) (lf 69823216672799) (lf 8389501029) (lf 117658213859356)) (node (lf 14161207443) (lf 7315628109) (lf 17114816747) (lf 14362001475)) (node (lf 35736342732817) (lf 14967070931) (lf 3391773) (lf 35736342732817)) (node (lf 4362477615) (lf 7181475939) (lf 3457393) (lf 4362477615))) (node (node (lf 1105927) (lf 1859779) (lf 1076488969238724782) (lf 15033172008)) (node (lf 1237015) (lf 1958095) (lf 1153060609606779068) (lf 123158724870216)) (node (lf 8338730055520019054755) (lf 123709890978005) (lf 3424567) (lf 8338730055520019054755)) (node (lf 1532083) (lf 1062977070778040516) (lf 3416479) (lf 1532083))) (node (node (lf 1946263557) (lf 98530627489893313900199942) (lf 2023635) (lf 15435874358)) (node (lf 102814874558611) (lf 14698569875) (lf 9445881521099734106302) (lf 16913129596)) (node (lf 95668720124038) (lf 9298167940976811278492) (lf 3293509) (lf 95668720124038)) (node (lf 105016045559979) (lf 860263) (lf 12483354682) (lf 105016045559979))) (node (node (lf 927837191354318982) (lf 876623) (lf 17114783975) (lf 1597504)) (node (lf 2214846491) (lf 1108007568553951382) (lf 3350935) (lf 138553498501216)) (node (lf 11068532859376584917004) (lf 6510338081) (lf 3514795) (lf 11068532859376584917004)) (node (lf 139100906021021) (lf 1925227) (lf 15301927012) (lf 139100906021021)))) (node (node (node (lf 1335443) (lf 139650795946142) (lf 139104127590605) (lf 138548935098396)) (node (lf 1220755) (lf 15906480325) (lf 16846119099) (lf 15301640259)) (node (lf 10805829789) (lf 1810525) (lf 3227943) (lf 10805829789)) (node (lf 532529) (lf 15369789603) (lf 3391859) (lf 532529))) (node (node (lf 581639) (lf 97926090784102505085681668) (lf 1657385143260479536) (lf 17046683688)) (node (lf 10671546515) (lf 5436416017) (lf 69827243663423) (lf 139651399532616)) (node (lf 6778331173) (lf 139103053766813) (lf 3391803) (lf 6778331173)) (node (lf 12550824083) (lf 1892455) (lf 3359103) (lf 12550824083))) (node (node (lf 385041) (lf 8486466157489704943750) (lf 2056371) (lf 12482797626)) (node (lf 837756402579759250) (lf 120960574963860) (lf 9408965512754617893054) (lf 123159530176596)) (node (lf 10920940892388331913224) (lf 69825498701855) (lf 3244363) (lf 10920940892388331913224)) (node (lf 9224227823600260169882) (lf 7047258185) (lf 1597575) (lf 9224227823600260169882))) (node (node (lf 5435957257) (lf 1794253) (lf 25233899624) (lf 14227767360)) (node (lf 4228112407) (lf 712789) (lf 3211529) (lf 139653278580836)) (node (lf 3154468903) (lf 6510223393) (lf 3457381) (lf 3154468903)) (node (lf 35738356244535) (lf 15906726059) (lf 16912539772) (lf 35738356244535)))) (node (node (node (lf 1089541) (lf 1441187619047604256) (lf 7449960551) (lf 524328)) (node (lf 1286293) (lf 1695823) (lf 1711436586065559612) (lf 16912449603)) (node (lf 15100813457) (lf 51133398294557) (lf 3424553) (lf 15100813457)) (node (lf 4362477585) (lf 1876069) (lf 3424633) (lf 4362477585))) (node (node (lf 1630343) (lf 125908377215173) (lf 1007735) (lf 1597494)) (node (lf 1237141) (lf 941365585509941392) (lf 14093884496544902398014) (lf 14362992726)) (node (lf 125355399856260) (lf 139103322218701) (lf 3408193) (lf 125355399856260)) (node (lf 11437260579116744491030) (lf 128108608413863) (lf 3473791) (lf 11437260579116744491030))) (node (node (lf 9961593105864873607174) (lf 4899512329) (lf 1040503) (lf 116560715481146)) (node (lf 85837127663781805736280076) (lf 1761367) (lf 17249059040) (lf 139652204838996)) (node (lf 129205167022243) (lf 140202833862871) (lf 3178833) (lf 129205167022243)) (node (lf 68723839311931) (lf 57731139051561) (lf 1695879) (lf 68723839311931))) (node (node (lf 10805715085) (lf 1794243) (lf 8389615707) (lf 15435874368)) (node (lf 12819095707) (lf 696393) (lf 3211535) (lf 12819095707)) (node (lf 11745452199) (lf 141302345474209) (lf 3457383) (lf 11745452199)) (node (lf 35738356211743) (lf 7315742821) (lf 10469425180) (lf 35738356211743)))) (node (node (node (lf 13221601413) (lf 811075) (lf 69826438291503) (lf 647208)) (node (lf 1745045) (lf 909391) (lf 141304224522429) (lf 13422420040)) (node (lf 15235063971) (lf 68725718556749) (lf 3440941) (lf 15235063971)) (node (lf 3959873587) (lf 13134568226422339960868) (lf 3187075) (lf 3959873587))) (node (node (lf 13490004101) (lf 125908377182341) (lf 1007667) (lf 14227767350)) (node (lf 32437539397651) (lf 14698586323) (lf 141304358953151) (lf 15302516836)) (node (lf 56628540153895) (lf 121510330736797) (lf 3522881) (lf 56628540153895)) (node (lf 11437512784544503480342) (lf 9076870067985174806694) (lf 327687) (lf 11437512784544503480342))) (node (node (lf 1302663) (lf 1044945627757707400) (lf 8523800679) (lf 126456320278586)) (node (lf 8117414157133615939724) (lf 122609976631495) (lf 3227907) (lf 138552827412566)) (node (lf 7315267627) (lf 8265145767599913156766) (lf 3277149) (lf 7315267627)) (node (lf 68723839311901) (lf 7047028777) (lf 14362402902) (lf 68723839311901))) (node (node (lf 1204243) (lf 5436448837) (lf 17114833147) (lf 1695811)) (node (lf 14966841503) (lf 6376087579) (lf 3211543) (lf 14966841503)) (node (lf 16040452263) (lf 1153045214564843680) (lf 3309935) (lf 16040452263)) (node (lf 69823216705591) (lf 7315693645) (lf 13087506460) (lf 69823216705591))))) (node (node (node (node (lf 1597573) (lf 140200551866543) (lf 7315693645) (lf 123155772080156)) (node (lf 14161240211) (lf 14027432133) (lf 17114816731) (lf 14362894422)) (node (lf 53330676293661) (lf 14967070875) (lf 3178785) (lf 53330676293661)) (node (lf 4362477609) (lf 6778806307) (lf 3482023) (lf 4362477609))) (node (node (lf 73735) (lf 1613893) (lf 1144045712696787118) (lf 15301640232)) (node (lf 47832446984211) (lf 1712209) (lf 1139548160517701820) (lf 125357748158536)) (node (lf 1351717) (lf 139103322218715) (lf 3473719) (lf 1351717)) (node (lf 1466531) (lf 1062977070778040484) (lf 3441021) (lf 1466531))) (node (node (lf 5167620109) (lf 127008023060679) (lf 2023603) (lf 16912449590)) (node (lf 120409073885339) (lf 8043744303020015894674) (lf 9445881521099733975230) (lf 17046683727)) (node (lf 57727649128487) (lf 9298154428528259072156) (lf 3342663) (lf 57727649128487)) (node (lf 9224227824150620029098) (lf 7047274537) (lf 524295) (lf 9224227824150620029098))) (node (node (lf 2214731789) (lf 12175328519692063703106) (lf 17114783959) (lf 13422362688)) (node (lf 2214846487) (lf 1108003719927611542) (lf 3449251) (lf 139653010145376)) (node (lf 11068532865974057336844) (lf 6510321745) (lf 3375461) (lf 11068532865974057336844)) (node (lf 16980091037) (lf 7315742763) (lf 15435874311) (lf 16980091037)))) (node (node (node (lf 1597587) (lf 11806208975238779502624) (lf 130307833233612) (lf 139648446742556)) (node (lf 14295408787) (lf 13758931085) (lf 2072701) (lf 15302418532)) (node (lf 15100813471) (lf 68725987057755) (lf 3309863) (lf 15100813471)) (node (lf 35737416572945) (lf 15772475619) (lf 3252619) (lf 35737416572945))) (node (node (lf 1122439) (lf 117111747322053) (lf 1657385143260282928) (lf 12482723894)) (node (lf 14429642899) (lf 6510223377) (lf 69826438225983) (lf 14227767375)) (node (lf 6778298373) (lf 123709890928845) (lf 3522875) (lf 6778298373)) (node (lf 1548453) (lf 108203214782563847118798886) (lf 3383707) (lf 1548453))) (node (node (lf 647185) (lf 1646665) (lf 1859795) (lf 13087752250)) (node (lf 981871590655615122) (lf 117112082825364) (lf 141304359002337) (lf 125358553464916)) (node (lf 1400875) (lf 105784551419033653416149022) (lf 3260747) (lf 1400875)) (node (lf 1548349) (lf 7047258153) (lf 13422878792) (lf 1548349))) (node (node (lf 3288604689) (lf 1925325) (lf 2056315) (lf 14362001472)) (node (lf 6375596055) (lf 794711) (lf 3227913) (lf 138553901154406)) (node (lf 4228243495) (lf 12986944728738600452128) (lf 3539301) (lf 4228243495)) (node (lf 35738356244511) (lf 16040943787) (lf 17046683655) (lf 35738356244511)))) (node (node (node (lf 2483101701) (lf 1441187618913386528) (lf 8523735143) (lf 548904)) (node (lf 14295474325) (lf 663631) (lf 1711436585126035516) (lf 16913031292)) (node (lf 2886000675) (lf 68725718605853) (lf 3457321) (lf 2886000675)) (node (lf 1450158) (lf 13134568226422340206660) (lf 3449251) (lf 1450158))) (node (node (lf 1122313) (lf 117111478853765) (lf 974947) (lf 13422362678)) (node (lf 1237129) (lf 1728595) (lf 14093884496544365527102) (lf 15033172047)) (node (lf 1368103) (lf 123709890863261) (lf 3440961) (lf 1368103)) (node (lf 11437512784544503578662) (lf 9076870068535266394310) (lf 3539327) (lf 11437512784544503578662))) (node (node (lf 1187975) (lf 128106595147973) (lf 974951) (lf 117660227125306)) (node (lf 121506572230805) (lf 6376054867) (lf 17249042656) (lf 123159664394326)) (node (lf 102266259726498) (lf 123710025162911) (lf 3244369) (lf 102266259726498)) (node (lf 8389107771) (lf 860233) (lf 14227767303) (lf 8389107771))) (node (node (lf 14026940557) (lf 1925315) (lf 8389615675) (lf 16912449600)) (node (lf 14966579355) (lf 794697) (lf 3244303) (lf 14966579355)) (node (lf 12819226795) (lf 1153045214564942032) (lf 3211631) (lf 12819226795)) (node (lf 69823350956087) (lf 8389501035) (lf 102265050841116) (lf 69823350956087)))) (node (node (node (lf 11074183301) (lf 1614019) (lf 110621361574202983892762670) (lf 1695784)) (node (lf 10537312389) (lf 1712335) (lf 139104127525053) (lf 13893173320)) (node (lf 11476983971) (lf 68725718556701) (lf 3522861) (lf 11476983971)) (node (lf 3691405347) (lf 130307766132933) (lf 3219847) (lf 3691405347))) (node (node (lf 13490069641) (lf 7822338331541218279556) (lf 811059) (lf 14362001462)) (node (lf 50031738724379) (lf 14295916691) (lf 141304358887615) (lf 15435874383)) (node (lf 56628540203047) (lf 139103053717661) (lf 3547567) (lf 56628540203047)) (node (lf 1531963) (lf 1908841) (lf 1105960) (lf 1531963))) (node (node (lf 1433735) (lf 1044949476249747592) (lf 8523800663) (lf 138550948364346)) (node (lf 8117414155484147122316) (lf 118211661586583) (lf 3252619) (lf 139652339056726)) (node (lf 7315365925) (lf 9371954918371161129118) (lf 3318163) (lf 7315365925)) (node (lf 8389107741) (lf 128108608659657) (lf 15033171975) (lf 8389107741))) (node (node (lf 1812127763) (lf 6241787981) (lf 16980599019) (lf 1597519)) (node (lf 1318945) (lf 104576584825608357357961242) (lf 3277079) (lf 1318945)) (node (lf 16040583343) (lf 1153045214430625952) (lf 3342703) (lf 16040583343)) (node (lf 69823216705583) (lf 893029) (lf 109961632350236) (lf 69823216705583))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba237ac18d0421 0x190237bc3cb078a 0xb2a37cc63f05de 0xbbc36646fb846a) (w 0xbc435246fd8d96 0xbdc35146ff8dae 0xeba37fc6ff05de 0x6da380c13f0832)) (q (w 0x1c0e09e83af087e 0x56413bc2770025 0x16942c947058236 0x11b4384c5a30e0f) (w 0x124a386c4930e17 0xcc4250470f88ee 0x13742c7854c8e23 0x9ea389c00104ce))) (q (q (w 0x14f238ac3290676 0x161c2b6471789d6 0x426f84dc8e33 0x136c2cf84f489bb) (w 0x14da26fc00100aa 0x1c762ca871b8b2e 0x1c7e002800d0269 0x14cc290c5af0a41)) (q (w 0x61c09e820f036e 0x16bc2b8420f88c6 0x1c8616284528ae3 0x168a391c5210b21) (w 0x1c9629a85a38b4a 0x57410847278426 0x166a0aec1c10926 0x139427d472989d6)))) (q (q (q (w 0x10fc0dd44e580aa 0x6c227dc463075e 0x2840d8472b83c2 0x162e2c584408e5b) (w 0x1cbe04782bf0599 0xeba398c2bb05c1 0x165c2924733827a 0x1cd619f84a68a4b)) (q (w 0x164239bc2bb05c9 0x165c2ca47398ae2 0x1cf624184528e77 0x15ce2b985970b65) (w 0x14a22d6c5af0b59 0x168c2c044eb89d6 0x1cfe15d82e68a53 0x85a2b1c5650ac5))) (q (q (w 0xcc416645658e4a 0x1d0e19f84a48e83 0xd123a2c3330599 0x167c2a5434584f2) (w 0x1d1e02a826709ea 0x114a3a4c1fd0969 0x7b410743938726 0x1d2e04e82d2841f)) (q (w 0x4a3a6c4cf0ce1 0x15aa327c64f0b8a 0x23c009456b8b2e 0x176435880648e9f) (w 0x1d4e1e2846c8ea3 0x11b2341c6830025 0x113425347558782 0x146e2d2851a889b))))) (q (q (q (q (w 0x14f629e872908d9 0xf2c236871d0429 0x1d5e08d81348e53 0x113c1c6874f059d) (w 0x138e27185008e9f 0x15a2280c2bd0599 0x1d6e2c087598b4a 0xe6a2b4c7070ad1)) (q (w 0xea2383c3830782 0x161c2d4475d846a 0x1d8629e82168ebf 0x1d8e38385690ea9) (w 0x124a3b2c2bf059d 0x85a3b3c471080a 0x11a417347698e3a 0x13a42cc476b848e))) (q (q (w 0x12823b6c56d08da 0x14123b7c28d0516 0x119c17345058b4a 0x5dc03247718576) (w 0xbf417d836e8ee7 0x11fc240827a85fb 0x1dd622782cc86df 0x125a3bbc0970171)) (q (w 0x12923bcc1db080a 0x3c43b9477b83ca 0x12d23b9c1c90396 0xaec166434b8696) (w 0x25c3bfc33f0efb 0x1e0e0fe86788f03 0x826103820900c9 0x197a3c2c1db0dc9)))) (q (q (q (w 0x152c133478783a2 0x1e261c683a68a97 0xe923c5c4170855 0x7f40dc478d846a) (w 0x10f425a478f88c2 0x10d425b47918872 0xc1c1af44b78972 0x1a410a40f781ee)) (q (w 0xf1c381430780d6 0x12e623081f7082e 0x91c3b5844f0775 0x1e5607a80cc8f27) (w 0xe623cbc4710925 0x116c2fa47998706 0x1524133479b88da 0x115423644d989b2))) (q (q (w 0x17fe17a85fe8a93 0x16823cec09b059d 0x7dc108479f8a42 0x1e6c1ec85f28f43) (w 0x8d41ef83a88f37 0xaf416847a38712 0xa441f6827a8f4b 0x1e9619487a48f4f)) (q (w 0x1ea61e1813d0291 0x1eae1cc843b0925 0x124c3d6c7250421 0x634201847703da) (w 0x118c09e81b68f5f 0x91c1ef83ba8f63 0xea23d9c38908d2 0x13842a742398472)))))) (q (q (q (q (q (w 0x153e2ae84e184ce 0x19222aec1d10421 0x8c41d247b588b6 0x144e3ac85128f6f) (w 0x14522a6c54d04cd 0x7b42ae471b8e36 0x14562cb85148f73 0x1eda38dc71b0299)) (q (w 0xefc1e986ed081a 0x1a6c364836f0892 0x11f431682f50d5a 0x13a6274851686df) (w 0xdbc28bc45b08d9 0x139c2ca847d0c92 0x7b4324436f8a6e 0x19e424186610422))) (q (q (w 0x19840e8836f08fa 0x64423e86790906 0xdbe23e862d0cf2 0x112c273c09d0599) (w 0x1a6c1b786d50e2a 0x1a6e23e86c908fe 0x15b227ac4f500a9 0x14a4219456d8ebe)) (q (w 0x1d7e22783bc8e2b 0x6c23dbc1d50e1d 0xb323ddc2cf08a2 0x111416547bd867e) (w 0x1ea428983988f7f 0x99a1e1c3830786 0xc0c3d345138aa6 0x112c11184a50946)))) (q (q (q (w 0x11941c884528aa7 0x13be2c784ee8f4f 0x10c42ca85970b05 0x150e2c785428b2b) (w 0x36a2cbc4710969 0x171403247c1818a 0x1f0e05282e48b8b 0x10ca3e2c3d908d9)) (q (w 0x110c26447c78556 0xf742e744c98996 0xc0417044cb8b7e 0x2bc17247c98606) (w 0x1f3605281ba8f97 0x1f3e22c845b0c7d 0x1f4617982ed0dad 0xec23dac4550f69))) (q (q (w 0x15ec27c42db85b6 0x15ee01b80b889f3 0x1f4e234824705d1 0xba23eac4710929) (w 0x1312171c2e3088a 0x167428342e98842 0xbcc352450789e6 0x141c02a47d785ea)) (q (w 0x1f66209842a8a0f 0x17123edc3d90a91 0x16b42c845c58ca6 0x1f7e24581c68fbb) (w 0x14aa2c5c5af0b15 0x14fc297452b8b5e 0x166438c839c8a5f 0x626d80008b5f))))) (q (q (q (q (w 0xeda26dc4f900a9 0x3da27cc469048e 0x88412540f78546 0x92611082488497) (w 0xd72126c2210499 0xa8c1b0435d8546 0x109e152842686c3 0xb1a120c21f0481)) (q (w 0xa8c1af42c78446 0x1bf63e886fc86bf 0x10920a2c0330289 0xc40594425854a) (w 0xad614f82b48167 0x2aa11fc21f047d 0xa5c15840ab8052 0x91601682448563))) (q (q (w 0x8b201dc0270075 0xa6c1a7422d8432 0x107e14e841e869f 0x50a0a0c02b0281) (w 0x6743c741438056 0x1e3e1e087988e33 0x1d52380c4630e01 0x11a43c9475588ae)) (q (w 0x83e0e8820e8f27 0x1eba3a7c2250e9d 0x13dc02a479983b6 0x156279805489ef) (w 0xbfa133c55104cd 0x163422042ff8ab6 0x13ce2c385748883 0x14b22a8c5870b09)))) (q (q (q (w 0x1694220452d8b4a 0x147e29f851e8883 0x15228cc53f0a31 0x167c2a040558b3a) (w 0x62cf80008a7f 0x14322a0c59f0a95 0x157c2a2450d8b1e 0x99e2af82668a8b)) (q (w 0x140a278c53109e1 0x14c428845038a62 0x89611280128a23 0x4a10fc21f0025) (w 0x88c009426b84d6 0x88611080128447 0x4a13ac2750025 0x186400945318cfe))) (q (q (w 0x156e34780128a97 0x4a2afc5fd0025 0x1a1c00945758d26 0x161e33280128b0b) (w 0x4a2c6c6350025 0x1a2c009458f8d2e 0x3e007827a8027 0x9ea003c00704f5)) (q (w 0x173413d40118022 0xa6410d824484f7 0x92e150824a848b 0x932124c2a10491) (w 0xd4110424d8542 0xa662e985308443 0x152a13dc5d504f5 0x17942ad45318b7e))))))) (q (q (q (q (q (q (w 0x156e2dd855e8a97 0x16122afc5e90ae9 0x176434145758bba 0x161e2e485868b0b) (w 0x163a2c6c5c30b19 0x1784009458f8bda 0x83e0ce820e8027 0x16122cec21f05a1)) (q (w 0x32c13a459f801e 0x16ee22882d08b4b 0x2222e6c1ab0395 0x6b415f80ad0192) (w 0x3261fd8626815b 0x169624685a50391 0x92a2eac38b08a5 0x176617182e508d2))) (q (q (w 0x1b7a2fec2ef0d69 0x1ae230cc6e705de 0x1ae231ac69f05ee 0xe3c1f846658bfa) (w 0xfdc3a3467f8842 0x112c1664683830a 0x3cc04180b28d0f 0x1b841e9862481e7)) (q (w 0x119421083b68d17 0x1a4e23081b68d1f 0x10ca34bc12d0299 0x62c219469f831a) (w 0x167e008859e8f5f 0x1f46008800f0ab5 0x1f86008800f0c9d 0x15723f1c293081d)))) (q (q (q (w 0x113c170455d830e 0x1f9e12182e28fcb 0xb0416180110445 0xb9617182e5006a) (w 0x161a3f4c1a70b1d 0x1fae008800f000e 0x6260c4804302cd 0x1f82175c75f05d5)) (q (w 0x474229475f800e 0x117420b84b28fc3 0xd2e22f834a88bb 0x5141f48119074d) (w 0x1ecc1db817d084e 0x109a3f6c2470712 0x1fbe1db83bb02fa 0x16323adc75b0859))) (q (q (w 0x18ec0088007001e 0x1fc609683988b1b 0x1fce23c81f10695 0x1fd60fc81fb09ed) (w 0x1f4212dc2a704b5 0xef436047d1800e 0x1fae33587ea8fef 0x167a3fcc1e70949)) (q (w 0x102c253459f800e 0x4dc1dc47fb88fe 0x1ff61cc81490702 0x1ffe11883df0749) (w 0xe62100c2010969 0x14c21c2c3f5070a 0x187c0038011001e 0xe74114854087eb))))) (q (q (q (q (w 0x106c2594801870a 0x5320ffc47903fe 0x3ac25a48038252 0x3bc100480581d2) (w 0xf7c3f6420188f2 0x62c21647ed88d2 0x20260c5814a900f 0x10b2405c12d0291)) (q (w 0x4b41c2480d87fe 0x88c1128452901f 0xa5c14e84309023 0x1d363a686789027) (w 0x135240ac1e70bf1 0x2066254881786c6 0x52a40dc1f10ab9 0x206a40ec149002e))) (q (q (w 0x11b440fc59b0e2e 0x74c08382129043 0x4ae095839883a7 0x816102820309e9) (w 0x1292411c43708d9 0x1ac42cf482586de 0x14dc39d85488b3f 0xd2425a48279036)) (q (w 0x1c007858e9053 0x1502415c6c50022 0xe161c2880107fa 0x5221fec1430295) (w 0x114a094c1290272 0x1c7410848018582 0x20be2018492905b 0x20c61c483df074d)))) (q (q (q (w 0x20ba095c3870255 0x153c191438783ae 0x153e0ce87b08647 0x168c1c3c477070d) (w 0x7e4108482f8b26 0x107c21841838306 0x39607281c29067 0x5ae0b8816b0291)) (q (w 0x20d604f80910b09 0x3960f780e50425 0x7be35282470dad 0x20de16281a908a5) (w 0xf9c06085030a25 0x512060c1c10386 0x10143f8450382fa 0x20ee2a884329073))) (q (q (w 0x1e5c294c5290859 0x15962b28496907b 0x8d41d4844f059d 0x8b429f84ec907f) (w 0x95400c82f30076 0x67c0d0800084ab 0x210e1ff83c29083 0x12ca422c12d0316)) (q (w 0x40c1094847887a 0xe8c253484983ea 0x1144166484b85a2 0x1c6e38d8216909b) (w 0x213e05283490bb1 0x214615583db0861 0x1e72429c023047d 0xca41664855846e)))))) (q (q (q (q (q (w 0x21661c7845290af 0xb2a42dc0a505c5 0x214c1d2485d8576 0x214e09381b0874b) (w 0x124a42fc1db0421 0x1a0c3a3847388e6 0xfdc2394683830a 0x11ce21d849087ef)) (q (w 0x1f3238ac715092d 0x4243a347cd9082 0x84410b884903e6 0x218623a84949093) (w 0x137a3a2c0a10e89 0x11b209cc13b0272 0x10ca26fc4570792 0x13e2035c06b00da))) (q (q (w 0x218e1c487b30a06 0xe62432c50d09ed 0x1c243cb48678ad2 0xc5e18b88608e13) (w 0xb1616280810615 0x200624384671001 0x1252300c6010fa1 0x6740ea87b10f3e)) (q (w 0xa9415184c28fa3 0x13d41a684b490c3 0x562102c461040a 0x24c10f486982ee) (w 0x19d2435c2cd0596 0x634336486d831a 0x1d9e0ed876690df 0x120c0d281e30391)))) (q (q (q (w 0x21ce201879690e3 0xb3c166828b0481 0xe5c2b6849690eb 0xb3c1668227061a) (w 0x21de2d184968adb 0x1242124c0350491 0x102c251487987f6 0x1c4037842e90f7)) (q (w 0x169443481ca885f 0x6b4006800504f2 0xc141af40cb8196 0xa1c15a430581fa) (w 0x169609a81b0856b 0x83e0f1820f0cc1 0x1f4623b81ed0fa1 0x522434c235059d))) (q (q (w 0x92a43ec3c70322 0xd4126424b806a 0x23e04780ac849b 0x1a3a056c6530ebd) (w 0x121433f468f871e 0x1d7e05088348cff 0x32a3ffc3890ffd 0xf7c43140cb891a)) (q (w 0x1c0e2318702906b 0x1a0a09cc02b0271 0x16c0cc4683832a 0x121c0564197832e) (w 0x1d020ccc489090a 0x2406547418576 0x218e06380de8197 0x1ec21eac3d50d2d))))) (q (q (q (q (w 0x141c08546978f22 0xc6618c84968a0f 0x21fe37681f70c85 0x2340f081130f81) (w 0x1f2e16187ca8f83 0x7223efc3ed0fbd 0x1732440c48d018e 0x4c40d845cd8916)) (q (w 0x221606380dc9107 0x16ea2e6c1550b99 0xce441245bb847a 0x1d6e20b875a904b) (w 0xb3a1a5c7dd0695 0x10dc3e248878046 0xf642b5873b0732 0x129c206858c9113))) (q (q (w 0xd12445c4830ff6 0x7f4349434584de 0x37c03a80488d27 0x10d424940df81b6) (w 0x113622681b0911b 0xa4625182910949 0x1522447c4830e85 0x10dc0db47098e12)) (q (w 0xf4c3674891887e 0x10e40da48938c42 0x1d6c3c741b5837a 0xd041968010837b) (w 0x1c8e391846c8873 0x1e5a175c46905d5 0x1332392c7a10e4a 0x6660f581ed0332)))) (q (q (q (w 0x1d6e1e0876d0f1d 0x1b0409b80a505d5 0xa943d881b70372 0x1a4a175c2a10546) (w 0x4f43fb4693833a 0x112415082a5026e 0x4f40da44438886 0x42608484e48edb)) (q (w 0xef23c7c1eb0421 0x1b0423487e58fca 0x2940da8137027a 0xa8415182a505c6) (w 0x9a415281988fef 0x1cec23641998546 0x2184244820a912b 0x18415182a50992))) (q (q (w 0x47c0a2486180c6 0x4cc15f8222912f 0x13bc01d48998262 0xcc417686b09137) (w 0x82c35a81e3094a 0x133c43084c908ce 0x18c03082a3054a 0xbcc358406188fa)) (q (w 0x66c0d8809d00c7 0x9a40ce80ad03c6 0x2186362827304e2 0xe2400c839b0d79) (w 0x119408183bd0272 0x6cc3608215060e 0x5240a68137027a 0x14643ac8861024e)))))))) (q (q (q (q (q (q (q (w 0x11b42cd85930e2e 0xa54152843f0342 0x6441ec867d0542 0xbac33241b388b6) (w 0x116c03086b90366 0x119c2fe41b38d8a 0x18435c81b30332 0x164423640618d8a)) (q (w 0xf6439180608333 0x116c3e2406188b6 0xbb43fb86b48367 0xa8c1bc83310d62) (w 0x1c5c10a80ff053e 0x164429081910b36 0x6da14fc1f70366 0x223c2218653033a))) (q (q (w 0xa8622d81e70e86 0xaec151c09d059d 0x199435e82a5846a 0x180408387290c6a) (w 0x9c413982690542 0x18c35c845b0322 0x135439186b903ee 0x116c03086c9053e)) (q (w 0x19ac31d86c507b2 0x18e0c5821080c3 0x125a134c19110bd 0x1d1a138c4010642) (w 0x7d413f807108ea 0x85c1fb849303e6 0x76c42f84970866 0x19f42e882950806)))) (q (q (q (w 0x168c2cd871707b2 0x1f142cc85510b26 0x644030863b08b6 0x100424b40618cd6) (w 0x186030861e84e7 0x20f214ac4570e19 0x145a14fc18d0806 0xbae39d82a18796)) (q (w 0x39424a82fb0d05 0x1c5c2d181c30422 0x1b421843078a56 0x17460f682108887) (w 0x18022fec18d0f71 0x187e19f83290676 0x183419e832b1055 0x8d416946358da6))) (q (q (w 0x18f419f85f48c77 0xf3c3f846538c8e 0xf3c1cc466587fe 0x199621b86648cd7) (w 0x19f616580210599 0x1dca032c06100c9 0x1842a946b180c2 0x82603082088aa7)) (q (w 0xb92008c0610021 0x18400742e580c2 0x1e0308006801f 0xb4a030c0610871) (w 0x183a21cc227061a 0x180a35ac6e70672 0x1d0a35cc6cd0672 0xfa413d46bd8d36))))) (q (q (q (q (w 0x1b1611b82d28d83 0x157a364c38d08a5 0x1c8e0078011000e 0x1dce0078011043d) (w 0x8f411d87f784f6 0x1c00880128477 0x442ba483d801e 0x114a430c007001e)) (q (w 0x7940e4489d8586 0x102c2068860913f 0xe2411a878d0f4a 0xb2430f86348f4b) (w 0x218619d883c8c6b 0xeaa450c4850ba9 0xe3c1de48a38816 0x118431848a58842))) (q (q (w 0x14a424948a78cf2 0x22a601f80648a53 0x192455c5d50475 0x61410841118222) (w 0x1214174418583e6 0x1e7611e879c85d3 0x22b624284870021 0x2162044c0c50111)) (q (w 0x18406d48af88fe 0x18143f985f680c3 0x40408284f68fe7 0x22ce40d865e9163) (w 0x180a45ac1cf00c5 0x61c10b48b785e6 0x40408284e49173 0xc5c1fb88b90a26)))) (q (q (q (w 0x77c3ea48bb83ba 0x4cc2c348bd8636 0xbc45448bf8262 0x1a603485069153) (w 0x844109818f0a0d 0x1e6c3ee87f29183 0x4cc09880128fbb 0x10ec25583ae8fe7)) (q (w 0x4360868110875f 0x21da088c2230b39 0x84a255c59307f6 0x16b438b84b506ca) (w 0x15ea1b2c5910b36 0x180a2bdc14d01fe 0x76445c459d8c3e 0x1b2a43bc1070c3f))) (q (q (w 0xbbc31148c385de 0x231e177866e918b 0x4c411a87650b0d 0xbcc33647658266) (w 0x207e40f84de9193 0xb32182c3050391 0xb2415d88af0b3a 0xf4c3d286d88b3b)) (q (w 0x11b436d86a3077e 0x15d23d2c2f705de 0x4cc09882cf057e 0x1a8c1e986d9046a) (w 0x15d617b82ef08da 0xb1a465c2f30da1 0x168c43948cd8612 0x14540a648cf8b26)))))) (q (q (q (q (q (w 0x20a623c882891a3 0x1ef2469c38b07e1 0x221c43a48d5812e 0x2261618088910f) (w 0x136e26d818f1039 0x2ac27e84ff1082 0xa7420e821b069a 0xec40d087910052)) (q (w 0x1ec43b687031122 0x16b42b88521027a 0xd362cd85190b22 0x18ba420c8bf0361) (w 0xd3245fc1f703e2 0x1a5a1a6c3c903ee 0x1a8234bc5210b5a 0xa4c02448d785ee))) (q (q (w 0x246cc0e1094e 0x2ac27e84ff09b6 0x67c0d080ef083a 0x1ec434b876d0e06) (w 0x15c429081f7027a 0x67e0d2873c81df 0x1a5c3b6889105b5 0x15c4290813d0792)) (q (w 0x1c603885068343 0xeec1db81190a05 0x166c38b826885b7 0x6b40578088883b) (w 0x7600e82408113 0x219a120c4d50e85 0xac0da44db8876 0x1c9c3ea40298052)))) (q (q (q (w 0x40e081810889fb 0x84a084c1dd09f9 0x13f62cd871703b2 0x13fe0c381d90421) (w 0x1a5e0c781050429 0x1c9e2cd871709fd 0x22239ec32910c1 0xbcc31e40898116)) (q (w 0x3dc22883048117 0x1f9207bc7d30ed6 0x1e4425983490826 0x6d40dc8137087a) (w 0xd3426f41b588d2 0xd3605281b4860b 0x163a3a1c2470fa6 0x6c4098813304d2))) (q (q (w 0x163e04a8089034a 0x6e23f2c81d0075 0x1f0e0cd84510f86 0x1b42430c7ed11ad) (w 0x3dc46b4867860a 0x14843c881b9014a 0x120c23685910b5a 0x16b4290874281ef)) (q (w 0x3dc1a488d70e87 0x3de236859103ee 0x2941a487d311ad 0x195423c8719096a) (w 0x164429085ad01ee 0x79c430889308da 0x3de16a886703ee 0x1b4c0fb841d0f89))))) (q (q (q (q (w 0x3de04582f301ee 0x1882223c4470f85 0x1bf407b879185e6 0x1c5c30f40f7916e) (w 0x218443348b78b36 0x22dc23642d585aa 0x1bf416a889310c3 0x3dc045810705e6)) (q (w 0x3de42381b68117 0x1a4a045c08b0f21 0x192c33a82d5827a 0x2bc04485d90ed6) (w 0x1fe23c8c5c90586 0x22c464484789aa 0x2943f383b08117 0x4f41e4876d1122))) (q (q (w 0x13ec121885a8edb 0x1f9e09e83c90766 0x16d427584f30971 0x7dc20b84b70b6e) (w 0xf1c1d7845c8973 0x16cc29384f3027a 0x6b439043af8a4a 0xebc2b98702835b)) (q (w 0x117620b83c708ba 0xebc22e843d0f61 0x3d607a80ce875f 0x8d422ec2f70c6d) (w 0xf4c23644f3859e 0x149e17b861a8a4b 0xd922b9c2cf046a 0x16421b2c47103ee)))) (q (q (q (w 0x7dc18284df0342 0x16d604e84f2860b 0x16d432183d310c1 0x1e0415d85f5020e) (w 0x1f0c41485f68b6b 0x167429085ad034a 0x182c04e859108d2 0x1f122cec7810f36)) (q (w 0x7dc182859d0e4e 0x8322cec08b0b6a 0x2742b9420d80b6 0x13f43aa45b58576) (w 0x13f608385b50c4e 0x69c29882370a4d 0x18a423488af0352 0xb3c3c085f309fa))) (q (q (w 0xb34194833b07ea 0x18440fb82bb013a 0x225227ec08b0b3a 0x1f5432185a707a6) (w 0xb3418681db09e6 0x13ce15d8647013a 0x22ca2c7c1e10b1d 0x1c5c2c7859d84d2)) (q (w 0x163e3e281f70b36 0x16d637487670ddd 0xd363b582470699 0x78439688870b6a) (w 0xaec04e81f7034a 0x168c2c885ad0a42 0x166c38b859d0b26 0x163c3e2830503ee))))))) (q (q (q (q (q (q (w 0x16760ed83648b1f 0x163e2c7860d0f36 0x426083831b0211 0x91c2dac2f70d55) (w 0xa2c415830105c2 0x11a416682cf068a 0x34408486ef013a 0x13cc0fb83050b1e)) (q (w 0xd1627e808b0576 0x1014234875b0c51 0x8c298811d08a6 0x784245872d024e) (w 0x47615d8089034a 0x16b430d834d0c51 0x168417b87550a42 0x184c0ea87d506ca))) (q (q (w 0xfd42b98627023a 0xb3c19e832b061a 0x42404e85f3059a 0xd14308862b03ee) (w 0x47604582bb09fa 0xd1608e82ef0c7d 0x1f740e982ef0cad 0x13ce26a888e83a7)) (q (w 0x13cc27f82ef0c09 0x112c42344f383c6 0x13cc0e988d5067e 0x2743d2859b0e2e) (w 0x7dc08e808b060a 0xd2c30241d3868a 0x74c46243458f36 0x16742ba41d3823a)))) (q (q (q (w 0xd2e0d281e10e5a 0xd942ba87a30dfd 0xd2e1a5865703aa 0x1b641e9859d08d9) (w 0x27436d86dd0696 0x4241a24305860a 0xbbc36e830508e2 0x74c46286f903ee)) (q (w 0x72a084c08b023a 0x90207ac1c701ea 0x34446a844b102a 0x1e8c08c87b2823b) (w 0xf4c3338673106a 0x137c236867505ee 0x1d0c44341d38c2a 0x1db442081b10cea))) (q (q (w 0x165c1a48791088e 0x15c429082bb012e 0x54c38242418b5a 0x122c0d881c70046) (w 0x7f43258089034a 0x1fac0e7824103d6 0xc3419e832b0faa 0x164c2d182cd059e)) (q (w 0x18c415d81d30b22 0x19dc04b86150b92 0x424045811d118e 0x2bc1af85d8823b) (w 0x17243b28841011e 0x9060d2809d0576 0x1d641a687070ce9 0x16442c985210b5a))))) (q (q (q (q (w 0x19cc43a83d308da 0x6c409380230482 0xb3c1138631034a 0x199a182c2bb013a) (w 0xd1611a833d85ee 0xb3419481e30609 0x1762182c2bb013a 0x2941a486750fa6)) (q (w 0x67438c84b50f62 0x16b4182864b08f2 0xf4c23685910a42 0x172431883450ce6) (w 0xc1615d809d059e 0x1d5a1a2c84f0969 0x6c40e380230482 0x7f432581e3034a))) (q (q (w 0x1fac23f830503d6 0xb3416783290676 0x185431882bb013a 0x424463808b0212) (w 0x164c2d188bc8483 0x231c2fc867703a6 0x424045811d0482 0x68428c80ee8117)) (q (w 0xf2426f85910b36 0x1fb43eb40ef83ee 0x6d2084c6cd0dfa 0x16b429080a505be) (w 0x4b42bd8214823b 0x7dc08e81b5830e 0x3cc07c889e823b 0x181c32c80850166)))) (q (q (q (w 0x7dc27f881b036a 0x47422584510c82 0x16442cd87170a32 0x424370868b08da) (w 0x189433880ef0dc6 0x1adc34485df0c82 0x1c9c23640858116 0x181c084868b0167)) (q (w 0x1b8c0fb8085012a 0x1904312867101de 0x22c35b86890bbe 0x7dc1a687d6810b) (w 0x11b42c885ad0a42 0x42434586fd0ce2 0x1b3407786e3010a 0x177c32086250ce2))) (q (q (w 0x21604586b70d12 0x165c1a487430fad 0x9a40fb85330b5a 0x189407786e303ee) (w 0x1b9435b86890bbe 0x190404286cd0dfa 0x12e2042c08b0ce2 0x1962077c1f7075e)) (q (w 0x206c30388b5111e 0x11b42cd871709fe 0x7dc33883d909aa 0x19c404286250c82) (w 0x100c39240858116 0x1b94312818703b6 0x22c3208671010a 0xa7414d84b6810b)))))) (q (q (q (q (q (w 0xffc155869e8117 0xaf442b40f9879a 0x4761c588a28213 0x168c3ea830d0599) (w 0x15dc41941b58b62 0x90609e887c83a7 0x1b5214dc09b0e9d 0xb7e04286e705e6)) (q (w 0xc160f384d50d79 0x1eec1a5c899059d 0xf4c28b434d846a 0xd341d7c6ed06cb) (w 0x2742f882f70d5a 0x1e8a1e6c107116e 0xebc1a5c2350696 0x14dc39d82f70d5a))) (q (q (w 0xf3410786f10c3e 0x274182860f020e 0x19242f8862d05be 0x83e04286790dce) (w 0x1ab2182c77d0c31 0x186417b82bb10d2 0x12ac23643af8dce 0xebc376862d07a6)) (q (w 0x1bcc16f81db013a 0x83e0428679041e 0x274107830d0609 0x2212042c08505be) (w 0x120c3bd420f865a 0xc16278855885bf 0xf521d7c40d094d 0xd041d743cd830e)))) (q (q (q (w 0x5940a781c6875f 0xf56254808482cb 0x1732255c1310f11 0x7842f940d781ae) (w 0xffc0de44b78c26 0x46c0e341bd825a 0x12e631585310906 0x21ca189c3130929)) (q (w 0xc240e544f383b6 0xc26241819f01ea 0x162a27ec18d1019 0x76c14f41a38346) (w 0x6f61e381bc853f 0x60c10980eb1181 0x9c015814a8307 0x15ce08b8140878f))) (q (q (w 0x104c3fe45758382 0x64409684fd07fe 0x14dc28a85350eb2 0x15de1e785390aa2) (w 0xb7a1fec80307f9 0x2042d242df8672 0x72c07a8005001a 0x20620783ed034a)) (q (w 0x15ee01d83050561 0xa7a2c5c8950b05 0x191a14fc417078a 0x3be14f862b01de) (w 0x1f142c985a309e5 0x1a60138068853f 0x3241e581db0e19 0x186a064c4710c4e))))) (q (q (q (q (w 0xbb417a86230fda 0xa7c31480c90b1f 0x12d2064c0ef0952 0x166c2d687170306) (w 0xbb436e41838b22 0x16760fb8646853f 0xdf417c8289068d 0x13942b0834f06f6)) (q (w 0xb24068869705da 0x3fc36185eb06c6 0x1d0c14f42898692 0xd1e17a86aa85f3) (w 0x12d41a4864705f2 0xf6423685910b5a 0xffc21d87f085f3 0x11b42c9875905f2))) (q (q (w 0x20c41a342f987b2 0x10cc0a683f3024e 0x106c144807100d2 0xd8c25984b5100a) (w 0x16b436185eb07aa 0x16642a885190b22 0x166c38b8191042a 0x1a2144c3d908da)) (q (w 0x6e40a6813b01ce 0x6c43238127036e 0x6940ec860d012a 0xa2421e84790cbe) (w 0x8540e782f90dd6 0xf541b1859d0422 0x1bbc36184a909a6 0x1644290819101de)))) (q (q (q (w 0x11b42cd85190e2e 0x326064862b07b2 0x1bd2077c15f0299 0x1eb4279415f8e2e) (w 0x166a144c1db031a 0x41410b415f82be 0xbfa0cac19505f3 0x58215cc2b9062a)) (q (w 0xac217fc1b1024e 0xc5621684310502 0x6440a5c3d90295 0xd3e013802b0b7a) (w 0xec43f80170709 0x19141fe82b90fda 0xc5420b84ad095e 0x64431984a90c6e))) (q (q (w 0x143427784f50c22 0x7e402a85550fea 0x7dc31c85c103f6 0xd8c176863f05ea) (w 0x166c28c873b07aa 0x16642a885930eb2 0x21c405d83d908da 0x7ac0f8862f0c22)) (q (w 0x1c5c30f810503ee 0x18441ec846d0b36 0x1f8a00bc0c903ee 0x129c44580e10fbe) (w 0x44c19c8483012a 0x6942fa81e51102 0x7dc00b862f00ab 0x3241ea81eb03e2))))))))) (q (q (q (q (q (q (q (q (w 0x2ee0af846c802f 0x225a0afc53d0421 0xa3c00e417582ea 0x7e623288a4803b) (w 0x1cf20fdc46505d1 0x794107428f8662 0xae622b875a841f 0xc22038c29700e1)) (q (w 0x117c0d042e9834a 0xc261fd88888343 0xba20dec18b0379 0x118c3f342e983c6) (w 0x76400b86f4870b 0x106c09d80f687fb 0x184207bc5ad0a42 0x189a20dc46d07b2))) (q (q (w 0xf141ec86290b1e 0x14dc39d846d0796 0x1a4a1fec4a907fa 0x117e0ce84790aea) (w 0x138c0e1807f0155 0x7fc22f82010a1e 0x2ae0ce84790e32 0x6c061820d11b1)) (q (w 0x25407081b101b6 0x30e0f28483034a 0x17d4089833900aa 0x3241fe83d50952) (w 0x1a4077843280ab 0x10f40dc40ef80e2 0x3bc073c0e7100a 0xa40458211042a)))) (q (q (q (w 0x3dc38b85190aa2 0x166c2cc85210b5a 0xa61ec85490b22 0xf541b1801700aa) (w 0x113202ac19107fa 0x10cc0a683f3024e 0x73c0388069012a 0x60c0ff821501d6)) (q (w 0x1c5c28c8551096a 0x166c2cc84790b5a 0x18bc19c83d90b22 0x17d42e086390836) (w 0xf541b180170192 0xa402a819107fa 0xf541b180170322 0xff42f9802987fa))) (q (q (w 0x6c400d84b880ab 0x25406187c101c2 0xce4089848f034a 0x324014805503ca) (w 0x184a02ac4a907aa 0x5c0c6821103a2 0x2aa061c0550052 0x106c1e2861303a2)) (q (w 0x16b439d82ed08da 0x14cc29b85210a56 0x5c01480550186 0x1154064401788aa) (w 0x1c00888108053 0x21e04388cc80ab 0x8608e80210361 0x15fa055c1d9042d))))) (q (q (q (q (w 0xa1406040c38a22 0x32611d82ca8183 0xb4a075c023043d 0x1b12077c23d0136) (w 0xa6c41f409b8136 0x19f443541838eba 0x11e41a2871883ff 0x8ea100c5ad0a42)) (q (w 0x784396420d891a 0xa6e24585d4847b 0xd1620483f90a25 0x69411e430f861e) (w 0x11fc24080c8847b 0xfb40e540c98896 0xff61a4844687f3 0xe46227839103fd))) (q (q (w 0x19f4165822f0fed 0x120c0f184a68813 0xf5622a83d48837 0x111e0fb80170c79) (w 0x53409d80e700d1 0x4b40c38149042a 0x113604583d308aa 0x2ee22a83cb0175)) (q (w 0x5c22381d90d9e 0xd8c226863c88bf 0x148422f844707aa 0x146438b85910b5a) (w 0x11541e9846d0b36 0x5c31080170d9e 0xe961d283a6888f 0x1e1a226c1db0c55)))) (q (q (q (w 0x122c1fc445f83b6 0xc4e23a831287f3 0x1d1a139c31d04e5 0x6c218ec6850bb6) (w 0x27e04f84638266 0xc72256c4030859 0xcdc372431d8d66 0xf3c40544af8c1a)) (q (w 0x12e600780548967 0x12e2271c4cf1049 0x5e421244b984f6 0x7b4323417987de) (w 0x10962c184fc87df 0x13ce32c81ed0c81 0x82a078c0f10415 0xfec2b2450d82fe))) (q (q (w 0x168c299815c8a23 0x76c29185210a5a 0x9fc191415d88ee 0xc8e15e84b884ff) (w 0x1d4a289c32b10c5 0x60442f452388ae 0xaec3a2418183e6 0x166c18385928a5b)) (q (w 0x75423b846d0b22 0x15862428858860f 0x1d522bac8ad0fc1 0x15fe38387590b26) (w 0x152e2af83c10a95 0x117c33b81d70c95 0x136e26d870c88bf 0x212a2c7c1310445)))))) (q (q (q (q (q (w 0x2841d787fb0646 0xb4a191c1e70e5a 0x4cc2c7459d851a 0x169620287aa8b1f) (w 0xb6a2a7c1ed0a9d 0x4b430a45b188ca 0x101438745b78ce6 0x173633986770c96)) (q (w 0x12ca30cc45b0e19 0x122c07a44b38316 0x1cec332846c8cfb 0x1292345c3cf0ad6) (w 0x120c25246978e9a 0x9b413c840e8d3f 0x5640bb81c88d7b 0x56e224838b02b6))) (q (q (w 0x55a362c3cb08d9 0x46c0abc1c502ee 0x1520e2c67f03f6 0x47440083ab081a) (w 0x2ae08380aa80ab 0x84410981010d05 0x106403846f5862e 0x7fa37cc42d0866)) (q (w 0x11a415d8453034e 0x1c1e39d87da8e0b 0x125a2abc5430aad 0x212387c40303be) (w 0xaec2b64721914e 0x836245820c8adb 0x802245c1e10bf1 0x1514287472583fa)))) (q (q (q (w 0xe72287c143045a 0xa0e20381670506 0x42416684450971 0x87c11182ca880f) (w 0x9ec0088007001e 0xf2c2d7846c84f7 0xffc31685af825a 0x1bb422c82d3044e)) (q (w 0xb4c11a87410dbe 0x189a393c331013a 0x19d2396c3d90796 0x19cc3188615108a) (w 0x4440d781248e7b 0x78c105805f02f6 0xfb411b82bf0eea 0x13142618359094a))) (q (q (w 0x1144203871107d2 0x111426782d3045e 0x2743938331059a 0x8bc3b941258d36) (w 0x1a0c17c417b846e 0xfdc18b82710e8e 0x6bc0fa86f4835f 0xb9a105c18504e2)) (q (w 0xe4a173c2c3015e 0x95c173821f034e 0xaec42a809d059e 0xd6c2c3817b115a) (w 0x1724233873105ce 0xb3c117825710aa 0x21e217cc2bb013a 0x11c423685930b46))))) (q (q (q (q (w 0x18c422d82f90cf2 0x27416782350ce6 0xbe61df830d0576 0x25c1c9c2bb10d1) (w 0xbbc17b866f0cce 0x91c347872087db 0x115c2db87628d07 0x89c0bd86830cea)) (q (w 0xb34167832b05f2 0x19bc33386730576 0x172417782f707da 0xbe6050867706c6) (w 0x15e21f6c4650ac1 0xbe446445799136 0x1d6409685a485f3 0x5bc03446838b46))) (q (q (w 0x8440a4814d01d2 0x124a034c5190e2e 0x9fa0b7c495061e 0x125c219847506d6) (w 0x168c20183f70e1a 0x11b42cc85510b26 0xc3e1fd870884ff 0x1b8a1b5c86d0e51)) (q (w 0x5c37884e305e6 0x6c422887bd0da2 0x1bbc0f38675012a 0x51c432857289c7) (w 0x704072816900de 0x14bc2e88213036e 0x67422d871709d6 0x10a42e8406f83da)))) (q (q (q (w 0x51e23b81d50926 0x150428587c50281 0xbec0b6811707ce 0x14cc29581c30382) (w 0x7b40ce81b7028e 0x16ac2498495050a 0x75422d846d00de 0x34c060411788ee)) (q (w 0x1c3424a807f05f6 0x6e40e180e50426 0x14ac38b806f0b46 0x16442cd85930a42) (w 0x7540f6819d08b6 0x168c387406f88ee 0x1c2203fc46d0b26 0x11fc39140c183be))) (q (q (w 0x21ec39140d38902 0x34e19a832701a6 0x3da072c4790e91 0x100c3d740f78406) (w 0x51e17586e88283 0xb4c11385af0c51 0x5a6198864508b6 0x8ec1f1840b0955)) (q (w 0xb4c084855f046a 0xcc404e872f01de 0x1c742fe416d8dd2 0x80e1ec86288383) (w 0x116c101853d0bf9 0x80e32e86750c8a 0x76c45c80ab04fd 0x64435f86910592))))))) (q (q (q (q (q (q (w 0x1f142cd871707b2 0x19d4322845b0c52 0x9cc1898848850b 0xa1436881db07ee) (w 0x166c38b85930b46 0x18a40c8845b0f8a 0x179c34886bf0c8a 0x77410542858cea)) (q (w 0x164c2d1859b0e2e 0x150403881d28417 0xfdc139831303ea 0x5c0318185042e) (w 0x168c2a8820b03b6 0x166c2c985990e2e 0x1a442f387c507b2 0xa14322845b0d7e))) (q (q (w 0x19d431481910cea 0x76c13f88b883a7 0xf642cd820b0e2e 0x1a442f381910f8a) (w 0x19d4322845b0d7e 0x22ea0e9c62903a6 0x5a437442858302 0x1b44296846b0646)) (q (w 0x106c37883f3002e 0x25416f8339099e 0x1bbc2418675034a 0x182a0b4c20303a6) (w 0x19d40b482df83b2 0xbac46586e285d7 0xc8e0ec867485f7 0x144c063801b01bd)))) (q (q (q (w 0x96c35443e784da 0x10cc1268037044e 0xaec0a6839d01f2 0xf8428c87590aa2) (w 0x164c2cc85750c52 0xa8443684bd0b36 0x1ba437b84d50abe 0x37c3fd87df018a)) (q (w 0xbac37181a50e46 0xf9c09383f30d3e 0x19d404a864509c6 0xbec191860b0836) (w 0x80c0e986ef03c6 0x384103810c84b7 0x96c3ef801b09aa 0x138c1f3859d0e46))) (q (q (w 0x106c191860b012a 0x78c0d285e90d3e 0xbac10181d30dde 0xcfc16f425b85f6) (w 0x1bbc33a82fb04b6 0xd340a3425b83a6 0x64435482170a6e 0x19142f4862905ee)) (q (w 0x182c083825b03c6 0xcc43718675067e 0x51e0e986ef0406 0x1f7c37481eb06d5) (w 0x116c33a81a50816 0x74c37781e30c8a 0x5542af42df8406 0x51c051809301ea))))) (q (q (q (q (w 0xca419d833f0e46 0x1bbc24181e3034a 0x103a051c20303a6 0x120c0d281b11096) (w 0x27415e841b03c6 0x28c20d82df0e46 0x51e0e986ef0406 0x1ba443687690541)) (q (w 0x19d43228147081a 0x1bbc051841b04b6 0x1b6a0a3c20303a6 0x41c305878105de) (w 0x74c3778675028e 0x7dc05d816c828f 0x51c37184cf0de2 0x19d432280a30d3e))) (q (q (w 0x80c0e986ef03c6 0xc9c04040a384b6 0x1a7c14884a301a6 0x120c0f18169099e) (w 0x1bc410181d30dde 0x19d405186d1002e 0x1b8c05188ca81a7 0x8d40c140a381a6)) (q (w 0x51e06380de81a7 0x5a61b3836d0ac9 0x166c38b8069042d 0x30c20f416d88da) (w 0x60e1e282948187 0x240e9c0170b09 0x16fa101c00b0006 0x494265425b8fb6)))) (q (q (q (w 0x170c22d846d04b6 0x1e4c1e280a284b7 0xbb417a85dd0b9e 0xa561df80330062) (w 0x97411a83cb0bc9 0xb7e1df8035005e 0x11b414a825b0ea1 0x17c02e85c308b6)) (q (w 0x8d42a5425b80ae 0x17742e7879304ba 0x96c00982ef05ee 0x11b41df82950ea2) (w 0x2c00180310012 0x15c01a8033005e 0x170c22d805f00ba 0x1cfc233808484b7))) (q (q (w 0x2400982ef0bba 0xd400580030062 0x106a175c5c308b6 0xe0c2e2839707e6) (w 0xd2411380a301ca 0xaec171885d0ed6 0x17402b80350062 0x49419885c300be)) (q (w 0x39416b844085f7 0x16b42c9819d08f2 0xa9c3c542d78b22 0xfcc1cb822704b2) (w 0xe0c16b85c50836 0x17402b8035005e 0x16642a885c300be 0xbec2ee81250662)))))) (q (q (q (q (q (w 0x16442d685930eb2 0xa9c3ec83bc80af 0x1efc1658259089e 0x17e01a8033005e) (w 0x111415e86c10779 0xe0427380350066 0x17c113822f072e 0x1c62019c33107e6)) (q (w 0x106c32780e505b2 0x177402b85e90066 0x2c001800905f6 0x16b429085c308b6) (w 0x15442c987590b22 0xbac09283310b32 0x27431d403384b6 0xb7c01940578662))) (q (q (w 0xce17580570bca 0xbc42ee809d0e81 0xce17580330b9e 0xd542f882030b91) (w 0xbcc2ee85e105c6 0x24019858505da 0xd400580030062 0x165c0fb85c88067)) (q (w 0xd241aa85ad0be2 0x178423682e30b22 0xbb417982950bba 0xc01880090b0a) (w 0x170c22d80350016 0x82a02bc0330bda 0x170c2e585d3004a 0x2e4089855b0b0e)))) (q (q (q (w 0xbc0188057013a 0x17b400180090016 0x116c2df87c50066 0x2743be40258b86) (w 0x119c1af8301005f 0xbbc2ee873f05c6 0x2402b80250026 0xd400580030062)) (q (w 0xf2c218400380ba 0x2e1d683e28013 0xf82012c3ad0495 0xeb41264031875a) (w 0xd61c480a28067 0x1bda02bc38f0145 0xedc051405d875a 0x3961dd80a280bf))) (q (q (w 0x28a092c3b90145 0xf7c0514203877a 0x93623480a28497 0x28a12cc4650145) (w 0x108c051425b8842 0x91e12380a2852b 0x28a165c3b50145 0x1ecc05142d78ed6)) (q (w 0xb7e3d380a285b3 0x28a171c7ed0145 0x19fc05142eb8d1e 0xc8e41880a285f7) (w 0x28a1b3c7ff0145 0x20d405141ef83de 0xdb63f780a286d7 0x28a1c1c4f90145))))) (q (q (q (q (w 0x7e405143898fa6 0x7ee0fd80a283f3 0x28a16dc2db0145 0x15dc051434b8696) (w 0xe461c880a2871f 0x28a1dac5610145 0xfb405141c5838a 0xee61d6873c876f)) (q (w 0x28a1ddc7050145 0xeb40bc40a38b62 0xeb6147827a82f3 0x78c34f43bd86c6) (w 0x9dc1de81d287bf 0x12a4042826b04ea 0x4420e9c00308aa 0x9dc2ad86350ebe))) (q (q (w 0x161a088c0030592 0x7940a3427783a6 0x1960018064828f 0x8221dec0030d61) (w 0xc2ec42098006 0x9ae001826a87c3 0x9d2111c0030445 0xc11242758006)) (q (w 0x87e001821e844b 0x21aa1f1c0031021 0xc1a643e78006 0xd2e001834a869b) (w 0xe420ffc00303fd 0xc10043918006 0x15600180548403 0x1c92075c00301d5)))) (q (q (q (w 0xc08643ed8006 0x5ee001817a821b 0x163a1ddc0030775 0xc06944218006) (w 0xaec12684528007 0x7960f2873481a7 0x15e2204c28f0811 0x94c0b8841f0032)) (q (w 0x524407839d00da 0x1d6421984fd029a 0x166c2c985830a32 0xf4c0c385170d16) (w 0xffc2548625025a 0xffc1e1845b010a 0x1904312812d030e 0x5c60e087c4810b))) (q (q (w 0x108e32c81c188b6 0xba40ba82d90fad 0xb0c21081b1012a 0x9640cf81e3034a) (w 0x92c12442e9806a 0x5d425f81250406 0x21c0e481cb0aa6 0x6940f1819f05d2)) (q (w 0xd412c81c10cb2 0x11f404286e10c4a 0xba632086cd0dca 0x5543eb82311079) (w 0x25404c80f50026 0xb0c21081b100aa 0x69423e8801033e 0x15623386e503c6)))))))) (q (q (q (q (q (q (q (w 0x1d4a118c09908c5 0xb9c12183b10e72 0x4c23386250792 0x1541c0838d0462) (w 0x1b940d281e30dfa 0x116c36680850dc2 0x190431282e9027a 0x15631286410846)) (q (w 0x119c3be85d5051d 0x14cc2fe42e988fa 0xe060ce87b10a42 0x196431281c10c81) (w 0x1bfc01f80b88847 0x3cc30f806501fe 0xfc40e4853702a6 0x90425d84bd0a2a))) (q (q (w 0xe2c14d83b70946 0xcfc14786070816 0xafc04782e91096 0x190409381310026) (w 0x78c04e82310362 0x11f402a8423034a 0x21437086250dca 0x1561ea86e6807f)) (q (w 0x91c173403f807e 0xfe01f8670810b 0x23e0d381a90025 0x19c2147c03508a5) (w 0xa6e01f848f0f0a 0x14dc3d8873b022d 0x13cc0ce85d102ba 0x1adc34485df0cb2)))) (q (q (q (w 0x61c01f86410536 0x6ce0d9862482bb 0x71c033814f05fd 0x6040f581f50a0e) (w 0x1c5c28f82691172 0x6940f081b30b36 0x19c40c3815d0912 0xfc35b85df01a2)) (q (w 0x1904312829b00aa 0x168c138828480cf 0x6cc2cd85930e2e 0xfc35b86890bbe) (w 0x19c432086250536 0x1e52033c0670c0e 0x131c3e5830b034a 0x121c1ad82c11002))) (q (q (w 0x1c2c24b415d88ce 0x116c20283cb0367 0x181c18f829b0c82 0x19c04e86cd012a) (w 0xa341d44285807e 0x92c19182eb0022 0x1b5c35281ef1002 0x23c02a82ed05ea)) (q (w 0xe343f9809d0d9a 0x23400982850dc2 0x1d4a009c0670132 0x100c24b85a70e76) (w 0x181c366831f0026 0xa6c0338095013a 0x4e01f864108b6 0x9f411685570561))))) (q (q (q (q (w 0x156238870c807f 0xa5c0c8859509bd 0x22a033c3c9053a 0x91c072408b83ee) (w 0x1204204408f849a 0xa6204cc44b08fe 0x7be008800f000e 0x22142c40d06cd)) (q (w 0x133c00940098322 0xb9e19880128537 0x4a174c3390025 0xccc00941138226) (w 0xcc619a801285ff 0x4a199c3370025 0xdc4009432f865e 0xcde1aa8012866b))) (q (q (w 0x4a19cc3530025 0xd5c009435386b2 0xace159801286ab 0x4a1abc3730025) (w 0xdd40094325864a 0xc9e193801286b3 0x4a1a8c3510025 0x454009410f821e)) (q (w 0xdc61bf8012822b 0x4a1b9c3770025 0xde4009437586f6 0x4e1be801286ef) (w 0xd7a1aec36306b9 0xd8c26b435f86c6 0xd0e1b1834286f3 0x1ae21b1c36309a1)))) (q (q (q (w 0x118407b437b85ce 0x51e136814681ef 0x1732073c0e901cd 0x1184100426d88be) (w 0xdf60ee86f48403 0x2641bfc2e70949 0xbac0bd82ce8717 0x8421dbc2470576)) (q (w 0x18740c681eb071e 0xb4c0e7817b03f6 0xbbc14d82e70716 0x42435d83b70d66) (w 0x1b1c334809d0696 0xf2c14e84fc8717 0x1cec1508638871f 0x1aec1c783b78b06))) (q (q (w 0xb0417581ef050a 0x13c176831d048e 0x98c130805300a2 0x1a1c7c66904ca) (w 0xd6c12f825d050e 0x21417080b7044a 0xbb418e824705ae 0x13c1da845305be)) (q (w 0x98c130805300a2 0x1abc1c7847d04ca 0x7ba042c6c70716 0xbac12e835b0466) (w 0xbb418e824705c2 0x6a40d38299007a 0x144027838f010a 0x994131826100a6)))))) (q (q (q (q (q (w 0xf61c586af0d8e 0x1aba027c0170cd1 0x14601e804f013a 0x16442d6808b0c71) (w 0x115430e83d308da 0x13c357834b0d76 0xf601e80510cd2 0x27416682ef05cd)) (q (w 0x93435982ed0d5e 0x145c31c404f888a 0x1aec00485830e76 0xf41df824b0c3a) (w 0x19a414e8297009e 0x6342c58812807b 0xf434e845507ae 0xbcc357404f8cd2))) (q (q (w 0x14e173802e80a3 0x1a74042c2f50d5d 0xbdc14d408b807a 0x13c363803d0d3a) (w 0x129417b82e6816f 0xf434e808b016e 0x13e02786c708fa 0x162438b85d10c71)) (q (w 0x73c0c683d71026 0x13c0f186510cd2 0x1aba01ec03d0d3a 0x15c40cc404f85da) (w 0x19a4033803c8117 0x1e41b9403d8c3a 0x91c170407986ea 0x92c01a878c816f)))) (q (q (q (w 0x7be04e834a8333 0xf140f783d70d39 0x8941e586ba844b 0xa5c201842a844b) (w 0x162c01e86c3053a 0x19c30e4225844a 0x12a426940678cd2 0xfec1e5842a8467)) (q (w 0xf4361829d052e 0x89422d8638807b 0x42028c051044b 0xe9c1d482c1051a) (w 0xbac17080a306d6 0x119c123824b006a 0x97c17982b28147 0xe2405880651152))) (q (q (w 0x2c612382250d5e 0x19445482b304bd 0x5f4058805106aa 0x91c16c80350706) (w 0x89402740518496 0x212027c0510d66 0x13e027869d044a 0x13c35d83b70079)) (q (w 0x1c0e9403d80ce 0x13e3f5800f0022 0x9da028c4990191 0x1a6c240847f001e) (w 0x9ac04982d080cf 0x11fc11d80670676 0xb42033c4810896 0x112c00f80070676))))) (q (q (q (q (w 0x19a00fc48108fe 0x11241d5801f0262 0x14423f84810476 0x1c00b8586803f) (w 0x10342cf800f0022 0x7c34d848108fe 0x19e1eb861a80a3 0x1532042c03d09ed)) (q (w 0xf427a4093807a 0x32601e84e48163 0x1382112c03d0a81 0xf426c425d807a) (w 0x98e01e826684c3 0x2122132c03d0e8d 0xf409c4267807a 0x81601e82048273))) (q (q (w 0x22c2135c03d0a0d 0xf40814277807a 0xa1e01e87128207 0xc1a14bc03d0689) (w 0xf41be4299807a 0x6be01e81ae853b 0x9fa0b6c03d02d9 0xf4037427f807a)) (q (w 0x45e01e811680df 0x82a034c03d00d1 0xf40b7420b807a 0x1a841ee8820807b) (w 0x7c24180170caa 0x1a6c027836708aa 0x5be028847f0902 0x1952159c0170c41)))) (q (q (q (w 0xacc0b78017103e 0x5be34d801f0906 0x164429082d50c61 0x120c325869b09be) (w 0xace0b7861502de 0x199c00f82f50cd9 0x1a6c02782b306ce 0x5bc028847f0902)) (q (w 0x1bc3cf8116803f 0x175c31e87d1092a 0x1b4c0ea84770d02 0x49c1ec816c80a3) (w 0x3440c381db0362 0x116c0d281e1012a 0xbfc17486d30c7a 0xba4186805082df))) (q (q (w 0x5bc32a405185fe 0x1d7a028c2ff00a2 0x14206bc1e101ae 0x22433686cb05de) (w 0x6c409886210b0a 0x7840d280d7013e 0x45c31e40518b3e 0x1d64411839a8113)) (q (w 0x45e29b873b0a6a 0x10b413f8173035d 0x16642d18551111a 0x85c07484030b26) (w 0xe441dd416f83b6 0x8b42a180928567 0x93415d80b68127 0xb5623388a0816f))))))) (q (q (q (q (q (q (w 0xb6615e83250df5 0xd0a183c7b50f89 0x78c20d80cb00a2 0xcee193859e863b) (w 0x13e1938331009d 0x73c1a2c37b0949 0x115429e821109fe 0x111c00f819107b2)) (q (w 0xd4417243558cda 0x2d417886cb049a 0x10341d0859f0362 0x92c350841b0ff6) (w 0x2d60f181a50462 0xbc4365824d0f95 0x128c098833503a6 0x13c11f840b023a))) (q (q (w 0x78c11880b50662 0x19b44138655034a 0x92c350801f07b2 0x2d612586a105ee) (w 0x4762338337098d 0x8fe26183390b3d 0xb9622d84db0a2d 0xa6c25282910675)) (q (w 0xa6c1a2433588fa 0x3741a0859e8677 0x2540304341841e 0x6940e5817702b2) (w 0x19540ed86d30906 0x4d2030c1cf03a2 0x129c0d880510036 0x9e40aa83f90ebe)))) (q (q (q (w 0x6940e5806104de 0x19540ed86d30906 0xef2028c1cf03a2 0x120c0e7805100ea) (w 0x19540d281db0da6 0x16c086405183a2 0xd0406b80dc80b7 0x76c369805b01b2)) (q (w 0x83a02dc051039e 0x1234028805b077a 0xa82028c0c71102 0x15a4335405b8416) (w 0x124421a843b0d8a 0x1861fd83090b4e 0x19b431e820b0a2d 0x1f2203ac5d70d02))) (q (q (w 0xd0a063c24d048e 0x2ea06cc40f04f2 0x94c01f40dd83e2 0xe74219806b0032) (w 0xffc096818b029a 0x164c2c185190eb2 0x152401fc68b0b36 0x11dc30c410d8796)) (q (w 0xfc236417783ae 0x2fc143403f8796 0x14fc10240bd817a 0xabc00c843b045a) (w 0x1fc41ce82ab0552 0x14643ac8433029a 0x164c2c185b301ee 0x152434585910b36))))) (q (q (q (q (w 0x4b41e583ff021a 0x15142be40bf8316 0xaa400c841f045a 0x5ac407839d0556) (w 0x1d64219842d029a 0x166c2c985830a32 0xffc28b868b007e 0x62c096845b0796)) (q (w 0x2fe05f80f7908a 0x1b3c31e86210bae 0x81619884a083af 0x83e09681871085) (w 0x8b619383310b3d 0x94e00f81e30945 0xe02143c2970631 0xcb43fc429783da))) (q (q (w 0x82c13f87608557 0x76c28b845b04ff 0x175c340866d0c7a 0x14e40b4883a8633) (w 0x1b540fd81eb04d2 0xf640c581db0e12 0x5a633684030c42 0x128425181e70685)) (q (w 0x5a4369801f0816 0x5a60eb826f04f2 0xdb42cf87c902b9 0x934123824b050a) (w 0xbbc17b86cb0d42 0x5a40eb803503ce 0x1b2c06386a082bb 0xa442cf82ef05ee)))) (q (q (q (w 0x75c00f815d094a 0x62c18c415d82d2 0x18840ae86d307b2 0x1b2c22c87c482bb) (w 0x5a601a824b0706 0x15f4158804d083d 0x1e5c13082630aaa 0x168c18b83f704e2)) (q (w 0x10b420981690b26 0x62c12786810282 0x1f120b4c1df07b2 0x160c2d1873b111a) (w 0x75c0ef81690b02 0x145c31e416982ba 0x1432137c3d904c3 0x131c26181e3021e))) (q (q (w 0xc9c19c833506ea 0xcb60eb801f04f2 0x102c25181c50645 0x206c33641c5803e) (w 0xcd60eb82530caa 0x19b40f1881b0ca9 0x102c2cf8327094a 0xcd60eb801f066a)) (q (w 0x1b5412c81c5047d 0x15442168413066a 0x9bc2cd85990e2e 0x5a4369801f050a) (w 0x62c301815d03ae 0x7c41aa416987b2 0x167c33681c50daa 0x94c2508655064e)))))) (q (q (q (q (q (w 0x100c1b386d3003e 0x75c0ae816907e6 0x209c32a41698c42 0xf5c252866d03c6) (w 0xe920e2c1d7003e 0xc9c2cf840b016a 0xd431081c50662 0x5a4350815d03ae)) (q (w 0x100c0ef8054816b 0x115405a86d300ab 0x5a435083d70c06 0x167c2068204816b) (w 0x7c19684c304b6 0xf5c30180750da6 0x1b5412c83370d42 0x75c0b4815d016a))) (q (q (w 0x1d417886ca80eb 0x1fe203ac1690d42 0x2d6068801f06f6 0x2d4369886f0631) (w 0x1d60eb815d00ea 0x1d405ac3d90c41 0x19b40ed870880eb 0x1d8205ac0b50806)) (q (w 0xaac30181d9020e 0x128c205822d0b3e 0x75c00f84a50522 0x21bc03a8457078a) (w 0x9fc236415d8cda 0x1a040ae86d303b6 0x1d422b83c50bae 0x57631e866d10de)))) (q (q (q (w 0x195431082970c79 0x574336807503c6 0x57418c86d282bb 0x1d64378075078a) (w 0x166c38b816f10bd 0xb9c250415d88da 0x71617a86d482d3 0x1a5a116c7b508d9)) (q (w 0x6a444e423f8d6a 0x9fe0f1864a84df 0x17e2155c48b0c95 0x233c3cd42f985f2) (w 0xc640ed85f88633 0x5c30143198c1a 0x17da19ac09d065b 0x22d40d881a50aba))) (q (q (w 0xb9c397434183ee 0x74e0e9832d068b 0x8c22382e705a5 0x42422340238266) (w 0x3408d813101ea 0x694241802303a6 0x22d41a0881b0bee 0x7dc18c82ef066a)) (q (w 0x17e43cd859b0e2e 0x8dc11140238be6 0x5fc07841d3857e 0x130c03c83750412) (w 0x111a03cc467023a 0x3c6164836f003e 0x19208ec2bf0445 0xd7208ac115021e))))) (q (q (w 0x10ec0e142098602 0x14f410941c3887e 0xb9c07582d28427 0xd2c36c40eb868a) (w 0x80a11bc09d0d46 0x102c00743198492 0xa6c252432d881a 0x82417382c6866b)) (q (w 0xb7c08f81f905ba 0x3f40ab8121001a 0x7ec12d82fb0986 0x127c23f827904b2) (w 0x1cc407d835e81fb 0x84a08fc24705ae 0x1218782 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(1,1044961021927170212),(3,128657491853445),(4,13577299089739947188265),(5,15638003815),(7,128657491853459),(8,128657491853475),(9,1153043564357484640),(11,8523522113),(14,125357748953229),(15,16980599013),(16,76473229091767619497001093),(17,702631366697082908),(18,13423403111),(20,138546988621889),(23,14765711573),(24,15638233191),(25,14362927207),(26,15369789542),(29,1188989885118226436),(30,123324453689205225219964988),(31,531480287810060329),(39,1139539363417284704),(40,42041277739344567266812877476182106173),(41,139102651064416),(42,572025880072486941),(43,15772442726),(45,37782658402533364264574982),(46,15301681255),(47,9076870068534930620518),(48,563005484932866084),(49,1441187619047702569),(50,11678236816),(51,13422633000),(52,71946574880161486195829882326192758812),(53,1657384043479703561),(55,933444572316472748785891991558),(56,29017208250474767954706438),(58,17181605972),(60,77380661420835826451538016),(63,563014831587426333),(64,619041656910199498721289789596),(66,1783450743219552262),(67,117661972979867),(68,62480003873792537396688678893707026438),(69,24093048936),(71,8560307181928007909478),(73,262470492258837264976979705860),(76,1139548708729856096),(77,120960574890117),(79,1031427680707518597),(81,9408870923966759903334),(85,1441205211434975261),(86,1053962173263855674),(88,1765436344710070278),(89,4353900011494989701149),(90,116556756394068),(91,999917329072070758),(93,572012682375839804),(94,2150123604822501335320604474130436),(95,454909745544110086),(96,572025879401398301),(97,10884146518071693852718),(99,995415928602173542),(100,1841997538375368710),(101,120409141239955),(105,9224389968582357172326),(107,8670965112976012648532),(108,71637267522876469729788001),(110,572012682375823419),(111,66498447197149730050310276),(114,9076843043636752203878),(115,115463853326544813659791391),(117,9335011858738245173344),(119,125908847075461),(120,139105065934913),(121,14362566807),(122,619035913036677177452637946002),(123,567509084023480361),(124,1657380194719703105),(126,77380661434353772226125926),(129,15089873537195483340806),(132,139102919499924),(134,572012684456394793),(135,10805829728),(136,7859042638813111222300),(137,10805813344),(138,11678261344),(139,1445712661769125924),(142,117112149655684),(143,5152341171721242923109020164997217),(144,35667112162810045475029024),(146,9076870068534930358374),(148,10920940896237092413475),(149,13134568226422339739683),(156,163424709428498568361369796612),(160,1657393389329055785),(161,10847144912193109418018),(162,11678310562),(163,76472675644408860771516548),(165,1333091880732508168),(173,69219378841521582345830554),(174,309520676970324806273966931974),(175,4353900011494989856816),(178,49851120914809299493349127284106493964),(180,9445872513899808071776),(181,10920972448372451778596),(182,2393581853775686486846005777301532),(183,62646359981953774037132897616413458438),(184,531460494117494825),(186,1400999),(187,563009334029017143),(188,16040419431),(189,1053962173867958469),(192,1441220604597821487),(193,563017030879207484),(194,1441187618913443887),(196,90673421238055629412868113),(202,1441187618913230865),(203,177),(204,1062975420436652134),(207,1139545960823275707),(208,124826276812123779050692649),(209,124826092412243085021896723),(214,9224480046622621261971),(215,63144820480361631993182179440556482566),(217,4612217502564025598012),(218,115762506486913437879214140),(222,69825901404201),(224,35738087776297),(225,11585001168741595570202),(226,139652204838985),(233,959382732597141666),(235,15302557780),(242,9335178530960543539357),(247,125908377215078),(255,120960574963874),(256,1022603459961061694091452440631),(257,9076870065234516426854),(258,9445872513899808006240),(261,113945870481970540329541638),(262,1130529414847176891),(263,463926291318890537),(265,4353900011494989856800),(271,108312768168068),(272,109412279795844),(273,116009349562500),(274,1769972933713297474),(278,25235013736),(280,125906699305093),(281,17249042559),(283,7896165786350122614856),(284,8560320698774203957381),(285,1053968221517553861),(286,117110539059357),(287,628950013739282587804452257820),(288,10920936398135492943908),(290,179226167279687),(291,118210990497894),(292,14362935495),(293,128108474212454),(294,16577650790),(297,1153060608667328699),(298,436890949927436297),(300,17114783846),(301,140203773485158),(302,1806001730732261442),(304,206722413953108),(305,1824016129241743426),(306,262470491963644309505084358662),(307,435579043897361967101744708191226041860102),(308,1441220604597878825),(309,29015916919841163728519174),(310,1711506412168233024),(311,1126035161941205139),(312,1711436583045398557),(313,1711436583582408764),(314,120407396073604),(315,14610114065644726231046),(317,1053963273715228876),(319,139100905013306),(321,881503981245039526145455161380),(322,1139536613565079654),(323,1010273924621856611163716468796),(324,69827377504318),(327,9224480048271284650086),(328,1153060609606656188),(330,140203772993638),(331,463906499706937385),(332,20771581015987041608426772020129579014),(333,141304359002208),(334,7708107968794513469805570184945670),(335,138552827412565),(336,25233760311),(337,14295908548),(338,125908511531209),(341,103908144267292),(344,12396644407632368042000),(345,1126020867551830118),(346,114912388489360),(348,59380540940324),(354,9224371956933029175443),(357,128106460668006),(362,9408897949412814897330),(363,968389382095683686),(364,1031444725486919776),(365,9076843043636752195686),(369,1144040213863538790),(370,37782916828106973583433764),(371,139103053717600),(372,139103053258848),(373,1148547113166618726),(380,138544975183900),(382,12986944727088527310875),(383,121510330343520),(386,2760969),(387,25235013673),(388,1896084169378045988),(391,572025879132938300),(393,1711436583985127484),(394,911225422741639634535168999440),(395,1711436583984922653),(396,74357719574409956944035942),(398,5132034006641240828010318250385492),(401,1062975419631042662),(402,121510733455456),(403,139103053766752),(406,1139541013222342803),(407,121510330736736),(408,139103053652064),(409,121509793472608),(410,9408979025751315021920),(411,140202699579488),(412,140202699612256),(413,77078356178937174299410460),(414,13422567488),(417,8154442781860312612961),(418,139102516306016),(419,138551887888469),(421,1031441426146295910),(422,1031441426146623636),(423,19864756231),(425,140202699120736),(427,141302076940384),(428,141302076547168),(431,1144036915529629793),(432,1144036915530088606),(433,141304291885153),(434,206714964467753),(435,1062975419899781222),(437,1031442525658038374),(440,1153042464845856864),(442,1153043565162791008),(443,999920077515260000),(444,17249042529),(447,9445872513898264363104),(449,8781695138458540515430),(450,886458768070675113715790438441),(451,25502392379),(457,1031442526463664276),(470,9335106463470901100640),(471,9335178527111715979421),(476,15301664832),(481,32644797613767974040444964),(483,1333122667527872519),(486,10920927395334955802632),(495,140754468700347),(496,999917328870736022),(497,9224480020230516654212),(499,990909030104055940),(502,1022603459961061694095210537015),(503,1134975280180879419),(506,128657491853352),(507,208915598762044),(510,93699683926294667008131127),(515,626473226376195468948147683476),(525,139104060407995),(526,1697925783357997097),(527,13503584176538450182190),(528,125908242702482),(530,1891572323615285313),(531,139654017663150),(535,1657385143259897873),(540,117107921231941),(545,13577299091387066753033),(547,125358553686081),(550,138542827675688),(558,13422567478),(559,16912957501),(569,1711436585126092892),(598,1657393389731905584),(599,9298154421375527026716),(601,162734499242022),(603,103907741466652),(604,9224480051020600803506),(612,1153061708313116862),(622,14647012050793696116740),(623,25233776681),(627,14765695186),(628,3481897),(631,3252489),(632,3350793),(637,886458763938104537794700689430),(638,1657385142992019521),(639,1441187619047546909),(640,120960977641620),(641,16040386722),(642,3416349),(647,16949360856853033301863918540675104772),(648,37782658519626954911907872),(650,3449129),(651,25233784887),(652,3547433),(653,3416365),(655,3547437),(656,3383607),(657,3080295),(658,206716105695273),(659,13422567464),(660,37783433363966486458630192),(661,3383611),(664,89070240825384),(676,25233973352),(679,11437445232199628939305),(680,3481969),(689,3514721),(693,3449189),(694,4361245471976712211351414044901436),(696,3383655),(700,1652860646737387524),(701,29017208385604196312883204),(703,56631627382820),(706,954852191243370580),(710,128657491853366),(715,14093884498194169839678),(718,1067474072261730452),(719,1053962173800874068),(721,3416445),(722,114861087508177387602280484),(726,3383679),(730,138551887888481),(731,15301345317),(733,8449599694786998206597),(744,11806208974139200823344),(766,175926223003703),(767,109961632456732),(768,1053962173263609884),(783,1441187617638187037),(797,1031445275242733716),(809,995363693007388700),(818,195721056526377),(830,581897711858115769205664219282),(833,15385147564608570490921),(835,138003474981012),(837,28253659177),(841,1396185707433091110),(845,16980598910),(847,1153060607593251003),(862,15906668763),(868,9224480048271284650147),(892,61146678563865986087186138034604310534),(896,13208337187768711438383),(897,886458763938104537795170590761),(899,28253872169),(902,4612235522460361752636),(903,208915598639133),(906,37782916828102027123327024),(907,3547457),(909,257511175429753319072771342344),(911,15302172819),(917,842270997860294804),(918,1867881),(919,14765695123),(920,1108007568553976006),(921,886400735498763035597200613417),(922,9335178530960543547549),(923,1108007568553975958),(925,3449209),(927,1108003720128938134),(933,14765695172),(934,1157564200911634496),(938,25233776741),(940,3416421),(942,8560320698775009566884),(943,89070979162196),(944,4353900011494855540768),(951,1153060609606656197),(952,1148536116775272598),(954,124809335447700),(955,959354692097458312),(956,1711436584656273473),(958,120960709206164),(959,1139528917520195732),(960,139102651064477),(961,1143949493952536631),(967,1441256888481579056),(972,68723839295543),(973,25234210844),(974,125908377288837),(976,11806488200064943972400),(980,89464311135655545251635236),(983,1657384043480219689),(984,11437445230550093021225),(986,2080887),(987,1711436585125814331),(988,1441187618846335024),(994,25233899561),(995,13577290084191100805168),(997,135254830145683),(998,7971754542700766831703168538165252),(999,1753207),(1010,6004246906456364983595830488465417),(1012,1135005522187026556),(1013,128657491853376),(1021,1139539913710731452),(1027,1657385143260479529),(1028,1333122667058085896),(1031,1603340298196131881),(1034,139100905013276),(1035,17249058913),(1036,17248018529),(1037,1441221704109482025),(1038,10920940892388331929605),(1043,572014331643256873),(1045,1135035763589218428),(1046,1697892797807820848),(1047,25301065787),(1051,1126035161941237907),(1052,13134644787616005505065),(1062,120960574709908),(1064,13577299087540454031401),(1065,103366039601189),(1066,117112082866309),(1071,1441220604597878832),(1072,4353900011493580341277),(1076,1031441426750709908),(1079,14227767345),(1080,139100973129882),(1083,1441205211434917917),(1085,9445872513899741094076),(1088,8080529691580627828893),(1089,1031427680707567764),(1091,8412674679794329493652),(1096,1396170314471628838),(1109,619044377030187124733630783666),(1116,1441187618913329184),(1119,102263104741439),(1121,117661972045908),(1123,14362091584),(1128,15532626910815719817224),(1129,9224444023324234522794),(1131,116561655111764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482633,get4 s2482633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9c0ff81d305a5 0x47e15d811e82af 0x74e22d83c90e65 0x1644290854f00dd) (w 0x7e621081b080df 0x6ae1c681ab08a5 0xa620fdc2e90669 0x67422d870d0802)) (q (w 0x52a0ffc47703da 0x7cc44842098fca 0x15c42908701027e 0x9e610587c4827f) (w 0x47a14cc5190295 0x834455411f849a 0xcfc0508686841b 0x167408487ea858f))) (q (q (w 0xb7639a833f0142 0xb72156c2ad0865 0x43430a42dd858e 0xb743fd82df8ce6) (w 0xcfc16381fb0cf2 0xebc3fd87ea858f 0x120c00f865a85bb 0x79c17b82c685f7)) (q (w 0xcd623f887a858f 0x143a163c2c70cd9 0x1df446342a98552 0xd06336833f0142) (w 0xb721a8c0f70c59 0xb7c04c833f05b2 0xd0404c833b047e 0xb1c333866d01a2)))) (q (q (q (w 0x2fc30a423f83ce 0x199a163c5c70c62 0xeac337823505e2 0x113c15d82bf0842) (w 0x126c24e809d059a 0x5a2163c2c70ce6 0xb7600f866705ee 0x102c20685010fd5)) (q (w 0x128216fc49f013a 0x8d4151433b858e 0xafc21083aa8547 0xb7c11a82a3089e) (w 0xb7c24e82dc8547 0x7c164833b0546 0xb0c16a42a385be 0x17cc3c0862085ab))) (q (q (w 0x21216ec62b0c46 0xfb2042c4dd0152 0x164428b40a98576 0x994209842e85bf) (w 0xc4c0f581f5099a 0x217c10b83f704e6 0x1c5c2d185510302 0x76c2cd85930b32)) (q (w 0x180219dc18d0806 0x12ba1a0c82b05d2 0x99a1a0c3410662 0xfdc01e8475050e) (w 0x3c110403d83b6 0x1e2133c011000e 0xb9c2534079866e 0xd563458424850f))))) (q (q (q (q (w 0x8e6099824b0471 0x1d820eac1d503fd 0x1eba0ffc18d0796 0xfcc403435d87fe) (w 0xdbe0d3888286db 0xac615880c90ab1 0xdce27485990a2d 0x921bdc52105bd)) (q (w 0xaec233873f10d2 0x16642a8836c804b 0x151c278820886db 0x21442188245055e) (w 0xf2428b85990aa2 0x3240c782ef027a 0x151c0fa802d03e6 0xb617b82ef048a))) (q (q (w 0xb2064c3c906f5 0x116c236859b0a32 0x22c1d9402d8792 0x4f41e4845b005a) (w 0x1c0c2b882de805b 0xb61e480c9005a 0x19ba045c3c905bd 0x19e20c7c2ef005a)) (q (w 0xd24258866d0ee2 0x74c21d85ad070a 0x32427d80a5031e 0x22c2b883b30486) (w 0xb422d83c9027a 0x64c221402d85e6 0x3261e483728117 0xc520c7c3c90a2d)))) (q (q (q (w 0x10c41288209060a 0x15c42a883b30116 0x62c0c785910b32 0xb409e83c908b6) (w 0xf2406488090192 0xa8c1bf402d827a 0x3260f687828117 0x11f414d808b0771)) (q (w 0x19da045c66d0cee 0xbb4337418f8e9a 0x63c264808b066e 0x1a4c2a7802d0826) (w 0x164429087b103d6 0x324417813d033a 0x6742c885210f62 0x86c10e83b08117))) (q (q (w 0x148406487b0831f 0x231a064c19d0b22 0x62c0a485b7004a 0x29409e83c9013a) (w 0x14840dd854f0cda 0x32422d813d033a 0x16442cd85190116 0x116c236808b05e6)) (q (w 0x105c01640258792 0x74e10f82ce8193 0x14420f9c1a50e55 0xc9c3f5421b8322) (w 0x8762528291066a 0x63c30b813d0c65 0xf6081803c831f 0x1a0a081c1db1171)))))) (q (q (q (q (q (w 0x5fc08a424383b6 0x18041798326848b 0x119c19b833a84a3 0x5c249860f08de) (w 0x164c2d185fb0b72 0x17e420185f50f36 0x183a157c5f903b6 0xbb430242df802e)) (q (w 0xabe17982af060b 0xc9c1a083350101 0x78c1ef84a30522 0x153c2fb83158c1a) (w 0x164429080f10be6 0x183c14d85f50f36 0xabc30685f9002e 0xbcc14d42af85e6))) (q (q (w 0xd0c19b83048677 0xb2400b860f0602 0x130c12d82508603 0x96425282910602) (w 0xabc07880170c1e 0x17e400b860f0676 0x1c5c2fe85f484a3 0x17dc180c79b0b36)) (q (w 0x1802128c251102a 0xf7c19a82910606 0x67c19d81e30906 0x944157803504b2) (w 0xb8c2ff419f8c12 0x67c30780230c0a 0x17e20cfc2af0c12 0xb7e179829b05be)))) (q (q (q (w 0x128c14880d90629 0xb240f182df07be 0xe541288483091e 0x8c30240d9833e) (w 0x8e12c824d0c1e 0x11ca06cc0d90be9 0x168c3ac8839080a 0x36401485f8833f)) (q (w 0x13420f842e8053 0x3a4284857d0216 0x85c179825d04c6 0xc4c13983f710be) (w 0x13620181db031a 0xabc2fd80290bf2 0x166c38b80d90c1a 0x16642a885930b46))) (q (q (w 0xaec16b40298f36 0x61c1ec816e81b3 0x42e2cd871704d2 0x5be014809d0c05) (w 0x17ec2dc810b0be5 0x17d2128c79b0052 0x4c42f98609017e 0x16e40d3816f0362)) (q (w 0x94430681e30052 0x9762fc83010bee 0x5ac09582a90739 0xd7401f80bf01f2) (w 0x182427e83ff0cca 0xa42dc80150266 0x16642a885930eb2 0x166c28c81270292))))) (q (q (q (q (w 0x560c683d90f36 0x47414780230be9 0x180c2f98015026a 0x69404e81b10052) (w 0x18340f1848304ba 0x17e418085f704a2 0x5a200ac0290c06 0x6340ae40238536)) (q (w 0x94622b83c501f3 0x49c0d881e30c1a 0x4f42fb8149034a 0x16e41e481870a9e) (w 0x148401480150bf6 0x1e6c2cd85190b22 0x17cc0b785f50bf2 0xa615f8420802b))) (q (q (w 0x50a0b7c1a70d91 0x5ac407812b0186 0x164c28c87590966 0xc1c1ff812d0b36) (w 0x1a2c15c8583085a 0x4b41e983ff0316 0x4ae1ed87c68187 0x17bc16480bf0185)) (q (w 0x8ac2bc41438c5a 0xd541ce806b083e 0xf4c407812d07fe 0x5243d4814d0276) (w 0x166428c87590aa2 0xf4c116859b0b26 0x50c36a8649049e 0x1bb43168187025a)))) (q (q (q (w 0xd4406141438cf2 0x71416486ed0c5a 0x822061c1430d5a 0x187c0ca827709de) (w 0x6c404a801503b2 0x64409f8241024e 0x1c5c28c81a503c6 0x4f42c8859b0cc2)) (q (w 0xb8c1e484df0116 0xbd417686ad0dbe 0x18b406185ef05e6 0x1ab2045c6790c92) (w 0xbc31d86df05e2 0x22c36a809d05ce 0xe4c36f41438186 0x50c17b82ef0d5a))) (q (q (w 0x30c04586d5013a 0x1ab415286de8117 0xbcc17b82ef0daa 0x61c01e40c38186) (w 0x1a201ec1030302 0x76c0c3812707b2 0x1bc33081f30206 0x166c38b86990bde)) (q (w 0x30c04586f3060e 0x18b43248015012a 0x17bc105406f8cf2 0x19e431683070d32) (w 0x1924037808b0de6 0x62c201812a80df 0x30e17f80148117 0x9c40d781f50539))))))) (q (q (q (q (q (q (w 0x4ae29b85a7030a 0x5204bc0970029 0xbb431141438226 0xb541ad800e82d7) (w 0x61623381a90f96 0x82c29180a30c4d 0xcdc30d861100b6 0x16f430b82f305ea)) (q (w 0x5c037862b0c46 0x1842051c2ed0c2a 0x6be2cd87170bfa 0xfd428b83c504b5) (w 0x1e419383310c22 0xbcc19b829b0986 0x78c0788613035e 0xbb431184670146))) (q (q (w 0x1e630a801700de 0x79c31587990c21 0x1e400a80a3896e 0x28c30a40798c2a) (w 0x123c0f440a3802a 0x3c60df80a301a2 0x116434d82b30c45 0x18aa0dfc45508ae)) (q (w 0x1e431080f100a6 0x13140f5815e80a7 0xa6c01183e9031a 0x189c1e580dd00de) (w 0xb4c31d844502f6 0x26404e82cd0212 0x14c31182f10c36 0x18840e782e7037e)))) (q (q (q (w 0x8e078862b00f2 0x12740d7875501f9 0x18ac084817b005e 0x21a431382cf01e2) (w 0xbbc31182bb013a 0x188401182f70c36 0x7c4090405380f2 0x14c03787b5023e)) (q (w 0xaec08488690c4e 0xbbc30d8623013a 0x18ac011810705ee 0x1e431081cf01e2) (w 0xbc431140238146 0x7dc0da859680a7 0x6141f0806f0692 0xa2c1788623015e))) (q (q (w 0x73c39782bf059e 0x8c30981e30c56 0x274308845b0c36 0xa22057c0790c42) (w 0x5bc10f40dd83ee 0xaec23382cf0f3a 0x1bc2448053013a 0x1e431080af01ba)) (q (w 0x8c30981e30c56 0x1de2029c6110c36 0x1d642d183970872 0x1c3428b843b0b26) (w 0x14c313840507a2 0x1e431081cf013a 0x8c30981e30c56 0x14e308845b0c36))))) (q (q (q (q (w 0x2be313825103dd 0x4bc21d8093072d 0x1de42d284930642 0xc5c1fb8759080a) (w 0x164c05780f18b46 0x185c311845908da 0x1e431081cf0b7a 0x184c0f1862b0146)) (q (w 0x164a057c24f0046 0x1844313851701e2 0x73c30b80af0726 0x184c0f1862b0146) (w 0x274029824f0046 0xa011c0790c42 0xf2c31388690052 0x2740298023077e))) (q (q (w 0xe30a80790c42 0x8e333808b0ced 0x14e19383310fd5 0x80203cc4470ce5) (w 0x102c1d6408b83fa 0x52051c169081a 0x77400a40af8656 0x3f60ba83f081e3)) (q (w 0x47e1c681310eb9 0x2e2090c0e10029 0xc94166412f81e6 0xbbc089415f857a) (w 0x44e050877f0db2 0x1cc3bf80f30eed 0x36c00d82930092 0x8f40f2811301c2)))) (q (q (q (w 0x8fc0e8865b05f6 0x1b3c05081cf067e 0x28611f87a10037 0x14dc070c73b0f89) (w 0xb2411f81870142 0x202050c06f08c2 0x169c01e40f3864e 0x116c07041138a6e)) (q (w 0x5040958070830b 0x8440c081f507b2 0x61429b85831172 0x76c0c385e30d1a) (w 0x38408940718dd6 0x178c34686eb00e2 0x36436c407188b6 0x29435386cf05de))) (q (q (w 0x14840dc82f705e6 0x942e881ed0a66 0x3d2070c45b033a 0x6c409a871f0236) (w 0xbc04e88550652 0xbbc36c82bb0f02 0xbdc17986a70d9e 0x69403881e305f6)) (q (w 0x3860c380e10cb6 0x111c03782f303f5 0x5417d801b0592 0x1c40e781d903a2) (w 0xa4407984a28037 0x120c0fd829b07be 0x2742ce40f383c6 0xa1c05086bd0102)))))) (q (q (q (q (q (w 0x3cc037807905ce 0x6c070848303c6 0x5c432d401b80e2 0x1ba00dc45b0036) (w 0x1c1c29b4071866e 0x18840c8821100f3 0x37a040c1d103e2 0xebc3af80c505d2)) (q (w 0x3400281e30906 0x38c09c863c801b 0x11401b807b00ca 0x5840a681490086) (w 0x14d429b851b0a2a 0x7ac0a7815309fe 0x120c34088710396 0x1960ec81a503c6))) (q (q (w 0x2e429b803711a1 0x6441ec863d0f42 0x6c409380650106 0x69436981e307b2) (w 0x1f40c880810caa 0xd5c025808d03b2 0x129c027833106b2 0x120c0cb80cb065a)) (q (w 0x3400a800503c6 0x195403a84a9102e 0x82002c6d30102 0x19f40aa85850266) (w 0x78c027832705d2 0x1e43d0400d834a 0x5431e81d90322 0x27c04a81468043)))) (q (q (q (w 0x1fec206859f0042 0x205c002800d0836 0x12a403a81e3034a 0x1636980810caa) (w 0x3613e82810739 0x1b3c086881900e9 0x1e3c4404005800a 0x14310402180a2)) (q (w 0x75431e4005816a 0x195434085d707ae 0x12240eb801f0da6 0x18f2025c00500de) (w 0x21bc2d587170f72 0x1a841b383f30f6e 0x121c2cf86550096 0x75c00f86d3090a))) (q (q (w 0x12e002806f0912 0x982027c1e70029 0x1d414d86d30216 0x1403786810bae) (w 0x188446b86a107ae 0x148439d808880a3 0x175c1c385a10b4e 0x5ba032c6550d02)) (q (w 0xbac2c2859f0582 0x92c12c824704de 0x230c03cc0350472 0x19436982850536) (w 0x12c0eb800500de 0x492032c07500a2 0x21c40e584bf02ea 0xa140f18079010e))))) (q (q (q (q (w 0x9640d284530496 0xf640ae4079806a 0x175c310807b830e 0x19403c86d30d02) (w 0x75c025805100ea 0x12e22d800500de 0x18f2028c1e10029 0x1a04128404b8096)) (q (w 0xa6c369804b0bae 0x196002806f00ea 0x35c18e836f0b09 0x78c04f840b0ff6) (w 0x842cf4079834a 0x2ac00a83af00f2 0x122403281d7031a 0x1403781e3034a))) (q (q (w 0x14dc39d8522800b 0x1d82002c04b000a 0x8622b83c9030e 0x19403a800506f1) (w 0x19540128620800b 0x1631e804b000a 0x1ba025c28d0821 0xce403740658536)) (q (w 0x1f622284e680f3 0x234a040c2290561 0x20b415040838816 0x7bc18c4089831a) (w 0x754309408d806a 0x27e31585bd0c2e 0xc3417f80f1092d 0x2d6002866c8143)))) (q (q (q (w 0x20a002c0170009 0x4741f3408388fe 0x37e01a823881af 0x56a070c48d0359) (w 0x11440fc40e38246 0x3ce1e7835c81e3 0x28a049c2190125 0x118407340a3803e)) (q (w 0x3d6343840681cf 0xb1a085c3d902ed 0x7c10e41138592 0x2a623080a8823b) (w 0x1ba091c3d90411 0x119c037412b8912 0x4d6242806e8267 0x1ba09cc48700dd))) (q (q (w 0x1304037414184b2 0x53e25e806e828f 0x1ba0a9c29500dd 0x96c0374155840e) (w 0x5761a9806e82b7 0x1ba0b0c4c900dd 0x131c0374171898a 0x606261806e82ef)) (q (w 0xd82037c4cd00dd 0x12a421341858952 0x676254835e832f 0x520d6c4a906c5) (w 0x25400a40c5818a 0x2460488014812b 0x520d7c33f0029 0xba400a41b58666)))))))) (q (q (q (q (q (q (q (w 0x5606d8014837f 0x33a066c0d10199 0x1c412440cf81a2 0x15c0ad81810406) (w 0x114c04381c881a3 0x36e07d819c810f 0x3ee04b80c305a5 0x14020cec0cf0399)) (q (w 0x5540a240af815e 0x4cc0388736828b 0x36406d80b6838b 0x18ac0168646816f) (w 0x3c11181d281b3 0xc9404e80070022 0x1c40998730800f 0x1c409981808023))) (q (q (w 0x190c00d867281b7 0x72606280148037 0x6c20e6c3cb0dd5 0x13fc02841d180a2) (w 0x221c32f81a50362 0xbbc36e82bb0116 0x1644315864703ee 0x734236859b0e2e)) (q (w 0x22e223809d08aa 0xe409d80e704d5 0xf340968149042a 0x191c0fb818709fe) (w 0x18ac37585eb0116 0x1c5c2c885ad0a42 0x734236859b0a32 0x43201cc24f08aa)))) (q (q (q (w 0x2dc36e408b8592 0x2bc32382ef041e 0x22c04e81870156 0x166c38b80390d56) (w 0x1bac0e6862b08da 0x2fa01cc455088e 0xb2436c86230bb6 0x764109408b888e)) (q (w 0x2dc0d7805d020e 0x1154177808b005e 0x7dc223809d0212 0x1cec150862680bb) (w 0x7dc29985370342 0x1cc03b825e815f 0x73c0ec81210092 0x2bc10a821101fe))) (q (q (w 0x6340fb80310066 0x124039812e8063 0x73c0ec8121002a 0x5610a821101fe) (w 0x46410182570249 0x26414381b107d2 0x4b408b403382ae 0xcc00183d90036)) (q (w 0x5ec0458031002a 0x21343ba8227045e 0x1d2c03e802f0136 0x7dc02e82e7031a) (w 0x56223809d0212 0xf64413803f0cb5 0xb2422a81e30006 0x49c2bf4031888e))))) (q (q (q (q (w 0xc40d880330c86 0x21343ba822702f6 0x424173874b00fa 0xc600a8447013a) (w 0x6bc31788190d3d 0x166c38b80ab1036 0x190c0c383d308da 0x5422384550c22)) (q (w 0x149400d40158062 0x187c019c5370e76 0x540278003020e 0x2da00ac4550062) (w 0x1292018c2b3018e 0x5401c40499032 0x46c40c80ea802b 0x6940e383df0362))) (q (q (w 0x6bc0f588bf0906 0x1762238097009e 0x6c408d887701d5 0x14942cd8717013a) (w 0x120c0f181a5038e 0x17430888bf0c86 0x111c22a81eb03ee 0xbc36c405d8072)) (q (w 0xb9c05d86a705e2 0x1ce22381d90a4e 0x1cc22a803309fd 0xce02e80150072) (w 0x12202ec0970599 0x111c0d7805d0896 0x50c0904049809e 0x25c169801d0092)))) (q (q (q (w 0x5401981af009e 0x1b7200ac039088e 0x3f4101401d85e2 0xce0a0815b026a) (w 0x71423c83fd0969 0xe60cd81b9014a 0x5da024c3ef0cbd 0x6a43f4405d80e2)) (q (w 0x144083802080e7 0xa5c32f81a50362 0x189a03bc6470c56 0x100c060401b8036) (w 0x5e40a0408b87b2 0x4ac0b081c702ee 0xfac1f483828133 0x104c016815a8137))) (q (q (w 0x2960a98114805b 0x1a638b8069042d 0xddc020814702c9 0x4ac153812106e2) (w 0x9b407982ab034a 0x160c28e8095070e 0x184184830d0b4e 0x101424781430316)) (q (w 0x10630a85b70036 0x1a42b785ab0b49 0x1a60ed812d030e 0x76c20282e50c21) (w 0x1be402640ab8036 0x7d438b85a30aa2 0x166c2c9859903fe 0x1844150845b0112)))))) (q (q (q (q (q (w 0x185c0ed8405031a 0x1041e580690b7a 0x214c05540898036 0x22405a80c3109a) (w 0xf2c03480950006 0x342020c01b0082 0x1292034c141026a 0x6440b64089809e)) (q (w 0x2be15086468157 0x15ea05dc7590b26 0x15440a6843300d6 0x1f142cd85990a32) (w 0xe64114822b086e 0x3060c883d3073a 0x36c15384130011 0x302004c0710026))) (q (q (w 0x4b41a3824f0176 0x1b72009c01b07fe 0xfc061802f08b2 0x10433b8013016a) (w 0x6fc04440138036 0x4c044c69b00ca 0x4c044862a8027 0x9140bb40138082)) (q (w 0x1a6c03880db06ea 0x16dc030404180ca 0x4c18f80618036 0xb406d40bb816a) (w 0x18c41978267026a 0x2740af802f0022 0x1164164803e805b 0x184186802f0cde)))) (q (q (q (w 0x18c2030c01b0176 0x104029815b0786 0xbb4337813301b6 0xffc0c5812d0d36) (w 0x11ec0d1404180ca 0x13b40e182250002 0x544178803b017a 0x5340f58045008e)) (q (w 0x5c40c4816702c6 0xfa4295851f0a32 0x3d42b3856f07ca 0x1dbc22c82b7073a) (w 0x213403e82cd044e 0xb404e874b0cde 0x4b41e986630b8e 0xb9c0b483ff0316))) (q (q (w 0x2d41bf827f039e 0x19dc34d80650082 0x600d801300c2 0xd3c1cb81730101) (w 0x1c5c28c856b00c6 0x10dc2d585a70a52 0x1c540828101086a 0xfec10d81b3092e)) (q (w 0xc7c1e982f50322 0x4009802d83ba 0x1b7201dc01b016a 0x7ac0b882ed0d36) (w 0x104c29b814109fe 0xffc1aa868b0572 0x10600d83d3025a 0x7ac0bb812b0091))))) (q (q (q (q (w 0x1cec05740458266 0x64402282110a6e 0x1544004404580e2 0x5fc10881150a72) (w 0x1a6c0c0817703d6 0x4cc03881d9008a 0xec00d81910082 0x2605a80010026)) (q (w 0x1ba01dc02d053d 0x13fc17081eb0896 0x104c29b8347048e 0xffc1aa868b0572) (w 0xec0998071025a 0x2403283cf005a 0x6c05a80010026 0x1e19780068013))) (q (q (w 0xb621b856d0f9d 0xfec1e982c9007e 0x4c00d809d03ba 0x3da000c0090002) (w 0x1f3c01f403b8592 0xec32382e7005e 0x2400d80010592 0x185c02d86108003)) (q (w 0x430a80130b7a 0x36c0b540098036 0x128c148840f07d2 0x19434d80b50006) (w 0x4e00080090c56 0x194009800306fd 0x4004862b0d36 0x261e580f88003)))) (q (q (q (w 0x27409a80070d0d 0xb14066830a800f 0x4e419282bd02be 0xee099805c8027) (w 0x4020c2f30169 0x11e0cf8592808b 0x145a029c2f30001 0xf4c18d8631008e)) (q (w 0x19dc00086150036 0x11b2023c00105f2 0x76c1218593005a 0x27400d83d3080a) (w 0xc62016c047008a 0x2fa02dc44f0576 0x6c32385eb0592 0x6a016c045005a))) (q (q (w 0x16f430b82c90012 0xb4315861108b6 0x2fa004c045008e 0x2fc318402d85e6) (w 0x116029801b0b8e 0x3dc32982b30c7d 0xae417982ef016a 0x4b434d848f07fe)) (q (w 0x11e004801b0002 0x1b418882fd01a9 0x203c12a80930086 0x1d642b180190506) (w 0x14ec08b85050a36 0xbcc30f871b0a6a 0x41c0ec83d305ee 0x1140c3812d008e))))))) (q (q (q (q (q (q (w 0x7fa021c0010036 0xb7422d810703b2 0x10416482ef0c22 0x2424780010036) (w 0x492000c0430c2a 0x260a0805702b6 0x400d81db061d 0x23c0be81968087)) (q (w 0x6a022c3830136 0x642bd402d805a 0x5341ce800d00d6 0x160c28c875901e6) (w 0xd94345859b0b26 0x6c096872d07fe 0x5430a400d8316 0x120401840198002))) (q (q (w 0x19bc17980b5016e 0x6f400a86770cce 0x64177801b0002 0x9c01582988063) (w 0x6c1b2802d0b36 0x3431840278316 0x6400a8031001b 0xbdc08640158002)) (q (w 0x6c00a801905ea 0x10c30a40158002 0x2d200cc0150e5a 0x6b403a402b85ea) (w 0x32016c48f05e6 0xb400c80430056 0x36000872d002a 0x1cb400a80430c61)))) (q (q (q (w 0xb2401f8019004e 0x6c0008455001a 0x29c04240018032 0x560c982ac801b) (w 0x200cc3950001 0x4ac069401b83de 0x9e0008035034a 0x4ac0d8802908a5)) (q (w 0xdaa014c001034a 0x149c000824b023e 0xbe2015c2ef0c46 0xae01580dd0116) (w 0xac17b834b0c6d 0x1852015c001013a 0x1640c2402d81ba 0xbc1b88375056a))) (q (q (w 0x57c061814301f6 0xf6402a4031813a 0x1842016c455005a 0xb431885c100f6) (w 0xac0f782330062 0xae00082c908aa 0x185430d83d7013d 0xfe0018029005b)) (q (w 0x1544011834f0079 0x166438b85190b46 0xf6428b859b0b26 0x32011c45d007e) (w 0x20740db81bb02e6 0x16c3868137087a 0x114c33781cf0826 0xa409484ad002a))))) (q (q (q (q (w 0x14642a881a5004e 0x166c2cc864b0a42 0x100c3e2810b0b22 0x50401a85c70cce) (w 0x41ec818b08b6 0x14641a7807a801b 0xf6400685170b36 0xd4164845b007e)) (q (w 0x882006c0010282 0xaec137816f0f3a 0x184403d87cf0022 0x1c00686310b82) (w 0x27401a82c90046 0x36000801b0282 0x56c019839f00bd 0xbc11d82490023))) (q (q (w 0x50401a80c301f6 0x404e815f0036 0x5740ba819c802b 0x7ac209806f011a) (w 0x1c5c2a88269085a 0x100c0c385ab0b52 0x69422982bf004e 0x8e00080350282)) (q (w 0x2843a580110475 0xd401382490046 0x1c201801b0282 0x400a809d02be) (w 0x36015800c8023 0xb3c32f80730419 0xaec12680a90f3a 0x13fc29982f10dba)))) (q (q (q (w 0x7dc17b815f0062 0x6c355809d0466 0x5600086770c56 0x6c35580270039) (w 0x1b7401c80d2803b 0x14cc17885210b5a 0x7432f80490f72 0x64400a82f7000e)) (q (w 0x6c31586ab0cee 0xd4006864708b6 0x8d400040078002 0x561d38000801b) (w 0x200ec3a30001 0x4c40004023881a 0xa61d08000804f 0x2015c3a90001))) (q (q (w 0x1e74000402f8816 0xe61a680008063 0x201ec0ef0001 0x1084000403f81c6) (w 0x11e31d80008087 0x2029c36b0001 0xc8c00040558496 0xd601a800080af)) (q (w 0x202cc2850001 0x94c000405b8462 0x18616c800080bb 0x200fc01f0001) (w 0xcd400040638546 0x1be0cc800080db 0x2038c0f10001 0x6411b40738356)))))) (q (q (q (q (q (w 0x1d619680008033 0x203dc0df0001 0xdbc0004081823a 0x22e2dd8000810b) (w 0x2041c0830001 0xf6403340018146 0x1ce246807280cf 0x18402c802f04f5)) (q (w 0x12e202cc2e700de 0x1522030c023005e 0x6c33d83dd083a 0x198c30b863303ee) (w 0x17a037c0070d2a 0x17e01a80e50a06 0x23603c832506e9 0x384039803104e9))) (q (q (w 0xbdc33d4073857a 0x198a047c0070036 0x100c085864d0022 0x1a5400d80670c2e) (w 0x23c03780070c66 0x1a402a8008800f 0x9bc0d381d28023 0xaec0698031013a)) (q (w 0x1c00f8035049a 0xbdc17780188037 0x22fc05940198036 0x44c0f1804f0006) (w 0x35c0af80850002 0x16401e8067013a 0x1c22a801905ce 0xd401780328037)))) (q (q (q (w 0x43c0098142805f 0x4046807900e6 0x6c0a0801900ca 0x182000c007006a) (w 0xb6c02b4007803e 0x93401a8055048e 0xd402a80448027 0x6e00080408033)) (q (w 0x5540a2800902b1 0xb0c06280870396 0xaa018c08500e2 0x4c013815b0096) (w 0x15401a80530706 0x25402880308027 0xd409584530002 0xbd431b402b8282))) (q (q (w 0xf604881c88063 0x19ba00cc01900ad 0xbd4176866700a6 0x19bc01380188083) (w 0xbd417680410cce 0x160008005016a 0x6630a87990c25 0xf6408580ab0c95)) (q (w 0x2aa00cc4030032 0x64308863107b2 0x6c4015812708be 0x21402f82210352) (w 0x1ec02a80950282 0x13200cc0130f9e 0x168c2a8864b0c9a 0x166423b80278e2e))))) (q (q (q (q (w 0x1f14386859b0b26 0x73c001805107b2 0x2d400987cf0032 0x400d80050806) (w 0x6d4019800e8033 0x9bc41b803d0492 0x6c401583e30052 0xd409581a500b6)) (q (w 0x25404281430282 0x164c01385988053 0xb43e2810b0b36 0x1420180b508b6) (w 0x2d401880190002 0xa2013c0190002 0x1400c802700a2 0x176c13c40198036))) (q (q (w 0x19bc311863f0d0a 0x116c01840278f9e 0x9c00980670366 0xc7c20181df05da) (w 0x400280b50032 0x1b4c009829e8033 0x436983470002 0x812000c0050032)) (q (w 0x1a009c01f0046 0x1740d283df064e 0x11b4209836c8033 0xc9c03c84a10302) (w 0xf6422d8065003e 0x240ba80828047 0x8c3f5400982b6 0x19400986310c2a)))) (q (q (q (w 0xdd405281808047 0x50400f832700f2 0xb2c004402780ca 0x26032802f0022) (w 0xfd42c681c10159 0x640048023004e 0x140a080650026 0x1c2000c01b0002)) (q (w 0x25c0e84005857e 0x1400e82d08013 0x25c0d781b1094e 0x22008c04f003e) (w 0xda43b04009834a 0x100c1e284570366 0xbe40ed8001031a 0x115c03f4019891e))) (q (q (w 0x400c831b078a 0x6a404581108033 0x6400881af034e 0x10c03b4011813a) (w 0xb3c01c82bf039e 0x4433b809d001a 0x442da80010032 0xf24430400d8032)) (q (w 0x115c0068677020e 0x6431580010032 0x27403180388023 0xe2008c33d0022) (w 0x84293809d0006 0x34008810703b2 0x3e4315400d8002 0x185c00282cd05ce))))))))) (q (q (q (q (q (w 0xb2430a80030b7a 0xf1404e8457001a 0x3b40dd40038002 0x9c421e82650f62) (w 0x240ef83170306 0x52c0a4806b024e 0x14642c88521027a 0x10642c985a30b36)) (q (w 0x16642a8842d082a 0xf1420184570f8a 0x18c400080030316 0x164c2d183870c96) (w 0x171c33184570f8a 0x1633b80010006 0x14641a7818f01f1 0x11b42c8859b0ae2))) (q (q (w 0x41e284570592 0x2c43e680b88023 0x65430f810101fe 0x49c01b800903b2) (w 0x9040a5881d0cbe 0x115c09e8025027e 0xc0c883c5013a 0x1400886950bd6)) (q (w 0x146438b85910a42 0x4432380010b36 0x400184df000a 0x10c00380148007) (w 0xb3442687750016 0xd14173804700fa 0x3404e815f0006 0xbcc001c0b50002)))) (q (q (q (w 0x1e1768002800b 0x2004c31f0005 0x4f4000400b878a 0x4617a8002801b) (w 0x200ac4570001 0x90400040198832 0xe00b80028037 0x200bc6f90001)) (q (w 0x324000401d8a46 0x8e01280008043 0x125a000c0d90001 0x960e782ab0012) (w 0x18c4093800d0291 0x9e30a80950362 0x9c004c0090e1d 0x69401286150316))) (q (q (w 0x14642d183870c96 0x100c00e859b0b26 0x5a012c00b0cee 0x141a7862b0806) (w 0x11343b0821101d2 0x1c5c0c6800b002a 0x16642a8859b0a32 0x18aa00ac025003a)) (q (w 0x164c2d180150012 0x3a400b4015803a 0x100c42f80050206 0xf1c2cc85510e2e) (w 0x742cd8519002a 0x5e012818d0016 0x6c432381270035 0x6e04a81a500a2))))) (q (q (q (q (w 0x6c22f80490421 0x146438b818d002e 0x54012801d0b36 0x13bc0088122802f) (w 0x191c00c800d04ee 0x2c28c83c70002 0x240ec8195031a 0x1c5c30f85930b46)) (q (w 0x5c00a801d0b36 0x1c3114001804a 0x128c0a7803f04de 0x31403a88710396) (w 0x69402d85310196 0x166c38b85fd0c26 0x184430a8003003a 0x40278085003e))) (q (q (w 0x6940134009812a 0x8c2cd864b0a32 0x13c0058631003a 0x26004818b0002) (w 0x222005c0070c7d 0x40048003000a 0x204011827e8013 0x4010800500ca)) (q (w 0x195a006c6310c2a 0x7ac01d85fd000e 0x742cd87170422 0x140008065003e) (w 0xc00481d9031a 0x7ac01d800b001a 0x19400f87170422 0x240ec80050002)))) (q (q (w 0x63400e859b0006 0x3c0674007801a 0x21c4036807902ba 0x4c0d281e30132) (w 0x8440f5800700ca 0x74002859b0e2e 0x34001818d03b2 0x10012)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  intro h22 h28 h44 h56 h58 h60 h64 h76 h90 h92 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u86 := (R u22 Z1076 22)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1434 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2482633 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1569,(R u56 Z2767 56),Z3970⟩,⟨(R u65 Z418 65),(R u37 Z1908 37),(R u121 Z3137 121),Z4085⟩,⟨Z761,(R u101 Z2304 101),Z3428,Z761⟩,⟨(R u22 Z1184 22),Z2488,Z3827,(R u22 Z1184 22)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 (R u65 Z1698 65) 101),Z2843,(R Z3990 u84 84)⟩,⟨(R u90 Z485 90),(R u101 (R u71 Z1997 71) 101),(R Z3205 u122 122),Z4105⟩,⟨(R u65 Z854 65),Z2349,Z3572,(R u65 Z854 65)⟩,⟨(R u57 Z1251 57),Z2580,Z3873,(R u57 Z1251 57)⟩⟩,⟨⟨Z247,Z1761,(R (R u57 Z2929 57) u58 58),(R Z4043 u91 91)⟩,⟨(R Z621 u5 5),(R u121 Z2102 121),Z3247,Z4123⟩,⟨Z940,Z2375,Z3633,Z940⟩,⟨Z1469,(R u60 Z2649 60),(R Z3905 u91 91),Z1469⟩⟩,⟨⟨(R u71 Z331 71),(R u37 Z1873 37),(R u57 Z3012 57),Z4064⟩,⟨Z704,(R Z2217 u108 108),Z3324,Z4147⟩,⟨(R u22 Z1097 22),Z2434,Z3757,(R u22 Z1097 22)⟩,⟨(R u90 Z1532 90),(R (R (R Z2695 u84 84) u120 120) u124 124),Z3926,(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1595,(R u22 Z2773 22),Z3974⟩,⟨Z436,(R u101 Z1933 101),(R u121 Z3144 121),Z4089⟩,⟨Z778,(R u101 Z2320 101),Z3472,Z778⟩,⟨(R u22 Z1194 22),(R u121 Z2516 121),Z3832,(R u22 Z1194 22)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1729,(R u56 Z2872 56),(R Z3994 u84 84)⟩,⟨Z512,(R u56 Z2025 56),Z3211,Z4109⟩,⟨(R u22 Z865 22),Z2361,Z3579,(R u22 Z865 22)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z2591 u122 122),Z3877,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z1813,(R u121 Z2939 121),(R Z4049 u91 91)⟩,⟨Z637,Z2117,Z3261,Z4131⟩,⟨(R Z992 u28 28),Z2382,Z3661,(R Z992 u28 28)⟩,⟨Z1496,(R u60 Z2656 60),(R Z3910 u96 96),Z1496⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1889 101),(R u121 Z3039 121),(R Z4068 u96 96)⟩,⟨(R u7 Z713 7),(R Z2221 u108 108),Z3335,Z4153⟩,⟨(R u7 Z1135 7),(R u44 Z2448 44),Z3776,(R u7 Z1135 7)⟩,⟨(R (R Z1550 u86 86) u96 96),(R u101 Z2729 101),Z3930,(R (R Z1550 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1628 u28 28) u64 64),(R (R Z2803 u86 86) u120 120),(R (R Z3982 u84 84) u91 91)⟩,⟨(R u90 Z472 90),(R u101 Z1939 101),(R (R Z3179 u58 58) u64 64),Z4093⟩,⟨(R u76 Z795 76),Z2333,Z3506,(R u76 Z795 76)⟩,⟨(R u56 Z1200 56),(R u121 Z2529 121),Z3858,(R u56 Z1200 56)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1750,(R (R u56 Z2884 56) u64 64),(R (R Z4035 u91 91) u96 96)⟩,⟨(R u76 Z526 76),Z2033,(R Z3232 u64 64),Z4115⟩,⟨(R u90 Z899 90),Z2367,Z3613,(R u90 Z899 90)⟩,⟨(R (R u90 Z1339 90) u122 122),Z2618,Z3882,(R (R u90 Z1339 90) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z1825,(R u121 Z2944 121),Z4054⟩,⟨Z652,(R Z2168 u122 122),(R (R Z3311 u120 120) u124 124),Z4135⟩,⟨(R u22 Z1028 22),Z2409,Z3668,(R u22 Z1028 22)⟩,⟨(R u22 Z1502 22),(R u60 Z2661 60),Z3918,(R u22 Z1502 22)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1895 101),(R u57 Z3106 57),(R Z4072 u96 96)⟩,⟨(R u71 Z739 71),(R u60 (R u44 Z2231 44) 60),Z3359,Z4161⟩,⟨(R u7 Z1148 7),Z2464,Z3784,(R u7 Z1148 7)⟩,⟨Z1557,Z2748,Z3938,Z1557⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 (R u1 Z1666 1) 37),(R u56 Z2813 56),(R Z3986 u84 84)⟩,⟨(R u90 (R u76 Z480 76) 90),(R u37 (R u7 Z1971 7) 37),Z3192,Z4101⟩,⟨(R u65 Z840 65),Z2343,Z3515,(R u65 Z840 65)⟩,⟨(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),(R Z2563 u58 58),Z3862,(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120)⟩⟩,⟨⟨Z160,Z1754,(R u57 Z2922 57),(R Z4039 u91 91)⟩,⟨(R (R u76 Z594 76) u108 108),(R u57 Z2070 57),(R Z3236 u64 64),Z4119⟩,⟨Z919,Z2371,Z3617,Z919⟩,⟨(R Z1364 u28 28),Z2642,Z3897,(R Z1364 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1866 u108 108),(R u60 (R u57 Z3002 57) 60),Z4058⟩,⟨Z699,(R u44 Z2177 44),Z3318,Z4141⟩,⟨(R (R Z1072 u69 69) u86 86),Z2418,Z3696,(R (R Z1072 u69 69) u86 86)⟩,⟨(R u22 Z1514 22),(R u60 (R u56 Z2665 56) 60),Z3922,(R u22 Z1514 22)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1901 101),(R u57 Z3118 57),(R Z4078 u96 96)⟩,⟨(R u71 Z748 71),Z2276,Z3386,(R u71 Z748 71)⟩,⟨(R u71 Z1171 71),(R Z2483 u108 108),Z3821,(R u71 Z1171 71)⟩,⟨Z1562,(R u22 Z2762 22),(R Z3965 u96 96),Z1562⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1571,(R u56 (R u22 Z2768 22) 56),Z3971⟩,⟨(R u65 Z424 65),(R u37 Z1912 37),(R u121 Z3138 121),Z4086⟩,⟨Z768,(R u101 Z2307 101),Z3449,Z768⟩,⟨Z1187,(R u57 Z2490 57),Z3828,Z1187⟩⟩,⟨⟨(R u65 Z71 65),(R u101 (R u65 Z1703 65) 101),Z2850,(R Z3991 u84 84)⟩,⟨(R u90 Z486 90),(R u101 (R u71 Z1999 71) 101),(R Z3206 u122 122),Z4106⟩,⟨(R u65 Z856 65),Z2351,Z3574,(R u65 Z856 65)⟩,⟨(R u57 Z1254 57),Z2586,Z3874,(R u57 Z1254 57)⟩⟩,⟨⟨(R u22 Z261 22),Z1765,(R u121 Z2935 121),(R Z4044 u91 91)⟩,⟨Z628,(R u121 Z2106 121),Z3258,Z4128⟩,⟨Z943,Z2377,Z3635,Z943⟩,⟨Z1470,Z2651,(R Z3906 u91 91),Z1470⟩⟩,⟨⟨(R u71 Z332 71),(R u37 Z1879 37),(R u57 Z3014 57),(R Z4065 u96 96)⟩,⟨Z705,(R Z2218 u108 108),Z3326,Z4148⟩,⟨(R u22 Z1098 22),Z2435,Z3762,(R u22 Z1098 22)⟩,⟨(R u90 Z1533 90),(R (R (R Z2698 u84 84) u120 120) u124 124),Z3927,(R u90 Z1533 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1600 u91 91) u96 96),Z2784,Z3975⟩,⟨(R u76 Z467 76),(R u101 Z1936 101),(R u121 Z3149 121),Z4090⟩,⟨(R Z780 u12 12),Z2325,Z3500,(R Z780 u12 12)⟩,⟨(R u56 (R u22 Z1195 22) 56),(R u121 Z2519 121),Z3833,(R u56 (R u22 Z1195 22) 56)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1732,(R (R u56 Z2880 56) u64 64),(R Z3997 u84 84)⟩,⟨(R Z515 u12 12),(R u56 Z2028 56),Z3225,Z4112⟩,⟨Z868,Z2362,Z3589,Z868⟩,⟨(R u121 Z1279 121),(R Z2592 u122 122),Z3879,(R u121 Z1279 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z1814,(R u121 Z2940 121),(R Z4050 u96 96)⟩,⟨Z644,(R (R Z2164 u108 108) u122 122),Z3262,Z4132⟩,⟨(R Z995 u28 28),Z2388,Z3663,(R Z995 u28 28)⟩,⟨Z1498,(R u60 (R u56 Z2658 56) 60),Z3913,Z1498⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1890 101),(R (R Z3050 u91 91) u124 124),(R Z4069 u96 96)⟩,⟨(R u7 Z714 7),Z2222,Z3339,Z4156⟩,⟨(R u7 Z1139 7),Z2450,Z3778,(R u7 Z1139 7)⟩,⟨Z1553,(R u101 Z2732 101),Z3935,Z1553⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1629 u28 28) u64 64),Z2806,(R Z3983 u84 84)⟩,⟨(R u90 Z476 90),(R u101 Z1941 101),(R (R Z3180 u58 58) u64 64),Z4094⟩,⟨(R u76 Z797 76),Z2335,Z3509,(R u76 Z797 76)⟩,⟨(R u56 Z1201 56),(R u121 Z2532 121),Z3859,(R u56 Z1201 56)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1751,(R (R u56 Z2885 56) u64 64),(R Z4036 u91 91)⟩,⟨(R Z545 u91 91),Z2055,(R Z3233 u64 64),Z4116⟩,⟨(R u90 Z910 90),Z2368,Z3614,(R u90 Z910 90)⟩,⟨Z1352,Z2619,Z3883,Z1352⟩⟩,⟨⟨(R u7 Z316 7),Z1831,(R (R u121 Z2945 121) u122 122),Z4055⟩,⟨Z656,(R (R Z2169 u108 108) u122 122),(R (R (R Z3312 u96 96) u120 120) u124 124),Z4138⟩,⟨Z1064,Z2411,Z3670,Z1064⟩,⟨Z1503,(R u60 Z2662 60),Z3919,Z1503⟩⟩,⟨⟨(R u71 Z361 71),(R u101 Z1896 101),(R u57 Z3110 57),(R Z4073 u96 96)⟩,⟨(R u71 Z742 71),(R u60 (R u44 Z2235 44) 60),Z3382,Z4167⟩,⟨(R u7 Z1149 7),Z2475,Z3787,(R u7 Z1149 7)⟩,⟨Z1558,Z2753,(R Z3960 u84 84),Z1558⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u37 (R u1 Z1672 1) 37),(R u56 Z2815 56),(R Z3987 u84 84)⟩,⟨(R u76 Z481 76),(R u37 (R u7 Z1973 7) 37),Z3199,Z4102⟩,⟨(R u65 Z843 65),Z2345,Z3528,(R u65 Z843 65)⟩,⟨Z1235,(R Z2565 u58 58),Z3864,Z1235⟩⟩,⟨⟨(R Z163 u12 12),Z1755,(R u57 Z2923 57),(R Z4040 u91 91)⟩,⟨Z599,(R u121 Z2093 121),Z3242,Z4120⟩,⟨Z922,Z2372,Z3618,Z922⟩,⟨(R Z1365 u28 28),Z2644,Z3898,(R Z1365 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),Z1867,(R u60 (R u57 Z3003 57) 60),Z4059⟩,⟨Z701,Z2188,Z3319,Z4142⟩,⟨(R (R Z1074 u69 69) u86 86),Z2420,Z3737,(R (R Z1074 u69 69) u86 86)⟩,⟨(R u22 Z1515 22),(R u56 Z2666 56),Z3923,(R u22 Z1515 22)⟩⟩,⟨⟨Z386,(R u101 (R Z1904 u69 69) 101),(R u57 Z3124 57),Z4079⟩,⟨(R u71 Z749 71),(R u37 Z2285 37),Z3390,(R u71 Z749 71)⟩,⟨(R u71 Z1172 71),(R Z2484 u108 108),Z3823,(R u71 Z1172 71)⟩,⟨Z1563,(R u56 Z2764 56),Z3966,Z1563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1572,(R u22 Z2771 22),Z3972⟩,⟨(R u65 Z428 65),(R u37 Z1913 37),(R u121 Z3142 121),Z4087⟩,⟨Z772,(R u101 Z2313 101),Z3452,Z772⟩,⟨(R u56 Z1191 56),(R u57 Z2493 57),Z3829,(R u56 Z1191 56)⟩⟩,⟨⟨Z88,(R u101 (R u65 Z1704 65) 101),(R Z2855 u120 120),(R Z3992 u84 84)⟩,⟨Z493,(R u101 (R u71 Z2000 71) 101),(R Z3207 u122 122),Z4107⟩,⟨Z859,Z2356,Z3575,Z859⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z2588 u122 122),Z3875,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R u22 Z264 22),Z1787,(R u121 Z2937 121),(R Z4045 u91 91)⟩,⟨Z631,(R u121 Z2109 121),Z3259,Z4129⟩,⟨(R (R Z964 u84 84) u91 91),Z2379,Z3639,(R (R Z964 u84 84) u91 91)⟩,⟨Z1475,(R u60 (R u56 Z2652 56) 60),Z3908,Z1475⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 Z1880 37),(R u121 Z3036 121),(R Z4066 u96 96)⟩,⟨(R u7 Z707 7),(R Z2219 u108 108),Z3328,Z4151⟩,⟨(R u22 Z1099 22),(R u44 Z2442 44),Z3763,(R u22 Z1099 22)⟩,⟨Z1536,Z2700,Z3928,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1604 u91 91) u96 96),Z2796,Z3978⟩,⟨(R u90 (R u76 Z469 76) 90),(R u101 Z1937 101),(R u121 Z3150 121),Z4091⟩,⟨(R u76 Z785 76),Z2329,Z3501,(R u76 Z785 76)⟩,⟨(R u56 (R u22 Z1197 22) 56),(R u121 Z2523 121),Z3835,(R u56 (R u22 Z1197 22) 56)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1734,(R (R u56 Z2881 56) u64 64),(R Z3998 u84 84)⟩,⟨(R u76 Z520 76),(R u56 Z2030 56),Z3226,Z4113⟩,⟨(R u22 Z877 22),Z2365,Z3591,(R u22 Z877 22)⟩,⟨(R u121 Z1280 121),Z2594,Z3880,(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z305 7),Z1817,(R u121 Z2941 121),Z4051⟩,⟨(R Z646 u69 69),(R (R Z2166 u108 108) u122 122),Z3263,Z4133⟩,⟨(R Z996 u28 28),Z2392,Z3665,(R Z996 u28 28)⟩,⟨Z1499,(R u56 Z2659 56),Z3914,Z1499⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1891 101),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),(R Z4070 u96 96)⟩,⟨(R u7 Z722 7),(R u60 (R u44 Z2226 44) 60),Z3352,Z4157⟩,⟨(R u7 Z1141 7),(R u44 Z2453 44),Z3780,(R u7 Z1141 7)⟩,⟨Z1554,(R u101 Z2736 101),Z3936,Z1554⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1631 u28 28) u64 64),(R u56 Z2807 56),(R (R Z3984 u84 84) u96 96)⟩,⟨(R u90 (R u76 Z478 76) 90),Z1958,(R (R Z3181 u58 58) u64 64),Z4099⟩,⟨(R u76 Z802 76),Z2336,Z3510,(R u76 Z802 76)⟩,⟨(R u56 Z1202 56),Z2541,Z3860,(R u56 Z1202 56)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1752,(R u57 Z2919 57),(R Z4037 u91 91)⟩,⟨(R u92 (R u76 Z575 76) 92),(R Z2060 u120 120),(R Z3234 u64 64),Z4117⟩,⟨(R (R Z913 u84 84) u86 86),Z2369,Z3615,(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1362 u28 28),Z2630,Z3884,(R Z1362 u28 28)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u44 Z1833 44),(R u60 (R u57 Z3000 57) 60),Z4056⟩,⟨Z676,Z2170,(R (R (R Z3315 u96 96) u120 120) u124 124),Z4139⟩,⟨Z1067,Z2414,Z3689,Z1067⟩,⟨Z1504,Z2663,Z3920,Z1504⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z1898 101),(R u57 Z3111 57),(R Z4074 u96 96)⟩,⟨(R u71 Z745 71),(R u60 (R u44 Z2237 44) 60),Z3384,(R u71 Z745 71)⟩,⟨(R u71 Z1167 71),Z2477,Z3789,(R u71 Z1167 71)⟩,⟨Z1559,(R u56 Z2754 56),(R Z3963 u91 91),Z1559⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u37 (R u1 Z1678 1) 37),Z2824,(R Z3988 u84 84)⟩,⟨(R u90 (R u76 Z482 76) 90),(R u37 (R u7 Z1974 7) 37),Z3200,Z4103⟩,⟨(R u65 Z847 65),Z2346,Z3530,(R u65 Z847 65)⟩,⟨(R u57 Z1248 57),(R Z2567 u58 58),Z3866,(R u57 Z1248 57)⟩⟩,⟨⟨(R u76 Z182 76),Z1758,(R u57 Z2925 57),(R Z4041 u91 91)⟩,⟨Z605,(R u121 Z2096 121),Z3244,Z4121⟩,⟨Z926,Z2373,Z3619,Z926⟩,⟨(R Z1366 u28 28),Z2646,(R Z3899 u84 84),(R Z1366 u28 28)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1868 u108 108),(R u57 Z3010 57),Z4060⟩,⟨Z702,Z2207,Z3321,Z4145⟩,⟨(R u22 Z1080 22),Z2430,Z3746,(R u22 Z1080 22)⟩,⟨Z1516,(R u60 Z2667 60),Z3924,Z1516⟩⟩,⟨⟨Z387,(R u37 Z1906 37),(R u121 Z3132 121),Z4082⟩,⟨(R u71 Z751 71),(R u37 Z2291 37),Z3424,(R u71 Z751 71)⟩,⟨(R u71 Z1174 71),(R Z2486 u108 108),Z3824,(R u71 Z1174 71)⟩,⟨Z1566,(R u56 Z2765 56),Z3967,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1594,(R u22 Z2772 22),Z3973⟩,⟨(R u65 Z431 65),(R u101 Z1932 101),(R u121 Z3143 121),Z4088⟩,⟨Z774,(R u101 Z2317 101),Z3469,Z774⟩,⟨(R u22 Z1193 22),(R u57 Z2497 57),Z3830,(R u22 Z1193 22)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1712,(R Z2856 u120 120),(R Z3993 u84 84)⟩,⟨Z509,Z2011,(R Z3209 u122 122),Z4108⟩,⟨Z864,Z2358,Z3577,Z864⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z2589 u122 122),Z3876,(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨(R u22 Z267 22),Z1799,(R u121 Z2938 121),(R Z4048 u91 91)⟩,⟨Z635,Z2112,Z3260,Z4130⟩,⟨Z977,Z2380,Z3651,Z977⟩,⟨Z1495,(R u56 Z2654 56),(R Z3909 u96 96),Z1495⟩⟩,⟨⟨(R u7 Z336 7),(R u37 (R Z1888 u5 5) 37),(R u121 Z3037 121),(R Z4067 u96 96)⟩,⟨(R u7 Z710 7),(R Z2220 u108 108),Z3333,Z4152⟩,⟨(R u22 Z1102 22),(R u44 Z2446 44),Z3775,(R u22 Z1102 22)⟩,⟨(R u90 Z1545 90),(R u37 Z2710 37),Z3929,(R u90 Z1545 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1627 u28 28),(R (R Z2802 u86 86) u120 120),Z3979⟩,⟨(R u76 Z470 76),(R u101 Z1938 101),Z3158,Z4092⟩,⟨(R u76 Z791 76),Z2332,Z3505,(R u76 Z791 76)⟩,⟨Z1199,(R u121 Z2525 121),Z3854,Z1199⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1749,(R (R u56 Z2883 56) u64 64),(R Z4034 u91 91)⟩,⟨(R u76 Z523 76),(R u56 Z2031 56),Z3231,Z4114⟩,⟨(R u22 Z883 22),Z2366,Z3596,(R u22 Z883 22)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z2616,Z3881,(R u92 (R u90 Z1325 90) 92)⟩⟩,⟨⟨(R u7 Z306 7),Z1818,(R u121 Z2942 121),Z4052⟩,⟨(R Z647 u69 69),(R (R Z2167 u108 108) u122 122),Z3293,Z4134⟩,⟨Z1023,Z2404,Z3666,Z1023⟩,⟨Z1500,(R u56 Z2660 56),Z3916,Z1500⟩⟩,⟨⟨(R u7 Z342 7),(R u101 Z1892 101),Z3105,(R Z4071 u96 96)⟩,⟨(R u7 Z723 7),(R u60 (R u44 Z2229 44) 60),Z3353,Z4160⟩,⟨(R u7 Z1146 7),(R Z2459 u64 64),Z3783,(R u7 Z1146 7)⟩,⟨Z1556,(R u101 Z2742 101),Z3937,Z1556⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1632 u28 28) u64 64),(R u56 Z2811 56),(R Z3985 u84 84)⟩,⟨(R u76 Z479 76),(R u37 (R u7 Z1962 7) 37),(R (R Z3184 u58 58) u64 64),Z4100⟩,⟨(R u1 Z823 1),Z2339,Z3512,(R u1 Z823 1)⟩,⟨(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R Z2562 u58 58),Z3861,(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120)⟩⟩,⟨⟨Z141,Z1753,(R u57 Z2920 57),(R Z4038 u91 91)⟩,⟨(R u92 (R u76 Z580 76) 92),Z2064,(R Z3235 u64 64),Z4118⟩,⟨Z917,Z2370,Z3616,Z917⟩,⟨(R Z1363 u28 28),Z2641,Z3886,(R Z1363 u28 28)⟩⟩,⟨⟨(R u71 Z319 71),Z1847,(R u60 (R u57 Z3001 57) 60),Z4057⟩,⟨Z685,(R u44 Z2171 44),(R (R (R Z3316 u96 96) u120 120) u124 124),Z4140⟩,⟨(R (R Z1070 u69 69) u86 86),Z2415,Z3691,(R (R Z1070 u69 69) u86 86)⟩,⟨(R u22 Z1509 22),(R u60 (R u56 Z2664 56) 60),Z3921,(R u22 Z1509 22)⟩⟩,⟨⟨(R u71 Z364 71),(R u101 Z1899 101),(R u57 Z3112 57),(R Z4077 u96 96)⟩,⟨(R u71 Z746 71),(R u60 (R u44 Z2240 44) 60),Z3385,(R u71 Z746 71)⟩,⟨(R u71 Z1169 71),(R Z2482 u108 108),Z3820,(R u71 Z1169 71)⟩,⟨Z1560,(R u56 Z2755 56),Z3964,Z1560⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 (R u65 Z1692 65) 101),Z2832,(R Z3989 u84 84)⟩,⟨(R u90 Z483 90),(R u101 (R u71 Z1988 71) 101),Z3204,Z4104⟩,⟨(R u65 Z849 65),Z2348,Z3534,(R u65 Z849 65)⟩,⟨(R u57 Z1250 57),Z2579,Z3868,(R u57 Z1250 57)⟩⟩,⟨⟨(R u76 Z185 76),Z1760,(R u57 Z2927 57),(R Z4042 u91 91)⟩,⟨Z609,(R u121 Z2100 121),Z3246,Z4122⟩,⟨Z935,Z2374,Z3620,Z935⟩,⟨Z1447,Z2647,(R Z3900 u84 84),Z1447⟩⟩,⟨⟨(R u71 Z328 71),(R Z1869 u108 108),(R u57 Z3011 57),Z4063⟩,⟨Z703,Z2211,Z3322,Z4146⟩,⟨(R u22 Z1094 22),Z2432,Z3756,(R u22 Z1094 22)⟩,⟨(R u22 Z1520 22),Z2676,Z3925,(R u22 Z1520 22)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 Z1907 37),(R u121 Z3136 121),Z4083⟩,⟨Z758,Z2299,Z3427,Z758⟩,⟨(R u71 Z1175 71),(R Z2487 u108 108),Z3825,(R u71 Z1175 71)⟩,⟨Z1568,(R u56 (R u22 Z2766 22) 56),Z3968,Z1568⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
