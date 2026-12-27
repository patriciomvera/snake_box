import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2451551 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12684992669) (lf 17249050817) (lf 141839281831940)) (node (lf 7822122132367603810436) (lf 62127843385361) (lf 3424613) (lf 7822122132367603810436)) (node (lf 2886000675) (lf 17248690337) (lf 1638472) (lf 2886000675)) (node (lf 35737416622125) (lf 139104127590605) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 22541666164741) (lf 35738356228129) (lf 3375385) (lf 22541666164741)) (node (lf 972861642219094152) (lf 102762974708232082422267924) (lf 3252619) (lf 972861642219094152)) (node (lf 11342749829) (lf 130307766132901) (lf 138554572243056) (lf 11342749829)) (node (lf 132504104607919) (lf 132506789224625) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 918820095555379332) (lf 55531042021381) (lf 3178801) (lf 918820095555379332)) (node (lf 121506840682645) (lf 14564368585) (lf 3539327) (lf 121506840682645)) (node (lf 22542605918217) (lf 7047028777) (lf 22542605918217) (lf 22542605918217)) (node (lf 12617810068) (lf 17181769944) (lf 12617810068) (lf 12617810068))) (node (node (lf 10403094675) (lf 1044953874766045320) (lf 3342673) (lf 10403094675)) (node (lf 35736342749213) (lf 16980353237) (lf 131951865233436) (lf 35736342749213)) (node (lf 90673421238059478307651620) (lf 68726792478821) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 68723839311917) (lf 140754468831452) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 10872832132) (lf 1564735) (lf 17248952513) (lf 10872832132)) (node (lf 10201784466) (lf 14027399313) (lf 3359079) (lf 10201784466)) (node (lf 11476967587) (lf 1153043564894748832) (lf 2064508) (lf 11476967587)) (node (lf 26941055115281) (lf 1957999) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 110512261111941) (lf 96716463925156082222497824) (lf 3440925) (lf 110512261111941)) (node (lf 32437539397651) (lf 120960776315076) (lf 3375485) (lf 32437539397651)) (node (lf 15369347237) (lf 127558718357668) (lf 15369347237) (lf 15369347237)) (node (lf 132504104607917) (lf 9445818464106941382832) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 1433745) (lf 1026932878649892996) (lf 3440961) (lf 1433745)) (node (lf 8117414157133615939724) (lf 1777817) (lf 105563317338136) (lf 8117414157133615939724)) (node (lf 97318121824421) (lf 16175145189) (lf 97318121824421) (lf 97318121824421)) (node (lf 104466222637226) (lf 8389615675) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 46731190542357) (lf 1925339) (lf 3473749) (lf 46731190542357)) (node (lf 106113677910173) (lf 16980353181) (lf 109962437656616) (lf 106113677910173)) (node (lf 8707709976289488486540) (lf 68727060930605) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 106115557187757) (lf 1153060608667254972) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 13221568645) (lf 106115691405487) (lf 3514795) (lf 13221568645)) (node (lf 31337759301653) (lf 6107603027) (lf 3506535) (lf 31337759301653)) (node (lf 24741763391493) (lf 876643) (lf 125357211287616) (lf 24741763391493)) (node (lf 62125695672337) (lf 16040935598) (lf 62125695672337) (lf 62125695672337))) (node (node (lf 756688309946753156) (lf 96718788228420168508112928) (lf 3309863) (lf 756688309946753156)) (node (lf 102814874558611) (lf 1540279456575832086) (lf 3473789) (lf 102814874558611)) (node (lf 2751782947) (lf 1612345847780524070) (lf 2751782947) (lf 2751782947)) (node (lf 132504104607889) (lf 958547) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 10805715085) (lf 44535120453641) (lf 3375433) (lf 10805715085)) (node (lf 12819112095) (lf 1810525) (lf 131951596797976) (lf 12819112095)) (node (lf 1044931881915941000) (lf 16175145161) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1548349) (lf 68726792364093) (lf 1548349) (lf 1548349))) (node (node (lf 10537312403) (lf 14027432133) (lf 3408215) (lf 10537312403)) (node (lf 10805813401) (lf 778331) (lf 1409068) (lf 10805813401)) (node (lf 11879702695) (lf 139104396091627) (lf 11879702695) (lf 11879702695)) (node (lf 12685107357) (lf 2105473) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 11074183301) (lf 105015844126878) (lf 3162383) (lf 11074183301)) (node (lf 84628054252200188107210760) (lf 1744981) (lf 3457393) (lf 84628054252200188107210760)) (node (lf 11342749859) (lf 107598678076773038304280612) (lf 131954818023496) (lf 11342749859)) (node (lf 91882494582086001678942224) (lf 111225898279995991999184944) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 24740957921293) (lf 1153027620096835744) (lf 3391789) (lf 24740957921293)) (node (lf 85837127663781805736280084) (lf 5973385241) (lf 3408255) (lf 85837127663781805736280084)) (node (lf 11678310562) (lf 7047258185) (lf 11678310562) (lf 11678310562)) (node (lf 12684927125) (lf 13651140117477859147826) (lf 12684927125) (lf 12684927125))) (node (node (lf 14027202705) (lf 128107132035209) (lf 3490121) (lf 14027202705)) (node (lf 14966579351) (lf 16980353243) (lf 1277980) (lf 14966579351)) (node (lf 1053937981860438178) (lf 16040960235) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 33539064438813) (lf 114852675792889672121417788) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 14295441557) (lf 15906480325) (lf 3318163) (lf 14295441557)) (node (lf 12953329817) (lf 14832836817) (lf 131952938975276) (lf 12953329817)) (node (lf 12819226791) (lf 139104396091621) (lf 12819226791) (lf 12819226791)) (node (lf 12953559213) (lf 17249050865) (lf 12953559213) (lf 12953559213))))) (node (node (node (node (lf 1204357) (lf 16980091053) (lf 2105585) (lf 1204357)) (node (lf 1237015) (lf 1513254010118275088) (lf 3457381) (lf 1237015)) (node (lf 3422871587) (lf 1153043565163249872) (lf 1736788) (lf 3422871587)) (node (lf 35737416622121) (lf 139104127590573) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 40133852209157) (lf 35738222010417) (lf 3408153) (lf 40133852209157)) (node (lf 972865490711134344) (lf 102762974726246480931749908) (lf 3449251) (lf 972865490711134344)) (node (lf 15369314469) (lf 128108474179749) (lf 15369314469) (lf 15369314469)) (node (lf 106114751766697) (lf 9445818464107210014928) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 918828891648401540) (lf 125908377215173) (lf 3350935) (lf 918828891648401540)) (node (lf 121506572181645) (lf 14564368537) (lf 85772107743256) (lf 121506572181645)) (node (lf 89464347826474012186542088) (lf 62129454227529) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12617810068) (lf 1024123) (lf 12617810068) (lf 12617810068))) (node (node (lf 1220629) (lf 181426532859980) (lf 3375445) (lf 1220629)) (node (lf 35736342732825) (lf 14832803997) (lf 138548935098396) (lf 35736342732825)) (node (lf 90673421238059478307602444) (lf 68727060930661) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 68723839311901) (lf 140754468831420) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 78582687194285503361908741) (lf 4362592315) (lf 3195139) (lf 78582687194285503361908741)) (node (lf 10604437650) (lf 16174948497) (lf 3408231) (lf 10604437650)) (node (lf 1351717) (lf 1153042465383121056) (lf 125356808634426) (lf 1351717)) (node (lf 62125695672361) (lf 925807) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 92919001391241) (lf 96718788228421268288241712) (lf 3522845) (lf 92919001391241)) (node (lf 50029725442067) (lf 120960776315028) (lf 3391869) (lf 50029725442067)) (node (lf 15369281669) (lf 1062977070777794724) (lf 15369281669) (lf 15369281669)) (node (lf 106114751733905) (lf 9445818463007429755056) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 1433759) (lf 1026937276964839556) (lf 3473729) (lf 1433759)) (node (lf 1302559) (lf 14564270233) (lf 109961363914776) (lf 1302559)) (node (lf 1044931881915957412) (lf 15638241481) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 104466222637210) (lf 1007707) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 46730922074117) (lf 15705260236) (lf 3490133) (lf 46730922074117)) (node (lf 10805829789) (lf 139103053652125) (lf 125355600674856) (lf 10805829789)) (node (lf 8707709976289488437388) (lf 68726792429645) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 106115557187741) (lf 1720445434587889758) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 10000375941) (lf 106115691405471) (lf 3522821) (lf 10000375941)) (node (lf 31337759301641) (lf 5704933395) (lf 3375473) (lf 31337759301641)) (node (lf 55528357437477) (lf 1876069) (lf 131954281152576) (lf 55528357437477)) (node (lf 35737416572945) (lf 1974385) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 900803498022609028) (lf 1153027620231151792) (lf 3375401) (lf 900803498022609028)) (node (lf 120409073868947) (lf 1540282755513368598) (lf 3539325) (lf 120409073868947)) (node (lf 3154452519) (lf 1612349146718060582) (lf 3154452519) (lf 3154452519)) (node (lf 8855234388183685070992) (lf 1007715) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 10805715081) (lf 99135754527527676485877828) (lf 3408201) (lf 10805715081)) (node (lf 14966595743) (lf 68725718605853) (lf 138548666662936) (lf 14966595743)) (node (lf 58826892337187) (lf 16175145129) (lf 58826892337187) (lf 58826892337187)) (node (lf 35738222026797) (lf 114852675792889672658419804) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 14295408787) (lf 14832771277) (lf 3424599) (lf 14295408787)) (node (lf 106113677893777) (lf 778271) (lf 102266124582956) (lf 106113677893777)) (node (lf 12819243183) (lf 132507057873069) (lf 12819243183) (lf 12819243183)) (node (lf 16980091067) (lf 8658067569) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 13221666949) (lf 1581121) (lf 3211535) (lf 13221666949)) (node (lf 84628054252200188107194376) (lf 102762974726248130400632900) (lf 3482023) (lf 84628054252200188107194376)) (node (lf 11611185315) (lf 107598382910851810972958756) (lf 138551887888456) (lf 11611185315)) (node (lf 106114751783085) (lf 111225898279995991730552880) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 24740957888517) (lf 1613893) (lf 3440941) (lf 24740957888517)) (node (lf 85837127663781805736230924) (lf 5973286937) (lf 3441023) (lf 85837127663781805736230924)) (node (lf 1384489) (lf 7047258153) (lf 1384489) (lf 1384489)) (node (lf 1540260) (lf 8389566565) (lf 1540260) (lf 1540260))) (node (node (lf 1204243) (lf 1044953874766045380) (lf 3539273) (lf 1204243)) (node (lf 14966841503) (lf 14832853149) (lf 102265050841116) (lf 14966841503)) (node (lf 1417261) (lf 15906726059) (lf 1417261) (lf 1417261)) (node (lf 68723570860077) (lf 114852565098911132447113276) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 10537312389) (lf 15906611405) (lf 3514795) (lf 10537312389)) (node (lf 12953329809) (lf 14832836769) (lf 138550008840236) (lf 12953329809)) (node (lf 16040452263) (lf 132507057823949) (lf 16040452263) (lf 16040452263)) (node (lf 12953559197) (lf 2105597) (lf 12953559197) (lf 12953559197))))) (node (node (node (node (lf 1335429) (lf 16980091037) (lf 17248952513) (lf 1335429)) (node (lf 1677910035) (lf 16174948557) (lf 3506533) (lf 1677910035)) (node (lf 3422904355) (lf 1153043565163249824) (lf 1867876) (lf 3422904355)) (node (lf 62126769446959) (lf 139104127393965) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 40134926082057) (lf 35737953509409) (lf 3424537) (lf 40134926082057)) (node (lf 972865490711117960) (lf 102762974726248130400518164) (lf 3187075) (lf 972865490711117960)) (node (lf 125905424130181) (lf 129757943210180) (lf 125905424130181) (lf 125905424130181)) (node (lf 132503030833321) (lf 9445818464107210014896) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 148437157003280) (lf 125908377182341) (lf 3375425) (lf 148437157003280)) (node (lf 6936696433977169445004) (lf 1777865) (lf 94568200896536) (lf 6936696433977169445004)) (node (lf 89464347826477860678582280) (lf 62129454227497) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35737953443865) (lf 8389615723) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 46730922074131) (lf 1794253) (lf 3391829) (lf 46730922074131)) (node (lf 35736342732817) (lf 16980353229) (lf 94569274638376) (lf 35736342732817)) (node (lf 130304812916909) (lf 62129722662957) (lf 130304812916909) (lf 130304812916909)) (node (lf 68723570745373) (lf 140754468700348) (lf 68723570745373) (lf 68723570745373)))) (node (node (node (lf 10000343173) (lf 4362592303) (lf 3227907) (lf 10000343173)) (node (lf 1253401) (lf 1080978823225868432) (lf 3424615) (lf 1253401)) (node (lf 55528088969251) (lf 827491) (lf 109964048269376) (lf 55528088969251)) (node (lf 35737416605713) (lf 909419) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 110512261177481) (lf 96718788228421268288241696) (lf 3211559) (lf 110512261177481)) (node (lf 50031738724379) (lf 118761551593620) (lf 3416479) (lf 50031738724379)) (node (lf 8412490009117514285188) (lf 1612349146718289990) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 132504104607913) (lf 1007733) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 11678236816) (lf 598087) (lf 3522881) (lf 11678236816)) (node (lf 6375858207) (lf 14967087323) (lf 116558433779736) (lf 6375858207)) (node (lf 1044928033423917192) (lf 15638241449) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 855787295844155546) (lf 1007675) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 10268876947) (lf 7315529805) (lf 3539285) (lf 10268876947)) (node (lf 106113677910169) (lf 9298154428528259072156) (lf 131952670539816) (lf 106113677910169)) (node (lf 4228243495) (lf 68726792429613) (lf 4228243495) (lf 4228243495)) (node (lf 139101174472891) (lf 1720445434587889726) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 11074117765) (lf 105565935583406) (lf 3547567) (lf 11074117765)) (node (lf 84628054144109948558278664) (lf 745555) (lf 3408241) (lf 84628054144109948558278664)) (node (lf 55528088969221) (lf 59930162274341) (lf 138551351017536) (lf 55528088969221)) (node (lf 62126769446953) (lf 62129856946257) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 900812294115631236) (lf 1153027620231151776) (lf 3424553) (lf 900812294115631236)) (node (lf 981871590655615122) (lf 1777753) (lf 3359103) (lf 981871590655615122)) (node (lf 1324083581899038754) (lf 1908841) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 8855301943827497320592) (lf 1007699) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 11879456905) (lf 99135754527523827993837576) (lf 3424585) (lf 11879456905)) (node (lf 12819095707) (lf 68725718556701) (lf 92369446043676) (lf 12819095707)) (node (lf 102816082665643) (lf 15638012073) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738222026781) (lf 114852675792889672658419772) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 10537345173) (lf 14027432077) (lf 3473751) (lf 10537345173)) (node (lf 12953329821) (lf 14967062686) (lf 109962706092076) (lf 12953329821)) (node (lf 16040468655) (lf 139104127639781) (lf 16040468655) (lf 16040468655)) (node (lf 103916399599773) (lf 8658067521) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 13221798021) (lf 35738356260921) (lf 3244303) (lf 13221798021)) (node (lf 88520954912905) (lf 102762089264516544363790356) (lf 3359091) (lf 88520954912905)) (node (lf 15369281699) (lf 107598678058756990325784612) (lf 131956697071716) (lf 15369281699)) (node (lf 106114751783081) (lf 111225898279994892218925104) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 42334217805837) (lf 55531042054213) (lf 3457325) (lf 42334217805837)) (node (lf 103914386186389) (lf 48933972287513) (lf 3473791) (lf 103914386186389)) (node (lf 26940786663461) (lf 7584161865) (lf 26940786663461) (lf 26940786663461)) (node (lf 1540244) (lf 8389566549) (lf 1540244) (lf 1540244))) (node (node (lf 3422773267) (lf 972891882211803272) (lf 3195211) (lf 3422773267)) (node (lf 8191210140627843104918) (lf 139103053766813) (lf 109961632350236) (lf 8191210140627843104918)) (node (lf 33538393350181) (lf 1941613) (lf 33538393350181) (lf 33538393350181)) (node (lf 68723570860061) (lf 114852675792886373586534460) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 14295474325) (lf 14832738445) (lf 3375461) (lf 14295474325)) (node (lf 1335331) (lf 14832771233) (lf 1523770) (lf 1335331)) (node (lf 16040583343) (lf 132507057823917) (lf 16040583343) (lf 16040583343)) (node (lf 16980123837) (lf 17249050817) (lf 16980123837) (lf 16980123837))))) (node (node (node (node (lf 1335443) (lf 9298023808194401632412) (lf 2105537) (lf 1335443)) (node (lf 2080579607) (lf 16174948553) (lf 3539301) (lf 2080579607)) (node (lf 11208532131) (lf 1153043565163184288) (lf 1966192) (lf 11208532131)) (node (lf 35737416605737) (lf 8855504637150434525356) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 9740205143287027277828) (lf 70922862534705) (lf 3522841) (lf 9740205143287027277828)) (node (lf 32437673631771) (lf 119311307415701) (lf 3219847) (lf 32437673631771)) (node (lf 11611185285) (lf 129757943210148) (lf 11611185285) (lf 11611185285)) (node (lf 106114751766673) (lf 9445818464107209818288) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1302673) (lf 954875284611965060) (lf 3408193) (lf 1302673)) (node (lf 8117414157133615939732) (lf 14564270233) (lf 1245208) (lf 8117414157133615939732)) (node (lf 89464347826477860678565896) (lf 57731139051561) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 855787295844155546) (lf 8389615707) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 15944596496389) (lf 1925325) (lf 3424597) (lf 15944596496389)) (node (lf 35736342700049) (lf 14832738461) (lf 1376296) (lf 35736342700049)) (node (lf 8707709976289488486564) (lf 68727060930637) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12953559227) (lf 139104060407996) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 11074084997) (lf 4362592287) (lf 3252619) (lf 11074084997)) (node (lf 13745439023113) (lf 696403) (lf 3457383) (lf 13745439023113)) (node (lf 55528357404707) (lf 6778806307) (lf 116561118134336) (lf 55528357404707)) (node (lf 62126769446957) (lf 909359) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 110512261243017) (lf 96718788228421268288176160) (lf 3227943) (lf 110512261243017)) (node (lf 102815008792731) (lf 1540282755513466950) (lf 3441021) (lf 102815008792731)) (node (lf 1368103) (lf 1612349146718289958) (lf 1368103) (lf 1368103)) (node (lf 132503030800529) (lf 958563) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 5435957257) (lf 1646665) (lf 3547567) (lf 5435957257)) (node (lf 10805829783) (lf 14832853147) (lf 125354526933016) (lf 10805829783)) (node (lf 1044931881915957384) (lf 128108474212521) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 103366643761306) (lf 2072701) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 117108257235091) (lf 5436448781) (lf 3359063) (lf 117108257235091)) (node (lf 12953329823) (lf 1826911) (lf 138549740404776) (lf 12953329823)) (node (lf 7449600047) (lf 59930162339885) (lf 7449600047) (lf 7449600047)) (node (lf 12685107373) (lf 1720445434587758654) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 13221601413) (lf 105565935583390) (lf 3326217) (lf 13221601413)) (node (lf 84628054252196339615170568) (lf 679955) (lf 3441009) (lf 84628054252196339615170568)) (node (lf 55528357404677) (lf 107598678076773038304280644) (lf 125357748158536) (lf 55528357404677)) (node (lf 62126769446929) (lf 111225898279995991999184976) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 1155085) (lf 1153027620231053472) (lf 3522857) (lf 1155085)) (node (lf 1286173) (lf 5973385289) (lf 3383707) (lf 1286173)) (node (lf 96218610196643) (lf 7584161893) (lf 96218610196643) (lf 96218610196643)) (node (lf 3959840803) (lf 811091) (lf 3959840803) (lf 3959840803))) (node (node (lf 14026940553) (lf 128106595131529) (lf 3457353) (lf 14026940553)) (node (lf 12819095703) (lf 68725718491165) (lf 94568469331996) (lf 12819095703)) (node (lf 102815948431523) (lf 1080992018976014504) (lf 102815948431523) (lf 102815948431523)) (node (lf 68723839311931) (lf 114852675792889672658288700) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10268876933) (lf 14832738501) (lf 3490135) (lf 10268876933)) (node (lf 106113677861009) (lf 14967087265) (lf 125355869110316) (lf 106113677861009)) (node (lf 12819226795) (lf 139104127639725) (lf 12819226795) (lf 12819226795)) (node (lf 139100906021021) (lf 8657969217) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 1122313) (lf 35738356228145) (lf 3293455) (lf 1122313)) (node (lf 972865490711134356) (lf 102762974726248130400632852) (lf 3391859) (lf 972865490711134356)) (node (lf 11611218085) (lf 107598678076773038304034852) (lf 138553766936676) (lf 11611218085)) (node (lf 132503030849705) (lf 132507192107217) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 112711552966797) (lf 55530236715013) (lf 3522861) (lf 112711552966797)) (node (lf 121506572230805) (lf 1777877) (lf 3506559) (lf 121506572230805)) (node (lf 31338833174565) (lf 7584161833) (lf 31338833174565) (lf 31338833174565)) (node (lf 1343636) (lf 7852564565) (lf 1343636) (lf 1343636))) (node (node (lf 10134659219) (lf 1044953874296242312) (lf 3244363) (lf 10134659219)) (node (lf 18144022470681) (lf 14832804045) (lf 125354795368476) (lf 18144022470681)) (node (lf 59927477723173) (lf 68727060930667) (lf 59927477723173) (lf 59927477723173)) (node (lf 35738221912093) (lf 141304224522429) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 14295408773) (lf 1712209) (lf 3391845) (lf 14295408773)) (node (lf 2617548835) (lf 14564335777) (lf 1572928) (lf 2617548835)) (node (lf 1450033) (lf 139104396091597) (lf 1450033) (lf 1450033)) (node (lf 139101174472877) (lf 141304224686273) (lf 139101174472877) (lf 139101174472877))))))
set_option maxRecDepth 524288 in
private def p2451551 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4a40df45978716165a2f5c1e104550ece24f83b3065917a608f85708913122419245e78146029402f808a8bcb094c196852b08a1178e03a81bc84e3061c114417586920c9413883ab074605d41c84489803a091a0a0c339061a050223ac3650731104e244832c828311c423a847f0826107418e825502820cc22f0c2d90bbe0f8a2b1c5630535177e1bb826a81a7034c17a45dd80e601fc004458187ca0f8c16c83808a7f0b841fd83e48a5b048408c800887bf0d541e083df03790e061ba83808a4f149c11844db89fa0f2428444a583ae136a117c18f06d208bc29683d488c706bc2c04395847a0efc18682bd049a161c2ad846308d214ac209832d072a094a128c11f03de06ea04dc4450892112c2958425083e0cb404d82510735019e00d824880430084033809a852f0a5414b84a4881f021c042840e8a7b0fac29e839689e715f429f839889b707440f081e309e6136c0dd811b0b8a06f22edc341049a095411d83248bb310142eb44b18a4a12c41ea45d7835207e411c45d586da14da1dbc317076e0a6a2e9c403050e0b14185458d838a01a4071858c8ba30d2c2d045cf89ae126400445cd8b8613622adc2b90ab516ce1008071038114e60ca853881bf0ae42d940a7814e037c05c43b9895e119c14d41b7836e0c3c1dc45cb87920774298459b8306083411545918252166a120c47f08ca090408a859081cf064c07382308b93063c2724111804204420a2c14701fe05122e3c37907c10e061c0826a8b8b01c42e1c07b0011170620084fe8b7f082c25645bd81260ac22ddc38b07d516e629e839888bf082c22f45a7810a10322d1c20d041e076209ec13d0461162e23f84528ac3121c18e453782260c6225ac561073112b61e6849e894f0fac29b82ae89470f3410584a1845612d424fc38b07d906260c4803902c50a7e149829e8937046c0dd449980e206f2247c1870b1511e629d83ec83a711e426b81d309b511ee194832704f309e4123447983aa077c2794477808e06ca221c1fd07fa0f921afc18506be15120e5c44303951176275836309d9110e0598008882f110c20b404588f20112217c4a1085d113e253845c8003129c000400b889e002a21bc44f086d10fe227843e88ab128c22a43b9895a0ee222cc47b08ed115e23d8458883f126c24c441d8936123a209c49b08ad0ee624f83b8808b107c02241d9883a0112005c413001502a60ec80a8893b0efc24e4589808e16222c8c3bf0b21161e1df85a68a9b00bc2a6440b8806168a05fc0bf0b0d085e1c5830d065d0006205800082af055c0e44215842e012c10a427d84f609f40b441c7838e0f5a1d3c27304f60e9a2dbc2f305e215121d2c389074908660248047043116d61e183d687df0f0c1f745b3851e0a7a0d5c3a9075609ec1ac826a815f07ac057419d83560672220c267088116c614782b08b0b00a42c245af855e11bc228409d80a6003404e80308b5b14ac25445ab86a60fe41e045a983de07022d3c28f056e08f41508563062d16960f881ba8b470d442d0c2c5078112de11e84b68b3f08040dd459d877a0f6c0e3c577053d02be10980af038d15ae12683308337069c0cd804c854b0a9402244838ad6120a2cdc1f9037516661dd842786c60f52212c4a30849105620a84268837106c0224597849a0c341964595841208da2c9c07d0379149e2938146886b128c21a4555824606ea293c5270869117e0ea855484c7117c131455581c608b225bc30d062d1276186828f0542155423184b70939164618e83b70541163e11e855a8b1b0af4012809a822304440a3458b83a608aa01fc03f02d509162938424824b0914092814d064e0ca413c8011048d162602481a7043208da2b6c3bb0ad911be25b846e8b0f018416780b48b0b04940a6458383fa0f92122c125048a0ca22c0c19f009915fe0d881a1009915f61e183d4809f095402782528af705ec0ba814e8aef12bc233c4a308cd117622e82628acb048c0df421184221592068c0d10aed07de0fb83e48af30d5416545478a7612a2083c14f020e0542244c54709110b2e16583c08aef05dc0264575823615c22b9c27904ee0f822b8c203037515be16485528adb0f0c1b683d4887b058c21e83d48ad7126c258456984860ca22b3c5530a291596109804c8ac7120c24d846888571054215443d8962126c21e419d833a01322b0c49508ff12b423f455f823206ea2aec26104be09c4125455b851e0a8221cc4ad087115660fe81bc8aaf01b40de438387060f8a2aac28f077e0ee22a9c3fb078115461fe83c08903128c240454f81f214422a6c34f024605322a5c34d0781152625a822e8a8f12dc2494545808a098c20d84a708b9150e15f82e385c60aaa2a0c2bf05c20aaa29fc4ab092914f629d84928a6b01cc0de44b58a6a12d229dc4b70969123624684a3097514e607182308a6f12ec239c4a308e514d625b84448a670ee41eb849d096e12a2037c06f055514c616a83d688d70df4094832688231044235452f845a14b622384ab895a12aa295c4b7091114a600180070259149e2518448815302ec05c803b0152029c207c001008a102c253841a881b0004207840c8a4b126c241444d882a1132232c4ad08c912960008263081a128422f444184d20bb220cc28b035e0ea2152c419094a110214ec29d07620a92291c2430551) (ReplayFast.packedGroup 6 0xfcc1e94093849a0aec186833d0bca095413f809305660ac417783b106060c5c17083630a11024615d83bf047a024206ec34d0a96048c2b280dd06520c9c1538278820306fc06ec01b065102260028029011213fa05ec5470959022628380890179032e0f9855e817b0fc428083fb0a12148c05e8505069a0c9c15d824d06520d741c5833d047611e41d783b1065a124422b84590b7a095205ec34306c60eec23c408987e2141c0858123023e141427880bd07f617c2002c4030009013e11d8328808b0ce4186856a800b041c1a98029029605fc0d781a508c6032c002812f0112042c09184c706a60f04280850509e2011411e80dc808b0d4c27f80bd0a0a0c3419c824d07820ad4027832d071a01141b7831b090e121421f845702c609bc129404f8916124423f845708b20c7412a83b10b7901161a984ff017a141419c824d07820ad409d8389071e011409a804f020210ec0b0835d06da0e8c28482f907c102f60e881df0a29013e22a8473009e09542db860a808b10b4218844f008a0bc414a85af009d00161a9814b035e0f0401480050112042c09180bd099e132c19c830d049a0cc4245847f057e1334075c23d077e0c7205ec2b50a02141405e80dd857e140a05ec24d047a0efc19c830d029d0226301814c800b0d4c083814b033e0f0415a80290272052400380050abe06fc0448063098e140412682bf0102140c10281f101d602f41478509042a0ef406e82ef055e11c4232855b047608f41948504829f0cc4048c48b0922119422c855b012216c20a5c353078200a415f814b04fe0a140a781230aca0ca400d824682970eac0a583a8829f0d4c1e082bf056a00a428085030a0a08f41df824d06720c342c585e506ba0e92083c3530052101408383c082970d641cf839102f601242bd83670295041e0d681070296053c007803300921064145839106b20eaa083c1ad02f60bfc145823702f204e40028033020d167614782d500d21672305c0930565182622c8484876f0f6c257846709020eda303c3bf096d0f6625582d107b109de15682ab04ee0922258c071037d0f761b184b104490f661ee83ad07b117fe1b4857c8bfb08341c783ec8ba70b142a940298052131a2d0c3c306c6174a291c1d10375046614785ac805300a411784fe812b01ec2914029812a00a41aa85a10a060fdc1c582c1078204642b481bb0a0a074419b83df07f614221efc3bb06c613ca08cc2c10216046409081230632002428280730a6a0f7c0e885f18a120d7e1dd835e8b9707c40de45ad80d20b540e345a1812a16840e88355058a154c28485ad06ba0da41b184f10bfe14122d6c3c3077a0fdc1ea8479095e0cdc2338505024606fc19480630476156a2d0c3f706aa06ec0858123023e0b142a9850509e214241dd81e106bd159e26c82050a29148e09081c28a2b136424c81bb037a04642e6451383c215b20e3c3bd038d0d7e1b1835f0449143e20184070a250c661558073001100a6014811f06aa0b1418c85fd09fd0c66205860682b305dc0ac428786da1672113c071001108961dd836302a30c3419b8318826f0d542d040298052131a056c3bd0b95021e1b484f0805b08040e1402980520d540bf8151003e052c097802d044e088c11281bb037e018c04380958816141a043c355031e0e2c27882510406080427e84db0a1213642df84c1097212f420a842b0956107404a8137010e1414056856905aa140a016c355005a0a1c264c4070b410a1e205851282f70eac1d4817b06b20e42016c02902fe0d540a5812f045e06ec0df81d100c60b142b3855307e60a1c2888329064e15a411d835d0a1e0a3c1de802c845f0b141aa85fc805b15f42bb82a0805305fc1aa814b025e0ad41e08029005a15a4264822f0bfa1442264c4c90806144a264c2b50bf908be15a822f07820fc42fe82878a2a0eec1b1838b037604dc0e885ac845f0ad42a94137861a0cdc197402d86aa0ad42fe850f05721322014c355056a0f041f8817f02a200a40a5802d043e088c112822f037e018c30484fd0a060f3403e807308060fec26c80090a0e142409b8197093e013426084b9019610ac25580ad05a20b4c16b85230be20eec28240ad832e02e41ec80ad050d182615a83c104a2100c303c4f1031e141a117c355056a087c111822507820ae420183fb09a2134c0c7822f098a094427e422f87920ef415a83c107e20ae420184d1045e13140dd8201093e130c25c84ab0b9518161aa802f02a100b61aa802d02a1128e01a80a2801b027c00680a288f30f0c1c5857d09e612a410f847881bf0b5406f43e7829601540a643c787ee128a1e2c11d03750d861e2836107a90dfe16983c6819f029406780a085d70bac1bf83e681d303cc074804c876b0ed41ed4603837e00340194601848e099c0ba45d3866e16e21b3c00f00650d7e241857c850f0d9c1af41ab84760aa2029c2c508060a1c12d8261002200c402980550ba60c2416681aa812f025c032806b00010b8e03e82e28b73127c1c585b88b170c5c2c582528bff047c19345fd880e0f021e3c3c707ad17ee201834907810cce1c583328bf3107423445f787e615f22fac29505e20e2c12684a68be7083410785448be306141af8545078a0f522f7c4ab0af904ce1c5820d02660cce24f848d066516b62d6857c842f0cdc10b45ed80f2)) (q (ReplayFast.packedGroup 6 0x1de1fd8213018607cc0fa855707ca01dc16c8109016901b6164806d0a02102c283849f097212ac0c6834b0aa614241de80b1017213640b085e2831b141c24f84bd083e0e2c282807b077e02ac0a9850909e2080c0c0c5710aea049c18d4161840213c2036c28f056e01b41d683c3079a142427e856f07f6030c0f98335035e0f8c190850480db0b2403685070bf604fe282801f021606fc031805d027e139a036c33d049a127c0a784bf097a124c22c841d00da139a0a9c18f08e90316289836d02260312099c3bd05aa0ee405840cb8012032c28540bb8a2e137428980bb09e9041623f834e81570cdc1b180aa81fb137c27b80bb823e00b205cc1e10bfd02c61de81e30a6102ae1e182f9044616e2036c195056e093405582f3026601b2055c28f056e0a1a054c29b039501b6126838b067a0a541cd8399065a09b414083110a89017619c81ac80b70e2c19b82a6807b0e2c1594037841200dc19884c70a1207cc1b3403982260d9403840378152087410f83bd0786131c19880ab09ce017408581230a5a141402d806d0ada0db4259843d087e00dc0b0803909b207c407880b080730f0c1de820f041a0b5401d803d0072168c206830f02a604142a282910a65017610e822100ba06fa055c33107860ef410e82c906c2136416a83d7095e12040c085050bf6141c1b4833f05f101761de83c306620d8426c82d507ae12cc215820f041a018c03b806d017202ec004803b007a00e407e85a3081a0a4c055805d0a8a0c44299418186da0c3419d8536823707cc17840a981520cc40f784f0815306f40dd8019098e155c004811b09e1010e08581ba800306040c6841b015200042148467008500fe27184b10386157c2e184e2802f0df41a4832b007e05ac00b8246812b07c404a4373823e167a1acc1ef06b10dbe0e881e103c60c7c25281bb06de0064128855f0b9d0cbe0f184c303c2129418f832f09890dc600284e685bb141c16e84d886df1354272832f815e17120b6c16d065d0a9620b846083330a940cc402d80ea00b2194c2430559053e1c5852b0a760eca090c1210af20d540a7431f83a206f2090c1bf02460482120c55f04820c6e2ab800883930ca40df40d586360ebc18f40b58392073c06a80b486cf07d40e481bb00da01dc084c1090011027e03a809e86c301d42e542dd87f20b741f2435f877a078c29785b486b304a40dd429b87a20a6a1a9c1870bd50d3e085831c86870c841f1412b86ee13c208ec12b023a0022198c20b09f90ca613b801d05590c961df858e860306541e342f183de13ea116c59b05e208b4180823084770c3419d823a83570a3c11e81ab04a50c1e1df8306862f0c3411e856306390c1e11e81408603064c2d142f181c203940ec40c589060c7a058c0b1018904860df812104ed0bae0ff838285570cec19c84e880370aa400d82aa80cf0aa4155857300cd0b9e1a883c085b70ff40f683e2855f10bc2d142418242090214fc18f06d20aca143c24d055d09ee1b483d484eb1524256411985720462120c0770385089e2bb83d2842708142f141f583e606f20a8c1290b51032623f81ca818f074411c40c383e606ea00ac3fb002902fe16180a480e301c40a840af83ea126a03dc07b06760cfc28e407b89d60cdc276406b87c609ec1f2406580d60902021c065053d004e0098507016e12640dd81bd0a2a01ec2e684e7044e04241e284f10a0a062c1b28043015e004c283821b0392073c10480bf018e14241e183f30185031e2e083e481870d142dc404381ea010a038c38b0969010e00980b7037606f428a807b044e101c11c823502e608640d9401585d20f92009c0f50bb2004c0d880c28027030c03880150afe101411a80d501b60324009804304ea0c1a038c0710afe030a038c015018e03542028234802b01c420482e701ea084c2bf81a90362005411a421381ea030e2048238802b03540e180c5002a010a060c36d047a0bc2038c0c309e2030403182d100f601f403a8071098e002417585090a06101411c82350afe084c27e84db03b6102c1e285010a0a0a3c15d828681870b6c061422780e2046c00440c380f606a4061816902d6042411342db84f60dcc16d826a85d70ffc2c182dd87c60bac16e837104d5025624c855f012a002217fc2c9027104ce1fb813282eb0dec0ba409b867a026a17cc3f308f10bc61de83b685670fcc27942a787e60f7a150c3bb07b90a561e585f4824b0cf41ca40918122049213cc3f306bd09a61f985a084a70cdc2cb405386a2014a11dc3bb0ba9039e0e280e6842b0eec1b041cb8672181a002c08d000907061fb85be835f08f41f183e506ba0b442b184b6835b0c341df828f049a0adc11e8331035717e41504083805e157200fc2b7049a0a3c1df830d067208f418e847d090a11bc22b8411056209541508083003e018c05041a582561804192419f8aba05ee03b8121037d05e61a983c0819f033c0454159869615a20a7c02f014a0c04130414d86ee0f8a0a5c48307b5052609681c082730d4c20183c0820f011c015808b014502ce0e28538812702cc003800304d2072c0ac81ce81230d3c2c2408986ea0f8a019c3e700660532002c00500521404283808901ba141419e838b0b2e0934245849108fe12ac22b84590122140c08382bf0356024a083c2d105c214241e183630776) (q (ReplayFast.packedGroup 6 0xae4019811b0a0e001c0008123069a14241de83c30a4600b2019c13b066214241e1812306de16b42d284d8803f0a6410d801e805b127c19384b906ba17ba00fc0ab098d003e1a68123012200ca005c33d049a0ccc1e18508800314140078007003e00b400085ab058a1402000c23d06720af400383fb061a0efc01b85e9051e06bc0e881f309fa0cc41e6856709e2038c034800b0b0e0174192849d06ba11b408183e1089a10ac1688229014e0002016c007005a00ec280402d800e0af41df85070ace01a40d5401f800e007c17f84c6803f007c1fb8506803f001c0078299003e00b201dc3550ba500b626380530a01007e0038507098e0e2c120801f0151003e2828509001e001c20583c307ea140403a818d06e613c2013c2b7064900561c58363078615f413c805b0952065c0c2852b0a76085c1f680ff022d003e283800f000e00542828007023600dc1df84fd079a0e2c0e08337098212e425e844d0956107c22f8153004e13ec271811f040200fa013c363094a0f5200ac5050236094409d80950a120cdc1c583bf07860dbc099811909ad003e003811b027600dc14c801509fa0f34105800f0a42147426884a50592032c28c818d09f2047c01684e1015a0b5425484b306be14ec22680e501c217f40cc822a801f0f340038299038212e4255803b077e003c0138053858a032a01dc51f099e0ef405c80ad01f9003e0e084b909560f3400383bf004e003c28d80ad0175003e1e6820b001d009e269832f084d005614c8251002a0b1406584d309a2133c262832f00750056128811b002a0d8401385210a3214740c684f8804f04ec013851b0a2e13d41b7803b831e016a013c02709c6137c0c684d6804f0e2c19e80270a3e13dc1de8132804f0e2c00f84fb078602c41b18160803f0cf406440158236134c26584cf031a1312007c49f091a094a003c4e7001e0fec01b801f002a02340298007012e0fec2c081f3004e13f2003c00f07f6007c00a808d00a6001c27e80c3006e009e1808506802b003c1fd801f0ba2007c205800f003e00dc00383fb018613f4127850500760054013806106020604268403b89fa081401d820300c30c0427c403b89fa00ec013c027018900ee180851c804f141c089818704160fdc1a28365091e111c224844b087210d420f818902c6051c1ce803b04de009c1528282800f0fec03681f307ca0f8c03582d90bbe0e1c1ad81cf016a000c00380610291007e00f800f006e02bc14c809f01ce02cc28040e787f601c2059c3fb0b0208140f9820309fa02cc062c30109c102ce10580e30b1a02cc21283f7089209c427c40af803e02bc28080c5001d030e0e8801501850316282839301ce031416e40e7840a1364062c2bd00d216342118465064902be280801f015e003a061c1d103a6030c2f083e481870b941c283e881671634122845e815f0fec28383f7015e074405984fd03aa005426c40b383a201b41f283e300d6136416c826b03be04aa057c0b309b201961028014803f019400783fb0532131c038800f07f60b24280850506820efc14782b7003e06bc08980a9840613c2038c34906f206941934065801e00dc03284c700e2027e1fd809783a21602041c2d904d501c616483fb0a0e0c0427e83c1018607cc1a14065801e0194263406d85d207da032c3570add003e0078508802f099c0ba400f89ce003c046807100a6003c03880650692005c0f0846b09e1005e1a4803700da0ae41fa83c3051e16b41de803705321364280834907ea0094041844d06a608ac278817f0252080400b406d85720fd41de820d041e14041a0802508d6020c2788437030e0444036408388b612cc2ed835d0af901b62268415086e039c0a2841b081e025a032c00f0a0a0aac0328501057a009404f40658a020fd41de823d018a009415c828f07860934278830704aa01b42d8845108b6114c27e853b089a01940db85fd010501b6280823d061a0ef403a806d049a02bc12a813f020a114a04fc23d077a0a3c126825508a6119423f80a88107039c207400f80e205c4038840b07860fd4263800f00eb053c282400f859203c403a8083013e178c0df8201001e04b401a8007008e022a0a7c501029e13620b8c4c702cb0b242fd414f847a01b2027c04f04a904fe26c85b30b9a16a2038c50909ce046c28383bd006e065419f838b026613c403885050252148c180835909f901c61b1805b00e2042c29140b38b1a0914059413383c20a7a08bc2af0269008e0ca84a0801700ec08b802300161582080c3f70416075413a40378436040401b411b87ea0fdc2904109843604060e28370806f00dc26383f702020bfc283410185920fdc283840b0bf604fc280408381e201d4052406d851e0adc0994037898e01b401b8299043602ac04140cb86aa00bc0cf40ab85fe0b24091834d01961814193802f0a9a05c42aa826102ca0a240da408381560b240bd82990a020d5404140ab85fe02ac28340cb82460d3408081088157093412782c905320cf41c5814f092605ec08480ab035a0f3427e811b0a3e07cc2ab80ca82370cf400f81530216046c0dd41ad893e12f4282841d04a502ae1e180aa831b144c1b68161895e12040e540c982a60d9406484948157127c25c84ab077a02ac05880b901f90426091834d08f501b601b84c700da0f0c1e6850909fa) (ReplayFast.packedGroup 6 0x13c2016c02d09e102960ad85288127056c049409d8bae13c2043c59109e101ee2c484f080db056c0d9406383f213c2030c2c906120c14139828c80bf028c02f80a480830b1c036403f800213fa014c40703f20b4401480af0a0603e407a808701de03ec03d82fd05f613f40cd823302ee06ec2c881bd04fa042c08f812700c60274125804104ba05a41ae84c7007e142400985050a020774030403f89d213ac14782b9007d02be0fc849b0bba07e40de402983f2126c01485dd037900a60fc80af0a0600a427e85d705a2141c284801309b60774034828f05720fcc0e340af83f208d411c819b01b6068c0148589014e131c16480a3001a0c2412c83c0815b06a4278407f878612bc24b84bb07a60e5c1f582d100fd02ae02380ed01b20032054c40505cd029e11a82390432035c0b9804c814307f407c84010469026e04d8134813f05bc0b6409b885e076204cc409046a08cc077857e812f101c170858280470fcc011406f8802025c0378236812f03ec2008236804702f4011404f857a013a04ac0f9017d0246186833901d500be01782c70145023620480f9046d004e00984d8810f07a407780fb03360844026815504fa073416782ec80ff0bbc13f8302808707f4021407d846608d4077819c80a305ac0b3805101a101ee07780fb009901d616c82e504d501ce025847680df03bc026406d851203ec1844067850a0b7c181406585a2160a022c3e505b20bdc02282f4801f0fcc0074015880a005200fc1e9003d01861de823d068e03542428481082212bc1da82a2800f0ef416a8227000d013e16a80c0808b036c11a403b82be05741cc4033849a16c430481ca803f00a400f80ed0335008e1e48022806305f41c8402d83fe0532014c239046a069c108402183d6009407980e904220082012c235047206c4108402383b609ea00ec1bf055a0074191825704ed00860d0823280230eec008823a803f08e411980f70421003600684a2802b0d44165400b880a0b0c1e0834906a201e4005401186da052a005c277055a000c005400f87160acc1cc83af0825002e00880cf0141001e03483bd01bd0016244832680030004002800b0a6a14b40dd4005800a002c007400580da0234002800b081600041608015000e0d2c121825f04b6015c194807f0061005628481e30089001e03d850707ee141428483bb000d002e000800500160744036801f03e6080c205810909fa141c18085c9078d002e0008005058a002c121815903720ab2005c0050816141c011802109fa074403680050816002c08d801509f6080401484e2802b001416281d100da00b409d82e3004a117c00a84de805b0f3410581d1005a00cc0ca822b088e12ac2cc84f70402137a019c4d504021392016c06d0053117c012c4450a760702011c021000a0b1410d815b05c6081a010c1f109b207bc0e8806d01c613c4002840b0a0e0014205800b0236063c1188447095614242b6850480170014036808d038a00a427584ef08ba13b403d83bb05f10016002800b0002007e01682bf0075002e002806d0016007c27e84e7004201bc073402180ca141c26c819501c6040200fc1f307f61602005c00500020fec005400f8a7e0002005c2bf00130b8403340058a1200041fa802100da00240028331011a003c019812f0a02002c283400584360014019812304a206fc291806300fa141c1c583f50a0213c426c833d031e04cc15d80e3075e026c118400980020084036800909fa139c0eb80230212007c2834023857e0d2423582e300450026000802100da018415f8009069211ac17184e7004713c408483f5030e140426c802506820aec12680e30462149c224810b08aa013a004c4e70a0e04241e183f500ea008c278820903de054403f807302ae002203ac369032a0fd419f838b0a0204cc1cc83af092614ac03a40218a12141401080610001021600d831880c3078c0e880458b261362010c02100020afc00a84e70272141a010c0010a0201b401084d900fa150a010c02107860fd412682bb021a04540e283bb01c601141ea821506fe0c541b58263052e050420680850561011625484b30a56113409e80448043093415d802506760c340e283f501c6149c0c1819300c20b4c16b8087084210cc0108099028604c4207408787ea14ac29d832d071a16dc2f983ee80c3038c15d8025038a0eec1e183f500c216d411f84a9096614ac2268415008a08b404c81310b4d01d6126838b067a0cb2037c2e107f6171a01dc3fb05c200ec033406d898e0004036806f00f2150404384ee80df01bc03a84ed010f0b0c03c812080eb01e403a856509cd01d603c831f002a1412036c4c7000201b403c85410a1101b6263800100da01be161807902ca102c0e4406d898e0004161806d00de141c1e183f5032a0cfc2dc85ed010d01be283819504d21412036c079063e0fd41988507037a06fc0ca833f071607bc02d84f10a0a0da408e839900de0f6424a40018002140a00ac3bb07ea0052030c3bb06760c3418e848307ad017619c805c8073062c01c4053877e014a01fc339007d01761df81ae80730cec01c4053856e06aa01fc3bf062d004e0fd8012806f07ec2f1401f83ae0c02003c38b054e065400a4001800e000400f80338806102c06e401f800e000400f802d87f600ec06e401f800e000408d801f051e)))) (q (q (ReplayFast.packedGroup 5 0x7f407c8235047201140b9807300820132006c00d080e0b2c1a5813709d60cd41de800703160da401b803d03ca1362006c001000a14741a5850f0595000e002850700060fcc1e18015071600340008511000a101c1e083570a9e145c14782b7049a129c17780610056017c083400d802e0054000850d001a0b5401b84d8802f0e2c1f983c3002a001419e801705a20b5426c80f1007e101c2a5830b060a09fc17780ab05ea14f41328369051a007c03d4017800213fc006c3f3002a0ef41e1800501f2101c2a5800b05de02ac2dd82f50972099416684ab06160f5c1468059018d002e20380f9000a0184184804700ae179a001c00109fe14241fd80030a961412001c0f90aa20fec00283570162003400b808b00be000c005804900aa086403740178096035c039806e801b03e400680a300920154037823903da086200ac2c9000213fc20383c10a0601e400e809480230eec1f9803880170b6c0f6809307010016002800b098d001600084ff080a001428182bf07820d24282800109fe001428184050052093c15f83c10692005c16881790042005400383c30022139a00bc2a900360924132828500ce034c1854005802a0f0c014800109fe0014003833900490016016800109fe10140188029057a0a6401080150786093c2828017000a0d742ce4031869214140148335002a0f0c00084ff000e009601880128043005400084ff080a0744010809909fa084407d8024806307940274015802a00a62058500802b142400084ff080a00c400a83130816002c26380090a060af40144031802a002c15a82bf0a0600b428484c700d208f400084ff080a010c04884850822019414e402d8002004c27f4029851e07f402e40158816000427f84050a0a0d241e082bf00e21422005c2ff0016005401f400b8806002a010c1db000d002e01f82c901f20f04014808d0472002c016828b04320c24185802103da0b3422082ed00620e9a016c2c9078200a404680f9005a00340458003800600d402f402d808e035c006402981f215fc1d080ab0611009e01680750b05001e059803f00c602bc04183cf0052014c2818051000e141c04e80f9098e004c03480270a020b140544083807e018c059850907ca01ac0168082800f00fc03180af016601441e783c30052014c281807f0592131c003801280ff0d8c1dd83f307820cd40dd838b021601fc240822480a70afc0424051800213fc0438504804f140c01384690a4a018c02981cb0122141c1ae810b015a02740288098800f0fcc1b180068167000420384fe81630bac2784029805213c2028c05109e101ce0ad8072803f007c27840af8936) (ReplayFast.packedGroup 3 0x5600084ff003604ec01680030a1207f400a401b800213fc00cc22f09cd005e2828005066e0e2c1f983bb06ca11f424984a9044a00ec2fb4005800a141a00ac1bb0ab2029400c8014801f0d940e5848508ae08f419e82bd049a0494007808f04a9003e1b2800e802b02dc040400f856e00ca006c2d90885002e126800e8007001428380030002001416483fb001a001c27f81fd014203e411c8045014e05cc10c800b005e01b2006c0770007000c00a83bf000213fc16480f9006e1364284838b080e0f0419a800700fe07940f382a709fa05fc2ca802280070b2401f8003002a001420382cb026e0d2c006851f004e)) (q (ReplayFast.packedGroup 2 0x1414273800307860fcc203830d066e005c295853b042e127c2dd8209013e033403e81d10542016c08781910135000e00084ff002a101c00182bf00121422001c505000a000c2638503001e140400ac019002a000427f80970a11005600a801987860014282802d03ca0fcc2cc84af0902000427f823b0031) (q (ReplayFast.packedGroup 1 0x1c0f283690316002a004c00309ce101c004400380061322000c0890001002606e800080070d2c000c0070a0a001400080110005000600084ff000a) (ReplayFast.packedGroup 0 0xfc001850907fa07f4000806b001a09aa001c009000a0cfc00180130a02)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2451551 : (runProg 5 (evenMask 217) (s2451551,get4 s2451551 0) p2451551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h48 h90 h92 h123 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u43 := (R (R (R Z4042 u27 27) u91 91) u107 107)
  have u112 := (R (R (R Z4043 u27 27) u48 48) u91 91)
  have u51 := (R (R (R Z4045 u27 27) u91 91) u115 115)
  have u63 := (R (R (R Z4049 u27 27) u91 91) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have good : Claims4 f s2451551 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u90 Z1543 90),(R u112 Z3306 112),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z488,Z2030,Z3778,Z488⟩,⟨(R u1 Z823 1),(R u112 Z2481 112),(R (R Z4038 u27 27) u91 91),(R u1 Z823 1)⟩,⟨Z1184,Z2796,Z1184,Z1184⟩⟩,⟨⟨Z155,Z1612,Z3432,Z155⟩,⟨(R Z596 u92 92),Z2141,Z3854,(R Z596 u92 92)⟩,⟨(R u90 Z904 90),Z2580,Z4163,(R u90 Z904 90)⟩,⟨Z1217,Z2904,Z1217,Z1217⟩⟩,⟨⟨(R Z295 u69 69),Z1732,Z3545,(R Z295 u69 69)⟩,⟨Z691,(R u124 Z2263 124),Z3886,Z691⟩,⟨Z973,(R u51 Z2657 51),Z973,Z973⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R Z1869 u99 99),Z3696,(R u65 Z418 65)⟩,⟨Z761,(R u112 Z2367 112),Z3976,Z761⟩,⟨Z1098,Z2758,Z1098,Z1098⟩,⟨Z1515,(R (R Z3205 u122 122) u125 125),Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1553,(R u112 Z3310 112),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R (R Z543 u67 67) u91 91) u107 107),(R u112 Z2055 112),Z3784,(R (R (R Z543 u67 67) u91 91) u107 107)⟩,⟨(R u65 Z843 65),(R u112 Z2486 112),(R (R Z4048 u27 27) u91 91),(R u65 Z843 65)⟩,⟨Z1194,Z2806,Z1194,Z1194⟩⟩,⟨⟨Z183,Z1627,Z3454,Z183⟩,⟨Z605,(R (R Z2164 u105 105) u122 122),Z3873,Z605⟩,⟨(R u90 Z908 90),(R (R Z2591 u113 113) u122 122),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1223,Z2910,Z1223,Z1223⟩⟩,⟨⟨(R u71 Z321 71),(R Z1761 u97 97),Z3616,(R u71 Z321 71)⟩,⟨Z702,(R u124 (R u112 Z2268 112) 124),Z3945,Z702⟩,⟨Z997,(R u124 Z2684 124),Z997,Z997⟩,⟨(R (R Z1495 u89 89) u125 125),(R u57 Z3112 57),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨Z453,(R u101 Z1901 101),Z3712,Z453⟩,⟨Z787,(R u112 Z2371 112),Z3987,Z787⟩,⟨Z1126,Z2768,Z1126,Z1126⟩,⟨Z1528,(R Z3210 u122 122),Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1581,Z3337,(R u65 Z65 65)⟩,⟨Z549,(R u57 Z2070 57),Z3791,Z549⟩,⟨Z876,(R u57 (R u51 Z2499 51) 57),Z4073,Z876⟩,⟨Z1198,(R (R (R Z2858 u103 103) u115 115) u127 127),Z1198,Z1198⟩⟩,⟨⟨(R Z188 u67 67),Z1632,Z3505,(R Z188 u67 67)⟩,⟨Z631,(R (R u43 Z2194 43) u59 59),Z3877,Z631⟩,⟨(R u51 Z921 51),(R (R u51 Z2618 51) u59 59),(R u51 Z921 51),(R u51 Z921 51)⟩,⟨Z1228,(R u57 Z2917 57),Z1228,Z1228⟩⟩,⟨⟨(R u71 Z362 71),Z1825,Z3652,(R u71 Z362 71)⟩,⟨(R u71 Z739 71),Z2329,Z3956,(R u71 Z739 71)⟩,⟨(R Z1022 u92 92),(R u124 Z2690 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1500,Z3178,Z1500,Z1500⟩⟩,⟨⟨(R u90 Z472 90),(R u101 Z1932 101),Z3718,(R u90 Z472 90)⟩,⟨(R u112 Z797 112),(R u63 (R u43 Z2394 43) 63),(R (R Z4000 u27 27) u91 91),(R u112 Z797 112)⟩,⟨(R u71 Z1161 71),Z2781,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u90 Z1532 90),Z3264,(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1605 u91 91) u127 127),Z3382,(R u65 Z69 65)⟩,⟨Z571,Z2117,Z3829,Z571⟩,⟨(R u90 Z892 90),Z2563,Z4110,(R u90 Z892 90)⟩,⟨Z1205,Z2881,Z1205,Z1205⟩⟩,⟨⟨Z261,(R Z1658 u92 92),Z3528,Z261⟩,⟨Z675,(R u43 Z2227 43),Z3882,Z675⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R u51 Z2650 51),(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,⟨(R u90 Z1331 90),(R (R u57 Z2929 57) u59 59),(R u90 Z1331 90),(R u90 Z1331 90)⟩⟩,⟨⟨(R u71 Z370 71),Z1863,Z3658,(R u71 Z370 71)⟩,⟨(R u71 Z749 71),(R u112 Z2358 112),(R (R Z3963 u27 27) u91 91),(R u71 Z749 71)⟩,⟨(R Z1072 u69 69),(R u101 Z2729 101),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1508,Z3182,Z1508,Z1508⟩⟩,⟨⟨(R u90 Z482 90),(R u101 Z1937 101),Z3756,(R u90 Z482 90)⟩,⟨(R u112 Z803 112),(R u112 Z2472 112),Z4013,(R u112 Z803 112)⟩,⟨(R u71 Z1172 71),Z2790,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u90 Z1537 90),(R u124 Z3301 124),(R u90 Z1537 90),(R u90 Z1537 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u90 Z1544 90),(R u124 (R u112 Z3307 112) 124),(R u65 Z21 65)⟩,⟨Z493,(R (R Z2033 u39 39) u48 48),Z3780,Z493⟩,⟨(R u1 Z825 1),(R u112 Z2482 112),(R (R Z4041 u27 27) u91 91),(R u1 Z825 1)⟩,⟨Z1187,Z2797,Z1187,Z1187⟩⟩,⟨⟨Z156,Z1617,Z3433,Z156⟩,⟨(R Z597 u92 92),Z2142,Z3861,(R Z597 u92 92)⟩,⟨(R u90 Z905 90),Z2583,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1219,Z2906,Z1219,Z1219⟩⟩,⟨⟨(R Z296 u69 69),Z1752,Z3613,(R Z296 u69 69)⟩,⟨Z696,(R u124 Z2265 124),Z3939,Z696⟩,⟨Z994,Z2659,Z994,Z994⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R u63 (R u57 Z3106 57) 63),(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩⟩,⟨⟨Z440,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3707,Z440⟩,⟨Z770,(R u112 Z2368 112),Z3978,Z770⟩,⟨Z1102,Z2764,Z1102,Z1102⟩,⟨Z1516,(R (R Z3206 u122 122) u125 125),Z1516,Z1516⟩⟩⟩,⟨⟨⟨Z61,(R u63 Z1557 63),Z3319,Z61⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R u112 Z2057 112),Z3786,(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z864,(R u112 Z2487 112),Z4059,Z864⟩,⟨Z1195,(R u63 (R u51 Z2811 51) 63),Z1195,Z1195⟩⟩,⟨⟨Z184,Z1628,Z3458,Z184⟩,⟨Z606,(R (R Z2166 u105 105) u122 122),Z3874,Z606⟩,⟨(R u90 Z910 90),(R Z2593 u122 122),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1225,Z2911,Z1225,Z1225⟩⟩,⟨⟨(R u71 Z330 71),(R Z1763 u97 97),Z3617,(R u71 Z330 71)⟩,⟨Z705,(R u124 Z2269 124),Z3948,Z705⟩,⟨(R Z1018 u92 92),(R u124 Z2687 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u63 (R u57 Z3117 57) 63),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z455,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3713,Z455⟩,⟨(R u112 Z788 112),Z2375,Z3993,(R u112 Z788 112)⟩,⟨Z1128,Z2770,Z1128,Z1128⟩,⟨Z1529,(R u63 (R Z3232 u59 59) 63),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1582,Z3338,(R u65 Z66 65)⟩,⟨Z554,(R u57 Z2074 57),Z3826,Z554⟩,⟨Z877,Z2541,Z4075,Z877⟩,⟨Z1199,Z2859,Z1199,Z1199⟩⟩,⟨⟨(R Z189 u67 67),(R Z1654 u92 92),Z3508,(R Z189 u67 67)⟩,⟨Z644,(R (R u43 Z2195 43) u59 59),Z3879,Z644⟩,⟨(R u51 Z924 51),(R (R u51 Z2619 51) u59 59),(R u51 Z924 51),(R u51 Z924 51)⟩,⟨Z1231,(R u57 Z2923 57),Z1231,Z1231⟩⟩,⟨⟨(R u71 Z365 71),Z1839,Z3653,(R u71 Z365 71)⟩,⟨(R u71 Z740 71),Z2339,Z3958,(R u71 Z740 71)⟩,⟨Z1030,(R u124 Z2691 124),Z1030,Z1030⟩,⟨Z1502,Z3179,Z1502,Z1502⟩⟩,⟨⟨(R u90 Z476 90),(R u101 Z1933 101),Z3719,(R u90 Z476 90)⟩,⟨Z798,(R u63 (R u43 Z2401 43) 63),Z4001,Z798⟩,⟨(R u71 Z1163 71),Z2783,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u90 Z1533 90),(R u63 Z3266 63),(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1606,Z3384,(R u65 Z70 65)⟩,⟨Z572,Z2138,Z3830,Z572⟩,⟨(R u90 Z895 90),Z2564,Z4112,(R u90 Z895 90)⟩,⟨Z1210,Z2884,Z1210,Z1210⟩⟩,⟨⟨Z264,Z1712,Z3530,Z264⟩,⟨Z678,(R u43 Z2232 43),Z3883,Z678⟩,⟨Z970,(R u51 Z2651 51),Z970,Z970⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u57 Z2951 57),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨Z387,(R Z1865 u99 99),Z3660,Z387⟩,⟨(R u71 Z751 71),(R u112 Z2359 112),Z3964,(R u71 Z751 71)⟩,⟨Z1076,(R u101 Z2736 101),Z1076,Z1076⟩,⟨Z1509,Z3183,Z1509,Z1509⟩⟩,⟨⟨(R u90 Z483 90),(R u101 Z1939 101),Z3763,(R u90 Z483 90)⟩,⟨(R u112 Z804 112),(R u112 Z2474 112),Z4015,(R u112 Z804 112)⟩,⟨(R u71 Z1174 71),Z2791,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u90 Z1538 90),(R u124 (R u112 Z3302 112) 124),(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u90 Z1545 90),(R u124 Z3308 124),(R u65 Z22 65)⟩,⟨(R u43 Z497 43),(R u112 Z2051 112),Z3782,(R u43 Z497 43)⟩,⟨(R u1 Z828 1),(R u112 Z2484 112),(R (R Z4044 u27 27) u91 91),(R u1 Z828 1)⟩,⟨Z1191,Z2799,Z1191,Z1191⟩⟩,⟨⟨Z161,Z1623,Z3434,Z161⟩,⟨(R Z598 u92 92),Z2143,Z3866,(R Z598 u92 92)⟩,⟨Z906,(R (R Z2588 u113 113) u122 122),Z906,Z906⟩,⟨Z1221,Z2907,Z1221,Z1221⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1758,Z3614,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z699,(R u124 (R u112 Z2266 112) 124),Z3941,Z699⟩,⟨Z995,Z2660,Z995,Z995⟩,⟨Z1411,(R u57 Z3110 57),Z1411,Z1411⟩⟩,⟨⟨Z444,(R u101 Z1891 101),Z3708,Z444⟩,⟨Z772,(R u112 Z2369 112),Z3980,Z772⟩,⟨Z1117,Z2766,Z1117,Z1117⟩,⟨Z1520,(R (R Z3207 u122 122) u125 125),Z1520,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z1562 63),Z3321,(R u65 Z63 65)⟩,⟨Z546,(R Z2060 u103 103),Z3787,Z546⟩,⟨Z868,(R u57 (R u51 Z2490 51) 57),Z4067,Z868⟩,⟨Z1196,(R u63 (R u51 Z2817 51) 63),Z1196,Z1196⟩⟩,⟨⟨Z186,Z1629,Z3500,Z186⟩,⟨Z609,(R (R Z2167 u105 105) u122 122),Z3875,Z609⟩,⟨Z913,(R (R u51 Z2615 51) u59 59),Z913,Z913⟩,⟨Z1226,(R u57 Z2915 57),Z1226,Z1226⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u51 (R u43 Z1773 43) 51),Z3619,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z725 7),(R u101 Z2304 101),Z3951,(R u7 Z725 7)⟩,⟨(R Z1020 u92 92),(R u124 Z2688 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z1497 u125 125),(R u63 (R u57 Z3118 57) 63),(R Z1497 u125 125),(R Z1497 u125 125)⟩⟩,⟨⟨(R u90 Z469 90),(R u37 Z1908 37),Z3715,(R u90 Z469 90)⟩,⟨Z790,Z2380,Z3995,Z790⟩,⟨(R u7 Z1146 7),Z2771,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1530,(R u63 (R Z3233 u59 59) 63),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1601 u91 91) u127 127),Z3339,(R u65 Z67 65)⟩,⟨Z568,(R u57 (R u43 Z2076 43) 57),Z3827,Z568⟩,⟨Z880,Z2560,Z4077,Z880⟩,⟨Z1200,Z2862,Z1200,Z1200⟩⟩,⟨⟨(R Z190 u67 67),(R Z1655 u92 92),Z3510,(R Z190 u67 67)⟩,⟨(R Z647 u69 69),Z2223,Z3880,(R Z647 u69 69)⟩,⟨(R (R Z938 u3 3) u27 27),Z2647,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1232,(R u57 Z2924 57),Z1232,Z1232⟩⟩,⟨⟨(R u71 Z366 71),Z1842,Z3654,(R u71 Z366 71)⟩,⟨(R u71 Z745 71),Z2348,Z3960,(R u71 Z745 71)⟩,⟨Z1051,(R u124 Z2693 124),Z1051,Z1051⟩,⟨Z1503,Z3180,Z1503,Z1503⟩⟩,⟨⟨(R u90 Z478 90),(R u101 Z1935 101),Z3721,(R u90 Z478 90)⟩,⟨(R u112 Z800 112),(R (R (R Z2434 u103 103) u107 107) u127 127),Z4005,(R u112 Z800 112)⟩,⟨(R u71 Z1165 71),Z2784,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1534,(R u63 Z3268 63),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1607,Z3385,(R u65 Z71 65)⟩,⟨Z583,Z2139,Z3833,Z583⟩,⟨(R u90 Z899 90),Z2565,Z4154,(R u90 Z899 90)⟩,⟨Z1213,Z2885,Z1213,Z1213⟩⟩,⟨⟨Z267,Z1726,Z3531,Z267⟩,⟨Z684,Z2238,Z3884,Z684⟩,⟨Z971,(R u51 Z2653 51),Z971,Z971⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u57 Z2952 57),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z404 1),(R Z1866 u99 99),Z3663,(R u1 Z404 1)⟩,⟨Z754,Z2365,Z3968,Z754⟩,⟨Z1087,Z2753,Z1087,Z1087⟩,⟨Z1510,Z3184,Z1510,Z1510⟩⟩,⟨⟨(R u90 Z485 90),(R u101 Z1940 101),Z3775,(R u90 Z485 90)⟩,⟨Z811,(R u112 Z2476 112),(R (R Z4034 u27 27) u91 91),Z811⟩,⟨(R u71 Z1175 71),Z2792,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u90 Z1539 90),(R u124 Z3303 124),(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1550,(R u124 (R u112 Z3309 112) 124),(R u65 Z31 65)⟩,⟨(R u43 Z500 43),(R u112 Z2054 112),Z3783,(R u43 Z500 43)⟩,⟨(R u65 Z840 65),(R u112 Z2485 112),(R (R Z4046 u27 27) u91 91),(R u65 Z840 65)⟩,⟨Z1193,Z2802,Z1193,Z1193⟩⟩,⟨⟨(R Z163 u3 3),Z1624,Z3439,(R Z163 u3 3)⟩,⟨Z602,Z2158,Z3868,Z602⟩,⟨(R u90 Z907 90),(R (R Z2589 u113 113) u122 122),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1222,Z2909,Z1222,Z1222⟩⟩,⟨⟨(R u71 Z320 71),(R Z1760 u97 97),Z3615,(R u71 Z320 71)⟩,⟨Z701,(R u112 Z2267 112),(R (R Z3943 u27 27) u91 91),Z701⟩,⟨Z996,Z2663,Z996,Z996⟩,⟨(R Z1494 u89 89),(R u57 Z3111 57),(R Z1494 u89 89),(R Z1494 u89 89)⟩⟩,⟨⟨Z451,(R u101 Z1892 101),Z3710,Z451⟩,⟨Z775,(R u112 Z2370 112),(R (R Z3982 u27 27) u91 91),Z775⟩,⟨Z1124,Z2767,Z1124,Z1124⟩,⟨(R u90 Z1527 90),(R (R Z3209 u122 122) u125 125),(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z1563 63),Z3322,(R u65 Z64 65)⟩,⟨Z548,(R u57 (R u43 Z2067 43) 57),Z3789,Z548⟩,⟨Z871,(R u57 Z2497 57),Z4070,Z871⟩,⟨Z1197,(R u63 (R u51 Z2824 51) 63),Z1197,Z1197⟩⟩,⟨⟨Z187,Z1630,Z3501,Z187⟩,⟨Z628,(R (R u43 Z2191 43) u59 59),Z3876,Z628⟩,⟨Z917,(R (R u51 Z2616 51) u59 59),Z917,Z917⟩,⟨Z1227,(R u57 Z2916 57),Z1227,Z1227⟩⟩,⟨⟨(R u7 Z341 7),Z1818,Z3620,(R u7 Z341 7)⟩,⟨(R u71 Z736 71),(R u101 Z2311 101),Z3954,(R u71 Z736 71)⟩,⟨(R Z1021 u92 92),Z2689,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z1498 u89 89) u125 125),Z3158,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨Z470,(R u37 Z1909 37),Z3716,Z470⟩,⟨(R u112 Z794 112),Z2382,Z3997,(R u112 Z794 112)⟩,⟨(R u7 Z1149 7),Z2772,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u90 Z1531 90),(R u63 (R Z3234 u59 59) 63),(R u90 Z1531 90),(R u90 Z1531 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1602 u91 91) u127 127),Z3359,(R u65 Z68 65)⟩,⟨Z570,(R u57 (R u43 Z2080 43) 57),Z3828,Z570⟩,⟨Z883,Z2562,Z4108,Z883⟩,⟨Z1202,Z2880,Z1202,Z1202⟩⟩,⟨⟨Z247,(R Z1657 u92 92),Z3515,Z247⟩,⟨Z652,(R u43 Z2225 43),Z3881,Z652⟩,⟨Z944,(R u51 Z2648 51),Z944,Z944⟩,⟨(R u57 Z1253 57),(R u57 Z2926 57),(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z367 71),Z1860,Z3656,(R u71 Z367 71)⟩,⟨(R u71 Z748 71),Z2349,Z3961,(R u71 Z748 71)⟩,⟨Z1054,(R Z2696 u115 115),Z1054,Z1054⟩,⟨Z1504,Z3181,Z1504,Z1504⟩⟩,⟨⟨(R u90 Z480 90),(R u101 Z1936 101),Z3722,(R u90 Z480 90)⟩,⟨Z801,(R u112 Z2465 112),Z4011,Z801⟩,⟨(R u71 Z1169 71),Z2788,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1536,(R u63 Z3273 63),Z1536,Z1536⟩⟩⟩,⟨⟨⟨Z141,Z1611,Z3388,Z141⟩,⟨(R Z595 u92 92),Z2140,Z3835,(R Z595 u92 92)⟩,⟨(R u90 Z901 90),Z2567,Z4156,(R u90 Z901 90)⟩,⟨Z1215,Z2888,Z1215,Z1215⟩⟩,⟨⟨Z293,Z1728,Z3534,Z293⟩,⟨Z685,(R u124 (R u112 Z2261 112) 124),Z3885,Z685⟩,⟨Z972,(R u51 Z2654 51),Z972,Z972⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u57 Z2954 57),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R Z1868 u99 99),Z3665,(R u65 Z415 65)⟩,⟨Z759,(R u112 Z2366 112),Z3974,Z759⟩,⟨Z1094,Z2755,Z1094,Z1094⟩,⟨Z1514,Z3200,Z1514,Z1514⟩⟩,⟨⟨(R u90 Z486 90),Z2011,Z3776,(R u90 Z486 90)⟩,⟨(R u1 Z814 1),(R u112 Z2479 112),(R (R Z4035 u27 27) u91 91),(R u1 Z814 1)⟩,⟨Z1182,Z2793,Z1182,Z1182⟩,⟨Z1541,Z3305,Z1541,Z1541⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2451551 ok2451551)
