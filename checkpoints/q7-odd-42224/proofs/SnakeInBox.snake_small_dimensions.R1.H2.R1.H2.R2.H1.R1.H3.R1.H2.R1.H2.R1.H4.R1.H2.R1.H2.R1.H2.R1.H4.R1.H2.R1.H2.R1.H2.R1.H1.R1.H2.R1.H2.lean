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
private def s2461966 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347826477860678582308) (lf 1679555) (lf 62129856897071)) (node (node (lf 1302663) (lf 10201579544) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 121510599237781) (lf 114852565098911132447113276)) (node (node (lf 31337759301641) (lf 109964048269376) (lf 31337759301641) (lf 31337759301641)) (lf 104466222637226) (lf 9298167940976811344028) (lf 3408153)) (node (node (lf 35736342700049) (lf 14228111444) (lf 35736342700049) (lf 35736342700049)) (lf 35737953509409) (lf 132506789388489) (lf 3342667))) (node (node (node (lf 11074084997) (lf 10470088732) (lf 11074084997) (lf 11074084997)) (lf 32438613270563) (lf 100344827939109294114897932) (lf 111225344864161882050265136)) (node (node (lf 11879587985) (lf 138548935098396) (lf 11879587985) (lf 11879587985)) (lf 62126769446929) (lf 48933972287513) (lf 14093889002893577404510)) (node (node (lf 10404368998033204142098) (lf 14227767363) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187757) (lf 123709622460577) (lf 3227943)) (node (node (lf 8265006124671624773776) (lf 16107044966) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1614019) (lf 7181459499) (lf 3490135))) (node (node (node (lf 40133315338245) (lf 14228185172) (lf 40133315338245) (lf 40133315338245)) (lf 59926403964965) (lf 1712335) (lf 958563)) (node (node (lf 46730922074117) (lf 138549740404776) (lf 46730922074117) (lf 46730922074117)) (lf 8855234388183685070992) (lf 6376087635) (lf 141304224555201)) (node (node (lf 121506840682645) (lf 13422420040) (lf 121506840682645) (lf 121506840682645)) (lf 16980091053) (lf 107598678076773038304280612) (lf 3359031)) (node (lf 55528088969221) (lf 117111478853765) (lf 68727060930605) (lf 3539301))) (node (node (node (lf 24740957921293) (lf 92369177608216) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 8265082710607389065360) (lf 17181769944)) (node (node (lf 1677910035) (lf 105565599039546) (lf 1677910035) (lf 1677910035)) (lf 3825524759) (lf 123709890977949) (lf 3514795)) (node (node (lf 10805829787) (lf 15301640271) (lf 10805829787) (lf 10805829787)) (lf 69823216705583) (lf 13208364209916567371814) (lf 3522881)) (node (lf 8412490009117514285188) (lf 99135754527527676485861384) (lf 139104396091565) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (lf 89464347826477860678565896) (lf 1925327) (lf 110620845065368920025317422)) (node (node (lf 1695919) (lf 105563585773596) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 120960776315028) (lf 139104127525053)) (node (node (lf 84628054252196339615170568) (lf 12885606464) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1548349) (lf 69825364451415) (lf 3522841)) (node (node (lf 123705863954589) (lf 16107044950) (lf 123705863954589) (lf 123705863954589)) (lf 96718788228421268288176160) (lf 128108474212521) (lf 3244369))) (node (node (node (lf 13221666949) (lf 11543830572) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318601250) (lf 14832738501) (lf 141303419347177)) (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 14564368585) (lf 14093884496544365527102)) (node (node (lf 837756402579759250) (lf 1835075) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107357) (lf 9445746397716005191840) (lf 3408169)) (node (node (lf 6644129827) (lf 16107159664) (lf 6644129827) (lf 6644129827)) (lf 55530505183301) (lf 130857723322538) (lf 3211615))) (node (node (node (lf 22541666230281) (lf 1835143) (lf 22541666230281) (lf 22541666230281)) (lf 90673421238059478307602444) (lf 1712209) (lf 1007699)) (node (node (lf 117108257235091) (lf 11543273516) (lf 117108257235091) (lf 117108257235091)) (lf 417811) (lf 122060556427418) (lf 141303419248833)) (node (node (lf 8117414157133615939732) (lf 15034024008) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 107598678076773038304034852) (lf 3506487)) (node (lf 125905424130211) (lf 8412634141899923931268) (lf 59930162339885) (lf 3457383))) (node (node (node (lf 95118293049477) (lf 10201096216) (lf 95118293049477) (lf 95118293049477)) (lf 3154468903) (lf 6107603027) (lf 8389615675)) (node (node (lf 5838659603) (lf 12482895930) (lf 5838659603) (lf 5838659603)) (lf 1396146674166186006) (lf 123709890928845) (lf 3211529)) (node (node (lf 12819095707) (lf 16107044943) (lf 12819095707) (lf 12819095707)) (lf 96114251527134608856825886) (lf 1908841) (lf 3227975)) (node (lf 56628003282983) (lf 119311039013001) (lf 139104127393965) (lf 3359091)))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (lf 128104984289445) (lf 1053962173398220994) (lf 62129856946257)) (node (node (lf 3288473609) (lf 10469629980) (lf 3288473609) (lf 3288473609)) (lf 26941055115281) (lf 12617996333166656897094) (lf 139104060407996)) (node (node (lf 119307280490633) (lf 131954281152576) (lf 119307280490633) (lf 119307280490633)) (lf 33539064438813) (lf 12913288357382577569822) (lf 3391773)) (node (node (lf 123705863938201) (lf 1835110) (lf 123705863938201) (lf 123705863938201)) (lf 1153027620231151792) (lf 15638012073) (lf 3424597))) (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 14832738445) (lf 141303419347121)) (node (node (lf 10134659219) (lf 11274936360) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 123709622395033) (lf 70927023743041)) (node (node (lf 51129505521691) (lf 835651) (lf 51129505521691) (lf 51129505521691)) (lf 139100906021021) (lf 6913040483) (lf 3522857)) (node (lf 11476983971) (lf 55531042086981) (lf 62129722712109) (lf 3342687))) (node (node (node (lf 92919001325701) (lf 1106022) (lf 92919001325701) (lf 92919001325701)) (lf 130304812884139) (lf 12396576851988690042896) (lf 679987)) (node (node (lf 10537345173) (lf 116559775957036) (lf 10537345173) (lf 10537345173)) (lf 1540260) (lf 68725718605853) (lf 3252619)) (node (node (lf 2214846491) (lf 138551887888456) (lf 2214846491) (lf 2214846491)) (lf 4362592303) (lf 130307497435301) (lf 3440955)) (node (lf 125905692598437) (lf 98530627489893313900199942) (lf 139104396091627) (lf 3539307))) (node (node (node (lf 647185) (lf 13892780056) (lf 647185) (lf 647185)) (lf 11879702695) (lf 6107586579) (lf 8255135803)) (node (node (lf 86871620378758) (lf 15033909306) (lf 86871620378758) (lf 86871620378758)) (lf 4362543129) (lf 123709890863261) (lf 3244303)) (node (node (lf 8191210140627843104918) (lf 1032271) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565935583390) (lf 62129454243913) (lf 3424585)) (node (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 9298240007368015970476) (lf 3506547)))) (node (node (node (node (lf 2483200005) (lf 3342721) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957384) (lf 5436448781) (lf 70926084186161)) (node (node (lf 10805715085) (lf 15033663516) (lf 10805715085) (lf 10805715085)) (lf 62125695672337) (lf 1777753) (lf 70927023726655)) (node (node (lf 972865490711117960) (lf 13423370312) (lf 972865490711117960) (lf 972865490711117960)) (lf 68723839311917) (lf 123709890961569) (lf 3391779)) (node (node (lf 123705863905425) (lf 15301656676) (lf 123705863905425) (lf 123705863905425)) (lf 565315) (lf 7315742819) (lf 3359063))) (node (node (node (lf 1237127) (lf 1695751) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 663631) (lf 9445818464107209818288)) (node (node (lf 46730922074131) (lf 15033761832) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607913) (lf 1794139) (lf 17249050849)) (node (node (lf 85837127663781805736230924) (lf 16912449603) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557073053) (lf 6913024035) (lf 3391789)) (node (lf 55528088969251) (lf 97926090784102505085681668) (lf 68727060930661) (lf 3391845))) (node (node (node (lf 110512261243017) (lf 16912539772) (lf 110512261243017) (lf 110512261243017)) (lf 6936768500368374268044) (lf 132506252353737) (lf 7852564565)) (node (node (lf 14295474325) (lf 11543560236) (lf 14295474325) (lf 14295474325)) (lf 12617810068) (lf 68725718491165) (lf 3350935)) (node (node (lf 6375596059) (lf 704591) (lf 6375596059) (lf 6375596059)) (lf 69823350956063) (lf 1062977070777794724) (lf 3375425)) (node (lf 11611185285) (lf 44535120453641) (lf 139104396091621) (lf 3285391))) (node (node (node (lf 1187975) (lf 125354526933016) (lf 1187975) (lf 1187975)) (lf 12819226795) (lf 102762974726248130400632852) (lf 114852675792889672658419804)) (node (node (lf 13745439023113) (lf 138550948364346) (lf 13745439023113) (lf 13745439023113)) (lf 34638576050203) (lf 139103053717661) (lf 3358995)) (node (node (lf 35736342749209) (lf 125358553464916) (lf 35736342749209) (lf 35736342749209)) (lf 35738356260897) (lf 62129454227497) (lf 3195211)) (node (lf 26940786663461) (lf 745551) (lf 62129856929895) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (lf 89464347790445215167578120) (lf 1794253) (lf 69826572574767)) (node (node (lf 1433735) (lf 92369446043676) (lf 1433735) (lf 1433735)) (lf 26941189365801) (lf 119311307415701) (lf 114852675792886373586534460)) (node (node (lf 18143619751945) (lf 12885549120) (lf 18143619751945) (lf 18143619751945)) (lf 104466222637210) (lf 9298154428528259072156) (lf 3424537)) (node (node (lf 10625473221738958618640) (lf 1835094) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 96716463925156082222497824) (lf 132506789388457) (lf 3490125))) (node (node (node (lf 13221568645) (lf 11274616839) (lf 13221568645) (lf 13221568645)) (lf 58827831877675) (lf 14027432133) (lf 111225898279995991730552880)) (node (node (lf 14027071633) (lf 10470015004) (lf 14027071633) (lf 14027071633)) (lf 91882494582086001678942224) (lf 1549287205720621080) (lf 14093889002893577404478)) (node (node (lf 102814874558611) (lf 14228676692) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187741) (lf 141302345375905) (lf 3260711)) (node (node (lf 8265006124671624741008) (lf 16912449638) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1630403) (lf 109412288176133265261609002) (lf 3539287))) (node (node (node (lf 22541666164741) (lf 704519) (lf 22541666164741) (lf 22541666164741)) (lf 33538393350181) (lf 1695943) (lf 958547)) (node (node (lf 46731190509573) (lf 11275321384) (lf 46731190509573) (lf 46731190509573)) (lf 8855301943827497320592) (lf 6376087579) (lf 17248952545)) (node (node (lf 121508719763613) (lf 13893173320) (lf 121508719763613) (lf 121508719763613)) (lf 16980091037) (lf 107598382910851810972958756) (lf 3408183)) (node (lf 55528357404677) (lf 125908377247941) (lf 62129722466349) (lf 3359079))) (node (node (node (lf 24740957888517) (lf 94568200896536) (lf 24740957888517) (lf 24740957888517)) (lf 1433647) (lf 8855378520966094717072) (lf 8523849851)) (node (node (lf 47830433718291) (lf 12482797626) (lf 47830433718291) (lf 47830433718291)) (lf 3422871575) (lf 139103053766869) (lf 3522821)) (node (node (lf 10805829783) (lf 15302516836) (lf 10805829783) (lf 10805829783)) (lf 69823216705567) (lf 13208337187768711561254) (lf 3547567)) (node (lf 1368103) (lf 128107132035269) (lf 132507057627309) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 1794243) (lf 131407344681134)) (node (node (lf 927837191354318982) (lf 10469531676) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688745) (lf 118761551593620) (lf 140754468831452)) (node (node (lf 84628054252200188107210760) (lf 15033958464) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35738222026797) (lf 52232909938719) (lf 3277083)) (node (node (lf 106113677910169) (lf 16912449622) (lf 106113677910169) (lf 106113677910169)) (lf 96718788228421268019740704) (lf 16175145161) (lf 3342673))) (node (node (node (lf 13221798021) (lf 12482723847) (lf 13221798021) (lf 13221798021)) (lf 102816082665643) (lf 15906480325) (lf 132507057856721)) (node (node (lf 1812127763) (lf 11274838056) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 119311307448473) (lf 2105473)) (node (node (lf 981871590655615122) (lf 1835203) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980091067) (lf 9445746397716005126304) (lf 3424553)) (node (node (lf 87650737709102135901454371) (lf 16912466044) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55531042054213) (lf 1941613) (lf 3277151))) (node (node (node (lf 40133852274697) (lf 15301640199) (lf 40133852274697) (lf 40133852274697)) (lf 97318390292645) (lf 62127843418185) (lf 1007667)) (node (node (lf 10537312403) (lf 13087637548) (lf 10537312403) (lf 10537312403)) (lf 3959840803) (lf 1810525) (lf 1157563658807279808)) (node (node (lf 8117414155484147122316) (lf 125357748158536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362592315) (lf 130307766132933) (lf 3522871)) (node (lf 11611185315) (lf 8412670172895966150788) (lf 68726792233005) (lf 3506535))) (node (node (node (lf 112711552966797) (lf 13087473688) (lf 112711552966797) (lf 112711552966797)) (lf 7449468971) (lf 5704933395) (lf 8523833451)) (node (node (lf 5838725143) (lf 13893058618) (lf 5838725143) (lf 5838725143)) (lf 1396149973103722518) (lf 139103322218709) (lf 3326217)) (node (node (lf 12819095703) (lf 16107823216) (lf 12819095703) (lf 12819095703)) (lf 106115691405487) (lf 62129454243941) (lf 3342663)) (node (lf 6912548903) (lf 128107132035209) (lf 9298240007368016167116) (lf 3391859)))) (node (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (lf 792726454291169416) (lf 5436448837) (lf 62129856913457)) (node (node (lf 5435957257) (lf 13892812828) (lf 5435957257) (lf 5435957257)) (lf 62125695672361) (lf 12617996333166656897046) (lf 1153060608667254972)) (node (node (lf 972865490711134356) (lf 138551351017536) (lf 972865490711134356) (lf 972865490711134356)) (lf 68723570860077) (lf 123710025195679) (lf 3522845)) (node (node (lf 106113677893777) (lf 16107962480) (lf 106113677893777) (lf 106113677893777)) (lf 1153027620231151776) (lf 1080992018976014504) (lf 3473749))) (node (node (node (lf 319495) (lf 1105987) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 15906480269) (lf 132506789224625)) (node (node (lf 10403094675) (lf 13892911144) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 15101272217) (lf 70926889525313)) (node (node (lf 18143888187405) (lf 1597542) (lf 18143888187405) (lf 18143888187405)) (lf 12953559213) (lf 7181475939) (lf 3195179)) (node (lf 93469629776035) (lf 46734412128261) (lf 68726792478821) (lf 3514795))) (node (node (node (lf 110512261111941) (lf 16107044871) (lf 110512261111941) (lf 110512261111941)) (lf 97318390243469) (lf 123709085556937) (lf 13651140117477859147826)) (node (node (lf 10268876933) (lf 11543429164) (lf 10268876933) (lf 10268876933)) (lf 1540244) (lf 68725718556749) (lf 3285391)) (node (node (lf 4228128799) (lf 13422805064) (lf 4228128799) (lf 4228128799)) (lf 4362592287) (lf 129757943210180) (lf 3522875)) (node (lf 11342749829) (lf 113263053914246) (lf 132507057873069) (lf 3309933))) (node (node (node (lf 647199) (lf 116558433779736) (lf 647199) (lf 647199)) (lf 12819243183) (lf 1744981) (lf 2072701)) (node (node (lf 86871553228934) (lf 125356808634426) (lf 86871553228934) (lf 86871553228934)) (lf 3825541145) (lf 139103322218653) (lf 3260687)) (node (node (lf 1318945) (lf 1695870) (lf 1318945) (lf 1318945)) (lf 105565935485086) (lf 62129454243881) (lf 3457353)) (node (lf 96218610196643) (lf 8560262138234951729288) (lf 9298226494919463764140) (lf 3539315)))) (node (node (node (node (lf 4630683653) (lf 10200743943) (lf 4630683653) (lf 4630683653)) (lf 1044931881915941000) (lf 6241755205) (lf 62129722499121)) (node (node (lf 10805715081) (lf 125354795368476) (lf 10805715081) (lf 10805715081)) (lf 35737416572945) (lf 48934106603593) (lf 70927023595583)) (node (node (lf 32437673631771) (lf 1695811) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311901) (lf 141302345474257) (lf 3457315)) (node (node (lf 123708011454617) (lf 131956697071716) (lf 123708011454617) (lf 123708011454617)) (lf 581699) (lf 7315742763) (lf 3408215))) (node (node (node (lf 1368199) (lf 1105999) (lf 1368199) (lf 1368199)) (lf 26941055131685) (lf 647239) (lf 9445818464106941382832)) (node (node (lf 46731190509587) (lf 125355600674856) (lf 46731190509587) (lf 46731190509587)) (lf 132503030800529) (lf 6376104027) (lf 17249050817)) (node (node (lf 103914386186389) (lf 16913031292) (lf 103914386186389) (lf 103914386186389)) (lf 139101174472877) (lf 106993846205060452603936802) (lf 3522861)) (node (lf 55528357404707) (lf 117111747322053) (lf 62129722662989) (lf 3424613))) (node (node (node (lf 6198790635083801870468) (lf 1032199) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709976289488486564) (lf 123709085524113) (lf 2105577)) (node (node (lf 14295408773) (lf 131952938975276) (lf 14295408773) (lf 14295408773)) (lf 3825623079) (lf 12839352759550854397980) (lf 3391749)) (node (node (lf 4228112407) (lf 1695830) (lf 4228112407) (lf 4228112407)) (lf 4228341807) (lf 61029808365607) (lf 3408193)) (node (lf 15369347237) (lf 99135754527527676485877828) (lf 132507057823949) (lf 3342703))) (node (node (node (lf 1302673) (lf 10201382936) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 102762974708232082422267924) (lf 114852675792889672658419772)) (node (node (lf 31337759301653) (lf 12483280954) (lf 31337759301653) (lf 31337759301653)) (lf 94905178124558541550665770) (lf 139103053652125) (lf 3211543)) (node (node (lf 18143888220177) (lf 14227914836) (lf 18143888220177) (lf 18143888220177)) (lf 35738356228145) (lf 57731139051561) (lf 3244363)) (node (lf 22542605918217) (lf 876623) (lf 69826572574827) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (lf 89464347826474012186542088) (lf 1925325) (lf 69826438324327)) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (lf 35737416622125) (lf 121510330671253) (lf 141304224653501)) (node (node (lf 84626873552489231146975240) (lf 13893107776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 855787295844155546) (lf 9298167940976408625308) (lf 3473689)) (node (node (lf 10625612834976808796176) (lf 15301640278) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 96718788228421268288241712) (lf 15638241481) (lf 3178833))) (node (node (node (lf 13221601413) (lf 11275395112) (lf 13221601413) (lf 13221601413)) (lf 10994736874783114616866) (lf 14832771277) (lf 111225898279994892218925104)) (node (node (lf 14027202705) (lf 94569274638376) (lf 14027202705) (lf 14027202705)) (lf 91882494649641645491191824) (lf 15101272277) (lf 14093889002893577273406)) (node (node (lf 120409073885339) (lf 704579) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472891) (lf 9445746397716005191888) (lf 3309863)) (node (node (lf 1335331) (lf 1032294) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 16040960235) (lf 3227993))) (node (node (node (lf 40133852209157) (lf 1106006) (lf 40133852209157) (lf 40133852209157)) (lf 59927477723173) (lf 1827023) (lf 958515)) (node (node (lf 86321931657363) (lf 102266124582956) (lf 86321931657363) (lf 86321931657363)) (lf 483379) (lf 14967087323) (lf 17248952513)) (node (node (lf 121508719730837) (lf 116561655005256) (lf 121508719730837) (lf 121508719730837)) (lf 139100905906333) (lf 107598678058756990325784612) (lf 3424567)) (node (lf 10773096719422698307588) (lf 125908377182341) (lf 68726792429645) (lf 3408231))) (node (node (node (lf 42334217805837) (lf 102264782405656) (lf 42334217805837) (lf 42334217805837)) (lf 3288719399) (lf 8855446076609906966672) (lf 8389615723)) (node (node (lf 2080579607) (lf 13087752250) (lf 2080579607) (lf 2080579607)) (lf 1396149973103820838) (lf 121510733455517) (lf 3547567)) (node (node (lf 12819112095) (lf 835663) (lf 12819112095) (lf 12819112095)) (lf 8523341871) (lf 13208364209916567142438) (lf 3227973)) (node (lf 2751782947) (lf 119310502109321) (lf 139104127590605) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 97318121824393) (lf 1925315) (lf 1974385)) (node (node (lf 5435957261) (lf 13087506460) (lf 5435957261) (lf 5435957261)) (lf 62126769446959) (lf 990910679573102740) (lf 140754468831420)) (node (node (lf 84628054252200188107194376) (lf 125357211287616) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738222026781) (lf 69825364418591) (lf 3326235)) (node (node (lf 123708011454623) (lf 1032278) (lf 123708011454623) (lf 123708011454623)) (lf 96718788228420168508112928) (lf 16175145129) (lf 3375445))) (node (node (node (lf 1105927) (lf 12483354682) (lf 1105927) (lf 1105927)) (lf 102815948431523) (lf 13758931085) (lf 132507057856689)) (node (node (lf 5570256915) (lf 13087604776) (lf 5570256915) (lf 5570256915)) (lf 132504104607919) (lf 14564368537) (lf 70927023841393)) (node (node (lf 981886983952621714) (lf 15301640259) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399599773) (lf 9445746397715736690848) (lf 3457321)) (node (lf 11208532131) (lf 46734143692805) (lf 62129722712165) (lf 3293535))) (node (node (node (lf 40134926082057) (lf 15301927012) (lf 40134926082057) (lf 40134926082057)) (lf 95119232770189) (lf 62127843418129) (lf 811091)) (node (node (lf 117108525670547) (lf 109962706092076) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 68725718605909) (lf 3195139)) (node (node (lf 8117414157133615890572) (lf 13422608456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356244511) (lf 130307766132901) (lf 3359035)) (node (lf 15369281699) (lf 1630279) (lf 110016382146554406048989228) (lf 3539303))) (node (node (node (lf 774704907479523460) (lf 109961363914776) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449468967) (lf 6107619411) (lf 8523833403)) (node (node (lf 84023517438318590189256710) (lf 116560715481146) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396149972701069334) (lf 123709890928797) (lf 3162383)) (node (node (lf 14966579351) (lf 16912449615) (lf 14966579351) (lf 14966579351)) (lf 106115691405471) (lf 57731273498697) (lf 3375433)) (node (lf 6912532515) (lf 8560262142083443769540) (lf 9298240007368016167084) (lf 3424627)))) (node (node (node (node (lf 873787397950718084) (lf 3506559) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957412) (lf 6241787981) (lf 70926084202577)) (node (node (lf 3288604689) (lf 116558702215196) (lf 3288604689) (lf 3288604689)) (lf 35737416605713) (lf 12617969311018801217558) (lf 70927023824991)) (node (node (lf 972861642219094152) (lf 12885934144) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723570860061) (lf 122610177917086) (lf 3178785)) (node (node (lf 123708011454621) (lf 16913268860) (lf 123708011454621) (lf 123708011454621)) (lf 1153027620231053472) (lf 1925227) (lf 3490133))) (node (node (node (lf 581639) (lf 13422362631) (lf 581639) (lf 581639)) (lf 1053944579064430763) (lf 8707854109071898083468) (lf 9445818464107210014928)) (node (node (lf 84672462880915) (lf 116559507521576) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607917) (lf 14564270233) (lf 1729453183866896448)) (node (node (lf 51129505521685) (lf 16107044931) (lf 51129505521685) (lf 51129505521685)) (lf 12953559197) (lf 6778806307) (lf 3309867)) (node (lf 1351717) (lf 55530505150469) (lf 59930565189677) (lf 3309923))) (node (node (node (lf 92919001391241) (lf 16107233392) (lf 92919001391241) (lf 92919001391241)) (lf 130304007577765) (lf 132505178579145) (lf 8389566565)) (node (node (lf 14295441557) (lf 15033794604) (lf 14295441557) (lf 14295441557)) (lf 1343636) (lf 51132995575837) (lf 3293443)) (node (node (lf 6375612447) (lf 14227767375) (lf 6375612447) (lf 6375612447)) (lf 8523358271) (lf 129757943210148) (lf 3277119)) (node (lf 15369314469) (lf 1646665) (lf 139104127639781) (lf 3211631))) (node (node (node (lf 647215) (lf 10201251864) (lf 647215) (lf 647215)) (lf 16040468655) (lf 102762974726248130400632900) (lf 70926889361469)) (node (node (lf 1253401) (lf 12483084346) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 139103053717709) (lf 3293455)) (node (node (lf 18144022470681) (lf 14227783764) (lf 18144022470681) (lf 18144022470681)) (lf 105015844126878) (lf 57731273269289) (lf 3490121)) (node (lf 95668720124038) (lf 8560262142083443769480) (lf 9298240007367613317292) (lf 3252619)))) (node (node (node (node (lf 78582687194285503361908741) (lf 10201653272) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1400875) (lf 5167947789) (lf 111225898279995991999184976)) (node (node (lf 11879456905) (lf 10469818396) (lf 11879456905) (lf 11879456905)) (lf 62126769446953) (lf 48934106603545) (lf 69827243663455)) (node (node (lf 32437539397651) (lf 1597519) (lf 32437539397651) (lf 32437539397651)) (lf 68723570745373) (lf 123709890896033) (lf 3309861)) (node (node (lf 123708011454609) (lf 138553766936676) (lf 123708011454609) (lf 123708011454609)) (lf 680003) (lf 7449960547) (lf 3424599))) (node (node (node (lf 1630343) (lf 1695879) (lf 1630343) (lf 1630343)) (lf 59926672416811) (lf 778319) (lf 9445818463007429755056)) (node (node (lf 15944596496389) (lf 11275124776) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607889) (lf 6241869907) (lf 141304224686305)) (node (node (lf 121506572230805) (lf 1032259) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472861) (lf 1876069) (lf 3178801)) (node (lf 24741763391493) (lf 125907840344261) (lf 62129722662957) (lf 3457381))) (node (node (node (lf 7379382255801213173892) (lf 1106046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488486540) (lf 132505178546321) (lf 2105561)) (node (node (lf 7822122132367603810436) (lf 138550008840236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3825623063) (lf 123709890978005) (lf 3457285)) (node (node (lf 6375596055) (lf 1835087) (lf 6375596055) (lf 6375596055)) (lf 4228341791) (lf 61029808136231) (lf 3440961)) (node (lf 125905692565637) (lf 99135754527523827993837576) (lf 132507057823917) (lf 3375473))) (node (node (node (lf 1433745) (lf 131951596797976) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 102762974726246480931749908) (lf 114852675792889672658288700)) (node (node (lf 18143619768329) (lf 12885450816) (lf 18143619768329) (lf 18143619768329)) (lf 94905178124558541550665754) (lf 9298167940976811344076) (lf 3277079)) (node (node (lf 35736342732825) (lf 131955623329876) (lf 35736342732825) (lf 35736342732825)) (lf 70922862583857) (lf 62129453998121) (lf 3260747)) (node (lf 26940786663433) (lf 12175328519692063703106) (lf 62129856929839) (lf 3375485))))) (node (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (lf 89464347826477860678582280) (lf 1794255) (lf 69826438291503)) (node (node (lf 1695903) (lf 102265050841116) (lf 1695903) (lf 1695903)) (lf 62125695688749) (lf 120960776315076) (lf 141304224522429)) (node (node (lf 84628054252200188107210772) (lf 116561118134336) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103366643761306) (lf 1826911) (lf 3490073)) (node (node (lf 106113677910173) (lf 835670) (lf 106113677910173) (lf 106113677910173)) (lf 96718788228421268288241696) (lf 15638241449) (lf 3211601))) (node (node (node (lf 11074183301) (lf 11543085063) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609451) (lf 15906513101) (lf 132507192107217)) (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 123709622493337) (lf 14093889002892771967038)) (node (node (lf 120409073868947) (lf 1597526) (lf 120409073868947) (lf 120409073868947)) (lf 12685107373) (lf 8302034753247350751392) (lf 3375401)) (node (node (lf 2886000675) (lf 138554572243056) (lf 2886000675) (lf 2886000675)) (lf 46734412161093) (lf 15906726059) (lf 3277149))) (node (node (node (lf 40134925950981) (lf 1835015) (lf 40134925950981) (lf 40134925950981)) (lf 90673421238059478307651620) (lf 1958095) (lf 1007715)) (node (node (lf 10268876947) (lf 105564659515436) (lf 10268876947) (lf 10268876947)) (lf 417827) (lf 14832853147) (lf 17248821441)) (node (node (lf 6936696433977169445004) (lf 13422477384) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9298023808194401632412) (lf 107598678076771388835266596) (lf 3473719)) (node (lf 11342749859) (lf 7822338331541218279556) (lf 68726792429613) (lf 3424615))) (node (node (node (lf 95118293082253) (lf 105563317338136) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 5839167571) (lf 8389615707)) (node (node (lf 5838675991) (lf 109963645616186) (lf 5838675991) (lf 5838675991)) (lf 1396149973103820822) (lf 139103053766813) (lf 3383707)) (node (node (lf 14966595743) (lf 1695846) (lf 14966595743) (lf 14966595743)) (lf 8523341855) (lf 13208364209366475784230) (lf 3211591)) (node (lf 3154452519) (lf 128106595131529) (lf 139104127590573) (lf 3539313)))) (node (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (lf 97318121808009) (lf 1925339) (lf 70926084202605)) (node (node (lf 2214731785) (lf 109961632350236) (lf 2214731785) (lf 2214731785)) (lf 35737416605737) (lf 52232641372183) (lf 140754468700348)) (node (node (lf 88520954912905) (lf 12885737536) (lf 88520954912905) (lf 88520954912905)) (lf 68723839311931) (lf 12913148743045081579550) (lf 3375389)) (node (node (lf 106113677893785) (lf 15302656100) (lf 106113677893785) (lf 106113677893785)) (lf 141300197728433) (lf 132506789159081) (lf 3391829))) (node (node (node (lf 73735) (lf 12885426183) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 15906611405) (lf 141303419347153)) (node (node (lf 82814444134824463330082835) (lf 109962437656616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751766697) (lf 15101272265) (lf 70927023841345)) (node (node (lf 1286173) (lf 15302418532) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 9445746396616225063072) (lf 3506473)) (node (lf 11476967587) (lf 55530236715013) (lf 68727060930667) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 835591) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 130303739125925) (lf 62127843385361) (lf 811059)) (node (node (lf 14295408787) (lf 13892943916) (lf 14295408787) (lf 14295408787)) (lf 12684927125) (lf 51133398294557) (lf 3227907)) (node (node (lf 1302559) (lf 131954818023496) (lf 1302559) (lf 1302559)) (lf 69823350956091) (lf 128108474179749) (lf 3391803)) (node (lf 11611218085) (lf 56630687899719) (lf 132507057873125) (lf 3441003))) (node (node (node (lf 918820095555379332) (lf 10201194520) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702699) (lf 5839151123) (lf 8255266875)) (node (node (lf 83573018345606) (lf 12482953274) (lf 83573018345606) (lf 83573018345606)) (lf 4362543145) (lf 139103322218701) (lf 3211535)) (node (node (lf 14966841503) (lf 16913129596) (lf 14966841503) (lf 14966841503)) (lf 105565935583406) (lf 57731273498665) (lf 3408201)) (node (lf 6912598055) (lf 7969930299079227113608) (lf 8855504637150434525356) (lf 3473779)))) (node (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 7315529805) (lf 62129856716849)) (node (node (lf 5436219409) (lf 10469687324) (lf 5436219409) (lf 5436219409)) (lf 62126769446957) (lf 12617996333166656798742) (lf 70927023726687)) (node (node (lf 972865490711134344) (lf 13422362691) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738221912093) (lf 123710025212065) (lf 3359011)) (node (node (lf 106113677861009) (lf 1835134) (lf 106113677861009) (lf 106113677861009)) (lf 1153027620096835744) (lf 7449976939) (lf 3539285))) (node (node (node (lf 1122439) (lf 13422878792) (lf 1122439) (lf 1122439)) (lf 1053944579064422562) (lf 1695823) (lf 9445818464107210014896)) (node (node (lf 1220629) (lf 11274993704) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 1008925627771322520) (lf 17249050865)) (node (node (lf 85837127663781805736280084) (lf 16107724912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16980123837) (lf 7181492323) (lf 3326251)) (node (lf 24741763391523) (lf 55531042021381) (lf 68726792478765) (lf 3375461))) (node (node (node (lf 110512261177481) (lf 16912449543) (lf 110512261177481) (lf 110512261177481)) (lf 130304812916909) (lf 132506252353741) (lf 8389566549)) (node (node (lf 10537312389) (lf 125355869110316) (lf 10537312389) (lf 10537312389)) (lf 12617810068) (lf 68725718556701) (lf 3326211)) (node (node (lf 2080595991) (lf 14228774996) (lf 2080595991) (lf 2080595991)) (lf 69823350956079) (lf 127558718357668) (lf 3350935)) (node (lf 125905424130181) (lf 44535120453701) (lf 139104127639725) (lf 3244399))) (node (node (node (lf 9961593105864873607174) (lf 15033630744) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 102762089264516544363790356) (lf 68726792364093)) (node (node (lf 18143619768341) (lf 131953878499386) (lf 18143619768341) (lf 18143619768341)) (lf 1531963) (lf 121510330736797) (lf 3326223)) (node (node (lf 35736342749213) (lf 15034122324) (lf 35736342749213) (lf 35736342749213)) (lf 1581121) (lf 62129454227529) (lf 3539273)) (node (lf 1384489) (lf 647245) (lf 1957999) (lf 3449251)))) (node (node (node (node (lf 10000343173) (lf 10469212167) (lf 10000343173) (lf 10000343173)) (lf 32438747504683) (lf 7315628109) (lf 111225898279995991999184944)) (node (node (lf 14026940553) (lf 131951865233436) (lf 14026940553) (lf 14026940553)) (lf 62125695639569) (lf 48934106505241) (lf 69826438225983)) (node (node (lf 50031738724379) (lf 1695939) (lf 50031738724379) (lf 50031738724379)) (lf 12953559227) (lf 141302345474209) (lf 3211559)) (node (node (lf 8264866511433774596240) (lf 15301853284) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 811075) (lf 7449960491) (lf 3473751))) (node (node (node (lf 1122313) (lf 14227767303) (lf 1122313) (lf 1122313)) (lf 24741897609229) (lf 909391) (lf 1007733)) (node (node (lf 46731190542357) (lf 131952670539816) (lf 46731190542357) (lf 46731190542357)) (lf 7084346957107568115856) (lf 6241869851) (lf 141304224686273)) (node (node (lf 103914654638229) (lf 1597566) (lf 103914654638229) (lf 103914654638229)) (lf 12684992669) (lf 107598678076773038304280644) (lf 3326257)) (node (lf 55528357437477) (lf 125908377215173) (lf 68727060930637) (lf 3506533))) (node (node (node (lf 7379454313395251101828) (lf 85772107743256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709974640019669132) (lf 132506252353681) (lf 1908953)) (node (node (lf 1237015) (lf 11543756844) (lf 1237015) (lf 1237015)) (lf 4228325415) (lf 139103322218715) (lf 3482023)) (node (node (lf 6375858207) (lf 1835215) (lf 6375858207) (lf 6375858207)) (lf 8523341883) (lf 13208364209916567371846) (lf 3473729)) (node (lf 15369281669) (lf 99135754527527676485877768) (lf 139104396091597) (lf 3408241))) (node (node (node (lf 1695889) (lf 138548666662936) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 102762974726248130400518164) (lf 114852675792889672121417788)) (node (node (lf 48930482233367) (lf 13087801408) (lf 48930482233367) (lf 48930482233367)) (lf 94905178124557991190806554) (lf 8265136760400524181660) (lf 3375385)) (node (node (lf 35736342732817) (lf 138552693194836) (lf 35736342732817) (lf 35736342732817)) (lf 35738222010417) (lf 16175145189) (lf 3293515)) (node (lf 89462576903014139050622984) (lf 1695949) (lf 69826572574823) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p2461966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff256ac2ab01152b4e15e82ad01152b4617382e501d207bc0f686d0959f198c33d49b386aa17fc2b989b2959b0244047838a9597119c249409387ba024c1ed4ac98cda0bea563c64b0d492b1613e827504312b0e40187918fee1e420d0c16303412b061af82e6957f035416b4abd8d7a29a255dc64b0cf92ae615c821a956f11642964ab58ef20ff2559c30b11f12ac64ca831911a92abe0ea82d4955b078c0d94aab86be245236cc6d90f0129d61b58a749553058454cc303060e059454c4aa786621a3a552c591153529e653c890a95471a94550ca230ff9292e15c81ad843206b410d47c394961f0a54fc22d04b52a760e8821a953712d43304a9984f2022a54bc03d07a52a561a081cb05ad2a4e0ed85e70aa92a460e58a848e2320043884a8f8bb21552546c4cb0d152a2e10e85a89513073c158821a950f10ac214868a950b0d041684a8389662952540c6630b8e19ea53fc9df0ac5148e4ef85448343148c0d04a7d8fca201253dc3bf0aad29e652a891294ef066c259811688670e841d183f284b3096412d843300dd29d61b6808a94e71ef43f28792900f1ecc4034a718882110c1fa47138dca1c4a537c2a9011529b63ef87b990021ee2535c1c705a129a62f0868c94cf0fd41f9842307952996242852e94c7119c23d473990021ce2530c33705a5297e06382d294bb0abc0e7821293cf279c3dc4a5b8bce1a32255c4ab01920452399c7fb0e65248e491801494b3119c32c865294af11641fa4a558d721982529c6bb0cc129461df8552949f21044ab808a8f771fdc3dd48e591ca20b400a4a4d921a066c4c74a4985720862513c0d5095604524f5c58903aa085a4e3c2b90c7526e6347833712111c8e3ec8722901718fc3a0ca2707091b9e40589b9128a19644a589eb129a195c4a889c70682233419b8901144222bc147832b11ce0c24322834b05de07ac17287410dce19843ac857f070a254c358894e9443161c33049eb9372251432b8951138e0cac4738343111e0cdc4808341119a0c2432c894b0c8a24644f5865f129a285445781d50aaa0b542ab85e500520f1a50cca0b071127ae0be89eb10d928561a589da938f202c4dc89450cb2252c48c89430cae2544347868d0baa271a506c9d50e4d272e06a82d2937326e450a880b106e250c48c82d1144228644a5865512a22834330868f0d1a164c2e889ca94630a3c46649b9901626e406a80d910da223c4a9894d128e039c4a484a50cc228c4480817d149128c62b48645066e0ccc18f8951119a239c32a835f1296161c2bf88af129e0bcc2e08a310bfe1ab4173861f0e82292e40687dc94930c24322835505e20b9c3a086e70eb20e1c35786b112a2253c1a0858d119a276c4574a47820e29163a0880d0dfd28ee03b83fd0dde28e63fd87789373285441b89191372240419b89510caa252c50c82d4937326e416a8a15106e246450c894b0caa25441a18a39111d26e651d88cd06122854322883712320b544dc8a19115e252c32a89510656239c1a589db129928ee51d82d494871294520c4ed091128de2528a36947f13e43474a15819e202c51582d51476233450a8901066e254432a894b141a28f651a866094770d040ed89510caa252a50aca1512a228ec27589489477033c5068488947305f44368949095a28de2758488942b28ac18480cf05aa19544a581d5115e0a3c50a894c945f27941c64a158c8a254c35781eb146d202e322883712321aac50a89510caa195c4a58945101607540ed8a19115e23344a9894d145607ac1848a2f12020a3c51bc2ef06aa27641c24a358a9e122a405ca1512a2195c4a282d505a2035406c830910da223c4a9894d146e1b9c4058a350bfe253c3618948946f1aac3ac89490d8e24040be82f106aa0e1a51ac9530d5618fc3518355145e2402519c7ff0fbd28c614e829312020ccc4664a2f8d8e2522516ca230fb928ae06782d294531a141684a278d46282e505880a8f8f1fdc3e3474b8dca1d2a512c5870aa9288e406880a94430b4416980cf1371287e3e387f7102128762ff861e943705f41c64a19839a077c00a4a1790221d163fb8744942b1ae44a44a1390221e763fb879c941f19045074a118b5611243104a0f83d61582506c4a51291282e4068758941320043804a078ca619f43f48a05901a1ff2501c0c90911280626b867c93ff1fa432949fd81b20b5a4fdc5610c9e0ba24fcc2c505d127de265867893eb1dac37bc0770db21bda4f9c18d033a022a4f6c57f13d927c61d2847a93df17740ed855493db17742aa49eb89662522370c6e10f2927a64f2838693cf20043ad49e58eb61ffe40087fe93c70cdc1c849e18a6206fc0f585410ac2277e3db89dd901a1f0a4edc2ef051e07ac1c189d985ca275e3ac89d5901a1d024e9c005001e07824e8c7f70eb9273e09c813700c6047408d86d1800201dc36687fb0ddd1b3e00086d10d9d27363f287bc938f271c4a447618dca1d824e5c4e309ea10424e4c8010f1d271e26f84ef0821271605b82d6938700041fe86cf0fea1dea4e0c4eb0d1526fe19b868c937b103c28149bb88be0aec31d473d8dda1fe439e49b9838e074c00a49b791ce23cc47683ab08e926d60d78233081b103400a49b383d60bbc2b0847f8c9e0b9223bc4770c8611fa4d8c1ef0c0215824d7c4930ca20b9a4d6c3bf090d) (ReplayFast.packedGroup 6 0x1f923e8c8210fc51f3e42687d08f9321743e747b5904a1f223d9c8290f691ebe41b87b28eaf20ec3ab43d388860f4a208c83d0f5d0f4621d839b07a1004e00984108013002420840118022104200ac93700291fce49580148fe324ec00a47ef90d600523f6c8ff00291fae49380148fcb24cc00a47e3911a00523e8c92f00291f3e49f80148f9322b400a47b5919600523d9c91900291ebe48f80148eaf247400a440b88160052200c40100290e861d080148daf1d5c36b473f8eae1cfa386c7570e191bae3ab86ea87fb1ebc1fe40778f5e01da000c7af00011eb63d787ac8f4b1fd43d247218fea1c823b4c7f50ed11d8e3fd8ab48d9b1fec366401d8ec60072398c7630e611cee3b1873a8e2f1fdc38b47718fee1dc237cc8010df11b8e40086e28dab200436a474f90021d3a210c7b308411e863d987a08eeb1ecc3ba46f18fca1bc236dc7e50db51e0e3f287e28eff1f943e447738fca1dca0d5c80d035502be40680ae8ca71fbc329471b8fe2194a38cc7f30ca51c5e3f686528df31fac32945a38f9e168a37ac7d10b4514ee3da853a88431e0c21043fd8efe0ff20d5c71703551bc638d81aa8dc71c640d540af8df202ba03bc6f500ed1b763788076803b1b8c00e46db8dba007236ac6db0039000636a80008daf1b5c00049cf8622273a145c29d05152e0e4038b82969700c45a547e98cb21fa258ec57d1639075e00481d695f301ec57c4b0f8cb22c3a5aec2b317191de621f877896ab0e7c5aa4b218cb22d7257dc2ef16412aa618c8afa94cf021c5544a1586162852219c43314cd27862b789e0962712745cd4a978cb22c4a1d1c3a3152d2df62c78b7c8343028c0d04ac1858a2b024f5c05913d507c601981f08a770e7c29d4609887e1822287c43d0a1d144621e851087730e641dc404f805e013a1e8c03507a1114621c845081db00c40764b518d862d421e3c3a1078d017e01b805e80b700dc02d405d806e0172231c44108c51186220846088cb110423240f3807203ca078c03901e107d601d81f487930e841e44515888a14521e9c3a307a5182e223860a81df00e40774b73806e2dca087c037021d2ba609e8ae8973f17fc5cec5310ac12e6e23380e709251bce379807697330fc44a14a398a1e0ff451c87a88d9b1b340004b978e9e20044074b9587560f724ffc1eb04091d4e3b187528e9b20343a64371901a27fa1b7c371010a0dba3bcc3fd0c121de43fd87d48e6f089436cc3fd0db21cda218c42f086209725c9cb430cf92dfe4758b7e8ff3109421786388ab317742ac47158a1a142451d46ed80ee1bb43fc8714972317dc31b4b8f80fa01ec1ba47d9888a1104296475583d617fc2b243698cc619f2145c28b053e0da43aa80768de71f643794b8d80f6067457c8321072d2e1633186a497072e0c5c243cb87420f2a5c5c03f02292e261408638970f119c23c4b858c7618f421785a5082114060c7819b0a012e0e1d083a307d929be15b8a6e937b10144de4807888e110431d47958f2a201c3414b8188ce1252282c5c70b82266a280c50508061402570c05315c12dfe416808a96fb0aec02b82188ecb1fd43b24b7b81c204225bcc7990ed92dde2ef868a821f026c00f810f00b52dd6157839096e7026c00f810f00b92dc6522810a96df27743fe4b6d8ac627743934b6b8b1a1adc33047818f020ff255dc64515752da619382d696cf042c57f838c96cb14c42b78af1163215025b1c33505b12d8632a864b0c9e1a045afc7bd0a812d76233849b075611ec539853e96b70ca41684b59896a16445abc05907e52d5629b853913852d4e178834b058a0e0c4eb8b3c96a3162c5a7c4af0cc12d3632484789697039407086d095ef0c3c57b4a59875629625a4c33f05a12d1e3288478968b195c3408b43958611e25a0c1cb166d2cfe33d8a330c492cf607382e696770f3c2b14b3985660a9c045473d8e7a01da53ec6790f7b29f43de4b3786660b4259ac6550e1316e433d47038fee1c0a372c6e50e111bbe377807696670f3c598c5310abd2cbe19b89ca965b0d241ca4b2b81b20b4a396c75d0e8a2bf236fc6df0e592ca64d282c514291e1603b87850ff21bb2593c9d104111cae3fb872a964b07541684b2383b60b5a590c2c5069607ac57e8a0d040d27464e8872a963f0c3458f477b8ef60ff258fc17d070d2c7614e82f5009a082458dc10d14131cb43f287048f1f28243c74b198f721ca258bc881162b12cc4cb4a598a6214fa3f4c53108ce11ec52c878d101a1fa2589c3ab0aee1522588c5310b7a1502587c5450c9a11ea586c3ab14c52c2e250804d02192c260b9817d1102265c259852e960f06f410447a786160e123bec7a70da70ff4369877c960b079c1ad82e4960715544cf47078f661c1a580c38315ff274438141d7878a075c10b85550aae10ac01183c695fb07ac1724afb852e17043598af6954719a4356835f154619ea57cc07d05660dd41ca4af78cd20d2c33d8af593ca0e12579c5410c8e19ea540c65515012bc62b781eb04011d06325874095df07ac2ba820495db0d54358838495d713ac252848c8f3320343cc4ae98166131c0954ae7832e0adc1ca4ae5863e0b423aac6f30fb21d52571c58715c3075c10b4adf8142022a56ec3370d1d0f160eb83c50aad2b6e364819b0a5d2b661aa8384940b28143a64ad793aa)) (q (ReplayFast.packedGroup 6 0x17ec2d6861e86c70d8c3524c07945a187a406c009101930161a78b1e98072514600c4af12ed2f5e4828bd6977312845dc4bb780122eda5ffc031005e04225fec35706b21b725fdc7b90edd2fe63e0854481c717fc1e784670eee1e8c3e683df07ba124424a855f08960eb428480e316a92fde4738bf5895e23c25f9c1bf0a812fc61d583e097df05f444c4bed8f321bfa5f5c9c908ed29b6536861e97d3032c3f64be7801e001c06e4be58cda23fa5f1c1db1509282e3508a13092126e6336834f070a282c47fc5ff0d450be647f82f912fe21fc5cd89b897c307ac2b78bba97bf1dc43f04bdd83d62eee2988562977315ec1d58b0e9373244c5dc89b913552ee605b80bf11422e9e19a82d2937323e44ca835f0cda26e4294850713161a945098b1293730bcc24c84af131625440738bb885f323fc17c8ba08e6b00245dd44718bc21a4a17fc0770de61cd4385822502420bfa1adc04d0afa082217cc8ff13722e9a057c35d06b61bdc36e82c50492091c032806305f2088411187810d9e2d2c23880ae8357088429c81aa97b70a44030824897b3233c46d85df125f00244974bcb80221f3a4dcc9b906be246448a4bb58d7624524dcc919176a24544858907156a0bcc162866d179624445ec88c70e861d143dc88110d4a141c29489b9095e0d0c48086930b56176448681bf0cb20eac2bd85489797241c1798bcb17b32cf44844bcb918e0a4c3a387450f06204435285070a5214ac4dc84af08920d0c4808bcb0d252f5e009801100121fb25dacab517692f460f3860305ca285c3514bbf86761a3a47fc93f11fe23e45e888dd10fe0d2c1628bbf0f4d2f562de8a9697a702dc1694bd186960b1443f893f17a222845df8b1e97a30cfc5e9833f05a6032c3f88baf83960b4247fc8ff175e0d143478bd117a701a406b814c97a31ae41a28a910fe62f3e06582d2972b15ec5ca4bcd80021cd41124baf975e23fa491cb3d130d23fe49188fe925f004400987b2924724fc497886310ca0a3c1858922925f24fc5e186b9125e23c25e3c7a90a1d24be1a58bc70eb227544974bcb8afa16ac312492f86960b144974bc993aa2bf24e2c1b513892f1e46a87a7851e1e9a5e2ca230d452f0e1a1868e97832bf4506820092570d7c16282f312562b025dfc75913aa2cf44c54bb586821a3a5d7cbb510fe0d045d7868e976b2ed447c83410d1e2ef635c88f09777004c00888e4976b2ed445083410d1e1ae444c4bb7802600443e84bb586960b1449f8b1f0eb22754497cb3d15fa261a495cb8d05c92036009880c91ff23fc45388831182247c493c9191151247e43082c5127e24aa47fc92711fe247c46e8863176a0bcc4428499126622b425788d4923f249c497887f10ca217c5d3893f123d2ebe35c8876975b12bc43b491f86960b14188828f123d1b560618063075a011c0de86d4925f23fc49789b8971b079c5d649b993722ad45c649b9974222844dc84af13292e365d08b8d137212bc56e890a971b2b7444449b9975e0bcc24c8b8d017e12644dc8add176d2ee60268ba4976f039c1798901009a2e9448a492f9266126449784af11320a3c17980bf02fa0e343ae87031767041c588c0e7130524be147893305e61264456892f110d249e47f892717662edc5dc82f3162212745d789b913152ee6454891911812ede46e8bb59232231a5d9c87f174f24644334b11974e2c425d8c21f0da12e9e5d38baf956a2e6e5cd8912975b07945a54ba7974e19842c585851356268c4d3899d0bfe2eae32c8ba98b7a27825d3c68b0d1e16ac330858b0b0a0cdc4888293121e24340df865916c92e960848a4515812e8e1d6847696232e845888889123222825d0c8e1123223e2588cb11171b2e344a84b9b8d8e26525c6c2c51356268c4c5835f15fa0f3c23380e716531d243d08494962302fc55a89b901ce2c4437f8109009a2b744804b1181ce0b144ea8ac105d207ac4d24ab58d761ae44854a6783ca06dc1024927924e23fa50ac1bf0cb22c42493c933127e249c50a885f093a225a50ac93f142a218424e88b6942b2854431849d11a528561478a151246219250ac49d11de05f43fa89db893a261a49fc2ef05e22182499c933110a0c2c4434927924e2214443885f11060a3c497c2c506960e143ac89d5167a225a493c92f124e24fc46282c506962c7c3ac89d5167a234a49fc0bf02fa0a3c1c6875d0e06041c07388ef02fa02fc147838d0eba1c0c08387f501ce261a49dc5570aaa24de21583c692670c3418b88c4925f229c43082c512570d2c58f875913aa2cf445b48ad817e05f4456834b118a239c147804d071a2bfc08648ad870e1d643ae89d50e06041c0868043009a012448b894111ce22b41628b4b03ca0b92493c86310ca0a3c491c2c50696247e1c2875913aa2bf443d48ff91da23fc4bf491d80f60b0247fc8d1112a22d443988ff120e246619b86bb0d1d23fe18882c5069605f44ed897a919706fc10448ad858a079c172488d9252257442386d090d70a342d78a3a886b0eec22984e90869102e2058302908322ec2dc88be9043131c183440b824e102a406c0110fd52006115822d0822022a3fdc30b16511fde0408a668feb0b1450a43a388860e8a00ac85500291fce42487f28fe321643f847ef903a1fba3f6c8310fd91fae42089228fcb21143f547e390a2) (ReplayFast.packedGroup 6 0x33b63d087ca947b28f4476865911e6195c47c86450d72337c19b88e1155e229c676886509662d3c33088ef11ea239c2b4857f11f60f3c47b8cef86aa17fc1778cc099db28f4476865911e6195c47c86b9155e229c66f833711c20bd432b88f90cb223cc35c8cdf0686221c19b88e102fa02fc32288ef093a039c08386ff13aa2cf4675c35511f533a63ae838299bf1a3c34684df19bd339e27586b90d1d33962bd804d19c70824504810a99bb074c0e388e48d0f1644330868705a528f651e88f30caa337447c4ce185ea0a741ad4cdf91d617542f28734947b28f416a4b298c8a190c0f583cf165128f61698a3d148623c2593cb27071928f666e81db068e23c436384a51479337651b88f099b713d439a4cd98b062a3a653c30f194d335e0b9811899ab1e0c3af4b438cae02fc26b8b4318dd334e14b85c10712279433d4cd183aa155a13bc46708d6158c366876707a106c613b81b0990f048c1814b89967a321c58941b1836208ca56ac2bb15a9038e2b480bf1712269c07188c10b22161c4a889a3133a262c667c3ab0cb214c425083cf1642298c3c6879313ba1dcc2af861107b53336536853e9997073c19382d09993073c1684cc78eb21d743af89dd0e061e0c2af810d07b2188a071c65b01c5331601380dc998707ac1aa8cc297e32fc41c54cc3871615845f8c77f0ebd038e5f8899d0b0a254402684a113462e244d3856912da215c4c58cc30dca038c4d54cc393162fc44ce858512a2013425080bf05e6039c0844bf1934614f40fb8b89134e265405f85690a62164c25781eb17e215842ff89aa97e30bcc32c87cd0f8a1f2c37289c90f42262c24e80e7170e2c4c08384cb0a0e05cc29449b1853a07ac37f870513aa277436f89b1040e01245a582e905d632dc1a986ee9713265405f85690d8616342c5857f134623044a8899d094201341d581eb05e62e2408480e713152e2629886590dfe1c0438289dd0f721b7c3b985610a7e081c5f885f70b562e224fac1eb0f1a1e5c4ee86e51362158c0838c4101ce03944fa83d0998307ac57e8565197f1dfc3a34cbd80520f222dac64b0d450d362da834c997711b423789c28a17125424b846f0d9e142a118c2310365142e3bd850b0db932e60df82930b7a2d9265bc2c705921b3265ac1bf15e22d943938645179132ce2ba8cb30c9e193457e8c87092132ce0f582ef0ac61f343e5874b0f422bf43288490945f28bc3414cb18b8216e44628b3711e532be19a8886995b1a84655ca2d0c3932a636388f094672b3c519861e96f314a42978507089212445bc83de994f0c2418c831b118a221c16881cb194b30dc1694ca38d8a3262650cc970b8e327e4e688050cf5327633d8a330c3931e62a9855500560f1c202845718f1326e25b866099330ad41998396992f171c5f94c9588f6324e3c781089923076c2ac4c8f8a7e193423a4c8d8d861164257852e8e1b0bf4055812185f60bf42cd81210e1a1e02585c2f5017e05f45854c8b8cae11a42668c770cf92d3e2c28b4e991317041498b3e96532ca41744c878f421d22642c885179e1eca63ac89d01ae31d2531c49d14c5320e19f80cb05ad320621c843b18522f7c1ef4a1b853a286a5c3c49d170d31fe05b847a98fb0b141af8afd18f7285c5f24c798c7a18d4156860a98ef200c3c8847498eb227406587e2869b14cc5f94151869a05441c34c7381ae032c3f542cd859a11ac37c4c7184da099c1004c6f8cd20c54500415182a20bf2636c5330a7d2c161628b0486bb0b14072835c98d719342b14c698ef614d4367491f8ec630e448f8a3a98cf0a241ab83848ed31dec3b48a3b0a1a0f4259bc1db166d2c3e3dc89c9076e070458747d3858a2bf22e6c35f0d450ff62e683fd0fa53196234847498c70a6c0c0838c98c30cfc4514c5f913e0cfc46d4c5d91320cfc46a477d8502187a26dc77d09b5316e19a83331109055e0ab82fc98b3226406580d70fe5315e26985bf0cf131561ce839908e9314e4b0892d109628ea628c2971149313e3cc8494989b31343678b0780862c1a626c1b703ca08025c6c2e5171a0b9a625c1810db92fc6224845912a201345f84c4980860704104435d86ba0b9a3c2c78508a1311e2fb85a8988b25bc009800900221fc2406c9571019310e2ec868a8bbf30fc2ef4c41809205ec0864bcb8bc217a45e54c3f8bb217945e5c96b0026002400880148bbf266c4b185df002600245e54c258bc2309261ec8db0bb2235a61dc293053a231a61cc36706ca1bba61bc0cb01ae239261ac0490302043200bc201002e081a619c0cb01ae1fba2fec6cd0d9e1bbc2fe877a986323540ed898e985f0d3c3d34c2d866e0d0c4444c2b93521af44cb4c29887210fc3114415882a104c23b4c2786820d0c4424c258bce266a611c763184311e420d847a983f0d2447f4c1d82f20d341c34bc78d9a2f1a60dc29b03020e2a60cc469097611e21b1c66d02ba0d8a60bc15302aa1a920c2c6ed0309305621f843d0d41304e1ce839f06e1249e3368361123f180c35142f985f2229c4608927181e247c5e18882981b22cc6064c118e2e2042391c1d905b11c2e336834b058a0e1c3ac89d50e9a288c56082e515920bf460586a50d460384072826d034e130c09081f10e461c2a607c6b911713036004801300221ed2605c34f17c930262ff86a08b5b))) (q (q (ReplayFast.packedGroup 6 0x2cce2ff8b329a4716e44794d21994e347e65488e09a37346c4784d1d81b2122268dc6c707220d243514d1982e6045a68bc57f0aad3456567835513d10f361e6803f0ad211241ec88e70b0a12bc47983ef1a270e9429f4d1186320e12314c68f0c521a42687cced092d34362ab85550bca0f1a2f3c5e711e1342e47f86470abd34260e78a8497532ea42a94d07822e046405880f29a0b03542444a2983aa28a42aa4d0387b6157c680c9dd0ed933fe06f811699f703441694cef8c9a157a66fc4e30911336e1478382977f15fc2a98423177b18f431a82750c152ea601583c683f715b429881fa974316f430f4b2981ce0bcc671820902e61c9c394839313aa1ee41a485410c9e2cf23e1c7c30abd07ee3cd879f0f721dcc3bf854507ba07ec2b149b788ce11e4248873593921e6a2f3c5e7165223cc39a8a53095e239c4db856d11e91cd62b486b90bce1cd44628b2911e6202c47d88f5136e16445a888a711ee29962ff8ba88e6b23ac5df833b09de137c39a868c936f23d447d8b2911e6299447686b911de119c2f3880b1056238c47488e7093633bc1d585ab0d1a1a2c19d84cb118a26dc2e48cda9653179c35c833719bd29962f3867306ee13ac5d045e78d7229942f388ed094a19822f3c5e711e922b637087488bcf1ae447788ad0b5623845de84b3095e21944738cef11e6176466f85e711ee0c2446282970ae223ec2ff86b105e22ca2677c56d19f52ef65328a5496532ca45764a65915a16ac47086b911d615a44778cef11da299466f88f311ea33ec4738bbd0d1e13bc27984df0e6a24ca67dc53108ce202c24d8cfb0756132c29f8cfd94e611d2532c8f5115a1a241848cef11da1ae447785690b5623845de88e7079e33ec47985d90bce161c47b88c5114e0a5c53288fa99f7126c1e78467101614c41d58b210a7e1edc3df87990eea125424883db07ba141c22480f90a4a12cc4324cef915a238435c84a509d61a3c2438a3711ea0c242a5842b00522ef41e447358bae1cd251ec7c10e620d6a456c6b9115a270447648ad915a28f4470416782ce145266dc793139a1dcc3c689dd0f3214c41e7853f0922157c04985970c0e1c52546c58d11ed28f635c88ef08ce28f42b4868d061223cc40588eb1056238c474868b11f623d426584ef09be14c45de8c4f0e6a239c3c687930b2a0eac24d83cf0f3227743b989cd0a7e12442af83db012614242868607082e28ea51ec4730d7223bc2338a8d147933560be84790f1f1e3c0834c4f88ce11cc40588e7093626da5dec5910b16229c47b829d11f60d5435885ff05de1d043964a3d91de202c52a8499096612bc47a886511ce26dc07383cf189e1e32456ca3d11da22b44538587163707542aa4a3d8d722702456c8ad11ee15fc2aa8553005611cc35c8b51147922b635c8cdf0612238414e88f50ae622b447388ef11f60f3c532c6b10bfe0d54177874119811cb614e83550e5a2bb2456c6b9169d202e4568865101633ea51eca87078d202e40588e70b1628f458d88ed0cae196447c88f30d6e2992405c8ad10ca28f458d880b11da1aac32b865911f223cc2bf8a658bb233c4472c2cf0aa922b65328a3d01a6031c472480b87aa299440588a7147a2c6c47686570cb2128447c88f30d6e30dc4438cf106120cdc1a082f3115a238258dca65147a033c06d88e494cb299451e8b1b11f2195c32a88ed11e603542bf8cfb10c92ca666a861e96372ef459488ed0cb223cc58d8cdf11e12c6e5328b2911da1964479858511ce23d458d88f70ad2202c4538645066e238447788fb079e33ba594cb1b11ee28f406a8b2910c92c6e53285691016229c51e80b70afe162c47988e70cb223b406c80d5110e21940268cdb06820cdc46288e1037e0bd40be828f11de082424f8b1a99b71a342e88cdb0d1d299651e8a6510ca03545328865000e23b432b865911f223cc0e685570aaa10ac5de8a9b078d29965328cfb965223da67bc49317da041a594c80b114e191432088fb11ea23bc17980e7156f15cc0f585ff05d232fc2b04a6594ca202c4538ab711ea23bc17980e716522fda55bca6519f62ada661c6c311e12ade40588a7147a02dc322864311ea23bc0f580e705d22ca43a488e70e0e1e84083849311e205cc28386c3156d29964058a3d105a126466e88e719ee23b467d8cc311ee0f4c47886c308b20fd41f6810f14c933ee40582f3114d330e67b88ed19ba239c24c8a3d01b2221c66188f90caa23cc67cc1cd14f5330e40588a70c82294c470817d11f623d43588cc299ef12744774cdd893e23ba663c3371649202e51e880b0ad2161c2c6859111ea23cc47b88e70caa196447c88ed01b2035406780db110e219466e88e515220b444628309066e23840be8297147a02dc32088fb11de1ac42ff82f106aa127c66383889017202c479865511f233dc52a88f099ef202c479865919eb33dc4764cdb91d6138c66d480b947a33d447a88fb19f223b432b88f91526075446282d10aaa155c66c8309066e10ac01488f711c20f1c2ff86b1052e0d5454d880b05e2219267cccf50cc233de25288f099eb1aac51e86430c7e07545de88f90cae23b406a88650aae0efc47388fb11ea23bc07383cf093e12543ce881111e21b1c36188e111ee0d5447f4a3d947a23c2679c3cf196533c62ec868c998715cc14e85ff1985) (ReplayFast.packedGroup 6 0x1e64249850d11f535d6062817302f205d447088870d8e355e19a83969a8f03140728d570dfe351c6ba8109021602dc0ba815511e2221c5c48d77948623b26bac0c51a8e2cf43a2881106f2229c2f388f90932127c47385910cc21aac47d850d1709357e36386609aaf03144ea8b3d1a8f0d9c47d437986f223d2522ca451679346e0f381e50da1077615a85dd0aa6155431e81dd08460f1a5fac3a5090d0de66ba8bf506f11df645682e886f30de4470877d0ad215cc6af88f68efb35d447d8d571a8e35d42c288f30a62179c47c866303d60de447080c505e6202c65885ff0d5a32e42b088c513ba1f1c19987dd10221df468d4d5786f2355c4704d7583d6031417988e70aea35c44774d73866a0b440e68ca49ae3039c24f83cf1ada1254328864d05d235be65f85629adb1e8c3cf874b0efe0ba4327856286f3179c47c83791ad71abc47d437999d620b41e983789abb1e7433188110d490de6477837911f5352e65b86ee86f303140738d4b11ce0de417981f701ea179c47c866311e22e0c47b88f5191b07ac6ae88fe970712bc361845907da0fd4011805b01360274646852d098a2e0a6a5c379018a0bcc6a5829d051e23dc46288ef01ce33ac47a81eb0aea0f3c175874713de1dfc5dd88f29ad3194424a4d678b6606e44e14d4b9a9615d447a4d658d46357650b82ea9ab7039c1e78b809a9733ac6a588ee980f301c3514d4b818a013417980e717be07ac47a4ccd901e1ee429f4c1b8b7233325efc207141a0baa5b6c0b901821b321bcc37911e929062668a3a936318945ef83e08ecf036452043798ad20314179882b11c623a40f5837911ee162c2bf88e711e6013467587670ec21d2c3988c1b05ca0bac1028207058e0b2407281c105121b423b3c56906f223dc2c588e70afe23cc29881eb0f9a158c1e788ee879b0d4c1a882f30e961cc41028207038206e414d8b4b0dde32dc174437983d615a406282f3053a0de4473804d040e1c9c4ea89dd136623ea1bcc29d03d615a406282f30bce23e4405882b11c623a41ea858511e616e42988b65036a07040dc89b1079a0d441a98d4b0e8e20143b382e90c9632dc33d86ef06120de402482d7016e04123b3c1eb05e603840738b4b0d9a01243b3820707a22db21e6c58511e614c42f388f90b720a740f58569018a0bcc4058d5b0c962bf43a187470f721b7c1e64d5b8bce23e42c288f30b720a742b48d3311f5352e2c288f30a62179c47c85b9053a07ac2b480c505e6202c36f89cd079b1dfc3c182070ac618941e688f09a6723fc2ff8c06818b23d42f388f91a96238447d86af1a66229c06288e7194e1cb44788b5111ed354e3ff87289a9723ec69988a7018a239c2f388f91016198c6a585690b16161447b88f311ea1ab42dc81eb0bfe14c42b087c513ba1f1c3ff87dd102219ec30f83090502346a6a5c865018a239c6548a9a9a6723c406288e710ca2a9447d86c711c20d542f388f9194e198c5a888f70d5616444058d6311ea19ec661caa111fd031643280c51986229a5fdc53f17f60f6a661c5e711f2202c47d86631a962a346ae8cc3159e1ff46ad8a2311c20d543518d550cc234cc47a4cc39a96179c47c8d531a46330c6b1c5ab0b8216e446288f3039e1552691c5e71a4623e26a9c5e711f2354c33088f30b1a16e447b4d5d8bce23e465388e11ab635746b0ccb111ee16346afc6c50cc1357654685e711f2198c4058d5d0cf1356e3fe89dd1ab535762f388f9194e23845468663099623c4363819b0a5e198429484490ad216346aa8507195a23da691c58d0b0e348c47b4a8d8bce23e435586ad151a19826adc8f511de0f3c6548661144216344798b3111ed35662f388f911f6198c3518d551aaf32a43304d558b1a23d42ff88f69aa7161c6a586609aa3199c33e4d4f8eb61ffc3ac8a230cc62e143518acf0cfa12ec2cb841f0f012de63e289c908e9031643288ef11ea23ec5bc80c511c20f3c2ba81eb0bce23e440586630d5e23c42598d4f11e614c42b187c50ffe329c33e4d4f8bce23e43578ca70e5a23dc696c6c3196715fc3304b79818a238417783cf0aea07ac2f388f909962de4476849b09ae23c444384b3032223ec33186af06aa32cc28385290d8623dc627c5ff1a592de626584ad1a091cb61aa82ef0e5a17fc14e8740818b0f546a580c511da23c40fb86c70336341426e80d50232122c011805f00f6027c28a852c818b352c1e7857503d6179c47c8467093623c4363819b189e132c26b8b790a52221c01f811914ee03140b680f2989f198424d8467079e0f542f388f91016313c479857f11ee23ec33186ad0bfe282c2b285070f8a1f2c29689c90eea112423c8d27016e00fc08c4c4f8a7a14c462785631a9b1dfc3c94d4b896623c26a4c80b14c623ba6a3c58b11ed35163568ace9a8715a42f388f91016161c47a8d2b11e535064058acf0b5616e452888f288db11b428485ff079e282a1acc35706b228ea69ec5af1a7934fe146886b147634f6332867a9a77180c2fd8a3a9a730e1c57f810a9a6f007c01382169a6b161c0e882149963179c65888f89a6723fc6614b3f8b7215dc59f4d318ffe2b3a697caa1159d34b647f8a1f0ac934ae2dc8b331a532dbc5674d278ae20f3c1ef4d1981be00fc68c4cc3998623da598c56b0bfe2cc25cfc56b173d349606a81db05a9)) (q (ReplayFast.packedGroup 6 0x179c47c8663018a03f417888e106f2229c40589c90ffe32941ec867b0d562a345fb8cdc87b3031407e82f111c20de44538cb1105a2ae447b40fd8bce23e447d866306f2229c1ec86ab01fa16342c388f511ee23cc65488e10d96329c1aa8cc31af103f61ec85e711f2348407e449386120de445385e7186e23e207ec3d9092600fc1bc88a70bce23e407e86d311c21b1447b85c10b72231447982af15391b4e07e83d90d56179c47c88fb0cc6124c062880b1056238c47483550da61d643fe86d1159a0e1c33e88f11a3a05e420f84cd0d8634fc47b46d391f60d5407e83d90d56179c47c8663092600fc1bc88a71016238c47489d514462e14351859719ea0a04368875b0ffe19f420f84bb0da61eac68f81e3042e20b61bc88a70bce20b447c4d1f818a0bac07380e50a1d33d6249803f06f2229c2f388f9043620b60ea81cf1ae903f61ec86ab11f6179c47c8663092600fc1bc88a7018a202c33d87fd13aa20b4140821903c633d447083551a2a03f41754cf599520f62416c5e711f20f64355880b11f6198c33d88090ec21b4468f43d991f6179c47c8663092600fc1bc88a7018a202c41683d911c21abc1aa8cf513aa288c3518d551a82345433d80fd10120bac3b081e30da20a0410c4d4186f2229c47d85e711f2198c1ec88e106aa1abc67a8a230d4635542fb85ab1a8223cc2e385b9118a23dc15886369a830de445388fb0bce23e433183d911c20d543578cf514461a8c6aa866111ea23c447f85530aaa129425788f70056348e1e38405177d33d647d83d911c20d542f388f90d5e20b4249803f06f2229c06287590f1a1ff43688387194a0a044788d1d0206198410d84af1a92239c1d581d511e50f6641688fb17ee0f643c687fd194a33ae3308cdd91de2e9c67a4ca58bce23e43318379114e202c2c68d2311ee1ab433d43d986f2229c47a882d0bce23e447d86630926202c4ee8ca50ad216342c38d230b22355447b88f311ce1ab459883d9193932963cc89d511f620b45fb8379114e23d4249803f018a03d43308219035a12640f181f511de01f4042827b01ce0e541c882e9066a19440cf8495095e0f3c4734bf786f2229c47a85e711f2202c14082b911ee1ab465885ff146615a42b88bf70cc120b647a85e711f20de44538ca711c20c2447d866311d620b4652828105720abc15482b711ee231404586ad19620c744438d73030e23cc1c9856b069234ca652c5e711f20de44538ca711c20c24249803f07220e5c0b2837504f6297410988c5186f071c18e8ca5110d2b6633285b70cf5124e24988ee8da31abc56c44938bce23e436888e11ad623c42f388f906f2229c36888e1194e124c0628c37093a127c47688e70b2223ec1aa8b51070a23dc3ad87ff1a8130de06280e711e2179c47c86d111c2329c2498b6702fa221c61b8109016e35dc2f388f90da223846538493018a202c41588e311d202e406088fb06aa0e146a787590dae27541638b3c986f179c47c86d111c2329c24987030eba33ac1c246d191e230dc1bc88a70bce23e4368858d11ee1ab447d4c3791f60de44538c371a4623c4368c0c51abe126425284af11de23b447380e70da2042447a86ff0f32356a61bc8ef11e21b1c2f388f9101630dc18486630cf6202437280c501ce350c3308499094a042436888ec986f32a46c085e711f20de44538cdd057223dc41688eb11f61ab433182af118a170415b82a90116124c062880b07260d240b48d7b0cc212644788d4711da23bc0738d83159e19e418e84cb110e052416881c7186d360e06288090dca1b440844d8186f2229c66e882d11d60adc154808b031a23c266eccdd11e135fe2b58d329afb008402e4d7b8bce23e433183791af6229a66eccdd092603142f388f910161b1c6498391072e221c1a4817311f6351c47680bf09ae043438089c9170e23ba6a3c5e711f2198c1bc88a7094a351c6af8d7b91ea15a42c68d231a6623da66ec379114e031424c88f11abe164466e88e699271b1c0ca8396892723bc68e85e711f2124c65388e10da20a0406280e7093a324a6bcc5e711f2202c35586c311ee23ec2dc8ace9aeb23142e388f28927124c4774d578f7a2b3a249cd1d05020314073849d092623843688c9399262e9e36880c50bce23e44058b8709ae23c444386c7032a355a368c0c5016e02fc5d38886892735d447b8d1d018a127407384930bce23e441588e311d223ec357835511e22d4447388f51ab61e8c3b086e50e960e1c08482e705d6060405c80c1058e09943684d759a3a031424e80e706f2229c2f388f9052e1acc4628ceb039e2d24443817d1a71347647688f1094a351c1408379114e179c47c88fb11de34741848ca711c21b1c6af83910ad216342c3859111ea0d2447b88f311ce35646b1ca1f1665347647688f111de12946a38d431abe34744704d4386f2229c2c6859111ee350c4734d1d818a23b447888ef01ce179c47c8663094a351c1408379114e0d5468e89d514460bac35181e31aaa085433081cf0d86231414b88f69a3b351c06285e711f2202c3ac87fd070e19f40be84cb1a3a221a6a3c379114e2a3447d486b8b7e21aa249c28111de0de445380c50bce23e440584930932127c47388f10b222d446ba8d5f0cc223dc47086ab1ac623ec6538d14892723c46a38651018a03946ba810b0dfe) (q (ReplayFast.packedGroup 6 0x2e6a6cac6ab1b161b0c36384af0fda24344638907122228ac32a85c71b1a0c2448784cb0d061ef46bb4d93895225da6c8c7ed0d8a00526c6c489090e033c1d04d8b8d5625dc46a87f3131e34844cb8991145635dc18487bb10062a026a4c13703aa2fa46ba81b50b2235241788d8b1b1e260c0ea8657036a119c6908991131e36344cb4d8f8cae357c3618909121a3624487891108ce363633185311aee17fc3db89dd06e20b6c6524d8b9af2357c53c4d49826e2fa46ba8499095e35241788d79956a26526a4c1cf03aa071c3558d791306119c178890b066a0c7c6a488989b130bc448a4d799306119c46a898f0b8e0b4c05b8c59132e135c6bc4d8784f208ca6c1c31d05a6032c4444be98b2235d409b8661095e2fa40978d85066a071c6c14d8585e2242a6c1cc5905a5360601b803b04312fa65f48d75026e164433084af095212640ea81cf132e260c4bb8899131e23543318467017e135c2e3831d168935e618e866316892fa62c88661095e35d4178890b17d204dc2c88661095212bc1408995038e074c0e789e3066e29846bc80dd0d1a02cc1b583070b4e08ca6bcc9e3066e2e3c1cb8165033d2fa609b8d750b2219842578281132a0bc45f4833d0d1e0e5c0a08a6097d3071c0e9834317d20b4a6bbc6550b7235ea6bacd751ae735cc43e4d759aea04dc6bc8d7710cd35ee298856b0a8135e614b81cf10c535d62c88380975b08640f9c1ad03e904de2c881f3026e0e065d68660826f07cc43a86ab1aea21f4434881b10de0a042c8821503c635dc433837f07020a5c4318ccb018a2a1416882d5110221ec43f833f016e198c60585ff10be205c40788130e961c4c3ff877f19d632940758879026e29ec26b88729aef1b1c43b4d4f8b72198c6a74d7583e635ce5a888769ad71b144d44d219a42242a6b0c9c9170d356635b89929aab195c6374d5196de19e26a7ccc90cf135265a180c49a830cfc16c41f38b220a0410d8053042a015c0f982f1122a35046a3c6c7132d07ce17885910502086c029821500ae07cc6948d411a871b1c6904d418cc212a42578d3e9a5333744884d1f8c7a18ec13e85a50c1533765a8890a83e707cc1408591042a078c694890905a20b5418480b7121612bc53c8a550d5a337448685570aaa29ec1d285ab120e119c32b8d1e9a5307cc2c882810436014c10a81e300ae34a425484af0cba34fe16882d5066a037400781f5010a09ec0cf83949a5316443308d5f14a61aac65485570aaa29ec1d285ab132a260c4bb82d105aa195c2338309016e347e5678ac308f532a633086ab14a632a44c74cc98bfe21ae3fe89dd194907ce1408591042a078c24c866103e621ac53d8d1f1a5233244868d5f131d34a669489110d86242a694c4991abe348636289929a3f126468ec91519eb357c4cb4cc98932332433086ab19ba357c654cca90ffa27745cf899099d70b141af82ec99bb244c48786550b7217fc1688ca5061234a2664c49919632ad43304ca9932a0b4432a85b906122b3a652c5310ad61582435c5910f4b12642518d5f120e219c24e8908894721dc4bb849d13050dee1ff844108862d7c1f641f386f60b5417881f2826f0a8409b867f023e21aa0f9c59109321984140821b00a6085401d805707aa21bc40d887110e6033c3f781f30116053c65282a1051a1b743d284a2994b21f4634c6c310ed0dee2c8849906f60dfc1c08661194a127443b86c30d7221f443f829718d2218c66580c4994b0bc443a4c698cd2195c24c86610d56127443b86c3110221f4669886305a221ec19f88ff10be203c3ff8c6e986f164402c821a80af164402b821a9553195c5544bf7858a0c3c57e8ad70cf92f1602f8116976f044c00f8116974f198c2ff8acf14661ff41bd8bc496bf008c1e54b4789ae2e1a59fc997132a1ab44c94adf842a027410b4ab991262eda54ec6630b7215dc60385fb0c06195433d8b3f0ffa112c2278a230e2a1a92546c7c710221f2c3d084910c921a824e3c6bf138d26e635889b891ef0bc457648e382c22b7a453c08701120dd2416c1cd05a120ae18882fc90172bf459e887a8f570cfc4fe46658cca16cc33d46d388f6193429f45e78a6631a2268cb5f1501124e2688d5087b304640b18114830f064c0c34379857208520c3c18701150b7e57e81eb0c9e158207ec9d513922d1c17340c581fa031447d40fd86f2229c18480fd1992231207ec30909260b42062c0c501fa0bc447087ab01fa20ac16f8379114e1b4c3e283d90ad2161c6aa88f5173a23ca1ecc0c501fa0bc44708a8d10560d242f388f91016198c1ec867b10061e4465480c501fa0bc467588e087b3031407e82f111c20de445385ab1962358441688e307b11b4e4158349151a031407e82f111c20de445385e711f2202c3ff86d3194a2b3c2d58cb11ac220b4471c8f70d8a18f41ca83e916e60b52415ca8d0bce23e43318379114e20ac55c8a8d0bce23e440588e3153a0f645674a8d818a03f417888e106f2229c3558a8d17ee126447888f5094a12bc47788ed11ce2e9c39a8d5a957335546528aa10d452a7606280fd05e223841bc88a701ea179c47c880b11c62b3c2d58cb11ac220b447b86c50c7a027c1f488e985aa007c02e48e3818a03f417888e106f2229c3fe880314461e4466e8d589057031407e82f111c21eae6548bf68da7) (ReplayFast.packedGroup 6 0xbb26e6c2d50aae155406c89369b7b0bc455a4d1f865629aa313c2f1122103be68f80ef0d8636143134d7d83a631ca64dc2f111112eee2b68bba98d31ffc33f4b3b819e1fca09dcadf0275189e63480ee86df0cb4091814a857715b42988b3a84fb086c318855483130b842b140ef9a3e16340298661093209f415d817106de2b5407781e3027606d40ea818910da21d443d8879079e0b842b68531193621dc25288730cb2189c5c04c9b8756357443941898b1a19846d18db91b8e372c24c88e903112e461d483af138523a6298856d075619646ad86279b6a15121b7c83105e220720b8c90505e221c2077c58d1a3e09f415d866100a603bc09d81b503aa05c443c886d10ea21ec2b68531079e158c3e287b910ee129443982ab875619642a241718932368c6dc8dc71b9605c40c4cdbd1b6d05c61e783ab0cb215b42988626827723a410b40ef8b1a347c13e82ab0cc2126402981f50416003c0038a6b05aa03bc05b8b911b4636e46e383cf1b7a326c06e8db706860ca40c4813b08ce36941b7865702e2141c248879b1392298c1d283ab0aae372a5c8c0ef0cc221b443a887b079e2e446aec4a510ed2e46433888106aa198424c8c9b01ba21cc1a18329031204ec233887f06de1abc0b885071aba1242313c56301f71f143e589c90f42298c07d8b8084fb1634330805304fa1294313844908ae2e440ea8aaf0aae00a41e346278c7a189c31d4b918b1a198413e84a50932347c0298d7d1b4636e46db8dc71722372e178890c97230eac32c83cf0ada14c45fd8d030b562e426bec86d10e621e443a887b1afa19641d583cf0ada14c42fb8bfb0b5618da6bec86d10e621e443a887b07560f3c2b685311a0509f62c6805304f9347e2c680530d8a0ae433089bb04fb09f431b863b084e118403e8d1e84fb189c31e8dcb00fa09f46be4dcb8c1610142308d1f813e2eb2313c5a50c4e182c68f807d1afb2b146be82149b9318dc31d8427014611824ddc2b91b92085410c802100ba01f44dd845f0c16169431e4dc98572347c290845f072a09ec0fa800700ba06b25bec89b01ae2df26e3c2f1121d37160ce83969b871eec3c883ab017e1b4a6e0c4950f421c6a2d1c5f90446168a6dfc46709ae02fc5a24dbd894a36126ddc3410d1936e617889089b6f0bc448344ff880a13fa6dac7a10f7d35be6b782ec9b6702fc6674d0f879e039c687855e991f1a0440187910f76323a6d8c7c30c3936be32c8a589b5719546d54dad8ffe132c33f4dab891612241d284cb0a7e1ef433f44298916122421483c89b530c544444da781960b526c1c3091b05369617889129b470bc44804da1842a2b7c1614d9d8a8a363e05b8d7f836a0b52654c5b9193e35da341cc6b092919fe341863f0cfd1e963348b4487031704567435786ae181c35140538b221e9402986ab0701014e3d2859100a621fc43b8137895e2952029c7a51102014c09b85910cc621dc2578d5f10ce0d5443d88ff101e1ffc690887903aa155465482d10b5621cc1848657159d348633185b91afd32a60ea8a7a98e70c241684c0188ce30423d2c2f100a618342c887a50d56198425484af1306242c4bb89911a422cfa3d2c7a505e2245453ccd8b132d1e9653c82f100a604dc2c887a518e630046c589770952198453d82d1071e08540f18ca89b1716446ce4d2f863a2252600c5911a5e12a46004d2f839e07540e981c7036a19846af8d8a98e71644483890f18e606d40e381d303aa1fb44868a2b06123522639c5ff14f60b4448683090ad635ca3d2ca790cc60bc4029859108e6195c3d28c731212119c48584af1b1e0b446978309182222226c7c661036a07546c74d2f921e2d6c16880c506120cfc1af8be51a5e231a639c59105e211cc3d28d9d0cc6260c2338c73113235e619a8cb1979e2a3c53587f298e730445a1831d018a332c46a4a8f81ae2a3a53cc05305e218342c88cb11af229e452984af18e529e62c88907095229e2639c5910d762b7419b8a5314c2331c168868d0952071c0e7842f18e6367e27f85ee9af316444bf8913095219846af8d7899630bc42c88cb1122626546cec4af1abd32c62c882f100a632c4239860d095e19746ce890b1322348656e833714c2331c26582d10d1a02dc4c785ab0cb234845398b869b3b242456e833714c2331c168868d004e071c0e7842f0fca17bc5e784ff881e13fa6b9c6550b7228ca6a4c6551a9134fe19482d28f2b195c05f84d70f2a11e2690c1b503aa35ec4c74c11817e135c5c94b7d8f9e032c44d4a8f83a60b62029cd7300a511761628c1086f3075454740539a42164433084af06f2242c2c88661095e014a1bcc5910cc212bc4c940578b22198425789151352014e15c8053038e0de410c8b7d07d218ec31e85a50c16021413f805686f3347c0fa845d010a09ec02bc39507220cd40cf40538572164433084af09520de402b821b00a634fa690cd730d0f1a1c6904d599ab226526cdc319150135ce1788d729727195c5c94d99807e086a6cbc42b07953656484829711a53606483829711a135d64878d6b852e23626abc90d052e235a697c5c11a5d35262dc8d571aed2fa66b589148d0f1b0c3638910826f35d41788d49026e073c0ea81d3038e2fa42c882811b0206d46ca8b9b09521a1c3f686bb0fe12e6e48386bb12fd1a1e6c680cf0d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e34517893b133d29ee0da81d5133e14c42b68a43945e1edc2a24a35931a02444c0849b08ce26942b48587133e196429883ab145e1e343db8d9d08f528be1e7879913ba12541708bba943726a45f488198b1a19821edc3cf0f6e1efc3cc8adf0eea12542fc83db089632ea1ecc3d901e5146e4ee8bba8123146c04880db05a9146e048898d134a00ac013848b095a22040e988c305e6146a3dec58514f508be11783068123024406c80911486265a048c091132d1cfe02c811903430fd40d081148d6b175c34646498cc226a42bf899e8c330ba46b68747092a1dfc63546158cd20d2c5fb451b895212b44a981d1110112ae3de8680878b2bfc083410583c20b5a064c30905a60b440e581af11be0c7418b8311135624540628bb50d1e0c1c180836d15d10246451809101920c2453588c3061226344d282d305a203540e5888111be0bcc0e8831d12a618644d540c9931a269406481cd05aa035444083c511860bcc0e889530b0a33e2064c4a5133e12ac46180c913561ae4275868b14aa121c2158591079103262528231135226340e382d501aa220407380b7134a25cc4b8885b127a04144a9849f019108c62c686c30cc103261e78655034a12942dc851b074a0ea41d78487099603242ca8cbb092a1e6c3cf87ff0efe1a045dd866903c608c4062451b8b7215b41e786550a6214fc5fd87b70f761e645468803092a1854324867a820b19544408531094a2d442c88d8b00a626a433089150ad616e4355851b02fa0e9429f87c10ec21b941c6810505023662255c99f094a26944b984ab110203542458489085228dc16a83bb01922d444d581cb035e26a432a85b911be17d462389e0895726942b78531094a263417981d112a62d444d48619135619542558cb9122a2d0446f4619894a1ae4275868f0682295456e84870656237c1f1891511f62c243fd460f86561a3a255c29d02fa195435985b9143628bc3ad84cb0f72344c24341d183d607421e1c60f0cf90df603d8055054b03cc08b40c989ba13a4009409181920f0c04889a5133e14c43e484a510ba363406782d509d610a40e789ab0b222d4446f8661135216f4355856b1b5502461e1899f0f9212944c689a510ba230c6c680cf099613ac245842913560e946bf809105de28ac16a891506660782048c65503d615bc29885450f6e1f043dd89d513ba1cc4401856115e20814638803f012212ac17482eb15762d841be86190b8e0a9435a873f103112ae06f80e7095622021e1c30914561f22064c7c901920f0c1848a2a87871f2425283c3122a1b1c33080cf078f28d416a43c3934a230c0f587c9094a21741778d8d019e132c275848b05aa26ac1df81b503b6153c4a988df0cc215d414786ab0d8608044d487290b8231a20e8c5751ae1032625285871abe245445189a512e6295433089ab0d561b0c0e8831b1352237c1e28d63052e2204064848b09120efc1e184cb09ba254c33f80110ae22024402873b0f06187c2fb82d5036a15445458246878b161c25286610d8626a46af80f501f6075407a8587078a26344d28a7b12a615c46b881e305d907462c3898d134a07442ab85550b5610ac2ee89a919962cdc16882d511f62454184833f04ae02dc0148669114634d40f183c714f634944a9888105e235f62b88d70878f26041e3846709ae30dc5a2849d1101358e2d585c10aaa074446f4cef915a2cf25fac75d07152b865e78a6b151e1f2228dc9150d5612942458487016e035406c84cb0a362204451817d063619fc40486e515c12dd617a8a1a95c3217432d83d31b1226341f680e7020e127c4a9440b8a6215b42a0436b86d60c1c0d78232824f049c0078005081e102c6c3830695bf15c41e78a8d8f322774677849493e30eac23d45898b122b8249bc5d50d19189e32689f10aad0bb656f805d042d040619d8b7481f703bc0298da31b12189c1768dc70906372c6c285710bfe36e459983cf0f8a1f2c3dc87ff0eea1e8407d8db7126e12945fa8100926f132c2758da50cc616e432a86ad0cf104061e7849f0a6215c468183dd0892040424b84950a0e190c292853f09d616e46d240fb893e19641d580fa8907161c51081d508db2abc54685570aaa120c49b42ed85da074c2368dcb0b0e326e16a8a8d8052155a236c2ed0d5603bc3138d8900a6368c2368a8d018911b62bb81d305a20b54195832901b6369464d8db70cc616e432a846d0942370c4014a8d9b1219b46e380ef0c4e0bb435582f106be23fc40787ff08da2ad4489446d9afa2cd2176c6ab01de189c6c480531b460bc46de82ed1b9611b4062835f0aee371c6dc8d6317c911b61768dcb1b123694077862700a6368c23687ed14d60c2432a85771b7234ac6e3446d9996231c32a85b90aee198c6c18a81100611b40da8ca91b8d11b616a8da7019e326c6db84a11b850bb66c48da50cc603bc31380531b46161c0ea8dcd193631cc1768ccb05aa11b40678db7094230442338db888db189c6d288c70b82326c6398663120620bc47e87ed0aaa155c6dc842b074a371c24f85f10bfe15c423683cf0b2a08c40f185650f8a1f2c3e38a8d0ffe1dd4408850d0cfe024c26c891e85db373464d8da5018a0d7c6e782d5019e0b443f682ed068d373e6db86571b8e31bc550caa117c90bb6162835f0aaa09440d98db91b8e078c0738be5142e) (ReplayFast.packedGroup 6 0x29160488981131a032424e8649118606d416882d5016e27e44d586570452039c23389a50786228c5ad88fb058a0d2c3348b3d0e8628a64e486f90a62189c4cf49f981ce03d41a183370656228c48a80fb11f605f4162834b148a041a324c2290c9226ac4d2898d01920bcc0e889530efb04dc4cb46498efa228c6c781b5045219244cf8557074a032417989a503d602444c0898d093a039c2338657078611ec48a878d15ca27544fc88fa8efb363c4d2898d01920bcc324899f036a08a42ab83a503d602444c0849d01ce119c1688343065226ac47d8657058a1df423d479593521ba65c189968c9306d40648091130206fc46f8649016e02fc63082d68c9306fc46f80911302196406482f3036a263424e80e708ce0b44542833f066626ac45189150787135c66a4229836a02444c0898d0192127423389a50ad2196c32f82d505a202dc1848649118607ac1798d7112a6162c2c289a9133e06fc46f8a85067e0ccc4d588a3122a16e4359879484071adc53441a187561a3434785ab099633f452c40c9910202444c0898d134a2c5c0d0865b078606d406488c3144216444cf867112a503261e181b50342196c58b8229012226044d2820312a603242c2858b133e26a432c8cb9053a237c5b285ab0b7236ec4d54203934a07ac1e181b5034215a458b8881045202444c0898d079e126c338899f039a077c2bf82030f9226a414e80c704020b4c393830915161ba435989aa8787068432d8569162e2204114898d0122260423389a505aa0b4405b80d10612228c32488c303d628a44cf85850afe254c4d483cf09362a2c4d5865707852a2e0f58341066e0cac46f8c3b122a23ec30cc7f5058a2bec0b98619007e33fa1e1c4d708f21e343c889dd1006158c2b2864707862d12514c9a5131a02444c08b170342196c16a80b70c92230c0f582d10ad208a432c87fb12a603242c589a919720a7446f8a85064e26ac47d85b90d662bda3fdc5310cb2119c1e7849b0756158c3b9cd4d08f519262b48a210b2216344cf8953135214c459085bd0b72237c54289aa83432c5c4408229012221741e989a50cc21aac32481a105aa0b4405b80d101a6228c3fd84331a3a01643b988c28ff70c24355898d0122260423385570aaa0e942d586851356195c26b847d158619fa3b9c981133e10cc32c803f0ee606fc46f8a85064e26ac47d84d70c291dce2b781eb1452081447d8727058a0d2c5e441a18c92220458b86610452024442e83d3134a06d40d0899f1a3a2a2c4618773018e009c4cf856f03d614c44c08659036a10cc01f82050e521ee43e481cb11be32e464b87fa8ee72c5c4408229012226044d2877305a52a2e0e98a4380b210ca3b9c3090a6219642b78a2911f60b141a5877315fa228c3a18343067e1ee44d58c9711bd28a619583271356237c2e3828f16c91dce0f586ab058a0d2c57e874313aa1ffc3b98c6f053a1fee61589aa834306d432483d511022c5c33086ab045202444c0885d07a626940ea81cd03be076c46187c911be07ac06480c706ee0a3c1698309145205cc1c687fb0eba0314395832903fe00fc0d04a2986121dcc4ea8119022600fc06f81ff05d60ba4394834b0ffe0314194832b114626ac26b8aba8ee71c9c3ac81ff071a00fc66b46e993ba27540f582010ac61cac327875d0dd20ba2324c881162e19843558229131a02444c08467134a254c1e7849b0c9206d4338899f03aa07340ef81db11861f2446f81eb0aea031c10182d3051e0c2410087270e561e643ae84950dd30e3406f8173022519c624d83cf08ce1964298856d075615143db87bf0f321dd4370849507ba11ec06f803f016e0452324c98d012226044a9849b134a0f3c23382d5016e034c49d899f0cb215b41d5847b0f1a1e4c4ee877317760f740f181eb007e085c461422991022c54114455383be348c2a9421b80a22b8c10d827103e9180633484d7168a16ac2e38b02845322044c680911302119c51488c305de2454064849b04520b541688ae5016e03441848337066623ec45189ab11be19a426b8b93168a1aac2e385c10c9108a651488c3134a15d44c680911302126c1e782ef08ce06d4101899f0cb214c41d58a42840706d448a8091130226344d2897110b624f459b81cd03be237c3e480a714be0c2419a8337063e228c4d588fb040626a45f48cb2840719a4162865709ae07ac23385c1168a1a0406187fd10121e644ee81ab0e7612542b286cd17b603ac30086ee819324544a980c9133e161467a40c992a624544c680911302119c4d286590a6215bc68e858b135203241688ae5066e0ccc47d89ab11be0b143348a2f192d03264d2856f0a6202444c0865903d622044c6846712e2216c49e81b51516009c06880c711461f2406481a50396237c14985bd1af627843db87c10c0217e439d873117b60924123820300c6019402786e90e6632dc3b182290ce20dc2545c9a50a6202444c08659131a119c1698a61063e26ac47d8d77058a19a4517c3710f6d28a6048885d07a628a44a9859100b20fd45178a7b886628d606981d305a928be02c8aa50b2207544f5855504fa30dc1688257071e09c405282c2945302444c08a350cc228a451783a5075633444cf4a298122260432c8657133e28a44d54a2f946a2634048898109360f5423389a514f60b5405b80d308f6)) (q (ReplayFast.packedGroup 6 0x85c2ab420f92d6259c0d884070812177c11988eb046a0b1435b868f12e61634336880712b616342ec844308822dac24c82d105a6083c0e980b70902255c6cb87e907e20eac4a1423591d608d4482830b0d0a18c61ff840708120d0c55c858d100e0a044ad825110e22d844af425182fa2d4a11ac441088e16344e34233810e0cac18382330d7e2b7457482d284670c04044808706e506c62038089081206c41458235046606bc11bc32b05a106c64b5840907fe08dc12885f30812022411981b1035e33cc03f8441088e345c2bf8217057e0f96669863a842f15fc10a82170c62120c1f28a2099eb1b444f28ace99e70c7c4164ce98222007c02d425184a2093c1684cd7859203841744cd5900e334e361895e846f02242048237046a06bc12882d098671ae46194a25895a04620e4c1c91449334618c8d1113ca2a02667c6570caa25e2635cc6b13521abc4884a6d94da35ea65dc1d1129d32a61968bae994324240e88900992f28345784c8f93aa0baa397c6e10e5d322e02684a10756081c39489c90f721b4a63cc80f0d4531c621884fc98df19cc59f4c6b8d661ab448a47878f0e1142634c0e70a1d318e2ff8a7898c30e8c1f74c5791720a744c94c4d8bd2175c00947ab83961eaa623cc47189a26642b9899a989b15bc2bc89a0988f22ec45f856b1179311662285790afa252a622c99b0af6253a61fc5b90a9130f6346842f0d1d30d61af82e4935b12a44d64b0f81822c3a536c5ff14d930ce279868e985718ec2138636984b17443494c0b896619825fbc5c70756196a5f4c2b9072d2f662d383009797139c3474bc98ba21a325dfc355133d1bb626b846709362e4a2edc5db0b9e31120c1c6ed03052ed63958ce8974f2f3c5358a8f0fe12e4658c8a96971b14c40f5856f0ac61f343e3874b10222e0e5638afc919715ec46543cd83d601341e689c583d601343a5873115fa0bac5778207058e070414d82891695178e32c87970f8211ec4e285448ba7178c2e98c4496c312cc1184b5b824a13224fac57313e909de1ce82768e170bc4385476987361da25a0c5db177d2a2e1778cf2948b0c6454545f58d5a2912093c00b024d17b62f684050be902be18880ae93eb0bcc4fa43db8ae20f6a48fcc15123d26ee36489ba96671b2463c42778c9a09da385c6b10e151da621e8768962f0bcc62645fd887e17f258ac2f317192c263568ba684fb160c13e465b8cae323a017c02f0cb5185617786148c4f19043134b0387322e4257bc49f1a1d1b4e32c86d295c710fc69d4ae18d5e3452554c0331a351c5621e871495171acc6694a858caa3282519c6ad146529e63568d7294b3195465448e9893e23a2522c6551a9d28a62b58db29437001c6864a09873a32ea2c4c571199d075e2c481d6927b1ab46a4492f8d5a348247dc56b16651cb6358872c90b7126c6ad47f78b162e0a3d2c655192d199e3338c8a8f2b195c62b477d85ea318a382c6bf15b906ae16581aa83a30bcc0e846658caa1992374c56d1b5d0dee1bd8a7081f703d407d46018d62302a1e9c28b17b10f0e03d87f686a70344619428b8bae2f2a114c5d5187d03266128c3c8123233c497405787a60d4c48a828b118608a40488981131a032424e80f508ce26941e1860113522fa450d858d00ae26ec4cb43c3893a2c944cf88e914f2254a145c353122a02444c0898d0192127423389a505e60f4c1e1860105a20b4c013828b11462f3c3e481cd0396267c46f865919710a2e42d8971131a02444c080c9045226940f582f307a60f0c2b9828b08ce12741a989150c0207444a986e9170e265c26584d70d8e1a3c4d546e98cb2195c4cf89ab0b0a1df2145c2f301ce1e343cb89d50f321cc417482eb16260804162815f05151806184833706660cd418f89ab11be228c47d85c109ae1e921e9c353122a03240488981016e02fc169833511450f0e064898d05e626944d481d112a6162c42e83d30dd10d4e114898d0192039c07a8091130221741e989a505e20f0c0fb81eb03a2254c1a986450cb20ba44cf87470b0a1b7c504879486a726944c680c905e20f0c0e8895303d608a40488981093a039c4b8885b127a180406083530e8e1b7c50489a90b161c12504c573053a0802382c3c30192269442e83d3131a0bc40e889530dd307dc07a86e886a70bc417482eb196e0d441a986ef0cb60a6c0c0810b141207fa300c091130203244c680e704520bc44d283c303d612744b8885b127a180417482eb06a20d4c51487050dbe196c10281ff0ad215cc2b7828f1352267c4f788de8cb7012432d4a2985e2042461a865b8086352a300c9a5131a032417883c303a2254c0488981093a039c42e83d30e861d244e487070f42298c5c3810702122c4c1d284cb02e600fc4cb8507095e14a432d83f28787230c06482f1045202444c0898d093a039c23389a50c0207544cf86590a6223a44a985911452228c05f83c30efa26aa514c2f115c20d0c19489ab11f60b141a5866913f32cf4324c74b0e31180606482f1012226044c6849d01ce119c4d282d505a202dc4fc89ab0cae0f0c4518b5b067e23ec46f82c506962aa43348b3d13521d0c2c68a288453032407a8649118608a448a80fb148908a64c680c90122260424e8649118606d416882d5016e27e44d583090452119c5728333066a23ec46f86011145) (ReplayFast.packedGroup 6 0x259c4ad895f00fe063c4b985ff041a21c4044896f0202241409b894302e20f3c2b883550c6b216c3d1879f0e961dfc59e864f0abd01fe1068871011225bc35c807f031e161c2c88963128628a4449840989e62f0a106c08912de1ae44b9807f031e110422284b3041a2a0c29289430b0e259c26584eb079e258c4ab8b310756126c233865916f1083603f8591096a0832080c101011225bc1ffc6bb137d0406044896f0d7601fc0c7860d08120ffc31a8101198e17ba31ac8a7011225bc31a86848e3b0e9c23a46858d761976192868c8c6b02244b7832b031e183403f840907fe332c16881d50bdd18c657483068c5b2c9468485ee8be3074c043420b8b5e247a044c089120a01fc0c78441088a259c4b986630d5a17fc4af86c71b16082c4a1895b10e2127c0738adf0ffa17c44ab84a51abe14942c384cb12c616e432a86788be30224482807f12e6257c6c589430d8e082c438895b12ce063c42d879f0efe23ec2418962839323ec4ef86e88113063c0e488cf052e18b4044896312ce15ac6318972839318b403f808912c619540c785b90d66332c475834b0cd219ec3fe8a2303910716000871d038907260c7805711fe259a044c07f03aa063c35983770ce6161c16a80570aaa259c331835511fe02241688817101e332c19f82570e961ffc47588931a6a355416281e312ae0b9406a8170811301fc2c3818f0c1a022420483ff0be236840e481f48c5b01fc65383191996233a03fc07f116518a614b85f38b8228ca2edc3cf0921174e06b80690295113622686248b070a741c244478502098221bc5c10cf50dae1b58302880f07ac5cf423594322f9209fc49d1801021e06982d880ff04fc03f89050d8e257a03fc967027e015c355818f107a0224043807f06ee0bbc396837318fa0c2406282d305a20c0c1808027016620044da413f831e101c044808708120ffc2238235120a04fc55c89730d620dcc4b3872d18fa0c2418b831b018a233c4b7830306021a3c3468ae9028b093c16b413f92be08d44828447088211144ad8145032221c409f8943095e14940a0814305a504fe0b9818f093e10dc09f83430d6625ba09fc04d0afa05cc14e8437061204fc6bf8b26886f0b4416981b5016e2c720a2c95b046a241422084450fb214ac25784a5096613cc4a1895710e225bc32b818f0d66132c21b833f028a0ca446782d511d617040da86690cf2354c670443785a20b4c0da80b719c21cbc5c3423583ee063c3068407011201fc20483ff12be10dc55c833519262f3c160823505a110de2c1887112b610dc0e88966886f160c43885d312ae02fc4af895b093a063c41c8437088211144a184af169e14b4292896712c605cc26586590a6227d45c345d392be256c2c18871031e110422284a50a4a015c26584eb12ce25bc0e881eb0bea250c5a789628b07082c4af4447888e0bcc438444792be082c17789048823195c1d585b908ea0f96561867887830d0c67d425582e60be20c7c96b04aa2414362895f031e21c4105c4b30415063e4b584470882063c12a89050d8a18d42c5894312ce256c2c681d1116509560c7896b0882111c12a858d078109564b5858312de111c220818f0d6e18d44b3858b128618e414088b308220f944b1844504aa07ac4af895b03a20f3c4388bbb09661f34296876102e61a3418483828b0725ac66988b30822259c0f5895f04aa25ac2238441031e18d42c5894312ce18e414083e512c6111402b865f0d5e256c29683cf02e62fc45dd441192d610442c682ef1165110e18c8a84882325ac2238441031e0f021f2c96b088e11040c7857f0783334c31a43a986560b4a1bdc1db16d10afe0f582ea85630b1461a423583960764208423389d61492105c19b0fb1063e10585ab12d6101c204818f12c6177c2ee85db119e25cc2bf896703d606c448286c512b6257c5a88c0b10e207444a141b1851e0c6417783550d5e33d4368864513b1063e10581b10b5625ac20483ff0a7a08cc2f982350c5a063a145c7b90dd1063e4b3828b0d6e233c0c7828f13c62412145c089010e0dcc45383370c520c1c5748a60831f233c0c7890505de32d412ac35512e5063e35b88cf080e021c19b839707220d2465a82f310e2297c0c7812b08120b441b588a6846b14f420483ff0be61adc0fb85ab0886022403f8441088e18ec15f89670ade07ac330895b15ba0cdc53082d10902009c67489571b2e09f45cc4233841625ac203828b0ba608cc4b385ab0caa15bc298895b03d6095411a894303a20f3c43885630f8a1ee420581b5157d08d60fb858b139608d212ac95b0a7a16ac4ab827d04aa250a13ec531079e29fc37442558882111c2c5837b0cba18ec12a82d0846b110c03f844109520fb453883c100b508ce20385d30b56095c4b983090caa246c41c8441088e198c4af86c30c7615a42c58967128614c4193833311d624141a786af159e1ff4404880314461d843dd8357170a1a8c374853f0c0a255c1d484a512b61f6438a8173042f0a6c1c4420b92d622cc10582b10b1a3352107c309072d082e10588b2841b0164538420b841e233c0d8896b0882111c2c6820d12de1adc4e38807120a082c11988eb061618c4168420d88120ffc33985f303aa083413e8483169e257a106c58d0882111c10683e4841f233c4b5820f08120ffc2f9858303aa))) (q (q (ReplayFast.packedGroup 6 0x50c08c4b5986120b4a4b9c0d507770b540ea8972841b12b402c859116b20fd41dd820c980329ac2f88a5f0fc9119602c859116b20fd4211820d88ca01f405281f3041927d614b89b38b7a34ca043ca6b14be1fac56980868d4f10fc21e86a68b030c5c1c3415d82ba22e448589b301aa27d44ca89910b0223546928c01131d160635784fd132607ac06a82ef06aa0a3c37d8cd103621d744c785ab0e560b542c081b5129215d41004c01932a195448586af05a6122419384cb0c2a23c254ac6550d5e0bbc14e85b919e927d64d980d5121622e40ae8d4b11e22a5446a89f50d561ac433089930afe353a4fac2c505de0d5461789f50eb12a561a08a9505b228ac4f149b3921622e44bb89b31322265432b86af03d6356c11c8d6d09ae1854478832705a60b4406380d3180135b644c8c5d19f5275e18d89d7194d356e4ca86570d5e0bbc1aa88d515621bec3ac875b13aa1ffc158836911e2135c4ebcd01113126ce4bb890b11720bbc0ae8673130626cc35586b1132626446b6866111aa15fc4eb898e936725dc4c1890b117205744d9898f1ab623546b68d7389fa26426b6c3411ac7080c4c944fd85de0d5427e4d5b8ce6242c177899113af06fc32c8cb90ce2264c6ac81fd129126ce1778355132207ac4eb84fd1a191a7644c8c59179e278c16c44fd8d3a26ca126c147029201ac126882109f9354e39880169a9f162c669ccd305a9150e2a186410a913536271812a9a9703541d4412b860204ac1834d498df630bc47c4d3f91ba0c3c4624d3b81a633fa69ac771012504ae0b4812a9a37034c391469d8d3a346c3258afc9a470b4c16880c701a6072c3e84d218d6e07f268ec5310c91346e2ff857311fe1a7450f82de942f19b41588a170d491a763a288110e8e1dfc0f585730d3a23fa68bc0ab1799345646c82031341344e068811293670d542ff86a7102e204c3a5877f1365343e091822f002134060688d3e973b07ac5ce4cf983d60ac2674c5b505c92a7e0e58a9e97a7070467449d983b21f8a48dc1cd03be1f8a0aec4ad02b9058e27181628e1b07ac15d415d82ba126445c890b12ee226425a89831292246c386865717a6265248dc2ef06aa1aac35886af132a264454581eb079e15d434b8cc10aca0b143e288f10f720cac3468d0d0b56246a386c4b51292260c45c82ef06aa25dc423892912ba34044ca831b09ae27a41b4870d02fe05dc3fe8809018602ec4ea876119f2276416386ce9a0325dc45c8bd397a626424f3c1bf17aa279c6804bd3896a25244c181eb0aea275c687898f17a61fea4ebc2ef06aa0cac1a088f111aa1e9c4eb82b09a1f3434396831700662352686c673132635646784d01851e0c5c1c24cff83961fb24f4c657063627a41b4403383b60b42018c03100660baa012c0250791057609788b912160d5417783c1132a1abc06882d3065205744788759058a27d64ea8afd132119de33b84748dfb20243b086fb851e34420aec30913ea3172076c54d0d19005e4ee89d506aa07ac57e8b83057e0b7c16382c902ba181c07686fb0dfa005c3664cfd8bae004400487ae99f30b9417380e9155133a61db854499ab235c1d588cc970727545118b828de7077c0e687b4802f1bcc14d801699a710a4015848a998f02dc586c659161920e62c68838997b2b2c65e413d827a0c1a41cc839043132f624b83cf128931e64c58663131622dc4c3898511a614c45424c63836a19c2626c987131230d614e89b89803072c3f94bfd843a06ca5f8c32711b9276663389c7070e27641c64a518a6215bc3d245818b0229425cccd0107b92de623780a90929148e0da81d5131e1964298856d0756148c15d477388ce0eac3b988fa8e1b1abc3864b398b0e16344c788fb1325194e47d877f0ca52c9e0e381d30fe52c761c38385012a0a140c14ad5838e074c3f64ad3838e074c3f54ac3838e074c3f24abf81a60b5254cc80f0a621be234ec6470d3a15820fdc65903f529fe29883ab19fa151253ac5370c0a1be463c4345868a080a538c4e712ad07ee1d581fa94df0e141c3829b030528a644e8a19879e223a096c12d02d2051a4fac28f070927ce06987ec93c707643f949d985362ff24e3c17702fe1b724dac031006a2e0442141338b7a2f543e087bf0ec21cec3708389049204cc23d470d8cc61bb20abc1570e1925ce16a81d3085125be19d8a5a92cf0024009896692d7065c0c5808a92cf00443f7435186a20a341c249638012004400987ce92bf0cbc346495b98ee0da227ac00b00061f8a0b1c4f512ad052e0a4814b02c602640d149578022002400987f29287004400980090fc5247e00987ae9237263c3748990920b25dc279889491d72544471ca691199233e6a3891482b7056c08543fd8b360ff2459c94d093e261a453caad040d224e44988af0ada22f2449c57b0ade253203fc07f14dd21c603f8c4c907b01fc471418780fe061a41cc07f15a9002603f8008802301fc008480780fe2ce2009c07f0025200603f8ad28fb301fc4f9472f80fe2a6226dc07f14e9022e03f808a825b051c0a684c7025911162e284da88830cc451f4029890e00a42444233890e12245438cbc841b027c052821883fb162c330418f963215120b8c1fd0215040627c84e309ea2ae2044c58d134101fe044896f088211144af86b900fe255c252823280ff) (ReplayFast.packedGroup 6 0x1a8c1b48ad90cf6134c26687630b821f5458882bf05d6079c30440fd86ee11cc0a1887705ea0d5402189950e7e04bc357865711aa32a462c82d703b21fcc091824d02e62c440b8814b0996053c07e414b8246052c05a417186ee050c23984a281fb0bd41e2810702e203f437f414f88e60ddc021814310ee0bd41aa89950e7e23540978ca918b20b5c0ec87f3024609340b984a306ee050c43b80c105ea0d542398043132a1cfc46a8ca9025e316416b81d90fe6029c1bd898f0cc61abc32b8929108e22340a7838b0eb21d6c3ae89d514461ffc3958b850d4619e458e8af10b6616e42e286090ef21f5c3ea84c10d9e32dc29a8716829f235465487f30246029c17b899506ee050c43b82f51252211c4ae828105120a6c55487ff0cf216cc113814f06e601f413c81a306f20522113c84712ba1bbc3788733044d2aa63a1817116360394377488d86ee050c43b82f506aa11cc02189950e7e32a40978c5905ae076464387f282e31d0c380817105d51bc6494884712ba1bbc554888d163632dc29a86f10e8d2ece16280c4974f2fac3804b499142369c16c8a6b06630cc44504a7186522e9a38dc1cf169100ce19380328d2b0c2418c831b16b2329c1688b39004e099e6658a6b1909099613282671ac90be618d885f0632329c5ac82f910c50de64108c708663035c3f842f999520d4a021c14314e2010c1aa8d85017e05f41988c17062e0be43588993132216345b5849906f2260c4c7846701ce1964298810719ee1bfc38087030e0e1a5428689d513921d7438d82eb08f60e0c16482c703de0edc14a888c85f30c5c0be83870eba1c0c17c829713262dac24c8bb285f30c5c0be83870eb2288c3a689d503ee0be44c98c970656342a17ccb6b09320be26a0c0e70789325e18b817d070e1d6c39c875914461d344ea81f7192e342e478866d058a0ac41ae8ac904a2180449382fd0d4a08843d6c11f03e2143c3d68724992f0ea41688b2703aa02cc4c783070b7a08741234c179a122352198c8b9017e05f419888d5062e0a3c1c1875d0e06128c5d94331817e05f41a083b306622fd63588d628767080c62b433189460be658883c4808729c444c834306aa32c445c82f5117222641a18a710286305c14780430d620cc468688f1131e0b1410689908087128c45c828f1132211c494895d0ce6010c0b9818102f22fd464b88f105f219b418587a7058a132c27384fb0eb21d6c4ab89d50e9a288c4e48595160a24ac17e86a508ee1bdc26183b30f01325e45c88991ae60cc25f6cb8117da0422021c92912ba0e2c3ac875d13aa288c3818d0b0092010c58a892b192e192c06286a30c060cc2685cb110215325e3ac8a2313aa211c494895d162a2c6c56386ef0a1a260a1e2c3c50715305e44c83430d3a23525fac0c10172040c07b8aa905d628340ff426d818202e407b82e705d6192c16386a304da223234eca910d392e5e0e981c700292d360658b4c96af1c0c5fa4b4d81ae005259cc883114a32a406580d70f692c760f381ff01f20baa58dccb716292b4631f8b4c959b2b340854a71828621da50dc1c703a61fba4ebc34305a60d0c53583528f1717a45eb46eb8dd61e2a472c0e10dad1cfe357889917de1cf626b89e8866319cc6ac833085471cf4151462f8bd21a420a1c143132d156e0688d408a47034c232c1df05b10b761df848a841b325c57e414382ba083406a84ad1ab612241d181428437171c570420d841a2654331890b0d5e0d540ae89770cae356c4c1846705ba1ff4404880313aa288c3b08791170a1a8c284850d0a4626441d188ff06ae264c2c68661146a11942ad889909ae086c24d894900b20fd439f84330c5e239210dc97708ce11d410d83a516ad156e0688d0105aa23c40ea82c514e11196302846713ae195c33186af06aa211c494895d0da20e1c232809509ae1bbc51d855b0766030c23e455b996e2b42291c66312ee0b743fe8657093212d42ad821b13210b766ad89d70cae1abc1b48acf09ae16ac62e85c11b36264c4c7858d1635086e4a483cf12ee119c3cc89dd17022ce416e82e10312148c4c7893b000e086a2adcd5b1436156c4c84a1b93ae195c33186af06aa211c4ae80f50eb21ff4368838706d22b3c26b889918ba340458e823d11e2305c1628b971591156e25a8949079e126423389d70cae198c3578355108e24a44ae89d50f32288c5c086a306ae03ac074846509ae1bb44f480c302fe2b44163888c88cb0d54423895d01ea226462e8d01163a23c43ad82c50562156c37c420d82ba11942568b6b074608344b949f58bfe27745118d0a88cb242c1aa815d1a962dac1d189930d62264423289490ae235b46ad8a1b11e20d044c7866d13ea23526a5c90b02ba126425a89831ada23c46ad830906860d0444c88d51436263c4a4897708ce19b416286591a9626440c4c3cf0ada14c437c8dc10f8a062250dc58703aa286c10d87f31aff031c16a4d4b858a19b44bb846712920d54423892912ba352c4c78659075626441e7856d0a621fa437c80939b82030c3a1876f01d6024c5684d4b8ce6120c6ac8d4b1321356e5358d5a9adb347c1958d5b8be2353e52f87f294e3263c298837086630cc43478bc9187a29c26a5c2971371086e2c3821a979319cc4c98d591791050e0a183ba985f0b4c1dd848902872a9402c85910e7e)) (q (ReplayFast.packedGroup 6 0x2d6454e8d75067e0b4a378c47307aa2aa4378873e955307542c38c9b15511cfe24d804316c212cc4cd83ab0ce206d439f89a7046e223616a80c5016e19b416287e88e7f266c1d5849b08ce198c3998b1d0e7e317c67d46f1879e0f5402184b308e615c42ff89f50fba28d4554837f111a19b40628b23133a0cac52f86f0964715c433887d7036a055c168437f8cc60dfa58ecd9b0b8e295e40187bb0dd10a2e3eb85bd05161f7a1bfc8ff101e1ffc32b837f097e0e0428747d587aa2d842398c011312261c2b88a351552261452b86590fba1f54511832b17ca0312554c1d50b0e24ea52bc9890bfe261432c87d70faa280668488d285c30b6c1aa804310f603bc029887d10da15c443a846709360f3c170863f0cc619b443f88650d720cac24181a110f10b6e1aa893f008623945008ad914ae0b6c23387fa94af2d4441e863f0cc619b442480c515061ae41e0823706560ea42b48585036a297c346868f01a6239c2d584df14da04ac14e81af0f690b6e02188e50966280456c8b51107a23fc40787ff05b6161452a88490cae12fc1c08a57155233ea16dc8e5107a23fc409877f101e17fc47386590a62329416d86f895b30bbc4574a0191ca28043fd4aa9867e0bbc4524a5785de220a500c04308ce126c500863f0cc619b442480c515061ae411b832b0ad20684346854d11cd280624d80430966223441e8d2d11ce0eac33881b505aa02dc4f6c28505b61fa2473c2ef117522362b8888c91cb0bbc45e488d89360f3c170c8ff189e20543d082e11701212617788c0907b0bbc45f47fb85de22da3ebc29717411f564c5898506fe262223dc4d30e290e263e087bf0ec21b841c4847b026b04d423a4779816e0344379889c8e67195c399473f8cae266c44f83ab0e67135c63b84be8e3b195c1d585b9193e30fa379c31b0dd91bc63e78d1f11e519de473832b14be29ac3d745db838e1fc22e9c31702fe0a541c444c19296223c6cd84c11199167e2c78a568b03171438a421782fe085a1bfc56b0b720dfa287c89b11ae13060e7855a87030c641c044bf8cae0c6c500437f8cc62c241bf8d32876707340ef801486f3119c24d85da86e7022c13f863a868b19dc37442ff88ce1c5424d871c850b15b43fd426f8bfe15ac53c426d8b82097e2ff8a32847f126c1e78b8119da159211ec1bf0b7a29b20d1c88303a61f420b8c1d50de5055e1958bf081fb03f40e781c703a61eca07ec8a503b2072c3da404388e60ddc0a1887701fa22e40d1817106aa08f44ca8043065606d4478866d02ae1ac44c98991058a33644c1898f167a119c32c8d1c82af068c1bb8473047a265419588f10cda050c43b834317de2264021817106aa055c46a83091252257411387590eb627543a68a230e221a9405f866d058a0d744158b3d1592047c2878223047e1ea409c84d50ec508f61bb81a3028621dc0b883550e7e0ca4478812f0cc61abc32b830912522574162823d0eb21d6c4ea874d0ffe2b041ae82fd0cfa19ec07084bf09a6048211ec3770346050c43b817106aa1cfc19488f1058a198c357865702ae2354184884712ba34441c38c1d050a0a5437b87b1047a1d0c4078ac1167a2e1413680ff0a1e13042668b92847b198c3a787ff159208f433d4157864e055c1a788f083470ddc23981a3132a010c126c1b505a1089e44c8bef0b01068e1aa80fd11720ddc0a1887702e232c439f417185e221da07ec377028621dc17a835501fa055c46a828f0612068c4ca832b068603140b8889883470ddc0a1887705ea0d5407e815711aa0a3c357873f1a220ca43ac80c513aa068a0dbc1810ddd068e67c899082af0d0419f873f132903f607e8157037e263c0d186af0d6234344ca41a381fa055c0df898f036e06f40d189951ae634320d1c28f06aa0ddc0a1887705ea24a4423895d0cae0c646888cf50eb21d6c2db85cb13aa288c3ff8b8506d2264425d82bf11ca1e020abc8d502ae26545fa8157132a03f40da823702ae265446a8377028621dc06281a3068a35cc4c941a383ee22641d9830d02e309444c1415791aa0ddc07e81b506aa050c43b82f5108e21244ae86570d5e198c39f812f1906055c62c87f316d201a4062830f029e0da433d84cb0b56174c0a6825f04c209bc41e415786ee050c43b82f506aa1cfc09786630d5e195c46a80fd036a24a4423895d1952031418782c5029e05c207ec37708e60d540a1887705ea24a44ae8043132a195c35786630e7e04bc07e80c5061e068c6a487590eb627543a687ff06d219ec26984cd058a055a0d1c37708e6010c4ca80fd018a0c3c0a1887705ea0d5439f812f0cc61abc32b8929108e257446a822718b20b140a783690cf6134c26681a3061e1abc17a8929108e257460e8c670efa28ec2d98b23131d053e17a87fd029e27540f282b0844f23541bb84730086265407e80c5061e050c43b82f506aa1cfc09786630d5e195c494884712ba06940e582c5029e05c61b4867b09a613340b881a38eb227543a6815782ae2b020b8c30f0d5e0bd40fb8929108e25741c28c1d18ce1df462b8a3b0b6627b44c7414f858a0c3c33186af05ea1ff440489d50e9a288c3b08ac1160a0d7456482fd170a1a8c3be80ab0b3e130c17f40fd86ee050c43b82f506aa11cc02189950cc61abc32b892912ba03f437d83190eb21d6c4ea8a230ffe) (q (ReplayFast.packedGroup 6 0xf3c25f82e10de61ff41d683a7017627745aa8562802f04840218b51008605541848319061e0c6c06280671126005c67d8598802f1abc32b808910f6206c434886f10da218c42f853103d60eac654835305ae06d42a287b70f82277439882bb002d055609083550d5e195c02186c30112055425986610ad20f44062818300420dfc44d899909ae18521bfc6630d5e02242b38610804312cc0c880d106fe344c67d82d5067e00840f0805f001e01ec0794611913a207c448888b0e6d159e32b84d70c2a18444a641838d5e31e40c1833f19f50f4602186c302aa12cc330856707a218ac4c2456780861b0c0aa8d01096619842b486af0112060c315889d0ace207c44887379452123c4738b8c8c57198c35780890086135c25f89e90ffa20240b98a230ec22e141c286fb0a0e0a04296862b0e6e0c9c52f82d3153e02dc06986ed0f5d1cde66a82e11199060e33186af130e256444b8843124a12fc3fe8d531011055633186af011221ec40d886910de21e443688750ade123c1d583cf070a0e1c63382e1171a0a6c0aa81828def12cc696461187560b82304c17918950cc645080cb066117f614e8089070a1d74395857918921dc43ac89d5094201341d583e10c22113c3a08b1486c715e432c875b0f721d644ea83ab089e14fc3278b1481570b14336829d01120e143ac875b0ebe27543a68a230f721e0c2d682b1160a2b0417d82fd0d461a940f28363098602ac2fe85bb0b7a1cda2feca970c4a0704227844b0bf9167618c830f0636236c062889f01ff0ca465480fe85130d543318657011219ec5708cf50ffa200c0bc81810512275451187bb0dee1bbc58d86a30fb60edc0e086090b3a151a3b5c2fb034e07c239fc8a516722da2033c89b11ae32a45be8b6903b2019c3e7472f87320e7c29f46fd97223382150c6630ffa202451187610d462e141c283870c06055415081828b33348c44245679a02222a1e8cd0111350d46026820685bf198c3ca83550cae2bb41a883870cfa34f41508179148103fe5a68b6903b20054033c00b00cd03de0f583550cc6195c04486fd18ce0e1c3be81790dee1dac3d880f701fe1ff4567867d09a628ec2cb85990d46205c409874b0efe0afc16f856701ce15d41e840ff93aa2e0c63482be81ef195c26684690cfa1ff44ea82bf01fe03dc5c946fd8cc6195c3ac875b13aa288c5c187ff057e1a8c33e80e701ca181426984cd147113d6024804d0f09052660a8a2d1851048e65484f518ea2da40ec87e300cf048c1fe836f0292019c39743fd89c213c468741218da6048446089a709fa268a090c6d30cae198c09088bf117a0d5447f880f0ffe0e0425f888302a3229419f8bcf01fa0b42090c6d30cae022439f8969126a26841aa81eb0dfa1cf444f81210a7a053c06282b10c2a0b143a189d509a613343a787ff0eb21bec653866305f60ff4567414f86520b441698bcf105a1f52090c08906aa268437e873d113e07ac49a896910a6198c32b899b0f0214c446d8c5f13ca03141588615058a053c3a189d509a613343a782cd0eb2329c3318acf02a204824f2cbcf19520b443ea82d28dfb07ac1aa896910a6198c32b808910fa1bf40628a17056218544ea84d70eb2329c47346fd9a02223444f88db0dfa12fa473cc67070e0554537488d864e1bc616982d114be034c378448f86aa1d643ae89d513ba2e0c39582bf17ba123c00b473f8cc6195c044829d09fa223443d873f11ce266449f88d90632271e2e08cf4927f22740ed833f05b220b463a48e7913a0d5414e8cd1152a23646538b59195231d2446c29d0cc6195c4248a9515da33d44cc875b0b821ffc46c84bf03b6156c44e48498636329c680889c8ff706040258b668e7b05f439e47d5804e00523c0cc471336110e29884428ef32c2c57f8b748c530c64314473f86362dd44f284be8de3072c00a401d80c6070c022801d17f108d6358834f061a08d236bc6d70c0a14243c0408985e20222369c6af0d62269a33bcd3705d90b6e32b85b9075619ec40187910f761b4a120c3ab0a621d3c3dc824105f5022616d86b10cee1aac02184b30cc215a435886af08e60ddc3788b61154a09c40448989134e253c4cd84670756126c33886590e3b06840da832b11191bc602186ab096619842b486b10d5e2394424883d0ff62d44696846715b2239c1d5849b0ce219640d081b506560b5406280b70cda27b233bc93f01de21f22e9c66d180e1d643af874d14461e0c41586a50c4a047c0ac844f08962b8a0e2c5770b720eac25f84d70636200c38e87910f7614fc326853508fa030c05d81c50d9e271c522437f8322034408c42418dd209042a242e188ce126c39942db85c20b6c1aa804316c212cc23983770ba609c4161894d06fe253a161c59100b20e8c53d427196c212cc0ea8587155230dc2aa83a300b227ac1388b2507ea095c22d82c286ff174c021837f08bb12cc51a84730746191c23386f112a21b9c4a586770a6219b422e8be48de316445214647928e262c2c88a828ba7010c5b0847306ee0f543ea846709362aa4378884f126226844cc85770cb20eac39f89a30782342444e88d91aea16f418b83890a7e15246368647036a301c16a8603016e2c343c687970f26288c3b087830d4a174c312844b0e291cfe1d5893112ca213c24d846706ee198c3998779113a) (ReplayFast.packedGroup 6 0x1ae409a80e106120794062830d06ff30cc44741e586120994347868d187a223c26f8317119a21c467e40e1929e0a74358894b106a245c62280ab0086005c35c808906aa23dc3ac875b0eba1d7c4ea874d14461c44395878318920dfc062866d058a0d741588ac10d4a2cf417e81e501c2130c5e3437f853a20d448b894106560994347868d111e132c2d5817d017e189409c808d08322c6c3c34135988a02ac02180170d7204d44cd837f06120e74062830d1866226a1cec30904ca1a3c3468c3d1136137c18b89630bae235a1bfc6b100861de4078889a826b010c00b86b9075604d4184839d06fe03141868c33113d0e761848043002e1ae404486b1073903b61848933082e1a3c076868c882f13bc2f48692873b1284026829d19020eac32c868f0d1a132c2d586fd136206d40e081b9089e0b5c05b8c8b08ee079c3cb87930dca2734084872f169504d61d580430d72022409a837f018a0e0c078889e87070d540be80bf16161bfc380870313aa27243dc875d05622ee40fc838286ff128419582650d1e227c26580bf174e2c2a1b1cb0b15fe301209ac3ab06aa013425080890d620a741c28c810eb61d74587877107c20f741cd85fd06c503c61a18c32815702ac02180170d7211cc1bf83d1002e010c25986b90c1a0224078894d13320d544c38021113a04d446c83411a2904d624d8467075615ec32c828f062e06fc1ce85ab0a921f043df87610dc20e0c09a8b0c873b1a2c34684cb065611d4062878d0f2e0b144ea87610e620b9c1c18d19041103c602186b90ce602241aa80f112960b34475834111990b3614781bf196a08342d582c50d1a0cac06240f183d6010c0448575073a19641d582cd05fe0c2455e80f0873b15d425986b9130a126c1e783fd06560d04062839d11ad0ff6346868f187a174426f8962873b0a3c0f58618859b15d40f5835500861ae40448659075614c417f80f10bc2257c062866d058a0ac43a187470e9e1ee437c82cd0efe0bec374854517a60e745ee8b9d04d6166c0dc8035179903c625980f111a50dfe0558043002e1ae4239837f07a315fc2ec85530aa90dfe021801701560d14431886d011221e432c857b07560bfc43d436f86561a343478c3d0ba2137c4b3434586822af217fc531051e06fc0c78af081db175c26f8ab88157010c00b80ab024a0a5407682e1929e1cb44a642958d720c246198a5b05131a343478c3d0baa137c55c8317012103b602184b30d7202241aa82890d6226842ba866101da2624062849b079e0b14545869719810a261aa804309661ae4044828910a624d44d0857503d619840768989078203141e7889f0cda0b141588a1719821d0c3a389d50c0a181c3a789c90efe1d6417e8563070e085c320813105fd0a261aa804309661ae4044829d09fa2bb4427896512621d644c389d50e9a288c33083c1113a03b4062866d058a0ac456082fd0d4a079407484c305122f8c46c42898eb2288c33686a30bf61d6c2be85d30daa170c4e140ed846e0cac076412590fa048443d40ab8086005c09280aa84cb13cc55341258b262a0a090c6b109f902ae6228043011221f440d886910de21b443c86b106aa048443280ab06120c34619885e82431ae4195868d0d1e30f461984df10be259c4f385d710c5005e0218121002e262c092887f118202ec4a8818383a2268a092c0171182010c09084b313161bdc5a8899d134625440f580f18ce2363c14240b5880a2d02033c95908ce019a035c75911cd019e21d843f087a282a00bc6630d5e0484021801700ce02ec1328319061e0c6c062888303061cfc59c806b0a2603f409280f10169099602186af0cc6019c43088ab104622bc45b80951179060e441806b09c22d6a07bc0e706aa198c3578cd11b36099414a87fd0dba27543908b3d05d60b1c0f8409586aa198c35786570112216c3d1879b0f3a1d843ff8811070a0e1c5678369170a1a8c1ab80950b2e11ea035c883114a0cfc39f8b3900d603f2033c6f716a222ec45788b700420eac1708882802f005c07a80430242019c05dc3a30fed019e00b812100ce010c2bf80bb06120c64187831b018a048c07b81d113de233207bc9ef11a502ee2bf86af0cae022405d849d06aa03dc4278931129a039c4f788d9051e1bec67a87fb0eb2172c2db89d50f320bac4d781e70e2903de35781d101ed019e00b81210c1a0d54033415597322f72035c3fd06de01ac687406780ce26644a581d11309019e04486af0e7a198c32b804308e6224c0aa830906320c3c06281230a62019c4a08917106a251c0f580e708ce127417587430e8e1d243a58b0f0df21dfc3d085e3058e0b245ce8cbd07621b5a033c3090942013403381828247227409188d883070eac02684a10cae261c4ac8843124a14c44e287770f82178c1f086e917a61514234846b082e359a0aac6af02aa253407bc941122e20d407b41558176127423386630d5e195c044804d0756199c0e8884f12ca24c40738289192a17142d980b901821dec2f386cf03ca0b1c0dc82050e621c6205dc6af130e2564421892501ed019e1d5865708ce0f3c1ee876f13921ee41a240178242005c02183a306aa1bdc05d87f700cd02ee2bf831913de218a033c6630d5e022443d881b10de21b443a81eb0aea0f3c24d8a8b0a12019c473875913aa277423f856280cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c044804f0206269c4cd81c5018a329c1a7873d020a227c62f825594d62d3416941c59336005c0fb8ccb11b61a54082ca810ffa27543cc8a231342198c0448989093a039c1aa82eb170215743514103809e005c3698089020a0314081899d194e26644b0892d109618040bfc817101e1d843ff82de8207005c36980890cb205dc4d18659018a0d3c33680170112329c09f87fd1012200c4ea8a230ec21dc43518385070e184c30b82811ad6073c081894d0b2208540f182b0820712841d582db02060f820bbc0c50cda17fc300856b102e203c40987610ffe1e0c60287d7027e237445081cf067e2d2209fc5b9194e19ea082c6d303ee0ddc6658105133a235c6ab86570d2a271a082cccb0da607dc1bb8659020a268c6ba85b90d2a33d2082c659199607dc2ff856b020a04fc46e898b11420a5c24e817d017e0d546a0413f8ad617fc32c83770cc61a5413786291b2a04fc4424105825e29c41948629151e099a027c0170da607dc044804308e6013c062866d069e04144d3885312d2266c43e8ca709660b0c4a789a1163a236c0e7855b113e355426b87fd101227a4511876102fe05dc1ab82a3070904160828999020a0d3c336801703ee022402184730cb221ec25982c3129a268c4b2884f126221242dc820d159e0a340e282a0820b19b400b804308e6180440787ff0512196412a8105095e0b0a144c99d10f2195c1c08d550a1d0956300880f0ffe19b400b8659020a09544a88d55098109563368601101e1ee41a781490dd216e44c5410590fe0be4384404f88e6332c02784af058621fc43e887910c621ec17c8254809f332c369804f1a0204144d3894f1336268458e88da820b07dc1bb8105113a268c4cc8d750636195c2dc820c820b04144a8894b119a1a5412ac29704dd041608288a111362c74442420d99ea268a082c5ff0ae204144ce88d70cae18a2082c5ff0156237433184bf0b72295a055c5710515013e369887f10da21e44318b1d10f5005e0218473002e02ac02786f701760d8a027c0ab009e005c04481050085069e3a58b3c820b1ae40d380c5117e0a5408288bc834f0cac347868d187a137c2ea8c0c820b26e414b88a50682296a055c0ab01ea013c45d8043002e1ae42398105017604d445780c509420eac33680f1110602fc45e82c50fd222da082c04f0086005c35c8105018a069c184830d1866220a0d3c043002e1ae40278105018a0d3c33688bf0d6202ac0448473058a083458f875913aa1d34511835d05622cf456482fd0c02249c35281a70f59083635880f50ce6220c38584f304a9052647f8a1f11f50416132810506561a343478c3d09be0382055c04f0086005c43088bb015622f45a888af11260eac35c84b30cb222dc233849b028b1c7433840ab809e010c00b8861117622fc05580c5009e0b143368659116e22f42338a990c010416197895f082e175c34784df181902ae35c8265065608dc52f868f0d1a30f407e84df0209013e02180170d720224055804f01ea02ec0a2858515260524184828882931ae40a4832b0686031417f8c4d070605f41478b5282931a3c3468c3d09be175411480130022002439687e2828b005c02186b90156013c07a80bb188e11cc0a280c505ae0d3c3368089041a19640a4837f134214c41628afd0e861be4233898886ff0d3c33686b1053a30d41c2884f12621d643ae875f058a27543a6872b0f062f4456482fd05622b0462485ad034e345a0a4c0430d72022432c814913420b8420482fe85c305f43fa4149837e0a3c1a7866d0d6230d42de87a70292213c60387590eb61d743af86030e9a288c39c87b90e561e0c352824917e6082431284190c9e13d40ac82fc828b1ae4132832b0d1e1a3461e84df01c2175c0088009025603740a2404f802e010c35c80ab169e010c0558b51002e010c055808905c2031435c82d7018a0f5423f837f1866013c23d447f93361cb44cc447b870611ec61a887d05a22a4452f81d9002911ee43d82d11522297c4ec437f818a0d0c1bf83410707236c61a88d886ff0314106804f809e0bfa106c99b186a2662027c28f069e06fc02782c5041a2682027c1bf051e0d3c35885790b7a1e9c3ad875d0ebe1ce4395878317b60924104862500c6106402786eb08a10b8635c826506561a3c3468c3d09be03842eb80110256093c11b4105847203862f785a7060e04ac002800f01660412055c0ab0086005c04480e103cb11cc14a836303ca0b821b1c6b907a10a261448c33126502462f2809085130c24132828883cb1ae41b1837f018a296c0f28c3305fd0dfe132868d0d1e30f42ea84df04522ae4358877886c70d0c1958341018a079417fc89f186a22720f2c34f02fa2c2c1b187030d621d7466d88da81c302ac07a8043002e1ae423980e103ca04d406282ff06120c2c47142ff88e61ae407a8135018a0e0c1bf86b911c603d409a82ff01890e760088009123d0e0e1a18341111e233417fc28f04a2251a0f2c043002e022407a86b908e604d406281e505af0c341848c3301d9079623986b901ea04d4062834f05ae07941fe42d78cb20eac1c182ff18660b5c55e888485af15ec16b42ff8af60d0c61382d785fe22720f2c3430682226c46b817d16160a3c58041358656099455e868f0d1a30f426f85d10022002400981e101ba0b5a070c043002e) (ReplayFast.packedGroup 6 0x21ec17c887f16d612fc43e88650d6219b443b80ab026e21e4436814910e90be66ae812510c20d5417c887d046221da17cc2f90cc61abc430887b020621e40ea858705aa1ef443a867710da078c1e78571189d12fe11b83a9019e286a092c87b097e21fc1778355024a1adc6ae86610afe21e4166886309830d0410144bf85f221dc43d84a50cc61abc177835510de21a440d81eb024a1b0c5a88d2d0cc221b443c88750ad20f3c15d8b8d0caa123c3e28507070e1ffc0b9867d099614a2081c6550d5e040a23fc6b1136511ee06d80cf0fdd110e2b7844288bb223446d442d83a6176a035c2c503d62bf416f89d500d50f8630489d50e9a1c841f0440993aa288c2da8b3c87fb22f45358c7487c30b14336876b05610f0651189d50c06079c67441a185e60f0205ec56d0341007605e801c871319541c4423d852608f21e6c66b14e90dfe32c837e86df15b41b742a38b620a8a1e0c57b0799068632c81a0803b0ebc00e43898ae234aa1c1c56b14d908f62b7823c87030d544cb437f89361dca1b7c65914fd0cb63578cf485ff19545794035806a1da2176c6af0e790b0e25a82c285bf0d7c50b42db873e179a16bc6af19a109f62b6827c854719bc2d142a186821a72145c65917a50a262b78b9c84a30c341284267865a343a132c6af1b3509063628be882c713ac0b141d7866e29aa0e2c33519f505fe3638c0a804b10b4012414591fe14c4666409386320a5c57a83808113048c47a404f83b61cfa021c30f1869005e0218017009e03dc00b804f008602ac0a28093002e013c04483550da60ddc4d189a10cae1cf40ea893f18e623646ba85c1041905162398043002e013c049837704e221ea049c017009e010c04980f78d862d442414093802e013c021809301571ae409b84828127010c00b804f011202ac04983550da6005c02785870112075407b89a70cae1cf463980e7113e15540a785ab018a2b3c099cad7158103de00b804f03aa161c04482d50aae02dc1d280f711fe18fc3258cef14c503de40b880f0e96272459e864514c502ae1aa86d30b0e11cc1bb81d504e221fc43e86570cc60be447f8555101e16ac69840958b0e07540eb82ec81271b4c4c588431312256449281d50cc60d54639817f11fd013e00b8089008611cc02786b901262664055899b16c221e44c283a301ce02544a5885b0f461d2c56080c506560ff2055c5ff0126010c0278017011204dc4c2894b079e15c40558879177e18d2055c137129615c44c283cf0d620ddc5df89f51a120f043ac88d71aae226c18b8aec812b163435c82668127010c02780170112024c055809516c22dac24c898710f603c4073889d02fa02fc3c78b0c815704dc4a640958086022400b80950942196402180170112259442789311342261c358846706aa039c05580c50cda0b14560814517121d0c3a489d50e8a14d428689c90e0e1d644088b0d124e2db40db8acd0ddd02ae35c898708ce0eac32c837704ca332c11b889d1aea23640da83170265025632c8377026e21ec4d08987129a1ac423383ab09360d5468483c111b235d444e831715da0e243ad81c517a9024e32c8043009e005c0448093012a03dc12080aa84cf12bc22c859f07da2a1c5af4241893a1ae45b584af01e2039c447817d017e041c37f870113aa27245608b87018a132c30740f7812a15b425080430d7214c432c808901ee119c0d0832b018a0d543368145858a27e207bc043002e03c468483ab0ada128435c85310cb202244ac892511a60d5407b80c50cda0b1418582410e861c0417382e503da07bc44b817d017e0074086804b169503de19582370d1a1a3c61e8ac30ba2137c0084095802e02240218095015603dc3588137129d03de09b894f06aa17fc2b581450c9619b459e80c50e8e332c07b414586aa1a8c4098d0901ef1e0c3eb88cc815704dc4a34095802e022405589890d620252055c0e710b623a43d181b50e9608dc56080c4812b26242ff80ab1401024e29886590086013c35c8017011204dc04a8b610462206c434886f10ea21b424c836f068a0d544eb84670ada0eac1e780c510c6217c499866d058a090404987e8812b010c00b804f026e196435c80950d6221f44a78989096619c42b683ab0936119c38e40958086005c02781370ce6025407b8355028903de23380430cb21ae42b6849b01ee0c240d041378b2204da0a2c86d08ba253a07bc4670086196435c856d0756126c1e780f710fa12cc0a240f786aa0eac2b68531011217fc4fa8d030eb21edc576861b0dd102563398875131230042ff83410c8e02ac469404f8086005c0278b6101ee21e4496884b133a07dc5a88999130a252c34a809481ef010c00b804f01ee2d8443f898b093a2d444d1895110b623a43cd81c5836a272466382d481ef013c13381c50cc61abc32c8017008607dc0448b51130e259442788b30d2a119c608889d01ee1c6c46c40f78b8e03dc0bc8ae084cf013c29881c50cc61abc32c80170b1a010c5b0808916a20d5439e8267111e251c23389f9058a03141948a6b151e2f3c3d742678d5e15b458e826711d235c40da81e30275099e469871b112d071600b80430cc61abc5b08b51046221ec43a886d0932119c1d58b1d0e66218c38d885e836f05e40db410589362c32081c5ff0b72198c56787fd14460d54351404f8da6)) (q (ReplayFast.packedGroup 6 0x1abc14786d10eb2288c35389d500621d74395875b0ffe07ac57e82bf0c0a06c41648abb01ce107c25d8947124a1dec2ba8b16841b0bc433186af041a22fc45e85ff06aa1a8c40b87610da20e1c14b817d009f013c452420d85e208344a789a10aea07ac6b88988812705f4049420d85e20a741068121129a2364026857d03b60dec36880db019e1d743f1872b045a229a106c29d05e21abc2e08121129a2594498820d0afa0d5436886450eb21d743af89d50e561e0c5838625089e2c52132c26502750a6e17a88b884cb0094010834501ee0ddc07d80f5002e25144be809503c625ec6be89748437005c45a41a78e5a25ea049c759070d01160228488804b00944a8899d012600841bb898b043623046d28355132a129411886d3134e268c1e78b3102921f3432581a684370094010818392a2060c4c541c196ae042a0dbc04d0af60bd45ef81e7070a34e43fd87590eba06dc4ea872b18922c6a0c0ca2b01b61fc2012c0250042024c0c088bb131e252c4c2849f0cc61abc1bb84a50462266c4cc83cf177e372c07388ff102e20543a587a1034335a459e4181929600844c2813383a22662012c0250d2a009418780c5012604cc010414d80523632099c31b01ea04cc035c899061227f406c8377156232a40ec806b0fe504ce18d83190612129402580cd03a2048a066c767111d012e3b38896808b121c01480cd074100960128093004201144c888bd06ee03ec2528655046226842dc8ae102fa1d9c44e4045804201144a4810300420a3445c8377004203ec025814d17de32c44c1832918ba039c062813304c905361bb80fb029905e61948b2a829b22640bb8c5d1961012e1bb80fb0d5e05f44c9858d13060d540bb80e71a72235401f8a88808b040c2528045115e08c44a74045894a040c022817d094a012c118814c809712943b38882808b040c1bb81a101f608c4298856d06b219543578181131224d442980450096127c07383cf06aa2b846b883870b8a16cc0f681ef02f10686298856d06b219543578823115622dc24f80e7079e0bc41aa8ae11ae234e41c385c50b6607b40f78045009605e63ac87990a15014606d80cf00290096028894d00a200840128092829b1d9c44f4025932205e402684a505ea1abc4598987113a0364276835501ce123417c8d39004a23640b9833f029905e6026893102f106064c4835501ce127c69c41799166213c4b2898701ce086a028c02105ea195433186af0126014448b8835128e0d5407382bf0e8627543a287ff0eb2204433d866502ab1df4633858117090146010804d0d5e198c2b7853103ee19541ac81550382074463c8843112e01440d080d9067e1eac0da880919062da433d87e5018a16ac034844715f501460aa85310ade0d6402682f50caa198c357884306aa2bbc0d0829b0e4e1f04404881702f206045c1840b0cca19f41ab805082ab01342b7839b0732249424f815486b310fc21e8af712b107060e88359037207040be82f50caa1abc4218355034207ac5708387101217142d98759092627543bd82e505921b3a1acc17d009a0bd4357829b86aa2bbc4e88386843705f417a86550cc61abc69c8b6702160a6c38087ff043619ea146c49f1305086e33284930b8a0d620bbc6550632086a09dc01712ed024e010848f0126005c2c680f501de07dc4a2897f12f21abc4bd89750a6215b46b8869503c604ec0da81cf11a204fe32a85c709a1024e24786d303ee00841bb8017107e25544bf897912fa198c32a85b91b6e0d5404988d1039e332c63980c502ee04fc1968ae10ffa0a341f0448f80420d1600b8945068a22d222ec1d112e90d164ba81d112f5099e2ff85710abd07fe27586b9188505762ff866313ba1f1c3ee88110c3e188c60485af0b7e113c38a414b8d7213ac09b8232824b14c43248afc80d7052c27b84e504cd01462e284bb147500860928377004201ac028814301aa28dc0ae88c080a30ddc0a1837703fe014445f815d895a03541d18c2e80a303545ac86630d5e12b40288355155e22f466180d51a4a122445284cb0b8219fa028c35502ba12b406a848900a2046428f8aa512e5014602c80510851057645e81ff01aa2d6433186af095a040c47f88bb101e1ffc24484cb0cfe141446b81cf05a901ae092802106ee07dc035815d01aa07fc51b89a704e304844d1406b83ee04941bb815d024a008406a8b590d5e07dc25681ff00d609c447289a106aa0b54692829d03be073446c83850fc617043ad8dad140509c60ff827113410be614782d684e303545ac8217952a26620ffc4ad01aa04c637b8b5119a501ae092802101aa2d640fb84ad06aa01ac396883d0262349446d413183d61abc1478d110eb21d744ea872b05aa0afc0da80df171607fa035c6630d5e07dc0928c470e5a25a449a88530f0220f44cd845d091e07ac32a80c5070e0ac430a82c500d61d0c098874f05f9008600b812506ee0d540a18021116a021c5b08271061225f44bc897b0ad6040c4bf832b068203144688d810cda11fa010c37702860d54177802112fe1ae44bd812112fa1bdc4bc82cd068a2342010c97b0cc61abc17781f706ee050c1aa892112aa20fc090897d0dee2d444bc8ccf128a15bc247897500421c341e788950f8a2e3418d82170ffe319c332867d09b21c52092c01710e60d5409288611aba) (ReplayFast.packedGroup 6 0x198c5408bbf11fe2662070c025004203d417a80531176230442088bf117a311c32a8b08809f0094184802101c203145a8804f06820bc400b88d112fa0a5c4dc897a809f00840128b5101c203141a7804f002e1b4c4be82c512ea25ec63d8b3c81c30cac070814903830ca4193888482930384027802102ae0c9c468835505d903860708329002e2252070c0e1009e0094184802101ea05f400b897f0d5e0d541c387591446052407b80ba82930d5433186af12fa23fc4bd40e1809e008400b897f12f20ca40bb817d1129013e1788020804b009407081e501560d5401080f506ee013c241809503aa1aac0f182370382031407d82b113aa1d6458f8898809f008401280e103ca02ac116835501ea05245b580ef0d6e342410480c51292013c4c1898f13220b1407385310ada0f3c59e87470e921dfc3d0855f0d2e125a027c983132223541e7804f0eb2089c1a18cb084130cac1d484810d1d052601280e103ca02ac4c9802501c207940558355041203144a480ab0cda04d44c782350682073c5488a2b05b2036c3f281490fc508d6336898f11aa15dc14b847f13210826055832b046e28ac59340ab815612940a541e581c200940f280ab027507960f2813a83ff2a3c5e78a6b0fd507960708355004a008435c830b002e25d44bc897b093e14c42b683cf03ca031417882c501ce2cf402787470e921d643bf87a101e2157c65e88950d2e2c7a0f2c32b046e0ea43478c3d0d1a2b4c26f80b30022060e2d3830681db25ec090897c81c30d54012802101c203b40628183002e22d40f281ff117107960c188bf0d6222e407882f104c906de4c1889911aa0a3c12841838342060c0ff836283070bd40f2818301e206dc4a68121129d06de17a866d009a06dc08686b1053a05f411a88b306ad060e16f8295186a25ea076c0ed002e22d41958ce7117103b6195812305ea1ae467381e50d1e30f434684df0baa2032070c355004a008407080c5051a03b445789470412253c4a486b709d6060c1ac8a3084130a744a4818381e2094444740ed851a03b40c188b905ea01341048bef131e2264186834509822352104c6b7068628fa0c1c0ed117203b411682f5009a31140c181c1036a315c1048727130627541bdc2c5167907061a182d08307013417a813517de315c58881c081db0a3435c84eb05e203c407686b1036e0d640c1804d021a05f4186837b03a22d4c14788d886f726141a288d286b30d0423841b7917e262444f804d093e039c0be8b71158103b614680f105e20384132804d036e04340be8c0501da1d6445989d50fa5043644b81d1113903b635c866d021a0e1c58f80ec821b13ac25286b90eb21d7451187030d4a043428380b70a4a2bac66f8457079227042e8800884cb22dc4418c0501ce1d644ea8ac0836f06dc24f8989024222ca0dbc04d05e219b40db898904ca227a0dbcc45009a0bc435c829d19020d5c0be88971136207c44580ed01ce06da1abc4eb094a1ae41c587590eba288c38186a5021a141c05b85290a4a2bac21180a308c50a36185828d02750c2e00b8944851b0a3435882df002e22d44bc82f5009a1304468830b068a05f40788894868b0a3c5da88ca85bf005c4be428d802e22d44ba804d093e03c445a82f5112a09960be830d01ce34e209ac6b11325038609a832b01c2058e35b868d0d1e17440b140e1865604d46738949065604d41328441187a1a3434784e301c2175c0b14265865604d467382f1045a1aac45c8c571306013407381c116562fba09ac2f1002e22d44ba8945093e039c0268977116a03d435c80f1026a22544be817d0d620a740e0418391721294275823280630c3c1a786550cc61abc3a189d50e8a1d3c3ff875910220bf43328acf06d230145c284c3088900960188995006200940c180211316268c13280f7134d09961bb8da512a203d46be820d83c602520c1c0310042060c4604031804a00841328031041a0a34062837701f60d3c3578983058a2cf44ea81d50eb2301444c80d905a90a361bb80fb0d5e03d44c1835501ce025414681e3191e1d62146c1d519960b4446a8329044d095e06d8b3a845b0a344a4420d806200840d0c8b9024725244c181d11321033629b855e80bb010c45e857d1299010e2b88573115d00c613286af004a00841bb803100860314252858701f603d404a81d503c600ec16a80db019e03642aa855705a212141d0834704ae06b45b9805d013e149c28382de809f039c0d0404386ee161c07d80f5012a03dc0ea8ccb03c60b5463980b701b215542d58043129e262444f8355093e039c0be8a4705d5010e3578377008635d44c388b3113a0d54073817d0789010e33186af06aa23fc40b880f0e961ffc1728645159d00c613280250042013c06282f1069e1abc01882c5094a22dc59e876713aa220c3ac8b1e80630bc4187834f0062010c4d082c5053a1b443ac89d51245010e178830f00860332018c4a50afe27bc3b38030819b0bc44a781d11899013e13280250042083418c831b061212940668123009e12940e8804a841b0bc425286af041a15fc4f78767006222bc45e88b711060d5424f80e7079e05f41c38759034327543cc81a0806300c446c88cd03630744469403185e2198c357828f06aa1b443ac8a23170a1a8c0188987129a22cc44e80e7009a05f45b3403186aa))) (q (q (ReplayFast.packedGroup 6 0x2dc06a823b01b2222401380cf0fda07340e588c704ca22a461d890d0b7a219c417890311fa0bcc0578af1121d02be18887270e52275439c8b0506ba2f6c12486ef015e018c58d428d8b7a200c3dd8d7b121d099606a8265121509c618886550b8e19a434088090e261cec5ed89cf043e0a0c123426592220946454886701763284487423b819e2b5211aca73020904ee149813a845b2ad4346422993ba27542ff857303d627ea105c0bf09ae195c33186ad093a039c0e0878d0f2e1e443cc8a230dca200c5658c410f2a19e428685090415089e2bd87a48437171c17f421787b204520a4c28f029103c60788913118e0c4c470415b81aa129c08c415382a6056a104c51b0ed902b632a85c70cd20b142b6853105ce1d0c3a787b90ffe1be417d82fd0a7e1a0405684bd04460884581420384760bea0fac329179e0b445958ad283df035c06587c883cb09ec0fa41c1817e195c5a34177858a05da0dbc5ab168906a611485df0ba2266a0d3c5731429056632b815882fb1acc2c1417795fa32fc5f041598cd2127423380e7058a0b9c5c489f90e861d2421e839f0e9e27243d082fb05fa26d426181590b4206a428887a916da308a0b1c4af08b614ba0aac34b11e105162778b76827715e40df8200826b256409a413781ae119209ac925108628ea090ccb11171040e010805682033054331896c81ff0b2c1108ac880d701ac16d85451ace14fa078cd3f06322aca076c01101b9024e5d4855481131e4423e406b899a3192027c00b00061fba022c2e505ce07bc0f68b4a80630cac3484021809e01140108ce7004a00c2010c045004200c4027802594562c9c1684021808a009401080f50062014c0fb804f14d62d44515815705a2074c5cb80fd0f9e1fc41aa829705ad011600b897b008a04ec0128137006101160d3813b002e00c40fb804f004a2d4416f869505a2040c0ea8978806301ac45c802101ea009407683a30096013c178806b0062011435581350702263c4c88203059a2352022c0ed0062013c04980450c1a1adc347868d09c61744080831707a50116076804f00d600c43398089004203d401280ed0746012c0358bef05e2260c423892912ba0e044c98c57131e01141c54093804203d401280ed0746012c027806b006219cc07880930113022451f404b8952012a078c0ed0062013c0b1409397de0bc41c083870eb2288c3538983108e24a44c98c57008a263a044cd5902422642035c031009e009401080f50176339c0a2821a80b700540e588da8063009407684a90062008417880f507462654035804b00b501ae01080f5061e0c6c03580c480b7265445c898f0d5e008432a83551306039c423892913220afc3a189d50e8a1ffc3ac88110cca055456740458af21d643ae875f13aa288c20483c10e561e0c59e85fb18920b1c56382c90d9e142428686dd0ef616ec2264031804203d4012804f05e22d4407684a908e60e8c0228031009716141df83f307da027c16e80db00b5011607886630da60084187831906360224025835501ce16746468825114a220c27687ab008900c60788031117622f408188be806300840498177018a0d544c4893512d2266c1628031167903c607889a681271b4c3318177131226844cd844303d60d5407388db05d603fc4ea8093113d05de396821681db04ec00b88b5004a2d440764145802e03b2027c021009e05141a18bef065603141a08017004a05dc184898312ee23542548b5316d60a5c4c94177828a013c010832b06820d0c06281b71171052614b88be828b013c4ca8025028a05f40ab814502fa11cc012802101ea014c0278983125225744c780e70382332c19488d517de05da0a2c04f132a05f40a481e5028a00941df86af0b0a013c18480211172260c4c98c91135a2354265828f06aa0e143ac875b13aa1ffc55d8b3c83cb013c4ca804f004205f41788473117200844c1892912ba263c073835505f2235419381c1818a0b140188ac0834f005c4bf417d809e04ea0a4c04f053600820a2c025009e0ddc30686cb028a052400b8d9314410526012804f06ee183436581450b0a0c240be8017034e22d20a2c025028a164402783770c1a1b2c184814902fb12a43304149802e25fc4bc810312f50516027802106120bc40a280c502920cfc0be899082930d3c358830917de0e1c0e080f0828b0ca4358830917de0c9c1aa83870eb21d6c51187ff01e2052407088d681e309c446040e18cc62cd2055c56b0289013e027802501c20c2401080ab01e20cac1a08b5105e203140f289a1117e227c17088da83cb0ddc0be8d75113a09444c3417d986a31444dc40e1809e009425780e1077e1ef4167848a82af07543de40e1804200945a886d3061203840ab80c5069e05f40f28c5f180a1d644ea837b131107960be8157018a0c24010802516a2038436981e511ba0cfc4508c050eb2288c30089a283cb0094257830900421d9c0e08c051136040c44e41c18cda1d643ad8a230ffe180459a899882fb055c01284af06ee08e43b3834682af0c240128b5101c20ca40ab81c11136228444f86550b8e0a5c1964157864e0c24010802516a203840be81e502ae235c46d86550b722b820f2c02516a203840f289a702ee266a0f2c021004a2d4407086d3052e0e343ac875b14461ffc0a483551316268c2ff84088293) (ReplayFast.packedGroup 6 0x5cc42881bf015e21ec17989910fb20654131889d017e005c4c383910632039c24e84670502311c6728ce3020e33dc02486ff0e021e644e487b91702308460c834d006a2692057c34706850286156839080db0b4c1ae88bd14560d0c0b989651262214442780b701b6036406a87e3113a21ec0d2882d175e0bcc168899911b206d40d7830111ea0c441968391050202840368361134619542e382711322132c18c87d9031a26842f68275025216a4057835b129a10d44a184c90a0e2a8c4d240af85e602ba1b0c0a106522b743468c3d033e138c04289430ba20b021aeca2b14d61f8c1acc1d306af036c16c4355933222741688bcf12350d4648d882d06190d3e43d8347833626421a2c07f031a26421a1c393065b1b1c4c843298d8213ac56e431b8fb2264218cc39107260ab43ec431781b61f8a00bc6c7134a005c487430d85b2034c3f141cb83b2072c3f1430b979e2ebc63a87230fc50bfe17e8a050cf50b861708d5e85f31aec35c814284371ffc3dc81bf04350bb63068057004202ec4c882e182fe26ea16bc57701750b2e32a82d714a1065e1cb8391032e136a08dc66d05fa2b2408d811d17610b1e16382cb05ba0b844bc857f05f10b8645a897b05da1b144bd82df128a25d438687c50f720b840cd897685f305fc4bb42ed856a234445a89810d8a0b7c4a2853105da0c2419b897f0cc6195411384cb12ee12cc0bf863315b50bb615e82ad149e062c36282df072605ac17682f5976e2f12176c4b312ed0b86362839719460cdc4688a5112fd0b7e2c58a9a85bb1b1425686610afe162c16dc0d50045089e11382d78b8e12aa011c4290916001401142cb92fa0b2c2568993033605fc06a815b07ce122a165c4ad1a8619842c980d5078d0b1e1bb82cb0d0e0b1a166c2bb13be102a165c97d16c225da164cc2b1b9218ec1ca8b8f08c10b1e552829f895a25ca132c0cf077509465b78680825704ac46342318b92092420e8542842f0a7c10341f98d56187c2ff88ce834f17fc519861f0c821f0a0c7c18f121613ac35c868b04ca152c3448486831f295448541318cda173205dc6870175034629883ab0cb215ec0c78aee817724246948901122203442c6866101760224241886705aa243448781b511d2241c252890a81a30344487812d91522404044829510cd034648788a91222162c068412b8bae1e2a060c0c11745045622a8bbc81ef15d41a840d18112219c07b890903a2034207bc6870cc102ee48880bb19ba2402068c901095e242a05dc90b0112242406889070176243405b811481a3244425280d081772444484808901ee02ea08ac08910ce04143c6879910b6243a07dc165025903c607d82f3115103a61948888817722a443380bb1202074448740d184620942044c089120e0354256890b01a204c448840d181a203a448640d1921603444898089120e349446385c1058d03a648580d11226022448385b9058d008e011821681a3022448380d5146e050a044c0d10112242a068c473121a034416188a901d2244c48580f1121e2d4448a891118d624f413785ff01c207e443540e981a2243c23982c3115212d44868d21122204ac3e287b9034e231c548834101d2297c4f940d1921a2404068890b0966242416a8c63121d03a6548834114be0b640ec87ec81a3242c05b890d122a0b24484890f06fe2442044c4731212243c48a84b3105e240c47e86f7122217fc0448901155201741e7849b115207ac2b2823f0f9a1f143e580df01d21d4c4e487a106f2142408a80b701a2031c06988890fda069441683090596244c1958a9111c2231c1af82c50cda1b5417d86cf04461dec26a85c3074e019420a84208597198c63586ec822b0b54089811503be066402f4089922a243c37b89110bfe24242338b4f0b0a1aac55a891301e2195c04482d5155e076c45488c70ae630ec2f940898cae02dc06880c701a622243f684d7039a0da42ab8803074a0222164c909121e2d845a888a9120207ac14242c7921e12cc16387fd13ba0b2440187bb01aa0b5424581b5074a0b2c48685310a8d0b2e06a890f122a0b1c40287831a4a1bdc55783bf118e244463588a900ba0a4c50e42c98cae1954483890d00ae03542568143121e2abc69688a9122215cc2ff8a0e858f03c416386570caa241c48680d5095a050c2448d2d099631ac33f42c781e20b1c48a866318d61a044858b610dee2d4426584b3115224344808909121e07ac13e8d05120d0b1e0788acf122903c618480f114be0b1c47083151112156c0ec8cfe81e3231c339831d01e2340444442c7864e0b4c1688a5f1a750a762e0831d0cfd0a6e3b28788852f0b143a9874b05ca0bec0f18bfc819b17e4066429583a22422146c3a3009509ae1b082fb04d61a8a132c68f0d1a30f427185d517ad08be059822e8477015c487890901ce08a2095c057080e243a018c027016e06d406a82cf019e036411d87ed111206940e681cb035e099401884cb02560a34275890a851b231c4708311115230ec48685bd10ce20bc48188fd1226195433482710d0205ec3fe880913aa1cec48a824900c624aa095c821025500c611d8027019e1fb40e581b5059e07340d788c704ca183448680d9052a23841468913006204ac201840f0bdd0a3614b88890caa0c7414680e112290a5e30686ab0d1e31ac4894295836a)) (q (ReplayFast.packedGroup 6 0x20dc01d8037106620ec016848314ba0004426882911d20eac2de81c303760f6c3744193801a002c00187eb006e00e40c9883114ee362c6af804f106e161c000884d0b1223a405b80bf036a2d8c3e84183801a000c0058183030f1fb401087c88307045442a8187030621420cfc00d0006002c3f94183806e003400180390016067c0c1881c833f217417981f1109a16140cf8836830f003400081cb106e061c0d241cb822a00f4000885d10aa00dc0018039039621340f882f3103a289c25a843283e307ac5cf87c50f721f34398874b0106020403c800d0006002c09d82b10f662dfc342832110b209346bb41cb807a00dc006800300160ef41f884530fe505fe0068003001605fc0d6c7ed0327008442e411590a2002c306800d000621740108d91022a064c41b4115880a162c08a419390ba0084418817f104a00340c981a5809e067e0e88844832721740108831030f002c0068003006e00e40c1ca770fe505fe2c6803b006e29220bac04d13fd058e35f8a68819b033438a415b90fa22fc65d898882b30bcc0ac4145864a065c1c982b709b501063348040827f09fc305412986761ad2072c39707260acc26d40af865e0be434740a18646026c0c9818709b6028204dc393072e0af426d40778b1e0ae41c8839700ee06b40f2821880ef059404d83e906e501b615c858d0cc209041c8806d02ca136c045827b04fe20e431d83e9059101b603e807b013607cc41c4065895a1982000c001121e00844d24041862610da01ac07d010a067a00bc0e502ea041a000c9a51322005c18f88f50082261c19988d9066e268c01a89a1066a227418489651262213c036800112f6129c03240018d5a0d7c2e08669058a135c32b84671aaa281c4ad8aa305fe2d143fe8509023a030c3a68ac901fe088c00089c3076214ea036c041033600d44d08017066e268c3568987066623642e0831f11ea19a4184849900da25ec32b849b1546253428386c702fe362c2968569117a1124644406d89320104032c19b02b603540bf802b85aa122c015854f07ce10a2020c987002e0ccc46c8337134600d44d0831f11ea0cd444e830910f626940328499116612744c88d8b12f61b1c14686611332195402040659322005c1848335113a0cdc4d1831f11ea19a419988d9006a26842e0898710f636fc4bd89a50d5a039c36384a50cc2010432a8999169e161c4a688bd05e601345608ba50e8602dc3ff848909960a72020c6ad06be19a42e0887b01ce0b144b28931109e351455182ff0ffa2014284850d023a27543a68a23167a33ac56480ff04d60bcc0f88223117a1c7c392858700a60eec3b186cd00ee26644a680b700ca070c1da80410db500d64c886c9006a21ec3068017063e23d419b89a30cd20ccc46c8335113a0c2437b82df130e05fc4cc894d0ad20b1c26b849b17ed00d600b831f11ea0cdc4d186690666236419a889d061200d403688bd1322261c5a880e7129a22cc02680af1332171c6df897b094a015c5d280b719a502be01a8d2d00ae12945d280bf12f501b6362858d0cc20bb46c58990806b03d417980ef1179005e4c88129002e26643648cf1134601b409486c9006a005c1aa8999015e25ec05f8145166e268c46c831d09ae1b244bd89db130e15fc5a78467036e2cca094c017133202bc4bd8355006a24c442789a1164a22f41798057130e082c4d189910d762b743468c3d0baa137c4a140af905a28ac48d80ae802f060c4d0898713220cb409488d9006a005c16882d3036a02dc09f897b13b6058c6c5894d046a2f520b1c97b0cb2009c0da88d9134216f429e80f5117a311c4e981e1052603740d78b29192606540268273129a0b0403d81630c622e3a09fc2d1036a015c0c189a1130e264409488d90a7a00d400b834906ba2cac19488bd188e22744d182f3063a1ab409f821b0c9e1d0c59e4183806a261c0738991065a04a446c801710a22d444a688b3030625ec1ae88bd112626940a282f3037e013416989a3016e19542e38ba5165223d41408dc509b5060e4c88b51129a261c09488d90756060c4d185c705a20b4c0da80b7020a1e4c4e685430ad20b84449418393220cb40a2c14515ba1a3426f85d1128504a6196812912f606940c189a309ae005c0368659047200d41a48965126221444c88987134a2d7407384670382136c3c6879111ea27543a6879910060b1418a8ceb16260dc417d86810a1214d42998269044a171436c41838d76264420b8add0d1a137c2eb894282f70ea411b836d15d2060c1b5413982f604e2094ca2b03962ebc057c31705b101b633189a4806b21ec00b885114be04a401a899103361b1c0bf84b3072e09cc02e808b058205bc319852c80bb01ec04e82a4806b29ac2f887e2802f00d44cc801710f6297c1a84017806a0d54036897b017e26641a1817310a2276c4c88987002e2d3c0738391063225342418281134222f402e82f3009a338c0da8ae5134a2e9447a40358686214401a83450686214418d839104e20b64057803503ee01b44bd834304c604bc1fe4271815e00d4036897b0686074c0e387e3179e098e042807d002e067a01ac343006a0d3a094ca5f175e072c186403581ea00d446c834310a20694097812906350696185889c825301b44bd834300fa0214153819f002e0e4201ac8bd00da25ec32c853d0686) (q (ReplayFast.packedGroup 6 0x3d403b857f00ae260c25189ef05a6198c23380e711aa316418e81c118221e344ea879903760afa0d0c06d004a25dc081890b01ea01dc18f8335018a226402b898303820bcc162835f115a202a01ac06d004a25dc081890b00ee195c00089970cc607cc01a86ab0d0e08f42dc88d5041a068444c4035804a25dc081890b00da000403b89970cc607cc168802512ee01dc081890b00da00044cb866303e6081446a820d1132135c32b81b5006a264c63785b914fa35da01ac02512ee040c485806d000201dc4cb866303e6081446a81d905a62ebc3f980b3041a03d464c82b5006a0e440b2803b01460dd4117813f0c72093c183420d975e2f3c4f182d0840b00944bb8103121601b40008077132e198c32b867314a21edc3dd89d51006081426b8899041a2a0459f80a1018a086e1798cf8841b01dc33182050cea0c4c11e80c50142264a102c07714a21eec40185c70ce60b2c33c831d06262cfc44c80a1018907ce03b8309066a0ccc44c88d509ae0b2a0d0c123130501b600088b900da263c0128103121601dc6bc889903aa2b94062831500ee25dc2c389970cc603d42aa85ab1306128c6df406d917201dc4cb8663034200944bb8103121635e444c807713060704539806c834300944bb8103121635e444c80bf00ee135c32b8309066623542e3868110061e445c3898280db242c03b82d1036a35dc4c9868700d9048e32b84d707ca0702056c4d717ed009603b81f3131e06842548949024622e4090890b004a000419988d5063e0314184898301ea211c4ae80e7132e08141af899301de02b2091c1a10952048a0d0c00100ee07cc4c78655132e008448581a10d5a081411e88d506660b4c5d78256840b17fc03b86ad0b720084485865511720094184831f1a8a03143fe8a23026106864cb802113261a1c330858b0b1a06820f9c00103e6260c2548949079e03d403b82050906075404a86ab03c6048448588cf0d0e2b943318571018a0d7c627420583e612a40d041f381ea0e8c0f98157009507ce4cb802112162cdc46a81f304ae2abc0d041f39306265c010890b000225241e780770cc603d44168cf3061203140f9866102461aac362818706be22e42b8820d189d07ce4cb80770ce615a42c3857f1172264c59f82930b82069a03bc07703e3242c090c021132d01de0008077040a263c2988995066e356c45c856f0d76260c10d8121139629843468c3d12ee13fc05b81f30b562c845d7894905be17ba03bc21b0242265419b86bb10ee01dc330899700020b443468c3d036a16ac2a6898f044a22e45b581d71a1207c46cf42258a62260c073899505e6048c690899304522adc3db86451af501de43b821b0242265419b86bb044a13fc121898300ee22e412280011a1a15cc4cb8a5b01ce0bcc0f588d505a208a414981b50e4e0802122c9950436048443b822509fe090c03b88b9130625dc4c7821b0996048444c80bf0cb22e1c3c689dd0f3227544cb800101ce0bcc58982890d3e0afa03bc3370d7601dc3468c3d0c59090e11284b6846b05bc1c94225843626542408a60843724644ca4121932a1aec0908bc2841728f454b4121932a04bc15088d5066e048435d84f909f6139c4bb895717921a342d585d5131e196400089e10bfe265a102c995066e297c41687f308ca07ce0698d4e83e328ac3f98b2706ad072e07f803883771a6c58941ad864a04520d2c2450486187a0cfc0e71581065e1e78b811b6a1ba20c9c4731312039c08d41878d0e00844d4417f8f322774341414d81ca04540c580808297034c52f8014828b0814121820682370b1c43e400380060512072c00301c9028600180a08137000c04d4077800601da036c00300d9045600181968117000c0a64083800625aa03fc00300fd0206001880680f3000c206405b80061002027c003100100f600184da8077000c04540398622046a01bc8db0672035c065805b05a100b619b8396801b2b44340400b8c9619445a240038016000c00687f3001a000c0058037095e12cc3f287af0fde0454006800b000600dc25987ef00f2020c04084a5149e040c3f686c7095e1f9424c802d007900de0068003001606b401b803d00760034001800b1b16357c3d7858700021f943e783c90326052c3e487f1090e23ec2dc86550cc61ab42658d50806f0034001800b0fca0034001800b009e05fc00a8b510f5e00e401b8a770fde045608a87b482ff00340058003007200dc0278a770fde1ed40bf87af000207443f241838b2619820bfc04f0006003400587b50f92060c3e7817f0001060e02786c7169d05fe0f5800d0016000c01c803714ee1fbc17981f1080e16ac3e687c50e961cc43dc82b1027603143d9832705a21f940da80e71af61914174404f801a002c0018186807b05fc42a403b801a000c005803d02fe20940d2803a807b00f40cf800d0006002c42a8183093212cc252804f0fd6211408188310d8e06940168824834b00340cf84b3009e211401e8115106d060e0068003001600ee0c380810806067c01d8427085e1b1c28a8524807b067c01d8427085600f401b84af07dd04560e8885080770034001800b0fe6060c412811510aa0034001800b108a00ec0c384a509d2100c04086c70a2a121c211852480770034001800b0fd6064c24c84af0966013c08188310d8e00b6081883101ce) (ReplayFast.packedGroup 6 0x42e36286610932260430682b907220e5418f817311da0b1c43980ef01ce2b043a48707021600fc0c6819d158a00ea14bc5f70d8a25d433089810002183409f82c70b4a21cc073833f116a0ae4077863d052e251424183cf12f20a74298856d007a157c47687cd0e962b0214bc2b90d8a0a5a19fc1d118050ce613c803a852f163c14b432f83561984117832d930200844834329864203941c8819d00790406159826b02010c8e19a8bce86370cdc16c431983a225120c2c0211301023e04781848223119c24d84788027004c08841cb8026072a01cc013007101ae009806a862f004c4e1404580260112017c013005d0c360098b028617004c504418580260612183c01318710b6e0098a3a8477004c377421180261b720f8c01316a906ee0098b4a82ab0b141af81eb05e62f0209ac085123904060108bd681af032c06b8073067e040c5d787ec80eb08ec05d40738206231a038c18d0075019e14d819d0049004e0aa8941020225541fd83f907ee01d403980710026126c09a4013837604044aa801312da015c331806682ab07c40dd8959042215a42c58585000225a40aa8960842304044aa84670376004c4b6843d087e10ec33080570932198c50541bb802625b435580570d5a25a40dd894103e607f20ddc95900021aac0808955087a10fc21d849b06f206ec3cf88b10efe15d40f5856483770f5408089550002120c0dd402381aa12b40114101820207c611783068203004c4b6810112c2089433082110ad225a42dc801312da07c402b421180022064458858b05b6250443781d112b10406108810112d10c1e481802112e108461128cb282ef0a2413a82cc820305dc009843f087608945108001116207ac2b287c71022084408089708423004c4b686ad12e105de0bb8961034315ac0004177800215cc458822514410556009896d087e10ec21c85b9034101762658adc8027256418381031206081419b815510de06ac52f819b0cc200941cb839300ba09cc31982d1045a004c10885d705810556481820500020fec1fc83f700ea01cc038830b093207cc112894112aa05540bb88b10906314a185c903040a0cdc21e843b0cc20b44169822d15ba153405b84cb048a25844aa8659093a26da183c97100420834481833705171a3c11ac2b3051608d428a4297852e18f2180c28102e60e5a009c68f187a0acc00942ff848a1a3a035c65500d5072e18881ca82bb1ab40ae41a78d5a069a0fcc57103f1089e32a822682eb15d40ba42f98d5a0e22070c6ad01c10bbe36282de85db091448240258a5a0092174c52b00490b862948024859b149401242c98a5e00920ccc199004906760ce8024831b063401242c389c20092159c4df00490ac626e8024855b1464012419b83360092153c4b100490a9628e802485431484012429d88be009214dc45b00490a5e22c80248517145c012428988ae009213ac4e9004909c6278802484d713bc012426989da00920c8c1910049098e279802484af1b24012424f8d860092122c4eb0049090e35e8024845f1b1c0124225894a00920cac1950049083635c8024840b1b04012401380260044004875683e712bc01241f1887a10fc21c86630d5a32b20ddc17712c106ae2598024834314c46d84177887e10ec21c85310ada0eac6814155887a10ec21c804d0aea0f7c3b6879913ba1244326843b087e157a0a6c3210299050e1af82968243127c6934115855e0ccc1c8400d8ffe272418e84d70019044658b820700921b72061c41307720a6c2284077863e045201ac531145e102a012c03505a2009443b80351ab622e452f8077036a030c3f98cfb105a2ebc44c898f11aa0c7400081770241030e0128877006a034c16940358002030c007802510ee055445c8b2705aa06844c980350b1a19840888a4b0285068601288770186003c0aa88b9164e0b5406a8077016e001c339860d0342161c49d8c37154a0e3c36541a192ee009443b8077131e0b0c2dc85310ad62524590898282ab030c184802510ee04840d0897701aa0b540e68154834307c403b80c30cae04842b98309066623542e0829304be265a090c02510ee264c01a82df034204844bb41a1800e035425682d5039a10a2090c02510ee00d44c1899305be25240038077108e24a44ae84730242263c2bf81cd1275048624d865703d60f3c2ba85310e1a07ec13e828507561f142e28b7913921ee4145806a8187009443b80c31afe2afc3f940c38002030c4c78077024206d41848177927a265a0aac077131e06d449e80568243030c4c7802510ee01dc4c9803505be00044a48983079e04842e388d5039e0ccc19388b9121603140aa82ef02ed04860128877006a260c4c9800105be25241e7856d0a6201dc32a81b50a820b343db89dd0abe17dc0128877132600d400082df03d622e42c68143063e0ae416440c3836a0c24012887700ee211c494895d0a7a075461888b9000207ac02b81430042198c4c1831f066a031444c82c506be01b44c98687058e15fc16f82dd016a195c23384d70cc2024c24c85ab0d022d143fe880901861d340d5873b17b600e2036c6630ae6170414985ff0d5a301a01ac1210d0d0096000899700da06ec4c98573034200d44c7802512ee20b403b865705a20b4c6188c590b820a4c18e825e837701b40d082f3006a263c0128977105a))))) (q (q (q (ReplayFast.packedGroup 6 0x6405485c50b6606e428483168047218c03180650186236c2c5857f0045018632e80611189030e43180c311ba2cbc03940c390c6018c0328115114a040c463800103d6234c00088df0ad212b4464882703360574466858511ae17d426580c3090d05762ff86ad0cc60f3c2b28c4f06920d941ca828102b9045646f800105be161c46b85310b2223342c688db0ad200842ff88c7033608bc14f88d119aa19641a288dd0b72198c356811501560a0459643458cb214c400188c511a60b1433684670ca508ce122823285bf06ac3308063845e01ca030c0610d8a01ca030c2df119a234c162860d11be0084336835f118e0b1c16e84670936018c46e83d111ae1964030406385be2334306835f0042231c163849b08ce19b4162865700c2235c2bf81ab0cc101860c4812480831ab4020403980c601841628038868719543a8874d0f761ff429f841b0d010cfe30282230dea1d4c564402d840a00b2056c56d0159038666480e080e3081419f807107290cfe0ce82050729099e1e785ff0d52205440987a10efe1244326826680832a840204339893a171c6df43058a0e0092174c4a1015900462f285d500210b9613582ab85660042154c19b14490a6e298856d055500e607f803880b301641538116852f26244c68be511dd06660cc829b0049096e298899a8497100c14482e902de1452124c2890791034e19b8a5f1106075c3e881a301a60c6a074c249063e03a2124ccaf11c1020e1548082848f198c336887f11f2091c18f8a5e848f2304489842d15ca23e2118c25703360e5202dc0cf01b6016a047c107011e0422115c2f3037e294458c8174842f08bc1944185864206340ce8081007a00ec1158431060a131c28140498092085a0a0c0d904d2089424441158caa306a061c3e30591021e2ff8c090c3a003e28384490599001e196824b12fa021c08a88d10002001c00788b5028221cc14b88ed030a0cdc061897e830b297c29187ea8283003c45a8001028211744a24141810e047e2c2824c801f0cbc0434007810e0004125897d022a23440078007039a20b467982d5066e0cd4476897f01ba030c45a8aa50905030e4c0835f00d90236135868a810f092c08a8185120e030c4bf8337010e02340a082d114c2274c0138337023e2e3c1cb81ff84e60b020e1c2ad15b90506061897f030a241c19b8115010e0e4c1688a6113a6009c08fcadd0282066c06e408d830a241c061897f066e0454342811f187a2f642f74087830a241c061897f066e021c476811f00fd021e4c08185120e030c043897f066e25f44bc81c3011a0a041c88349022a234414c81ff112a00042b585bd107e24844ba82c504621edc2a18261128a0ebc47d81cb0ea61f32118c87313aa277459e88fb00a6251210fc5ff19562f92046c66d000217fc08a88d103fe2254188856b0b7a023431087dd0fce1f7c511873b0f72091c12482310446087c030825a811b00042b5811511a216f404687c10f9a150c59883d7128a09862c8824d83e61982046c66d000217fc08a88d103fe225418885bd107e24843a9873b048e0924111821f08320234031824d1446096e41f892102c225d41a487150d5109362de87b71af619140e581f5869205820e1c185120e030c4bf817d866e0932061c979022a23444be85bd199e2604356866303ea23b4189817d0ffa200c4ee87bb000214c42b585ff127a097c598853f193a070c14c83d7018507d64be89810d5a333c0c2890712f204544688ae5036a07d445a823d000107d608a88d1000207d4697893c82fb333c020411f822a25fc32e817b15b901fe1c88393078601fa08ec11d023e0c5a0b0c3910726063403f411582fa045408189070666028c4be89810d5a098208ac161065a05f4199825b116a073c08a82af01320e5a12dc333175e0b94179887282c3058447689810042241c051897d04b60abc45a831998fa000212dc9810042241c1998baf014625f40be816111da0e441cb8099036a07640ed87eb179e225412d82618d1a25fa12dc9790cda0c5452c80008133098412d809902cb059419c417d82fa25fc1a085e90bae2034159868e82fb0c642ee897d02fa22d4197ca2103e6120a0bec17d10e606144838333105a0b920bec16111da0b141798b37120e0c3c1a5817d0eb2275459e8974863306144838333175e0c643f581d905a10c660c289070666092c4be897902c223b419182d1112a06d418a898105fb24f400042e58666346c52f87ea8497028c1964161830a241c0b0836d01020614194890682c30614483832705a203941c8824b0102058418242bd831a067401d408792fe0cdc04341bb83d601340ba80f714ce06f4141829103750a5e18f8a5f0a4620b43f540a38146162c4a2858d116a000430682c708ba21ca085c1eb058a0bcc0ba8a0d05c9028e362810b06320a5c476831f007a026c15e80a30c750a5e36289750c1a0c641a482c710e6039c0858661000226041628297116a0ae407786370c762b042d584490e861d3c17e82a104810bf63368499107e0c241998337066a0bf417d88d112fe225408e811f0442088c0f9894509060f3c4bc8ccf0a6215b41868bfa8633042c3628661052e22d415c8395054218ea14bc6c512ea1984197800082171b144ba86610002183414b810b116a0b1c18c432f865e0c660f9831910e5) (ReplayFast.packedGroup 6 0x2aaa058c117016204620edc341003107660ec8867004222020ecc001041a0cdc347820d066e07bc43c81db10fa09140ec88730252047432c801910ea22042ff8a6113c202dc430837f04c221b20f7c68f126e07620edc243110200844338add11020084433824303b217444df41d9856609ac4b3418d83b600620c2c99d0b0e23020b4c2d100620b4a033c2a700cd0596159896282b3297c41683b302960b620a3c0e905a50426073849d0211043e051897c81fb26a401080ba81f7267c010890c81cb0d241af839106420312066c6550cc6171c340407980ae0084484406f92a212a44c580f51182039c1468001133a01bc0d189a680df07ac1148727027501a6149826c80b702244334035845e0ccc265806900b6001c2808195030a06340ce82bd054a0ab406280810722000402b834904f20b4459b82d30cda10c40da81cf03b202dc08783cb00de318412e85ab00f221fc43a887910da195c23382c5006901e603c88b7115e22ec233849d06dd01e610d810b0e861b9c6b0894680b701a40ca833300d203341c883491456272c5d7823901ca036c23d848100b601e4330819d042e00040b2806f04b2031459b825d036a03f42f5810b0b161eba072c33305a503360c6808080d30ccc5d78239072e039414080c500d2272c51582250cc2000402b856905a20b4c0da80fd02aa11ea034c33300d2001c5d78397055e0e4c0408169069203940628c9904720334097815106460bcc00a814703de03ec198414785b2094c0a34015969a1c8c00a40cd818a0b1426580cd134e227c45f898905e633bc0e040cd818a033444188a111460bcc07dc6ad0631033606282c501f6215c49c88c1131626ac07182f301ce19845c4800103e603344a840fb818a0c5407d86ad118605644c640fb818a195c05f8d550ffa200c5118791170e0a5c000406986660e4c1cb808102de0abc0728af903322ebc0ff8203058609c4191835301f6259c034807884070ccc072819915f20e5c1578393010205bc0ff887f193221f444086ad018a218442f8319000e0ccc1c98397010205bc15780e515f206640ff820305e621fa101c33301ca066457c8397055e0e4c040816f03fe0d2406284cb0cae0bcc334831511021ab41b487fd144623fc00041ff8356045c17a802507d619820fec537054507a6162835f159105161048b94824307ac2ba804d0cda0b141af8cf902161d0c3a381b50e9e1b7c2ac80f70032051410140cd809a0f3c25085710bfe2a345c0823f0eda1e7c0f4812107ba1dfc209844f0199062e15a801881a30134068400f8cc6200c3f088110cf2187435084cb001d05b603d818b02da0bd20dcc95f003106c65b6823a802717fc2b981eb0b820a4c036861f06ca0d9c3ee87e713aa1cc466b801283471b140fe419987260e5c5c7816b04e600ea0a1c337033608141c94063845e018a069c89b01a6228432a85b90cd208bc1308001111e225c2988143112a09f4374849b08ce1edc0cb82e306e1050e130888f000203fc02b830905f103fe0fb8a6b01fd034e1bb81f70d76075c61680ff000e1a340fb80d310be1aec000889b0b56098444788970942039c0cb411d8b5616f434681158676006207fca2b03460d5c3e840c986560bfa054c3110cda20ac07f811c810711a4267847480e719b40a140038106000a032c2631785018e0ca839680c3095c1c98391031a013a024c20505fd008e2b987548033000401188dd00e60ddc03185ab0092089446881f3119a234c24c8073045e006407381d1032e229424188d68093008c46e8073045e0064464882700ae234c07380650b56018446b85310152234424e8197119a3484529826111b615a4452840705e607ac11487cd0f8a2adc393874b161e32dc024830705d502a601188dd00e60246117824515b90186039802311ba08bc032806105662b72032c02311ba0ffc0394063866e08b2030c5d50121008e039822f004601843308063119a16442c28001114a235c11780a880c701cc11780610cc215a4011801900c622942c3800111ae19542dc853100ae234c33186ad0bfe23ec1e78db115ee1f1422485070ffe27dc1664063803206c4000406191a6000403188a50cbe0182031c1f300e608bc24188d3044a23440f988cd0932008c00c88d70b72039c0cb80008047234c46d8073045e008c452858d04c22334031800100e608bc330822511a2216c00c40638b1a01cc1178661044a234400c879b13920704442819518b60902011c8db0002008c030c073045e006433081d103e62332011c0190002162c0e888cc8033018c431801900ca236c000802311a2045445281eb00ae008446382ef00c2233446985ab04fa0322032c05710c606ac00c802311a204544528021118e066c330800111a615a42ff81eb00ca235c2c288cd079e08fc2b280c381be1f2c17a81170f42027c182837880cb218c0cd860d0a7a164c19b828b072e0e4c0cc81fe8033000403288d7003223744318115114a06ac054c8df010f07ac2dc85790cc61ab420385f513ba1f1c26587dd1022021a032c8630356006446e8115114a232441380010ae6040c463819b0cc2234c2c2805703d60574466401990c606ac46d88dd004623444318115114a01cc00081eb1192209c1778661119a234c2bf805709360f3c46b81fb050a09f433883791702)) (q (ReplayFast.packedGroup 6 0xeac0f5870d079e09f414287c5028a07ec2e28b7913921ee4023806a803700c401b801b05a200bc01a8033033605341c98199072e052c040816f03fd00d60398037003606f40248035011500ce0398037008a068c00d803105a60b44013866100ae06f401980070132005c007887f01c60cc204cc01b02521a3c61e8065056603b2022c037003600c403982d3016e0b4401781b5006600042988057037a14f406b81830316058c0e780e5006a0314022866d058a001c32c80ab013221d408588b6815721b44a388af05e6119c4fc407380ae00dc00d81bd006200cc11281f30356001c16882d3004e00bc449807310da251c3d780c7064625444478663015603f400a4073806e006c168802f036a0b4c0008031044a001c0d581f3006601cc43a80d1916e033e17980d0818f00c401b812905ca2b72055c0570cc600c4112800703e6126401b801b0066062c0c98061039e018c15e82a1018a09fc31c85ab0156251c44b83ab09ae0c5432d40ab806e00c40c581cf018a0b1400d80630066000429880570cc608940038659035607cc233807306e221b4447878d0381021e0f981a2801f16e432a86ad0cc215a400082d10bfe06d400787bb1aed0116112808a806f00c408180bb0066245401b89130b7219543068c6b0cc623f402d8203010e240416b80c7115200040d685ff018a04c408c82c5102e24bc055821f0e96025c1d78044818f00c40818033122a00dc48980871202016c14a8000810f02ec13081f30002021c45440338062040c0638915017600dc07d860d122600040198c6b018a080c63e832f1151031e00d82d3003606f401880b7020209840f98001034619842b4858500ae261445d899b05a207ac0da80270f9e033c063800710f2127417980e704521bfc393810706020802080c0310226054c4c288bb1296035c099887881af06ac0cd8189030501ce24c8031000e015c081846700e602ec02d803701ae1834489888918d6198c26b8b430822031401980fa80e700c4003805700e6040408981511106044400088c110b61cd40e04113803600bc0b08109072e0af45b9827b04250446018812915ba0acc1358c0c8133001c0828793139a006c1bf86e90536005c2d581b50316064c04c80608203006c430802f05a101ce00d81bd0062001c05b807303b221fc1a9865710be135c088878d0f222774401810110f20004019857503d6061c6aa80c482031c3400040fd8d5a16e4091407383a2000201bc1db0d1e0404089822c806308bc01880c5006e040c0398169120d01ce106822f0206244c48a86630062031402d8037049e03f4355803305a603ec06b85b91112048c03c4031820608341178913122a084412780fd0d5604641018217043a0cb40a080cf01b600c40f387ed00e6205c5f28000843b355406b8888842f08bc1018119058a016c3fe89d5167a01e2108c211005e0b52108c22f02062454355824f01fa084418c88a8842308bc081820381e2016a0f3c30f1b5100664b7801881cb039400c4035806a00620f0c62f0031077610b8018839f0ca400c40998132006209ac239026905360a68018837b2ebc00c417b847205ea094c129003102be057801882c7058c00c41bb8472274a019c0330031049e11c81268367077400c4193993200620c4cca30031054e59b8018829f08e461d4081810200620a5caf90031044e2eb801882130abc00c40df84720782059c239058100de1938018805f073c00c401b8666006200bc9a7002b03f44c4897d0cae014445f8935003621f424e80e705e60054062831f15ca0b4c05b8027006e227c06e81c101661e343cb830313aa1b941a482e705d6042400b81e7005d00de57281b5063e0b4c02888bf05e6053c0318037133614141408b650001005602888bf05e608bc4c480e713520bdc56087431392070444f819506460cd4031839304e62e3c1608baf0029006e07e822f1312119c4d486630cae014445f893510a606ac0cd814b0cc200642b481c50002227c0f584d7063a0b2c4cd81590b0a0c7c4a780c509360f3c162835f02a6061c3c687fd022211d434080b700360e9c2db81130152037c3a8879d0929061e1e7879913ba0de434b856482a70c7426b86630cae2e4c33e895b079a006c3fe83a70e9a02a20a5c3330de101961028064823707ac0268175037603dc53381bd057e0a4414186cf02a6084205cc0b916f501de18f807700fe0adc01e405181fa046c43e8051134e0cdc0eb8a5f029608ea028c051023621f41bb8203113e07dc33984d70cae06ac1178261000228844c4894f1352266c233849b0ce2091c1d5853108ea06d43c68ae517660dc208dc18702360cbc4cd411b82361e343cc8051030e0004130898910b6253a08dc0510406227c0c380bf04c22624082894e80a3043c02880c515ca0c7c5158b9680a3015c101889f058a043c4c4819310a60d7c336811b058e090c18a8245167a33ac02981e3129e025424f899b0caa08940008265031207b4298856d07762e5c02882d103660ccc10e801905f6171c00e833f06860c2a122c9890e861d1c3a7877f03d20874117822504c200041328a21129e0eec5cb899b05762ab40284243934e075c19b8a2b00a208ee5cb831a841306ac01282e1084a118a101c33504a906b666580188007000c0d641ef90be039c44b41198696) (ReplayFast.packedGroup 6 0xa2022c00b113e006c01688830002228c01ec6550d5a08f2017c02d110607ac01088890016227c2b9888b103e06ac117819b0cc205742c2888e805b00a4000802d1136002c44f80d3110e00f42de88a3045e09844478377112e23ec3e287b90dd200bc44a403d82120772017c0e901fd00b60ea80290b0e08bc130846d144100a64448021114500463428325024e0042006c2f30026006a005c00b009e0034430802d00ae198c02f83d50c1a040c05d86c5007a00bc4398225000219842bf8879005214c42658227003500be01e800b009e00344308875103600b402b866300be0f54306810301761b14239865700020f3c2ba802f10f215fc05a81eb012616ac2e78967097201141d283a7075a155c0ef81cd0fde029c19181f110be158c26b8250808b07ac2ba84670936195c434881b00c21e3463f804480c30f3c233849b0cae27740c3817f0ac615944ad8acf01d614dc30384d3100634d416d40458cae1e3423a84d705a60cd442f402f893621a440d802e801b013c005860d020602ec15c8045001a217a022c60d020602ec005802d009e015c3628819044a043c01e84990cc6017c1ea801b0002120c05688788017017c306810301761b14027800b0146089400086610afe01140398080808b183408180bb0016028c362805f07aa0894330857f005209d415884cb0ad22064000803d00ae00b400d85310caa198c2e382cb019a303441188b70ffa200c2ca849f079e039c3cc89dd0f762eec24b84950a7e07b4284846f061900a624380290792100c144817702ce0b22005c02d00ae198c02f860d020602ec005801b0b8e00042b686e9010e1edc3cc822b10b622dc0728896801b0cd4031400b8036002c02f804f001a038c000400b8016183408180bb0d8a018402f84a108e600f401680570cc60f540008575016a024c2d5800d090636fc45b400b801a02fc005400d8c1a040c05d86c500c20004239805700be0f54027800d00e600cc17980b50126028419a80c505a21544090400d80be0f54306810301761b14006889b01ca22ea006c48311060cd4191817105a1002e306810301761b14030805f094211cc01e802d00ae198c1ea800b01ae120c05a8093116e16ac6df400b805a135c306810301761b14000805f0942195c23980570cc60f540278073016a024c2d5800b168a00346df804508d61d0c380872910860bcc08d406180be013c2bf858d0002018403988ba80c3017c000858d005a006c2e386e90f6e1e64115885b116d00f6016860d020602ec362830901320184062803d033a026a043c31d05d1017e043860d020602ec02f808b12960cd41918137105a1eba045c53d00be183408180bb0d8a065404580a3044a09a4164848700520922045c0010a62183408180bb0d8a017c05080c5032a00b44a986630dce013c19a806104820d2416280aa80bf223c4a3802d12a6198c027886d0c1a040c05d86c500be1264112810f08ce02fc26b808b129615fc05a81b301260c740db408b805a006c18e833880bf183408180bb0002223c01686e712a6013c43686c51032198445785690afe0bcc4a580e7003614c433185c70f4a017618e89e10f6e2a144ea8699057d00b6306810301761b14043805d12a2251c05e888f025e017404389510002254c027886d018e14f4306810301761b1401688190466043c24e805e805b0174043804f025e25440008953018e183408180bb0d8a1264112810f00be0ae40e1802c80bf20d4436853d115e006c045805f018902f60ca833d04c62f2c0308c2504960e7202ec0870c1a040c05d86c5009e017440c8001017a00c601888c0817b183408180bb0d8a01740008819018e14f4043804f03b208cc087817d094202f4068405d818e183408180bb009e1264112810f019e03bc0ec80bf00020eac306810301761b140be829b0f7e1b8402e847681df21fc4c580bf020a1e343cc885b000103b60ec887e819f183408180bb044a043c043804f01da033c0188000819f031c02781d90002006c0df80ce81db00043068103017603b4077888304c61c12077c60d020602ec112810f0932031c36282b9017a225c19e8062817b119c19b80bc81db228446080e5832a0cd412040c7810e183408180bb0d8a013c00080c70afe198411283d10062120c46040e380e6035a063c0871296183408180bb00021b144ce80c71136035c0278072810f183408180870175035e30681030176000402788790d8a22ec04080ef10320ae41308499044a252c4c2810f01ce216c1e780bf0f462fb4372803f020e08645d6817304f60e52063c33d179606a4346405f837e19b42b785310cb207ac1798cf906be0b143a18747024a2c3c3bf827704421b8a027c60d009e015c01080bb0d8a06ac40c404f8c1a013c177805e809f093c02740998626006a027c60d009e017e08180ba809f06ac0cd8661009e08c41cb82dd00be0a745c780250592028419284c5137a140c09f87f880bf06ac330804f0462066c04c82f501e60016002805f0161026603d816b05e9013e0cd804f0c6605b4012408b846e0ea40dd8cc4810315fc2c688ba80e726140e8887880d70144000828d04b5011e02888be808b304c3c68c54806f35ec1c187b70502288c60f8390806b240435d8950806300c443f4033911e043442f4031931607444a8402f8af6))) (q (q (ReplayFast.packedGroup 6 0xb402d801b0176015c00b88a904c201e4355820d1226195c2e08663024600fc0a380e900ee2b54168403f86be010200bc0bb0ae6006c005801700ae17fc01681f300b6010c0f58bab121a16141d180750e4e1f741008207036a00fc2aa8a1107e900b6016805680a716f437487bf0eea0eac2b884a1079e162403080f907b900b6480805b003602ec016890d0b7a1ba43db879910b62422016c12d090607541688309003602ec10689130cae17046a2805b00360224402878310061e443fe8a2313ba195c05d88fd105e00b435588cf0cc617fc03488ff181222a40af858703aa014c4808095094215c40fc81e30c3a158404b82870c4e14e40d8405380b60224401879110121b940298aaf121202dc24e81c101ce0d94039402d823e016c00d88090e621b943fe89d5017623f44178901090615c401688a880c316f4030407d825e0372014c263005101ee19e802880ef032c014402d894200b2009c2f3002501ce5ff808e80e319bc19f406f864a05ea035c00b00d501a62b9806880cf12746df40658016060a031c65913e1018624d819680bf0bcc0ba405980a2056a02ac31f00fd013625080c080970acc48c404582062e6a021c2f101e100ee005887c807307941094037858a00e409c81ca805f0b1438b402b80de21fa012c22104460c5a00bc28f029e2442007c0d90051001600280570016011c00d801700560314012882d05a222ec0da800f11820c4c17e400f80060094007801705a601945f34025804a230401786bb006e005c0b8868f126e30f415540378036005c06f802705a500be00b82d0804b005c168800b008e006c01580c5062606d401281df05fa22ea012c00f116a006c01580c50016011c356866d0006218400b80250f6a0c8c01780288057000c430800f116a005c00d80250016011c16982d1004e00ac3da80df0646004401488c10cc61ab4017c123116d00ae00b82d105a6000c0078be7035e08bc01588c1027a183a015c00f116a005c16881b5105a22ec11786590036009400580470cc61ab401b8000801f003c02b80210075003e015801714560b4c0bc82d101b61ed40d7800f11823534307400f805e22ec00b800b001e011a015c0170016011c062802f117600ac17f88c1001f089400780568057002c00d802b029200ee11788a8805f005c515882d02e20d5c3da402b80ae002c023802f1182006c18980171396009445b802b115e000402183cf034d00be02b802111521aec00b82fe804b002c02385ab0b822304607868c802f001400d8017116a0cdc18f88c1018a0094457800300ae00ae00580470746012c45d86550031009600d800b008e0cdc460831f018a22dc02b86ad0006218424f8001079e17fc00c80e70262190c509849480330d7c0208000802f0c24005801b008e005c46086570b82040c4548335063e00a406288b709ae19a434088030f2207040018860802f0cdc002c1031151000e02b80210016000c4888051005611cc00d80170d760cdc0d5803b0009000e00180570042002c07a81ab041a006400d805b066e050c0cd8397051606641398b8f004a016405940198006015c0108019041a06ac02b8021001603d402d833715ba01dc01d82350049006610680af03720acc0a6812a8007000c01580570cb2008407a801b00b616f40d5819b045e00040e285ff005200644c589e111822a940e48950803317fc11786610ad2006c007831d063e29e40628281165a0102001c1ab0032000c015800b00ae08bc54d82610b0a01144ce802f066e00ee0cd8393072e0a2c139813500ce00ea017c115025200bc0b2868e808b01141178a9b0002161413088bb0ad2195c00d82930b82071412f831d00510116010800b133616143438a9a800700ac239800b000619cc00b800100ae000c3568663005617fc0228021121a002c11786610b2629344a5898508ce126c1e78a0b0a0e082402a80b106f90116026802b00ae0084480804509ae013e0e28028809b015c2ff86ad0cc600ac0058571009a132c26b8029032200641178a2105920b84224850702da145465684030b82118c0a6814a809b015c0108089008b015c356802b0cae198c005819b045e2884012850702da302428a880f080613143ff82c90cfa118c052820e804b08bc0cd800b0412009403d809f1a0d006602b80210111000e02b802101120114106802b0016015c0cd8001000a01440018a21018a252c4c2866d06be126c133850704122e3c57340058336294c106800b0b260064026804f01e602c4002801100fa02745c78070809f02140b5813500e101360cd82f5022e01f404e8071072e0c945c740458056015c010800b134e244c4ce8951000215c42ff822f03361984510898b030a0f3c0f5804e805706ac02b8021011208bc330800701aa00ac154403384d200a2017c26b03c100b602682f30172046a014c8a300422224014802f114200b41768adc805b00bc45088a30042222444b800b113e00042ff802d110615cc01480330356066c52981eb008a226c2c2888f1432013e11f80c30045011632c811d13c2006a019c02f1142228c0108889000200b4441800b113e217c01982f303de07ac0f9822914a61c9c2c2801b0276226a017c0010016227c01786ad114500be005889f005a220c022889b1116207c4518897005e003442f4029845e) (ReplayFast.packedGroup 5 0x402b8663002a0064007831d0d5a2cd440187bb0042004c5288036808f000402b8045002a00645328040802f0cdc00b404580321964003c045000d010602b8021002600de01b8004807b0edc1d880a8801f015c0108013002a00640078037000a00ee01e80008067006400a856b00ae17fc35686550b7a1edc3ee87fd1aee06946a2400f80ae00840098015003200cc01d8003006e00040768061118206fc1498155001e051a01dc07b009100ce02b80210026005400c8037005225fc4608659009e000402680ec802b00640058047037e019c00a805100ae198c2e386550042004c001822f044a00ec4c480650cc2000407382f300d615a4019805d0081019e02b80210176016c19b800b040a014400182ff002e00a61028028804b0c4401281e880c3068400c405b8016269a026c2f31971010600c8531188e1502014c02915b900e624e849f128900ce019800f091100de1178260803f183c037865c803300dc4ce80191176000c43c800b133624b4425805700021ab400640198032002c00d8037133a14144cd8103121a08bc13089850002252c2b883cf00ae198c35681a71a660c240fa40198016006c01b899d0a0a266c081890d125a212c14082870532007c184831f11e619a40018879045e09844c280011296015c2b8849f00321ab41af821f058a1904133844b00e21c5200fc00b003600dc4ce899b02062434535804d00821f3c57282d9003e23cc06d8039199e0e44000803f1a8d0136005800310f2006c01b899d0a0a28ac169897900ee0c744c280670cc6015a021c01b066e1aec17f800302c2005a01bc103121a1aec19b868f020624344c286bb0086001c0018879093a0cdc005899b003624b442584cb005202fc3468057009a294c00080170bfe039c2c8816112960d24037885b15be23cc3d1870f0f1a0c443a98036809b040c48683370d761a3402b800310f2010c0038029017e132c4c2801b125a212c0f982ad12960e4c1a4806f11e60c44000885b0f461e6c3a98713139200de02680368087040c048890c8083074c0e387ce805b0c7c013ca6b0301005e1688a610376009c03e4013802622a400b832d0112242402d8043000202ec016890d02ae025448081e31af900b600b832d002605a4184805711520004016891301760be413780e1127a240414081e3036a164410a401380b6006c0168913017623f4417805700021ab4009402d802e0cb40168225031d00b6106890d005a240448480010a62016c0738017065a080c00080570176032447082c5156e0984454402d921a016c02b8017065a02ec000890911f603243e688e10e96080c0cf40178002)) (q (ReplayFast.packedGroup 4 0x1f9c4ee87310046017c1e788748043001400b801b000201b41af8ae50189003600086ad0026245c41a800d10d9005e00180158002004c0058058800b004c002822f002d004e009822f0499004600a808c800f0044003401f831a001a00ec159000d006649b8006802f120c00340158bca001a009c585000d003e0108012800f006c00c801500ae007401d80570042004c1178015003a0a4c00c81bf03ee003c2de800300ca03b411282f3000e082c4a880170055007602b80210026005400c8005003a195433186ad045e00040198a2311fe0d2402a803f0189007600280570042004c0078015003208bc001800101da14c42b5801d044a00dc13283bb0466009c06d802d059e262c18487f1018a23ec1e780e7058a0d7c3e68d6f0ea6078c5fe81e8803b006400a80570042004c11780010ad614c400180ed0b7a0114003802f07561ba425080530f6e1efc4c58843124a1d34370802b0106010c05f801d003e018c23b80c508d61354012402f800e011400c80570042004c11780010a62000c076800f002a254441a8917128e00ac01c8467008602fc1a4801f018a19b4162802f0fd21d440fe803c806f254419b81d714560d643d7402b80ae00840148012801f003c01b80570042004c00183d5008207dc076809105e600aa01bc047001f) (q (ReplayFast.packedGroup 2 0x140fb81eb01da006c1798293002a03dc39389d50436031418f80130052081400880490096001c5308019001201f2009c001002600c200ac01306ee254401a83370022012c00c839c8017003400a800b066e016a005c00b003900360018001000a005c2b986ad0bfe003401081b5003e1704149861f0fba) (ReplayFast.packedGroup 0 0x2b800f00ae000c000800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461966 : (runProg 6 (evenMask 217) (s2461966,get4 s2461966 0) p2461966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h48 h90 h92 h123 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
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
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461966 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,(R u101 Z1890 101),Z2813⟩,⟨⟨(R u71 Z327 71),(R Z3959 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1182,Z2156,Z3183⟩,⟨⟨Z554,Z4067,Z554,Z554⟩,(R (R Z1495 u89 89) u125 125),Z2378,Z3433⟩,⟨⟨Z775,(R Z4139 u127 127),Z775,Z775⟩,Z1623,Z2685,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3898,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1028,Z1931,Z2882⟩,⟨⟨(R u71 Z368 71),Z3978,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1202,Z2238,(R Z3232 u59 59)⟩,⟨⟨(R Z621 u5 5),Z4085,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1528,Z2479,Z3501⟩,⟨⟨Z808,(R Z4158 u115 115),Z808,Z808⟩,(R u101 (R u65 Z1692 65) 101),(R u37 Z2719 37),Z3722⟩⟩,⟨⟨⟨Z154,Z3922,Z154,Z154⟩,Z1083,(R u101 (R u71 Z1988 71) 101),(R u57 Z2916 57)⟩,⟨⟨Z455,Z3997,Z455,Z455⟩,Z1231,(R u37 Z2287 37),Z3306⟩,⟨⟨Z691,Z4103,Z691,Z691⟩,(R u90 Z1544 90),Z2563,Z3572⟩,⟨Z880,Z1753,Z2768,Z3783⟩⟩,⟨⟨⟨Z261,Z3940,Z261,Z261⟩,Z1128,Z2059,(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨(R u27 Z496 27),Z4050,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u27 Z1349 27),Z2359,Z3337⟩,⟨⟨(R u71 Z733 71),Z4120,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1568,(R Z2616 u59 59),Z3619⟩,⟨Z913,Z1844,Z2794,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,Z996,(R u101 Z1896 101),Z2829⟩,⟨⟨(R u71 Z332 71),Z3965,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1187,(R (R Z2166 u105 105) u122 122),Z3204⟩,⟨⟨Z570,(R Z4071 u107 107),Z570,Z570⟩,Z1500,Z2394,Z3439⟩,⟨⟨Z788,(R Z4143 u107 107),Z788,Z788⟩,Z1630,Z2689,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3902,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1049 u5 5),(R u101 Z1936 101),Z2896⟩,⟨⟨(R u1 Z389 1),Z3984,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1213,(R u124 Z2263 124),(R Z3237 u59 59)⟩,⟨⟨(R Z646 u69 69),(R Z4089 u48 48),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u90 Z1532 90),Z2484,Z3509⟩,⟨⟨(R u1 Z830 1),(R Z4164 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,Z1724,(R (R Z2748 u113 113) u125 125),Z3752⟩⟩,⟨⟨⟨Z158,(R Z3926 u48 48),Z158,Z158⟩,Z1102,Z2011,(R u57 Z2924 57)⟩,⟨⟨Z470,Z4003,Z470,Z470⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2325 u105 105) u125 125),Z3310⟩,⟨⟨Z701,(R Z4107 u48 48),Z701,Z701⟩,Z1553,Z2567,Z3578⟩,⟨Z894,Z1761,Z2772,Z3789⟩⟩,⟨⟨⟨Z290,Z3946,Z290,Z290⟩,(R u7 Z1141 7),(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨⟨(R u27 Z509 27),Z4054,(R u27 Z509 27),(R u27 Z509 27)⟩,(R (R u27 Z1365 27) u59 59),Z2366,Z3352⟩,⟨⟨(R u71 Z745 71),Z4124,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1577,Z2647,Z3645⟩,⟨Z924,Z1862,Z2799,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1009,(R u101 (R Z1904 u69 69) 101),Z2862⟩,⟨⟨(R u7 Z340 7),Z3969,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1194,(R Z2191 u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z587,Z4075,Z587,Z587⟩,Z1508,(R Z2406 u48 48),Z3452⟩,⟨⟨Z797,(R (R Z4148 u48 48) u115 115),Z797,Z797⟩,(R Z1654 u92 92),(R u124 Z2693 124),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3910,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1067,(R u101 Z1940 101),Z2900⟩,⟨⟨(R u65 Z415 65),Z3988,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1221,Z2267,Z3273⟩,⟨⟨Z656,(R Z4093 u115 115),Z656,Z656⟩,Z1536,(R u57 Z2490 57),Z3515⟩,⟨(R u65 Z849 65),Z1729,Z2757,Z3757⟩⟩,⟨⟨⟨Z181,(R Z3930 u115 115),Z181,Z181⟩,Z1111,(R Z2033 u48 48),(R u57 Z2928 57)⟩,⟨⟨(R u90 Z478 90),Z4008,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2339,Z3322⟩,⟨⟨(R u7 Z707 7),Z4112,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u27 Z1558 27),Z2586,Z3593⟩,⟨Z903,Z1787,Z2781,Z3809⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3950,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1161 71),(R u57 Z2083 57),(R u57 Z3124 57)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4058 u48 48),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,(R u27 Z1400 27),Z2370,Z3385⟩,⟨⟨Z754,(R Z4130 u127 127),Z754,Z754⟩,(R (R Z1602 u91 91) u127 127),Z2653,Z3654⟩,⟨Z940,Z1867,Z2803,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3892,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1021 u92 92),(R u37 Z1909 37),Z2874⟩,⟨⟨(R u71 Z362 71),(R Z3973 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1198,Z2223,Z3220⟩,⟨⟨(R Z598 u92 92),Z4080,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1515,Z2474,Z3479⟩,⟨⟨Z802,(R Z4153 u115 115),Z802,Z802⟩,(R u37 (R u1 Z1666 1) 37),(R u37 Z2706 37),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3918,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1076,(R u37 (R u7 Z1962 7) 37),Z2909⟩,⟨⟨Z444,(R Z3992 u48 48),Z444,Z444⟩,Z1226,Z2276,(R u124 Z3302 124)⟩,⟨⟨Z678,Z4099,Z678,Z678⟩,Z1540,(R u57 Z2503 57),Z3528⟩,⟨Z868,Z1734,Z2764,Z3776⟩⟩,⟨⟨⟨Z187,Z3936,Z187,Z187⟩,Z1123,Z2054,(R u57 Z2954 57)⟩,⟨⟨(R u90 Z485 90),(R Z4012 u115 115),(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),Z2349,Z3328⟩,⟨⟨(R u7 Z720 7),(R Z4116 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1563,(R Z2593 u122 122),Z3614⟩,⟨(R u90 Z907 90),Z1825,Z2790,Z3823⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3954,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1169 71),Z2140,Z3179⟩,⟨⟨Z548,Z4063,Z548,Z548⟩,Z1461,Z2374,Z3401⟩,⟨⟨Z764,Z4134,Z764,Z764⟩,Z1609,Z2660,Z3663⟩,⟨Z971,(R u37 Z1879 37),Z2807,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,Z993,(R u101 Z1891 101),Z2815⟩,⟨⟨(R u71 Z328 71),Z3960,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1183,Z2158,Z3184⟩,⟨⟨Z557,Z4068,Z557,Z557⟩,(R (R Z1496 u89 89) u125 125),Z2380,Z3434⟩,⟨⟨(R Z780 u48 48),(R (R Z4140 u48 48) u107 107),(R Z780 u48 48),(R Z780 u48 48)⟩,Z1627,Z2686,Z3677⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1032,(R u101 Z1932 101),Z2884⟩,⟨⟨(R u71 Z369 71),(R Z3979 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1205,(R (R Z2249 u48 48) u60 60),(R Z3233 u59 59)⟩,⟨⟨Z631,Z4086,Z631,Z631⟩,Z1529,Z2481,Z3503⟩,⟨⟨Z809,(R Z4160 u115 115),Z809,Z809⟩,(R u101 (R u65 Z1698 65) 101),Z2722,Z3724⟩⟩,⟨⟨⟨Z155,(R Z3923 u107 107),Z155,Z155⟩,Z1087,(R u101 (R u71 Z1997 71) 101),(R u57 Z2917 57)⟩,⟨⟨Z458,(R Z3998 u127 127),Z458,Z458⟩,Z1232,(R u37 Z2291 37),(R u124 Z3307 124)⟩,⟨⟨Z694,Z4104,Z694,Z694⟩,(R u90 Z1545 90),Z2564,Z3574⟩,⟨Z883,Z1755,Z2769,Z3784⟩⟩,⟨⟨⟨Z264,Z3941,Z264,Z264⟩,Z1129,Z2060,(R u57 Z3106 57)⟩,⟨⟨Z497,Z4051,Z497,Z497⟩,(R u27 Z1355 27),Z2361,Z3338⟩,⟨⟨(R u71 Z736 71),Z4121,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1569,(R Z2618 u59 59),Z3620⟩,⟨Z917,Z1856,Z2795,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,Z997,(R u101 Z1898 101),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3966,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1189,(R (R Z2167 u105 105) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z571,(R Z4072 u48 48),Z571,Z571⟩,Z1502,Z2395,Z3446⟩,⟨⟨Z790,(R Z4145 u107 107),Z790,Z790⟩,Z1631,(R u124 Z2690 124),Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3907,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1051,(R u101 Z1937 101),Z2897⟩,⟨⟨(R u1 Z398 1),Z3985,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1215,Z2264,Z3264⟩,⟨⟨(R Z647 u69 69),(R Z4090 u48 48),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u90 Z1533 90),Z2485,Z3510⟩,⟨⟨Z833,(R Z4167 u127 127),Z833,Z833⟩,Z1726,Z2753,Z3754⟩⟩,⟨⟨⟨Z159,Z3927,Z159,Z159⟩,Z1103,Z2023,(R u57 Z2925 57)⟩,⟨⟨(R u90 Z472 90),Z4004,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u57 Z1253 57),Z2329,(R Z3314 u127 127)⟩,⟨⟨Z703,Z4108,Z703,Z703⟩,(R u27 Z1554 27),Z2579,Z3579⟩,⟨(R u90 Z895 90),Z1763,Z2773,Z3791⟩⟩,⟨⟨⟨Z293,Z3947,Z293,Z293⟩,(R u7 Z1145 7),(R u57 Z2074 57),(R u57 Z3116 57)⟩,⟨⟨(R u27 Z512 27),Z4055,(R u27 Z512 27),(R u27 Z512 27)⟩,(R (R u27 Z1366 27) u59 59),Z2367,Z3359⟩,⟨⟨(R u71 Z748 71),Z4125,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1581,Z2648,Z3651⟩,⟨(R u27 Z926 27),Z1863,Z2800,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1017 u92 92),(R u37 Z1906 37),Z2866⟩,⟨⟨(R u7 Z341 7),Z3970,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1195,(R Z2193 u59 59),(R Z3210 u122 122)⟩,⟨⟨(R Z595 u92 92),Z4077,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1509,Z2412,Z3458⟩,⟨⟨Z798,(R Z4149 u48 48),Z798,Z798⟩,(R Z1655 u92 92),(R Z2696 u115 115),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),(R u101 Z1941 101),Z2904⟩,⟨⟨(R u65 Z418 65),Z3989,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1222,(R u124 Z2268 124),Z3279⟩,⟨⟨Z663,(R Z4094 u115 115),Z663,Z663⟩,(R u90 Z1537 90),(R u57 Z2493 57),Z3519⟩,⟨(R (R Z859 u89 89) u113 113),Z1730,Z2758,Z3763⟩⟩,⟨⟨⟨Z183,Z3931,Z183,Z183⟩,Z1114,Z2048,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u90 Z480 90),(R Z4009 u107 107),(R u90 Z480 90),(R u90 Z480 90)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2346,Z3324⟩,⟨⟨(R u7 Z713 7),(R Z4113 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u27 Z1559 27),(R (R Z2588 u113 113) u122 122),Z3596⟩,⟨(R u90 Z904 90),(R (R Z1817 u107 107) u115 115),Z2783,Z3816⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3951,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1163 71),Z2117,Z3158⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4059,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,(R u27 Z1402 27),Z2371,Z3386⟩,⟨⟨Z758,(R Z4131 u127 127),Z758,Z758⟩,(R (R Z1604 u91 91) u127 127),Z2654,Z3656⟩,⟨Z944,Z1868,Z2804,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3895,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1022 u92 92),(R u37 Z1910 37),Z2875⟩,⟨⟨(R u71 Z365 71),Z3974,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1199,Z2225,Z3221⟩,⟨⟨Z602,Z4082,Z602,Z602⟩,Z1516,Z2475,Z3483⟩,⟨⟨Z803,Z4154,Z803,Z803⟩,(R u37 (R u1 Z1672 1) 37),(R u37 Z2710 37),Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1077,(R u37 (R u7 Z1971 7) 37),Z2910⟩,⟨⟨Z447,Z3993,Z447,Z447⟩,Z1227,(R u37 Z2278 37),(R u124 Z3303 124)⟩,⟨⟨Z684,Z4100,Z684,Z684⟩,Z1541,Z2511,Z3534⟩,⟨Z871,Z1749,Z2765,Z3778⟩⟩,⟨⟨⟨Z188,(R Z3937 u127 127),Z188,Z188⟩,Z1124,Z2055,(R u124 (R u123 Z3083 123) 124)⟩,⟨⟨(R u90 Z486 90),Z4013,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u27 Z1343 27),(R Z2351 u48 48),Z3330⟩,⟨⟨(R u7 Z722 7),(R Z4117 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u27 Z1564 27),Z2607,Z3615⟩,⟨(R u90 Z908 90),Z1839,Z2791,Z3825⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3955 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),Z2141,Z3180⟩,⟨⟨Z549,(R Z4064 u127 127),Z549,Z549⟩,Z1469,Z2375,Z3424⟩,⟨⟨Z769,(R Z4135 u115 115),Z769,Z769⟩,Z1611,Z2663,Z3665⟩,⟨Z973,(R u37 Z1880 37),Z2808,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,Z994,(R u101 Z1892 101),Z2817⟩,⟨⟨(R u71 Z330 71),Z3961,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1184,Z2161,Z3199⟩,⟨⟨Z567,Z4069,Z567,Z567⟩,(R Z1497 u125 125),Z2381,Z3436⟩,⟨⟨(R Z782 u48 48),(R Z4141 u107 107),(R Z782 u48 48),(R Z782 u48 48)⟩,Z1628,(R u124 Z2687 124),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3900,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1046 u5 5),(R u101 Z1933 101),Z2885⟩,⟨⟨(R u71 Z370 71),Z3980,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1206,(R u124 Z2261 124),(R Z3234 u59 59)⟩,⟨⟨Z635,(R Z4087 u107 107),Z635,Z635⟩,Z1530,Z2482,Z3505⟩,⟨⟨Z811,(R (R Z4161 u115 115) u127 127),Z811,Z811⟩,Z1712,(R u101 Z2729 101),Z3727⟩⟩,⟨⟨⟨Z156,(R Z3924 u107 107),Z156,Z156⟩,Z1094,(R u101 (R u71 Z1999 71) 101),(R u57 Z2918 57)⟩,⟨⟨Z467,Z4001,Z467,Z467⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2304 101),(R u124 Z3308 124)⟩,⟨⟨Z697,Z4105,Z697,Z697⟩,Z1546,Z2565,Z3575⟩,⟨(R Z885 u26 26),Z1758,Z2770,Z3786⟩⟩,⟨⟨⟨Z267,Z3944,Z267,Z267⟩,(R u7 Z1135 7),Z2061,(R u57 Z3110 57)⟩,⟨⟨(R u27 Z499 27),Z4052,(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R u27 Z1363 27) u59 59),Z2362,Z3339⟩,⟨⟨(R u71 Z739 71),(R Z4122 u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u27 Z1571 27),(R Z2619 u59 59),Z3635⟩,⟨(R u27 Z919 27),Z1859,Z2796,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,(R u101 Z1899 101),Z2859⟩,⟨⟨(R u7 Z338 7),Z3967,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1191,(R Z2169 u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z572,Z4073,Z572,Z572⟩,Z1503,Z2401,Z3449⟩,⟨⟨Z794,(R (R Z4146 u107 107) u127 127),Z794,Z794⟩,Z1632,(R u124 Z2691 124),Z3707⟩⟩,⟨⟨⟨Z88,Z3908,Z88,Z88⟩,Z1054,(R u101 Z1938 101),Z2898⟩,⟨⟨(R u1 Z405 1),Z3986,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1217,(R u124 Z2265 124),Z3266⟩,⟨⟨(R Z651 u69 69),Z4091,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1534,Z2486,Z3512⟩,⟨(R u65 Z840 65),Z1727,Z2754,Z3755⟩⟩,⟨⟨⟨Z161,Z3928,Z161,Z161⟩,Z1108,Z2027,(R u57 Z2926 57)⟩,⟨⟨Z473,Z4005,Z473,Z473⟩,(R u57 Z1254 57),Z2335,Z3319⟩,⟨⟨Z704,(R Z4109 u115 115),Z704,Z704⟩,Z1556,Z2580,Z3589⟩,⟨(R u90 Z899 90),Z1765,Z2776,Z3792⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3948,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u7 Z1148 7),(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨⟨Z515,Z4056,Z515,Z515⟩,(R (R u27 Z1367 27) u59 59),Z2368,Z3382⟩,⟨⟨(R u71 Z749 71),Z4128,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1582,Z2650,Z3652⟩,⟨(R u27 Z932 27),Z1865,Z2801,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3885,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1018 u92 92),(R u37 Z1907 37),Z2867⟩,⟨⟨(R u7 Z342 7),Z3971,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1196,(R Z2194 u59 59),Z3214⟩,⟨⟨(R Z596 u92 92),(R Z4078 u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1510,(R (R Z2434 u107 107) u127 127),Z3469⟩,⟨⟨Z800,(R Z4151 u48 48),Z800,Z800⟩,(R Z1657 u92 92),Z2700,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3915,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1073 u69 69),Z1957,Z2906⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3990,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1223,(R u124 Z2269 124),(R (R Z3289 u48 48) u60 60)⟩,⟨⟨Z665,Z4095,Z665,Z665⟩,(R u90 Z1538 90),(R u57 Z2497 57),Z3524⟩,⟨Z864,Z1731,Z2760,Z3773⟩⟩,⟨⟨⟨Z184,Z3932,Z184,Z184⟩,Z1115,Z2049,(R u57 Z2951 57)⟩,⟨⟨(R u90 Z482 90),(R Z4010 u48 48),(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2347,Z3325⟩,⟨⟨(R u7 Z714 7),Z4114,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u27 Z1560 27),(R (R Z2589 u113 113) u122 122),Z3610⟩,⟨(R u90 Z905 90),Z1818,Z2784,Z3820⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3952 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1165 71),Z2138,Z3174⟩,⟨⟨Z546,(R Z4060 u115 115),Z546,Z546⟩,Z1411,Z2372,Z3388⟩,⟨⟨Z759,(R Z4132 u107 107),Z759,Z759⟩,(R (R Z1605 u91 91) u127 127),Z2657,Z3658⟩,⟨(R (R Z969 u91 91) u115 115),Z1869,Z2805,Z3854⟩⟩⟩,⟨⟨⟨⟨Z61,Z3896,Z61,Z61⟩,Z1023,(R u37 Z1912 37),Z2880⟩,⟨⟨(R u71 Z366 71),(R Z3975 u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1200,Z2227,Z3225⟩,⟨⟨Z605,Z4083,Z605,Z605⟩,Z1520,Z2476,Z3495⟩,⟨⟨Z804,Z4156,Z804,Z804⟩,(R u37 (R u1 Z1677 1) 37),(R u37 Z2712 37),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1080,(R u37 (R u7 Z1973 7) 37),Z2911⟩,⟨⟨Z451,(R Z3994 u115 115),Z451,Z451⟩,Z1228,(R u37 Z2281 37),Z3304⟩,⟨⟨Z685,(R Z4101 u127 127),Z685,Z685⟩,Z1542,Z2541,Z3545⟩,⟨Z876,Z1750,Z2766,Z3780⟩⟩,⟨⟨⟨Z189,(R Z3938 u127 127),Z189,Z189⟩,Z1126,Z2056,(R u124 (R u123 Z3084 123) 124)⟩,⟨⟨Z488,Z4015,Z488,Z488⟩,(R u27 Z1344 27),Z2356,Z3334⟩,⟨⟨(R u7 Z723 7),(R Z4118 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u27 Z1565 27),Z2613,Z3616⟩,⟨Z909,Z1842,Z2792,Z3826⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3956,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),Z2142,Z3181⟩,⟨⟨Z551,Z4065,Z551,Z551⟩,Z1470,Z2376,Z3427⟩,⟨⟨Z770,Z4136,Z770,Z770⟩,Z1615,Z2666,Z3666⟩,⟨Z976,(R u37 (R Z1888 u5 5) 37),Z2810,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,Z995,(R u101 Z1895 101),Z2824⟩,⟨⟨(R u71 Z331 71),Z3964,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1186,(R (R Z2164 u105 105) u122 122),Z3200⟩,⟨⟨Z569,Z4070,Z569,Z569⟩,(R (R Z1498 u89 89) u125 125),Z2382,Z3437⟩,⟨⟨Z787,(R (R Z4142 u107 107) u115 115),Z787,Z787⟩,Z1629,(R u124 Z2688 124),Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3901,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1047 u5 5),(R u101 Z1934 101),Z2888⟩,⟨⟨Z387,Z3983,Z387,Z387⟩,Z1210,Z2262,(R Z3236 u59 59)⟩,⟨⟨Z644,(R Z4088 u107 107),Z644,Z644⟩,(R u90 Z1531 90),Z2483,Z3508⟩,⟨⟨(R u1 Z823 1),Z4163,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1723,(R u101 Z2736 101),Z3746⟩⟩,⟨⟨⟨Z157,(R Z3925 u48 48),Z157,Z157⟩,Z1098,(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u90 Z469 90),Z4002,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u57 (R u27 Z1250 27) 57),(R u101 Z2311 101),(R u124 Z3309 124)⟩,⟨⟨Z699,(R Z4106 u107 107),Z699,Z699⟩,Z1550,Z2566,Z3577⟩,⟨(R u90 Z892 90),Z1760,Z2771,Z3787⟩⟩,⟨⟨⟨Z287,Z3945,Z287,Z287⟩,(R u7 Z1139 7),(R u57 Z2067 57),(R u57 Z3111 57)⟩,⟨⟨(R u27 Z503 27),Z4053,(R u27 Z503 27),(R u27 Z503 27)⟩,(R (R u27 Z1364 27) u59 59),Z2365,Z3341⟩,⟨⟨(R u71 Z740 71),(R Z4123 u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u27 Z1572 27),(R Z2620 u59 59),Z3644⟩,⟨(R u27 Z922 27),Z1860,Z2797,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1008,(R u101 Z1901 101),Z2861⟩,⟨⟨(R u7 Z339 7),Z3968,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1193,Z2188,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z583,(R Z4074 u115 115),Z583,Z583⟩,Z1504,(R Z2404 u48 48),Z3451⟩,⟨⟨Z796,(R Z4147 u48 48),Z796,Z796⟩,Z1647,Z2692,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3909,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1058,(R u101 Z1939 101),Z2899⟩,⟨⟨Z410,Z3987,Z410,Z410⟩,Z1219,(R u124 Z2266 124),Z3268⟩,⟨⟨Z652,Z4092,Z652,Z652⟩,Z1535,Z2487,Z3514⟩,⟨(R u65 Z843 65),Z1728,Z2755,Z3756⟩⟩,⟨⟨⟨Z163,(R Z3929 u115 115),Z163,Z163⟩,Z1109,Z2030,(R u57 Z2927 57)⟩,⟨⟨(R u90 Z476 90),Z4007,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u90 Z1331 90),Z2336,Z3321⟩,⟨⟨Z705,Z4110,Z705,Z705⟩,Z1557,Z2583,Z3591⟩,⟨(R u90 Z901 90),Z1773,Z2780,Z3805⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3949,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1158 71),(R u57 Z2080 57),(R u57 Z3123 57)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4057 u107 107),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,(R u27 Z1399 27),Z2369,Z3384⟩,⟨⟨(R u71 Z751 71),Z4129,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1601 u91 91) u127 127),Z2651,Z3653⟩,⟨(R u27 Z935 27),Z1866,Z2802,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1020 u92 92),(R u37 Z1908 37),Z2869⟩,⟨⟨(R u7 Z344 7),(R Z3972 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1197,(R Z2195 u59 59),Z3219⟩,⟨⟨(R Z597 u92 92),Z4079,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1514,Z2465,Z3477⟩,⟨⟨Z801,(R (R Z4152 u48 48) u127 127),Z801,Z801⟩,(R Z1658 u92 92),(R u37 Z2703 37),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3916,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1075 u69 69),Z1958,Z2907⟩,⟨⟨Z440,(R Z3991 u107 107),Z440,Z440⟩,Z1225,(R Z2271 u107 107),(R u124 Z3301 124)⟩,⟨⟨Z675,Z4096,Z675,Z675⟩,(R u90 Z1539 90),(R u57 Z2499 57),Z3525⟩,⟨Z865,Z1732,Z2762,Z3775⟩⟩,⟨⟨⟨Z186,Z3935,Z186,Z186⟩,Z1117,Z2051,(R u57 Z2952 57)⟩,⟨⟨(R u90 Z483 90),Z4011,(R u90 Z483 90),(R u90 Z483 90)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2348,Z3327⟩,⟨⟨(R u7 Z716 7),Z4115,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1562,(R (R Z2591 u113 113) u122 122),Z3613⟩,⟨Z906,Z1819,Z2788,Z3821⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3953 u48 48),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1167 71),Z2139,Z3178⟩,⟨⟨Z547,Z4061,Z547,Z547⟩,Z1447,Z2373,Z3390⟩,⟨⟨Z761,(R Z4133 u48 48),Z761,Z761⟩,Z1606,Z2659,Z3660⟩,⟨Z970,(R u37 Z1873 37),Z2806,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3897,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1025,(R u37 Z1913 37),Z2881⟩,⟨⟨(R u71 Z367 71),Z3976,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1201,Z2232,Z3231⟩,⟨⟨Z609,Z4084,Z609,Z609⟩,(R u90 Z1527 90),Z2477,Z3500⟩,⟨⟨Z806,(R Z4157 u127 127),Z806,Z806⟩,(R u37 (R u1 Z1678 1) 37),(R u37 Z2716 37),Z3721⟩⟩,⟨⟨⟨Z141,Z3921,Z141,Z141⟩,Z1082,(R u37 (R u7 Z1974 7) 37),(R u57 Z2915 57)⟩,⟨⟨Z453,Z3995,Z453,Z453⟩,Z1229,(R u37 Z2285 37),Z3305⟩,⟨⟨Z690,(R Z4102 u127 127),Z690,Z690⟩,(R u90 Z1543 90),Z2562,Z3551⟩,⟨Z877,Z1752,Z2767,Z3782⟩⟩,⟨⟨⟨Z190,Z3939,Z190,Z190⟩,Z1127,Z2057,(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨Z493,(R Z4016 u127 127),Z493,Z493⟩,(R u27 Z1346 27),Z2358,Z3335⟩,⟨⟨(R u7 Z725 7),(R Z4119 u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u27 Z1566 27),(R Z2615 u59 59),Z3617⟩,⟨(R u90 Z910 90),Z1843,Z2793,Z3827⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3958,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1175 71),Z2143,Z3182⟩,⟨⟨Z553,Z4066,Z553,Z553⟩,Z1473,Z2377,Z3432⟩,⟨⟨Z772,Z4138,Z772,Z772⟩,Z1617,(R u124 Z2684 124),Z3668⟩,⟨Z991,(R u101 Z1889 101),Z2811,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461966 ok2461966)
