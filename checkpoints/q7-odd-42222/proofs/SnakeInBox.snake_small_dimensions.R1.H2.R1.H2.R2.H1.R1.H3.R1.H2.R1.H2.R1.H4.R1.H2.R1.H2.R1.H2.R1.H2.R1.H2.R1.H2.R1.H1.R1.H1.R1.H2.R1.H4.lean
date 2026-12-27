import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (node (lf 88521223381137) (lf 116560715481146) (lf 88521223381137) (lf 88521223381137)) (lf 68723570810925) (lf 68725718556749)) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 100617059377319) (lf 138552693194836) (lf 100617059377319) (lf 100617059377319)) (lf 869298094524989600) (lf 130857454854310)) (node (node (lf 46732801122309) (lf 12886007872) (lf 46732801122309) (lf 46732801122309)) (lf 7449485359) (lf 5436448837) (lf 1957999)) (node (node (lf 10404369013426501148690) (lf 109962437656616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015642742935) (lf 118761685827734) (lf 17114710206))) (node (node (node (lf 4630585349) (lf 3473717) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 125357211287616) (lf 11476983971) (lf 11476983971)) (lf 106115557073053) (lf 123709890863261)) (node (node (lf 9961593105864873607174) (lf 3408231) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920940888539839889416) (lf 17047519332) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 97926681079912863791333380) (lf 7047258185)) (node (node (lf 17044108140563) (lf 16912449543) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 663631) (lf 1007735)) (node (node (lf 85837127663780156267462668) (lf 13087637548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115288703145) (lf 66526426865737) (lf 3260675))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 15435874371) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405495) (lf 123709890961617)) (node (node (lf 11879456909) (lf 3539315) (lf 11879456909) (lf 11879456909)) (lf 8560118009301034107016) (lf 127008023060679) (lf 136904835899561)) (node (node (lf 6715326495144419672198) (lf 117657945423896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 864788446912512144) (lf 941365585509941392) (lf 2072789)) (node (node (lf 2214846487) (lf 13087703092) (lf 2214846487) (lf 2214846487)) (lf 67624059232283) (lf 136903762043033) (lf 3178765))) (node (node (node (lf 79790579942186610048679940) (lf 3244363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 14227767375) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7084410014100092207262) (lf 13134568226422340206628)) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (lf 90673421238059478307651620) (lf 114912455598217) (lf 8389501029)) (node (node (lf 119307280507017) (lf 10469629980) (lf 119307280507017) (lf 119307280507017)) (lf 101716973625493) (lf 12544200349672429731860) (lf 16712016057)) (node (node (lf 18144022470681) (lf 12214460470) (lf 18144022470681) (lf 18144022470681)) (lf 35738222026797) (lf 6241869851) (lf 3473689)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 126456320278586) (lf 123705863938193) (lf 123705863938193)) (lf 106115557187765) (lf 105180088500219139439820828)) (node (node (lf 9887797112474236461060) (lf 3211615) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 127005338427555) (lf 126458199326806) (lf 127005338427555) (lf 127005338427555)) (lf 811075) (lf 1908841)) (node (node (lf 99516339626131) (lf 1105999) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 7315628109) (lf 140203773452463)) (node (node (lf 120407060603027) (lf 117659019165736) (lf 120407060603027) (lf 120407060603027)) (lf 101167352037526) (lf 48934106603593) (lf 1024097))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 55528088969251) (lf 17047224384) (lf 55528088969251) (lf 55528088969251)) (lf 139100905906333) (lf 139103053652125)) (node (node (lf 1302663) (lf 3441003) (lf 1302663) (lf 1302663)) (node (lf 92919941079177) (lf 138555109113976) (lf 92919941079177) (lf 92919941079177)) (lf 125907571875973) (lf 57731139051561)) (node (node (lf 47832447000599) (lf 85772107743256) (lf 47832447000599) (lf 47832447000599)) (lf 3288703017) (lf 1712335) (lf 1007715)) (node (node (lf 121506840682651) (lf 116559775957036) (lf 121506840682651) (lf 121506840682651)) (lf 106115288604825) (lf 53332287234073) (lf 3350935))) (node (node (node (lf 581639) (lf 3195205) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 16913031292) (lf 99517413499043) (lf 99517413499043)) (lf 106115691372719) (lf 123709555343520)) (node (node (lf 14026940553) (lf 3408249) (lf 14026940553) (lf 14026940553)) (lf 58827831877675) (lf 1646665) (lf 1117020816129425576)) (node (node (lf 13745439023113) (lf 136349643374616) (lf 13745439023113) (lf 13745439023113)) (lf 3557187603) (lf 5704933395) (lf 1745077)) (node (node (lf 4228112411) (lf 116560312827956) (lf 4228112411) (lf 4228112411)) (lf 94905178124558541550600218) (lf 119311307448473) (lf 3162383))) (node (node (node (lf 92918464454789) (lf 3244369) (lf 92918464454789) (lf 92918464454789)) (node (lf 56627600613411) (lf 15301640271) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421881) (lf 1062977070777794724)) (node (node (lf 29139004465171) (lf 10469212167) (lf 29139004465171) (lf 29139004465171)) (lf 130303739125925) (lf 8560262142083443769540) (lf 8389500973)) (node (node (lf 7969714099905612644488) (lf 123155772080156) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 990910679573102740) (lf 8255266875)) (node (node (lf 35736342732825) (lf 123157516910646) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504349) (lf 14832853147) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 12885450816) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665325) (lf 123709890977949)) (node (node (lf 112711552868493) (lf 3514795) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486285992611741450374) (lf 125359358771296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734412161093) (lf 57731273498665)) (node (node (lf 99516071190661) (lf 14362001415) (lf 99516071190661) (lf 99516071190661)) (lf 16040468655) (lf 15906513101) (lf 909421)) (node (node (lf 981871590655615122) (lf 136350717116456) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974297) (lf 66526963769431) (lf 991297))) (node (node (node (lf 13221568645) (lf 3522871) (lf 13221568645) (lf 13221568645)) (node (lf 24741763391493) (lf 14227767363) (lf 24741763391493) (lf 24741763391493)) (lf 1564735) (lf 53332690001951)) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (lf 128104984289445) (lf 8412634141899923931268) (lf 66527500509225)) (node (node (lf 84023517438318590189256710) (lf 100065759117336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318524526761) (lf 6510223433) (lf 811059)) (node (node (lf 6936696433977169445004) (lf 126455380754476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7084382990303170461848) (lf 119311441764553) (lf 3490053))) (node (node (node (lf 1630343) (lf 3227975) (lf 1630343) (lf 1630343)) (node (lf 125905692598437) (lf 116561655005256) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117023) (lf 6778806307)) (node (node (lf 7674638256168252833928) (lf 3539321) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994736874783114616866) (lf 99135754527527676485877828) (lf 109412288176133265261609002)) (node (node (lf 10330573011789929414664) (lf 94568469331996) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1482805) (lf 51132995625029) (lf 8121147447)) (node (node (lf 6375858207) (lf 136351522422836) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 136904298930329) (lf 3293455))) (node (node (node (lf 110512261111941) (lf 3473749) (lf 110512261111941) (lf 110512261111941)) (node (lf 30239724199971) (lf 16913129596) (lf 30239724199971) (lf 30239724199971)) (lf 106115691389089) (lf 108202919607636519910162470)) (node (node (lf 29139004497941) (lf 11543830572) (lf 29139004497941) (lf 29139004497941)) (lf 130303739076749) (lf 8560262142083443769480) (lf 59930162339885)) (node (node (lf 7969822190145161560200) (lf 138548935098396) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579116744491030) (lf 103367511432038939215151126) (lf 14020088513050138345532)) (node (node (lf 53330676293657) (lf 138550679928886) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860061) (lf 53332555816989) (lf 3440925)))) (node (node (node (node (lf 1089541) (lf 3522861) (lf 1089541) (lf 1089541)) (node (lf 6644129827) (lf 13893107776) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 123709890928845)) (node (node (lf 918828891648401540) (lf 3457381) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 57727649128487) (lf 17047486560) (lf 57727649128487) (lf 57727649128487)) (lf 55530236715013) (lf 66527500755017)) (node (node (lf 117108525670533) (lf 15301640199) (lf 117108525670533) (lf 117108525670533)) (lf 12819226791) (lf 15906611405) (lf 909361)) (node (node (lf 51129237069845) (lf 100067101294636) (lf 51129237069845) (lf 51129237069845)) (lf 136902151184567) (lf 66526426882073) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3473723) (lf 11074183301) (lf 11074183301)) (node (lf 55528088969221) (lf 15033172035) (lf 55528088969221) (lf 55528088969221)) (lf 35738356211743) (lf 53332690051153)) (node (node (lf 5435957257) (lf 3359091) (lf 5435957257) (lf 5435957257)) (lf 8560118009301034123428) (lf 56630687899719) (lf 136904835915977)) (node (node (lf 118208171548823) (lf 13087473688) (lf 118208171548823) (lf 118208171548823)) (lf 97318390276241) (lf 114912724066449) (lf 2040037)) (node (node (lf 8117414155484147122316) (lf 100067638165556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9150449853405433495704) (lf 136904298930391) (lf 3211529))) (node (node (node (lf 40134925950981) (lf 3457353) (lf 40134925950981) (lf 40134925950981)) (node (lf 99517413499013) (lf 126457259802696) (lf 99517413499013) (lf 99517413499013)) (lf 140200551866543) (lf 59930162520101)) (node (node (lf 82814444134824463330082835) (lf 3391869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 95669055742114) (lf 128107132035271) (lf 7315742765)) (node (node (lf 119307280507029) (lf 105563585773596) (lf 119307280507029) (lf 119307280507029)) (lf 1387141674136125460) (lf 51133264076821) (lf 13798705064517816729654)) (node (node (lf 10671579287) (lf 105565330604086) (lf 10671579287) (lf 10671579287)) (lf 103366643761306) (lf 9150562459341049888920) (lf 3277079))) (node (node (node (lf 110512261243017) (lf 3408215) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811084653856798556166) (lf 123159530176596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 869299194305118384) (lf 131407277777063)) (node (node (lf 46732801155093) (lf 12214919222) (lf 46732801155093) (lf 46732801155093)) (lf 8707709974640019669132) (lf 1679555) (lf 130307497500845)) (node (node (lf 50031738724379) (lf 100066832859176) (lf 50031738724379) (lf 50031738724379)) (lf 11437512784544503480342) (lf 119311441649815) (lf 2089198)) (node (node (lf 123705863954589) (lf 13087752250) (lf 123705863954589) (lf 123705863954589)) (lf 35738221912093) (lf 53332555767885) (lf 3277089))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677893785) (lf 117660227125306) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810909) (lf 51132995575837)) (node (node (lf 24740957921293) (lf 3244381) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005338443943) (lf 17047388244) (lf 127005338443943) (lf 127005338443943)) (lf 565315) (lf 127558852591782)) (node (node (lf 86321931657363) (lf 1597575) (lf 86321931657363) (lf 86321931657363)) (lf 3154468903) (lf 6241787981) (lf 7449960551)) (node (node (lf 102815008792731) (lf 11274936360) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 14430027926) (lf 1024121))) (node (node (node (lf 4630618117) (lf 3506485) (lf 4630618117) (lf 4630618117)) (node (lf 93469629776035) (lf 126456722931776) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 139103322218653)) (node (node (lf 1187975) (lf 3457383) (lf 1187975) (lf 1187975)) (node (lf 10920940892388331929608) (lf 136354877866086) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 97926681115943859833552900) (lf 7047258153)) (node (node (lf 30238247673875) (lf 16912539772) (lf 30238247673875) (lf 30238247673875)) (lf 3288719401) (lf 647239) (lf 974947)) (node (node (lf 85837127663781805736230924) (lf 109962706092076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288703129) (lf 48933972287513) (lf 3285391))) (node (node (node (lf 73735) (lf 3440961) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 16643981379) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 123709823844560)) (node (node (lf 14026940557) (lf 3228023) (lf 14026940557) (lf 14026940557)) (lf 1400875) (lf 7896134315035445444742) (lf 128108474212521)) (node (node (lf 7895918115861830975622) (lf 123155503644696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691421747) (lf 1008921229322190992) (lf 2072757)) (node (node (lf 4228128799) (lf 109963242962996) (lf 4228128799) (lf 4228128799)) (lf 94902964506261946789871642) (lf 123709622493385) (lf 3195149))) (node (node (node (lf 79791760533807327459983364) (lf 3260747) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113757855876) (lf 14228774996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9371810785588483047582) (lf 13134550210374361710628)) (node (node (lf 15944596496403) (lf 3539325) (lf 15944596496403) (lf 15944596496403)) (lf 90673421238057828838834188) (lf 128106595131529) (lf 7315693645)) (node (node (lf 101715094446217) (lf 13892812828) (lf 101715094446217) (lf 101715094446217)) (lf 12416622757) (lf 12544182333624451366932) (lf 16711884985)) (node (node (lf 53328528793629) (lf 13893025846) (lf 53328528793629) (lf 53328528793629)) (lf 35738222026781) (lf 8255168603) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 136351925076026) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187757) (lf 105181121531399715726917660)) (node (node (lf 9887797121270329483268) (lf 3318163) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 127005875298467) (lf 136353804124246) (lf 127005875298467) (lf 127005875298467)) (lf 1614019) (lf 7047274597)) (node (node (lf 86321931657349) (lf 1695879) (lf 86321931657349) (lf 86321931657349)) (lf 11879702699) (lf 6241755149) (lf 139654017630414)) (node (node (lf 120409073885339) (lf 123156577386536) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552431766) (lf 66526426882133) (lf 1024065))) (node (node (node (lf 78582687194285503361908741) (lf 3424567) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 55528357404707) (lf 13422362691) (lf 55528357404707) (lf 55528357404707)) (lf 9298023808194401697964) (lf 9298167940976811344076)) (node (node (lf 1433735) (lf 3211631) (lf 1433735) (lf 1433735)) (node (lf 128104447402149) (lf 17047683192) (lf 128104447402149) (lf 128104447402149)) (lf 117111747289221) (lf 8121032777)) (node (node (lf 47832446984211) (lf 92369177608216) (lf 47832446984211) (lf 47832446984211)) (lf 4362477613) (lf 1695943) (lf 1007699)) (node (node (lf 103914386186389) (lf 117659287601196) (lf 103914386186389) (lf 103914386186389)) (lf 136902151184553) (lf 66526963769369) (lf 3416479))) (node (node (node (lf 1122439) (lf 3227973) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 2080835) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372703) (lf 1013430876934635680)) (node (node (lf 11879587985) (lf 3449251) (lf 11879587985) (lf 11879587985)) (lf 32438747488291) (lf 40136939708425) (lf 1049465172316979368)) (node (node (lf 18143619768329) (lf 138548666662936) (lf 18143619768329) (lf 18143619768329)) (lf 3959873587) (lf 6107619411) (lf 1135043460841767092)) (node (node (lf 6375596059) (lf 117659824472116) (lf 6375596059) (lf 6375596059)) (lf 94905178115550791936065562) (lf 136903762026649) (lf 3211535))) (node (node (node (lf 110510650499205) (lf 3375445) (lf 110510650499205) (lf 110510650499205)) (node (lf 30239724216359) (lf 16643981391) (lf 30239724216359) (lf 30239724216359)) (lf 106115691421873) (lf 1892455)) (node (node (lf 46731190509587) (lf 10470088732) (lf 46731190509587) (lf 46731190509587)) (lf 130303739125901) (lf 7969930299079227113608) (lf 7315497005)) (node (node (lf 7969822190145161576596) (lf 125354795368476) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307680295) (lf 1761367) (lf 8255135803)) (node (node (lf 53328528777241) (lf 125356540198966) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860085) (lf 14765744282) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 13087801408) (lf 123708011454609) (lf 123708011454609)) (lf 103916399665309) (lf 139103053766869)) (node (node (lf 95118293049477) (lf 3375461) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322024707295297670) (lf 126458870415456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55530505183301) (lf 8121032807)) (node (node (lf 117108257235077) (lf 14362402902) (lf 117108257235077) (lf 117108257235077)) (lf 11745452199) (lf 14027432077) (lf 7449976913)) (node (node (lf 981886983952621714) (lf 138549740404776) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614297269) (lf 53332287348761) (lf 8120967233))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 55528357437477) (lf 14228676692) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244535) (lf 12913153249393756454942)) (node (node (lf 1140957193) (lf 3457393) (lf 1140957193) (lf 1140957193)) (lf 101716168319113) (lf 8412670170696942895236) (lf 136904835916005)) (node (node (lf 100615582834835) (lf 102264782405656) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783085) (lf 5436416017) (lf 679987)) (node (node (lf 8117288054694580748428) (lf 136350985551916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9150449853405433594024) (lf 136903762043093) (lf 3514795))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 99517145063557) (lf 117661166649416) (lf 99517145063557) (lf 99517145063557)) (lf 105015911309487) (lf 7181492323)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (lf 10994736881380318609451) (lf 99135754527523827993837576) (lf 1941613)) (node (node (lf 10330573015638421454856) (lf 98966515908636) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 33538661720085) (lf 51132995624981) (lf 7986798679)) (node (node (lf 10805829787) (lf 138550545711156) (lf 10805829787) (lf 10805829787)) (lf 104466222637226) (lf 136903761928345) (lf 3326223))) (node (node (node (lf 92919001391241) (lf 3490133) (lf 92919001391241) (lf 92919001391241)) (node (lf 56628540137507) (lf 2080847) (lf 56628540137507) (lf 56628540137507)) (lf 106115691323553) (lf 108203214755541699262988326)) (node (node (lf 46731190542357) (lf 12080021511) (lf 46731190542357) (lf 46731190542357)) (lf 6936768500368374268044) (lf 8560262142083443753096) (lf 68726792233005)) (node (node (lf 1269787) (lf 17046929436) (lf 1269787) (lf 1269787)) (lf 11437512784544503578662) (lf 103367511405016791359471638) (lf 16980484317)) (node (node (lf 87046201075363972919820304) (lf 17047142454) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738221977645) (lf 68725718605909) (lf 3490077)))) (node (node (node (node (lf 872488965) (lf 3375413) (lf 872488965) (lf 872488965)) (node (lf 87650737709102135901454371) (lf 116561118134336) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138605) (lf 139103322218709)) (node (node (lf 918828892453707908) (lf 3506533) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57727112241161) (lf 126459138850916) (lf 57727112241161) (lf 57727112241161)) (lf 55531042086981) (lf 66527500754985)) (node (node (lf 7822230218758660702340) (lf 15301927012) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452263) (lf 14832738445) (lf 893033)) (node (node (lf 51129505521677) (lf 102266124582956) (lf 51129505521677) (lf 51129505521677)) (lf 101717107875993) (lf 53332287332425) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3244349) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 15033983072) (lf 55528894341157) (lf 55528894341157)) (lf 34638576148527) (lf 53332690051105)) (node (node (lf 5436088337) (lf 3391859) (lf 5436088337) (lf 5436088337)) (lf 8560081976655523119240) (lf 98530627489893313900199942) (lf 136904835915945)) (node (node (lf 118209782161559) (lf 109961363914776) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766673) (lf 123709085556881) (lf 2040021)) (node (node (lf 8117414157133615890572) (lf 102266661453876) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9150449853405299277976) (lf 123709622509721) (lf 3227913))) (node (node (node (lf 22541666230281) (lf 3490121) (lf 22541666230281) (lf 22541666230281)) (node (lf 125905692565637) (lf 136352864600136) (lf 125905692565637) (lf 125905692565637)) (lf 140200551866527) (lf 55531981545509)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (lf 102266259734699) (lf 119310502125705) (lf 68726792478821)) (node (node (lf 88520954929289) (lf 10469531676) (lf 88520954929289) (lf 88520954929289)) (lf 1387137825643986964) (lf 48933972254741) (lf 2039929)) (node (node (lf 12819095707) (lf 12214362166) (lf 12819095707) (lf 12819095707)) (lf 104466155389082) (lf 9150593986187708924056) (lf 3375385))) (node (node (node (lf 7379382255801213173892) (lf 3473751) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811120685952352403462) (lf 125358553464916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 869299194305118368) (lf 128108608413863)) (node (node (lf 29139004465157) (lf 12482723847) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488437388) (lf 1794253) (lf 139104127393965)) (node (node (lf 32437673615379) (lf 102265856147496) (lf 32437673615379) (lf 32437673615379)) (lf 93696104730988573316399126) (lf 14497276102) (lf 17114710206)) (node (node (lf 106113677910169) (lf 109963645616186) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311917) (lf 68725987057749) (lf 3359011))))) (node (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 123705863938201) (lf 123157785346106) (lf 123705863938201) (lf 123705863938201)) (lf 68723570745373) (lf 68725718556701)) (node (node (lf 24740957888517) (lf 3277149) (lf 24740957888517) (lf 24740957888517)) (node (lf 127005875314855) (lf 123159664394326) (lf 127005875314855) (lf 127005875314855)) (lf 581699) (lf 1071984270166769830)) (node (node (lf 99516071190675) (lf 13422878792) (lf 99516071190675) (lf 99516071190675)) (lf 4228243499) (lf 6241755205) (lf 7449927727)) (node (node (lf 120407194837147) (lf 13892911144) (lf 120407194837147) (lf 120407194837147)) (lf 104465954168998) (lf 1777753) (lf 8389599329))) (node (node (node (lf 2483200005) (lf 3522869) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 136352327729216) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 139103053717709)) (node (node (lf 1302673) (lf 3506535) (lf 1302673) (lf 1302673)) (node (lf 10920940892388331913224) (lf 138553901154406) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 117111747322053) (lf 66527500738633)) (node (node (lf 47830433718291) (lf 2080775) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605737) (lf 778319) (lf 974931)) (node (node (lf 88521223397525) (lf 11543371820) (lf 88521223397525) (lf 88521223397525)) (lf 136902151184565) (lf 66526426865689) (lf 3293443))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 16644595832) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 123709823844512)) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (lf 32438747504683) (lf 8486430125394151096454) (lf 136904835670185)) (node (node (lf 7896026205551422750854) (lf 125354526933016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959857203) (lf 5839167571) (lf 1876181)) (node (node (lf 6375612447) (lf 12080242740) (lf 6375612447) (lf 6375612447)) (lf 94905178124558541550665770) (lf 136904298930389) (lf 3244301))) (node (node (node (lf 79791760605864921497911300) (lf 3293515) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 14362001487) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 13134568224772871192612)) (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (lf 90673421238059478307602444) (lf 128107668971721) (lf 7315693613)) (node (node (lf 119309428007061) (lf 116558702215196) (lf 119309428007061) (lf 119309428007061)) (lf 103915996881045) (lf 12544200348022960848916) (lf 136904768684216)) (node (node (lf 53328528793625) (lf 116560447045686) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311931) (lf 6376087579) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3506473) (lf 1204359) (lf 1204359)) (node (lf 106113677861009) (lf 138550948364346) (lf 106113677861009) (lf 106113677861009)) (lf 106115557187741) (lf 123709890978005)) (node (node (lf 95117487743109) (lf 3342687) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005875364007) (lf 138552827412566) (lf 127005875364007) (lf 127005875364007)) (lf 1630403) (lf 66527500755045)) (node (node (lf 99516339658901) (lf 14227767303) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 14027432133) (lf 131407076245678)) (node (node (lf 120409073868947) (lf 125355600674856) (lf 120409073868947) (lf 120409073868947)) (lf 104465886920854) (lf 48934106603545) (lf 8389402689))) (node (node (node (lf 10000343173) (lf 3473719) (lf 10000343173) (lf 10000343173)) (node (lf 55528894275619) (lf 13423370312) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401632412) (lf 9298154428528259072156)) (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (node (lf 97318121824393) (lf 17047715964) (lf 97318121824393) (lf 97318121824393)) (lf 8412670172896167502018) (lf 8121032745)) (node (node (lf 47832447049751) (lf 94568200896536) (lf 47832447049751) (lf 47832447049751)) (lf 4362477609) (lf 1958095) (lf 1007667)) (node (node (lf 121506572230797) (lf 123156845821996) (lf 121506572230797) (lf 121506572230797)) (lf 136902151184537) (lf 66526426767385) (lf 3449251))) (node (node (node (lf 1237127) (lf 3342661) (lf 1237127) (lf 1237127)) (node (lf 99517413531813) (lf 2080963) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117047) (lf 6913040483)) (node (node (lf 14027071633) (lf 3473785) (lf 14027071633) (lf 14027071633)) (lf 58827831894059) (lf 44535120437257) (lf 1117020815994978472)) (node (node (lf 48930482233353) (lf 17046896664) (lf 48930482233353) (lf 48930482233353)) (lf 3691405331) (lf 5839151123) (lf 8121147495)) (node (node (lf 4228112407) (lf 123157382692916) (lf 4228112407) (lf 4228112407)) (lf 94905178124557991190806554) (lf 136904298930377) (lf 3244303))) (node (node (node (lf 92919001325701) (lf 3391829) (lf 92919001325701) (lf 92919001325701)) (node (lf 56628003282983) (lf 16644694136) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421857) (lf 108203214782563847118798918)) (node (node (lf 46732801122323) (lf 11275395112) (lf 46732801122323) (lf 46732801122323)) (lf 130304007577765) (lf 8560226109437932765320) (lf 68726792429645)) (node (node (lf 7969822186296669536392) (lf 126454307012636) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307581975) (lf 48934106488855) (lf 2072701)) (node (node (lf 53330676293661) (lf 126456051843126) (lf 53330676293661) (lf 53330676293661)) (lf 33539064438813) (lf 1810525) (lf 3326235)))) (node (node (node (node (lf 1597603) (lf 3440941) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 109964048269376) (lf 2617548835) (lf 2617548835)) (lf 103916399599773) (lf 121510733455517)) (node (node (lf 112710479093893) (lf 3391845) (lf 112710479093893) (lf 112710479093893)) (node (lf 1384489) (lf 136354475212896) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 7047274569)) (node (node (lf 117110136316053) (lf 15033171975) (lf 117110136316053) (lf 117110136316053)) (lf 12819226795) (lf 15906480325) (lf 7449976881)) (node (node (lf 1286173) (lf 17047027752) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 66526426882121) (lf 794689))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 29139809902597) (lf 14362001475) (lf 29139809902597) (lf 29139809902597)) (lf 35738356244527) (lf 12913148743045081579550)) (node (node (lf 2214731785) (lf 3482023) (lf 2214731785) (lf 2214731785)) (lf 128104984289417) (lf 8412670172895966150788) (lf 128108608659657)) (node (node (lf 118207768879251) (lf 105563317338136) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783081) (lf 101553310987325458780586000) (lf 13651140118577370775602)) (node (node (lf 8117414157133615939732) (lf 138550008840236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9150449853405433594008) (lf 119311441764505) (lf 3547567))) (node (node (node (lf 22541666164741) (lf 3375433) (lf 22541666164741) (lf 22541666164741)) (node (lf 125906229469349) (lf 123158724870216) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309471) (lf 6913024035)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (lf 102816082665643) (lf 99135754527527676485877768) (lf 7315742821)) (node (node (lf 10330573015638421438472) (lf 100066027552796) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11363464594523139899412) (lf 46734814781461) (lf 7986798647)) (node (node (lf 10805829783) (lf 17047126068) (lf 10805829783) (lf 10805829783)) (lf 104466222637210) (lf 9150593986187843240136) (lf 3358995))) (node (node (node (lf 110511187435657) (lf 3539285) (lf 110511187435657) (lf 110511187435657)) (node (lf 56628540203047) (lf 2080975) (lf 56628540203047) (lf 56628540203047)) (lf 106115288670369) (lf 108203214782563847118569510)) (node (node (lf 29138736029701) (lf 12080701492) (lf 29138736029701) (lf 29138736029701)) (lf 8707655931444491223180) (lf 647245) (lf 139104127590605)) (node (node (lf 32437673631771) (lf 94569274638376) (lf 32437673631771) (lf 32437673631771)) (lf 11437512784544503578646) (lf 103367511432038939215052822) (lf 16980353213)) (node (node (lf 87046201075363972919787536) (lf 105565599039546) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 35738221977629) (lf 51133398294557) (lf 3522845)))) (node (node (node (node (lf 1409359877) (lf 3391797) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 117660629778496) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 123709890928797)) (node (node (lf 139271) (lf 3539301) (lf 139271) (lf 139271)) (node (lf 57727112224777) (lf 136354743648356) (lf 57727112224777) (lf 57727112224777)) (lf 55531042021381) (lf 57731273269289)) (node (node (lf 7822230220957683957892) (lf 16643981319) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040583343) (lf 15906480269) (lf 892977)) (node (node (lf 51129237020685) (lf 105564659515436) (lf 51129237020685) (lf 51129237020685)) (lf 136901614297257) (lf 66526963769429) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3277119) (lf 13221798021) (lf 13221798021)) (node (lf 55528357404677) (lf 15301640259) (lf 55528357404677) (lf 55528357404677)) (lf 34638576148511) (lf 6510338081)) (node (node (lf 9731940489) (lf 3424627) (lf 9731940489) (lf 9731940489)) (lf 8560118005452542083208) (lf 98531217785703672605851654) (lf 128108608430249)) (node (node (lf 118209782145171) (lf 10201194520) (lf 118209782145171) (lf 118209782145171)) (lf 106114751733905) (lf 123709085524113) (lf 2039989)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 136903762043081) (lf 3293449))) (node (node (node (lf 40133852274697) (lf 3162443) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113757855906) (lf 138551887888456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 140200551833775) (lf 59930162274341)) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (lf 102266259726498) (lf 128106595147913) (lf 59930565189677)) (node (node (lf 119307817394327) (lf 13087506460) (lf 119307817394327) (lf 119307817394327)) (lf 11363464594523139899412) (lf 51132995510293) (lf 1693419988264484952)) (node (node (lf 12819095703) (lf 13087719478) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 1794139) (lf 3408153))) (node (node (node (lf 7379454313395251101828) (lf 3490135) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100616656707747) (lf 126458065109076) (lf 100616656707747) (lf 100616656707747)) (lf 869299194305052832) (lf 131407143297191)) (node (node (lf 46731190509573) (lf 12483354682) (lf 46731190509573) (lf 46731190509573)) (lf 3288719399) (lf 1794243) (lf 138554371768524)) (node (node (lf 10404368998033204142098) (lf 105564391079976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091735) (lf 14497276054) (lf 2089150)) (node (node (lf 123705863954585) (lf 12482895930) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311901) (lf 53332555767837) (lf 3227941))))) (node (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 125356808634426) (lf 106113677893777) (lf 106113677893777)) (lf 95509714830349899919622172) (lf 68725718491165)) (node (node (lf 42334217805837) (lf 3162463) (lf 42334217805837) (lf 42334217805837)) (node (lf 100617059360931) (lf 125358687682646) (lf 100617059360931) (lf 100617059360931)) (lf 680003) (lf 130857387475110)) (node (node (lf 117108257235091) (lf 647175) (lf 117108257235091) (lf 117108257235091)) (lf 4228243495) (lf 5167947789) (lf 13503516619794991923246)) (node (node (lf 102814874558611) (lf 116559507521576) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168982) (lf 53332287348821) (lf 8389599297))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 29139809902627) (lf 138551351017536) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 121510330736797)) (node (node (lf 1433745) (lf 3539303) (lf 1433745) (lf 1433745)) (node (lf 97318121824421) (lf 17047535718) (lf 97318121824421) (lf 97318121824421)) (lf 112713432342661) (lf 66527500738601)) (node (node (lf 30238650343447) (lf 2080903) (lf 30238650343447) (lf 30238650343447)) (lf 26941055115281) (lf 909391) (lf 974899)) (node (node (lf 88521223397517) (lf 13892943916) (lf 88521223397517) (lf 88521223397517)) (lf 101716973658265) (lf 66526963769417) (lf 3326211))) (node (node (node (lf 319495) (lf 3178821) (lf 319495) (lf 319495)) (node (lf 125905424130211) (lf 16912449603) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117051) (lf 123709823778976)) (node (node (lf 11879456905) (lf 3375481) (lf 11879456905) (lf 11879456905)) (lf 32438613270563) (lf 8486466157489704943750) (lf 1117020816129425608)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 6107603027) (lf 1876149)) (node (node (lf 2080595991) (lf 13893009460) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665754) (lf 123709622493337) (lf 3326221))) (node (node (node (lf 84122371432581) (lf 3342667) (lf 84122371432581) (lf 84122371432581)) (node (lf 30239321546787) (lf 15033172047) (lf 30239321546787) (lf 30239321546787)) (lf 11806208975238779502624) (lf 13134568226422339960868)) (node (node (lf 46730922074131) (lf 10201653272) (lf 46730922074131) (lf 46730922074131)) (lf 97318390292621) (lf 128107132035209) (lf 8389501005)) (node (node (lf 6789122479188201341064) (lf 117658213859356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 12544200349672429617172) (lf 8389615675)) (node (node (lf 18143888220177) (lf 117659958689846) (lf 18143888220177) (lf 18143888220177)) (lf 33539064504365) (lf 104576584825608357357961242) (lf 3195163)))) (node (node (node (node (lf 1335431) (lf 3522857) (lf 1335431) (lf 1335431)) (node (lf 123705863905425) (lf 17047175226) (lf 123705863905425) (lf 123705863905425)) (lf 139101174472891) (lf 139103322218715)) (node (node (lf 95118293082253) (lf 3490145) (lf 95118293082253) (lf 95118293082253)) (node (lf 6715398561535624495238) (lf 17047404630) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1613893) (lf 57731273498697)) (node (node (lf 117108525703317) (lf 14228185172) (lf 117108525703317) (lf 117108525703317)) (lf 12819243183) (lf 14832771277) (lf 139654017433774)) (node (node (lf 837756402579759250) (lf 126455112319016) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719541) (lf 53332287348809) (lf 991329))) (node (node (node (lf 11074084997) (lf 3506487) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 647235) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 53332690034775)) (node (node (lf 927837191354318982) (lf 3408241) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318121808009) (lf 7822338331541218279556) (lf 7047028777)) (node (node (lf 84022336846697872777953286) (lf 98966247473176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3288670225) (lf 1712209) (lf 811091)) (node (node (lf 121508719730837) (lf 125355869110316) (lf 121508719730837) (lf 121508719730837)) (lf 136901614182553) (lf 123709622509781) (lf 3482023))) (node (node (node (lf 1368199) (lf 3211591) (lf 1368199) (lf 1368199)) (node (lf 95119098552453) (lf 13422420040) (lf 95119098552453) (lf 95119098552453)) (lf 140200686117039) (lf 7181475939)) (node (node (lf 14027202705) (lf 3506553) (lf 14027202705) (lf 14027202705)) (lf 58827831861283) (lf 48933166948361) (lf 7181459499)) (node (node (lf 10330573015638421454868) (lf 92369446043676) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3959840803) (lf 1744981) (lf 8121147479)) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 123709622395033) (lf 3260687))) (node (node (node (lf 110511187370117) (lf 3424597) (lf 110511187370117) (lf 110511187370117)) (node (lf 56628540153895) (lf 16912449615) (lf 56628540153895) (lf 56628540153895)) (lf 106115691389105) (lf 108203214782563847118798886)) (node (node (lf 15944596496389) (lf 11543085063) (lf 15944596496389) (lf 15944596496389)) (lf 130304007577741) (lf 8560262138234951729288) (lf 68726792429613)) (node (node (lf 7969822190145161576584) (lf 136349911810076) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 65424633159703) (lf 103367511432038939215151174) (lf 8389369917)) (node (node (lf 53328528744465) (lf 136351656640566) (lf 53328528744465) (lf 53328528744465)) (lf 68723570860077) (lf 53332555817045) (lf 3375389)))) (node (node (node (node (lf 873787397950718084) (lf 3457325) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 12885549120) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 139103053766813)) (node (node (lf 112711552966797) (lf 3424613) (lf 112711552966797) (lf 112711552966797)) (node (lf 22542605918217) (lf 138553498501216) (lf 22542605918217) (lf 22542605918217)) (lf 46734143692805) (lf 7047274537)) (node (node (lf 99516339626117) (lf 15033491552) (lf 99516339626117) (lf 99516339626117)) (lf 16040452267) (lf 13758931085) (lf 909393)) (node (node (lf 18143888236557) (lf 98967589650476) (lf 18143888236557) (lf 18143888236557)) (lf 106115288719513) (lf 48934106505241) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3440955) (lf 13221601413) (lf 13221601413)) (node (lf 55528894308389) (lf 14362894422) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244511) (lf 1843297)) (node (node (lf 3288473609) (lf 3539313) (lf 3288473609) (lf 3288473609)) (lf 6789194545579406164104) (lf 1630279) (lf 128108608659625)) (node (node (lf 100615985504407) (lf 10201096216) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 123709085556937) (lf 2072825)) (node (node (lf 8117414157133615939724) (lf 17047060524) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9150418326558640242840) (lf 123709622509769) (lf 3178761))) (node (node (node (lf 40133852209157) (lf 3408201) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905424130181) (lf 125357748158536) (lf 125905424130181) (lf 125905424130181)) (lf 140200551866551) (lf 1876069)) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (lf 102815948431523) (lf 99135754527527676485861384) (lf 8389501035)) (node (node (lf 101715094462613) (lf 102265050841116) (lf 101715094462613) (lf 101715094462613)) (lf 1387141674136125476) (lf 51133264076869) (lf 7986667575)) (node (node (lf 12819112095) (lf 102266795671606) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 9150593986187843240088) (lf 3522835))) (node (node (node (lf 110512261177481) (lf 3359063) (lf 110512261177481) (lf 110512261177481)) (node (lf 88858040197222780681601030) (lf 117661971955796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7121298999747529801888) (lf 131407277777095)) (node (node (lf 46730922074117) (lf 12214255623) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488486540) (lf 12175328519692063703106) (lf 139104127590573)) (node (node (lf 32437539397651) (lf 98967321215016) (lf 32437539397651) (lf 32437539397651)) (lf 11437512780695877238806) (lf 103367511432038389123694614) (lf 139104060407996)) (node (node (lf 106113677910173) (lf 12482797626) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311925) (lf 68725718605853) (lf 3178785)))) (node (node (node (node (lf 2483101701) (lf 3424565) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 123158187999296) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 139103322218701)) (node (node (lf 385041) (lf 3359079) (lf 385041) (lf 385041)) (node (lf 10920940892388331929636) (lf 138553766936676) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 97926090784102505085681668) (lf 8121032805)) (node (node (lf 1237015) (lf 16644104312) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 8707854109071898083468) (lf 13577299093589848621104)) (node (node (lf 85837127663781805736280084) (lf 11543273516) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297241) (lf 53332287332377) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894275589) (lf 15302418532) (lf 55528894275589) (lf 55528894275589)) (lf 11732417495893935505438) (lf 106389051217826615441096736)) (node (node (lf 10805715085) (lf 3473779) (lf 10805715085) (lf 10805715085)) (lf 8560118009301034123400) (lf 98531217821735768159698950) (lf 136904835899593)) (node (node (lf 118209782210711) (lf 116558433779736) (lf 118209782210711) (lf 118209782210711)) (lf 797232803100295312) (lf 1008921229322191048) (lf 2072805)) (node (node (lf 2214846491) (lf 12080144436) (lf 2214846491) (lf 2214846491)) (lf 67624059232299) (lf 119311441666201) (lf 3326217))) (node (node (node (lf 40134926082057) (lf 3195211) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 17047289928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833759) (lf 13134568226422340206660)) (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (lf 1417261) (lf 128107132035269) (lf 68726792478765)) (node (node (lf 101715094462601) (lf 109961632350236) (lf 101715094462601) (lf 101715094462601)) (lf 1387141674136010772) (lf 12544200349672429731908) (lf 16712016089)) (node (node (lf 1318945) (lf 109963377180726) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 6376104027) (lf 3424537))) (node (node (node (lf 7379454317793297612932) (lf 3539287) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 127004935774371) (lf 136353669906516) (lf 127004935774371) (lf 127004935774371)) (lf 869299194036617376) (lf 130857454854342)) (node (node (lf 46732801187861) (lf 12885426183) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 119860593524930) (lf 130307430383788)) (node (node (lf 10404369013426501156891) (lf 13087604776) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101717107859607) (lf 118761685827734) (lf 17114710206)) (node (node (lf 123708011454623) (lf 13893058618) (lf 123708011454623) (lf 123708011454623)) (lf 33538661785629) (lf 68725987057693) (lf 3162407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2abe34f86931535 0x164653b859114f1 0x2ac613a87050cdd 0x281c50084950abd) (w 0x94c00b4ab393f6 0x82c23e4ab5848a 0x7e40574ab78842 0x236c40e4ab98412)) (q (w 0x232255ec8c91577 0x1eb440f4abf91b6 0x1e7446288609583 0x1182561c00309ee) (w 0x21b2562c0a5014e 0xd0c1ac4ac791b6 0x2b2e45a88989593 0x2b3e3308acd9042))) (q (q (w 0xc3cfc79f0f39 0x22c0bb87c515a3 0x1f2a569c1a3033e 0xc050879b11aa) (w 0x2140bb817515ab 0x210a56bc1a3033e 0x4412f4ad99196 0x2394413425f800e)) (q (w 0x227e472889e95b7 0x2b6c4634add9126 0x236646d88d895bf 0xbec17b821f05b9) (w 0x2b8e1a2835895c3 0x2b9610785d10c91 0x2372439c7b310e5 0x1dc41ac8ae79582)))) (q (q (q (w 0x294a575c34515d3 0x8dc1ab4aed8b82 0x2bc6247856295df 0x20943ae87b511a1) (w 0x7fc10980ae95e7 0xa4e110829295eb 0x100457bc23b06ad 0x2bee117835695f3)) (q (w 0x1ea605087a90fa5 0x23c17d47d390a6 0x19bc398837695fb 0x234c3db4aff8eaa) (w 0x2c0605080650f92 0x2ba45cc8b90e69 0x8941604b03841e 0x2c1e2c58a52960b))) (q (q (w 0x1df2584c8731045 0x236c3ee4b0b889a 0x54440ec81d161b 0x20963da8824961f) (w 0x2c46310861109fd 0x17aa589c26f0cdd 0x232c4154b1583b6 0x76406f81409057)) (q (w 0x2c6644f88c6962f 0xf1a58dc6b70d01 0x1ed44184b1d82e6 0x223e448888e9063) (w 0x50a58fc4310ef9 0x2c861c2838903ba 0x13dc3e588d510bd 0x23943ed4b238142))))) (q (q (q (q (w 0x2c960a78827904e 0xdda593cadb100d 0xaf2594c11f164a 0x2cae36183a704aa) (w 0x2cb62e985bf1515 0x2cbe3a187491501 0xe9e1d183a712f9 0x2cc62e7821102dd)) (q (w 0x2cce51082111521 0x27e64fc88fd002d 0x205444bc8cb112d 0x2ad259ac2e50cca) (w 0x2ba55aca2d120a 0x289259bc90f14c6 0x29fa59cc3af0752 0x5a59dc5d30b92))) (q (q (w 0x2b1c4644a339466 0x204259fc563167b 0xfd4233481191aa 0x1724083816c9683) (w 0xd5455d88409687 0x1d721aac3f51682 0x232c40a48419192 0x23543f34b41903e)) (q (w 0x2d1626086828fcf 0x100c5a3c6050ee1 0x2d2e2f687769693 0x162c5a6c5450ac5) (w 0x2d461088168969f 0x13c4277850d0969 0x2d56223877c96a7 0xf525abcaa1140e)))) (q (q (q (w 0x8741304b59888e 0x22525adc2c1057e 0x22be4578b5d91b6 0x22525afc335015d) (w 0x22d440b4abf957e 0x1fd63da87f4902f 0xafa5b0c7af1041 0xe225b1c3350502)) (q (w 0x75c0574b6584fa 0xe2a5b4c30f16cf 0x2db61408b6b8892 0x2dbe44c88b510e1) (w 0xdca222c445015d 0x2b343314b718686 0x122c24684ee96e7 0x1dea5bbc01716eb))) (q (q (w 0x17440b74b79889a 0x1a343314b7b8422 0xd0c1ad4b7d8c9a 0x2e06412835a96ff) (w 0x1fc246fc8b511bd 0x1d925c1c86f1196 0x2b743394b858ba6 0x23345658b7c970f)) (q (w 0x2e2e260857e9713 0x23325c6c43308cd 0x1df454c4b8f8f5e 0x2e4e14282bc9723) (w 0x2ba5cacabd16fd 0x2c241ae4315862a 0x2e6621883d4972f 0x2e6e1f983f71369)))))) (q (q (q (q (q (w 0x1d925cecb090ac5 0x2ba5cfc5d30d8a 0x11041c34ba18502 0xafc10e82c09747) (w 0x113c22880ae974b 0x25a25d4c47b174f 0x14dc3254bab8f1e 0x2ebe3c58992975b)) (q (w 0xe1a5cfc3af173d 0x1d0c5544bb188ae 0x2ed619880ae9767 0xf541ec81d70629) (w 0xb5422183d2862b 0x2ee619a8478976f 0x5a2222c4430889 0xb5c1ec4bbb840a))) (q (q (w 0x2efe0c183d8977b 0x2ba5e0c243056d 0x2e425e1c45908b6 0x1fca5c8c1fd03ae) (w 0x114c1e947b38f66 0x217e42f84f68fe7 0x1fca5e2c4c10b05 0x11541ea47f385aa)) (q (w 0x1fcc05784558306 0x2f2616b83d2978f 0x12025ddc5cf1775 0xcdc5e04bcb8422) (w 0x21be465886e979b 0xc4415f4bcf91ba 0x81450f4bd18636 0x8dc54e4bd38406)))) (q (q (q (w 0x2b341ab4bd593a2 0x158a5ecc66317af 0x3e42d183590e66 0x134c05c84d097b7) (w 0x2f7e2a2857097bb 0x1c3c18e831707a5 0x131c35e84c297c3 0x2f96326866097c7)) (q (w 0x2f9e1a283df06ad 0x1e663cc885d09ed 0x21760658311015d 0x2fa64b285a112bd) (w 0x25543c88b0b12b1 0x2fa25f5c9730ea2 0x1924322853d0c36 0xc7422880af0426))) (q (q (w 0x25644b887790efa 0x258c47587910f06 0x25625d5cbab0b0a 0x1e0c4b84be98f22) (w 0x25cc5d5875c97db 0xa143414bab97d6 0x2fbe09b80ae97d7 0x2eac39f869f12d5)) (q (w 0x4e42be4bab97da 0x2fce06580ae97e3 0x20f63e788ad1079 0x83419e83a908fd) (w 0x2fde200835697eb 0x97612e800904c5 0x21da131c44107a9 0x3e41af487791ca))))) (q (q (q (q (w 0x2fee55e835697f3 0x2ff6137869d0541 0x2ffe348826f053d 0xdca600c6b70571) (w 0x1a0a601c75504de 0xe22602c4c10d6a 0x7f45814c078276 0xf9c1a28afa83fb)) (q (w 0x1dc439486609607 0x1ebc46e88991813 0x1eb640f88210f5a 0x53c2338ad90fbd) (w 0xe241c2811f0862 0x1f8e44887e28fbf 0x7640c9481f919e 0xc4c11082dc95b3))) (q (q (w 0x9ac21d83729817 0x13dc3d18862981b 0xa92431c8850f47 0x9f41c242318462) (w 0x2eb62e78bac981f 0x6ea608c15b056d 0x109410187770a3a 0x305634c875c9827)) (q (w 0x158a60bc74d0b42 0x8941ad4c1981f2 0x4ec1cd83869837 0x307e3a68aa6983b) (w 0x552610c4230eed 0x30962d18c2380be 0xe12611c1eb1845 0x4ec1c34c278862)))) (q (q (q (w 0x30ae1cf83849853 0x2d32616c4950acd 0x166c6164c2f892a 0x198c3978562985b) (w 0x30ce2fe8c2c9863 0x37c56c4c3581fe 0x167c0f8814e95b3 0x30de02982a483e3)) (q (w 0x30e624a86a10ccd 0x15fa31dc63b029d 0x193432f4c3b8276 0x30fe2a2855e987b) (w 0x199c620cb5d1011 0x2c36586886c9887 0x21b643688951861 0x27ca430c86109ed))) (q (q (w 0x4f41c448958ea2 0x198c5b78562988b 0x23243ae87230e4a 0x1a0a3d5c86d0f56) (w 0xa8a436c265096e 0x3cc6114c47964e 0x1d7459e85609893 0xe1259ec74f0a8a)) (q (w 0xc2c16d4c4b850a 0x313656f875c8617 0x202a3d7c7af1015 0x2fec3ae4b8f971e) (w 0x313e566835c97f7 0x282628c81d02a9 0x1ed43f247cb8f96 0x1f962d48c228f6b))))))) (q (q (q (q (q (q (w 0x2ba44cc8df1131 0x19ca46fc33b0666 0x1d5c1ba4c238972 0x2f3c2b04c538252) (w 0x2d844054bcf8ee2 0x2d8639985609017 0x125461e4c5586b6 0x315e1328388987b)) (q (w 0x2dfa571c3eb15c5 0x48c56a4c59846e 0x38c0f94c5b824e 0x234c3ce87f70006) (w 0x2843e687c9118a 0x1e761a18bf681c7 0x1d9262ec72b0ac1 0x17ec2b04c5f8b9a))) (q (q (w 0x194c32a8ac298c3 0x319603c84ee98c7 0x158c633cb6f0cbd 0x31a62a28589092a) (w 0x1cc43b888990cc1 0x10741b34c6b8e5a 0xe1c18c8b6698db 0xfa41ac43198712)) (q (w 0x1ab44ca4b6781e2 0x31c61a1837698df 0x31ce1a283df06b1 0x31d60aa881d06b1) (w 0x1a445ff8c410cc1 0x1cf41d84c418c9a 0x1ce45504c778eca 0x8dc35182a498f3)))) (q (q (q (w 0x167c07c8c7498f7 0x219e43384f698fb 0x158263fc3f71451 0x201a640c3591612) (w 0x16e42be4c83913e 0x314c4138152990b 0x322619b8478990f 0x322e547875713e5)) (q (w 0x3236553875513e5 0x1eea5b6c39516d9 0x48c0a847bb918a 0x324625b8572991f) (w 0xa425c8c51095 0x287a3cbc8d30f2e 0x8040dd4c938f12 0xfac1ae4c95811e))) (q (q (w 0x1dc15f4c97868a 0x326e16b82229933 0x327612182d705e5 0x1aac3d5c5a10f55) (w 0x47c2be4c9f892a 0x328e22b877c9943 0x160a652c8fd015d 0x3202653c04d00a2)) (q (w 0xe2a654c7270e4a 0x1c243404cab850a 0x15142b94cad8506 0x32c603980d0995f) (w 0x14f4659cba70ef9 0x32de09d816e996b 0x2ba65cc53d0c91 0x2d7a65dc45d08be))))) (q (q (q (q (w 0x2bd423d4b5f867a 0x32fe3a889ec997b 0x2632660c34315f5 0xd5a661c23b045e) (w 0x1922662cc6b0f5a 0x11240574cc7996a 0x7740574cc98896 0x333601c811c9997)) (q (w 0xe1c1c281371741 0x14b429586849743 0x333e2a285608d0b 0x15f2668c2510cd1) (w 0x15543314cd3826a 0x202c14f45558e5e 0x13042bd4cd586b6 0x2bc199847c99af))) (q (q (w 0x8dc5fd4cd9974e 0x336e1a187510d4e 0x331a66ec3a90901 0x6543164cc78b6e) (w 0x102c223847c8c5b 0x3386218847c99bf 0x6c225ac48b0969 0x1d444f34ce3811e)) (q (w 0x162c5424ce58e9e 0xd0c6014ce78b3a 0x33ae11b89ae99d3 0x2823e7c8ad0f9d) (w 0xcbc21fc43f107a 0xedc23d483d8646 0x29d42224ced866e 0x242c27f4cef888e)))) (q (q (q (w 0x242c5884cf19206 0x331c50149039206 0x146437e490b91fa 0x1f2446987f69623) (w 0x16842ce8a54998f 0x331e66380a099e7 0x25ca67ac5550abd 0x111c3bf4cf796aa)) (q (w 0x100c1f5895699f3 0x33f6352875c99f7 0xe2a5e3c415178d 0x251267fc927089a) (w 0x5c2680c92b046e 0x27fc6524d0380f2 0x249c53a8cc8994b 0x13c1c14d05889a))) (q (q (w 0x341e0578383809a 0x3841a98c3702e1 0x146428d82f6986f 0x2d865b083589a13) (w 0x250209fc13f070d 0x341a685c58b0b4a 0x191223ac1ff08ea 0xc740574d078b0a)) (q (w 0xc3cf87e89a1b 0x239445c479f82fa 0x22e60c383d48fd3 0xd6a687c6b10eb9) (w 0xe1a688c6610e62 0x1cc43304d13827a 0x345e15681669a2b 0x20ca5b4c0cb16d1)))))) (q (q (q (q (q (w 0x2b2c333483391ca 0x58c0684d19919a 0x347613782a09a37 0xbca68fc069056d) (w 0x241278d2185ba 0x6dc0dd80dd0236 0x1e6e3cd80029a47 0x31923e7c7cf0141)) (q (w 0x4a42b84c658982 0x113423f4d258a8a 0x34a6326866e9a4f 0x1fa58bc04d162d) (w 0x1234262407f8096 0x130e24684c2898b 0x1c3a263c48d098d 0x14b4385470f8a5a))) (q (q (w 0x12ce24584b28e17 0x12b2258c48b0961 0x339c2c844ad8916 0xa3e027828e8b23) (w 0xa42386c52d0e19 0xc4c1494291809e 0x50602681408527 0x50a0a2c04d0289)) (q (w 0x14a429f4143809a 0x150e29485428a7f 0x1ea294c5290a81 0x12c03e407b8096) (w 0x12be24584ae80fb 0x1e022a0c52d10b9 0x114098478188ae 0x14d629085348263)))) (q (q (q (w 0x12f225dc0490975 0x12425f44bd8092 0x1860218060897f 0x192031c04300c5) (w 0x120c24f40658086 0x128e24184a2893f 0x18d2319c5250c65 0x149c38346358a4a)) (q (w 0x128624184a08a4f 0x4ba13cc04704f1 0x11c13b412f808a 0x9ee023827a84ef) (w 0x2dea383c0791655 0xe545b1485d875a 0x2d8e2468be29657 0x2e2a5bdc68d17c9))) (q (q (w 0x1adc6684be38b7a 0x2ac63aa8ab099a3 0x3492609c6291825 0x10c5804ce78b1a) (w 0x2d4e5ba8b529603 0x2cf25bac52d17c1 0x166c6244b3d8b16 0x31262448c6297c3)) (q (w 0x316a631c0f9193d 0x84c23a4c5b808a 0x2e861cd8ba088eb 0x2b5a41ec32d1079) (w 0x1e9c0014ad787da 0x1e863d080028f4f 0xaa001c7a50005 0x1f34050402b8f62))))) (q (q (q (q (w 0x1ec63e480a08f4b 0x362050c7d10141 0x1f5c06c47c98faa 0x86e3fd821a81b3) (w 0x179a27bc86509ed 0x22a436845e79102 0x1f3645d87348da3 0x1cd23e8c8bd0e69)) (q (w 0x22fc39a47d59182 0x1d6646187588e6b 0x86a3e4c8e50f91 0x23942f3421b91ca) (w 0x1f5e45a88588bcf 0x22ca3fdc8b51145 0x224442d4859916a 0x2196448887c90b7))) (q (q (w 0x20d2015c8910055 0x236c3e6483591b6 0x1f4646587d08f9b 0x203a40cc8451031) (w 0x211406c480f908a 0x2116469888681b3 0x1ec23ffc8d30ffd 0x23543e147b191a6)) (q (w 0x212646a88488f87 0x217a3cdc8d50f35 0x2314428485f91aa 0x1ff646287fc90a3) (w 0x1d62401c8c51005 0x22b43d04759918a 0x1ef644587bc8f43 0x282001c88b0005)))) (q (q (q (w 0x222c27b40a19116 0x1efe41f87be89ef 0x1fb23e3c83f0f8d 0x20fc3d347ed907e) (w 0x122e24580168f4f 0x5a27cc4f9002d 0x13f400b448d891a 0x20fe516801689fb)) (q (w 0x5a43ec9a1002d 0x293400b488192fe 0x222e51f8016910f 0x5a448c95d002d) (w 0x270400b48a3946e 0x22b650980169153 0x5a459c9dd002d 0x24e400b48b5948a))) (q (q (w 0x22f652480169177 0x13fa00bca3b002d 0x2c27f40138026 0x5600a84fe8017) (w 0x12f225dc4850975 0x121425f44bd890a 0x12ee29184ba897f 0x12fa25ec5230979)) (q (w 0x14ac26244bf8a46 0x130e29584c2898b 0xa4a263c52b098d 0x1442464293809e) (w 0x13fe2958b62891b 0x21f2295c905107d 0x23b4440483f91e2 0x2206493888690fb)))))))) (q (q (q (q (q (q (q (w 0x2242443c91b1115 0x244c451488b91d6 0x228e4878a329123 0x22b2454c8f51151) (w 0x23e445948ad9202 0x22d648f88b49167 0x22f245dc8e71175 0x245c00b48bd9246)) (q (w 0x22fe3ab8ce6802f 0x242a239c47308e9 0x4c456447593fe 0x28640058a1905ae) (w 0x230e00988a29183 0xdd20c6c18d09f9 0x8dc4b548c58686 0x60c1eb48cb929e))) (q (q (w 0x2632469c445015e 0x193c3f448d58dc2 0xccc19d88d291b7 0x1a406848e58816) (w 0x242e22b83d291d7 0x243e1a3834915a1 0xba617582e9007d 0xd64175cabb1051)) (q (w 0xe1a48bc343118a 0xe5c23b88df026e 0x2bf249cc4410816 0x23c179495d882a) (w 0x37c0a2497f882a 0x1a9c4c549a183b2 0x8cc15249c19522 0x284e052833e93bb)))) (q (q (q (w 0x15ca516c6451529 0x274a519c82f10ca 0x125c2b34a378e7a 0x28fe39b8a369477) (w 0x22d2522c26718b5 0x314a524c0150026 0x9ac5224a4d963e 0x230e00a88c2948b)) (q (w 0x2bf600a80131115 0x2d8e00a801313f1 0x297264fc4c109d5 0x34965468ce78b7a) (w 0x34ae0098015107d 0xe001881305a1 0x30e2696c4b70b01 0x3e41ac4d2f8dca))) (q (q (w 0x45c08488b49a63 0x4c00588ac822f 0x2c4544d33802a 0x158269ac0150026) (w 0x2c6954d378a92 0x34e62dc86449a57 0x34ee193808305c9 0x34f62a481230f91)) (q (w 0x4a42b0819b029d 0xa820cdc58d0a8a 0x1abc1524d3f80aa 0x7bc0aa4d4180be) (w 0x1b4c3bb41ef80b6 0x3516175835a9a87 0x2ea2524c00b1491 0x2a726a3c4810676))))) (q (q (q (q (w 0x2c5b14d498e7e 0x1aa424a8c3096c7 0x22fc31d85609a97 0x353608f83708c77) (w 0x14c34182650541 0x16f435c84c109de 0x1f8c439863a9a9f 0x167c40d882310ee)) (q (w 0x12f231dc1290a8a 0x16c6a8c7a510a2 0x10f421d826f00be 0x314c1bb857302a2) (w 0x208c56d88770fc6 0x4a43ab834b1036 0x18cc42287f69aa7 0x177c02d81c503e6))) (q (q (w 0x15840a8814f117e 0x20bc56387e310ca 0x4a42a2858d1052 0x16f435c87648fef) (w 0x355624a8662908b 0x1dec23f83110e19 0x4045614d57889a 0x1c3a6adc0ed1ab3)) (q (w 0x1304602867f0636 0x357e24786629abb 0x167c07985fd0ac1 0x358e43b87da9ac3) (w 0x5400580131165 0x8cc33048b393c6 0x271e4e38d3493c7 0x30b269acacb0cc1)))) (q (q (q (w 0x215a6b2c7dd158e 0x35945f04d6796ba 0x19825f0c0f30bfa 0x20826b2c64d0d22) (w 0x141c0444d698ff6 0xa926b5cc190046 0x10c0a84d6d9016 0x8bc6754d6f808a)) (q (w 0x2bf60058afc99d7 0x34ca6b8c5a31a95 0x15e41c44a199432 0x1ae43268a089a67) (w 0x11ec22588de9ae7 0x35de1cc8d758902 0x22416487990f81 0x30626bcc2e505c2))) (q (q (w 0x2094439835b0e66 0x35ee331889d1136 0xd02461c00b1185 0x1a026bec0ad014a) (w 0x15826bfc29f04ca 0x19826c0c5470bde 0x46a6c1c6d50c9e 0x2c2c5554d8581ba)) (q (w 0x9ea6c4c9ef1b0f 0x2c2c55648039006 0x3e411b8d709b17 0x35d62118d749b1b) (w 0x2c00a801310f9 0x364637188609b1f 0x363a6c9c25906cd 0x126c42f4985930a)))))) (q (q (q (q (q (w 0x1fa26c7cd830cce 0xd3c11486510aaa 0x121c24487e89b2b 0x7ce66381f29b2f) (w 0x1582639c0f918e5 0x3572663c5470bbe 0x120c2b14d5d8d6a 0x331c2f34d99890e)) (q (w 0x179e2a381790bea 0x1e8e3d188850c15 0x22162b085050ac5 0x109c4ac4d9b90be) (w 0x7c1514427883e 0x22143d14d9d853e 0x368666385611b3f 0x34426d1c2290cc1))) (q (q (w 0x1b4c37b8a07046e 0xca4196899c9a23 0x369e218877a9b4b 0x34c26d4c7511371) (w 0x3042404dab868a 0x36be132866e9b5b 0x5526d8c5b70c89 0x315a6d9c05b03ce)) (q (w 0xc9c1524c57823e 0x230e53188c2864f 0x22f2531cb0b13c9 0x29c400a800b0026) (w 0x152407385629b6b 0x1b5432e88670f4e 0x11341c34db78dc6 0x363c371885e9b73)))) (q (q (q (w 0x10f41ba4d8f9b06 0x36f63a38a9e9b77 0x1da43b5888510cd 0x8e41524dbf8e56) (w 0x29141ba4dc180aa 0x1541184a4586e6 0x370e381866c8463 0x37163a88b0b12f1)) (q (w 0x2c8a578c0e115e1 0x368a6e3cd6f1b32 0x71c1e64da38ca2 0x120c2af41c7839a) (w 0x218c3044dc9890e 0x218e2d68a508c13 0x7960f2812702a5 0x300a6e5c5470abd))) (q (q (w 0xfac4de4dcd8696 0x8e46184dcf87ca 0x37465ae8ac7093a 0x2b426e9c28b0d01) (w 0x19ca6eac8610ca2 0x49c6dd4dd78e5e 0xd2c6064dbb8696 0x3766327865e981b)) (q (w 0x542670c32119c1 0x193c4f14ddb8382 0x377e2a485629bbb 0x2a126f0c6e1140d) (w 0x157a6f1ca550982 0x1e926f2c8dd10de 0x19126f3c43d0876 0x31826f4c64709ca))))) (q (q (q (q (w 0x113423d4deb8b3e 0xcec2404ded8732 0x5d40f0819e9bdf 0x37ce2c68cce9be3) (w 0x2d326fac7d710e1 0x10844b44b4d8b1a 0x21944174df7935a 0x351e20d8d469bf3)) (q (w 0x37ee32f872f0abd 0x2c362b18b0d02a1 0x1a0c33f831b051d 0x37f637789e2851f) (w 0x19b26ffc399070d 0x1b946204e018e02 0x11fa701c2330652 0xe5c10880751992))) (q (q (w 0x377636e8ddc9c0b 0xe141c3828d17dd 0x5525f7c3971992 0x1912703c05501de) (w 0x38145984e098c1a 0x20b2598c3970276 0x9bc60186750ff6 0x37cc6168d249c0b)) (q (w 0x316c10a866e9a4b 0x197c55886630e22 0x1aec552864d0eaa 0x125402e80571326) (w 0x2a342de8a5d0fca 0x1a245378a470252 0x21c4565886b113e 0x1ed40f58155029e)))) (q (q (q (w 0x2ab202bc59f10ea 0x362c513405d889a 0x3492388ca970f2a 0x15e2fe80f300ae) (w 0x1c64337872f1ac1 0x227c56387af0546 0x1f943ed87dd0fc2 0x34963aa826f00be)) (q (w 0x1acc35f8aa514ba 0x3cc3448057153e 0x1b0402b8a9e9b17 0x1c444f88d8b1326) (w 0x16045464057952e 0x1ed40a7811f0252 0x29742628c2d10ea 0x167c49186c50d76))) (q (q (w 0x49c3e984ba8e23 0x19cc0a78db30252 0x21d444f87b51562 0x1f4e137875510d6) (w 0x1ccc5468b290af9 0x9bc3e98d611be6 0x1ae4552864d0eaa 0x1c444c98be114ba)) (q (w 0x167c3448a6f1242 0x2a5c0f585fd00ae 0x34944c9405781e6 0x1afc3608aa514ba) (w 0x1a2402b8a9f0d66 0x358202bca9701e6 0x227c563866f0e4a 0x1c040a787db0fba))))))) (q (q (q (q (q (q (w 0xe145bc811f04ca 0x2ab41cc844d070e 0x167c0798795144e 0x1c46552864d03d6) (w 0x1a245f08a5d0d72 0x2a7c02b89f1152e 0x1aec38847d38e72 0x1ce454f87d31326)) (q (w 0x15c4f88a970d12 0x1c4611b8d7a80af 0xfd43318acd17f1 0x1f4e3268a3f046e) (w 0x35dc23c87f308e5 0x26d41cc84738882 0xf741ff89f1141a 0xd6c1af8343068a))) (q (q (w 0x8dc331889d104a 0x248c3e98a27146e 0x1f4e32680f314e2 0xffc50684731369) (w 0xd6c1af834507ba 0x32f2239ca711246 0x2ac6220840b0fe6 0x2bd418d8b791559)) (q (w 0x99466a832108fe 0x1745388923070a 0x26d45588a0d068a 0x208456586610dca) (w 0x1934538892308e6 0x309a02eca3f046e 0x210c14f846704ca 0x2fe44108ac10f5e)))) (q (q (q (w 0x289c0f4832d07ea 0x3cc51f823700ba 0x22c3e187ca80bb 0x22e0cf81a30392) (w 0x17d40a781cd1b8d 0x9b4372808b0aae 0x360c330846700b6 0x2b2c4218c7b053e)) (q (w 0x1f8c3d988730f5e 0x2fe441188211582 0x8dc0f4832d07ea 0xe4c1cc89d3144e) (w 0x3cc537892100ba 0x1f4c24d849d0c9a 0x8dc1a18cd480bb 0x17b40ef86448117))) (q (q (w 0x209462c8a3e8393 0x1c54567431b914e 0x28dc11b808b18b2 0x1d54137831b0cde) (w 0x1a24326805d13e2 0xd6a02ec05701e6 0x1cc4397808b973a 0x197a18dc2370e22)) (q (w 0xc6c51f43939b6e 0x1ae452e85a3092a 0x3cc344805d154a 0x11ce2dc858080bb) (w 0x174388c739153d 0x2aec5638bda80bb 0x19b438984d08fa7 0x21ac438889f0fae))))) (q (q (q (q (w 0x1d4c25c8c69169a 0x1c4e24a864d0b46 0x2a3451bc5b90af5 0x2a942628a9f0e26) (w 0x1b1435d86c114ba 0x3cc02b805d1326 0x15ea02bc6891246 0x11443be405d8b66)) (q (w 0x314c6fc88be8b67 0x22e45e488bc94e3 0x7c010808a9563 0x2ca611f835a8117) (w 0x1aa46168b6f0ccd 0x213c25d4bdb892a 0x1cf46e74be18f36 0x2c241ac4c2793ea))) (q (q (w 0xd0c07c8c61197b 0xfdc1f289ba9a4b 0x34962cf8d249af7 0x1e840e687d90261) (w 0x2292098c37706e6 0x7ac0a747a190ca 0x362e58f8374914b 0xc6a6e3c72f0cc5)) (q (w 0x183c5b1431b81f2 0x382e4ff8df98c3e 0x30e43308d7313f5 0x17444994d738d12) (w 0x134c29781490c86 0x21dc42d857309a2 0x31a432f88931136 0x1d4c2a2864d092a)))) (q (q (q (w 0x35020a4c5890972 0x2dbc2af4e0d9016 0x17b4708c65f1c1f 0x15142c48149092a) (w 0x3e448b41498c9a 0x1de418e870c9c27 0x1a3c0a44e158efa 0x385e1948d408293)) (q (w 0x386607c863b18b1 0x15bc70dcac710f1 0x54270ec5450ac2 0x2d8a413c377104e) (w 0x2d8e4ff86170c52 0x275c70fcb0b141d 0x388e19e84809c43 0x113c3864e25840e))) (q (q (w 0x1b2a713c77d0ef2 0x117438646cb8cd6 0x2bba714c7790efa 0x1e9c4264aef8686) (w 0x3e431d8d309c57 0x17e46ad4e2d8686 0x8dc6b245ef8bde 0x1f9607887e49ab7)) (q (w 0x36426b2c72f0cd9 0x15142b74d918daa 0x5c406d81449c5f 0x1f063e080889c63) (w 0x8bc15247b18f62 0x2c9659288c49c67 0xe4a71ac61b0c89 0x8b460c872f0a8e)))))) (q (q (q (q (q (w 0x16b4355849518c6 0x318e46f84788727 0xe646f6844d03ee 0x1374106816e9bdb) (w 0x387e70f89f489bb 0x5ba71bc73d1af5 0x282271cc11f03be 0xa8c503826f0d66)) (q (w 0x37d426b4e3b98f6 0x93c0498d209beb 0xb401c82bc9c7b 0x151407c8c609c7f) (w 0x39065ce835e98c3 0x390e3518237053d 0x5245044e45865a 0x52636286bb13f6))) (q (q (w 0x280a6d7c7011b5d 0x1e2c5064e478af6 0x387e70f8e498e6e 0x2812725c4950635) (w 0x159c50185fb0b72 0x161439b8a0d169a 0x280c2de89fa9c9b 0x1aec5f54e4f892a)) (q (w 0x7dc6648c629ca3 0x39244fa4c63840e 0x1b8411b8be49ca7 0x345668a835697cb) (w 0x31ec4048abb16ba 0x191272ac6e1046e 0x31441af4e578c3a 0x2de433c838498a3)))) (q (q (q (w 0x1fec4384e59889a 0x18c43178b229cb7 0x1cdc3c48a0c8c5f 0x397639c8a068c63) (w 0x2aca72fc73b1401 0x20944398aef0ede 0x8dc61c889d1136 0x15142c489bb0dc2)) (q (w 0x281c39d8a010e7a 0x275c39b8a0d0e72 0x30da730c4c91c3e 0x81461bc4810642) (w 0xf746bd8cfb13ea 0x20944078aef18b2 0x1d943448737141a 0x398e70f89d71376))) (q (q (w 0x2274732c6e10ccd 0x281c11b84951cc6 0x1a2439e87391376 0x283439d87651402) (w 0x398450185c10e6e 0x12045f888de9cc7 0x33ec4fa899b0406 0x23f41ee8d7b0802)) (q (w 0x2aca733c9bb13fe 0x20844398acb1b8e 0x12547338aef1046 0x166c4dd8a07046e) (w 0x1a2439e87390bf6 0x281439d87651402 0x398450185c11cc6 0x387c4eb8737141a))))) (q (q (q (q (w 0x19ca559c4c91266 0x1d541378bfd0996 0x3986563855e9b8f 0x2acc49983ad1ca5) (w 0x398e35d87649567 0x1cdc50686c11bc1 0x5242628e469bc3 0x28142e887650d76)) (q (w 0x283447e86e10f12 0x1cec50084c90e6e 0x52639c8a07075e 0x197c6b3cd6709a1) (w 0x2acc0a4897a9c8f 0x17043b241499266 0x5245cf89fa9567 0x73441e4e679266))) (q (q (w 0x224c56d8b7106ee 0x1d541378d731882 0x28241a182370dc2 0x281c39e86b91376) (w 0x1cec39c87651402 0x283447d89fd075a 0x174c70f89d70e6e 0x25ec499814913f6)) (q (w 0x8dc62041499cce 0x5260a48e529ae7 0x394e07380f70f35 0x12e46574e6782a2) (w 0x2b0a734c7550252 0x31da114c6db0452 0x16f463b4e6b8b9a 0x39b60ee877c98ef)))) (q (q (q (w 0x2f92696c11f1a59 0x3e472e8c59159a 0x275c0a48737141a 0x26ea72ece5f1c3e) (w 0x1a5c72e8e6f8e7a 0x275c1a18e6e9cbb 0x16f466b4e719c3e 0x21cc5658d8d13f6)) (q (w 0x3e462c88231042 0x1ce450089bb140e 0x275c501873b0e7a 0x397450481491c3e) (w 0xddc4368cae9b1b 0x316440d8adb10ee 0x26ec503858d01f2 0x1cec39e87391402))) (q (q (w 0x1d5c7388e5d1412 0x275c0a48d8d0252 0xa5c0a8486d9c3e 0x9ac1338ad49ce7) (w 0x38c07781f29ceb 0x3be5878c5881c7 0x20c40a981c318a5 0x18ca73bc1290f6a)) (q (w 0x106c1b34e799112 0x8cc4dd899b074a 0x39ee1528e3b044a 0x54462980e1107a) (w 0x1ed4418880f1cee 0x39244fa88fb13fa 0x387c4eb81291ce2 0x17c3598a070d12))))))))) (q (q (q (q (q (q (q (q (w 0x363435c89fb0b2e 0x3974504886d0292 0x1c0405d871e9cfb 0x20f4135877f087e) (w 0x1d5c62983770862 0x39ec4eb40bb8252 0x1a2472489f51c3e 0x27ec02f86b3140e)) (q (w 0x3974504886d0d72 0xc8c071443f8292 0x20b43d7843f065e 0x5440a980e10176) (w 0x39c447d89f713fa 0x17c70f89d70252 0x363435c89fb0b2e 0x283c72486310292))) (q (q (w 0x39f444e8da3116e 0x1a2439b8a0d0dc2 0x282443686b3140e 0x7fc46f40bb9cba) (w 0xe9420d8d4708f2 0x38ec11989bb1336 0x314c218883d054a 0x1f6c3f08adb0f5e)) (q (w 0x23f447d89fd0176 0x39c470f89d713fe 0x1acc50386891b1a 0x52435c89fb00be) (w 0x39244fa8631140a 0x3974504886d141e 0x7140e88c868177 0x8dc330872f0ae2)))) (q (q (q (w 0x227405d873d1376 0x165c3708e7d10fe 0x1acc4fd8a0700be 0x4a443686890d72) (w 0x28247388d8d0eae 0x275c39b8a0d1cba 0x1d9205dc1491c3e 0x2c3c69840e38756)) (q (w 0x1634094834301f2 0x282461e89fa887f 0x1a2435d8de10d8a 0x1202318c0bb12f6) (w 0x18c450346b38416 0xcf465946318d82 0x2b140ee8d0c8fb7 0x16e43be87790afa))) (q (q (w 0x206c56d8a4d1406 0x1cf44dd83431a62 0x387c4eb89ff11fa 0x281472f84650292) (w 0x21b639b8a0d0f1a 0x18c605d863112f5 0x1ce45268e4f140d 0x2b2c31887651c9a)) (q (w 0x208c4108adb10e6 0x52407c8d311036 0x27d405d897b0756 0x387c4eb834310da) (w 0x5265078e6f1cbe 0x2e9c7128cfb1cdd 0x27d41d587db08f2 0x283c0a483dd1c6e))))) (q (q (q (q (w 0x1cdc50689ff11fa 0xaf205dc0bb12f6 0x2c6433a414984ca 0x21b625c8c170c63) (w 0x1d7245bc7290ee1 0x1cc43374ac5957e 0x17aa587cc0304de 0x1e0c5054c87830a)) (q (w 0x80c66e4d0d8176 0x37861a18a4c9b1b 0x23f457a844f0ef9 0x32d43234e1f93fe) (w 0x32d64ff88fd1c3e 0x282a70fc1f7015d 0x387a71dc0bb0d3e 0x8dc3334e1f840e))) (q (q (w 0x393611d8bfa9c93 0x19ba727c22d15a1 0x282a180c30105fa 0x5b272ec0bb0f22) (w 0x5ba72fc17103aa 0x2e4a737c39b026e 0x11d45074b938736 0x2aec464875d0b16)) (q (w 0x8dc35380ff06be 0x1d3472e89f50422 0x2802738c0bb1416 0x28347388e7b8e82) (w 0x31c0b84e719a1a 0x275c1cb8bef1a4e 0x23f41af8aef01c2 0x39f6108823713fe)))) (q (q (q (w 0x1ddc2f68b3d08e9 0x266c500842301fe 0x27d436986e50e82 0x2ec50586a71cba) (w 0x1c24227877a9cff 0x162c71a8a009d03 0x1cc43918bfb08ea 0x20845658e7f0cc2)) (q (w 0x282c3538a0f1cfa 0x27d410882370176 0x343450685cf1cba 0x191223ace711412) (w 0x11d42018a0d1c16 0x173c72e89f50422 0x39c655f866088eb 0x11d473ec78f1409))) (q (q (w 0x1eaa23ac0bb1416 0x1a9c07f87ab892a 0x2e3c3ae4e7f846e 0x2832742c29f1d07) (w 0x39fc5008d0d0e82 0x282c4bd847513f6 0x1d4471044758176 0x39ea710c0bb1416)) (q (w 0x34345068e7f8b4a 0x2ec50584751266 0x34445a585609d0f 0x1d04399899b1402) (w 0xd7c1ad83dd07fe 0x23244128ac716ba 0x3884743875d11a2 0x24cc0788d0d141a)))))) (q (q (q (q (q (w 0x25ec353823708ea 0x39744fa80bb1416 0x2d2e3698b4a88eb 0x1ccc50086610ac2) (w 0xd6c1ee87410e62 0x2b1c468882506be 0x283a688c8c916ba 0x27f41c989fb196a)) (q (w 0x2ec50588fb13ee 0x28044648b5d158e 0x382c72e89f50e82 0xe4e0788d11047e) (w 0xea421183371795 0xd7c07f8e7a91f7 0x23ec4cd83ff0476 0x27d4468882508ea))) (q (q (w 0x39fc1c949f79cba 0x2ec50589f71266 0xe4e05d8a0b0d3e 0xe4c4fbcd0d1419) (w 0x27fc57a8d068727 0x39fc3ae4cb591fa 0xe4c05d8a0b1c76 0x39744fa89f71c42)) (q (w 0x34362c28e349a0f 0x5bc4eb811f122d 0x27ec50180791662 0x280407f85a10b16) (w 0x11fc1ee84311a1a 0x24cc1d482111796 0x11d44ff88fd1a0e 0x282c71d875d0b0a)))) (q (q (q (w 0x27dc71083930176 0x32d247ece5d13ea 0x1d7447e83351bf2 0xe4c4fb8e211c76) (w 0x27d405d8a0b13fe 0x2fda1c9c4751cba 0x11d611d87ad18d6 0xe2a47ec1331685)) (q (w 0x332405789f7826e 0x27ee1d4833d066a 0xe224ffc64f1ba9 0x99415b4b3182b2) (w 0xd0c1ff8e4c9687 0xe4c73e4bcb8ea2 0x1d721c9c0bb1416 0x32d639387311ce2))) (q (q (w 0x19746db85470ac5 0x3436397865e9a0f 0x3941ad4d118ac6 0xdda6eac2370692) (w 0x3fc59e4df99ce6 0x382e2968778967b 0x38861a1875117f5 0xf1a71ac22f12f1)) (q (w 0x16a40aa4e3b87da 0x74c5f94e4d80be 0x2fce3c78a9883a7 0x130a4b1c96315f9) (w 0x12343414afd89b6 0x289a246c257048e 0x24fa738c40307ea 0x982739c0ff01e2))))) (q (q (q (q (w 0xafc00380110672 0x15e457e8b21057a 0x1d942bcc0510712 0x1441c481dd015e) (w 0xe14340831d0d0a 0xa1439e873917d6 0x31c15e4afd8d76 0x33340b84b218572)) (q (w 0x130c15f85d316d2 0x2bf4099813b00e6 0xc740ee80af1642 0x1a041c4838500a2) (w 0x1a1439d873d17d6 0x28a2342c6bb050a 0x324c5134afd8f2a 0x168c3548e4a9cf7))) (q (q (w 0x131273eca911c97 0xb40b74e7f8cf6 0xa2c1c44e8782d6 0x218416687a49d13) (w 0x7660ec8142859b 0x25608580950365 0x2c8c0be8769078d 0xb020bec7cf0fd6)) (q (w 0x27223f5c6c500f2 0x2502745c73b0e7a 0x3a3649f89430b0e 0x3a3e2cf858d1509) (w 0x3a3c53c859314ed 0x163450e4e8d9d1a 0x1934345866e9d1f 0x193434586608cdf)))) (q (q (q (w 0x27c2749c6e11d23 0x110423c4e959616 0x3a6658589729d2f 0x3a6e23b831f1c3d) (w 0x38a25ac5150969 0xafa74ec6c50b9a 0x1d941428e5109b6 0xa142bc44db8d8a)) (q (w 0x3a7e12b82c08af3 0x37c0ec4ea180e2 0xfac1f7899681bf 0x274c1f389b483b3) (w 0x12a42764ea383b2 0xce44ae44ed80e2 0x375e6eb85729d4b 0xce4034824f0581))) (q (q (w 0xae401782be9d4f 0xa0422e83849d53 0x13402783889d57 0x12ae255803e9d5b) (w 0x391c44f87170cd9 0x12543268c3d1126 0x3abe65d877c8e2f 0x3ac64b384211355)) (q (w 0xd72759c6770ef1 0x37ea75ac4010476 0x1dc446e886f112e 0x3ade386877a9bf7) (w 0x1b9411d8c4f1d21 0x3ae63868778989f 0x30b275dc8651135 0x3af624a85311bea))))))) (q (q (q (q (q (q (w 0x151430280f3179d 0x11e42278e1e9d7f 0xb243684ec18902 0x1e2c50f46d18e06) (w 0x130a762c7891d87 0x394414280511a66 0xe240ee83849a67 0x39a475d86629d8f)) (q (w 0x3b26326868f092a 0x124e24984991585 0x308e347864d1845 0x3b2e20a81870371) (w 0x387a09ec13d0b05 0x3b3623c847b066a 0x3b3e19e80690581 0x3a42644c4231911))) (q (q (w 0x265a768c23b0dca 0x37d42af4ed38846 0xa0422983849beb 0x332409f80ae88a7) (w 0x29c03d8b2a827f 0x130e02884c280f7 0xcd403d802f0571 0x341a03dcb2b0502)) (q (w 0x1adc34142b9845a 0x3b347128cc89a0f 0x1b9476989d29dab 0x1af45a24ed38dc2) (w 0x347a76bc285168b 0x11041c24d1f849e 0x3b6e24a85629db3 0x22d276ec23b1365)))) (q (q (q (w 0xa146834edf827a 0x227c6b285729dc3 0x30ec5454d6590ee 0x16142d4858f1292) (w 0x193434786609dc7 0x3b9e3c48aac9dcb 0x1cdc5564ee98e6e 0x2202776c3f71dd7)) (q (w 0x3bbe53a80150026 0x5ba446c88d0c65 0x2940398ef1828a 0x226644c87709de7) (w 0x3bd609485931149 0x10ce1ef8433122d 0x224a730ce6110ad 0x3840b64ef78fd2))) (q (q (w 0x134c2b1811f00a6 0x21dc42d88730ae6 0x125433188931136 0x12e42a2864d0d1e) (w 0x396c2b14ef98b12 0x12e42c484950ce6 0xd5a72dc64d0a8a 0x3ba454c480b9016)) (q (w 0x314c41887d49df7 0x3e46a283769dfb 0x12ec6e14d458686 0xa426e1c85310ce) (w 0x1e9c6e142918442 0x3bba6e1c5470a92 0x2202777ca750016 0x6ec0da8093030e))))) (q (q (q (q (w 0xb0c17b4eff882a 0x6b60b981ad079a 0x1312505c0bb1415 0x14426344c580a2) (w 0x13fe02884fe898f 0x292273fc04f1cfd 0x269c6954a4994da 0x29b671b8c26934f)) (q (w 0x1a123f5c3af0fd5 0x1b0c7504685873a 0x13b636184ec984f 0x347a61ec68f1879) (w 0xd3469e4d1f8672 0x2d9e1a28b669a57 0x39a2630c59f18c1 0xe5403d4d3d8b12))) (q (q (w 0x123635b848c80f7 0x234a18ccead0631 0x1a5438948d3881a 0x2ac620a8ab08e27) (w 0x38f26f6c4211bd9 0x1a5c5f24e378012 0x38f61ca8ed497cb 0x3592734c5971d91)) (q (w 0x1dac2f34d658ea6 0x22e080808a8bcf 0x2c3a702c7551c09 0x11c73a4b0f8eaa) (w 0x18be292862e9ceb 0x3af2631c42118c5 0x120c2494ea18d42 0x3af63a98ef88927)))) (q (q (q (w 0x371a0cdc0f30335 0x1a5438b4dc78d3a 0x32ce7058cb28e2f 0x34aa6d0c5251b41) (w 0x166c7504d2b81ce 0x39563518e549c17 0x1c326d0cd991b41 0x1cc0b34ea1814e)) (q (w 0x62c2f54ec98752 0x15142c38c809dab 0x19ca77cc5fd01fe 0x1d541378c591ad2) (w 0x20c444e4d698c9a 0x35a63488d689e03 0x1ebc3fd8dc70cc5 0xddc414882d16ba))) (q (q (w 0x19341a1875504de 0x1aa44ee4dc7846e 0x326e1218c9a93bb 0x1cf44e98e4b0e21) (w 0x1e5454b4f0394ba 0x1912783ca271e0b 0xe5c1c34f098b76 0x193456289e29e17)) (q (w 0x8d41138ad0958b 0x34ce6998764846b 0x2e9a26dc39d09b6 0x3c3602586490192) (w 0x11ec18780c71995 0xf52665c04b0902 0xb541794f0f8316 0x325c57387709e23)))))) (q (q (q (q (q (w 0x1bbc11d8ae78ece 0x2b1c62a4f138802 0xeb42e8876498ab 0x3c5e1a28eb49e2b) (w 0x3c4a78cc18b036d 0x2e044684f1b8bf6 0x12542d08d109703 0x2dee5658b7a9e3b)) (q (w 0xf4a1ebc44307ad 0x1e0c4f84f1f888e 0x1cf44f787431e43 0x3c963c489f09e47) (w 0x374269bc0e71a6d 0x3e42b04f2781ee 0x2ca415c835a9e53 0x32d41ad42b981f2))) (q (q (w 0x6dc0478cd89e57 0x62c5de4f2d8842 0x20741af4bbd882a 0x17042e984c29e5f) (w 0xa244bf88d29e63 0x2a5a110c21d0442 0x310c6a042899d86 0x28844be86a90dc2)) (q (w 0x310e49a8a15144e 0x3b0e35186af14ad 0x118a799c4151791 0x3c04601446391ca) (w 0x1a2c4c74f018686 0x1a5c54d4f35931a 0x118a34bcf350d46 0x1be400a4463861e)))) (q (q (q (w 0x3cde37d80149e6b 0x5279cc05f1ca9 0x25c00a4f3b977a 0xd0c6294f3d977a) (w 0x3b0c350898c9e7f 0x2a7c6208aa49e83 0xbe27a1c99313e2 0x131a125c24b1e6a)) (q (w 0x3cd627984eb0d72 0x3d0a77bc64d1ded 0x2f927a1ca27065a 0x26f451089d91e02) (w 0x2aa27a2ca231e03 0x1e3c54b4f478f22 0x3d2e3c18aac9e93 0x1b845544f4d9556))) (q (q (w 0x1e445134f4f953a 0x3d4e3c189d29ea3 0x3c64e83391769 0x326e13f8c9a976b) (w 0x28927aac3f713b1 0x3c7c5554f578f16 0x1cec3c1878b144a 0x2ab27acc2d7082a)) (q (w 0x1e445138f5b9e3e 0x1d047ac8aa91ebb 0x3d6620a82d70e76 0xbdc31188e5143d) (w 0x1e3c3c88f370eee 0x3c5de84151eba 0x33a27aecf3d05ae 0x25227afcbff164e))))) (q (q (q (q (w 0xe7c6034f6181f2 0x327e2de8c9e9ec7 0x527b2c7951399 0x10543bb8bbd0c52) (w 0x24d47258a149ecf 0x543108f049ed3 0x2ef417b88e5144e 0x105479e82d7001e)) (q (w 0xc443874f6b9ece 0x3dac28f80149edb 0x2ef41258f590966 0x105479e82d70012) (w 0xd041878bc88967 0xbdc47284b3019e 0xb5c17c8243001e 0x2a5a259c4151e7a))) (q (q (w 0x264c735894b1c32 0x2c2462c4e6b93e2 0x38424785870ac6 0x2b940b48f35152e) (w 0x27c44d08e6b0ba6 0x15141ec8f6d1216 0x2a3406580c7019e 0x1a0c18884c10682)) (q (w 0x87425986b90d02 0x3d6454082f711ca 0x3c5de824b153e 0x9244e98f5d1552) (w 0xbe41218f671326 0x12ce20a8f3d05ae 0xf4c4f884311ebd 0x2b965528aad1216)))) (q (q (q (w 0x2a7c4e989930966 0x92412183211ece 0x92c17c82f7044a 0x10545de82d71e7a) (w 0x39ae2188bc88967 0x9941458b7113e1 0x198455287230446 0x202456d8b5d1ab6)) (q (w 0x88a7afc237100e 0x39ac7af829f04ca 0x39ae35182d7046e 0x3d7e398872306e5) (w 0x3d9e2a281290ae5 0x2a7c20a8e6b147d 0x14640db4e6b8642 0x264c5df8bb49ed7))) (q (q (w 0x2aa436982ed1cd6 0x92c2598f5d1e6e 0x10545de82d71e7a 0x39ae5ae8d5a977f) (w 0x1ae45658c3914b9 0x3d0c62c86811042 0x264c4e98a9f13e2 0x3c1c2e886449e87)) (q (w 0x3d6400881bb0236 0x2ef42598f371552 0xbcc1248f5d0012 0x105416b8f3d177e) (w 0x392c7b1894a9e0f 0x1a1c35c8a5d0986 0x342400a4f6f8d02 0x2ef45df8f071ee3)))))))) (q (q (q (q (q (q (q (w 0x2a5a783c41505ae 0x32541028bc315fa 0x10547a180f91296 0x327c5464afd93a6) (w 0x2a5c4a58f031c32 0x2ae42888201018a 0x2dd438480151786 0x2a0436989f115fa)) (q (w 0x12d47ae8aa9153e 0x32744c9824b1eb2 0x9244e9821d044a 0x3cdc79e8bbf05e6) (w 0x3c0048bbd0966 0x3c1c0d481a507a6 0x6a620a82d707b2 0x6a44858b751edd))) (q (q (w 0x92c54f8f591502 0x32744c98f5d1552 0xbcc12489d3043a 0xb5c20a8f3d177e) (w 0x2b945de84b31e6e 0x92c54f8a27065a 0x274c1128c9d1326 0x3cf45df82f30492)) (q (w 0x12cc79b82d7082a 0xe6476c41a9977a 0x3cdc7ad81a895cb 0x10545de82d70966) (w 0x12ce3c58a288353 0xbdc472878b1379 0xb5c0078f3d082a 0x3b1257ec1a90492)))) (q (q (q (w 0x316407081bb0c42 0x39ea5dfc89d104a 0x3994247851f0c42 0xd044ec80cf177e) (w 0xf4c5b4830f0f16 0x239435182430eda 0x8940078f3d05ee 0x2bf420a82d70352)) (q (w 0x12546214afd9e76 0x3d8c3c58a1b142a 0x374c34386b90986 0xc84121876d1eda) (w 0x242c112824b05ee 0xbdc4728afd05ae 0x2ef416b8f3d0352 0x2bf67ac8415001e))) (q (q (w 0x2efe35c8b750d01 0x310e3c58f691435 0x10544858ae50965 0x19147624f0385ae) (w 0x3c1e26186830ebe 0x8047838d391d89 0x310c7b289bc9a73 0x34e408d81bb1572)) (q (w 0xf4c22c8bc31ee2 0x2bf417680110966 0x3c0048bbd05ae 0x3d640d48249082a) (w 0x17343254c439e7a 0x6a418e8ec51572 0x3c5de80151a12 0x14445e482d7082a))))) (q (q (q (q (w 0x310c35c8681002a 0x10545de8afd05da 0x2bf63c48a9885db 0x2f2240ec81d029d) (w 0x10540078e1f0886 0x34e6684862a9887 0x11f42408d1b0889 0xbdc79d85111a37)) (q (w 0x1db469c81bb0236 0xbcc1248bbd0352 0xb5c20a8f3d11ca 0x3c7ac80090022) (w 0x392c4ef4c439886 0x2dd43b086809a73 0x310c1108f1f0d66 0xb5c20a800f11ca))) (q (q (w 0x8843c18aaa8443 0xb5c20a81a91e3e 0x1ace1458f028443 0x3d641258bbf0e95) (w 0x3cf448581a90eda 0xb5c14582230492 0x374a3a5c415177a 0x1d2c35986cd16ea)) (q (w 0x6a45de8f3d0496 0xb5c20a890b1936 0x1d2e3c5897c8d67 0x2efe1108c9b0352) (w 0xbb610e822105d9 0x310e2e686b909e5 0x30e428c862b142a 0x31c0678b5d0376)))) (q (q (q (w 0xd0440480e10196 0x9941868e4319aa 0xbcc17c8223096a 0x1db43c18a2505da) (w 0xd0c7ac8a1b1936 0x6a437086b313b2 0x8845108bbf0d46 0x2ef416b8f3d0496)) (q (w 0x28921a0c4150012 0xbcc17684b58f06 0x6a451083410642 0x2ef416b8f3d0496) (w 0x1e2c5df8221082a 0x1e2c51042ed8352 0x92c5df82ed046e 0x10545de82d71e7a))) (q (q (w 0x3442176c2210352 0x27a21a0cac716ba 0x1e2c0d445198f12 0xde439383708c57) (w 0x8e424e8e6486e3 0x2c9c5ff43798d46 0x10c43c58f44964f 0x3cf412581a91792)) (q (w 0x92e20a8bbd05ae 0xf4c1878eb908c5 0x92c12482f31afa 0x105400782d71e7a) (w 0x32743a5424b852a 0x6a4125874a861f 0xbe40c18f6a88c7 0x2da42318243176a)))))) (q (q (q (q (q (w 0x3cf41258f33061e 0x6a420a800f05ae 0x58c08d424b9e76 0x234c70f80d10376) (w 0x240088e9b063e 0xbdc2888d091eb2 0xbcc124821d1e76 0x105479e800f11ca)) (q (w 0x346c08d416385ae 0x58c22282070376 0x342428882490e16 0x239478f82f705e6) (w 0xb5c79e80110496 0x3d6420a800f0012 0x11040b1424b9e76 0x242c0d4870b0966))) (q (q (w 0x58e20a82d70496 0x92e53d80f91289 0x6a217cc1cd029d 0x18ac512430f8f06) (w 0x1cf40b18221061e 0xc3c31589bc861f 0x58e0b182ed0442 0x8862e685b90985)) (q (w 0x3b32187c34306ad 0x11162068e25088a 0x118e768823b17ad 0x29d2315c3f30686) (w 0x52296c52d0ef2 0x356a3a5c6290c2e 0xdda469c23717ae 0xb82485c34d0246)))) (q (q (q (w 0x208253ac325045e 0x3541bb4b7b96f6 0x12e45c38c3c81ab 0x8dc1504b878c9a) (w 0x125468c875c976b 0xbf41504bbd8b42 0x17b41ee877685fb 0x9bc1b84bbf86be)) (q (w 0x18c3dd87a49793 0x188c20c8776993b 0x346e117835e9a33 0x86a6bec1330711) (w 0x77c23d4dd38ca2 0x3c0e11b8f2a9d37 0x11de1cb820308ed 0x15ba090c1210f91))) (q (q (w 0x4a47094f078972 0x3cde1ff8ac89e67 0x306279dc5850abd 0x1d045544f3d892a) (w 0x34ce1ce8d329e87 0x2a2c52d8c051539 0x202c1524f459546 0x16e4546480b8e4e)) (q (w 0x134a7accaa9152e 0x1ae43414f5b896e 0xdfc5c54f5d8982 0x1ae42dc8f5d0eca) (w 0x187c3078a4886ff 0x1b9435189e29ebb 0x3da635186609ecb 0x1ddc39f86d3153a))))) (q (q (q (q (w 0x1c8c7b24f6b8e46 0x29dc7258a869ecb 0x21cc6f54f6d94a6 0xd6c52e8a551046) (w 0x1c9439380f91c96 0x2c246984f6f846e 0x3dce3088ed49ee3 0xd6a7bacf6f153d)) (q (w 0x8dc35186e1159e 0x2cda7bbc7230e4e 0x11e410381f70892 0xf7419089650902) (w 0xd6c1ab8c7b01e2 0x8dc3938825101e 0x20843d782a09ef3 0xca44054f7b84ca))) (q (q (w 0x26027bec22f07ce 0x319a7bfc6bb0d72 0x2354633cf3d092a 0x264c4c685a31e82) (w 0x1c9439189871302 0x32406782be9e83 0x1c942d18f289f03 0x3e164128d309f07)) (q (w 0x1202633c5a318cd 0x2c2479e4f87884a 0xc601884b09f13 0x30020f8c0f903e1) (w 0x3e246984c01891a 0x31fc5564f898b46 0x25c41fb895898ff 0xf7c5134f8b9ce2)))) (q (q (q (w 0x3e363ad8a0b14da 0x2e6c51384011339 0x27c43ab8a8c9f1f 0x25543ab89669f23) (w 0x342401c81ba9f27 0x3dda684c09705e6 0x27ac4f28f9581f2 0x1b843304f9792f2)) (q (w 0x17a40c94f99846e 0x2ab22f4c1b10376 0x3e764db8f9b8802 0x3e7e1f58b551415) (w 0x3e864ec87571439 0x25b64aa875512d9 0x3e8e4ec87551445 0x324a7aacf5513e1))) (q (q (w 0x2b3c1ab4c9387ee 0x187c3078eee959f 0x3e9e262857a9f4b 0x2ba55cc52d1571) (w 0x14b45e340af8a5a 0x2ea62968ba8978f 0x2bd218ac52d0629 0x14b40fe4af58a5a)) (q (w 0xc66296831883fb 0x2e9a5d0c52d1741 0x14b45e14ba78a5a 0x33662968cd89787) (w 0x2da265dc52d1975 0x14b46644b698a5a 0x24e629689389993 0x239200ac52d0029))))))) (q (q (q (q (q (q (w 0x14b446f48e58a5a 0x4e296801291bf 0x35d2005c52d0015 0x14b45f74d758a5a) (w 0x351e2968d4697df 0x387a6bbc52d1aed 0x14b46f64e1f8a5a 0x1f6e29687da9bdb)) (q (w 0x38f2631c52d18c5 0x14b47574e3d8a5a 0x4fe296813e9d5f 0x27ea766c52d1d99) (w 0x14b40e949fb8a5a 0x6a629681a883a7 0x3b02796c52d1e59 0x14b45af4ec18a5a))) (q (q (w 0x3c362968f0c96bf 0x1aca665c52d1995 0x14b417646b38a5a 0x58e296816285db) (w 0x1d2a222c52d0889 0x12cc556452d8a5a 0x2bf657e8aac8e97 0x33ae6618ceb12e9)) (q (w 0x27a27d4c7531549 0x279a7d5ca850eae 0x1d4c4d84fad8ea6 0x3ea454649b19356) (w 0x27b43ab8a889f53 0x3eb63aa8fac9f5f 0x2a6e54387531535 0x3ec654987531509)))) (q (q (q (w 0x263e4c787531311 0xdf63be837d1909 0x3ece4f58757150d 0x3ed64ef875714a5) (w 0x294a7dbc0151121 0x296652c8fb98ea6 0x26241cc875712f1 0xe644f44fbb92fa)) (q (w 0xe647d94fbd943e 0x1c7469a4fbf9442 0x8dc1ab880b1042 0x34d602f87230e4e) (w 0x3f0650e87531445 0x234a7d6cfad1f5d 0x3a8465d4faf8dc2 0x1447e1c77d0ef2))) (q (q (w 0x29647258a9a9f8b 0x3cf62d18f3c9f8f 0x3f264f2875514f9 0x3f2e552875513e1) (w 0x34d653d8d3514a1 0x3ec2401c8030f89 0x29da7e6c5bd0b9a 0x3eaa53eca7d0ea6)) (q (w 0x27a27e7c5bd0b9a 0x2a3a7e8ca930eaa 0x3a9c5e34fd38ea6 0x3e2c7c684571562) (w 0x3f4c5534fd59246 0x3f6630b88c29faf 0x3f6e54c862312e5 0x3f7653c8f3d1521))))) (q (q (q (q (w 0x3f1e53e8fc7131d 0x3f7e35c878b14b9 0x1c9c53c8f711fb9 0x2c2479e4f718e4a) (w 0x3f865858f909fbb 0x392c5414fe3944e 0x39d27f2c9951542 0x279407a832f03ca)) (q (w 0xd6c6ea82a50542 0x20943da880f1ef2 0x29ec11b8661113a 0x1c9c50d8a611462) (w 0x29ec54086e10e46 0x111c74d8e4c83cb 0xfac43a8a0b0f6a 0x3dbc7ba8deb1442))) (q (q (w 0x1c9402f81e501f2 0x264a726c3dd0c6e 0x2dbc79e4e9b8f12 0x1b144ca4f6f987a) (w 0x318c6bb4f7594be 0x1d544b989f318c7 0x2ab45538f9d0806 0x3de61ee89271452)) (q (w 0x32a27f3c789144d 0x3fae07c8fe98bf6 0x286a7f6ca7d1f52 0x3f227f7ca271fd6) (w 0x29427f5cfcb1fd6 0x3fc652b8a5d1f2a 0x289c50d8f951441 0x3fd67cb8f909fe7)))) (q (q (q (w 0x3fde54f8e4b1501 0x27927fccb0b13d1 0x2a0a7fdca770eae 0x2ab44ca8aa11f2a) (w 0x3ff639d87390e6e 0x3fba7ffcca31f19 0xd441d88fff0f2a 0x18dc7468ffd0e6e)) (q (w 0x3e42800c73b028e 0x1cdc80083990f12 0x400e7f98fbaa003 0xec47fe87371ffd) (w 0x2a5a7ffc14706a2 0x1cdc14450058f16 0x401e29e8eae8513 0x202c24780531886))) (q (q (w 0xcb411b858d0636 0x2a047fb8a5d0d46 0x1cdc4918a9f151a 0x2ebc3c5873b0e72) (w 0x51c1a883b10e6e 0x3ff48008fff0512 0x1cec39c87372006 0x3ddc07c8a769887)) (q (w 0x1cec39c8ff50eae 0x3eec7df87371f22 0x1ce462184650732 0x1cdc3ca90049887) (w 0x29747ef8c5e9f77 0x1cec39c87371fee 0x3fd635c8c5e9f7f 0x310c7dd878b1f7d)))))) (q (q (q (q (q (w 0x1ae462f898a9f7f 0x1cdc7df8f410f2a 0x3efe621873b0e72 0x3efc7f9cff312f9) (w 0x3efe39b873b0e72 0x11943ad8f9f1fc5 0x2b2c7b289b49fc7 0x34c44b888211bda)) (q (w 0x2a347c88a811df2 0x1c9c4918a97153e 0x3ffe39d87390e6e 0x1e2453c8f951521) (w 0x3f8c39d87391ffe 0x2c2c7cb4fff8e6e 0x3db47f887571fee 0x3efc39d8fff1fea))) (q (q (w 0x310c7fe87370e72 0x3fd43c4898a9f7f 0x310c7df8f411326 0x310e39d87390e6e) (w 0x3e447dfc78b1f41 0x310c39b839d0756 0x39441108a989fff 0x2ab46458a290f1a)) (q (w 0x1aec7ff87650e6e 0x15e472842219886 0x248c7c885799d5e 0x15e2757c6bb0eca) (w 0x15e635d87651d5a 0xd441108eaf1f7e 0x310c39c8737028e 0x11ac1c242219ffe)))) (q (q (q (w 0x1a1414284db1c7a 0x136e35d89271916 0x21cc7e78f3d1f69 0x34c465488230bf6) (w 0x3ecc7fd80f91fc6 0x88426d8eaf0af2 0x1aec7ff87650b0a 0xd4439287271886)) (q (w 0x1cec39c8737028e 0x297c1bf8a988443 0x2ab47f28a290f1a 0x1ce439b8ff286ff) (w 0x1e5414444db8e76 0xec41bf837d09b6 0x1ce439b814706a2 0x297a144c2210e76))) (q (q (w 0x3fdc52e437d9fca 0x7245484c439326 0x168c6928c751952 0x3e7c69a80f91c96) (w 0x3b0c7f8805f0393 0x1c943938f971e82 0x335c621837d0eb6 0x8843b182890732)) (q (w 0xa2639b87390e76 0xdfc1be8fdf18ed 0x1cdc0a38fe51452 0xdfe110873b0e72) (w 0x3eec63aceb3146d 0xdfe26d837f0442 0xdfc3b285b91f75 0xdfe144822109b6))))) (q (q (q (q (w 0x1cec39c884506f9 0x3e5a1bec2890442 0x3fc402f8e590392 0x1a2435c8c431e82) (w 0x1d6c39287270eca 0xa2439d87390e6e 0x29e20e4c37f06fa 0x34940f248459cfa)) (q (w 0x3fc402f88451c9a 0x1c947a08f971d86 0x1ce439d8c430eb6 0x16e42de8b0b0e6e) (w 0x11941be81c90b0a 0x726110828906fe 0x2f0a0f2c7370e95 0x894369877d1d4a))) (q (q (w 0x20945658b7f0cbe 0x1254505887510e2 0x2e6c07c86a11e7a 0x289c5408a5d07be) (w 0x1c943918923153e 0x1d8c66b81e50eb6 0x3e2c39c873b0442 0x1cdc0e4839d1eaa)) (q (w 0x1b843508c668513 0xfdc50d8a21142a 0x335c39287230512 0x1ce439d82210ec6) (w 0x2a047c48a5c8513 0x1cdc3928727153e 0x1e2c1bec73b0e72 0x1ce47b88a5486ff)))) (q (q (q (w 0x34944ec474b8e76 0x1c943a5837f1436 0x2852422c37d0e76 0xdfc50d8a211f12) (w 0x335c39287270512 0x1ce439d82210ec6 0xa2473181c88513 0x289c3ca8f588513)) (q (w 0x211464987370eb6 0x16f469985b90ad6 0x72414486bb0442 0x2dfc0628b048513) (w 0x1f6c41284811966 0x3e479e83dd10ea 0x2a044f88a5d06fa 0x1cdc3928923153e))) (q (q (w 0x16f4699873b0e72 0x88414483ab0eca 0x29e2422c1c90d76 0x2bf44228b058f12) (w 0x1aec3b282210b72 0x1cec0e482890756 0x3c16c4c438e6e 0x3c7c23c83370fb6)) (q (w 0xf741f58a0b088e 0x1d2a633c3ab0eb6 0x310c07c8c671fd2 0x1cdc57e8cad108a) (w 0x1d942de85b90b0a 0x72414483ab0d76 0x3f1451b41c98442 0x3ea47e58795152e)))))))))) (q (q (q (q (q (w 0x8863c581c90e6e 0x77418e8ea1015d 0x792144cc850ef2 0x3ea2110c4db0442) (w 0x1442bf44db8f16 0x1ce47e34845809a 0x3ec2621c1c90e76 0x3ea41ce878d18be)) (q (w 0x72439b8fc11f5a 0x2e6a63bc2210d8a 0xe743b24c939faa 0x72439b8fcb1a4b) (w 0x31dc2de82210d8a 0xa243be4d359d8a 0x79442281c91a6a 0x7c2144cc770b7a))) (q (q (w 0x2a5c08f88750f6a 0x297451b857f1e7a 0x2a7c7d48a271502 0x1cec39c87370e4a) (w 0x7c60e48289098a 0x39ec1bfc3f706fd 0x31de0f882890e6e 0x29f454d83f71f11)) (q (w 0x31dc51b8fc114b2 0x1ce4392872703e2 0x72414484c50e76 0x289c649837c83e3) (w 0x72439b8aad1f96 0x1d7c3b182890442 0x29b47f7422183e2 0x1df451b8457143e)))) (q (q (q (w 0x7941bf8fa31f82 0x13140f885850442 0x72439d87370512 0x88674e8efa83e3) (w 0x21d44128f791a61 0x3ff41108a5f1e7a 0x2a0c3aa89f30732 0x1c943938aa71542)) (q (w 0x72439d87390e6e 0x3f2a110c1f108ca 0x8840e487371616 0x3f8c7f6428983e2) (w 0x51c7d88e8d06fb 0x8840e4873b0e6e 0x2c2c7e4437f83e2 0x1dec16a870c94db))) (q (q (w 0xd6c2238f1f19d6 0xf741f588251416 0x17ec6f58c8110ea 0x1c9c53680f90b3e) (w 0x1cec39c875b0e4a 0xa240f882210392 0x2a447ca898a94db 0x1cec39c8a6d14f2)) (q (w 0x3e544c74a6d8512 0x1cec39c8a7d1536 0x1de2144c2890392 0x21143be8ba71d42) (w 0x7c411081c90512 0x16f41be8fcc8513 0x1cec39b82890b0a 0xa260f882210392))))) (w 0x13146218a3714d9 0xdfa144c1c90512 0x1b1474e87650b7a 0xdf60f882890756)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098839976533167854894152990724),(5,14631403653),(9,14631403667),(10,14631403683),(11,1008895386771816544),(21,129659803073003585993244677),(24,1026932878649893001),(43,76171514163677233965932569),(46,136903627808966),(48,9740061028098951421956),(49,9740205143287027277828),(50,9740205152083120300036),(61,70125077104573321095487640),(62,900812294115631236),(63,900812294652502148),(69,26599504347338682325344261),(74,66498483964537087903080581),(80,14942214005766452543494),(87,95668115996806),(93,16711630906),(106,93696104699460626340290579),(108,130869245464505973024653331),(111,117658147291287),(113,1121523865061171369),(119,2048741264040418498981349084528648),(139,9150400301163470823544),(144,1022563257273840240219490779155),(151,10256632915856673923090),(152,3456776133339972999802994985281808532812906500),(158,118210789040275),(159,64986884076261718455615622),(160,819742003801809042),(161,963857191877664914),(162,963870386419851410),(164,8560118005452407636007),(177,102815948365981),(190,1924881752448672614255098183005977527084704378400391954438),(198,8080516166485946712196),(205,841883854731547916005938503693),(212,842268249014116476),(214,3501538259447418111501590360570534106826760242),(227,94905178111042243969409047),(228,1121523308794650649),(233,797232802361991302),(236,810742499315785787),(242,17047691456),(247,84628386437713650757304337),(248,1121501868317909017),(249,1947304459941199242945950717706246),(254,1013405584475758726),(269,124825206662251983023669283),(272,1144051202536153113),(276,1393944954803470532306562123364968728857985028),(280,89464347790447414392070149),(282,119988322805682997972582406),(293,8412670144302153113621),(302,1026919682631073957),(303,1026915284316102803),(305,869298094726373530),(315,10846928735012546469922),(316,10847144907794660253730),(317,10847144912193109418018),(324,1121488674178375705),(327,8560329690579020873890),(328,1035923583283822759),(329,126456052408487),(348,3791545929739032714090646036776848729871425542),(358,65798611401359282513404559324264660998),(372,71636086715060426458071173),(373,2548021),(374,8523238030302826962997),(380,84628054283725385901482004),(382,89464347794952113531158536),(384,108203214755541699262816303),(389,102266461061291),(391,1387141674270367780),(394,6936818033366131671174),(396,828762947555868816),(397,257522056795314166893839196185),(403,89464347776934416151093256),(416,1032474637598514423531754258452),(426,1318510144822341965204441815818260),(440,1396149973036613654),(444,13134644785965663854597),(446,1121506816120234009),(447,9187487472679618256921),(449,104465954168967),(457,837725059920863261),(467,833265447134036008),(491,7121289991997915218074),(531,1139514621720789020),(537,35665710021103761037115412),(543,26297272793356932942602248),(546,7121285486748617646214),(553,842274297670394025),(554,846779546565075101),(561,3800484175735438065709),(569,1121520016703406230),(570,309517654655852345188011122733),(571,58337681405931214381228185),(581,887298196832829572),(582,8523427179288354660498),(585,2150185509078721673959301611405318),(591,11953868503918762827780),(592,11953940561512800755716),(593,11953940565911115702276),(597,64382863798220936614838405),(598,1026937276964864197),(599,954875284611965060),(600,1026932878649892996),(601,17047224445),(602,136352327770176),(605,179226167279687),(606,179227241021511),(607,179227241136199),(609,14362935495),(610,15436677319),(611,15436792007),(621,1135033564296831041),(622,4726336288503675602130811822981265),(630,8449545644995675234437),(635,14942340130748496445506),(636,923326993851793540),(638,986377388634980484),(639,128107467563177),(652,123157517148214),(659,1648378493627318318),(660,114912656949392),(661,900808995714924616),(662,139103053308061),(666,12396644407632368042000),(671,123159329734856),(672,1076457628526428294),(673,123159329734800),(682,107598235323379625314517013),(700,5172631012894618704288844067709080),(712,1008923978503233625),(729,17114341535),(755,1022641234502095135462077472788),(756,465521675725584822268471689356),(759,17614238568164229386743450646725435398),(772,2150173130585465956269840052797468),(789,3800484178484351377453),(790,9298154428528259072029),(791,2150175607069896720337866078683142),(792,113945612425733335698423846),(793,1576312652513886238),(794,1576312102422495262),(797,93393098625440303915671572),(823,13208400242012121243686),(834,1121523313090568348),(843,126459139391593),(857,8523238035801056239773),(869,1049464070926041191),(872,1039906509222196338817910661165),(899,8449514108801221181593),(901,17047609574),(902,16040902830),(903,17047609518),(904,138555176222820),(905,31133566489239492302675988),(907,292186494068963530994658910278),(922,15643388478538002350130),(933,616561846789251406753610244121),(940,14647255291908456103990),(960,140203705983159),(971,14351864145614343290884),(972,14352044320389790793794),(973,14499438098204019703812),(974,11363757329598632009764),(975,1825580282690812405835944039596036),(976,2941271),(977,2515281263158786803703400460992540),(978,14610172612439680614406),(979,15089733908562725355524),(980,15089787958356128956422),(981,36573843421020160629440532),(982,765084727195193116863389728804),(983,3481897),(984,1582216129874555527191914881269764),(985,3514653),(986,3547417),(989,3252489),(990,3318025),(991,3350793),(992,14315015690164528848900),(993,3219725),(995,3350797),(996,124824616366432827151122451),(997,14462598659850004201478),(998,15385134061506068627506),(999,14794640053176776130566),(1000,15532708014095745040434),(1001,126033652970117782307250201),(1002,15938536383717355175986),(1003,3481929),(1005,1148524019731210374),(1007,30575955995033225141599889792096739348),(1009,3514649),(1010,84628386370166254490329113),(1011,3219739),(1012,15237560108916392214578),(1013,9187383869000824160409),(1014,3350811),(1017,846779546565206189),(1018,3547421),(1019,51675685662887813990250139063127580692),(1021,3481959),(1022,3252517),(1023,3186983),(1025,9924807708507631837218),(1029,294661163635078491800961581064),(1031,3547433),(1032,3219755),(1035,3481901),(1036,3547437),(1038,11400484171913575448596),(1039,3088665),(1042,3547445),(1043,2393542227302386202213211216969736),(1045,3449143),(1048,3547447),(1049,3383611),(1050,3416379),(1054,23576378033474275484352518),(1055,774708206148550700),(1056,1873563973359304792),(1058,14497276039),(1060,3219781),(1061,3252549),(1064,3252551),(1068,3481969),(1069,3514697),(1070,9187491964736656031880),(1071,14499618272979467206722),(1072,14610298737421724516418),(1073,7822320273704750841881),(1074,3514711),(1075,15053020595190753755202),(1078,2454463749140420897130723569901606),(1079,3449173),(1081,3514709),(1083,3383639),(1086,756693807639068712),(1088,139648849559684),(1090,12544182333624451440660),(1091,1026909785281298532),(1093,729668911339962396),(1094,1837521430901375006),(1095,3514721),(1096,963859390498111574),(1098,139650191532151),(1099,3449189),(1100,13171538285659498971196),(1103,3383655),(1105,954852191243370580),(1106,84628386437707053687554068),(1108,810737003167514676),(1110,864780198695960640),(1111,3023205),(1113,119860459126838),(1114,1116981777828708472),(1115,14020088505352952971324),(1116,855787295844049043),(1117,729666712316706840),(1118,1134996176338190460),(1119,12617996332616766644249),(1120,65893984305373307922112576),(1121,119860996178004),(1122,11437512784544503603222),(1125,8412471988114417819676),(1129,32644797613770723155132457),(1130,1026913082406707240),(1132,3416445),(1133,124826092412248034099478578),(1135,869292046472691846),(1138,58337570675921678262050950),(1141,62870636635070970534658181),(1149,9335065917327674777753),(1150,64382716314359581811826824),(1153,123709890470023),(1157,11437512780695071825939),(1159,14647012061241271173124),(1163,35665599345142918407176212),(1180,58337570702943275355152518),(1198,71333523232275341860118673),(1201,119860458913820),(1206,1035927980323299356),(1215,56523776100114064710279313),(1218,119860459012136),(1232,117659959255191),(1235,119860459044908),(1240,1035945573583085612),(1248,8412724196295184293984),(1251,119860459110452),(1262,89464237222574612355031048),(1265,107598382910851810972770345),(1275,7010591510957521100953),(1276,837758600931737658),(1277,58337423101966889293914246),(1279,2048768509300306193827614299308036),(1285,12483231802),(1289,797232803100295327),(1292,119860459208768),(1302,9150575971235953311840),(1305,93998336303003415255498774),(1307,136904298913990),(1309,102762089264516543759417349),(1311,16711122996),(1314,421969742677092898114105378711087295365124),(1316,136354073247864),(1318,11438129791437348683801),(1324,1035945575462133832),(1329,1148534466164719670),(1336,28412966877252667945926681),(1338,742796666966704734627153920041),(1342,1035945576267440212),(1357,1035953272983052388),(1367,126459139006569),(1368,76169337240737896247361660),(1369,1121523864993988761),(1370,7379512873936181411912),(1371,8301904132362797949085),(1372,1013405584475791494),(1373,3416373),(1374,3088693),(1375,3088741),(1376,3449141),(1377,2150158270771006118228631549427716),(1378,2454463748535957987331105765040169),(1379,3416405),(1380,1387141674270367764),(1381,3481957),(1382,2924853),(1383,267426484283635808378470940708),(1384,14647012050793696116740),(1385,212522434562944746281378621978594027842483066687766532),(1386,1582191371073917402547305542893572),(1387,25942680003081725013854013281011702741382419578886),(1388,119859250946199),(1389,3383607),(1390,2941285),(1391,3088695),(1392,71333560170801135491588236),(1393,1387177408666705940),(1394,1121502422638190758),(1395,309517654212945821691847933972),(1396,309521886043754398990496841748),(1397,309521886043754398990899519508),(1398,9187455939787927240776),(1399,11363649245956488470569),(1400,12544673261168609632338),(1401,1391678813230661720),(1402,1013416030708703366),(1403,11363649245956354228269),(1404,11363757354887399489581),(1405,11363464594523139973161),(1406,17047716064),(1407,886458763938104537794700689430),(1408,193140408490553001469529890820),(1409,1387141124380270633),(1410,123159530414164),(1411,7896107249999589056584),(1412,2793781),(1413,17114341559),(1414,217903139613466025860607934472),(1415,886458763938104537795170590761),(1416,138554371768541),(1417,886400735498763035597200613417),(1418,120960977461407),(1419,100065961246871),(1420,3088743),(1421,1071983720276500646),(1422,94906395879884483602112562),(1423,2089023),(1424,8560118005452542083217),(1425,2150158270771006118235229424582662),(1426,2393542229418190921537392270819348),(1427,93997782959210404656783396),(1428,11363649242107861958661),(1429,8560158545546373832840),(1430,977391630326628438),(1431,12147720276),(1432,8006715690937836839061),(1433,8412440461270913384512),(1434,2190750330703507660596640982794252),(1435,954858789118541908),(1436,833258850064728128),(1437,977391630326628436),(1438,36573843380488864300179485),(1439,13909241395078958186516),(1440,2531629),(1441,6789194545579271716903),(1442,1040449724912836774),(1443,114852565098906732856836125),(1444,114852565098906732856778781),(1445,139100838273117),(1446,12544177830023884120084),(1447,12544330953511867547668),(1448,68010047216041584393093256),(1449,574473094970082794893887996036),(1450,17114341563),(1451,125357278396474),(1452,1148524020469555354),(1453,4706083584322330994628697533776004),(1454,3416421),(1455,869292046204256390),(1456,841892317396766186440894095380),(1457,1139532214243139642),(1458,828762948092846230),(1459,1387141124380139545),(1460,105015240040582),(1461,7121271975400382447766),(1462,869295345141883030),(1463,2924885),(1464,11437512784544503603238),(1465,11400556267445663858724),(1466,139654017286331),(1467,574469467638996418572978274436),(1468,140203706032311),(1469,11400632832487955669028),(1470,13134626772667739963428),(1471,1387138925356941332),(1472,1697886199932551188),(1473,2793757),(1474,1121523864054464665),(1475,2393591759715254546336093397655590),(1476,13909390023763541131300),(1477,1040450275608436886),(1478,96716463916148333144834080),(1479,3088681),(1480,88521357598816),(1481,70126220757662197494259848),(1482,1697887299645505556),(1483,12580949703387970306068),(1484,103366643630143),(1485,1135001668459929653),(1486,11400484201054459166740),(1487,136902687924377),(1488,7010586999660439797894),(1489,869297544769233046),(1490,8560118009301034098824),(1491,1148524020670529670),(1492,77076142290422957528449158),(1493,206718655995932),(1494,8302025737800751775897),(1495,138549739921448),(1496,1148520721666203798),(1497,136351589564536),(1498,89464348029142592689324040),(1499,869298094726308013),(1500,7121298999747529793705),(1501,68009493651589786521206920),(1502,299617156803705807899793629220),(1503,93096623225728386392686612),(1504,55617081735402543207702664),(1505,1148522920890466438),(1506,127008023060630),(1507,6899906537417474179206),(1508,11437445230550092947478),(1509,299612925305010656780795355165),(1510,58337459977440638203617416),(1511,2535603290470436162648534027829268),(1512,8818588603513530818696),(1513,725165861937872960),(1514,9150611980239077974053),(1515,1607818055877279780),(1516,257522057164172482776318492708),(1517,2190750330402161762012256058769428),(1518,99135754527523827993837585),(1519,103367511432038939215175702),(1520,212947450041573385342862540804),(1521,1121523315238314134),(1522,13134644787066249322537),(1523,1387144423317872676),(1524,105563586240540),(1525,1044962120432017577),(1526,138548935073820),(1527,8523265057397478129798),(1528,118761685508249),(1529,17047486585),(1530,869299193029795985),(1531,11363757328498919055396),(1532,11363577188362316185625),(1533,299617156656059775173943246884),(1534,89464311009554755215458312),(1535,89464311135655545251635236),(1536,69823915520289693616095378),(1537,11437445230550093021225),(1538,1040457422434017446),(1539,968375087236694169),(1540,7708197100478522779962659396091940),(1541,12483649703),(1542,11437512782895236112425),(1543,855785096552456355),(1544,455615133428830169469295992983),(1545,9334975845334053494932),(1546,13872496543862593617993),(1547,1693419987257696329),(1548,102761941677051505598177305),(1549,1387199398496583700),(1550,968378385771602073),(1551,139653412757623),(1552,1139540462862344365),(1553,108203214751036999385817126),(1554,84627943648301887787311124),(1555,8449514110450958409861),(1556,968378385838825625),(1557,1121500773102174361),(1558,102762421346446116274118676),(1559,102762421305910970848714772),(1560,7221379649562506678158901750562836),(1561,102762421346442267177754644),(1562,102762421346442267177951261),(1563,3300804325418990862706597742833446748021923861),(1564,13134568224771998818340),(1565,972895730301067417),(1566,13134568225872584286281),(1567,12544200349672563974212),(1568,32644797613767974040444964),(1570,968375087236694163),(1571,11474343214599618478088),(1572,255045572327589054522597621764),(1573,1040435979876753577),(1574,1400686012485402712),(1575,31133566367624708634288148),(1576,217895582757038166813528195080),(1577,11437373172956055093273),(1578,1032535083446714748774889324564),(1579,101167350997015),(1580,11363649243207575085076),(1581,1582191373794443236556237485244420),(1582,12544339963460102823956),(1583,1121523865665216696),(1584,102763306790158905553362969),(1585,616552477171720317420596076678),(1586,574474001664461016664517189785),(1587,631424682789041882568849858613),(1588,267426484283635823224025587732),(1589,309517654655852345188011106340),(1590,7121271974300132548756),(1591,139649252008041),(1592,11437512780696078565398),(1593,11363577191111498047513),(1594,9408961002007695204567),(1596,17047691364),(1597,10920927384338698674184),(1598,240186059508878591315727818760),(1599,1144052856702607413),(1600,227807566732857313112256561172),(1601,2941225),(1602,136904298913942),(1603,120960977199261),(1604,9334921800491069710505),(1605,139652339515511),(1606,139653413257335),(1607,84628054247692739853574152),(1608,103370499912665271219404822),(1610,66497856833785376866992273),(1611,11363757331797655191572),(1612,70125113957525223174881425),(1613,1040434329870999715),(1614,1582206226354241226135316910358532),(1615,75264155635161002522738824),(1616,14497275927),(1617,17114292407),(1618,837765198806908986),(1619,1761415),(1620,35968937730808280984756244),(1621,8523251547150365302934),(1622,1148545463831879849),(1623,103367511405016791560798230),(1624,62870636635070971071570060),(1625,140200685731974),(1626,36573991008492346287743012),(1627,65289927187904618030112904),(1628,1013428676904353937),(1629,1148522920622030982),(1630,1535760461839351828),(1631,1035927977974489190),(1632,11363464595622852927529),(1633,1026913077574344741),(1634,309517654655852345188011122724),(1635,12544213862120780636180),(1636,869299743725060230),(1637,7121289990347640987785),(1638,7822230225905956069522),(1639,12544200349672563974164),(1640,8707903660212067082409),(1641,118761685459091),(1642,257507548283359593711190442004),(1643,127008090284233),(1644,631407757643095328478094033030),(1645,36573732681995178113146921),(1646,7121289985950198530201),(1647,9408708775136103604384),(1648,869298092913451057),(1649,56825896815999337094086801),(1650,117659958976631),(1651,9298280528768270303304),(1652,11437445230550093045801),(1653,1026915284315185189),(1654,41209982844859937989801820802660958360),(1655,869299743993495686),(1656,14631403655),(1657,1008916275814670421),(1658,59157542089216054855065195877165727765),(1659,106115422715932),(1660,140203706032315),(1661,837755300986986549),(1662,13872496543862459400265),(1663,7121271975399778336903),(1664,8412471985915394564120),(1665,65289410679062857581273236),(1666,106115691372688),(1667,1040457421292904614),(1668,507612242114560930430376452229),(1669,963853891261898837),(1670,13134568226422340083780),(1671,13872496543861586862121),(1672,7221379650771543236786418746949652),(1673,968378385838825619),(1674,881506399244266231986502672420),(1675,455615435660289574526656888980),(1676,1139540463197839517),(1677,11363464594522804396052),(1678,89464348038150891455676424),(1679,6789181034780523896965),(1680,465521676315952699018382164108),(1681,20098011648214207498070929200274128598880740376716),(1682,1121523865061089449),(1683,9408708773487305949344),(1684,108203214782563847118823462),(1685,15237393441090730926099),(1686,118761684787223),(1687,13134536690777708666916),(1688,11363577188362316300313),(1689,9187523510827922940073),(1691,12544200349672429264915),(1692,495231025565569714135125794841),(1693,742796666782169733297973993489),(1694,103366957998189880329822233),(1695,89464347758918368374235141),(1696,10920801280799883427865),(1697,139102986403949),(1698,292179540974397115527594188822),(1699,77076142272406910624071814),(1700,139104864895076),(1701,7221379648655332684584615657373716),(1702,11437661403332206805030),(1703,6004209806643857652893100311650340),(1704,252563344724350988826827685894),(1705,420603628787006256175701531918310716899334),(1706,107598235323386772274618404),(1707,9408875411621388148896),(1708,144294679113628446740587288344055836196870),(1709,13134568225872584024105),(1710,1144041314314805449),(1711,13134969046789176180772),(1712,12544222866021097381913),(1713,2810137),(1714,1022571721747150195846537592854),(1715,107900466719733738002497604),(1716,31133566412661804620914708),(1717,56497625724535842859483891440925409293),(1718,11400556238304780255240),(1719,1261056275853246471),(1720,7221379648655221950059385349939220),(1721,32644797613767974376046633),(1722,76471679362600695548346502),(1723,75262753561000464883122310),(1724,224496517633718386492145986908729745885438107503951876),(1725,837768495126552637),(1726,828762947891437715),(1727,732932442903541832069157298212),(1728,12544222869320035377172),(1729,1603340298196131876),(1730,7822230220408129495172),(1731,136352395354232),(1732,136352394838070),(1733,11438129808479778914326),(1734,7121289985950198505625),(1735,7971868418978875625020946746196004),(1736,14610312254268725903426),(1737,6936804533563640938629),(1738,562205623273948927328412147479558953918485),(1739,1860053724232704050),(1740,1531272257522393108),(1741,65305221574669726230795419363173744660),(1742,10920940892388331929605),(1743,31058292583779672107377354354880662830898529665044),(1744,56494705102122083458993476406652141588),(1745,13134568226422339739683),(1746,105564659392553),(1747,17114710079),(1748,819754096349077556),(1749,11363577188362718978073),(1750,7121289990347640938637),(1751,108207679151342560238952546),(1752,1013430876867469472),(1753,84628054184644544429195281),(1754,138553096503420),(1755,31058125321384038766863754439154514044222273798148),(1756,1148524020201087126),(1757,11437512782895235981337),(1758,138550612820068),(1759,8276064954694311554513083642109972),(1760,89464348029139843910148101),(1761,2194621922103783093433431190290740097091464054401415561220),(1762,9408708764687051710504),(1763,257522661737785269782520864790),(1764,1531274456747122755),(1765,12544200351321898524740),(1766,11437445230550361497641),(1767,864790092890742843),(1768,1032473428561955796012945801221),(1769,124825317342716425280978979),(1770,11363649242107258019859),(1771,59489889687644719326815724927050891286),(1772,13134568228071808999492),(1773,84628054148616846921859080),(1774,13134563722822712401961),(1775,12544182333623511449619),(1776,11438129791437348708377),(1777,8523404677778193956936),(1778,14056833363716612964420),(1779,119686534117683002794442758),(1780,1049462423001047200),(1781,102763306790157805840179220),(1782,77078208348276662251790470),(1783,7121289990348513476753),(1784,703177749821822150881258446868),(1785,12544200349122673451028),(1786,2109598406346506581414622848909320),(1787,8265010643660253265948),(1788,421996660355358394052522362193109764456468),(1789,20771662155537440301522509057554415676),(1790,107599010100150317097525289),(1791,1121502422839517334),(1792,108207678930658481849253958),(1793,463926290647719977),(1794,272378244514438206082985115689),(1795,84628054184646193965113349),(1796,1013430327178862752),(1797,30528956027997586175721480),(1798,11400416626716331769881),(1799,13171389648178554486852),(1800,2190757759251544686370865824809028),(1801,292179541232683067103909191702),(1802,2089190),(1803,10920801279150615986201),(1804,250093207596888775321025060889),(1805,2810197),(1806,292182262422707962826025648148),(1807,869290396399935622),(1808,36573843362459620370456612),(1809,7121289990348245041297),(1810,7121289990348245016721),(1811,17114644673),(1812,17114644663),(1813,11990680904179520684036),(1814,29319661241962540315353113),(1815,103367511432038939215175750),(1816,4381530368342877992108847482986632),(1817,89464347812967062064930824),(1818,6715371477258046119973),(1819,465521676315952699018717667461),(1820,7969822186295729070103),(1821,777463219196379063835288641562),(1822,7121289989798489202822),(1823,8560118005452541960325),(1824,217903139613466045104141926420),(1825,10920927384338698674214),(1826,10920927390936103985190),(1827,2190757759251544668352068463411268),(1828,107598382910851808959569961),(1829,3726625148993387438105),(1831,982954919004746136508650536964),(1832,1121523314097316009),(1833,118780098020886115820675078),(1834,37782658375505168960921608),(1835,1013428677709660317),(1836,9408888943311595176119),(1837,2393581855892634958362446972370964),(1838,12482781242),(1839,7969822189595405746312),(1840,12138371980050819596356),(1842,13134644787616005259300),(1843,65304004585526153747135320181203599366),(1844,255046176679849920945535090713),(1845,15385071002865149321257),(1846,17114062999),(1847,65288746528717261757423752),(1848,1135012663307706397),(1849,954846687443263509),(1850,1582191373794258791636246970105860),(1851,1072082673599152034199323746312),(1852,1765463836863447070),(1853,138553499058240),(1855,128106528039079),(1856,140203236270255),(1857,1337635617702215768),(1858,299617156656059768576068075556),(1859,7969822190145161576581),(1860,1040432681274597526),(1861,16710795316),(1862,1008923978503487577),(1863,7896071203610115440665),(1864,1603340847884836900),(1865,1603350193733672996),(1866,1148556456397602870),(1867,7121289991998519304368),(1868,106115154280476),(1869,138549740183592),(1870,1121520015763841193),(1871,70126146975193350909526149),(1873,1135006073687089211),(1875,8560118007651766509701),(1876,8560118009301034123397),(1877,1148519072331587753),(1878,12349530247),(1880,7896075762185391144988),(1881,140203370799303),(1882,93091900251237576618647572),(1883,140203169136814),(1884,17114644654),(1885,2924887),(1886,4381456082568430915963916080717860),(1887,2535603290470288584192343247396889),(1888,77076142290422958602297478),(1889,125357748199465),(1890,15033958525),(1891,101167352037535),(1892,58336906516562834594365585),(1893,66497819940297229112336524),(1894,58337681405931763667280006),(1895,70124818809616195195641989),(1896,1603338098971156525),(1897,7121294491744822140980),(1898,120960977428637),(1899,1040449724912951465),(1900,869297544769233062),(1901,102762421305909871135760404),(1902,9150359745673321422885),(1903,74961333807872046344994936),(1904,1040457421293019305),(1905,74960706550984906830979145),(1906,13134568225872584187940),(1907,17047715937),(1908,17047691361),(1909,17047691388),(1910,1144051198912340021),(1911,17047437516),(1912,4381530368342877992108847482945672),(1913,4381530368342878032642343640907921),(1914,84628386433217747979804692),(1915,107901130937641026630336562),(1916,29319661241962540181110813),(1918,2474746155116667824822939088732185),(1919,628940037776913479627451900052),(1920,4624864813620432626024280010244137),(1921,6247281772059056059876542721105940),(1922,138553498501185),(1923,846786653983331405525146026057),(1924,1013430876867133593),(1925,869299193969320086),(1926,77077323008149414388957321),(1927,986392784616775837),(1928,56826413396900891879309452),(1929,37782658519623655907237908),(1930,1121523865665151129),(1931,93091900251240875354857492),(1932,66499000599488434414002316),(1933,309515538777341526818572050452),(1934,7221379654700699738004498948890644),(1935,1148524020469555370),(1936,138550679904310),(1937,12215296054),(1938,138550679707702),(1939,1032473428561955796012945842181),(1940,102762089264516544363667481),(1941,6247281772059056059876542721064980),(1942,5172559200885515615945678212251782),(1943,1265544484197007380),(1944,136903761911961),(1945,292180146544152111757304176665),(1946,75263602228335191608819848),(1947,11363442076524667445268),(1948,309515537891785217990958850073),(1949,12544763301824874299460),(1950,102762421292397422382063641),(1951,11437373172956055117849),(1953,136353737048184),(1954,74959525675627517491986504),(1955,138555109113921),(1956,138553498501241),(1957,17047715961),(1958,17047716088),(1959,1135043460841013357),(1960,138551351017593),(1961,138550545686580),(1962,9298023804337721360437),(1963,136352327770232),(1965,99139259480963673385107464),(1966,1139547060267884664),(1967,1396170314471628838),(1968,9150269673679700271125),(1969,1121514516997521561),(1970,1603346895064113193),(1971,846786653429897556466059370521),(1972,13134568224772870971428),(1973,7221164291521391303586470078783524),(1974,564565343267803042475728511001),(1975,267426182052122370021991555097),(1977,123709756498077),(1978,1144051210186719272),(1979,4612222002311939301396),(1981,11400839995867630174216),(1982,35969380322044067627474952),(1983,1121524415822626856),(1984,8560230603689764896913),(1985,102763085406710922584956953),(1986,15975263206789704204313),(1987,9334921797191997849757),(1988,250089580634908450249656123417),(1989,1135012669683114037),(1990,9298280515022428282933),(1991,1135012670756855861),(1992,1135024766056366199),(1993,963870386285371420),(1995,4624914331221561319386302367834137),(1996,107599010100150317097590825),(1997,1144052847911280685),(1998,1144052855360430133),(2000,963875885588340800),(2001,1035933479626268736),(2002,139654957113565),(2003,126458334470344),(2004,1135033564296872055),(2005,1008923976489951328),(2006,126458199982199),(2007,37782732347132897147633705),(2009,1026938374999433316),(2010,963880283634851912),(2011,8043744298617606799446),(2012,963880279406862408),(2013,16711942209),(2014,9187487456735156240438),(2016,1035945574925262912),(2017,140203169079430),(2018,140203169210551),(2021,1135033562149388407),(2024,1035951071812313184),(2025,139652338999399),(2027,139653413519479),(2028,9335047913376606036052),(2029,1144053408404865052),(2030,93393246190384046278090777),(2032,9408974502358665887863),(2033,631425591549622086975032369205),(2035,138551350796352),(2037,41875347346375277053223119540571250713),(2042,1121523315909402808),(2043,623990696393527666154492207129),(2044,1148541063234584630),(2045,963886880704618580),(2051,9408852902420485169286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c7e88eab18cd 0x8840e48737152e 0xdf40f882890756 0x7241be8fa68e97) (w 0x2ac222437f86fe 0xfac633896d1416 0x2c2c7e58feb0806 0x1d6c3a5837f0b0a)) (q (w 0x8840e4873b0e6e 0xdfe0f882890756 0x3aac43a8c671f09 0x29f454d8fa91e7a) (w 0xdfc51b8a591f5a 0xa241d5837d098a 0x1cdc39287270442 0x7c40e4873b0e72))) (q (q (w 0x7c63c88aaa8393 0x2a52110ca290392 0x72451282898f2a 0x287a1bfc78f06fb) (w 0xdf41bf874b8f22 0x18543138a4886ff 0x189e00a852a8c2b 0x29224b6c6ab1301)) (q (w 0x25bc4c7c6290c2e 0x27bc1b78e4494b3 0x18a47ec436f9322 0x29f61ee8f6a94db) (w 0x7a40a787df06dd 0x9947b5842912de 0xcb47b28e431366 0x1ebc3f181470776)))) (q (q (q (w 0x21cc79485ed14fa 0x208456587251046 0x1d0453f80f906b6 0x1cfc5ea8727153a) (w 0x7244c88a2506a2 0x25bc3118a7c86df 0x31ec0a6835508ce 0x2b2c3d781c9065a)) (q (w 0xd6c56088431042 0xdbc3be84310e4e 0x2f543a08a7f01f2 0x8841a8873f153a) (w 0x724512899106fe 0xd563c58aa88443 0x8860e48a250442 0x16dc66b436f8f22))) (q (q (w 0x1f7e3c18a268777 0x1cfc5104a7d8e82 0xeec50a8e4b1537 0x1d3c50e874d1446) (w 0xdbc3ef8a7d1436 0x25f21b7c22106fe 0x8841b78a7d8f22 0xdbe3c48aa88443)) (q (w 0x2a52621ca950392 0x1d046214c678f12 0x72453f8c438392 0x72439f836e98ef) (w 0x1ddc3698f689927 0x2aa44b785ed084a 0x2b2c6f58d611e52 0xd6c411882110e6))))) (q (q (q (q (w 0x1c9c6498a9d17aa 0x8841a887250e46 0x31dc2cf80f90392 0x3e6263bc1c9152a) (w 0x1e145564c938e46 0x34d663b8a990e82 0x2a0a722cabf0cc5 0x2c2c4f64d359a6a)) (q (w 0x31dc3a08f489c9b 0x398c3c18c769cc7 0x8843a88a629cc7 0x298e69a8c771cc6) (w 0x2a5a69ac78f18ed 0x1982731cd350e7e 0x21cc5658f291696 0x8dc1ad88231042))) (q (q (w 0x2a5c54889c1084a 0x88439287230e4e 0x31dc53185a501f2 0x31dc3c18d351cc6) (w 0x2c00a80169697 0x1b4c6104e7d8026 0x19842f689ad1843 0x21cc5658f291eca)) (q (w 0x8dc1ad88231042 0x34d454b8a911382 0x1c9439187271cc6 0x298c2d280f90442) (w 0x100c64049c198ee 0x1e144b48d358c0a 0x3e42d28b4b1382 0x1c943938c7714c6)))) (q (q (q (w 0x1d5422689ee8f0b 0x2aa24e0caa30efa 0x2d2e0e48a638e7e 0x3eda63bc73f1559) (w 0x3392731c00b0026 0x1cfc74a4ea19616 0x2d2e5a58c770ea2 0x19842f68c21136d)) (q (w 0x21cc5658f291eca 0x16941ad88231042 0x1a9c3a08a8301f2 0x2aac5568aa1046e) (w 0x72439287230e4e 0x27ba610c2211696 0x724752c7571616 0x16dc66b8aa29d5f))) (q (q (w 0x392c4f78a5b0eaa 0x1d043be8a7f089a 0x2aa454e8eaf1516 0x1922757cb4b0392) (w 0x2bc4ef853d0b6e 0x279447c8e4b15ea 0x1134228844f13d6 0x1d4475087410efa)) (q (w 0x308475787511d2a 0x2d2e3c282211696 0x7245558c218f06 0x1c943938d349d2b) (w 0x3abe3a28a7e9a6b 0x17ac5244efb8392 0x296a794c6470a76 0x3e0c2c28f4199ae)))))) (q (q (q (q (q (w 0x5cc79485ed1902 0x208c4198873078e 0x2b8c5518a8b1036 0x2bd43aa875707d6) (w 0x113c5d389ef1416 0x1df4218844d088e 0x3e439287210e4e 0x2d2c0e4891f1df6)) (q (w 0x3bee11087851d2a 0x3bea7a4c77d1d29 0x392c53f4c219842 0x19146d885af14b6) (w 0x27bc57a87571516 0x36c60e48a9d123e 0x2bd432285af1f2d 0x36c43a88ce511f2))) (q (q (w 0x2d2c7a4844d089e 0x8843c28e951842 0x23747a787708f0b 0x282c1f583571582) (w 0x1c9c5ea877d088e 0x1db40e483510e42 0x3a543c287830bda 0x1e161108b4b1842)) (q (w 0x26444ca8dc50441 0x25ca110c1c90f0a 0x2fcc55547859c7a 0x37c1c64b4b8392) (w 0x308620c83d481bf 0xa226d8c7951449 0x3b545244dc58392 0xa040574e958df6)))) (q (q (q (w 0x115c06f8c209df7 0xfd41ef89671406 0x1aac34f8a5681bf 0x3d6628284d09e93) (w 0x3d9637d8ed51165 0x37a312c6251cf9 0x33945448a8d050a 0x199206fc74f0e9a)) (q (w 0x3a945454f6b959a 0x6ea7b8c1c91d4b 0xbcc16a8e1f0c2a 0x22d408c824f0126) (w 0x111c64d88b9066e 0x10044b78a0b1366 0x247c1ee840307d6 0x3fe43c78c428233))) (q (q (w 0xdfc5a58c430ea2 0x2a2c3a98aa28c2b 0x1d343a78a889887 0xcdc66f4a899886) (w 0xfac2008a0b1366 0x25bc6408e1f1887 0x1cfc5548d350bf6 0x1adc6568795144a)) (q (w 0x247c11087250e4e 0x3de60e480f90b3e 0x6ea7cac6fb1491 0x38dc0478f2d1b0a) (w 0x25bc4d98e1f131e 0x2d7c50583e907ce 0x1df42288447174e 0x3a041ee891f06a2))))) (q (q (q (q (w 0x2d2c30a837d028e 0x337a71bc1c90442 0x24c17982d51c3e 0xcdc1ad88b5044a) (w 0x20942238c9b1172 0x25bc43a8a0b1366 0x34d46f583eb0802 0x1c9c1ee8e371552)) (q (w 0x167c48f82210e4a 0x185453f80f9152a 0x337e1be81c91696 0x1df42c184311a99) (w 0x2a2c260868304ca 0x38f435e89ef0eae 0x25bc79e842514b6 0x17f456d88731552))) (q (q (w 0x32a440d88230bf6 0x2a741be8cdf1a62 0x88439287271ef2 0x3e454a859f123e) (w 0x7245a5861514fe 0x292437d895c86fb 0xce445a818b049e 0x6a45e388b907aa)) (q (w 0x25bc4d98a0b08ae 0xf741fa83f307be 0x38f20d4caa9123e 0x2c2c5124615884a) (w 0x2a8c3aa89ef1b8a 0xdf65a581c906fa 0x37e3a780df1439 0x337e4fa83e912b1)))) (q (q (q (w 0x28326a6c3df13f1 0x1e3c1be4dc587be 0xdf43a88b4b1ff2 0x14ec777437d86fe) (w 0x62c0c3888111d6 0x82419c808f036e 0x26dc5078c9b178e 0xfcc1ef89731fb6)) (q (w 0x18dc4938a2907ea 0x6a4512437f87ba 0x30c69186fe8353 0x1cfc323853b019e) (w 0x2d2e3118ab90eee 0x337c1fa83df12ad 0x115c5a58cba99bf 0x115c66f8ca708ba))) (q (q (w 0x6a406f87410efa 0x51c1a8876d06fe 0xf741be82210392 0x28941fb81a881bf) (w 0xdfe6e28a268353 0xdfc6e783f713e9 0x31fc651837f86a2 0x346206fc0df194f)) (q (w 0x26cc50586231d2a 0xfd41f983df12de 0x346266fc1c9144a 0x26644eb86231eca) (w 0xfd41f983df12aa 0xdf466f875113b2 0xfdc5544d1981be 0x34647aa8751144a))))))) (q (q (q (q (q (q (w 0x2aaa06fc1c901be 0x328c5044d19983e 0x6a43a68a2307be 0x72406f8d190442) (w 0x337c3a68cbe8353 0x6a47d183f71f96 0x297a06fc37d01be 0x1cfc76b8aa11e7a)) (q (w 0x2a0c698882310e6 0x37c39287270e82 0x2aac3a78a8f0442 0x28263be81a98392) (w 0x130c79e8d071539 0x288e0e4872514b6 0x147c37d832b1365 0x77c05f8a4908ce))) (q (q (w 0x288c29e86470bd6 0x32ec50583c702e6 0x123c504843108ae 0x20cc43988431832) (w 0x206c4118ac10bda 0x3e42c68d311952 0x1c9c545874114fe 0xa1406f87250e42)) (q (w 0x247c1be81a90442 0x182a05fc1c9144a 0x22142f082cd02ea 0x20cc43983c5078e) (w 0x168c40d88231952 0x3e46988a0b0162 0x115c65d8a5b1106 0x3b5c3ac8a7f0862)))) (q (q (q (w 0x2fc2b587410efa 0x29ac521891d123e 0x72439287210e4e 0x19ac06f86370442) (w 0xdf40d4876d06d2 0x6a63c88a1c817f 0x1e4450d451f8e9e 0x285479e8a9a8c17)) (q (w 0x34c441188730f22 0x1d0428f8b450c16 0x37c3928727017e 0x289205fc221050a) (w 0x2fc0e4860b86aa 0x1a1c27f86808eb3 0x1f7c3c8875889ff 0x218a05fc759017e))) (q (q (w 0x1d0430547598b4a 0x1d0479048638392 0x218e05f88630ea2 0x1c9479e83bb14b5) (w 0x7244f787571516 0x28263c58a629107 0x21cc4418a23953a 0x289453f8d311046)) (q (w 0x2fc06f837d0e4e 0x276206fc8630392 0x37c05f87510f22 0x37e7148d18817f) (w 0x2fc551875513de 0x72406f48638392 0x218c3a6875113da 0x7fc0a040bf817e))))) (q (q (q (q (w 0x17b42b4864501b6 0x237432f8771091e 0x1c844108ac11596 0x37e2d7857d0e46) (w 0x218e2d7820b1cad 0x2aa47a786a101bd 0x25bc0788359153a 0x296c3a28b0b10c6)) (q (w 0x2aa42bd81190982 0x1c9c7b887410b5e 0x7245558221028e 0x3ca206fc0bf06fa) (w 0x111c5d38a0b163a 0x3e0c2f6877d0862 0x206c411883310e6 0x1cfc5548c431a62))) (q (q (w 0x1c9c35b8cad15ea 0xeec52d891f0e42 0x2aac05f82211d4a 0x72406f8a7f06fa) (w 0x2d2c1f4896e8233 0x3a042238ba71416 0x2aac48f83510efa 0x82c4b7488387ba)) (q (w 0x220c5548c431a6a 0x3cf443a88251a62 0x296c2d18119153a 0x29fc07c8ea50776) (w 0x51c392872701be 0xdf40e48aab0442 0x72455589c1017e 0x2c8409f40df817e)))) (q (q (q (w 0x3b5c35b848d00f6 0x1ee1ca8285188a 0x249c1ee83e90f09 0x1c943938f888233) (w 0x46403d8aa114be 0x1d3c54789271dae 0xa1476c8a0f028e 0x37c44a8395183e)) (q (w 0x2a0a03dc221017e 0x3d2c03d81198e82 0x100c4aa407b81be 0x4fe3a0886313e2) (w 0x275c5a583e912a9 0x1df47408447174e 0x4fc1ee88f906a2 0xcdc55b413f9616))) (q (q (w 0x275c4cc8955088e 0x27c41f584010806 0x27aa09fcb0b027e 0x1d0439f89e51f12) (w 0xeec4ef87250e4e 0x1ec750813f1616 0xdf405f80df0ea2 0x2c2c79081470442)) (q (w 0x37c3a880bf00f6 0x1d343a8807b1c9a 0x22d203dc0bf01be 0x32545e340bf9a26) (w 0x12543548bd881bf 0x2a0454f8a5d046e 0x253209fc7230e4e 0x40c45641c980f6)))))) (q (q (q (q (q (w 0x3d8c33d8c3a8443 0x1c8c3548d5486fb 0x7960f28aaa8cf7 0x2faa3c2c6bb1a49) (w 0x13123c2c7851e62 0x1d94431c6bb0d8a 0x220e2e0813b0b02 0x5b45b48039056d)) (q (w 0xe224e0c06d1d0e 0x157a531c39b050a 0x2ade39284950b36 0x252a58ec78b13e1) (w 0x2d2e03d8b458f16 0x5c25f5c13f1325 0x1d40574c438402 0x32fe03a8c429953))) (q (q (w 0xe1c1468137015d 0x337e7568cbb070a 0x2942689c06702e1 0x294a2c7ca770b1e) (w 0x163e2c785870b36 0x34667dd87371cf5 0x2f66391872717b1 0x337c08580671885)) (q (w 0x3e3c1fb84571562 0x19e1cf8f8d1f16 0x250a621c7371fcd 0x1cdc5a54d238f1a) (w 0x1cec3c58bea9697 0x19c1cf87391fea 0x346439b8b4b0ba2 0x324325406783ca)))) (q (q (q (w 0x3842af81710bda 0x31a41078beb90e6 0x324c3708cdf1136 0x3b0c51384950b12) (w 0x1cdc50d8a151442 0x174439d8ff50e72 0x24d44be8a1d073e 0x1ec392872300ce)) (q (w 0x136a033c1e51a32 0x19c26dcfc10e6e 0x337e09d857c80cf 0x2d2c49a4d258b72) (w 0x34640338d251a6b 0x1ce42bc406780f6 0x1e122bcc39d06a2 0x2e822bcc5790d76))) (q (q (w 0x136a3c2cead1976 0x16e469144db8af2 0x1ec39b87651296 0x1e3439b894a8af3) (w 0x15e44318a371286 0x136c1ce807b126a 0x19c1ce84db1106 0x37c505406783ca)) (q (w 0xf741f983df1366 0x1acc45a40df923e 0x26cc505810b0206 0x263c1f983df01be) (w 0x401a06fc3f512de 0x3acc27944db923e 0x296c2e784db09d6 0x202c247849500a6))))) (q (q (q (q (w 0x29fc19686a317b2 0x1ec4a480df0e82 0x2a745448795152a 0xd444c88a0917aa) (w 0x13ce30c8a4889b7 0x28940f284db06a9 0x16ec2be44db80ce 0x4ec3ca8a950af3)) (q (w 0x136c512807b1292 0x3f142c044db80ce 0x22d2359c13b0b76 0x202e68f83391782) (w 0x1ec23c2c39b0f09 0x10d421b85070046 0x2b2c1e382e50cca 0x206c4108833102e))) (q (q (w 0x220e39187210e4e 0x205c332849b1af1 0x1c8c41b8839112e 0x10dc1638ad49073) (w 0x20e41e383cb086a 0x220c1ae810101da 0x10645058ad90bba 0x263c0d981bb02e6)) (q (w 0x29ac3908727032a 0xe221e5c91d1486 0x8ec54e44358736 0x202c59089b30d6e) (w 0xe6c099878500e6 0xe6c1c48225050a 0x298c5444437850a 0x188c30d811c9073)))) (q (q (q (w 0x220e35e86451c7e 0x2a743a08d2f14fd 0x220c52d84c31a0e 0x3841ae88211596) (w 0x10dc1a8872702e2 0x4cc40589b3041e 0x20e43c28073050a 0x1ec4a4839b1512)) (q (w 0x2041e5896e9107 0x12546348b3501fe 0x341c54e86a10dca 0x56453f8a5b0986) (w 0xcac44185c70b9e 0x1cc107880b1366 0x20e409987850162 0x2a2c1cd872301be))) (q (q (w 0x25245448437050a 0xd543ca8a9500f6 0xf2e09d8a6281bf 0x5d43828d8f0f95) (w 0x12dc0cf867102f2 0x13ac54e85fd0d12 0xec6138a7f0582 0x290c53581130072)) (q (w 0x10de0708079123a 0x2b4416582cf1645 0x68c2838023059a 0x17f40bc81750aca) (w 0x10c453f83c7078a 0x22d405f80d3020e 0x1ecc4398acb086e 0x208c4108833113e)))))))) (q (q (q (q (q (q (q (w 0x1c84393835d1036 0x290c53587250e46 0x38413e8265123a 0x33405881df02da) (w 0x5bc100896f0196 0x25241cd813b00f2 0x2dbc2b2402380f6 0xb2e39287230cbe)) (q (w 0x5e40ba8ad10599 0x1c9c1e383c502ee 0x1c046d382cd8e42 0x1fbc419889f0ce2) (w 0x1c8c165849b15a6 0x2e0c2b242cb8bfa 0xb2c371865d15a6 0x29fc27585fd096e))) (q (q (w 0x29ac39281130076 0x1ec4a4891d1486 0x8ec11f80e107be 0x20cc3f742cf845a) (w 0xb2c3718ad3059a 0x29fc61d85fd096e 0x22d405f81070862 0x8fc11d822d059e)) (q (w 0xb0434486c3153a 0x8044b78023044a 0x29ac05880cd0196 0x282c1ef891d1486) (w 0x9941e58aa31762 0x77c0b680e104fa 0x37c09d807902de 0x8e03d89490736)))) (q (q (q (w 0xf2c01184c50b01 0x252406f87850276 0x83c54a402380f6 0x1e14039816f0046) (w 0x252406f813b0736 0x40c45a402380f6 0x8040b380bf8216 0x37c2dd82888597)) (q (w 0x10d4011807b1292 0x289426d80df0276 0x79403d80671292 0x19e03d8d348047) (w 0x37e4bc87571311 0x3e42167c7571509 0xf2e7d087370f16 0x15fc004815f16a5))) (q (q (w 0x17043b2873b051e 0xf2c39c84c10d72 0x3f2a0afc02300ce 0x57c7d187370f16) (w 0x18446da415f8046 0x19245e18f090a76 0x1e5454b877d040a 0x1cdc4918f8b0b82)) (q (w 0x19c1e583df0176 0x10d60f2802307ee 0x2c0098015110d 0x1e2c39d813e886f) (w 0x10d439b873902be 0x2a09fc737175e 0x3c24456850f0c22 0x287c5e98cd30c92))))) (q (q (q (q (w 0x3e3c1bf82ed1fce 0xf2c2e087371f16 0x19e09f802300ce 0x2f6424a873b1435) (w 0x1ce47618a21046e 0x4fc033897d142a 0x19e0f28e1502be 0x250209fc3af1565)) (q (w 0x2ba0afc9310eae 0x397c0b88f930402 0x1ec0af80e101fe 0x1e341678b1c85db) (w 0x1cdc7c887650ba2 0x1aec03d815f075e 0x1c9c5ce8358859f 0x1cc05743cb8e4a))) (q (q (w 0x10d60b581710272 0x2d2a26dc0131175 0x1aec01182cf027e 0x2acc7d042cf80ce) (w 0x1aec16789351672 0xb3e033802300f6 0x19c64988755128d 0x131451b878d1fa1)) (q (w 0x19c439b8b9f1f96 0x19c1678fa31f5a 0x22d2033c02300f6 0x36c2167c257048e) (w 0x3d7478447ef80ce 0x247c3bc870903fa 0x1fbc54a860b03fb 0x1d5455187571516)))) (q (q (q (w 0x1ec4a4802313de 0x2532011c06703ca 0x2fac44d4067875a 0x12542c48c9318d2) (w 0x297c54189950dc2 0x1c8c57e8a8f1542 0x25341068aad0e4a 0x1ae47568bef00f6)) (q (w 0x1ce43b286890d76 0x2534645873b00ce 0x2bf23f7c73700f6 0x253439b87ef0ba2) (w 0x80c61b47ef80f6 0x3fc1ee880f12e6 0x324c7bb8bd9113a 0x2a0c4ca8495046e))) (q (q (w 0x1a2439d8aa114be 0x19c39b8aad0eca 0x1aec35c81c900f6 0x1ec03387390eca) (w 0x7242e0894c8393 0x1d920e4c07b0fde 0x57a3f7c3991cb2 0x57e03d81c91616)) (q (w 0x2f641f58b550175 0x24fc49d84950d52 0x72439d876319ae 0x3404495815f128a) (w 0x1cdc4a587390756 0x1e244a1483980f6 0x1cdc3b2894b0b72 0x111c70f847a9107)))))) (q (q (q (q (q (w 0xfac20180bb1252 0x21144988aef07ba 0x252c72c875f1d02 0x19ec44e88250e6e) (w 0x1ae44958d011276 0x1cec49f88830d76 0x1ec4a2815f1072 0x3eaa0afc7390392)) (q (w 0x3c545858f910f12 0x1d7e39b815f0392 0x3e447f18aef0a31 0x19ec44e88250e6e) (w 0x1ae47da873b1ff6 0x1d7c35d80df046e 0x1ce40e487ef1f66 0x11ec22380ba8a33))) (q (q (w 0x135a05dc3dd07d6 0x14c32588398a5e 0x23e417685ed0ab2 0x2ec577835d0ee2) (w 0x216c46e85190422 0x227444d8897104a 0x1b8424a82370cf6 0x3ed47fd80df1d02)) (q (w 0x1c9c3f78f911f66 0x72439d87390e42 0x1a2439b815f075a 0xbb63af86b90d76) (w 0x146639b8fe10391 0x21cc2af85fb1f55 0x37c24a8c931136 0x2c2c7d98fb51ff6)))) (q (q (q (w 0xbb42c285d10a32 0x1d7c34486bb0d72 0x57c39d87390e4a 0x80c0b840df8392) (w 0x30d4070805312e2 0x216c4398c5909ae 0x198c44e889b104a 0x166c2988495046e)) (q (w 0x2a5c52e899313e2 0x1ce43918a81153e 0x7243f787370e76 0x1d9435c86bb0d12) (w 0x57c1d680df0b82 0x1ce43c48a9085db 0x1e2452a451985da 0x1cec582475f8d72))) (q (q (w 0x80c4b4488385da 0x316457780ff0176 0x20943c489e91316 0x1c8c370865f113a) (w 0x125435d86890fde 0x1d94176875f1106 0x57c1d680df0b82 0x1d9463a85190392)) (q (w 0x57c1d680df0b82 0x137426240bb8392 0x3ab47858c3b1992 0x32342e0813b0eca) (w 0x19e033894d1fae 0x1ec05d86711616 0x3f443c48fca81bf 0x2ec03387371616))))) (q (q (q (q (w 0x355a0afc02300f6 0x13120e4c3ad0422 0x3eb451b864909b2 0x174478a82110392) (w 0x2ec03380df02be 0x2ba033c02300f6 0xb3205dc20d03f6 0xa2c1c240df8922)) (q (w 0x1a8c649415f916a 0x25bc0638f868393 0xb3607080ff02ce 0x2c2c176c0671555) (w 0x21c17244d98046 0x22bc38f40878dd6 0x14663be82ec89bb 0x32540d887730359))) (q (q (w 0x3844d9896f011e 0xd5c1ad8b0307d2 0x224c44e8833104a 0x26445ea87210e4e) (w 0x2ec39f84651672 0xd4403d89491d02 0x19c48f8ba70862 0x111c505846f08d2)) (q (w 0x6b601182ed0a32 0x6b4338c67b1e81 0x2a2c54e874114fe 0x2f5426c89ef0eae) (w 0x1cfc2328b391322 0x19c011807b1292 0xf9c4d941ad86a2 0x111c5d38a0b192a)))) (q (q (q (w 0x2adc4b785ed0efa 0x2f6443983dd186a 0x19ec24a86a91136 0x2cb42da8a5b14fe) (w 0x26445ea81ad02ca 0x2a7423283511672 0x2a54011891f0e7e 0x27bc3ab8a8b03fa)) (q (w 0x1ec4a482ed09b2 0x1d0453f41ad80ce 0x166c24a83ca8b6b 0x1d42408a5b07ba) (w 0x8c0b782cd018e 0xf2e03d80671292 0x2a2c4108acb0ce1 0x332c0b846718eae))) (q (q (w 0xd5c1ad83dd01c2 0xf2c3938bd50ce2 0xd442da8519174e 0x2a2c0fe8a95035a) (w 0x2a7426c89ef0eae 0xbb474080bb0e7e 0x19c48f807b1292 0x30d452d46718046)) (q (w 0x3b3c41186bd10e6 0x47411d803906ba 0x108c21289b312de 0x10d424080e107ba) (w 0x4d4338899116be 0x14642288ba70796 0x7f454a8a9d0e4e 0x6b42da854f1516))))))) (q (q (q (q (q (q (w 0x1cfc26c89ef0eae 0xbb448f8e810176 0x8c033807b1292 0x3b741ae41fd86a2) (w 0x2d7c24083dd0846 0x21d44128c591322 0x8c39287270ac6 0x17a21e5c067123e)) (q (w 0x25bc09a84251b5a 0xf2c07080ff059a 0x14642288447174e 0x16145968a5b092a) (w 0x2a2c0d685b503fa 0x2a7426c89ef0eae 0xbb474080bb0e7e 0x19c4a4891f0046))) (q (q (w 0x19c75741ad80f6 0x208456581c883fb 0xfac0fe8a9d15de 0x2aa428c84471416) (w 0x2ce44c88aab035a 0x25241cb89ef08ca 0x726033802300f6 0x7f603381ad06dd)) (q (w 0x27bc3ab857d1515 0x1ec4a48023072e 0x125c06f42cd80ce 0x21cc1b8856504ce) (w 0x206c4118adb1066 0x29ac39280ff15c6 0x2ce44c8891d1486 0x25241cb89ef08ca)))) (q (q (q (w 0xfac033802300f6 0x25bc06185e881bf 0x19142f680df0c92 0x4d40ab8789152a) (w 0x335c52d82cd023e 0x1d5c54581ad1552 0x1ec4a4839713de 0x11a422884310392)) (q (w 0x2e9c05884471416 0x247c0118aab0a32 0x16ec63340df80ce 0x37c0d68aa90393) (w 0xe5c4f787571516 0x19c03d89490046 0x8c7528aaa81bf 0x3c3463342cd80ce))) (q (q (w 0x37c0d68aa902de 0x252455580230a32 0x2ba2176c06700f6 0xec33b86690da6) (w 0x474217857b04b6 0x5c43bc80e1035e 0x2a543228f0d0bda 0x1d14176813503fa)) (q (w 0xd4439087270902 0xb3406f807b1292 0x14642238a0b07d6 0x6b455480231556) (w 0x17b4516425b80ce 0x1ba40708ae70f12 0x26cc4c88171045e 0x96c46f8b5f018e))))) (q (q (q (q (w 0x114406f807b1292 0x282c1f5891f174e 0x8c5558519088e 0x72403381ad1552) (w 0x6b4554807b1292 0x264212dc2cd00ce 0x19f433b811d1c7e 0x15ec704861117aa)) (q (w 0x14ec0708a4915ce 0x19242f681710ef2 0x2a5466986451e1a 0x2e9c50583eb03fa) (w 0xd443708519088e 0x1ec4a4891f0046 0x37c55581ad1552 0x19c12d8a9d059a))) (q (q (w 0x1ec4a482cd0392 0x37e03381ad1552 0x2aac06f8e810175 0x19c4a4891f0046) (w 0x1d546c440df80f6 0x8c03380df1546 0x19e1cd8caa8047 0x37e01187911451)) (q (w 0x6b601186ad1ef9 0x6b44db8d751e95 0x14c5d18a0f124e 0x1d3c547813b02de) (w 0x1ec4a68895072e 0x33220d6c0df0046 0x6b44ca806700e6 0x2a3c09d892702de)))) (q (q (q (w 0x253406f83970e9e 0x19e011889500f6 0x19c2dd8bf30045 0x1ec4a6874f151e) (w 0xa345b540678046 0x19c06f83970176 0x249c3a78a8f0276 0x8c44a807b129a)) (q (w 0x37e3c8802280cf 0x24d20d6c07b126a 0x14bc26841c98f22 0x96e3c7802283fb) (w 0x2ba146c0df143e 0xf4c1ea82d50306 0x287466f89d8859b 0x1d443a781ad01be))) (q (q (w 0x147c01140df8046 0xa342dd81c8835b 0x8c03d80df035a 0x2c00a84da81bf) (w 0x19c58580de835b 0x19c3c789e880cf 0x25c20e4c0230ea2 0x22ca146c9b50842)) (q (w 0x1924322850f0c1e 0x339449885bb0422 0x8c3a8807b00ce 0x3c8206fc0df0392) (w 0x19c06f80230ea2 0x134c5ee806080cf 0x96c3598a9281bf 0x2a2460f894713da)))))) (q (q (q (q (q (w 0x1d6c3a6875100ce 0x22d2011c07b0046 0xd7a033c24504a6 0x1704555407b87ea) (w 0x40c08588a28393 0x40c08588bc84a7 0x8dc24a8e4084b7 0x41408888b485db)) (q (w 0xbe017807c86e3 0x1f605281d702ce 0xf2e6bd837f13a5 0x2d745638cf51859) (w 0x19442f744d3892a 0x198c2698d4b0c9e 0x136e6a688a889b3 0x14664bb83f71325))) (q (q (w 0x2e6c4e983fb132d 0x2b1c11b84d88a3f 0x94a26cc49516ba 0x32bc4884253821e) (w 0x35422f7c0450092 0xe4c50346698a46 0x17f407f8cce8ce3 0x17a40ed81b08cf7)) (q (w 0x1bae30b81b48d67 0x340c38ce3015d 0x1c9e0258ca88e43 0x3bba3afc3f314e9) (w 0x2cf23f7c6170c52 0xc4c14848838bfa 0xc4e1e983850523 0x225655d8ac716c1)))) (q (q (q (w 0x193424a8e0f0cc5 0xe0c77d838a915f 0x1cc10081668707 0x251e08180169167) (w 0x9de3cd880104ed 0xada4a3c10b128d 0x3b444db49ed8502 0xcc419c80ae945b)) (q (w 0xc6251bc243056e 0x4ec0b6816b018a 0x19343488dfc94eb 0x2a8e16182229527) (w 0x2b3a559cc830ce9 0x22d255bc72d0e52 0x12c0b64acf8226 0x1adc2468b9295ab))) (q (q (w 0x1f5c466448d850a 0x2ba611d835e95b3 0x2e2257ecebd1541 0x18a582cc17092a) (w 0x268a58ec7bb093a 0x198a590c9af092a 0x147404c4b35893a 0x14760c586ea8133)) (q (w 0x882284c5090ccd 0x3fc56442218216 0x184e30986248dd7 0x2d7462c855b0cc5) (w 0x33a432688291576 0x8e459a46258d22 0x2d4c01e84ee966b 0x2d861378d289697))))) (q (q (q (q (w 0x1a6c33a8d2d15fd 0x15246404b6b84de 0x13662cd84d89707 0x6425c4c1111b25) (w 0x3984268419183b6 0xf625c9c6a1092a 0x2bea0c8c3d30322 0xcc47884b9b87e6)) (q (w 0x147620c851c975f 0xaf434180531eb5 0x2f660768dde9783 0x2e0a5eec1011651) (w 0x2c242b34b8381da 0x2fae080849d17ba 0x40424e8b9d17b9 0x9e610a8278973b))) (q (q (w 0x134e2ce86a509a5 0xaea60fc24d06cd 0x12f261bc24304fe 0x1bec3bb4c67909e) (w 0x300a63ac62918d3 0x319c6574b27964e 0x319e5b9830e9807 0x320e0768cbd17b1)) (q (w 0x1422645c2471101 0x212425045058a0a 0x2e0e1a48b828a13 0x159a62acabb18a9) (w 0x185c78c4c8d8936 0x32a635d8d329927 0x2862655c0530575 0x185c76a4cbd8df6)))) (q (q (q (w 0x120c3328a3c9993 0x6c3d84ccf8912 0x28ac5f18a4099a7 0x367c62e4a2b946a) (w 0x32bc6b181509483 0x2b8618b8ae097c7 0x25bc08bc163022d 0xdc2574cd79366)) (q (w 0x12be1a58a0a806f 0x338e326869113c5 0x19d2033c0671321 0x162425c8caf0f42) (w 0x33963478e5a8f43 0x33d62a285891e0d 0x19b624284890cd9 0x3466301849b0abd))) (q (q (w 0x92612c82491169 0x5c212cc5cf1971 0x4e40b74cb980e6 0x343668685649a47) (w 0x2a7a692c19d0abd 0x18840094d2d8e26 0x23c18a4d338c22 0xa8a6a5c1b51a6b)) (q (w 0x12402180471566 0x35367878db49567 0x6d26a8c05f0545 0x6da6abc1871a66) (w 0x122432f4d7b9572 0x187c6344d938906 0x4c005862698d3 0x367e16f86fe8c4f))))))))) (q (q (q (q (q (q (q (q (w 0x34c26d3c589185d 0x2b1c15c4dad8686 0x2c246174dc59576 0x22d2617c5891592) (w 0x29026e7c1bb0126 0x335c60f4a418e56 0x307e4b784131366 0x15926efc11f195d)) (q (w 0x1cc15b4deb8e5e 0x184e30d86129bfb 0x2dc21e5c4650795 0x8c4624b718046) (w 0x38261068ec8918b 0x308a707c5a71dc5 0x1243344c238ea6 0x33d63a98cf48cd3))) (q (q (w 0x962649c4191925 0x8c7094259841e 0x2b9e1f58ae69c27 0x33926a2c0231a89) (w 0x1a746e34ce58ea6 0x10ce01184329b8f 0x3192714c7571e65 0x3c51b4c658b7e)) (q (w 0x2d863488b60946f 0x355a1a4c3491905 0x8c5fd4c83882a 0x245e011891697f7) (w 0x1b42592c0231649 0x58c77f46d18ed2 0x2e1e3478b869aaf 0x27021bec5c106f9)))) (q (q (q (w 0x77403e49c1800a 0x1c8620a872080fb 0x334a4ffc48913fd 0x1d4c3d04cd38166) (w 0x2b163488ac48f43 0x136271bc7571df9 0x1c946e144d98d52 0x143c28887769b87)) (q (w 0x319635e8c649c7b 0x2d8233dc5870cf5 0x1b643684b618eaa 0x1b663a98b868da3) (w 0x2b125c3c04319a5 0x1a945de4ac58e9a 0x22be34788ae977b 0x370a5b5c75516d5))) (q (q (w 0x1d0c4e84cd38a8a 0x126c3718d0c9b87 0x3fc1fa8ac89a1b 0x373e05f8dce9c83) (w 0x393639f8743139d 0x131272bc72709d5 0x16dc5c54e598b6e 0x397e376865e9cb7)) (q (w 0x15ea4f1cb5d13c5 0x44c6894e6190c6 0x39ee07f8c2e9a27 0x2b3a743c03d0915) (w 0x18342794acf820e 0x177c2a5856e89e7 0x3a8607889169d2b 0x219a6bdc0971af5))))) (q (q (q (q (w 0x17aa36fc6f30dbe 0x3c462846f3962e 0x3a961a58c5298a3 0x3ab62a28fdd18e5) (w 0x35e07280d7029d 0x396209841112a1 0xd7a209cd5f09dd 0x9f445a4d5f846e)) (q (w 0x3ace39886649d5f 0xdd413a827318b5 0x1cc4722427386e6 0x3400288ba9c8b) (w 0x1ee07f807a9d93 0x3b3e5de83531a21 0x274a6e5c5f31b95 0x145c01b4ed587ea))) (q (q (w 0x145e1fe8ed4806f 0x320a6a5cd4b0371 0x340848ecb1a6a 0x198c114865e9907) (w 0x25ba114cdcb13fe 0x1cf448f89b3059a 0x1cf41dc42cd81ca 0x28ae5158a428773)) (q (w 0x1a417485151491 0x3c3c1e988b512ba 0xce445c836302c6 0xb3460f89b312de) (w 0x374a072c0e50e7a 0x1cf466b42cd85a6 0x1cf455540e581ca 0xd9a174c77d05a7)))) (q (q (q (w 0x2c7c25943638772 0x38bc53243b988ca 0x21dc45f495d8a46 0x3db44c44c1f9036) (w 0x2076094881c99af 0x34d607c8dad0b1a 0x317a3c6c78d1529 0x70c17c4c5f8d8a)) (q (w 0xe7462f8ca88387 0x17bc6b18d6e85f3 0x25726b1c58d0ad6 0x17f40cf4ecb8a4a) (w 0x25c43108a969dab 0x1a8c119829e9daf 0x3b8e2a385609dbb 0x297218bc3170e19))) (q (q (w 0x317c39c8aa51a5a 0x3ada552c2f9073a 0x32d45fd4c5f993e 0x2a42696c23b193f) (w 0x2afc78e4eb78e72 0x2a6255fc6a50eba 0xd146404efb9f4a 0x2ab439b81f09dfb)) (q (w 0x366a1dcc3b9163e 0x86431988891ca6 0x72e2f281cb0d9e 0x72a10cc2db0445) (w 0x21941e283c70bde 0x14942448835158e 0x29c471b8829105e 0x15ac094834b06ea)))))) (q (q (q (q (q (w 0x72e3b3858d0a8a 0x72a16dc4570709 0x227433341cb8eae 0x61c6998c828913) (w 0x274471489ee8bcb 0x18ce3c889d08bdf 0x2a2a367c4b90e2d 0xd144eb45ef8bde)) (q (w 0xc742304a718686 0x17e62fc8c8c9907 0x2a44646c23b1871 0x29026cdc9ad14aa) (w 0x262a520c7690ed6 0x3bfe5488a551c96 0x39662c18e590af9 0x3165b480c5057d))) (q (q (w 0x3d1a58ccb190eb9 0x3c3639e87430f16 0x27c2788ca3f13a1 0x2f0278ac9ef0e6e) (w 0x1a844c88c31044a 0x2a7433b8e4b092a 0x1614132873f0ef2 0x2dc455483b514b6)) (q (w 0x396472d85830afa 0x216c4398acb190a 0x208c410811f15b6 0x3c546d68e131036) (w 0xed678880f9028e 0x3522388c7111551 0x1c463888bc18e6e 0x321672c804d1f85)))) (q (q (q (w 0x297417c8ff71325 0x8fc6db42f99552 0x30c46888547045a 0x20844398acb1e7a) (w 0x12543508c731046 0x290c52d8a0b0b46 0x1cdc22b891d14d6 0x32141dd82f90efa)) (q (w 0xee42a78465076a 0x195c7868f1101f2 0xa2217cc78b0e22 0xbe4144cf050e6e) (w 0x2eca17cc7910f16 0x1e2c1dacf11147e 0x38a439b8a8c9767 0x17be1a88f150bde))) (q (q (w 0x554233832d00c9 0x36fc52087bf03d2 0x36845ef4c858772 0x2b0c09281771a93) (w 0xf1c328864f0bc2 0x210c4428c850fd2 0x20cc43b87e310e6 0x206c4118ac1173a)) (q (w 0x31cc1a28ead1dfa 0x115c65d8a0b0162 0x3e401186370efa 0xee45d985ef0e22) (w 0x290c535891f123a 0x2a2c2c685450f16 0x17863c5828905f2 0x119c0a581e91a91))))) (q (q (q (q (w 0x2b2c42182a51b06 0x2b0443b88730f5e 0x357c40d88231042 0x264c19686a3046e) (w 0x3e40118637154a 0xee45d985ef0e22 0x1cdc546858d0a8a 0xa243c582f90bc2)) (q (w 0x36f44e9414b8f16 0x1e440a541e99c9a 0x1cf43a38a9c8297 0xbe6335870c8513) (w 0x1e440a5846503c9 0x1d743e988c88297 0x8c2d286a5092a 0x1a4127803e8bc3))) (q (q (w 0x4c22c8d7a80d3 0x17be0c38d331172 0x1bf428886210c8d 0x24c5d78ab905f6) (w 0x129c62f470d849e 0x2ac46da806b0a72 0x115c3f98bc71e1e 0xf4458881b88fe7)) (q (w 0x23c19c897f05f6 0xf7412680e51786 0x26cc08b891f0e8e 0x25bc1f28a0b07f6) (w 0x52c1a883b507fa 0x115c17440e58e7a 0x9242f2878c8373 0x45c0a380e506c6)))) (q (q (q (w 0x26cc1f28a0b0372 0xed41fe83fb12de 0x11940a583dd06a2 0x17bc45e40e58e7a) (w 0x58c4918f730e1a 0x2d746e28d10822f 0x3c120dcc0f9158e 0x1df45e18339022e)) (q (w 0x145c4b887391246 0x3941e5851f1552 0x45e3c5814b07ba 0x3704522805b18f5) (w 0xcb43518adb0f5e 0xd0c62c881b1042 0x1c445238a6f1e2a 0x1fcc124c3b50046))) (q (q (w 0x147c1e583dd0772 0x3e428b89711246 0x45c28c8ff714ba 0x2aa439c80e50296) (w 0xba63c583b50a9e 0x146407c83b90491 0xed4072814b022e 0x1d8c79a42498f16)) (q (w 0x50c25385391762 0x2ac445c8d4d00d6 0x92422b8bc708aa 0x14647fb8a5d05d2) (w 0x248c4b88739022e 0x145c3c583b51552 0x51c07283cb0a3e 0x1ae0a583dd0a9e))))))) (q (q (q (q (q (q (w 0x1ac072c76d0769 0x332463a8a48822f 0x282c1f989b307ba 0x45c1fa896f07be) (w 0x1ac39b806b0296 0x1d7456f8c5280d7 0x1ae3c8806a822f 0x2ab20a1c78705a6)) (q (w 0x1ac0a182498e86 0x50c77689d48287 0x393a0a1c06b0296 0x1ac0f8414b847e) (w 0x2074564406b8286 0x7c63c58a808287 0xb4e1aa873b00d6 0x16d2174c73b1501))) (q (q (w 0x8ec187436380d6 0x1cdc1b182d2861f 0x2592169c2d306c7 0xf2e03583b98e76) (w 0x68a1f2c7371325 0x25c21fdc5ed0102 0x121c2b943fd8f16 0x8dc1524455890a)) (q (w 0x121e1c78384890b 0x1d3c25c86990ce5 0x145e0e788c4894f 0x2b5228cc26f1d09) (w 0x514704451f809a 0xce00380330a73 0x2fea2f2c27d146d 0x3b722f7c6a50b5a)))) (q (q (q (w 0x4b433446998652 0x369a386c5710ade 0x13ec37f478d96de 0x289c39d84b48fe7) (w 0x16b467e481d8e82 0x28de2d5875c92ff 0x2532552c78f1449 0xf5a558ca8300d6)) (q (w 0xf5e20a8e1f05aa 0xd1411d83e706ad 0x2a8e1328aa29573 0x2b561e983170ef5) (w 0x21a256fc66b1c29 0xc8c59148699096 0x2dcc1ae4b11865e 0x2ff4265866296df))) (q (q (w 0x1aa411b864d1ad2 0x31644108acb0f5e 0x1f54418837696e7 0x2f1e34e8d508fab) (w 0x1d7251dc0f71475 0x2bcc62c4bfd8d4e 0x213a62fc7510d4e 0x19a425e805b1cce)) (q (w 0x99c137826b03a2 0x1ed456d837718a6 0x21dc2b988bf11a2 0x19a60948545118e) (w 0x1c7a639c0f11de9 0x2f646ac4c758e02 0x17cc327865106ba 0x1fa441288730c02))))) (q (q (q (q (w 0x224c44e889b1bf6 0x8c24a8c390b12 0x1f52642c5450dc2 0xa7a3eac64d04de) (w 0xcbc1514cc9845e 0x9e614b827899fb 0x1bc417285070ccd 0x141e5668e48852f)) (q (w 0x2672696c69f1a59 0x1d3c4e54cbd997a 0x4a47504d338046 0x2bd427986449a93) (w 0x1cec22785c3123e 0x2bd639d860a89e7 0x13ce3be874109e6 0x1d726a6c34311a5))) (q (q (w 0x2b747724d518b32 0x1bbc44c4add9846 0x11e41068cee9133 0x22645494c238902) (w 0x11340998f0a9133 0x4d609a857e9ab3 0xca41ae8b4105c9 0x201413c457f845e)) (q (w 0x2d458080a10972 0x70c1838df9003e 0x32bc1ad8151029e 0x20943da8f3f06ee) (w 0x21ac43a8adb10ee 0x4a407c83430046 0x251c2ce8c5e8143 0x42c07088a310fa)))) (q (q (q (w 0x49460149478206 0x1e435e82bc824b 0x24c0c388ac857b 0x10540b181bb036a) (w 0xdfc7c781630442 0x2d0621888c48443 0x30265ae88d91811 0x357e5148ca313b1)) (q (w 0x35ee37086a10cbd 0x1e2453c8c3f1509 0x17442c2873b158e 0x10541eb81b6987f) (w 0x2bc0478d209b43 0x22cc3c24d2191be 0x1e12459c39b0266 0x36de1cd827d1bfa))) (q (q (w 0x2d7a553ce15154d 0x3716240847b0896 0x194413382c70435 0x2940638ef09bf3) (w 0x1e363c68d2e9bfb 0x385609381e1029d 0x8c2726c1771a55 0x17c62842318652)) (q (w 0x69c17b45a98b52 0x69e70f83d705aa 0x11da628c06d1d3d 0x3a5a23bc40d0882) (w 0x8ec2f74e4f881e 0x10946c645ef868a 0x39661d48c229b1b 0x396e1a283eb06ad)))))) (q (q (q (q (q (w 0x33ba631c39918c5 0x399e240847b0676 0x32da0d2c1a507ad 0xea41604cb78b7e) (w 0x5745b64e9f80f2 0xa1c1c2415d8176 0x3ab622083d2850f 0x4ec65b8b6d0175)) (q (w 0x181444a4edd80f2 0x31ac57d48958806 0x33ba772c6ef0f5a 0x103c611847b067a) (w 0x8ec3c64eed8752 0x3bd62d08d0e9de3 0x186e108861b1e11 0x248a00ac01505b9))) (q (q (w 0xe6467f4f058f16 0x247a67fc04f009a 0x3c144808cff0f06 0x220267fc8f91246) (w 0x1e444564f099616 0x3c463c780169e1b 0xe3448f844d1e19 0x13400688810e6e)) (q (w 0x23e4027800f000a 0x3d4594438d99fe 0x23e602f8d1c81eb 0x6d404b818b19e1) (w 0x144c2944b298376 0x32965aa8ca48a27 0x3b8a67fc3e90dd5 0x33b423e4d1d8be6)))) (q (q (q (w 0x2ca620a8b2899db 0x3c7a78cc7831245 0x1e444808927081a 0xb66055800f05b2) (w 0x10943bb80990bd1 0x1400687831246 0x3c3416c80a90146 0x2660078005001a)) (q (w 0x37a424082bb076d 0x144c17782f11776 0x12c02687770e86 0xe341b480a3009e) (w 0x2ca432385e90eb6 0x240421080a9001a 0x26678c80990f22 0x14006820b1e19))) (q (q (w 0x109478642d9801e 0x3c640078005001a 0x24145d686fe85df 0x23d448d823b177a) (w 0x1b4c451811b0e7e 0x248c3bb87410e86 0x3c002800d0f06 0xb6404c838d0ea2)) (q (w 0x2fea178c8f105de 0x31a478c45e9845e 0xbbe17882ef19e2 0x173c49187430235) (w 0x191c29487830b86 0x26417784fb0c8a 0x28c002800d05b2 0x140068f111206))))) (q (q (q (q (w 0x21144894099801e 0x329216cc5850b16 0x234441286eb07d2 0x246c34f82d90eba) (w 0x23d43a0873f1146 0x28c3c889010e86 0xe343a880ab0152 0x3400780991116)) (q (w 0x33c204cc927000a 0x2dea16cc60f0c3e 0xbbe1a18af70476 0x3c62178c40916b1) (w 0x13423940998132 0x11ce04c891f00a2 0x392c478c73b166d 0x2ac05480a31236))) (q (q (w 0x26448f873d11ea 0x240e04c891f0e72 0x247a57bcadb1b15 0x2112594c0990e76) (w 0x2d6604c891f0b7a 0x5c70c873d11e9 0x247c0078005001a 0x24145ac89130132)) (q (w 0xc6a5bdc38d1206 0x1cf479a88f5091e 0x2dec2c685cd0a6e 0x247c0258b591226) (w 0x1a8c48189050132 0x2ac05480a311e2 0x246a478c099123e 0x26448f88f10e72)))) (q (q (q (w 0x1e2439b892291e3 0x3c002800d002e 0x247c026804b10ba 0x23c647888e70132) (w 0x340028adf1101 0x3c144564903801e 0x3c006800511e2 0x23c604c891f0e6e)) (q (w 0x5bc28f82050239 0x1ac47383af0e7a 0x26448f804b009a 0x3c00680051146) (w 0x23d4636888a8a3f 0x38407c80f3044a 0x2a9c48d87131cd2 0x3b2448286bb0d82))) (q (q (w 0xeac42e8e9d01c6 0x12c026851f1202 0x228c04c891f071a 0x147e007800d000a) (w 0x239e04c873d123d 0x14402786bb0d05 0x249c75c8099123e 0x13e47888ed0156)) (q (w 0x21144898b290a3d 0x131633584c48a3f 0x1b22363c66b0d8d 0x19ac26346c98cd6) (w 0x21163358aae898f 0x2a9a385c66b0e15 0x1a0c553467f8cfe 0x1a063408aa68d07)))))))) (q (q (q (q (q (q (w 0xa4a343c687154d 0x1ad455342938cd6 0x1ae635c8aa68d6b 0x2a9a35ec6bd154d) (w 0x1adc55346bb8d76 0x19de33b8aa68d6f 0x2a9a142c285154d 0x19e455347098e12)) (q (w 0x13062608aa68cf3 0x2a9a145c28b154d 0x19f4553427f84fe 0xa0e1418aa68cfb) (w 0x2a9a476cb8b154d 0x334455348f1980a 0x24066568aa691eb 0x2a9a482cd5d154d))) (q (q (w 0x35fc55349139a9e 0x248e6f18aa69237 0x2a9a493cbef154d 0x3944553428f851e) (w 0x2ca63358e26955f 0x2a9a342c685154d 0x341c5534b599d02 0x2e2e64d8aa696f7)) (q (w 0x1a5a5d6cbc5154d 0x32a455346978cd6 0x2f166008aa69777 0x2a9a148c66b0521) (w 0x13fc5534bef9efe 0x298e5318aa689ff 0x2a9a600cc65154d 0x57c553437d86fa)))) (q (q (q (w 0x26c633589b082bf 0x2a9a1ddc3bb154d 0x19ac5444b1b9636 0x30167fa8aa69513) (w 0x2a9a632ce89154d 0x19ac189448d891a 0x30de61b8aa68627 0x2a9a634cee1154d)) (q (w 0xaf45534c4b9896 0x2a9e3358ad4857b 0x247a18bc66b062d 0x1e2c45e466b8132) (w 0x28c294864305b2 0x1445684c9009e 0x2d4a16cc00f001a 0x1ce448186b90e76))) (q (q (w 0x14402582d90a56 0x14007800d0cd6 0x351413786b885b3 0x4a411b8b3716a6) (w 0x224445484f3110e 0x144239873d0e72 0x26405580a90146 0x217445d887d071a)) (q (w 0x19ac026804b05b2 0x2204007800d000a 0x266002800f001a 0x3c42b4861d1115) (w 0x4a42cb80ef01c2 0x392c59b805d1122 0x221c258873d1152 0x2ac05480a300a2))))) (q (q (q (q (w 0x14ac02f838d009e 0x217445d887d0132 0x19ac026804b05b2 0x1ce4007800d000a) (w 0x221a025c51f0cd6 0x22a40508f3d0e72 0xe34484804111ce 0x16e444885450b0a)) (q (w 0x171459b85cd0a56 0x22ec05180ab0152 0x34002804b0ba2 0x22f2020c66b001e) (w 0x10400b87370f12 0x19ac0078005001a 0x1cb43998bce800b 0x3e62e8770801b))) (q (q (w 0x208c560887311ba 0x3fc201800d06ba 0x100c56440178c0a 0x2292025c0f10083) (w 0xf9c2f7404d81e2 0x1461ff8d1a809f 0x2e9a02ec5a50eb9 0x266002877d04b2)) (q (w 0x3052051c2331779 0x1405740a98b2a 0x2be0028cee8157 0xc52077c0051751) (w 0x142a04259800a 0xc560028ba085b3 0x2f0a1c6c005174d 0x1466c4473800a)))) (q (q (q (w 0x13ce0028cba8963 0x24e228fc00516d1 0x1427c4541800a 0x17be00288e489f3) (w 0x13f2335c00516ed 0x1424544fd800a 0x217600288de8917 0x35d20c6c0050319)) (q (w 0x14493487d800a 0x22ee0028d46914b 0x387a46fc0051aed 0x146f648e5800a) (w 0x1f6e00287da91cf 0x3b32481c0051965 0x144fd4909800a 0x74e00281d2923f))) (q (q (w 0x2d7a493c0051d81 0x142224939800a 0x10d60028434888b 0x352a05dc0050175) (w 0x1406249fb800a 0x2b560028c22818b 0xf5a59bc0051d0d 0x146d043d7800a)) (q (w 0x2da60028d2096bf 0x39620d3c005034d 0x146314b77800a 0x2e9e0028e669743) (w 0x5720d2c0050349 0x1476e415d800a 0x2f0e0028eec9753 0x371230ac0050c29)))))) (q (q (q (q (q (w 0x58c0c84005800a 0x32c20c8c01105ae 0x7ec42e42d7867a 0x1ea2611cba715aa) (w 0x214c1808bb500b6 0x208425d889f0f5e 0x335409481271036 0x3e46a28b7f1ad2)) (q (w 0x9bc32683430046 0xbfc05b8c9c8603 0x33a40e68bff176a 0x9bc1a1802306ee) (w 0x75406580aa816f 0x3a5c0eac47b061a 0x227c6eb42ff8882 0x209455c485390ee))) (q (q (w 0x32bc75d8c3c976b 0x27fa631c4b90ea6 0x15ea5eccbd90202 0x1a2c52a89230b7a) (w 0x2a14370865f1af6 0x326e5fc894298db 0x2a145858de113d1 0x287c54c87650b7a)) (q (w 0x1f1c6b54c9d80d6 0x18142ab886700b6 0x1cbc63d82970be6 0x3b942bf86671bba) (w 0xd0c3518f690652 0x32741d58fbd1316 0x2b6c43987af102e 0x287c40d88231042)))) (q (q (q (w 0x3e403586b91936 0x195c51c8a671b36 0x8ec20082df0dc2 0x2a5a3e3c9431da2) (w 0xfa41ae4c9b8e6e 0xc063518300993b 0xaf2652c1370155 0x312a654c39b050a)) (q (w 0x1b946cd4cad8736 0x2312659ca91135a 0x332265dc431023e 0x147473e4cc98652) (w 0x3fc4b48bd31826 0x2c2c4f48b7f01c2 0x6142584cd188ca 0x39f430b81b5192a))) (q (q (w 0xf744b48bd31826 0xd5c4d680e101fe 0x28141a28b0306b6 0x3346232882519a2) (w 0x2df466ac9230af5 0x162c2d085850ab6 0x185c64a89028ab7 0x2df62128c131cfa)) (q (w 0x1ddc3698e9119a9 0x26b45be89470a5a 0x16842c2889d052a 0x23443ae85910b16) (w 0x8c3568a7919a2 0x33c23e452d884a 0x111c481848f09d6 0x2814491866700a6))))) (q (q (q (q (w 0xf9c76886e5054a 0x161444e852d0652 0x1d74679858b0b42 0x8c3568cd111a2) (w 0x11945e9842514f2 0x2243e187b89247 0x15fc01080b300c6 0xd0c2d08923054a)) (q (w 0x1d742c8855b032a 0x126c194802311a2 0x227429686e50cce 0x2a44356894319a2) (w 0x20843d78a790e7e 0x1cfc548855b16fe 0x23443ae8591113a 0x1ab453c894319a2))) (q (q (w 0x2d82296c9e90046 0x23b22adcbff0e32 0x10c438cc8c5023e 0x156c3be8cf30b0a) (w 0x206c56d8591114e 0x3fc5bf88210f5e 0x8c468875d12d2 0x156e3568a7919a2)) (q (w 0x156c491c73f1521 0x14b64a189e90a5a 0x14b422683971851 0x3344468875d0b22) (w 0x29e40118a971532 0x326c54a86ad1286 0x156e11b89228a5b 0x2da296ca970a5a)))) (q (q (q (w 0xffc5744591893a 0xfa456a8a049247 0x341423f494787ba 0x2df62078b7695d3) (w 0x2fce54a8b0b17e5 0x1614344822517f5 0x1cc0b782bf056e 0x994227838d0176)) (q (w 0x10c448b8373023e 0x1dea5ffc3a90046 0x295403c86c317a2 0x2d647688c171522) (w 0x322423f89ad0176 0x2b2c4648a9917fe 0x206c4108abb15b6 0xd145f989e90dd6))) (q (q (w 0x25a450280ff128e 0xea453c8d8d16fa 0x16cc54c4947952a 0x14b44c589471272) (w 0x14b664d8a971286 0x30da2d9cc9b17e5 0x29545b486bd00ee 0x2f7424a822504e6)) (q (w 0x2b6c41281b916fe 0x17446388d11192 0x26b44b48a910d3e 0xf741f383e90e7e) (w 0x8c48a8a3914ce 0x24e41a185a501f2 0xdcca050162 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150098839976533167854894152990724),(2,7121289990349184639136),(5,14631403653),(6,309517654213071936775535353876),(7,7708157486397265593743519800328212),(9,14631403667),(10,981896881436475563),(11,37782916756040582982565917),(17,974901),(21,129659803073003585993244677),(23,900812295524974729),(24,1026932878649893001),(25,4340913555048982131126227610738821),(27,116561655931021),(32,11363757329598631878676),(37,11363757329598631878681),(38,84628386437720248095547414),(39,36573732614440633812492313),(40,11363433064927097757716),(43,76171514163677233965932569),(46,13872496543862660702233),(48,9740061028098951421956),(49,9740205143287027277828),(50,9740205152083120300036),(51,9150400302811999830056),(52,59243748495756043683463301),(53,5704785945),(61,11363577191111095255069),(62,495233748711197223085636001940),(63,900812294652502148),(67,90672277539926908315402269),(69,26599504347338682325344261),(74,66498483964537087903080581),(76,1148541613528064153),(80,6916519578589406715916121169666054),(81,299617156803692288304012959785),(84,13872496543862593609801),(85,11678236816),(87,106115691405456),(91,231996578817230496323125107838576020989261883807678468),(93,106114550341785),(95,9150314730021503279224),(98,70124745022639900491784337),(106,93696104699460626340290579),(107,84628054238689389359341587),(108,130869245464505973024653331),(111,54503702640835042062978554688285376516),(113,1121523865061171369),(114,16979525684),(119,9408708775686396182672),(122,11363649242107861999621),(139,2454463747326441799827081155461145),(140,17047724116),(144,1022563257273840240219490779155),(146,65139108669730006770340270708363567123),(151,10256632915856673923090),(152,3456776133339972999802994985281808532812906500),(154,972895730300821651),(158,118210789040275),(159,1121523864993865881),(160,819742003801809042),(161,217903743264660562530653118484),(162,963870386419851410),(164,8560118005452407636007),(165,119989614136321549866778630),(174,8006756223334684565657),(175,614075690251206369365896134758),(177,102815948365981),(190,1924881752448672614255098183005977527084704378400391954438),(198,986391133604241540),(200,981888085410554019),(205,841883854731547916005938503693),(210,7121285480700766822549),(211,584366036150313937223810293917),(212,117660630065238),(214,119860458881048),(220,12706227172863995393840090790545015239125815445492803146522649),(225,10330573032681254363156),(227,94905178111042243969409047),(228,1144033616793378936),(229,2535538911241274398373068421914649),(233,97318457319579),(234,58337681405931764204232855),(236,810742499315785787),(242,17047224440),(244,8322318388),(247,84628386437713650757304337),(248,138552692867137),(249,1947304459941199242945950717706246),(254,99139628415845147576156228),(268,6862972516324257071267),(269,124825206662251983023669283),(272,5111711971771849520910708813307957),(276,2182528079817193615768989173198098383392700791180299911172),(280,10920940890739064381445),(282,119988322805682997972582406),(292,17047134332),(293,8412670144302153113621),(297,729669461565677652),(300,846779545088639120),(301,9297888682611179692156),(302,1026919682631073957),(303,1026915284316102803),(305,869298094726373530),(313,421969743184182849975524084990973204103172),(315,1338772745269375909803418336673796),(316,10847144907794593128457),(317,10847144912193109418018),(319,92919941062758),(321,96218610196582),(322,100616656707686),(323,855785096552505507),(324,12147687524),(325,100616522457190),(326,9298028311789867204636),(327,8560181062994285052006),(328,94019519832167),(329,100067035111527),(331,7221280614359363798183568682098724),(348,3791545929739032714090646036776848729871425542),(350,60755311598653848641806438),(357,5030493192607359946244923663122552),(358,562195986046418829164042496053483441258531),(359,9150616477794412150904),(361,8053596185),(363,62871263824369477196325004),(364,131403519107230),(365,1148520721666203814),(372,138555176222804),(373,2548021),(374,2048741273108432201381774658707476),(375,299614134304675797248877436973),(376,1148524020402397338),(380,16040444007),(382,89464347794952113531158536),(383,58337607614451870141309079),(384,140213118399071388229020387809181015678982),(389,102266461061291),(391,11363649245956488470573),(393,57430913249740898260287591),(394,855784545856987280),(395,16040419431),(396,828762947555868816),(397,257522056795314166893839196185),(403,89464347776934416151093256),(416,1032474637598514423531754258452),(420,3247009800328629886995),(426,138555109081153),(433,139096274509849),(439,138555109081185),(440,9150400301163202388088),(444,13134644785965663854597),(446,9187528005630316191846),(447,1135012671696379957),(449,57430765657765662059315344),(454,140200686117008),(457,837725059920863261),(467,833265447134036008),(474,8322482228),(476,136899667329052),(477,123709488177254),(485,1121482073484525593),(491,7121285480700766822554),(498,136900472963112),(509,85841887288559785981747220),(510,138548934615068),(521,59155351866307656331000883736912609316),(531,1139514621720789020),(537,2398342472200383283220),(538,534855083523274103454310801556),(539,125358956970084),(543,26297272793356932942602248),(546,869297544769118365),(553,842274297670394025),(554,12618104419557713666070),(561,3800484175735438065709),(569,140200551866512),(570,309517654655852345188011122733),(571,7121285486199331594393),(578,89464348029142593159110664),(579,869299193969549478),(580,15938473325626191806500),(581,108312768168068),(582,69217755442460957411967078),(585,2150185509078721673959301611405318),(591,11953868503918762827780),(592,11953940561512800755716),(593,11953940565911115702276),(595,108203325431499792375685158),(597,64382863798220936614838405),(598,1026937276964864197),(599,102262634897459),(600,77076142290416910214611088),(601,17047224445),(602,136352327770176),(605,179226167279687),(606,179227241021511),(607,179227241136199),(608,118210990497894),(609,14362935495),(610,13423403111),(611,14362927207),(617,1032478566496729694434828558372),(620,69288058043844768866875220448814374918),(621,56221692169610204904169533),(622,13171470723968238485552),(630,8449545644995675234437),(633,140200551833744),(635,14942340130748496445506),(636,112710814679172),(638,120407396073604),(639,1071974370401108070),(642,13134550210374026240036),(643,93393504530379916156772393),(644,14499591243684718878724),(649,114912388055181),(651,11437409201753074081823),(652,2454463747326995206649043308847140),(654,9335038892430503157908),(655,12819243169),(659,1648378493627318318),(660,114912656949392),(661,900808995714924616),(662,67707668187169390879744024),(666,12396644407632368042000),(668,4340913555048982131126227812106385),(671,123159329734856),(672,7121285486199130292377),(673,123159329734800),(682,107598235323379625314517013),(685,9335061360393679347749),(700,123709487784086),(703,267413184328516435352175673356),(711,963886881912397913),(712,1900515973670752225880204079646478984798413519482419085318),(724,1967574488935790530401647559155737),(729,1008912431685009504),(730,139104864895060),(752,36573732668491526392160281),(754,55617339989819574940057736),(755,1022641234502095135462077472788),(756,299612924825269208975067684905),(759,7121285482900595490973),(764,102762421346443917250895892),(772,2150173130585465956269840052797468),(773,138555109671032),(777,139103053717600),(778,1139516820879122589),(781,9335065929424987234457),(786,2089338279965793412653543290380324),(787,119860459274312),(789,3800484178484351377453),(790,9298154428528259072029),(791,2150175607069896720337866078683142),(792,113945612425733335698423846),(793,136351521972276),(794,1576312102422495262),(797,93393098625440303915671572),(820,4203851097823481878875399682963338270123171846),(821,70125667436400930001584260),(822,13208400242012188368963),(823,13208400242012121243686),(824,1026922973514604573),(827,131407277514854),(828,131407277252710),(829,12544222867120810532893),(830,131404995551334),(831,130857454583910),(832,130857454321766),(833,127556637737062),(834,1121496923871871078),(835,130855172620390),(843,125355600715879),(844,1333121018059104294),(857,472949921383446610264605212812),(858,128108474212454),(859,128108473950310),(860,136904835670118),(861,136904835407974),(862,128106594902118),(867,1117020815994978407),(868,1117020815994716263),(869,1049464070926041191),(871,292186494068963530994793226313),(872,15495746963707577983021),(876,32644797613785568709779494),(879,123315045777652445849600045),(885,11363577188362450542621),(889,990912326759809175),(899,8449514108801221181593),(900,140203772993638),(901,17047609447),(902,465525886129820184426455963180521574744080),(903,17047609518),(904,8322482276),(905,31133566489239492302675988),(907,292186494068963530994658910278),(908,767588114284200191712354033717),(912,463042169349179571497212215443),(915,905319193217540233),(922,15643388478538002350130),(933,123158188204128),(940,954873080286224409),(943,90673421260580225223573545),(960,140203705983159),(962,1148518521636069520),(966,30528587061584315644411924),(971,14351864145614343290884),(972,14352044320389790793794),(973,14499438098204019703812),(974,11363757329598632009764),(975,1825580282690812405835944039596036),(976,272378244514514779922241994774),(977,2515281263158786803703400460992540),(978,14610172612439680614406),(979,15089733908562725355524),(980,15089787958356128956422),(981,36573843421020160629440532),(982,765084727195193116863389728804),(983,3481897),(984,1582216129874555527191914881269764),(985,3514653),(986,3547417),(989,3252489),(990,3318025),(991,3350793),(992,14315015690164528848900),(993,3219725),(995,59155696687063147003291630883507183661),(996,124824616366432827151122451),(997,14462598659850004201478),(998,15385134061506068627506),(999,14794640053176776130566),(1000,15532708014095745040434),(1001,126033652970117782307250201),(1002,2474746156628341608171440798244886),(1003,3481929),(1005,140200686002345),(1007,138551350992960),(1009,3514649),(1010,84628386370166254490329113),(1011,3219739),(1012,15237560108916392214578),(1013,9187383869000824160409),(1014,3350811),(1015,139654957080733),(1017,130307430506668),(1018,3547421),(1019,51675685662887813990250139063127580692),(1021,3481959),(1022,3252517),(1023,3186983),(1025,9924807708507631837218),(1029,5030493195932348730587519055364216),(1031,3547433),(1032,3219755),(1035,3481901),(1036,3547437),(1038,14295760960),(1039,3088665),(1042,3547445),(1043,2393542227302386202213211216969736),(1045,3449143),(1048,3547447),(1049,3383611),(1050,3416379),(1052,99139628415845147576139784),(1054,23576378033474275484352518),(1055,774708206148550700),(1056,1873563973359304792),(1058,125352446599271),(1060,3219781),(1061,3252549),(1064,3252551),(1065,8376927351593282970459234346778646),(1068,3481969),(1069,3514697),(1070,106114751766686),(1071,14499618272979467206722),(1072,14610298737421724516418),(1073,136904835653801),(1074,3514711),(1075,15053020595190753755202),(1076,2761029),(1078,2454463749140420897130723569901606),(1079,3449173),(1081,3514709),(1083,3383639),(1086,9334921797192467718304),(1088,139648849559684),(1089,36573843403006862437031965),(1090,12544182333624451440660),(1091,1026909785281298532),(1093,729668911339962396),(1094,1837521430901375006),(1095,3514721),(1096,963859390498111574),(1098,126035128777207018860814356),(1099,3449189),(1100,309521885859327508242703425577),(1103,3383655),(1105,954852191243370580),(1106,869295343665283174),(1108,810737003167514676),(1110,864780198695960640),(1111,255046176864330879080394727460),(1113,77075773269958246540673171),(1114,1116981777828708472),(1115,14020088505352952971324),(1116,855787295844049043),(1117,9408708773487171707040),(1118,1134996176338190460),(1119,12617996332616766644249),(1120,65893984305373307922112576),(1121,119860996178004),(1122,1396149973036736534),(1125,8412471988114417819676),(1129,32644797613770723155132457),(1130,1026913082406707240),(1132,3416445),(1133,124826092412248034099478578),(1135,9187347846801814560928),(1138,106114550341789),(1139,9408960980014240997533),(1141,62870636635070970534658181),(1142,972895730502123622),(1144,1031442525658071142),(1146,8707894634869326946406),(1148,732891939128613175295111102489),(1149,9335065917327674777753),(1150,64382716314359581811826824),(1152,1148545460073734246),(1153,17114341520),(1154,1144040213863538790),(1156,7121298999747529744541),(1157,11437512780695071825939),(1159,14647012061241271173124),(1161,6004209801807637843031943939432484),(1163,2287666511357753344020),(1165,732932442902969873816969617444),(1167,7121267468501817540761),(1169,11363649242107526488084),(1171,9408708775686396313757),(1180,106114751733918),(1198,103371053314990781107970127),(1201,119860458913820),(1206,900812292571865128),(1215,13872496543862459277337),(1218,119860459012136),(1223,1139547059998924920),(1232,117659959255191),(1235,119860459044908),(1240,963864886244073516),(1248,534847829968333896031388483717),(1251,119860459110452),(1262,89464237222574612355031048),(1265,126034501659974905887039529),(1270,55617340003333672759754888),(1275,7010591510957521100953),(1276,837758600931737658),(1277,66497856896844568011686036),(1279,250093812170447533423001124868),(1284,136354810757185),(1285,12483231802),(1289,797232803100295327),(1292,119860459208768),(1297,136347495727169),(1301,5534563710149014913091),(1302,13135225789351465885749),(1305,93998336303003415255498774),(1307,13872496543862660800537),(1309,102762089264516543759458309),(1311,16711122996),(1312,462804624541385068842422059606362898530324),(1314,421969742677092898114105378711087295365124),(1316,136354073247864),(1318,11438129791437348683801),(1324,1139547059998621724),(1329,824251650810232934),(1334,1139532215987970132),(1336,102266795630643),(1338,7969961814929762885780),(1342,105564391546920),(1348,136353804116071),(1353,13134644787066249257001),(1357,139101106634816),(1361,90170892574759),(1362,136352327540800),(1363,1148522371202113639),(1367,1121505171148709990),(1368,139652205051969),(1369,35667370430758766072111111),(1370,7379512873936181411912),(1371,37178453918299658996064292),(1372,1387164214527172653),(1373,3416373),(1374,3088693),(1375,6896318882398371636432019523182612),(1376,3449141),(1377,2150158270771006118228631549427716),(1378,36573991003988746660323369),(1379,3416405),(1380,1387141674270367764),(1381,3481957),(1382,2924853),(1383,9150544416351278243960),(1384,14647012050793696116740),(1385,212522434562944746281378621978594027842483066687766532),(1386,7121289991998519247001),(1387,25942680003081725013854013281011702741382419578886),(1388,3088713),(1389,3383607),(1390,32644797613785567904186404),(1391,2089063),(1392,591806672338582572537205842060),(1393,1387177408666705940),(1394,1121502422638190758),(1395,37782916774040687840886804),(1396,7121271975400449507472),(1397,309521886043754398990899519508),(1398,9187455939787927240776),(1399,11363649245956488470569),(1400,12544673261168609632338),(1401,1391678813230661720),(1402,138552760860792),(1403,15238159087663946547222),(1404,11363757354887399489581),(1405,11363464594523139973161),(1406,42207613790406424749706690986854916132),(1407,886458763938104537794700689430),(1408,193140408490553001469529890820),(1409,1387141124380270633),(1410,4464575992130372706340),(1411,7896107249999589056584),(1412,2793781),(1413,17114341559),(1414,217903139613466025860607934472),(1415,886458763938104537795170590761),(1416,2150158270771006118236879430336518),(1417,886400735498763035597200613417),(1418,120960977461407),(1419,100065961246871),(1420,1616858794599186520),(1421,1071982616738316390),(1422,982954919705807997295122317321),(1423,2089023),(1424,8412616112100734443564),(1425,2150158270771006118235229424582662),(1426,217896187293811511616619069460),(1427,255046175757377596626382954532),(1428,17114341479),(1429,8560158545546373832840),(1430,977391630326628438),(1431,12147720276),(1432,8006715690937836839061),(1433,8412440461270913384512),(1434,107598235323386772274356229),(1435,108312969625746),(1436,833258850064728128),(1437,977391630326628436),(1438,36573843380488864300179485),(1439,13909241395078958186516),(1440,1396220891536728086),(1441,6789194545579271716903),(1442,138548666179608),(1443,114852565098906732856836125),(1444,114852565098906732856778781),(1445,574473094970082794893888233608),(1446,12544177830023884120084),(1447,12544330953511867547668),(1448,68010047216041584393093256),(1449,574473094970082794893887996036),(1450,17114341563),(1451,125357278396474),(1452,140200685985894),(1453,4706083584322330994628697533776004),(1454,3416421),(1455,66498041364285305107202188),(1456,13208364209366676987945),(1457,1139532214243139642),(1458,828762948092846230),(1459,1387141124380139545),(1461,7261870226221581851681258922762281),(1462,869295345141883030),(1463,2109620692288900978903601092263956),(1464,1396149973036736550),(1465,31133566426172603503026196),(1466,139654017286331),(1467,7121289991997982318745),(1468,140203706032311),(1469,1031433177661751398),(1470,9334921798841265365145),(1471,1387138925356941332),(1472,1697886199932551188),(1473,3394597273063037247507),(1474,1121523864054464665),(1475,23576857594766550171230217),(1476,6936804533563640979589),(1477,842268249416818790),(1478,96716463916148333144834080),(1479,3088681),(1480,88521357598816),(1481,250091696476507760027194957894),(1482,1697887299645505556),(1483,12580949703387970306068),(1484,103366643630143),(1485,11363487112521276825641),(1486,30528623955077411402825733),(1487,136902687924377),(1488,9187347846801814560925),(1489,869297544769233046),(1490,8560118009301034098824),(1491,7121289991998519222432),(1492,64987179264699844814774425),(1493,206718655995932),(1494,118210990096486),(1495,56826413392396192471875724),(1496,1148520721666203798),(1497,8053596212),(1498,1950114167948484653),(1499,869298094726308013),(1500,7121298999747529793705),(1501,1121506270660337766),(1502,36574359961388218787110948),(1503,93096623225728386392686612),(1504,16979525732),(1505,9334921798840795529369),(1506,69217792367483099657945190),(1507,89464311009550906924777497),(1508,11437445230550092947478),(1509,299612925305010656780795355165),(1510,58337459977440638203617416),(1511,2535603290470436162648534027829268),(1513,725165861937872960),(1514,9150611980239077974053),(1515,1607818055877279780),(1516,3791264174277464075806113353142517223489970182),(1517,2190750330402161762012256058769428),(1518,11363649259700249575429),(1519,103367511432038939215175702),(1520,212947450041573385342862540804),(1521,2393542236975084175330592359088136),(1522,13134644787066249322537),(1523,1387144423317872676),(1524,105563586240540),(1525,30528771542542449228791813),(1526,138548935073820),(1527,1121524407165583400),(1528,118761685508249),(1530,869299193029795985),(1531,11363757328498919055396),(1532,11363577188362316185625),(1533,36573843362459620236214308),(1534,13872496543862459400233),(1536,7933005282983690838118),(1537,7951551351285401217082552576704534),(1538,1121520015763767398),(1539,968375087236694169),(1540,1032479775680835256241600561188),(1541,12483649703),(1542,11437512782895236112425),(1543,855785096552456355),(1544,455615133428830169469295992983),(1545,9334975845334053494932),(1546,13872496543862593617993),(1548,102761941677051505598177305),(1549,1387199398496583700),(1550,968378385771602073),(1551,11400511223751936237593),(1552,1139515171880018074),(1553,7121289991998519222425),(1554,84627943648301887787311124),(1555,8449514110450958409861),(1556,968378385838825625),(1557,1121500773102174361),(1558,102762421346446116274118676),(1559,250090185208498722006635028500),(1560,7221379649562506678158901750562836),(1561,102762421346442267177754644),(1562,102762421346442267177951261),(1564,13134568224771998818340),(1565,972895730301067417),(1566,13134568225872584286281),(1567,1032517256403128942363226636356),(1568,32644797613767974040444964),(1569,136902083354688),(1570,968375087236694163),(1571,11474343214599618478088),(1572,255045572327589054522597621764),(1573,855785096552456294),(1574,1400686012485402712),(1575,31133566367624708634288148),(1576,70126146975193350909665413),(1577,11437373172956055093273),(1578,126033911292098154030465044),(1579,101167350997015),(1580,11363649243207575085076),(1581,1582191373794443236556237485244420),(1582,12544339963460102823956),(1583,36573732681992429199761428),(1584,102763306790158905553362969),(1585,267426182052135883570458206230),(1586,828762947690086502),(1587,257522057164172482776452735012),(1588,1031433178601300070),(1589,309517654655852345188011106340),(1590,7221154380744016829657227270471748),(1591,139649252008041),(1592,11437512780696078565398),(1593,84628386433217749590450201),(1594,13577880057941779415088),(1595,17047527548),(1596,17047691364),(1597,10920927384338698674184),(1598,240186059508878591315727818760),(1599,1144052856702607413),(1600,227807566732857313112256561172),(1601,8818408463377465000094),(1602,93547249898938673756694247007770098217811803231256582),(1603,120960977199261),(1604,9334921800491069710505),(1605,9371977406678926770308),(1606,107598382897332214319980589),(1607,84628054247692739853574152),(1608,103370499912665271219404822),(1609,9335038892430503157900),(1610,66497856833785376866992273),(1611,11363757331797655191572),(1612,70125113957525223174881425),(1613,136904231059552),(1614,93089465064845414636953620),(1615,299614134341569300789794873380),(1616,14497275927),(1617,17114292407),(1618,824254399589310608),(1619,1135012671495053365),(1620,7416415369282788204646),(1621,8560081976655523119113),(1622,855784545856987238),(1623,103367511405016791560798230),(1624,62870636635070971071570060),(1625,881482225007950949102931058741),(1626,36573991008492346287743012),(1627,64987179224166896868991112),(1628,65288783422205408773832849),(1629,1396220897979195445),(1630,9335119974268372779052),(1631,65289410679056260041703569),(1632,11363464595622852927529),(1633,1026913077574344741),(1634,309517654655852345188011122724),(1635,12544213862120780636180),(1636,10920940895137379459110),(1637,7121289990347640987785),(1638,7822230225905956069522),(1639,1603406818917769252),(1641,32702258914241896325796158089501491219058447663108),(1643,564565343267803087557919940633),(1645,36573732681995178113146921),(1646,7121289985950198530201),(1647,118761685704857),(1648,869298092913451057),(1649,13134568225872583958569),(1650,31133566489239492302782484),(1651,9298280528768270303304),(1652,11437445230550093045801),(1653,1026915284315185189),(1654,5030515483991691649145729809907864),(1658,12618036868861838139465),(1659,106115422715932),(1660,140203706032315),(1661,837755300986986549),(1662,10920940888539839733768),(1663,11363577187812694728733),(1664,8412471985915394564120),(1665,65289410679062857581273236),(1666,106115691372688),(1668,507612242114560930430376452229),(1669,963853891261898837),(1670,881516070503235680685217390612),(1671,13872496543861586862121),(1672,7221379650771543236786418746949652),(1673,65289853400915678338359429),(1674,881506399244266231986502672420),(1675,455615435660289574526656888980),(1676,102762421305909871135793181),(1678,12544348970109601751060),(1679,6789181034780523896965),(1681,65289927187891973579284616),(1682,841825826218405933858657837069),(1683,9408708773487305949344),(1684,108203214782563847118823462),(1685,15237393441090730926099),(1686,36573990994974398701019181),(1687,13134536690777708666916),(1688,11363577188362316300313),(1689,117659824758903),(1690,26297272793356932942659609),(1691,12544200349672429264915),(1692,495231025565569714135125794841),(1693,742796666782169733297973993489),(1694,103366957998189880329822233),(1695,89464347758918368374235141),(1696,10920801280799883427865),(1697,139102986403949),(1698,25691703047370651400871958),(1700,26296424243129542303260697),(1702,32644797613770723289374761),(1704,13872496543862660718617),(1705,420603628787006256175701531918310716899334),(1706,107598235323386772274618404),(1707,76774906955189633609343124),(1708,1148524020133732499),(1709,13134568225872584024105),(1711,105565666148406),(1712,12544222866021097381913),(1713,4353823461293957480455),(1714,1022571721747150195846537592854),(1715,107900466719733738002497604),(1716,31133566412661804620914708),(1718,11400556238304780255240),(1719,1261056275853246471),(1720,7221379648655221950059385349939220),(1721,32644797613767974376046633),(1724,224496517633718386492145986908729745885438107503951876),(1725,13134644785966536532036),(1726,828762947891437715),(1728,12544222869320035377172),(1729,1603340298196131876),(1730,7822230220408129495172),(1731,136352395354232),(1732,136352394838070),(1734,9334921792793481552025),(1735,7971868418978875625020946746196004),(1736,14610312254268725903426),(1737,1603340847951945795),(1738,562205623273948927328412147479558953918485),(1739,1860053724232704050),(1740,1531272257522393108),(1742,10920940892388331929605),(1743,130307430383661),(1745,13134568226422339739683),(1746,105564659392553),(1747,12544240881519320178708),(1748,819754096349077556),(1749,11363577188362718978073),(1750,11363577188362450542617),(1751,108207679151342560238952546),(1752,136352327729249),(1753,84628054184644544429195281),(1754,138553096503420),(1755,77075773301490041740353689),(1756,1148524020201087126),(1757,11437512782895235981337),(1758,138550612820068),(1759,8276064954694311554513083642109972),(1760,89464348029139843910148101),(1761,139104864895028),(1763,31133566426172603503026198),(1764,1531274456747122755),(1765,12544348970109601751108),(1766,11437445230550361497641),(1767,41210530464962942217978345482055991416),(1768,1032473428561955796012945801221),(1769,124825317342716425280978979),(1770,11363649242107258019859),(1772,13134568228071808999492),(1773,84628054148616846921859080),(1774,13134563722822712401961),(1775,103368729025234195102474310),(1778,14056833363716612964420),(1779,119686534117683002794442758),(1781,12544231877068844466196),(1783,7121289990348513476753),(1784,703177749821822150881258446868),(1785,12544200349122673451028),(1786,2109598406346506581414622848909320),(1787,8265010643660253265948),(1788,8376885248029760738274355913719843),(1789,20771662155537440301522509057554415676),(1790,4381530368342878068671140659871889),(1791,1121502422839517334),(1792,108207678930658481849253958),(1793,463926290647719977),(1794,272378244514438206082985115689),(1795,84628054184646193965113349),(1796,7121204404911619604625),(1797,30528956027997586175721480),(1798,11400416626716331769881),(1799,9150476873897981190217),(1800,2190757759251544686370865824809028),(1801,25691961333322227715874838),(1802,84628054247696038992486420),(1803,10920801279150615986201),(1804,250093207596888775321025060889),(1805,2810197),(1806,292182262422707962826025648148),(1808,36573843362459620370456612),(1809,7121289990348245041297),(1810,7121289990348245016721),(1812,26297272802366881110859801),(1813,11990680904179520684036),(1814,29319661241962540315353113),(1815,103367511432038939215175750),(1816,4381530368342877992108847482986632),(1817,89464347812967062064930824),(1818,6715371477258046119973),(1819,302086991478316143573624832025),(1820,7969822186295729070103),(1821,777463219196379063835288641562),(1822,139102248345788),(1823,8560118005452541960325),(1824,11363577191111229612061),(1825,10920927384338698674214),(1826,13909313461468149473316),(1827,2190757759251544668352068463411268),(1828,107598382910851808959569961),(1829,3726625148993387438105),(1830,124824727087445609443172371),(1831,9334921798841802350768),(1833,118780098020886115820675078),(1834,37782658375505168960921608),(1835,534852968530387177594783252633),(1837,1387177408666705956),(1838,12482781242),(1839,107599010100150317097787460),(1840,1121524414817165481),(1841,119861130395734),(1842,13134644787616005259300),(1845,15385071002865149321257),(1846,17114062999),(1847,65288746528717261757423752),(1848,1135012663307706397),(1849,954846687443263509),(1850,1582191373794258791636246970105860),(1851,1072082673599152034199323746312),(1852,1765463836863447070),(1853,250090185208498722006635028509),(1854,123159933714528),(1855,128106528039079),(1857,1337635617702215768),(1858,299617156656059768576068075556),(1861,16710795316),(1862,1008923978503487577),(1863,7896071203610115440665),(1865,1603350193733672996),(1866,103367511427536988922372166),(1868,106115154280476),(1869,138549740183592),(1871,70125113998057619821199513),(1872,18740564061042715864014870),(1873,1135006073687089211),(1874,11437373172956323569689),(1875,8560118007651766509701),(1876,8560118009301034123397),(1877,1148519072331587753),(1878,869298094726373546),(1879,74960153085638142573183096),(1880,7896075762185391144988),(1881,13134568224770857787428),(1882,93091900251237576618647572),(1883,136904230862944),(1885,2924887),(1886,4381456082568430915963916080717860),(1887,2535603290470288584192343247396889),(1889,125357748199465),(1890,15033958525),(1891,101167352037535),(1893,12618536781614682906703),(1895,32522202722012614029395851676618008515862229131317),(1896,1603338098971156525),(1897,7121294491744822140980),(1898,703179261901438377002587602964),(1899,9298154421375527026716),(1900,869297544769233062),(1901,102762421305909871135760404),(1903,74961333807872046344994936),(1905,12544200351321898524692),(1906,2535558722513401578514652368019492),(1907,17047715937),(1908,17047691361),(1909,17047691388),(1911,17047437516),(1912,30528587061584316181356564),(1913,4381530368342878032642343640907921),(1914,13872496543861385535529),(1915,107901130937641026630336562),(1916,29319661241962540181110813),(1917,139654957080672),(1918,227807566732857313112659238932),(1919,564568365139486111591265902617),(1920,4624864813620432626024280010244137),(1921,6247281772059056059876542721105940),(1923,846786653983331405525146026057),(1924,869295344269279364),(1925,869299193969320086),(1927,986392784616775837),(1929,37782658519623655907237908),(1930,100063880609846),(1931,93091900251240875354857492),(1933,309515538777341526818572050452),(1934,7221379654700699738004498948890644),(1937,12215296054),(1938,138550679707702),(1939,1032473428561955796012945842181),(1941,6247281772059056059876542721064980),(1943,1265544484197007380),(1944,136903761911961),(1946,75263602228335191608819848),(1947,11363442076524667445268),(1948,309515537891785217990958850073),(1949,12544763301824874299460),(1950,102762421292397422382063641),(1951,11437373172956055117849),(1953,136353737048184),(1954,74959525675627517491986504),(1955,138555109113921),(1956,125357748330601),(1957,17047715961),(1958,17047716088),(1959,1135043460841013357),(1960,138551351017593),(1961,138550545686580),(1963,136352327770232),(1964,812120101274010199155186147398),(1967,1396170314471628838),(1968,9150269673679700271125),(1971,846786653429897556466059370521),(1972,13134568224772870971428),(1973,11400574281844173340708),(1975,267426182052122370021991555097),(1978,1144051210186719272),(1981,11400839995867630174216),(1984,8560230603689764896913),(1986,15975263206789704204313),(1989,1135012669683114037),(1991,1135012670756855861),(1994,9335169524311380041848),(1997,1144052847911280685),(1998,1144052855360430133),(2007,37782732347132897147633705),(2009,1026938374999433316),(2012,963880279406862408),(2025,139652338999399),(2029,1144053408404865052),(2043,623990696393527666154492207129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7c52a88f11521 0x17413286ab0d26 0x2a1456d88c906e6 0x36b4714881b1576) (w 0xe3422784470372 0x2a643be843108a2 0x2a5c2d989e90686 0x2a542968a790046)) (q (w 0x2bc1ea41b99936 0xf742208f0e8b67 0x1441af8a0512d2 0x26b473e822f1606) (w 0x3c0c54886f70dea 0x2efc62a46f58da6 0x1bde46888251192 0x6e44c5855b152d))) (q (q (w 0x156c37a86f68ab7 0x1ab402e88d1104a 0x169407c8023152e 0x326c54a852d14f2) (w 0x17237ac1b91316 0x8c356855b172a 0x2a542968a7901f2 0x27a40dc898b1936)) (q (w 0x1d2c54a41b98dea 0x327a0dcc1b91936 0xfa41ab452d8d4a 0x1d0454b455b868a) (w 0x2ec0b741b98372 0x2f40648cb08deb 0x11246828ba50176 0xea413e8c0f123e)))) (q (q (q (w 0x11ec19a81d2817b 0x103c727844104c6 0x2cfc3ae41d3872a 0x4d6260813484c7) (w 0x27323a5c2331a5d 0x6e654b81b90e86 0x1eb41ae49478f16 0xb9c0c18b5e952f)) (q (w 0x2a52173c5ef10ba 0x6e439c85ef8f06 0x1d9479886829607 0x2da639d8a78967f) (w 0x28125cac7830371 0x1a842228c850ece 0x5c5428a5512d2 0x24542c285c10ba6))) (q (q (w 0x1d940dc8a671472 0x100435d873b14f2 0x6e43748a1f0686 0x1cd42a987709473) (w 0x25a42228a050ece 0x1cec75a8a7901fe 0x225c565882511ba 0x28e43268e93113a)) (q (w 0x287c1a184010046 0x2a4411d81b90dd2 0x1e2c1d789ad0e72 0x1ae465947358372) (w 0x1cec1d68a79167e 0x2a4c34c82651d8a 0x1ce40dc89ad1522 0x330441087af1596))))) (q (q (q (q (w 0x26b420087351316 0x17be0dc85ef0372 0x208456587c716d1 0x2a5439c8a9115f2) (w 0x6e44d685ef172a 0x181464045ef8686 0x80c23f473581fe 0x2c2c76247c78752)) (q (w 0x2a640dc85ef13d2 0x26b65ca8a948bdf 0xe447048d05070d 0x28e6106838c8723) (w 0x15ea59fc20d1971 0x21a429a4b698982 0x26b2280c501093e 0x17bc4e685358e7a))) (q (q (w 0x21a6302800e8bdf 0x26b654285450e69 0x1e125dfcc0b05e9 0x4cc5d84bd180e6) (w 0x2a9a5ffc39b17e7 0x249c54c4aa788ae 0xcdc5ca8a950756 0x251c50f85ef0842)) (q (w 0x11e42238a98924f 0xcdc5ca8a950756 0x251c50f85ef0816 0x305e22384789817) (w 0x29e42c285bd1359 0xfc4362873b0eca 0xeac49389690372 0x27341a28947143e)))) (q (q (q (w 0x28145ca8a950e7a 0x2c2457149ad9816 0x181407f84950ace 0x25a40dc873b14f2) (w 0x27346058a05124e 0x2a5439c8a910e7a 0x30de4d68a55172a 0x16246368acd15c5)) (q (w 0x29e432680ff092a 0x16143b2873b0d76 0x2a444d68a55186e 0x1cf41d58739139a) (w 0x302c5028b95152a 0x251c50f892712d2 0x1cbc6bd49278372 0x2db24a3c4950aca))) (q (q (w 0x26b605d82811822 0x2aa52ac07315d1 0x11e2566c3390662 0x31ac54b4b959a0a) (w 0xbb62a282ec952f 0x8dc34e849518cd 0x16446334c0b8c9a 0x8dc3268c0b0d22)) (q (w 0x20843d7881b15b6 0xeb4077459195de 0xb7c50f8bd31bee 0x37ba605c9690bde) (w 0x2f4c6058df7075a 0x25a42f782df143e 0x2f4e3708eb6943f 0x2b8c56088dd0ee2)))))) (q (q (q (q (q (w 0x29e450f860501fe 0x14d44e683eb0ece 0x6e43c18a950f16 0x1d9c5e98b48943f) (w 0x2b0446e8783152a 0xfac50f89431b56 0x29e429a89cd0372 0x3a342a28d5297a7)) (q (w 0x262c5338915150a 0x3e41f58dab124e 0x273453c8a1f1286 0x25a447389e90a6a) (w 0x2a5476285ef17a6 0x244a2f7c1b90f06 0x8dc5f28e49091e 0x2a4477f86e10d46))) (q (q (w 0x1ebc56585ef1606 0x287c4a18dab1042 0x27341f58783152a 0x249c4c581b90a6a) (w 0x11e229aca9914f2 0x7dc472885d0886 0x2a62221c40b174e 0x3b1429a8a0516aa)) (q (w 0xe7c0b845358372 0x239e25b86828bdf 0x14d43c1873b1529 0x102c61141b98372) (w 0x244e2d68c148a6b 0x29ca48ac73f14dd 0xeb45c2492795be 0x25a639c8a689287)))) (q (q (q (w 0x6e443c85fb187d 0x16142e884951d96 0x2e7c3b2813f149e 0x1cec53086bb0046) (w 0x369a2fdc969124e 0x293c5328ecb1c36 0x1e240dc85cd0b72 0x161439d8a6101f2)) (q (w 0x24f439c8a690eca 0x249c35d80230bf6 0x24f41698a168bf7 0x1d6c2fd83af0756) (w 0x262e39b8a6e8bf7 0x216438f45fb8bf6 0x1e2c53749cd9042 0x27a61d68a170e6e))) (q (q (w 0x258450584431349 0x110e20183eb0802 0xd7c26885590ee1 0x225c412885b11ba) (w 0x30e424a889d1136 0x1e240dc8c05149e 0x249c2918521156e 0x17ec4c186a3046e)) (q (w 0x19e41c249618dc2 0x29842218960940b 0x285c39c8a690e76 0x262c4f4875b0f16) (w 0x258639d8a608887 0x24f435c8a4f1c96 0x249c39c8a690886 0x6e24c5c5fb1306))))) (q (q (q (q (w 0x1e2452785cd8b9a 0x1cdc5308a6f1c96 0x29a44c587650e76 0x24f42fd89830e72) (w 0x16f45b4498b8886 0x209462c8a6893d3 0x1634717887f0e72 0x298407c89e914ca)) (q (w 0x149429180230e76 0x24f42fd8983124e 0x128a50fc9e10886 0x392c4b444a39c56) (w 0x287c527873b14c2 0x260c221893d0732 0x25822fdc98b0bf6 0x24f42fd8a1700d6))) (q (q (w 0x2b643ae44438886 0x1ac42d6805f09aa 0x47c58f88c48bf7 0x337c4f08a730afa) (w 0x343c2c2859514ca 0x215442d8adb119e 0x110c53585fb127a 0x258601185210a46)) (q (w 0x1e0c50b861b14dd 0x110c5358a650f22 0x16840dc8a610c37 0x17ec49e85a70b2a) (w 0x1484291844314d6 0x1e3c53549698046 0x2d4450b498b8886 0x2fec1ad83f701c2)))) (q (q (q (w 0x8c3ae88d1104a 0x128a50fc44314d6 0x47c50f8237044e 0x15d453787330a9a) (w 0x171c30d87410ade 0x148c2a7898b0372 0x28bc27a89070a4a 0x8c3ae88c710ee)) (q (w 0x2782251c44314d6 0x15e408f813b118a 0x13d6539877d0862 0x3b2c27a878f0371) (w 0x2b6c43b84a314c2 0x13440298059118e 0x25844b484d50eba 0x8c35885fb127a))) (q (q (w 0x110c53585230a42 0x110c3c88a6a80b3 0x13d65aa89fc8947 0x1d042b7c78314dd) (w 0x29a22bcc44314d6 0x134424a85fb8e7e 0x8c02e88cf10b6 0x168429085230d56)) (q (w 0x15e4530844314d6 0x2b8c27a8a728c37 0x2344412861b14de 0x1aac01180f900ba) (w 0x15e453084a3142e 0x29aa27ac44314d6 0x17ea30dc4430f06 0x186c48a45fb8dca))))))) (q (q (q (q (q (q (w 0x323424a8d66920f 0x26942fd890714d2 0x24f430d8a6f11f6 0x15e453085a109ea) (w 0x6e435584a3142e 0x148402c89831316 0x1662218a6b0a46 0x257204cc09914e5)) (q (w 0x17446388770776 0x8c34f8099127a 0x110c53589270a4a 0x164527874114c2) (w 0x293c49383ba8133 0x1e4450b43bb80b2 0x29a42218a6b0132 0x162c1dd8a648133))) (q (q (w 0x29ac3a08a610132 0x130434140998886 0x2644c581b88777 0x170c0dc40998e7e) (w 0x82e10581b88887 0x6e2251c5c50371 0x17440dc44f58b72 0x148e2e381b88a43)) (q (w 0x6e2292c6230371 0x8140dc42098412 0x15e630e81b8840b 0x6e229bc5370371) (w 0x18840dc45b98c3e 0x171630c81b88b87 0x6e229ec53d0371 0x19040dc453b8a76)))) (q (q (q (w 0x173e2e781b88b8f 0x6e22dbc5b70371 0x16bc0dc45bb8b76 0x84610881b88b5f) (w 0x6e22e8c60d0371 0x18440dc45fb8c1e 0x7fe0ff81b88c1b 0x6e20fcc1f90371)) (q (w 0x83c0dc42138426 0x183e32581b8841f 0x6e2308c6430371 0x191c0dc46198c8a) (w 0x6e632481b88c3b 0x150a29fc6370a7d 0x18dc2eb45438c6e 0x176e31b85da8baf))) (q (q (w 0xc3a2eac6370ba9 0xe54002430f87e6 0x187e1cb8ba8800b 0x4d216bc20d05ad) (w 0xea459f41358b7e 0x188e1cc8d268c43 0x2a231bc6e51919 0x1d4c78340a98ea6)) (q (w 0x190e1d489ac8c83 0x34b2312c2370c49 0x11c13b46458dca 0x191e1158df884ef) (w 0x1cd2324c69d11f1 0x16426c464b8806 0x13661178ee480b3 0x1f5234ec7671481))))) (q (q (q (q (w 0x1d5c38647358eaa 0x9ce3aa82728e1b 0x1f562e782110c1d 0x26604c87431389) (w 0x23e65c9872f1c8d 0xbe247dc5b90eed 0x3343084907863a 0x186c53749158c32)) (q (w 0x1cf44e2461b8132 0x2642b7461b8c36 0x26430d8a6a8133 0x13042db857a8133) (w 0x14f410981b88adf 0x11fc09c89388c37 0x16dc03c821102de 0x24f60ff80aa924f))) (q (q (w 0x26723bfc2f90efd 0x1f7a4aec92d00d6 0x258639e8a250e86 0x11ec240844b10b9) (w 0x260e29e84ea92d3 0xca41178e0d00a1 0x26960568a129317 0x26b64b28d311251)) (q (w 0x271607c8e0d06b9 0x1d724f0c2110c31 0x3d8453f49fd8b42 0x3e45c0805c9427) (w 0x287e04c8ad6942f 0x316a517c0991601 0x2646244a418132 0x20f604c883c949f)))) (q (q (q (w 0x21823d2c0990f49 0x2646a948618132 0x1f2e04c87ca94c3 0x1ea23e7c0990f9d) (w 0x26443347a98132 0x217e04c885e90cf 0x13da3ccc0990f31 0x2646bc44f78132)) (q (w 0x299e04c8d8e94cb 0x2c8a304c0990c11 0x2645224a698132 0x7ce04c81f2948b) (w 0x36fa535c0991bcd 0x2643d84a6f8132 0x29ce04c8e748f63 0x124a0bec09902f9))) (q (q (w 0x26415c44938132 0x29e604c8cd28573 0x2e1a4ffc09913fd 0x2641394a858132) (w 0x2a4604c8ac284e7 0x8a236fc0990dbd 0x26434e42298132 0x1e8e04c87a28d3b)) (q (w 0x364254ac0991621 0x2640504a998132 0xc0604c83008143 0x2f6205bc099016d) (w 0x2642c84ac38132 0x15142c485608133 0x2b5e2dc8a188b23 0x10ec0f9c0b503e5)))))) (q (q (q (q (q (w 0x18ec6298d35087e 0xd6440d8adb1b76 0x1e9256cc023068a 0x14bc30e4adf95a2) (w 0x127c42588609603 0x262e078898a90c3 0x30a2581c6a717f5 0x8440b780751a0a)) (q (w 0x29da588c13b072e 0xbfc5d14b238b32 0x173427a84c285ff 0x11e410980ae967f) (w 0x5c25a8c40b174e 0x33c063860f035e 0x1dec2178311067e 0x2e06108847b08fe))) (q (q (w 0xaea5c2c5210ec9 0x1d9c57542bb80ee 0x2e1e2108ba095d7 0x10345d0c20b08f9) (w 0x7fc10980aa974f 0x18462db86109753 0x1de25e9c4fb0df9 0x2d640554bd985f2)) (q (w 0x1cf453f4c0583fe 0xbda597cb2f0f06 0xe3454142f795c2 0x21741c6847895c3) (w 0x1df2605c1ff0426 0x5e45484c1189e6 0x84c002417782ee 0x14bc0dc4c159a0a)))) (q (q (q (w 0xd945a1837a9847 0x11ac0b78171023e 0x11fa1bdc43108da 0x1b2c5024c379272) (w 0x31262e68764987f 0x143c0dc4c5b8d8a 0x9ca636c61918cf 0x16e44614c858162)) (q (w 0x1e242904c8d8bf6 0x32ce2c286189937 0x388265cc2090155 0x4cc2464cd18476) (w 0x994340448d94c6 0x1e046d78ae494c7 0x334e27a857a8f03 0x335608581031101))) (q (q (w 0xe4608281330721 0x1554115c22b1521 0x159c2a3854901fa 0x33665638b5d0abe) (w 0x1e9c2fa860310cd 0x194401280eb0abe 0x3c743338dd90e5e 0x168435284950cbe)) (q (w 0x1bc436e822a99bf 0x9263c182488457 0x16ca677c73d1556 0x33c649c833d0306) (w 0x2c0a679c7371555 0x173c3074b038b3a 0x16c67e4d07840a 0x31c60118c7099fb))))) (q (q (q (q (w 0x170a68dc2391a7d 0x1e243064d218f12 0x1fbc5568d211dde 0x3bbc37d8ee69a43) (w 0xf5c10581a70316 0x3484173840b1aae 0x144406880aa834f 0x342401682fb05aa)) (q (w 0x61c0c188810072 0xb60b18097036e 0x62c5af808f0b65 0x69c0d2802d1dde) (w 0xb62058d2105ce 0x2a420d2c7ad15dd 0x37ac59a41a78936 0x1c7a173c0fd093a))) (q (q (w 0xb44b943d78a4e 0xfac2018f9d141e 0xa1476c45118eda 0x12e45c94527872a) (w 0x1e643db45b38a8a 0x2ab43c48b8496bf 0xeb432686bb0e6e 0x7645054b939452)) (q (w 0x11ec1c684470676 0x250a0ecc3dd0902 0x3c8c4dc4d098d72 0x53c0f981509a43) (w 0x7fc49c847883e7 0x30561ca8005182a 0x349e03c85c902e1 0x2ea696c27f09f9)))) (q (q (q (w 0x173c6814d35866a 0x34fe29186189a07 0x31c26a3c5b711d9 0x23b46a5c265023e) (w 0x9fc1dd4d4f8776 0x116c10087209aa7 0x40c45c847308b2 0x1ac45fd4721882a)) (q (w 0x14f430748b9845e 0x83c29e81b89aaf 0x1bfe71e86fe9abb 0x359e1078b910155) (w 0x29526b5c5af0af5 0x35d61cd82b70c86 0x22a26bbc78f1555 0x894070803906ba))) (q (q (w 0x35fe2918a7e9af3 0x1e326c5c70f09fd 0x26cc4b78d8f81fe 0x296c54e8a8b14fe) (w 0x29c6c54d9193a2 0x301c656844d114a 0x11fa6c5c2850736 0x1cc682839b0c86)) (q (w 0x366c156891e9b37 0x247e1f38c4e855b 0x27545078aa1136e 0x366e5678a7e989f) (w 0xe6c3108ca502d5 0x39bc49c4da18176 0x1e142268bf49b5f 0xe6c6d7847e9b7f)))))))) (q (q (q (q (q (q (q (w 0x190e69a86429b5f 0x25ca6e2cdbf1aed 0x16cc55685fd0c2a 0x297c55085310f12) (w 0x1ce45cf858f1506 0x36fc6c58dc50e76 0x2fd4055458f8ad6 0x27da2d9c1370702)) (q (w 0xe6c6ba893908d6 0x16ca6bac643000a 0x5ba2d9cd750502 0x22326e2c0790b9e) (w 0x1c141e387a902f2 0x129c33a81cf0e52 0x21dc44f88530c82 0x129e25c87531066))) (q (q (w 0x29bc32987d10da1 0x1843dc87bf10be 0x17d430e852f09aa 0x158c44280290bda) (w 0x2154435835d0b22 0x21f44db84a71036 0x12e41a289731e96 0x297c4ea8cd5141e)) (q (w 0xa5467789251496 0x9f413283dd028e 0x1104218875301c2 0xb043448d050162) (w 0x5bc2c2838708d6 0x362c6df8d7502ce 0x163c6e282ad000a 0x15141cd86430b66)))) (q (q (q (w 0x5bc2c785211556 0xe6c3218dbf0b66 0x163c2918a83055a 0x190c6df85b302de) (w 0x16ea014c2ad0736 0x36fc54784a78f1e 0x16cc1cd82ad02de 0x296a2c7c0290c86)) (q (w 0x722329cb2d15da 0xab40b7858f1b7e 0x2a3c1cd85b30c86 0x31e2014cdbf0052) (w 0x3846c58a8f19ca 0xab62268dfe8393 0xe2413281c91505 0xe6c0b382ad0736))) (q (q (w 0xe2a0e4cb6d0176 0xe6c15480731a0a 0x172c0e442ad8052 0x36e455541c9855a) (w 0x5bc1cd81c90713 0xe6c5b680bb055a 0xe2e12386c68393 0x6bc30c458f916a)) (q (w 0x1cec002873d023a 0x4cc2648d8b0b1e 0xafc01480390392 0x4dc49c8daf0702) (w 0x16ce1cd81710392 0x14fe29f809b1961 0x4cc321c73b0239 0x1b4601480390392))))) (q (q (q (q (w 0x93412284f90a7d 0xe409984c90da2 0x72409b89390052 0x2a3c57e8a82849b) (w 0x1ce4311824d021e 0x4dc49c82251b16 0xa41cd81710392 0x163c5d2424d8b66)) (q (w 0x13246c5824d116a 0x72409b89390266 0xa41cd81710072 0x14fe6828dae849b) (w 0x341418a424d849a 0x163a2d9c0730b1f 0x9362d9824d041a 0x4dc49c8623151d))) (q (q (w 0x163e126815d0392 0x1b46326868f1aa9 0x2a0c25c8caf1d76 0xa4112858f1542) (w 0x3f4c2e58585023e 0x5746c589390c46 0x163e0e48137049a 0x188c2c782571915)) (q (w 0x4dc49c81330052 0x163e0e4824d02ba 0x1b94754826515b9 0xe6c12789b30d8e) (w 0x24e426482251b16 0xb3c54e8a8b026e 0x163c0e481330052 0x22d43638ba48b97)))) (q (q (q (w 0x5842c782cf0b96 0x4cc09b8939049a 0xa46c5839b0392 0xe476f41618992) (w 0x2ec0b781670b82 0x4ec5b682ad16ca 0xe6c26484c502c2 0x32720b0c0291b16)) (q (w 0x4cc1c441c9868a 0xb6c555424d8736 0xe26014839b043a 0x163e10885cf1b5d) (w 0x2ec0b345cb80f2 0x3b42311c39b16da 0x172c33d88711596 0x187c5458d8b14fe))) (q (q (w 0x19c4e8816114b6 0x25bc1678a9d052a 0x22d412789b30882 0x172e014824d0712) (w 0xe42e484531b41 0xe6c1c488b50b96 0x9340b08a5b0052 0x188422483148713)) (q (w 0x58452d85c91b42 0x90c48f89b288a7 0x153c22980e11b36 0xd141678a9d1b16) (w 0xa4126806713a2 0x11342c74453852a 0x208c4398aab0cf6 0x114c53f80ff0392)))))) (q (q (q (q (q (w 0x8944b783891416 0x296c30f8a8b00f2 0x93403389d102c2 0x2aaa126c2950052) (w 0x24e43e38389889a 0x296c03c8623026e 0x303a229c24d02c2 0x93422980bf0736)) (q (w 0x131c5a5424d8712 0x1b1439d87390ba6 0xa46c580790c3e 0xa41c88ab48713) (w 0xe46126838902c2 0x1f1c23c8781085d 0x224c52f889f089a 0x19341cd868b1da2))) (q (q (w 0xe444e189a31b16 0x1cdc126838902c2 0x93c31181371272 0x5847dc80290072) (w 0xe466c5824d0712 0x297a229c86b0cf5 0x9341c481611ab2 0x2f42268f748b1f)) (q (w 0xe442c7852b181e 0xe240b0839b052a 0x1ce452b40bd849a 0x9341c48161017a) (w 0x5865b686f4817b 0xe6c05e813b0b82 0x1b1a05ec5b3049a 0x93605e8d8b0eb6)))) (q (q (q (w 0xe2609981070c45 0x93601482470499 0xe46108852302e1 0xa42c7c2570d8d) (w 0x16ce6c580bd0eb6 0xe242d9824d1e11 0x4cc6dc8a82849b 0x228a2e5c39b0b67)) (q (w 0x2f43ad8d8b0716 0x9342e5858f0052 0xa405e875b1b16 0x1e3c1088d02849b) (w 0x2c2c541438b8072 0x172e1a2891e8b1f 0x43c04d82d70a7d 0x174e2e4839b1a4e))) (q (q (w 0x2ec682870b063d 0xc7e6c585d3041a 0x90c18f844d181d 0x2cdc26f84a5043e) (w 0x23f401482ab0562 0xe6c0b0421f8736 0x84429e853e82c3 0x187c26385c909d6)) (q (w 0x1e3c05e42439b16 0xe2c2c7821f0486 0x2f4014839b049a 0xafc1c08bf4843f) (w 0x3c22121c9390156 0x112c4fb424d8712 0x8745d289390563 0x90a10ec0290736))))) (q (q (q (q (w 0x90e01c8623026e 0x2cac014839b049a 0xe6c121424d843a 0x90e10f8b2b0052) (w 0xc7e153839b08fd 0x93412185b31145 0x8761cd821f043a 0xa414080bb063d)) (q (w 0xe6c43e8f4a843f 0x90e14080bb017a 0xa41b2873f085d 0x9f41218b5b19aa) (w 0xe41cd82a70556 0xd9410f8441089a 0x2ec00280290c46 0xd4475421f8502))) (q (q (w 0x87c1c0847e8487 0xe6c14082a70176 0x1394363421f8052 0x3c2457482570486) (w 0x2f46c5875b0052 0xe6c1588939057e 0x27520aec15d043e 0x1e3c2e74243945a)) (q (w 0x362c3ad86c7049b 0xac449c82bf017a 0xa4123821f0736 0x95c6be815c84af) (w 0x35e20aec21f0736 0xd141f3887f104a 0x11dc25c89f9195e 0x22a4666883f0a56)))) (q (q (q (w 0x1d3412a82510d86 0x24e415f854f1b16 0x47c10f839b0562 0x162c01480390266) (w 0x2ba212ac0bd043a 0x3af429584eb0a7a 0x2cdc4488255110e 0xac449c821d044a)) (q (w 0x4cc6c584c7043e 0x8440b8803902c2 0x956014815d0736 0x1468281af1aad) (w 0xe6c10881711b5e 0x153c12a8245199a 0x5c40b08133043a 0xe6c014815d0422))) (q (q (w 0x362c12a82470d8e 0xafc05e875b0052 0x87c1cd82b11272 0x5761218aa0800b) (w 0x301c05e878f0009 0x2952002c39b043e 0xabc1cd82ad02b6 0x2852002c029000a)) (q (w 0x27b2014c0050f22 0xc2c111415b8662 0x1ccc10a8bfa82c3 0x35942b9830904ee) (w 0x3ec43b874d10a6 0x15cc399854d06b2 0x234443b882508aa 0x12e42ca80a9118e))))))) (q (q (q (q (q (q (w 0x33c27642158e9a 0x1e2c546421d984e 0x2a2c0028a1d0e6e 0x88e0468068843f) (w 0x6a610f80050351 0x2efa088c1110445 0x173a048c5150122 0x244256421f8f2a)) (q (w 0x17042538a248123 0xe6c036816d0447 0x160a121c0050276 0x131409e4245898a) (w 0x311453a82850b7e 0x2d940028243115a 0x91209ec39b0276 0xe6c62282850276))) (q (q (w 0x16fc2be42438352 0x90e0d4813b0486 0x2ac512878f041d 0x147c0eb82810fd6) (w 0x30a4002839b1382 0x4f42df80390276 0x4f61cd806d196e 0xa140ebc4c51875)) (q (w 0x22b409e8c1d1382 0xe6c09d8b650486 0x88a09ec0050352 0x4f60d4813d000a) (w 0x88e039820f02dd 0x88c18c8dc503ad 0xe6c2dd8c07050a 0x4f209dc1a90276)))) (q (q (q (w 0xf2209dc13b0f2a 0x29a209ec3c30e5a 0x39e20d4c17902ea 0x221466381d790be) (w 0x91629e86c68487 0x18cc39b878b13a5 0x23412280d084ab 0xe043bf42459d4e)) (q (w 0x29c2958a5f1a3e 0x4cc1cd80a50bca 0x14f436284f084af 0x33941128b4284ef) (w 0x1cdc0f842a79d7a 0x94c321811303e3 0x2942f28339054e 0x9dc12b80e10266))) (q (q (w 0x88c0b8856b098e 0x1e82089c13b0736 0x9941c0877b0e02 0x1d9468f8a7b0d12) (w 0x44c55088870e76 0x2942f2827704ae 0xe6c1118133023e 0x44e09d856b098e)) (q (w 0xa2122c3390489 0x23c15380d10a7a 0xce409d854f023a 0x5c407082230266) (w 0x854014411d8736 0x94c445898307ea 0x221c45a868d023a 0x131c08982450916))))) (q (q (q (q (w 0x4ec2b58369052a 0x5c405285e504aa 0xe6c1118133023e 0x1aec3c88a488053) (w 0x347c15f84f909fa 0x179419c8029050a 0xe6c1118133014a 0x1842fa8b5e8053)) (q (w 0x21ac26a8591110a 0x344429852f10aa 0x25bc25c85890e06 0x15143d08019011a) (w 0x29fc45a80bf14b6 0x1b043c88a43159e 0xb0413286890d86 0xa4128848d056e))) (q (q (w 0x5c408f813301c2 0x4ec0a382950446 0xce405882550046 0xa61cd80a50bca) (w 0x1a4068848f03f9 0x4cc0ac88b5011a 0xe6c05285e50672 0x5dc06c40618b0a)) (q (w 0x221424b85f5149e 0x282c4b785630b22 0x59c5d882cb01c2 0x19cc398865500c2) (w 0x1c0c42a886b0ff6 0x1e84429887f10f6 0x161405285e5195e 0x12e42a2891d1486)))) (q (q (q (w 0xadc13286950276 0x1a61cd833904a2 0x36632b86050e21 0x1ff409780010481) (w 0x1c143e787a50fb2 0x19cc33a81c90caa 0x21ac43a889f104a 0x36470e8591039e)) (q (w 0xb2c0708a0b12de 0x1a408f81671762 0x94415b869504ca 0x51c1b482950cae) (w 0xce405882df0046 0x16141cd80a50bca 0x2aac2918a7f123a 0x148452d813b0972))) (q (q (w 0x38467240018b9e 0x4cc6be816704ca 0x41228a9d116a 0xe6c05285e50276) (w 0x173c52d852314fe 0x35f440540018a42 0x14841cd8001050a 0x612a80290f22)) (q (w 0x56c12787851101 0x4cc09b80ab0bca 0x304455540298736 0xa40b7852100d3) (w 0x61cd80010f22 0xe0c2798d7d1101 0x93c14085e50052 0x2e441cd80ab02b6)))))) (q (q (q (q (q (w 0x377a000c001041e 0x83c4c1816f096e 0x1de2014c0ab0e4e 0x32430740d98cee) (w 0x17ec30e411382e2 0x9f44058784823b 0x1e54122412f8022 0x1b405e8a25043a)) (q (w 0x93c65484c70736 0x2aac3c2813b0ad6 0x184429885482b7 0x344c5678167023e) (w 0xe6c753868900da 0x4ec25c856b1512 0x214c229896e80c3 0x5bc0b8811f017e))) (q (q (w 0x383c0308a7f0baa 0x130c03682550002 0x2aac3c28ea70d12 0x2a241cd80bd144a) (w 0x296c09d84b90ad6 0x10443a4809080c3 0x1845c487470222 0x202c19c8265050a)) (q (w 0x1b4555839b0f0a 0x22d40ad88b5049e 0xe6c5e8812e80c3 0x139465840919556) (w 0x68c11280810582 0x21d441287f50392 0x175433d81ed0bfa 0x366c1f182550002)))) (q (q (q (w 0x25bc0708105020e 0xce4165816702de 0x2ffc3c28a0b00e6 0x15ac1cd80610266) (w 0x2f45128aab0276 0x1e5410740018122 0x2aac3c2800100c3 0x64c880bd144a)) (q (w 0x5c2048c0bd1b61 0x83c4c1803b8076 0x131c04885cf0f0a 0x4ec2b5839b1952) (w 0x186205fc06d1556 0x2f6455541078bda 0x2444c84111814e 0x28943a18354825f))) (q (q (w 0x2520e7c0bd02b7 0x95411d8d910b86 0x32c2a7812f039e 0x31a454e806d056e) (w 0x2fc261800b1366 0x64c09d856b0002 0x2aac088828505b6 0x26441cd80bd144a)) (q (w 0x12aa04ac007014a 0x2c04a8a7f1b36 0xa1415b80c10012 0x2644036839b0222) (w 0x2563ca85228017 0x28941cd8a7f1a26 0x384778412f817a 0x12b40e7803f04aa))))) (q (q (q (q (w 0x2c27d812f0a9e 0xadc54e80cb0182 0xe6c088828518d2 0x1b44d980bd144a) (w 0x405f84c314b6 0x2e4c8813b0ad6 0x1b1c37281490db1 0x1a201fca5b153a)) (q (w 0x2540b6400b8016 0x9f445a8d9b0266 0x2aac3c280730736 0x1a653f80bd144a) (w 0xb6c036c2191169 0xe6c75580691afa 0x3cec65f40699556 0x29944b7849b0a16))) (q (q (w 0x38408080ff0ed6 0x290c1a285cb0fd2 0x21cc449864d0162 0x227440c82e51136) (w 0x256372823b1da2 0xe6c5f98eaf05b5 0x1d0c21640bf9556 0x22d41b888b306ce)) (q (w 0x2fc05e8aab0736 0x36dc13e81608197 0xfc04a89d10196 0x1cc195839b0cae) (w 0x1a42a28aab0f0a 0x289405f8a0b07c2 0x15ac54489b3017a 0x2f45128a230276)))) (q (q (q (w 0xa146be806c807f 0x2c75580bf007e 0x44c88aab0736 0xfe3a08d908017) (w 0x29fc29784dd1871 0x83c29287410c3a 0x26cc3728a250656 0xfc54e8a5b0d42)) (q (w 0x1e2c5548795044a 0x2c2433d403f944a 0x333407f8d0306ba 0x8944b7874114fe) (w 0xd144d98a2507c2 0x1e5430e40699416 0x3147c08069131e 0xe6c607803f0d7a))) (q (q (w 0xb3c12a84ff0e02 0x9f409d856b0f0a 0xd5405e8a251556 0x35fa01fc0bd144a) (w 0x16143728c630f2a 0x2cec2a2809480d3 0xf84195806914b6 0x1840b840698046)) (q (w 0xfc2e580e100d2 0xe6c09d8b65023e 0x2aac3c280731416 0x2a7405e8a2504aa) (w 0x1e1201fc9b3059e 0x2f45128aab00c2 0xb2428587a280db 0xb84172855f0bbe))))))))) (q (q (q (q (q (q (q (q (w 0x2064439876d17be 0x227444d842b10ee 0x12540ca86b31126 0x29fc6c885451872) (w 0x244681852314b6 0x47c2c28069195a 0xe4036816702e2 0x1b9401f88b5006a)) (q (w 0xb3c12a8a9d0046 0x15ac1cd8a4300ce 0x2c112832b0276 0x44d98a0b07c2) (w 0x2894555878500e6 0x59a01ac991017a 0x195c130837100c2 0x288c0088133000e))) (q (q (w 0xe6c3c28073006a 0x2f4512800b1556 0x13ba008c0011322 0x1b9456e8a5b043e) (w 0xaac01e8a9d098e 0xb3c13282850552 0x445f982db017e 0x15ac1cd800b044a)) (q (w 0x2f45128aab0276 0x600089b31322 0x2e33d80ff172d 0x20844398acb1a21) (w 0x24e464c40119046 0xd61ca844b1a0a 0x25246c382d31449 0x82c21740018002)))) (q (q (q (w 0x11fa01cc47f08f2 0x16e4524403d8426 0x24f423f403f8bf6 0x15e430c403d807a) (w 0x1c5a030c2050a46 0x162425c80230dc2 0x268c39d89a900cf 0x26d439c89af173e)) (q (w 0x1a639e89970e6e 0x1a44d5878919a5 0x2e7c2628737136a 0x1d9464d89b480d3) (w 0xebc03486bb0e6e 0x1cec4d940699366 0x2463c489b480db 0x26d204acb1f136d))) (q (q (w 0x1ce44d940bf8f16 0x265c0ec8d4c818b 0x1b844d989b70e7a 0x11343c08b808197) (w 0x26dc290873d075a 0x265c5f28893113e 0x2664588873d1362 0x8443b286cb0196)) (q (w 0x26cc0488521075a 0x24b403489750d46 0x3144d7864d136a 0x11345028b788197) (w 0x25d40ec8aef1332 0x1d9410889b500d2 0x14841d6873d132e 0x227441289b71366))))) (q (q (q (q (w 0x1cf459089971c92 0xeb406587650d72 0x1a8c37080bf133a 0x24429080c5135e) (w 0x1a44ba89b3136a 0x1cdc03689a9125a 0x1cec4d440699366 0x1a40a3895d00db)) (q (w 0x392c4d440919366 0x1cf47258996817f 0x1a439d89a9018b 0x1a0a065c9af1366) (w 0x206c13288771922 0x3e40948c591a8a 0x33ac4d585450b1a 0x1ce44f489a9135e))) (q (q (w 0x25d403489b30e76 0x1b2088c0231332 0x23bc4d78ceb0602 0x4444cc897500d2) (w 0xe641d289971346 0x1ce44d980910756 0x1ce4065406d9366 0x26bc39d80be8197)) (q (w 0x25d4034806d0e72 0x26cc1d289970756 0x1b64d987610122 0x1a205fc73d132d) (w 0x268c25189a9018a 0x3164d789b30b9a 0x1a45578f6f017d 0x15142e689a3167e)))) (q (q (q (w 0x13d44d584a31352 0x28479e40bf9366 0x266439e89970223 0x1b840628975017e) (w 0x161403488ef135e 0x26a42a285cd1346 0x26cc27a89ab0946 0x26ca05fc9b30e72)) (q (w 0x334c4d540c58196 0x265c4d480f90e26 0x218c034873d0e76 0x25d436089af0d76) (w 0x1b405f8765018a 0xbfc76c40c59366 0x2b8c1af8a0b07ba 0xc0444e8999104a))) (q (q (w 0x26a46758d5b01f2 0x1b8439e873b132e 0x1afc35c8975135e 0x1d9406289a30d8a) (w 0x1a4477806d017e 0x26d2034c9b30122 0x1a64d980690e6e 0x382a036c7371365)) (q (w 0x3182048c5fd01e6 0x1e2403440bf8142 0x2fa034c06d136a 0x173c6ae406d8b3e) (w 0x3163c88068817f 0x1a2065c6bd1aa5 0x34a4142412f8d3e 0x1e444ce414984ca)))))) (q (q (q (q (q (w 0xd20b0cb0b00d2 0x26da01ac2850d7a 0x1e0c034416182c2 0x11e20e7c9b502db) (w 0x357468241d583aa 0x7b610885cf08f6 0x1d40148af102e1 0xa62a285cf014e)) (q (w 0x2c4a0fec0cf0c39 0x2c6410ac7510d36 0x20f210cc7510d36 0x2d544db421d839a) (w 0xd3406a421f9336 0x7401282a081ab 0x152472f8228803b 0x1d044da40258e5e))) (q (q (w 0x1bcc2be424182da 0x94e1058618848b 0xea44db8e2501dd 0x268a12ac4250406) (w 0x189456d89ab0e32 0x206c2c2858b0b42 0x1a44d48c5918be 0x26d212bc1611332)) (q (w 0x95c4d787830e7e 0x43c070897500d2 0x552130c10d132e 0x9e24f80270042) (w 0x20443cd814b0599 0x2dc40e687cb0f4a 0x55656d834318e2 0x1c320e6c43906e9)))) (q (q (q (w 0x2d544cd42778c5e 0xaa65d4861884fb 0xaae2e7821102e1 0xe32156c743039d) (w 0x16dc157c77d0c36 0x1a415fc78f0563 0x26ba165c0c5133a 0x265c66d82cd8e7e)) (q (w 0x16840b08999055a 0xb3e03482411352 0x36344d785e11259 0x26a4062899d0e7e) (w 0x1a415689970482 0x1d7216dc2cf12ea 0x1bac55d88c90d56 0x24e416d895105ff))) (q (q (w 0xb3c4ba877d08a2 0x26d416589a30b42 0x3144ce875102da 0xab44cb82411352) (w 0x26dc0b0899900d2 0x265c3a882fe8597 0x162c0b08999055a 0xbfe12089a900d2)) (q (w 0xbfc4a887db05b5 0x5b44da82cf12ea 0x26744db82cb1356 0x3e1449642cf818a) (w 0x3bc3ae83a911a2 0xcd419e869f11ca 0x25d421283430ea2 0x26dc39f89af19b6))))) (q (q (q (q (w 0x5b44da80c5133a 0x26ac2c581611332 0x1a412089a90596 0x2e8216dc2ad132e) (w 0x24b47148e2d0862 0x336c4ba82db1b1a 0x266439f8425135e 0x26d4156899702c2)) (q (w 0xb2c4d5858b02da 0x267412089a900d2 0x14f430e42db818a 0x1a4c5ac89031752) (w 0x2aec2f688c90eba 0x3fc3758ef91902 0xb3c4d182db12a2 0xb2c4d5858b0a8a))) (q (q (w 0x3144ce8751136e 0x265c1a182411352 0x5844cc8069055a 0x741978154855b) (w 0x35656d8e4301aa 0x9820aac2b1136d 0x11ec49c81710862 0xab41ee84811996)) (q (w 0xb2e062899d0406 0x55c167cc13134d 0x3144ce81390596 0x167428c88ec8273) (w 0xb2e3a887770a4a 0xb2c3698d7311d9 0xc844ba8ceb0d4e 0x10c423d847d0752)))) (q (q (q (w 0x26bc4d482ad07ba 0x9043a189970e7e 0x80c0b0899900d2 0x4e609c80c5133a) (w 0x3144ce8261059d 0x3144ce813904aa 0x95605889028273 0x8fc56d88ed04e6)) (q (w 0x4bc51b8a17118e 0xd0c3a8899f136e 0x9043a189971352 0x3144ce873f135e) (w 0x5540b0899900d2 0x4e449680c5133a 0x94e292825284c3 0x2b6c463812f00b9))) (q (q (w 0x254130811f06ea 0x26a43a88139125a 0x265c1a1873f135e 0x266403482410e86) (w 0x1fcc3bb413982c2 0x1cfc09c861704c3 0x98209cc2ad07ba 0x34d45e142618e7e)) (q (w 0x95a167cb770597 0x265a12bc9a901fe 0x26bc12b82db8e86 0x90439f897512a2) (w 0x3144ce82cf0272 0x25604a82ad07ba 0x2544cd83e905b5 0x25609c8951055a))))))) (q (q (q (q (q (q (w 0x13244cf88ef14f1 0x1d4402e88c7113e 0x95e03481611332 0x8b412b8d6102a9) (w 0x3144ce8743132e 0x197c24e849b158e 0x1744648b5d0cc2 0x1a340b089990ea2)) (q (w 0x24b41668b690c9a 0x26a409c8951012a 0x1b4c0aac0690482 0x197437b899684af) (w 0x17b42b381550e86 0xab41ee82570eee 0x232456380f30b4a 0xb345b4868d00ba))) (q (q (w 0x9044d4813912a2 0x1a40b089990ea2 0x2560e78095125a 0xf0406b81bf02fd) (w 0x2a444338d2b0fda 0x35c3b4821e81af 0x344432d85510fd2 0x23bc2f687770da6)) (q (w 0xf74062899d133e 0x3e40b689b5055a 0x285c116823f118e 0x2b1c46887b50686) (w 0x1d4402e88c916ba 0x35e03481611332 0xf3405883031481 0x10c41c68b7106ea)))) (q (q (q (w 0x1e7c4db83430efa 0x52c41d84071b76 0x360406b8d3718ba 0x2b6c4198ac70bf2) (w 0x231c464823f045a 0x267c477805d142e 0xab4062899d0ea2 0x26641a1816d00d2)) (q (w 0x26bc09780f902c2 0x16fc49685b70e7e 0x16c44d4816d136a 0x2560ca80950b0a) (w 0x2544a883e9043d 0xb6c15680c5133a 0xdda04ac16d136a 0x173c4f040d794e6))) (q (q (w 0x25441f4827c8273 0x55615680c5133a 0x9820bfc78f00d1 0x5fc15683dd0bf6) (w 0x183c29b89a6837f 0x293449685cf0422 0x265c1a180951356 0x26dc0b089990e86)) (q (w 0x6fc0bf80c5133a 0x2cf44a840c595b6 0x231c06285ed0a4a 0x1d0c4cb87510eba) (w 0x26a42c581611332 0x1a404a89ab0e82 0x4bc166409582fe 0x15f204ac1cf012a))))) (q (q (q (q (w 0x5544db40c58b5e 0x4be0b689b505b6 0x2b1c2d680f9157d 0x3b3a0aac97f1192) (w 0x1d744648b5d158e 0x134a0b6c5a10d4a 0x17b42928c2d06a6 0x2b1c0b686d30eee)) (q (w 0x2c84352875d1192 0x26643a8873f135e 0x168415683dd02c2 0x1d0c4cb80691346) (w 0x73c09782411352 0x36045484069812a 0x16b415c8154812b 0x58611d8666825f))) (q (q (w 0x31c20b6c00113dd 0x4a4341817f84ca 0x24247128ae0837f 0x163c4f241cf884a) (w 0x2bc061861c843f 0x1e3c1058ba70376 0x20941ad8cf101c2 0x13c4bf8a0111a2)) (q (w 0x109439f8a7b0476 0xea449f83430046 0x73e53f8a6d039e 0x73e0e7861513c9) (w 0x1cdc0e787431391 0x169c12941cf9436 0x133438f42418b0a 0x1a0463d81610e02)))) (q (q (q (w 0x9944078b5d10b2 0x3a1446888c9119a 0x1b941208d0f158a 0x1cfc53d86cd0652) (w 0x8c2648a7f0d62 0x261c59789c9045e 0x1a40e78a1b0e6e 0xac453b41cf8e82)) (q (w 0x1d7449f8a830b32 0x111453f83a90f1e 0x232434580230e6e 0x209455c8a0116ba) (w 0x1cfc53d8ed1113a 0x90650d8b2f1392 0x380c4f28aa71505 0x2ae45008241130e))) (q (q (w 0x2724768889d104a 0x109439f8a7b165e 0x1bfc30e42419436 0x109439f85250eee) (w 0x2a0c5ac878f11ca 0x1a4120873714fe 0x1d0450d81cf14a2 0x9065da889c839f)) (q (w 0x32e2129c0231de9 0x17ec56b425783f2 0x12546e48cd884c3 0x1bc436e8ac70d4a) (w 0x15242a38a9084fb 0x1fa42f18640855b 0x248a166c8770a96 0x2d9c33842cf81e2)))))) (q (q (q (q (q (w 0x322451c848085b7 0x254c55c8069066e 0x259217fc3a90e86 0x256c474812f0e82) (w 0x232456388d1104a 0xafc4b343099756 0xc244af814f0252 0x2eac46885a50f6a)) (q (w 0xaea15fc75101f2 0x2c413282730d7a 0x11f4218838d06e6 0xafc09781df12be) (w 0x1d044b28a17044a 0x2ae407a8069066e 0x1d4434f895b11d2 0x23245638adb0696))) (q (q (w 0x231c4b982ff1252 0x25545d588d1104a 0x114449c40f59d32 0x254a139c47b0902) (w 0x3d64b580f50e86 0x108c4a98ab900d1 0x234441280f5084e 0x2fb44b584651756)) (q (w 0x11e4109838c81eb 0x1e244b987db04e6 0x15441dc42bf8756 0x2b2c46e865f0ee2) (w 0x206c4108ac10fd2 0x1d9c37083450046 0x15ec75842ff87d6 0x36b4494852100ce)))) (q (q (q (w 0x257c262873b12ca 0x29e2184c3ab18b6 0xc2e32684950936 0x193417f87890611) (w 0x316a17fc2bf07d6 0x10c471443098f12 0x13d401e89291d62 0x24044b28789170a)) (q (w 0xbfc35d87650e76 0xfac1d58e9912aa 0x257a17fc973057e 0xcdc17f86a10612) (w 0x1db415f842f05be 0xafe4a983ab077a 0x25c217fc42300d1 0x25ac15f83098e6e))) (q (q (w 0x25bc39e80f512de 0x84423d40f581ea 0x2ee215fc41f0746 0xea413980bb089e) (w 0xc663c483b484e7 0x1e24157431f8eb6 0xcc64e18a3f13aa 0xcd65058b5513a9)) (q (w 0x2eda19cc8510f49 0x1d6c5d9434d8816 0xcc41b2c9bd06a7 0xe0622c83d28663) (w 0x2d4c27780cd0075 0x10145a3403b89e2 0x14d4222806912a6 0x151466989ca819b))))) (q (q (q (q (w 0x3344dd834b0fd2 0x1d5432686e1075a 0xcd63b38334819b 0x224c44b88dd019a) (w 0x1d6c26286cb187a 0x3364e786e10992 0x16244e580d919a5 0x1d6c0ec81071bf6)) (q (w 0x1d943448331092a 0x1b84066833513aa 0xeb418f82110eca 0xed47458353137a) (w 0x273c198875b1372 0x113461f8b78819b 0x13243ad80bd13aa 0x3341cf87650662))) (q (q (w 0x102c03440bd86ca 0x2f629080bc819b 0x3664de806b1d15 0x26ea0eccb0b1371) (w 0xd2c4dd43359b9a 0x1df4218844706ea 0x216c58084d686a7 0x17b430082291136)) (q (w 0x8a624a85450abe 0x714299873101ad 0x15c40a984d71af6 0x21dc3da87d71596) (w 0x8a4435887510e2 0x39c07989530416 0x23cc02f8b0d01ee 0x1d5c0948545137e)))) (q (q (q (w 0xd4a06bc4950d42 0x13d44e581290eae 0x27fa0e2c0d9063e 0x35ec07b80e70c02) (w 0x2d746d3855f1b96 0x8a624a8545158e 0x28fc11488290389 0x16144798739139e)) (q (w 0x17344e184a31392 0x76418f84f51396 0x1b6433c41c581b2 0x2de44e786e104ca) (w 0x1ce41da8765070a 0x3643ad8399089a 0xed20ecc1c50662 0x21e439c89cf0452))) (q (q (w 0x165c3ad88f31a7a 0x7644dc81c50662 0x35e41480d686a7 0xc7c35d822912ee) (w 0x1d6c4798765076a 0x7644dc83310b2e 0x3641a98739139e 0x8a406b4353838a)) (q (w 0x28fc2cb88f30f12 0x273c1a983ab12ee 0x3640ec89b90e72 0x35e74581c50662) (w 0x1a8424a86e111f1 0xed466989cf096e 0x6e42f6852f0e72 0x1df41c68213122a)))))))) (q (q (q (q (q (q (w 0x1d6c39d89c90b46 0x272c0e2833101b2 0x3ba06bc31f01ae 0xc7c05e40d99bde) (w 0x2f639c80d7125e 0x9206bc0250abd 0x215c5638b5d1e4e 0x168c24a8df509ae)) (q (w 0x35a012c05f0d52 0x12545638b5d1e4e 0x275206bc6a90b46 0x21f403441c5817a) (w 0xc7e309861883b3 0xcc66da852512c5 0xcc619885b91dad 0x3cba1a9c25100d1))) (q (q (w 0x1a0a1b2cc7301e2 0x130435c88ed1a96 0x1ac4a243838b7a 0x12dc1258be28713) (w 0x4a439e8683038a 0x27a45438fb30b1a 0x29ec7618d09128a 0xda43c58a210e76)) (q (w 0x9bc14d868904ca 0x2f8a1c5c711153a 0xf0609480f90b1a 0x29fa1c5c6a30715) (w 0xabc2c28443195e 0x15d431e81528787 0x1f8c43283c30b26 0x282c1a58375105e)))) (q (q (q (w 0x1df40948757088e 0x195c3578f4514b6 0x1a241328683096e 0x54e137829b0716) (w 0x39dc12ac2550f49 0x3dc073887f15a2 0x29fc2c68be3195e 0x4a40a9836b0e8a)) (q (w 0xa6c133826b008e 0x290c3448683096e 0x1abc7a28757144a 0x9941c5865704de) (w 0x1e242e782ae82a7 0x2aa451281531292 0xe2c3578a5b0e7e 0xe2a0a9c38b0e72))) (q (q (w 0x173c30c429b8e72 0x54c504838a855f 0x163451941538536 0xdae2a2812918a6) (w 0x31e20a9c1531555 0xa6c0a9438b8d46 0x170c00988ac82a7 0xdfc11081630c1a)) (q (w 0x16340a84013840a 0x1cf40e241518252 0xf0e2db81b88537 0x54a1e4c60d0661) (w 0x394c60143cd8d5a 0x17ec21b43e18252 0x1f3c3fc81f487c7 0x1b0c1288e9e83eb))))) (q (q (q (q (w 0x102e25b8e0084a3 0x186a208c5cf0c35 0x336c4c444278b6e 0x2a1c4e58a8b13ce) (w 0x10ec1388b708857 0x2dc4181813c84e3 0x4f621d8adb1066 0x6b2216c78f0b6d)) (q (w 0x118a21cc5fb0b72 0x90431b444587ce 0x1cdc3c889488483 0x27f2229c9350897) (w 0x2c2c4a644558d56 0xd601a8c4a88ef 0x6b2229c47708a5 0x14940d6c7770df6))) (q (q (w 0x2cf42f681ac88ef 0x1d0449f84771252 0x252439f89450d3e 0x14f42ec41ad8e6e) (w 0x17ec08e891508ef 0x1d0439b856b035a 0x1de418e8ba9071a 0x24cc55c80690846)) (q (w 0x2344412877d088e 0x112c49a873f128a 0x14bc21c861c823b 0x161425b849509a2) (w 0xac42be85831276 0xdd408f811d1282 0x1df418e84311752 0x233c56d885b0ef2)))) (q (q (q (w 0x1d0449f8023118e 0x252439f89450d3e 0x112c49a83430e6e 0x1684158893a823b) (w 0x8c08e875d1a16 0x251434f8741127e 0x24d439b89490e7e 0x114c498894d0896)) (q (w 0x31ea08ec743125e 0x1ee403187cb05fa 0xbf653387ca835b 0x252a21cc78f0239) (w 0x2b6c5b544538f06 0x10e4229448b913e 0x2f1c6ce8be08873 0x244c40f8e0688a7))) (q (q (w 0x12ec4b581df0b5a 0x108c4288ba108fa 0xcbc03487a51482 0x28f419083290646) (w 0x3d7c21886551232 0x1cc41bb81270252 0x29ea0efc75104de 0x1ebc466805d1ad6)) (q (w 0x4a454381df08a6 0x1a6c3a8890b06ee 0x1cc448c8a3d04de 0x2a1a0efc4b70caa) (w 0x1d7453d85991ad6 0x77c56d88c700ba 0x77e34d8751096e 0x77c7028b1f1541)))))) (q (q (q (q (w 0x35420efc69b0e62 0xcbe44f88c70ea2 0x174252c74114f5 0x77c10a889f118e) (w 0x1a6c3a88a9f1442 0x2a0c158875883bf 0x129e2d2874114ee 0x129c255c7411435)) (q (w 0xac47a544a78b4a 0x129c52e8a8d144e 0x2d8410c832f0b5a 0x1e4434d81df0c9a) (w 0x77e21c87830f1e 0x12b634d87511d05 0xce2266c73f03bd 0x114c25d81270646))) (q (q (w 0x19d457f86550092 0x227c485866d042a 0x9bc67e875115b6 0x8d40f443398d36) (w 0x192409383230f4a 0xce44858aff178e 0x1d444638adb113e 0x12b467e81df0cae)) (q (w 0x1d7434d843904de 0x1d442668a471242 0x1d1454042358d36 0x8d42d281df0673) (w 0x1e0c0ef873f0872 0xcbc6268afe83bf 0x1a6c3a881290b32 0x77e21c81df04de)))) (q (q (w 0xf742118afb00d1 0x7600e80b6846b 0x25aa197cb2f1391 0x10e62f68525167a) (w 0x2a625c86310151 0x29da229c9cb1386 0x7462c44bb960a 0x229c4128831101e)) (w 0x761378b61046e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136351723749416),(1,2150098839976533167854894152990724),(2,106115154387097),(5,240186664894157129163659837469),(6,309517654213071936775535353876),(7,7708157486397265593743519800328212),(8,765079589112872284153543426068),(9,41874576518243460693650984068071268405),(10,981896881436475563),(11,37782916756040582982565917),(14,18278994567687549152463917342360010758),(17,974901),(18,20771236185315939186819436293623324678),(19,6572193984604608457152236703973401),(20,31243388898249398576452173944491007221038190354517),(21,129659803073003585993244677),(22,1144020420774961309),(23,900812295524974729),(24,1026932878649893001),(25,4340913555048982131126227610738821),(26,7416460413526674317414),(27,116561655931021),(28,5111645122406224552872423433011296),(29,38552236802006370351273850346902003848),(30,7121298997547969658976),(31,1139547059998621792),(32,11363757329598631878676),(37,11363757329598631878681),(38,84628386437720248095547414),(39,36573732614440633812492313),(40,11363433064927097757716),(43,76171514163677233965932569),(44,8458014897930269614547881758629894),(46,13872496543862660702233),(48,117108525703264),(49,9740205143287027277828),(50,9740205152083120300036),(51,37782732347147742702280757),(52,1409068),(53,5704785945),(54,309514329482587028516182892550),(61,11363577191111095255069),(62,495233748711197223085636001940),(63,900812294652502148),(67,90672277539926908315402269),(69,26599504347338682325344261),(72,30528955996465788761612296),(74,3791270979592454923379585587350416290236907524),(76,2089338278755945224308930929426438),(80,844301706370777174356961468422),(81,299617156803692288304012959785),(84,299617156877492785294277681190),(85,11678236816),(87,106115691405456),(91,28319894875150207070679122471971175489453024133124),(93,106114550341785),(94,140204444123188),(95,110511187435616),(98,118211795402848),(101,968384432145981542),(102,106115557187628),(106,20741358696745744985229127842321141741367874926642079931211782),(107,69288544831580892699687180014222254086),(108,9408708775686396289184),(111,54503702640835042062978554688285376516),(113,1121523865061171369),(114,16979525684),(119,9408708775686396182672),(122,8412584585258840055836),(131,118757994004573),(136,16783288514256943777325671297853890566),(137,544758906068948990119115890784),(139,2454463747326441799827081155461145),(140,17047724116),(142,139098422247448),(144,1022563257273840240219490779155),(146,65139108669730006770340270708363567123),(151,3791545931733219540917722761482212833845518342),(152,3456776133339972999802994985281808532812906500),(154,968384431072108646),(156,990902431893364832),(157,100616656592982),(158,124823804750241925576384538),(159,1121523864993865881),(160,819742003801809042),(161,217903743264660562530653118484),(162,963870386419851410),(164,886420382720331309042683936869),(165,119989614136321549866778630),(168,84628017489329074265554952),(169,540489683336241191),(170,299617156803692288304013025305),(173,136352328228984),(174,13135225820142959427687),(175,614075690251206369365896134758),(176,107598382910851808959569965),(177,102815948365981),(182,136347495350312),(187,2150123604822501335320604474130436),(190,234970917024642749074449764047382063738605271225860102),(191,1396207697397194774),(198,986391133604241540),(200,981888085410554019),(205,841883854731547916005938503693),(210,20771378191898561837303293966025039908),(211,17614319690375003425671461013129576452),(212,2150123604822501389363800002658310),(214,35810090766470751631237136551415005772606410375172),(220,118761215754336),(223,767592949359843487113011437593),(225,10330573032681254363156),(226,16711581748),(227,94905178111042243969409047),(228,11363460090922572947476),(229,2535538911241274398373068421914649),(230,93696104744499372198453270),(231,1139505274261504064),(233,1139516821147672745),(234,7121298999747529728151),(235,32040076422541273087885342),(236,9334921797192467611692),(239,5608355194442667712553),(242,17047224440),(244,8322318388),(246,60755643725625465213493344),(247,84628386437713650757304337),(248,136903425425473),(249,381132203472411013419583788318041982533638),(250,237703832053155936910694285318),(252,88521357631584),(254,990889235539173472),(255,106113677910112),(258,88521223381088),(260,88521223315552),(261,106113677893728),(263,88520954880096),(264,106113677860960),(265,106113677795424),(266,108203325463027739284398121),(268,36574064790963392231170089),(269,124825206662251983023669283),(270,2324550989006577524742),(271,116561185243190),(272,5111711971771849520910708813307957),(273,65288783422201560281784416),(276,8458074320261191875940989834305542),(277,2211032737889233837254991509766148),(280,10920940890739064381445),(282,93096623032126378974003241),(288,3726625148993790189613),(289,56494339993990114453495406719695831060),(290,8117553799512282546328),(292,17047134329),(293,8412670144302153113621),(294,119310501748857),(296,69218419633346648208646297),(297,13872496525718638207017),(298,14610969830388903690246),(299,95668317429856),(300,846779545088639120),(301,9297888682611179692156),(302,1026919682631073957),(303,1026915284316102803),(304,1139532214645293120),(305,299617156656059788919784898580),(312,11437247068318063779875),(313,1148524020469407897),(315,255924466289007791127670959016845175773806136389664774),(316,10847144907794593128457),(317,10847144912193109418018),(318,567611094808594342403995099243303550558214),(319,92919941062758),(321,96218610196582),(322,100616656707686),(323,855785096552505507),(324,12147687524),(325,100616522457190),(326,9298028311789867204636),(327,8560181062994285052006),(328,94019519832167),(329,100067035111527),(331,7221280614359363798183568682098724),(333,2039860),(339,2408730958509805123336892253019947327749169172),(340,990910678230745184),(341,60755643707594021924831328),(342,262468981064669255242208034820),(343,990902429678772320),(344,1148536115969925216),(348,462835196501346766856768260985893861662726),(349,70125113921492577663877265),(350,60755311598653848641806438),(351,9334921800490868220000),(357,9334921798841332474009),(358,8376927351290867061626189736648754),(359,11363649242107526488089),(361,8053596185),(363,7674714822310257369228),(364,131403519107230),(365,11364221272378262659097),(371,7221379649562506696173298448048133),(372,138555176222804),(373,2548021),(374,2048741273713005791653531503370260),(375,299614134304675797248877436973),(376,1148524020402397338),(379,72242025431955880436670604),(380,16040444007),(382,484579372508107800746192115956751504900102),(383,139101174472748),(384,17115859179572330054997606062190960646),(388,136899667656732),(389,487301631484067362342694024927938430943236),(391,11363649248705267540013),(393,57430913249740898260287591),(394,855784545856987280),(395,16040419431),(396,8053858356),(397,257522056795314166893839196185),(399,1139529467276034144),(403,89464347776934416151093256),(407,14227767348),(408,995415372738592796),(410,767579046048839622079690473513),(412,138553834045524),(416,1032474637598514423531754258452),(420,3247009800328629886995),(422,106115422871725),(425,125905424130092),(426,138555109081153),(433,139096274509849),(434,240186663971797407479105822745),(437,292180146544188141653834743833),(439,138555109081185),(440,9150400301163202388088),(444,13134644785965663854597),(445,28319002966497411762690569886393961111360643719218),(446,9187528005630316191846),(447,1135012671696379957),(448,1148521271623278762),(449,93700938467066896045236277),(452,1026904284635766849),(453,139654687694889),(454,140200686117008),(456,64382421166437909448949856),(457,837725059920863261),(467,833265447134036008),(474,8322482228),(476,136899667329052),(477,1044953324540182630),(480,292180146544188137805409624072),(481,968388282584137824),(484,995381837633945628),(485,1121482073484525593),(486,57728051781671),(491,7464832938897479922142870482845742),(496,31240913380764592159845748161821230036170324484102),(497,9335079443521799487584),(498,136900472963112),(509,85841887288559785981747220),(510,138548934615068),(517,108207679295457748314808418),(520,905329638242394208),(521,59155351866307656331000883736912609316),(531,968384433756446816),(533,5030602147047775173510061252853820),(534,119311441666169),(537,2398342472200383283220),(538,534855083523274103454310801556),(539,125358956970084),(540,42041460303293668268994162369327964213),(543,26297272793356932942602248),(545,119311307448416),(546,3800484175185682251821),(549,139098421993496),(553,35560905814862218436968924344958222374),(554,1693419988264329289),(561,3800484175735438065709),(569,140200551866512),(570,309517654655852345188011122733),(571,614083851607424051560550899808),(578,89464348029142593159110664),(579,869299193969549478),(580,15938473325626191806500),(581,1022603762376628244772181958697),(582,8449433037409784758374),(585,262473817026188621641226010630),(591,11953868503918762827780),(592,11953940561512800755716),(593,136903762026592),(594,139103522553940),(595,76469022635085631278546969),(597,139101106503744),(598,10957910971969140351017),(599,102262634897459),(600,77076142290416910214611088),(601,17047224445),(602,136352327770176),(605,529902414347158325133524410404),(606,179227241021511),(607,179227241136199),(608,118210990497894),(609,14362935495),(610,13423403111),(611,14362927207),(620,309516445619311716127276900393),(621,56221692169610204904169533),(633,140200551833744),(634,136903762042976),(635,1824016129241743426),(640,29017319088586640263872516),(642,13134550210374026240036),(643,93393504530379916156772393),(644,14499591243684718878724),(648,1144020416613294133),(649,114912388055181),(651,11437409201753074081823),(654,9335038892430503157908),(656,136903761535072),(657,119311307055200),(658,139103053258848),(659,869297544702009446),(660,114912656949392),(662,299614134230830281306044538916),(666,869297544769151129),(667,114912724066400),(668,4340913555048982131126227812106385),(669,114912723607648),(670,114912455172192),(672,7121285486199130292377),(673,114912656490593),(682,107598235323379625314517013),(685,1387141124380196893),(695,118210989703264),(700,121510330343520),(703,267413184328516435352175673356),(712,12544200349122673844244),(724,1967574488935790530401647559155737),(727,119311441764448),(730,139104864895060),(731,119311441666144),(732,139103053652064),(733,119311441272928),(737,121509793472608),(738,121510330736736),(739,121510599204960),(741,3800484175185682210836),(742,136903761928288),(743,119310501748832),(744,121510733455456),(747,9150562459341049495649),(749,9150562458240732561505),(755,1022641234502095135462077472788),(756,299612924825269208975067684905),(759,75263602088697211659649160),(764,102762421346443917250895892),(765,139103053766752),(772,262472305979671137239836409884),(773,138555109671032),(774,121510732996704),(775,990910679237263456),(776,990910129481785440),(777,139103053717600),(778,1139516820879122589),(780,120960775880800),(781,972888033383817312),(782,120960239009888),(784,7969862727489610219665),(787,119860459274312),(789,3800484178484351377453),(790,9298154428528259072029),(794,1576312102422495262),(795,13134536690777708732461),(797,93393098625440303915671572),(802,4464566977782614499373),(803,1022569000003632902621381337123),(805,37782178872765186451062813),(809,977365239832690760),(820,4203851097823481878875399682963338270123171846),(821,70125667436400930001584260),(823,13208400242012121243686),(827,131407277514854),(828,131407277252710),(829,12544222867120810532893),(830,131404995551334),(831,130857454583910),(833,127556637737062),(834,1121496923871871078),(835,130855172620390),(843,125355600715879),(844,1333121018059104294),(846,6896323827508698828240019865698324),(858,128108474212454),(859,128108473950310),(860,136904835670118),(861,136904835407974),(862,128106594902118),(868,1117020815994716263),(869,1049464070926041191),(871,292186494068963530994793226313),(872,13134545706773861965860),(876,32644797613785568709779494),(879,15053106174029839482925),(885,11363577188362450542621),(891,933483262886526918860158042132),(899,8449514108801221181593),(900,140203772993638),(903,17047609518),(904,8322482276),(905,31133566489239492302675988),(912,9408681745840482754707),(915,905319193217540233),(922,302088503152099492075334344726),(933,13134536690777708666921),(940,954873080286224409),(943,90673421260580225223573545),(959,140200484651111),(966,30528587061584315644411924),(971,14351864145614343290884),(972,1751958535203815490),(973,14499438098204019703812),(974,11363757329598632009764),(978,1783450743219552262),(979,15089733908562725355524),(980,1841997538375368710),(981,36573843421020160629440532),(982,765084727195193116863389728804),(983,3481897),(984,188180789725234124029280960516),(985,3514653),(986,3547417),(989,3252489),(990,3318025),(992,14315015690164528848900),(993,3219725),(996,124824616366432827151122451),(997,1765436344710070278),(998,15385134061506068627506),(1001,126033652970117782307250201),(1002,8117504251668567629920),(1003,3481929),(1007,138551350992960),(1009,3514649),(1010,84628386370166254490329113),(1011,3219739),(1012,15237560108916392214578),(1015,139654957080733),(1017,130307430506668),(1018,3547421),(1019,51675685662887813990250139063127580692),(1021,3481959),(1023,3186983),(1025,9924807708507631837218),(1031,3547433),(1035,3481901),(1036,3547437),(1038,14295760960),(1042,3547445),(1043,2393542227302386202213211216969736),(1045,3449143),(1048,3547447),(1049,3383611),(1050,3416379),(1052,99139628415845147576139784),(1056,1873563973359304792),(1058,125352446599271),(1060,3219781),(1061,3252549),(1068,3481969),(1069,3514697),(1070,106114751766686),(1071,1769972933713297474),(1072,262470492258837264976979705860),(1073,136904835653801),(1074,3514711),(1076,7708157486397265575727470345429012),(1078,2454463749140420897130723569901606),(1079,3449173),(1081,3514709),(1083,3383639),(1089,36573843403006862437031965),(1090,12544182333624451440660),(1091,1026909785281298532),(1095,3514721),(1098,126035128777207018860814356),(1099,3449189),(1100,309521885859327508242703425577),(1103,3383655),(1106,869295343665283174),(1110,864780198695960640),(1111,255046176864330879080394727460),(1114,1116981777828708472),(1115,14020088505352952971324),(1116,299608088568588428247082311721),(1117,9408708773487171707040),(1118,1134996176338190460),(1119,12617996332616766644249),(1120,65893984305373307922112576),(1121,119860996178004),(1122,1396149973036736534),(1125,8412471988114417819676),(1129,32644797613770723155132457),(1130,1026913082406707240),(1132,3416445),(1133,124826092412248034099478578),(1135,9187347846801814560928),(1139,127554489729095),(1142,972895730502123622),(1144,1031442525658071142),(1146,8707894634869326946406),(1149,1139540461855670368),(1154,1144040213863538790),(1155,16040583271),(1157,11437512780695071825939),(1159,14647012061241271173124),(1162,120960775757920),(1163,2287666511357753344020),(1165,732932442902969873816969617444),(1169,11363649242107526488084),(1171,532374972536448150870152126560),(1180,106114751733918),(1185,1121523864054538393),(1187,881516071277998931781018525716),(1200,12886384704),(1204,7121289990349184671904),(1206,900812292571865128),(1215,13872496543862459277337),(1217,65289410742128094764662880),(1218,119860459012136),(1221,2693463350283608498201),(1232,117659959255191),(1234,97318323159199),(1238,762635143024302555813766381596),(1250,1724185573691970525853274863861785),(1251,119860459110452),(1254,11400583292892121530416),(1262,89464237222574612355031048),(1264,990910678230573152),(1265,126034501659974905887039529),(1268,136903627710566),(1277,66497856896844568011686036),(1279,30529029805961730265759748),(1285,12483231802),(1289,9150539907251877355541),(1291,299617156656046260526568996889),(1292,119860459208768),(1295,3166831053069703132748883200831401373210902534),(1301,5534563710149014913091),(1303,21762362033678585266511876),(1309,102762089264516543759458309),(1312,163424709612943488351884935172),(1314,51509978324425546537373823031492870148),(1316,136354073247864),(1324,1139547059998621724),(1328,51343216404663848929828644010869293062),(1329,130857453797415),(1330,27404360062709431466254141568975897514718521327620),(1331,973128469113632278444939690020),(1332,262470491963644309505084358662),(1333,14610105065593773359110),(1335,1010261835289832953430967541780),(1336,102266795630643),(1337,163424709428498568361369796612),(1338,7969961814929762885780),(1340,3991974965117418985082538755479856008296185860),(1342,105564391546920),(1346,2804112281281264459785),(1352,262470491963644302907209203716),(1353,13134644787066249257001),(1354,262470491963644311155090112518),(1355,2535568626940742411780187117355028),(1356,1783485382601162818),(1357,139101106634816),(1361,90170892574759),(1362,136352327540800),(1367,1121505171148709990),(1368,139652205051969),(1369,35667370430758766072111111),(1371,37178453918299658996064292),(1372,1387164214527172653),(1373,3416373),(1374,3088693),(1375,6896318882398371636432019523182612),(1376,3449141),(1377,462800802524104501441175937416931626360838),(1378,36573991003988746660323369),(1379,3416405),(1380,1387141674270367764),(1381,3481957),(1382,97318390276254),(1384,14647012050793696116740),(1385,212522434562944746281378621978594027842483066687766532),(1386,7121289991998519247001),(1388,118432388034164585288510338971946262364166),(1389,3383607),(1391,163421989087109479419942584324),(1393,1387177408666705940),(1394,1121502422638190758),(1395,37782916774040687840886804),(1397,37782916774041237999493140),(1399,11363649245956488470569),(1401,1391678813230661720),(1402,138552760860792),(1403,15238159087663946547222),(1404,11363757354887399489581),(1407,886458763938104537794700689430),(1409,2454421655249375110505553195245604),(1411,7896107249999589056584),(1412,2793781),(1413,17114341559),(1415,886458763938104537795170590761),(1416,65289927264471310797054048),(1418,120960977461407),(1419,100065961246871),(1421,1071982616738316390),(1422,982954919705807997295122317321),(1423,2089023),(1425,7896161293195117494297),(1426,217896187293811511616619069460),(1427,255046175757377596626382954532),(1428,17114341479),(1431,14228562004),(1432,8006715690937836839061),(1433,8412440461270913384512),(1434,107598235323386772274356229),(1436,833258850064728128),(1438,36573843380488864300179485),(1440,1396220891536728086),(1442,138548666179608),(1444,114852565098906732856778781),(1445,574473094970082794893888233608),(1446,12544177830023884120084),(1447,12544330953511867547668),(1448,7121285486749087539296),(1450,17114341563),(1451,125357278396474),(1453,4706083584322330994628697533776004),(1454,3416421),(1456,13208364209366676987945),(1457,1139532214243139642),(1459,1387141124380139545),(1460,118761685852262),(1463,2109620692288900978903601092263956),(1464,1396149973036736550),(1465,31133566426172603503026196),(1466,139654017286331),(1469,1031433177661751398),(1470,9334921798841265365145),(1471,1387138925356941332),(1473,3394597273063037247507),(1474,1121523862913359968),(1475,1121502422369673373),(1477,842268249416818790),(1478,96716463916148333144834080),(1479,3088681),(1480,88521357598816),(1481,76775976785270116394491968),(1482,7121289990349184696464),(1483,12580949703387970306068),(1484,103366643630143),(1485,11363487112521276825641),(1486,30528623955077411402825733),(1487,136902687924377),(1488,7121298999746992775264),(1489,869297544769233046),(1490,8560118009301034098824),(1492,106114550341728),(1493,206718655995932),(1494,118210990096486),(1495,56826413392396192471875724),(1501,1121506270660337766),(1502,36574359961388218787110948),(1504,16979525732),(1506,69217792367483099657945190),(1508,11437445230550092947478),(1509,299612925305010656780795355165),(1510,58337459977440638203617416),(1511,2535603290470436162648534027829268),(1513,138554371768539),(1514,9150611980239077974053),(1515,1607818055877279780),(1517,2190750330402161762012256058769428),(1518,11363649259700249575429),(1522,13134644787066249322537),(1523,1387144423317872676),(1524,105563586240540),(1525,30528771542542449228791813),(1527,1121524407165583400),(1528,118761685508249),(1531,11363757328498919055396),(1532,11363577188362316185625),(1533,36573843362459620236214308),(1534,13872496543862459400233),(1536,7933005282983690838118),(1538,9408708760840304377952),(1540,1032479775680835256241600561188),(1541,77076142290422958401003616),(1542,11437512782895236112425),(1545,9334975845334053494932),(1546,869298094457823328),(1547,9408708775686597705904),(1548,102761941677051505598177305),(1549,1387199398496583700),(1551,11400511223751936237593),(1552,1139515171880018074),(1553,118757994004561),(1554,84627943648301887787311124),(1557,1121500773102174361),(1559,250090185208498722006635028500),(1560,7221379649562506678158901750562836),(1561,102762421346442267177754644),(1562,102762421346442267177951261),(1563,7121298997547499782302),(1564,13134568224771998818340),(1566,13134568225872584286281),(1568,32644797613767974040444964),(1569,136902083354688),(1571,11474343214599618478088),(1572,1121523864054464608),(1575,628942455591690751429505859604),(1576,70126146975193350909665413),(1577,11437373172956055093273),(1578,126033911292098154030465044),(1579,101167350997015),(1580,11363649243207575085076),(1581,1121506820483260512),(1583,36573732681992429199761428),(1585,267426182052135883570458206230),(1586,828762947690086502),(1587,995414278663307360),(1589,309517654655852345188011106340),(1590,118761014427744),(1591,139649252008041),(1592,1396146124611698710),(1594,13577880057941779415088),(1595,17047527548),(1596,17047691364),(1597,10920927384338698674184),(1598,240186059508878591315727818760),(1599,1144052856702607413),(1600,227807566732857313112256561172),(1601,8818408463377465000094),(1602,6287906010875685696251216376569860),(1603,120960977199261),(1604,9334921800491069710505),(1606,1139532215987470420),(1607,84628054247692739853574152),(1609,9335038892430503157900),(1610,66497856833785376866992273),(1611,11363757331797655191572),(1615,299614134341569300789794873380),(1616,14497275927),(1617,17114292407),(1618,824254399589310608),(1619,1135012671495053365),(1621,8560081976655523119113),(1623,103367511405016791560798230),(1625,120957017260121),(1626,36573991008492346287743012),(1629,1396220897979195445),(1630,9335119974268372779052),(1632,11363464595622852927529),(1633,1026913077574344741),(1634,309517654655852345188011122724),(1636,10920940895137379459110),(1637,7121289990347640987785),(1639,1603406818917769252),(1640,299612925305010659529708707885),(1641,136903627685984),(1643,564565343267803087557919940633),(1645,36573732681995178113146921),(1646,7121289985950198530201),(1647,59157542131308132142980326755477463046),(1648,869298092913451057),(1649,13134568225872583958569),(1651,9298280528768270303304),(1652,11437445230550093045801),(1654,5030515483991691649145729809907864),(1655,2080949),(1657,17047724152),(1658,12618036868861838139465),(1659,106115422715932),(1660,140203706032315),(1661,837755300986986549),(1663,11363577187812694728733),(1664,8412471985915394564120),(1666,106115691372688),(1667,8117504251666151710816),(1668,1121506821087109222),(1670,881516070503235680685217390612),(1671,13872496543861586862121),(1672,7221379650771543236786418746949652),(1674,881506399244266231986502672420),(1675,455615435660289574526656888980),(1676,102762421305909871135793181),(1677,89464348029135995418124293),(1678,12544348970109601751060),(1680,12214255668),(1681,65289927187891973579284616),(1682,841825826218405933858657837069),(1686,8080435104440829116518),(1687,13134536690777708666916),(1688,11363577188362316300313),(1689,117659824758903),(1691,12544200349672429264915),(1692,495231025565569714135125794841),(1693,742796666782169733297973993489),(1695,990909026748538976),(1696,10920801280799883427865),(1697,139102986403949),(1698,25691703047370651400871958),(1699,968384430870413408),(1700,26296424243129542303260697),(1703,767592950024435243199765078069),(1707,8117540280463371935840),(1709,13134568225872584024105),(1711,105565666148406),(1712,12544222866021097381913),(1713,4353823461293957480455),(1715,95668317397088),(1716,31133566412661804620914708),(1717,118211795796064),(1718,11400556238304780255240),(1719,1261056275853246471),(1720,7221379648655221950059385349939220),(1721,32644797613767974376046633),(1723,17047683169),(1725,13134644785966536532036),(1728,12544222869320035377172),(1729,1603340298196131876),(1730,7822230220408129495172),(1732,136352394838070),(1734,9334921792793481552025),(1735,250090185208498718157673103389),(1737,1603340847951945795),(1738,562205623273948927328412147479558953918485),(1739,1860053724232704050),(1740,1531272257522393108),(1741,9150314727822211350612),(1742,10920940892388331929605),(1743,130307430383661),(1745,13134568226422339739683),(1746,105564659392553),(1747,12544240881519320178708),(1748,819754096349077556),(1749,11363577188362718978073),(1750,11363577188362450542617),(1753,84628054184644544429195281),(1754,138553096503420),(1757,11437512782895235981337),(1758,138550612820068),(1760,89464348029139843910148101),(1761,139104864895028),(1762,60755311598650549368701024),(1763,31133566426172603503026198),(1765,12544348970109601751108),(1767,41210530464962942217978345482055991416),(1768,1032473428561955796012945801221),(1769,124825317342716425280978979),(1770,11363649242107258019859),(1772,13134568228071808999492),(1773,84628054148616846921859080),(1774,13134563722822712401961),(1775,103368729025234195102474310),(1778,14056833363716612964420),(1784,703177749821822150881258446868),(1785,12544200349122673451028),(1790,4381530368342878068671140659871889),(1791,1121502422839517334),(1793,463926290647719977),(1794,272378244514438206082985115689),(1796,7121204404911619604625),(1797,30528956027997586175721480),(1800,2190757759251544686370865824809028),(1801,25691961333322227715874838),(1802,84628054247696038992486420),(1803,10920801279150615986201),(1804,250093207596888775321025060889),(1808,36573843362459620370456612),(1809,7121289990348245041297),(1812,26297272802366881110859801),(1816,4381530368342877992108847482986632),(1817,89464347812967062064930824),(1818,6715371477258046119973),(1819,302086991478316143573624832025),(1820,7969822186295729070103),(1821,777463219196379063835288641562),(1822,139102248345788),(1823,8560118005452541960325),(1824,11363577191111229612061),(1825,10920927384338698674214),(1826,13909313461468149473316),(1827,2190757759251544668352068463411268),(1828,107598382910851808959569961),(1829,3726625148993387438105),(1830,124824727087445609443172371),(1834,37782658375505168960921608),(1835,534852968530387177594783252633),(1837,1387177408666705956),(1838,12482781242),(1840,1121524414817165481),(1841,119861130395734),(1842,13134644787616005259300),(1845,15385071002865149321257),(1846,17114062999),(1847,65288746528717261757423752),(1848,1135012663307706397),(1849,954846687443263509),(1853,250090185208498722006635028509),(1855,128106528039079),(1863,7896071203610115440665),(1865,1603350193733672996),(1866,103367511427536988922372166),(1868,106115154280476),(1869,138549740183592),(1871,70125113998057619821199513),(1872,18740564061042715864014870),(1873,1135006073687089211),(1874,11437373172956323569689),(1878,869298094726373546),(1881,13134568224770857787428),(1882,93091900251237576618647572),(1886,4381456082568430915963916080717860),(1887,2535603290470288584192343247396889),(1889,125357748199465),(1891,101167352037535),(1896,1603338098971156525),(1897,7121294491744822140980),(1898,703179261901438377002587602964),(1901,102762421305909871135760404),(1905,12544200351321898524692),(1908,17047691361),(1909,17047691388),(1911,17047437516),(1913,4381530368342878032642343640907921),(1915,107901130937641026630336562),(1917,139654957080672),(1918,227807566732857313112659238932),(1920,4624864813620432626024280010244137),(1921,6247281772059056059876542721105940),(1925,869299193969320086),(1929,37782658519623655907237908),(1930,100063880609846),(1931,93091900251240875354857492),(1933,309515538777341526818572050452),(1934,7221379654700699738004498948890644),(1938,138550679707702),(1939,1032473428561955796012945842181),(1941,6247281772059056059876542721064980),(1946,75263602228335191608819848),(1947,11363442076524667445268),(1948,309515537891785217990958850073),(1950,102762421292397422382063641),(1951,11437373172956055117849),(1953,136353737048184),(1955,138555109113921),(1956,125357748330601),(1957,17047715961),(1958,17047716088),(1959,1135043460841013357),(1960,138551351017593),(1961,138550545686580),(1963,136352327770232),(1964,812120101274010199155186147398),(1971,846786653429897556466059370521),(1972,13134568224772870971428),(1973,11400574281844173340708),(1975,267426182052122370021991555097),(1978,1144051210186719272),(1981,11400839995867630174216),(1989,1135012669683114037),(1991,1135012670756855861),(1994,9335169524311380041848),(1997,1144052847911280685),(2007,37782732347132897147633705),(2029,1144053408404865052),(2043,623990696393527666154492207129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227c638856d0ce9 0x1cfc54344cd95b6 0x210226aca8d09a7 0x1d4440d8abb099a) (w 0xce226ec26f0d36 0x7454f84dd0dd6 0x2484546828d13a6 0x1a6c1ee84230836)) (q (w 0x1a43c181df028e 0x2ab4208838c89bb 0x162c53d438d94ba 0x231c00e875d09aa) (w 0x33a47028adb0092 0x51c34d87510686 0x862208c78303be 0x27244e7858b0c9a))) (q (q (w 0x1d0420889cb09bf 0x10c41d1838d0e7e 0x84426e847d0902 0xc843c1878f03be) (w 0x7454d44e58652 0x289c3a189bd09d7 0x51c34d84e511fe 0x13963c8878303be)) (q (w 0x13543a082370975 0x114a25dc69b0152 0x84421184810746 0x13c63a189bc89db) (w 0x1a434d84bb09da 0xe8c45d44ed8992 0x13b40548a8c89f3 0x1d44190832909ca)))) (q (q (q (w 0x1e3c0ef826f0d36 0x1dfa272c7910f06 0x84406c833308de 0x13b41c6847c89db) (w 0x9bc16f80a909ba 0x2ab4546869b0ea2 0x1e443c18a270422 0x12b21c6c1df0f1e)) (q (w 0x1d446648807099a 0xf2266c26f0d36 0xf60568451134a 0x173c540886d14b9) (w 0x162c25640ad8a46 0x4540298a810546 0x844272816b02de 0x1a426689d30746))) (q (q (w 0x2b43c88a27071a 0x77c3c78783151a 0x13b63a8869b04de 0xd2c0298c4706ed) (w 0xbc40828a0d02e2 0x13b408f89a1028a 0x274c1d1803d015a 0x8441c68069099a)) (q (w 0xda45468a27155a 0x9bc34d82950ea2 0x1e443c1878f03be 0x4163a180ad89ca) (w 0x227c33a856d15fd 0x1d4440384ad15b6 0x5c2178c26f0d36 0x295a06dc16f01b6))))) (q (q (q (q (w 0x114c054801d0e7e 0x77c0a3826f0b9e 0x1d442728ab30f1e 0x13aa1c6c0ad0d36) (w 0x36c10889bd0976 0xbc41518053071a 0x77c0a3826f020a 0x2acc3c887830f1e)) (q (w 0x2b434d875109ca 0x11ec11a89ca820b 0x2c3c3988431057e 0x2b6c44f8abb042a) (w 0x2b434d88071012 0x1e3c3c88a1d0422 0x2b6c098421583be 0x86446387310caa))) (q (q (w 0x16142e78a531a1e 0xa8c6ce805301b6 0x28d450e8211042a 0x51c13780d3020a) (w 0x2acc3c8878f03be 0x41634d875109ca 0x1e0c10c864d09a9 0xf421180ee8263)) (q (w 0x1614098403d814a 0x14c01e814502de 0x287454782150546 0x9bc34d829506d2) (w 0x13943c8878f03be 0xe32077c105015a 0xf40a2816f0e86 0x1e3c0ef829506d2)))) (q (q (q (w 0xa8c0298105015a 0x1a6c13780ef05e2 0x21b452f403d89ca 0x148c2e7838d165e) (w 0x77c137869b0ea2 0x108c4d241318f1e 0x5140ee847f08f6 0xda401e813102de)) (q (w 0x41405681df052a 0x3bc17882a300a6 0xf6272869b04de 0x2852098ce6d0289) (w 0x148c2e78a1b10da 0xf4514813102de 0x3bc17882a300a6 0x9bc34d875106d2))) (q (q (w 0x13943c8878f03be 0x193454d403d820a 0x2874056858b0432 0x77c3c7803d0422) (w 0xf410884ab0f22 0x2b43c8878f03be 0x1d6c3a183b2807b 0xf4056829506d2)) (q (w 0x41639f80ac81df 0x9bc2668699139d 0x137423e413185e2 0x10c421c82a90666) (w 0x137c00e841114f6 0x2a4082813100d2 0x1394559814704de 0x844056869b0ea2)))))) (q (q (q (q (q (w 0x3bc1d1838d0f1e 0x2b43a081df007a 0x3be72184d48153 0x201c44f8b6109a5) (w 0x28741d189cb01de 0x1394056803d0152 0x77c13787830f22 0x16ec2458806807b)) (q (w 0x2a60ef878f007a 0x2b639f8b291541 0x2b60568b291559 0x1e0c0568a9b144d) (w 0x228438e8e6a815b 0x9bc0568b611c86 0xcd2054c7910152 0x27543be8431088e))) (q (q (w 0x2b60548791137a 0xcbc2d082b11385 0x1d7425b89d51ad6 0x2b6c3fd88c70cea) (w 0x1e444de80ad105a 0xf4137869b0ea2 0x2b612480a90f1e 0x2a6054878303d1)) (q (w 0x1df42188ca11791 0x2a45b088a71062 0x1e3c01e85bb015a 0x144463f403d83be) (w 0x4ec4be40a98eda 0x14d403440ad93b2 0x416179806881df 0x2df2098c1d10a2d)))) (q (q (q (w 0xb5403441d18596 0x1b6c37682ac83bf 0x1d9c1a28b490fd2 0x21ac116823f0046) (w 0x334a10ac86f11ba 0x19645a4421990c6 0x143c2944215842a 0x8d629081b90c32)) (q (w 0x209446e82150391 0x18142b3887510de 0x16bc30c42158ece 0x2d9c55e805c8493) (w 0x16ec30c42a98046 0x22c51742ad8422 0x10fc0f381e10876 0xd2c1f481431a92))) (q (q (w 0x2ba0a1c54501e6 0x323a057c431190a 0x16c19340e781ce 0x79e20d806883c3) (w 0x1a215fc41500d1 0xcec03442cb8842 0x93e127806885ab 0x10ba178c41700d1)) (q (w 0xbec03442f385be 0x97616f825c85f7 0x1a2193c6fb00d1 0x25c03443358df2) (w 0xbd617a8068812f 0x1a219dc2df067d 0x10a40344337866e 0x24e0498068867f))))) (q (q (q (q (w 0x1a204dc2df0135 0x23403443338666 0x23e0478068811b 0x1a21c6c2df16b5) (w 0x32540344411979a 0x105e2588068882b 0x1a220dc54100d1 0x2304034442190ba)) (q (w 0x10a616f8da48847 0x1a2217c8bb00d1 0x3224034443991be 0x58e0b18068887f) (w 0x1a2229c2df1f1d 0x27ec034448b9b9e 0x12b67ca80688957 0x97a258cbaf00d1))) (q (q (w 0xd34034425f85be 0x12ee6768068869b 0x1a2266cb8b00d1 0x25a403444d391ea) (w 0x1376566806889ab 0x26920c8c19100d1 0x2e1c03444df85be 0xbde17b806889cb)) (q (w 0x313a275cb5100d1 0x1c8403444ed85be 0x13f616f8ea289f7 0x1a2016c02d00d1) (w 0xb7c0ae44ff9816 0xe616f803882bb 0x1fca0e7c2df039d 0x4c03442df85be)))) (q (q (q (w 0x94612880688027 0x1a227cc4f900d1 0x32f43bb406981b2 0xe261c48a2081b3) (w 0x376430080e71521 0x3c9c3f18dcb1b46 0x20345638b5d01ae 0x125402f85a31012)) (q (w 0x127407b8c308a1f 0xe261c48a7a81ef 0x27644f2806b1261 0x152407585608a23) (w 0x1e0c39f8a268a2b 0x1d4408b45178f22 0x12411b8300822f 0x852180c0f91ad2))) (q (q (w 0x1514088451981fe 0x18e445741118b2e 0x151467a852109a2 0x125425c8ebd0b12) (w 0x226c42d889310ee 0x1a4400e451f8da2 0x252c0358a80803b 0x14ae1f5829a8a53)) (q (w 0x1f2a0e6c12d0399 0x54c1358485016a 0x206c56d8b7108ce 0x2b0442188210f5e) (w 0x22dc332415395de 0x119e376849b0c02 0x8bc0f583ff0b51 0x27c4088829a8a6b))))))) (q (q (q (q (q (q (w 0x14fe4a58921151a 0x1bbc5b787331edd 0x3e432684950476 0x152607c8ad88a83) (w 0x20945658eb31d69 0x8ec377887510e2 0x1cbc7b58eb48a97 0x8ec2a58f3d0e66)) (q (w 0x152e377849501f2 0xcc22a6c7a90dbd 0x2c246d645518bf6 0x3e430284030ace) (w 0x8bc0168a0e8ac3 0x36b22b1c35f15c6 0x33460b456d983e 0x15ce1a58a448ae3))) (q (q (w 0x15d620080ef19f5 0x3da42bdc6a11301 0x1b44b345838cc2 0x250c3b289290b7a) (w 0x259439e81c511d2 0x33dc4ab406d8e76 0x13aa2c7c73901ea 0x334c4b34593866e)) (q (w 0x25c443186bb00ce 0x259439b8765038a 0x1cec290873d12be 0x24a439c896b18b6) (w 0x163c4ac875b05a6 0x165e0a587a480cf 0x163c4ac879500cd 0x24a4169895880cf)))) (q (q (q (w 0x1d6c03383af0756 0x1ce47d7896a80cf 0xd0c033894f19f6 0x2ca41d8458f92aa) (w 0x169e4b9806706a2 0x25cc2d3873d0179 0x38640e18242817b 0x22fc6c185450b1a)) (q (w 0x21cc56589671e7e 0x27a456d88770fc6 0x257c40d88231042 0x3e44658e4b18b2) (w 0x1ac4ac83a5038a 0x2f44aa892912b6 0x253c39c896b0d46 0x256205ec3b900ce))) (q (q (w 0xf2c4ac43a587fa 0x2f649480bd0732 0xff21e5c31d1acd 0x2f41d689590e6e) (w 0x1db458583a4817b 0x30e44af43fd92e6 0x234c4108d091596 0xff44aa834315de)) (q (w 0x253c39d857512ca 0x1b8403388cb017a 0x1db439c896b074a 0x24a472583b887fb) (w 0x17321dcc067129e 0x2f435c876500da 0xff41dc895f12aa 0x1ce44b5876d074a))))) (q (q (q (q (w 0x380c190857080db 0x2554036858f1882 0x25cc37088cb017a 0x1db439c896b074a) (w 0x3122033c067129e 0x2c2c033406d8d72 0xa6c3b683a512e6 0xccc23c40678612)) (q (w 0xbfc0ec80bb0892 0x1e0c4b740bb872e 0x7664b880bd80ce 0x231c43b80290155) (w 0x183a014c8c9158e 0x1e444b743098a6e 0x1db42a843a580ce 0x23a456882548773))) (q (q (w 0x374a12ac97312b6 0x231c6ca8267077e 0x198a1dfc8c916ba 0x69e394876b034e) (w 0x23a400181c704a9 0x2bdc463400392b6 0x71e033896f1756 0x256c47481a70005)) (q (w 0x69e3b488da8007 0xc5858c0d12a9 0x231c4198adb12e6 0x1a9c5d588c916ba) (w 0x2f7455c806712de 0xd6c2aa81a701da 0x2d7435388d1104a 0x2eac46382371192)))) (q (q (q (w 0x19c4b78023068a 0xefc74c89548007 0x956033896f0d4e 0x25cc58581c712a9) (w 0xd5c1ad82550006 0x23444128023046e 0xd14033896f1756 0xc07a894e8007)) (q (w 0x1d0c4a9873f12d6 0x19c4b78be912ae 0x53c05a80648007 0x1eec0a5812301ce) (w 0x2f7409784071076 0x23a439f896b0476 0x1ed41de876d12b6 0x26b43a888c9158e))) (q (q (w 0x3e41ad85a50a9e 0x2eac46888251252 0x254c1a1806712de 0x25640e880030e86) (w 0x3d61d2894f0006 0xd0c5cd8b5512b1 0x71e39f896a8297 0x35212aca731c85)) (q (w 0x99c5b8821b060a 0x8dc1a18adb0ca2 0x20ec3c8840681ab 0x25cc0a580d515a2) (w 0xef43b6895b11d2 0x1d4440788c70006 0x3b4577834317ba 0x2d7435382371b06)))))) (q (q (q (q (q (w 0x3d40e38c591192 0x25bc5d588d1104a 0x19e3a1895300ce 0x25540018ca312e5) (w 0x84420d400380ce 0xe00181d880cf 0x1e406581350cd5 0x84427c40cb8d7a)) (q (w 0x3b619b825081ab 0x3d6207ac39b1661 0x4d674a86090a06 0x25c20a5c32304f5) (w 0xc4b280bd0e82 0xea41d389768007 0x8dc2ad40bd88ca 0xe844dd41c78726))) (q (q (w 0x28320ecc39312f6 0x9464a58a8d1d4a 0x5aa182c20b0005 0x173c15583239996) (w 0xca41178086874b 0x167407f8d80810f 0x16ac0f58026874f 0x3bbc47d83a70fca)) (q (w 0x2a64371884d0bba 0x198433187a70da6 0xd6c3988347121e 0x292c49282371baa) (w 0x33bc4ea80f10d5a 0x181407f8a96804f 0x1e6c0d643478806 0x11943c881e4835b)))) (q (q (q (w 0x1ab402e811883cb 0x8c3b68eeb1556 0x3c40288abb1192 0x1ae21d3ccef13aa) (w 0x173439c876502ba 0x3d343c48399077b 0x297c56583a7155a 0x3c4028898b1042)) (q (w 0x7945148cef13aa 0x1ce41a38aa0874f 0x1cec5c28a830d12 0x2ab47a686e90f12) (w 0x28a41cb8cef13aa 0x297c5888a8e877f 0x4642c285a10b16 0x2aac1ff8aa10c8a))) (q (q (w 0x1cfc67789d50e6e 0xff439b8d7687fb 0x33bc4ea822f077e 0x79451483a7129a) (w 0x57477b8aa0874f 0x3d345c286b90e72 0x2a3c1a287670a8a 0x173c2068b11141e)) (q (w 0x28a41cb802303da 0x5765568cef13aa 0x157c07085ed0225 0x21cc2a285890f1a) (w 0x22941be889b151e 0x2a843658d2f092a 0x3d342908b850e72 0x57452f8a29072e))))) (q (q (q (q (w 0x33bc4ea822f052a 0x28a41d380030416 0x2ef4550411383ca 0x2aac39f86d314be) (w 0x1cdc7ed877703da 0x33bc4ea8023084a 0x8bc08983970006 0x7945148cef13aa)) (q (w 0x1845414113874e 0x1861d380030226 0x44e3a0873b1e99 0x2b2c6a083bd14bd) (w 0x3d342b188210f5e 0x27541178aad1f36 0x34120aec32919de 0x3f6c23d848103fa))) (q (q (w 0x28a4105815d084a 0xc0898a8301f2 0x1844a681e5074e 0x2a820aeccef13aa) (w 0x1cc446486d313c6 0x285c02e87770e7e 0x3d3435684251fb6 0x2a0c0ae83991556)) (q (w 0x8c030894d0226 0x28a467789d5045e 0x1861d3800303ca 0x1840aecee91aed) (w 0x2a3c2a28efc80c3 0x33bc4ea858509ea 0x8dc3708a9683cb 0x1d9439c86891542)))) (q (q (q (w 0x7b667789d50152 0x110406681d51745 0x7b40f28a0f15ca 0x1cec54180ff0c0a) (w 0x12cc27283990006 0x275439b8aad0152 0x7960ae806119de 0x2b1c5ae8dd1004d)) (q (w 0x234446488250f6a 0x1d043ae8aa11506 0x3c47a686ad0e7e 0x19c0668003129a) (w 0x5740308023005a 0x79455587911452 0x285a013ccef13aa 0x2a8454182370d4e))) (q (q (w 0x2ec39f8741129a 0x3d2c67789d50046 0x1e445148061068a 0x33bc4ea81e51556) (w 0x16642538f4c819b 0x283c0338027129a 0x2aac3c88a29019a 0x27cc030815d03ca)) (q (w 0x2a0c2a58a5e804f 0x164c39d8c5b1542 0x144a68f4d0e72 0x27cc67789d5072a) (w 0x12cc5568027132a 0x1cdc0004061955a 0x74c51480678f22 0x9c4ca89f300c2)))))))) (q (q (q (q (q (q (q (w 0x9c03389f280c3 0x1ce4276868480cf 0xbfc0308a0f068a 0x185400180f1182a) (w 0x144a68cef13aa 0x9c4ca80671452 0xd452f40cd93e6 0x8c02e86ab0d26)) (q (w 0x253467789d5072a 0x27cc0138995000a 0x2d9c55d88c90232 0xc4a680cd1556) (w 0x19c5148615000a 0x26544f98cef13aa 0x19e0308a0f004e 0x168c27282150005))) (q (q (w 0x12544a6854101f2 0x297c5dd80050d16 0x316c2598aa11506 0x439c839d0e76) (w 0x19c55680a90f06 0x292c4928061141e 0x26544f98cef13aa 0x1aec3b24027804e)) (q (w 0x5ac0398ca480c3 0xa033cd6702e2 0x35dc01340cd8af2 0x1e2401341d38e6e) (w 0xa013c1d3155a 0xa0e7c3ff039e 0x2ae419b8d8d19fe 0x33bc4ea81d1141e)))) (q (q (q (w 0x16fc06541d3804e 0x1e444f08a288197 0x58c00141e58a46 0x1e3c30981e483db) (w 0x47c5a0892683cb 0x297c2c58dc5151e 0x2b6c46484550eba 0xea40e9881b1576)) (q (w 0x27540118a290422 0x1a7c3c7802719de 0x794541873f1542 0x12a460041d38f22) (w 0x74e0e98f4a83cb 0x2ab20e7c3f3039d 0x2ab20fec7830e82 0x84430c87831df6))) (q (q (w 0x2c0c2e787911452 0x2aec464825314be 0x8bc013834306ae 0x33bc4ea81d3132a) (w 0x332210ac1fd1506 0x162c547890504de 0x297c41087af17f6 0xd5c55d88c904a6)) (q (w 0x265411780270686 0x2a0c67789d503a6 0x74c637426f83fa 0x9bc10a8aa0874f) (w 0x2dd43434215874e 0x9942c58a8f0982 0x1ebc4648cc90eba 0xf741d388211576))))) (q (q (q (q (w 0x297c70183e7141e 0x2a0c10a86e5177a 0x8bc013802303fa 0x33bc4ea81d3132a) (w 0x14746098eee84df 0x9c1378c5901c2 0x1e0c55681d3132a 0xc1f98a290406)) (q (w 0x8541f38a0f07fe 0x2a8210accef13aa 0x2ab410a826f8e7e 0x4e451442158f06) (w 0x2ef452f87911aee 0x2a843bb82370da6 0x8c19f873f0fde 0x265467789d50eb6))) (q (q (w 0x2ab40fe8a8303a6 0x18621d3c2150f06 0xc9c47d43bd8bf6 0xbfc10883bd1dde) (w 0x16142ce87911452 0x74c4ca802718be 0x3fc10a8783155a 0x33bc4ea83a70006)) (q (w 0x31da0e9c1fd1506 0x74c55041fd8f06 0x16dc6a741d383fa 0x1d6c1378f4c83fb) (w 0x46608c8f4a842b 0x2a3c08f830b1a8d 0x1a7462988c50f9a 0xb45d08a0f0862)))) (q (q (q (w 0x8fc116878f0006 0x227c56d8f4b05fe 0x317c4ca8337118e 0x297c11d806b1452) (w 0xae4688865b025e 0x249452588d1104a 0x1744648ac716ba 0x46450b80f90b4a)) (q (w 0x253410a869f0046 0x2754013834303a6 0x1af4531402d99de 0x12ec21880af16e2) (w 0xb6c1a68ba90e1e 0x2b1c0978a5f005a 0xbfc4ca8adb104a 0x2344464823b047e))) (q (q (w 0x285c5148c5f118e 0x1ac07c85a500ba 0x195c34f8f4b0232 0x74c4a6878f042a) (w 0x8c52589250eb6 0x2754013834306d2 0x2a4775402d99de 0x33bc4ea80271592)) (q (w 0x33ca057c02d1556 0x1b844344119805a 0x74e67789d50152 0x3e40e981191559) (w 0x164a0e9ccef13aa 0x8ec50789950756 0x18141a38aeb046e 0x1cdc55680a90dc2)))))) (q (q (q (q (q (w 0x237443981d30b3e 0x2aac05788231582 0x33bc4ea80f9005a 0x2aaa057c06b1452) (w 0x31e20e9c02d0e72 0x2be0168aab015e 0x17b410ac5cd0c31 0x8dc6b88a9714be)) (q (w 0x26540e98aa10dc2 0x82c0168aab01f2 0x2bc001806b1452 0x2084565882310e6) (w 0x33bc4ea80a91b5a 0x125400840af804e 0x297c37085a30417 0xeac39c8c5b1542))) (q (q (w 0x9c0548dad015e 0x28a467789d501f2 0x3bac035802d1556 0x2aac774802d1556) (w 0x234c35c40af805a 0x297c01383431eea 0x1b8467789d50152 0x2e12137c02d1556)) (q (w 0xb455584b3075a 0x2bc4a6815d04de 0x31e40168aab1dd6 0xa137c02d1556) (w 0xc2e37582b98596 0x227419b88250902 0x2e4c35d8d7b08c6 0x275405480270686)))) (q (q (q (w 0x2aac51483ad19de 0x2bba1a6c495005a 0x1b841a689950a0e 0x2e1439c8aa1092a) (w 0x1e2c51483ad0422 0x9c67789d50152 0x25340168aab02ba 0x2aac775826f015e)) (q (w 0x1cec5414027805a 0x9e0168aab004e 0xb4555838b1329 0x297c5cf80a9804e) (w 0x2aac0e98aa10d42 0x38a057c027005a 0x2ac43c48a290b9a 0x2a843508a5f015e))) (q (q (w 0x2ab4054811303a6 0x2aac01386890232 0x43c0014027805a 0x2a639b82e8805b) (w 0x2be19b82ff0901 0x38e03980db1de5 0x3841ee832302e1 0xa087cc5915de)) (q (w 0xeb40774113840a 0x46627b881281df 0x248a0aec0db1bf9 0x8c5fe41d381fe) (w 0x1cbc4398eda840b 0x12541ae8b6f1046 0xba6279802684df 0x153213ec27d19bd))))) (q (q (q (q (w 0x1dc4162817902ea 0x20dc46e83c5078e 0x93c25841758ece 0xd360118da88647) (w 0xe2e4c98e931319 0x93e26e824f0209 0x27645108dc71429 0xef63bd8026874f)) (q (w 0x264a1dfc77d004d 0xf221fec9d31c66 0x7144e843c9832a 0x15140068c80838b) (w 0x398a006c0f90b1a 0x271a203c5fb0b72 0x1254723441b967a 0x2922220c64d0d1e))) (q (q (w 0xcc464684070836 0xcc63b685ed0bf6 0x327c65a8a17039d 0x73e11d874f0b32) (w 0x101e46185a10c4d 0xf1471d82c50351 0x106e07985e68353 0x112632786dd0cc1)) (q (w 0x2fc2254c21119b9 0x162c5fd44b18b76 0x27944f38a711c6a 0x168445c44b39372) (w 0x27944ef897914e2 0x2bcc16d44e59372 0x359c2dd843489db 0x8ae11e822a886b)))) (q (q (q (w 0x16845638b5d04f9 0xb1c1648a9084fb 0x3f4075819d05c6 0x21cc5a78d190abe) (w 0x199c44e889b1032 0x3f62a284950b42 0x67607980f11391 0x270a171c5a51645)) (q (w 0x2fe2279c9cf1e3a 0x13de27983ff1986 0x13dc4e48051130d 0x23244128ac716ba) (w 0x1d640ce875d11a2 0x1804376877089ef 0xb440bc811889f3 0x11ea08cc3c5078e))) (q (q (w 0xd1a0bcc3a30812 0x1ce449f89450d46 0xeac61b42d19256 0x140e35685e88813) (w 0x141e34f8745153d 0x2a3228ec529144d 0x166417187830e82 0x15362d582b10a83)) (q (w 0x154648a8c050c31 0x15442e885c50c4d 0x15343ac8d6b098a 0x16b42d585850a82) (w 0x1e1c50a44c5804e 0x1d0452e44c5898a 0x9a262c759098a 0x10046604541963e))))))) (q (q (q (q (q (q (w 0x154638480268a9b 0xa2aac3c90005 0xfbc505455b8c2e 0x15c616781c48ac7) (w 0x16346a2829d104d 0xd0c1e680f90252 0xc16581b4853b 0x15d61cb82aa8597)) (q (w 0xa222bcc6a31289 0x83c0b842898d46 0x6ec001420f80ea 0x83e2e7820e8377) (w 0x9a22bc457004d 0x13fc21740d581aa 0x79c3b687891e9a 0x10be3a18aa91eae))) (q (q (w 0x56e21783a302b5 0xb82217c7c30111 0xd3c6d1821b0532 0x86e1198651058e) (w 0x2a7a14cc7371539 0xac454344ff8f12 0xf8a158ca570b16 0xac451043e38b72)) (q (w 0x23243c8875d08aa 0x273c3a886eb1576 0xe2419f80688563 0x16142dd8503076e) (w 0x1de418e82570c32 0xda414a875b0efa 0xc1f189cf0686 0x1a63568a7b0562)))) (q (q (q (w 0x2ccc64384171441 0x92c21b8791082a 0x1ddc1ac832701c2 0x140c468833f104a) (w 0x1a4543858b0eba 0x1ab43a882b10006 0x29ec1f189cf0686 0x20941854069804e)) (q (w 0x1d745fd88d1045e 0xac61ee83430ea2 0x9a185ccf9004d 0x1e44510438996aa) (w 0x3c402843e38712 0x9ce139802680a3 0x8c3b383451b2d 0x1e440f88a7e882f))) (q (q (w 0x140e3bc802683e3 0x163e08f80e1122d 0xa0efc1df0701 0x328c01342bf857e) (w 0x308423980268703 0x634046824e88e7 0x31c447b408d87a2 0x348a022c045008e)) (q (w 0x2ce474f893903f6 0x15ac26480790ca6 0x3cc0f581a2808f 0x7ee5858026831b) (w 0xe3c24381d5070d 0x68c042817683ab 0x3a4548419f833e 0x1cec7a340e981f6))))) (q (q (q (q (w 0xf221c3c3f70a52 0xfdc1fa80030f2a 0x77e0ef8026871f 0xf460c183c98156) (w 0xf741c784150956 0xe1c1f9816304b6 0x11941bf83f50006 0xc239825b87ee)) (q (w 0xfcc1ee83d107ea 0xf7c72e83f50006 0xbe46328460870f 0x1de43be816502b2) (w 0x136c3c980270c32 0x2d8c20a810b0206 0x29c1ee84651416 0x122a0acc201014a))) (q (q (w 0x58c1ee87370f22 0xe1c0ac84fb0402 0xf7c1fa800304b6 0x29220b1c35107e6) (w 0x149431487930e6e 0x8040478c9302c6 0xc12d838702b2 0xd441f983df07ea)) (q (w 0x1ac2254159804e 0x96c0ac874103e2 0x17142e88db482b3 0x96e39d8aa882c7) (w 0xa169c79105a5 0xb4c5a2425784ae 0xcc6309833085f3 0xe1e4de81cf1439)))) (q (q (q (w 0x28545e58d070005 0x8ec08e8bbd0b16 0x26f450e83871436 0x7c450d438f9a66) (w 0xf46061851283e3 0x56a1efc5ad0989 0xbfc146415b8e7a 0xfce2d18a3a851b)) (q (w 0x225201ac3950069 0xd3c32343f581fe 0xfde2c48c62869f 0xc0220ac4031d41) (w 0x120c43043019c96 0x21e1ff80868897 0x732033c39b00cd 0x1d5c14e41cd8eae))) (q (q (w 0x6362fe818c853b 0x3e2a222c3450889 0x1401942218442 0x2862c680a08067) (w 0x28a239c58d1d7d 0x100426c40a38ea2 0x12ae1f58aea8917 0xf020aac02302a9)) (q (w 0x1d5c1b543c18046 0x45e2cc811686d7 0x262262c5a1157d 0x1d4c166409980d6) (w 0xee03a803a859b 0x129a009c0131f15 0x1ac2a440758b32 0x1366347851e894f)))))) (q (q (q (q (q (w 0x712114c5890451 0x1ac3fb44db89e6 0x13ee3ab866889e7 0x7ca289c06b15b1) (w 0x366412141f39ade 0x147e3978a788487 0xdea05bc237016d 0x16340a1437b88d2)) (q (w 0xf863ab83e08287 0x5d2014cd670051 0xfb40d4417587de 0x4be011812e8353) (w 0x9a226c44d004d 0x117c0134447888e 0x117622e802688bf 0x9a227c44f004d))) (q (q (w 0x116c013445188a2 0x9e22c802688b7 0xa0d5c1ab0005 0x6240014187830e) (w 0x60e0c180028313 0xa0c2c1850005 0x18a4001418b8316 0x25e04b800288b3)) (q (w 0xa086c10d0005 0x40c00141098212 0x107620e80028207 0xa212c4250005) (w 0x1064001440d881a 0x80e10180028833 0xa100c2010005 0x6bc0014207840e)))) (q (q (q (w 0x42e0858002835f 0xa049c0930005 0x7dc001408f811e 0x1496306800283ef) (w 0xa294c5c30005 0x7e400142098412 0xcfe19f800283f3 0xa0dac1b50005)) (q (w 0x6dc00141b38366 0xe0d88002836f 0x26a0c7c195031d 0x654179409b832a) (w 0x6c61048258832b 0x2aa12cc3d10375 0x7e630c891503f2 0x2aa179c45f077d))) (q (q (w 0x287218ac31508ba 0x3a3c25b84c11ece 0x241c1df45498982 0x14942f545938a06) (w 0x16a62a08c528b4f 0x2ac104853d01a1 0x22b403880930646 0x61c0c584dd0322)) (q (w 0x6da038c2bf0306 0x108c04b85290362 0xafc03883d90b4e 0x24d42a481be80e3) (w 0x21dc1c18a1d173e 0x2fdc231881b15b6 0x1b14011823b08a6 0x1ce45108737144e))))) (q (q (q (q (w 0x25e39e89bd0686 0x334c281868b0815 0x2d2450e87290706 0x2b6c44f88dd001a) (w 0x2e7c40d8ac1126a 0x3fc73880410c0a 0x1b8439e89bd0046 0x1ce45108737144e)) (q (w 0x2b6c2c983828083 0x36b4289881b143a 0x23fc5cf893501f2 0x104038837f13ea) (w 0x1cdc39e89bd012e 0x4e22980128083 0x1044ec839d18b5 0x39843b240419886))) (q (q (w 0x25e1ce807189ea 0x25a0c3c737144d 0x1c4c55740979886 0x3e404b8a1d0986) (w 0x10450a873d137a 0x1b6204bc7391442 0x1b8455783f718ae 0x15ac2618187073a)) (q (w 0x276404b8935015a 0x285439c8a21052a 0x14cc2cb40978082 0x1104095812d04ea) (w 0x136425c83f70db2 0x148403081918b12 0x1cdc51387890dc2 0x23fc50e8111126a)))) (q (q (q (w 0x288439e89bd1422 0x25c0208a150e72 0x1e2427a876480c3 0x18435d8737144e) (w 0x99448540618b26 0x12fc42786830f36 0x6fe25b8c3d0d76 0x226c439876f0acd)) (q (w 0x7ca104c5a301f2 0x70e52088c50386 0x15f40dc8b170361 0x21c43eb84d10a5e) (w 0x8c1048d11037e 0x15843c4811106d2 0x36b41ee834317ba 0x1b840088b7f045a))) (q (q (w 0x6c607c84950b46 0xdfc0d883411051 0x289c37080111b5a 0x44450e87370ec6) (w 0x2ce449a80f90b46 0x1254350809700c2 0x1ce45108041142a 0x26f43ad8a1111fe)) (q (w 0x329c1af40118e7a 0x18644e88250083 0x8dc3b680f91c92 0xec44be86a3137a) (w 0x25e0a3873d0022 0x8dc3b680f900c1 0x441d8897d137a 0x3dea030c1470e7a))))))))) (q (q (q (q (q (q (q (q (w 0x13bc341835b00a6 0x3da435c84c10e62 0x8dc35180611ab6 0x28543c485cd01f2) (w 0x444de897d1c96 0x18604b848f0e7a 0x3da4533812513fd 0x21cc5658d1d1ab6)) (q (w 0x206c411882110ee 0x3e411b86a30046 0x104092c58d1c96 0x127424d8061143a) (w 0x284447f83b1012e 0x1db407c8147046e 0x444be873d137a 0xd0c6af89f48083))) (q (q (w 0x18639e89bd068a 0x2b2c6ad86b90ec9 0x104030835b1042 0x3e411b87890b9a) (w 0x444be8e4b142a 0x1060c3873d137a 0x10602086e1030d 0x88429485251431)) (q (w 0x30e444e882506ae 0x8dc1a38113142a 0xd0c3518a270dc2 0xc26089a080c3) (w 0x42c049828f02d2 0x114c009800900de 0x4439e89bd07ba 0xe35c81130a42)))) (q (q (q (w 0xc57781070f59 0x14841cf89d900c2 0x26f411b83470226 0x1cdc51386e10e7a) (w 0x24d4008897d0d46 0x1844ec40038082 0x14c41c4013937a 0x3842f681710c1e)) (q (w 0x15142c48da70abe 0x21cc009837d143a 0x125461c889b10b6 0xc3b286b9142a) (w 0x8dc1a381130a42 0x289c370873d137a 0x444be86a30e6e 0x35ca001c041126a))) (q (q (w 0x276478083a7043a 0x1b2c3b2839f1cb6 0x148411b865711fe 0x20943708041126a) (w 0x26f40018be5113a 0x289c008897d0e7a 0x2f7405b40138e6e 0x26f447f89d90686)) (q (w 0x1bc085817080c3 0x22b422e828680df 0x138c09981371cae 0x5c40b584c709ce) (w 0xa441ed409394ea 0x115c18983850356 0x24c0708c9713ea 0x1841cf876500de))))) (q (q (q (q (w 0x209440780130992 0x2f94449889d15b6 0x1b841a381130006 0x8dc3518737144e) (w 0x444be873d137a 0x310c02089350a42 0xc39c8a208007 0x17c6ed8c248007)) (q (w 0x1dc2a140118b46 0x15a2009c4ef09d2 0x692020c02d019a 0x2f5c7244061846e) (w 0x1cec0f84077846e 0x1d040f840038006 0x25e00184b48127 0x2eb20c3c0031549))) (q (q (w 0x23c0db41a5823e 0x17ac266808c8357 0x17ec3bb82df0b26 0x23622d80270156) (w 0x17ec04683cf0bd5 0x1a7c28b8a20811b 0x1a7c1c741b18eba 0x28842dd808f0186)) (q (w 0x1cfc0b481bb0da6 0xf7407080ff0eee 0x26f41a1835716fe 0xbc406c41b783e2) (w 0x26f40468a210476 0x1cfc046c743088e 0x2094462811f036e 0x6c446388d115b6)))) (q (q (q (w 0x27643a884311966 0x1d0c22389bd08ae 0x116c01380ab00e6 0x92450e40279a7e) (w 0x1d4450b811703e2 0x3661a18003144a 0x23406c80271269 0x1a7c22b89d90862)) (q (w 0x111c5108003144a 0x111c0018a250fbe 0x3662128776804f 0x6c621284590eed) (w 0x6de1d482030901 0x6fe212855b0eed 0x3fc61983ff172d 0xf9c0e242098476))) (q (q (w 0x158c554421d9416 0x9262be84c28443 0x51213ac4db065d 0x5160b881670b76) (w 0x59e228844f0155 0xa1e182841d0901 0x1462147c07302cd 0x28c52e4291892a)) (q (w 0x28e5548993153e 0x3cc4648ac70989 0x2aa454f8a5d0eba 0xd2c08b43139296) (w 0xcbc24a8e108647 0xd0639187250046 0x20941abc8971a29 0xd5a1bec8e311ba)))))) (q (q (q (q (q (w 0x149c4f843579582 0xdfe1a28343141a 0x211c18387ff04f1 0x20c42508b7f06ee) (w 0xf0443f808b104a 0x1514094836b195e 0x2d3c473808b81f2 0x151407c80a1110a)) (q (w 0x27c419c85990e9e 0xb4c513803506fe 0x24844a5874713a6 0xeec54686ad1326) (w 0x2a7c34486ab14ba 0x22f213cc6930d3e 0x91e15e8e3f048e 0x20a40858abb1e6d))) (q (q (w 0x99413f8c71117a 0x36c070811f048e 0x3b410882ab1b8a 0x12344f885cf0752) (w 0x79406540db80f2 0x3b606d8f508197 0x1a4c3c7868913a6 0x1a7c54f86ad1326)) (q (w 0x2a7c3a386ab14ba 0x1a7c6de41e58d3e 0x30644428508848f 0x19454087b90a8a) (w 0x53c00f80b50e8a 0xd0c54f882716fe 0x1f8c4148ac71576 0x2d60948c71105e)))) (q (q (q (w 0x252c07c85071501 0x9fe12389d303ca 0x2d63a885990169 0x9fc05a856f1519) (w 0xa144f8824713a6 0x7944a5827904ca 0x1aac4c98a5d0f1e 0x2d634f86930d5a)) (q (w 0x2b6c638874713a5 0x47c0f2c05d118e 0x9943a288ed1502 0x27c4065894b0ea2) (w 0x2a7c05a842d050a 0x252c3a881e48197 0x2a043c7844283cb 0x2d44a5812903ca))) (q (q (w 0x93414289f104ca 0x80c1d4816e848f 0x2a043c98883144e 0x31c408f80ed13a6) (w 0x162c3ae88c715b6 0x1e43a38a8113a6 0x99436180b50e8a 0x91c14289f10ea2)) (q (w 0x4a40f2833881db 0x32c54680ed1296 0x2d4132828513e2 0x32e54f899314ba) (w 0x231c43b88e7195d 0xd44f881290eba 0x16643a28a810a3a 0x2a343a780b51296))))) (q (q (q (q (w 0x264c52e86c30776 0x12dc6ef8168806b 0x2b240898b7b01c2 0x36c51381591c82) (w 0x21dc412878f0b9e 0x162c3ae88c711a2 0x1c1c54089f113a6 0xd43a28079091a)) (q (w 0x32c1dd8a8d0e9e 0x297454f86c3016a 0x113423f40359326 0x36e2a883bc8197) (w 0xef423f85510675 0x25fc5c789dc81db 0x1a8452d416980be 0x5020f2cf49153a))) (q (q (w 0x11341de4141837a 0x91e04780aa837b 0x116c15f818307a9 0x9362dd81b88307) (w 0x2a7a13cc45d0709 0x9fe3c8878b0532 0x388a14cc33d02cd 0x1e0c54e42ab8426)) (q (w 0x2ea2183c73d057b 0xcce23c847b0666 0x120419cc2d502cd 0x81c2108b9486d7) (w 0x7521c1c4d503ee 0x7ec4f541d5889a 0x2ac103847c871f 0x10740ef81830842)))) (q (q (q (w 0xe9610883a4873b 0x7a2017c0c7005d 0x1d720f4c30706a2 0x186429e85851e92) (w 0xefc23681670c3a 0x8c67f8abb1192 0x103c3888a07071e 0x17ec3a0877714f6)) (q (w 0x6fc3b681e9139e 0x6fe3b687110f1e 0x25140a18611150d 0x3d2435585370faa) (w 0x295a183c1e9139e 0x16142d082110612 0xc1c154875d128a 0x1bac0348abb1192))) (q (q (w 0x7a44e7854f0046 0x281c1c782a98b72 0x6c447d83dd081e 0x10dc3b687110f1e) (w 0x3620d8c4a5037e 0x2846f940d98772 0xc1e1c48a0a837f 0x10840dd81650901)) (q (w 0x18740c285cf07a2 0x281c1f485eb0c32 0x10dc2fd821107c6 0x273c1ee81b1064e) (w 0xefa184c1e91782 0x1e3c18443a782ce 0x542184cbc1128a 0x1ed41a184fb00be))))))) (q (q (q (q (q (q (w 0xc241c780f911a2 0x2464543858b0eba 0x7a44e78023147a 0x29ec4c68bc10d5a) (w 0x17ec15641518e82 0x10dc4a2878f055b 0x1202184c1b1064e 0xb6c58a83050842)) (q (w 0x273c2fd83e30666 0x6c4193843703d2 0x1d6c1b483b70f1e 0x1744688825028e) (w 0x1d0453d81510612 0x26345e086ad07ba 0xe3c0f489cf0046 0x5441f38b5682a3))) (q (q (w 0x1a20a8c1e9139e 0x2ec4f58bc10f1e 0x7a43a08151131a 0x2094564838e8613) (w 0x2f04356805d11a2 0x29ec18489450496 0x7a44e780230e82 0x1a2184c151131a)) (q (w 0x1292034c1e90e82 0x273c71080690b3a 0xc24661815103d2 0x2f0435681e9139e) (w 0x6fa034c38f131a 0xb74127415181f2 0x6ec08d80098012 0x84c1f48189011e)))) (q (q (q (w 0x111c0b3844f140e 0x273c1df85eb162a 0x29bc1e3411b83d2 0x20cc43981270f52) (w 0x245c50380b1027a 0x59c0b9881b1046 0x17ac5648431088e 0x92c2d2811b077e)) (q (w 0x10dc3a085fb14f6 0x6c451e8919064e 0xd0c5e08273128a 0x273c0348c1513d6) (w 0x9c1df411b83d2 0xc141dc802788ca 0x1a41f383ff140e 0x46e08d81e9139e))) (q (q (w 0xc2c01385511751 0x2a1c0a184a6804f 0x1dcc0138a0703fa 0x11543448f49108a) (w 0x2aec56d88c900ba 0x1d0453d8dad1036 0x251414a80231232 0x1a41398c1513d6)) (q (w 0x6c40f489cf1782 0xaa421b40278236 0xbfc16f842507ba 0x9c2078a070362) (w 0x1e3c252838f1782 0x2c5c5d640279782 0x1e445e0405d8bd6 0xaba013c0271442))))) (q (q (q (q (w 0x29a2034c3b90226 0xe24510411b8ed6 0x9242c0413d84fe 0x2b6c27a8ce911da) (w 0x384c40d8a87023e 0x25144c68dab094e 0x108424083ad0756 0x273c1f5891908a2)) (q (w 0x27ac0138a9f03d2 0x10c415c83050872 0x18620a1c3bf14f6 0x6fe25181b1819a) (w 0x50e50383050286 0x50c124c27f1441 0x2a7a09eca9d027a 0x4f40a1c0270f06))) (q (q (w 0x120419c847a827b 0x93e15c8203075a 0x9c54f87890279 0xaa601384fe827b) (w 0xb7615c83990705 0x330c2a683291ad9 0x273c0138a9f131a 0x59c01c42df83d2)) (q (w 0x103416f8621056a 0x5ac34480531996 0x7a42908b8502e2 0xeb4101813d004e) (w 0x9c54f87891442 0x27ac0138a9f057a 0x332455182e082d7 0x2634661825d0652)))) (q (q (q (w 0x1ba40f489cf0802 0x18620b8c027153e 0x1a240b88273035e 0x4f41d68521170a) (w 0x42c08188870406 0x205c3d782bd1442 0x10040708ac91042 0x273c0138a9f027a)) (q (w 0x27ac0b582a903d2 0x10341e9416b84fe 0x41c2554171888e 0xb0c2e68171140e) (w 0xca44e282e114ae 0x2884182898d1986 0x208440b824b05a6 0x10041a18a7b1a62))) (q (q (w 0x1ba44a281e9139e 0x9760138a9f027a 0xc14223840d08f5 0x2a1c27a861884e7) (w 0x17b41398a07094e 0x316c52b85a3001e 0x2464374825d0756 0x92c1698a21060a)) (q (w 0x2b0446e882310e6 0x10041a18a7b1a62 0x273c0138a9f027a 0x2a7c15e894503d2) (w 0x1cec15e413d804e 0x2a72125c027153e 0x92c09e41438286 0x4f64f5816b0552)))))) (q (q (q (q (q (w 0x9220b5c5210c31 0x4f609e824b83f6 0x1b2c30781af0ae9 0x2ac33c80cf018e) (w 0x137c23d83850622 0x80c065844d037a 0x334a12ec5210eca 0x2e1436585030cee)) (q (w 0x1c7415142b5875a 0x39c6d9800f14e6 0x17c2d1801107e6 0x164454382b5128a) (w 0x263451e8a571d86 0x1f8c07f86050492 0x20843d7882310e6 0x100c3758ac111ba))) (q (q (w 0x27ac09e8027153e 0xe9a007c1e9139e 0x3c2e680118c36 0xaf439d8a7b0492) (w 0x3e1258027153e 0x32bc11a811f0445 0x2e1443b86bb0972 0x25144358b330a42)) (q (w 0x2a1c0a885910b12 0x181407f8a5700e2 0x1cec1d58a7b18b6 0x8c48c827f1442) (w 0x7a44e78027153e 0x27ac0a1800f027a 0xeac62d400f8496 0x3e154800e804f)))) (q (q (q (w 0x39e29081130361 0x15ea09ec78b0005 0x3d5a0a1c00f1d86 0x6ea09ec783027a) (w 0x6c60c181df048e 0x2972001c0031449 0x6ea0f4ca5b0e6e 0x384055808f0aaa)) (q (w 0xd7c15f81df0306 0x22741a288251416 0x8dc24a8c3900ee 0x5ac55442478d46) (w 0x91c36985550eee 0x56c0e2815903d2 0x155430c416b8226 0xcfc5548521048f))) (q (q (w 0x5ae007811302d6 0x44c0b585cf048d 0x7c40738f4282d7 0x39e09e800302d6) (w 0x264c0b5c7371321 0x39e09e80e70493 0xf3c5548c2b13e1 0x9940dd81b30832)) (q (w 0x2f9c34c80e11416 0x2094407830f06be 0x7a2125c1590466 0x204125889d0c6e) (w 0x1b941ab881505ca 0x15540ac83250466 0x14c2f7424b8226 0xd7c15289f101c2))))) (q (q (q (q (w 0x564412880f061e 0x186213fc3250466 0x92c2e785550226 0x3a125c00f076a) (w 0x1b9424442a38d46 0x1d041198aa904fe 0x7c42918041091e 0x39c08982a30496)) (q (w 0xc09e83b5001e 0x2852073c13d0492 0x8dc30c8bbd0b9e 0x1b4c0f889bd0046) (w 0xcfc3bb87410e86 0x92e0898a270772 0x16841298e4517f5 0x9fe11b86a7092a))) (q (q (w 0x4f407387910495 0x92e0738a7d001e 0x39c09ec13d1ea1 0x2ef40348a148553) (w 0x26f400786e50046 0x8cc3c882bd8e86 0x39c1548093001e 0x39e0738a7d0496)) (q (w 0xc2a7878b0a39 0xaa617c80028497 0xc15483630239 0xb7e3c182a981ce) (w 0x32d450b42f9944e 0x7c401182370613 0x1ddc3a089bd0da6 0xee419f80750e86)))) (q (q (q (w 0x1a9c073893505f2 0x252a17cc00f0552 0x1e4417c4311823a 0xc740fc42f98552) (w 0x140c50a83bf0b6e 0x1b94011838702d2 0xee43a18429137a 0x39c49a82df144e)) (q (w 0x3c15486a705f2 0x5a43c882a882d3 0x25f4169892a82d3 0xefa073c0e702d2) (w 0x5a628186190796 0x1bdc41286d31e05 0x8dc353820511a2 0x28542e78168840b))) (q (q (w 0xc35380ff0f56 0x26f40498261046e 0x812154c097144e 0x47407880930b4a) (w 0x26f404b8a270552 0x2e41eb40938006 0x1ee44558063013e 0x17d40758ee2813f)) (q (w 0x8404f8a670f36 0xa946ee86671b46 0x203c5638b5d10b2 0x2b1446888c9119a) (w 0x1d3c2c5875d177a 0x8637282330d4e 0x28742dd826102d1 0x39c4b08092840b)))))))) (q (q (q (q (q (q (w 0x3fc1764093801e 0x9860e28a8b14b6 0xaa654687371515 0xefc533843102a5) (w 0xd0c0e68db50bba 0x11411b815913e2 0x3cd429b8737065a 0x3fc2b2848f0906)) (q (w 0x2b6c2a2882310e6 0x12140298acb1036 0x1ec41087af065a 0xdb42bb42d3846e) (w 0x213c0a981d7097a 0x299c04c8343039a 0x5640118a4713e2 0x360c19680450a8a))) (q (q (w 0x17d43018737046e 0x206c43b8adb05a6 0x21cc07f8da71596 0x1ebc196829f1046) (w 0x26611b807b1042 0x47c4d08b991189 0xbc40ef8d6702de 0x10cc71c8b8c82a7)) (q (w 0x27bc1d981530726 0x121402980991552 0x2b044218159065a 0x369c40d8adb03d2) (w 0x208c43980ff0552 0x8dc03d88210f5e 0x260c0554153838a 0xe14763848f08ba)))) (q (q (q (w 0x131c02982650cc6 0x1ae4242829f0c9a 0x8dc1cf8765065a 0x154422f80aa82df) (w 0x75e28183bf017e 0x193426386c90825 0xcb4242805303ae 0x369c0a981e902de)) (q (w 0x20843d78acb0552 0x208c43980ff0546 0x714007823700f6 0x1e920a9c09301ce) (w 0x9ac03b8d3b163a 0x5be3728343039a 0x2b6c0ac806b13be 0x3fc6d388171036))) (q (q (w 0x10c14f882310e6 0x20843d78325090a 0x27ba0ebc23700f6 0x1ac0eb809902de) (w 0x205c40d8adb02b2 0x208c43980ff1b4e 0xc942428043053e 0x8dc03d88210f5e)) (q (w 0x2663de80628087 0xc0c13d849d100a 0x1d7c69d8da31c92 0x10c1b48ed10dca) (w 0x54c1928485053e 0x369c40b815900d6 0x20843d78acb0552 0x208c43980ff0546))))) (q (q (q (q (w 0x714007823700f6 0x982021c09301ce 0x10c2c285210b9e 0x39c00781c502b2) (w 0x8dc03d40438126 0x1e2c3c8804280f7 0x5a2021c09303e2 0x198c39785650bda)) (q (w 0x21cc07f85bb092a 0x208456582371046 0x17ec313407b80f6 0x1ec52e81690b72) (w 0x2aa03dc1c50b76 0x140c1df831d0962 0x3c151807b017e 0x1e2c3c8809301ce))) (q (q (w 0x10e0f880930086 0x349203dc78b0125 0x12542a2878d0b12 0x1c7c6b38c2282a7) (w 0x140c1df8701063a 0xb940a98a8b0b76 0x225c40c88731162 0x8cc3a5889d1136)) (q (w 0xfc6ab41538dca 0x173c2a88d670156 0x75e01f816882df 0x54c0efca5b0b9e) (w 0x2aa419283f90546 0x7c404980e702b6 0x1ec021873d001e 0x92a021c0930f22)))) (q (q (q (w 0x1ac188811d0f0e 0x10e04981f10086 0x1ec073c74104b5 0x1e4404940438086) (w 0x1e2c1f240438086 0x264203dc04312fa 0x10e021807b14fa 0xc3a787510159)) (q (w 0x24e140827880f7 0x11840dd828501e9 0x76c2a885cf07a2 0xefc30c861d0316) (w 0x32f42f585930a06 0xcfc1dc81130eee 0xe4c04683be81eb 0x23444128b7f19fe))) (q (q (w 0x162c59e875d0bda 0xc00780430d3e 0x1d0c4de80ff0046 0x814046c097144e) (w 0x25c513804301ea 0xc5405380288227 0x2e4473740298736 0x28542e780790052)) (q (w 0x162c131875d092a 0x44c4ec80ad0a8a 0x1a7c14a80f501fe 0x8c001800f0086) (w 0x25c5138743137a 0xaec0a484608053 0x154438084dd0156 0xefc0c581db0d7a)))))) (q (q (q (w 0x164c50a82250a06 0x32f40aa8f2b0bd6 0xcfc1dc87770da6 0xc2d280230d3e) (w 0x29e3a189bd01f2 0x16dc1df8cbb0af9 0x2340978a1d142a 0xb6c1c085110686)) (q (w 0x227c4128ac7014e 0x231c46888c915b6 0xa449a85a50eba 0x1a7c50888ff03e2) (w 0x8c001800f0086 0x25c5138743137a 0xa604b8a270e82 0x28541df80bf05d1))) (q (q (w 0xaf411d84f0811b 0x29e0148003001e 0x23245638b5d19bd 0x7f450e40ad88aa) (w 0x206c2c586bd15b6 0xffc0e98bcb05de 0x7746e240f58006 0x285407a84f08227)) (q (w 0x1b9434f80a7015a 0x284447f8097144e 0x1ec014800f0006 0x27640f88043052a) (w 0x1eb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136351723749416),(1,12885884992),(2,106115154387097),(4,465521676242143196477459046444),(5,240186664894157129163659837469),(6,309517654213067433175907999769),(7,1867876),(8,118760746262624),(9,574469467749852551992032174177),(10,981896881436475563),(11,37782916756040582982565917),(14,2231320102577810059113947012988934),(16,164713448857961106152589675848238232698886),(17,974901),(18,20771236185315939186819436293623324678),(19,1121506821087240288),(20,1026926274599714860),(21,129659803073003585993244677),(22,117108257234972),(23,900817243528798345),(24,1026932878649893001),(25,529896673720650313291829190789),(26,76166901973243554691612712),(27,116561655931021),(28,5111645122406224552872423432388653),(29,4706083593994918255770733684924561),(30,544996034964021289),(31,1139547059998621792),(32,7969952814325564178460),(33,125357211844704),(34,170436516552711),(35,4706051403019723891920044085411904),(37,11363757329598631878681),(38,84628386437720248095547414),(39,36573732614440633812492313),(40,11363433064927097757721),(43,76171514163677233965932569),(44,8458014897930269614547881758629894),(46,66499000721093322410754150),(48,2535568626940742411780187251712041),(49,9740205143287027277828),(50,9740205152083120300036),(51,65288746551240207293907040),(52,1139521216911769628),(53,5704785945),(54,1121506820482711648),(55,65289410679057909309022236),(56,1121514517064654944),(58,9334597489634476294169),(59,267426484283500700389649825833),(61,864775249081139240),(62,495233748711197223085636001940),(63,900812294652502148),(67,11068393250537116868637),(69,88307401109078868989063345926040271514768525268238361),(70,7084373967155359187008),(71,79724055724060),(72,30528955996465788761612296),(73,101167352111273),(74,3791270979592454923379585587350416290236907524),(75,12885925952),(76,14942186972073120833540),(77,918811848412078109),(79,533623898010600328759268636039325555957764),(80,103064136238452171058913286),(81,41875712469367666014513712629421629485),(83,626466575734359280791633526812),(84,16711123028),(85,11678236816),(86,2454463748535847225786475575746566),(87,9334921797191528087596),(90,138546787590249),(91,3457018417376734261557510067379293882184417284),(93,1139516820878991404),(94,869296443176157224),(95,110511187435616),(98,118211795402848),(101,869295895434625184),(102,121510329843740),(106,869294244153262124),(107,69288544831580892699687180014222254086),(108,1139540461049610268),(109,12752117862),(111,54503702640835042062978554688285376516),(113,534854781291855228594036088977),(114,16979525684),(115,14295203960),(116,2150158270166174214993048353546246),(118,477902285929746992829968465965),(119,1121502422637944876),(122,68916594002312310089842752),(123,7221379649562506678158899602989061),(126,741808666474515009852708887067441803436170799817081200646),(129,84122639949852),(130,6936768498718703976492),(131,118757994004573),(132,99515802738716),(133,84122639835164),(134,99516071190556),(135,51179659316094121523114413339242307625),(136,250090185208498719257721511942),(137,497709628789772484486282551392),(139,36573843357957120254689305),(140,28683330122368432716989370272080975888956438888477),(141,2494998847509509771397143298441222),(142,139098422247448),(144,1022563257273840240219490779155),(146,28226644314546736549827318389698120453508837720068),(151,462835196744735681193451219504519966826502),(152,1396168114978594847),(154,255944744802643971817753734555442347929794781079158812),(156,990902431893364832),(157,100616656592982),(158,16913006713),(159,1121523864993865881),(160,819738705199775775),(161,125357748715625),(162,3732414025609069881270933371551840),(165,88859811120687601754103842),(168,27808503967441504933453830),(172,4362575925),(173,99516070953004),(174,4381530368342878068671140659863688),(175,614075690251206369365896134758),(176,107598382910851808959569965),(177,1135028616427438176),(179,12953575568),(180,120960775823456),(181,139099496185896),(182,136347495350312),(183,5132063720224092190619590787383392),(184,106115422830620),(186,571695147480755868290649956702293539815430),(187,2150123604822501335320604474130436),(188,7121298999197572530329),(190,234970917024642749074449764047382063738605271225860102),(191,1396207697397194774),(193,102815007866908),(194,120407194820636),(195,12885696576),(196,120406926319644),(197,120409073868828),(198,85837312243827926678839308),(199,837756402512576541),(200,22746671107791196704769581860428251678081982832646),(202,9298010295745848385565),(205,841883854731547916005938503693),(206,954862078995406869),(207,25942836127355588952794822908137608699918113996806),(210,118210989703191),(211,124825944788752548711850034),(212,3501383071578177821898116451357111458084290566),(213,66497856775236931906011164),(214,1814552551650929006536694997817559473934467972803221045252),(215,121508719665180),(216,66497856896837420581224476),(217,8117288053044910587932),(218,8117414157133414563868),(219,7121289985950198472732),(220,118761215754336),(221,8117414157133011845148),(222,15973490871),(223,1121513415941816348),(225,1900504000318421089226036657322135592144309756328627273732),(226,12080578612),(227,11364032074464669016093),(228,11363460090922572947476),(229,2535538911241274398373068421914649),(230,11437373174605322534943),(231,5131749243858214186558894144593945),(232,1139516821147558041),(234,106115490046133),(235,9335169512762145439840),(236,58337533818422737926160413),(239,9335169478125314375752),(240,89464347776934416151158801),(242,136354744303721),(243,106115557138476),(244,109959485259848),(246,102815276302364),(247,84628386437713650757304337),(248,14228652116),(249,46524927181690797536570286659917234196),(250,237703832053155936910694285318),(251,106113677910044),(252,990910676955037724),(253,1581239),(255,106113677910112),(256,88520954880028),(257,106113677860892),(259,106113677795356),(260,250093207523047754730945486877),(261,765079589112872284153543467028),(263,7416419864085248745568),(264,106113677860960),(265,106113677795424),(266,1121517266984501344),(268,1121524414749679712),(269,68628616563011850228200275941207121955),(270,837768494790975533),(271,116561185243190),(272,9298276008119836844077),(273,65288783422201560281784416),(276,1032479775422504269218633162758),(277,269901457261869364899290955782),(280,10920940890739064381445),(282,9187379356604029861984),(288,3726625148993790189613),(289,6896281737547621393248951015292948),(290,8117553799512282546328),(291,972865488764534812),(292,92367299215400),(294,968388279832617056),(295,1121502420355350556),(296,767598994579615708725048229943),(297,13872496525718638207017),(298,402911105276613148568900767563098376765444),(299,95668316930076),(300,66498631718650705507155996),(302,41376846236095611629111733611793850396),(303,1026913085091373101),(311,17282012686477014447850929587883376660),(312,11437247068318063779875),(313,869297544768520220),(314,59157542396258736274244873745527635988),(315,255924466289007791127670959016845175773806136389664774),(317,10847144912193109418018),(318,69288463701942478093005484225485578246),(319,36573732668491526392160297),(321,96218610196582),(323,7121271974300937355292),(324,99513856237609),(325,100616522457190),(326,869298640253190172),(327,869299742785609865),(328,20771236175412418614250448017619656710),(329,100067035111527),(331,7221280614359363798183568682098724),(332,106115691323561),(333,2039860),(334,31737512881189049751379993),(337,15301681193),(339,2408730958509805123336892253019947327749169172),(341,7121289990348244918368),(342,9335038907825880506464),(343,990902429678772320),(344,3914973031413465628039095632961577),(346,616563056268838188497451032672),(348,106115556016156),(351,103916398542876),(357,66498041242677669202853916),(358,1022569605905550898165438816306),(359,11363649242107526488089),(360,41376521655635277691466436169861144600),(362,106114751537196),(363,7674714822310257369228),(364,131403519107230),(365,11364221272378262659097),(366,1121502422368616476),(369,963886876610732057),(371,7221379649562506696173298448048133),(373,2548021),(377,1499295),(378,8707655929794820931628),(379,72242025431955880436400172),(381,8707709976288884260908),(382,484579372508107800746192115956751504900102),(383,139101174472748),(384,31133566480215799031472153),(386,106113677393948),(387,12952993850),(388,20106967028006567758370893688484429849),(389,15973490875),(391,11363649248705267540013),(392,83571205996568),(393,2810231493009898824951341878889260941537091613),(395,16040419431),(396,8053858356),(397,257522056795314166893839196185),(399,1139529467276034144),(401,36573843357957120523165721),(403,139104127393836),(407,14227767348),(408,626472621433643289169934221408),(410,130307497500716),(411,106114751733804),(413,797232802831663149),(415,139100904849436),(416,524922546185099921589197799497),(419,309517654655852341339250524189),(420,3247009800328629886995),(422,100067638714487),(423,124825317383255969222696995),(425,125905424130092),(426,138555109081153),(427,127243427479589532511674404),(434,240186663971797407479105822745),(437,7121303503347157041196),(439,138555109081185),(440,9150400301163202388088),(444,13134644785965663854597),(445,3456909541808766084311906569676564648971132978),(446,115154169283443240764612644),(447,76169447840110603485487155),(449,7121289990349183615004),(452,1581243),(453,107603696131628227092611108),(454,4706083584322330994627046051708973),(456,64382421166437909448949856),(457,837725059920863261),(462,7121298999197571579932),(466,60755643725625463200186464),(467,1581200),(474,8322482228),(476,139103052759068),(477,1044953324540182630),(478,1949886),(479,190),(480,26297272838392929216307208),(481,968388282584137824),(484,846779544887230508),(486,57728051781671),(488,14027391117),(495,109959283679257),(496,3813566278777713033836862957217107513436184582),(505,12544200348022356516869),(506,15385147555811403669533),(509,85841887288559785981747220),(510,6004217218868554824317546430570504),(515,8043735291421975847001),(516,9187347847900386558110),(518,106115557187612),(520,58337459959424590225145900),(522,37781219506949420203843606),(523,1860055370077528117),(525,1022641234502095135462077472793),(526,106115557138460),(528,106114751643692),(530,139101174472732),(531,968384433756446816),(533,5030602147047775173510061252853820),(535,14499483130901624365060),(538,64986551989824697419333728),(543,9334921800491069677612),(546,463926290916220973),(547,12953575611),(548,13134563722822712401956),(549,32039855012065095822385156),(550,12953575607),(551,12953575599),(552,12953575583),(554,1693419988264329289),(563,940942028866975639644047638564),(569,309521886043731894736724926489),(570,309517654655852345188011122733),(571,614083851607424051560550899808),(578,89464348029142593159110664),(579,869299193969549478),(581,37782769240638636752740393),(585,262473817026188621641226010630),(591,11953868503918762827780),(592,11953940561512800755716),(595,1764780103460438099277397503451142),(596,7121289985950198472800),(597,4612172457768638652436),(598,9335169524311379607596),(599,102262634897459),(601,291316934399190475856651725782755853123629),(605,5030515483991691649145728937426988),(606,179227241021511),(608,118210990497894),(609,14362935495),(611,14362927207),(617,8707894634869057962028),(620,5050775599488936039954175373156388),(622,97318121750572),(623,97318054649901),(626,35228598830789708346574142234926956589),(629,7121285486749086908460),(630,4624849939901554961488907071627289),(633,6308067097520485065691612328435732),(634,136903762042976),(635,2542573545313991138288070507869664594840756249),(636,114852565098902884566278204),(638,1135006066237988909),(640,29017319088586640263872516),(641,238),(642,13134550210374026240036),(647,3311830821111945569534510211553012371570237446),(650,12544200349672429297683),(655,487301631484027747656715742045594020003844),(656,136903761535072),(657,119311307055200),(658,121510732496924),(660,121509792972828),(661,136897586765883),(662,299614134230830281306044538916),(666,29319144589005041095122969),(668,4340913555048982131126227812106385),(669,114912723607648),(670,114912455172192),(671,5111783778944031715052418071437385),(672,63),(677,37782658488106155097038873),(678,11363757329598632009769),(680,16040452198),(682,121504357154844),(688,309511609325629358112036331545),(694,28412966877251568434323481),(696,93093929478680465532755993),(697,51509978324425546684970293619306135556),(700,1026904284970950680),(703,267413184328516435352175673356),(705,107601777399995598174437412),(711,5571587780693650235445),(712,12544200349122673844244),(713,103),(724,1396163716932059161),(727,119311441764448),(730,139104864895060),(731,119311441666144),(732,139103053652064),(733,119311441272928),(739,121510599204960),(741,3800484175185682210836),(742,136903761928288),(743,119310501748832),(747,9150562459341049495649),(749,9150562458240732561505),(764,102762421346443917250895892),(765,139103053766752),(773,138555109671032),(775,990910679237263456),(780,120960775880800),(781,972888033383817312),(782,120960239009888),(787,119860459274312),(789,3800484178484351377453),(790,9298154428528259072029),(794,1576312102422495262),(795,13134536690777708732461),(797,93393098625440303915671572),(802,4464566977782614499373),(805,37782178872765186451062813),(809,977365239832690760),(823,13208400242012121243686),(828,131407277252710),(829,12544222867120810532893),(830,131404995551334),(831,130857454583910),(833,127556637737062),(843,125355600715879),(844,1333121018059104294),(858,128108474212454),(859,128108473950310),(860,136904835670118),(861,136904835407974),(862,128106594902118),(868,1117020815994716263),(869,1049464070926041191),(871,292186494068963530994793226313),(885,11363577188362450542621),(915,905319193217540233),(922,302088503152099492075334344726),(933,13134536690777708666921),(971,14351864145614343290884),(972,1751958535203815490),(973,14499438098204019703812),(974,11363757329598632009764),(981,36573843421020160629440532),(983,3481897),(984,188180789725234124029280960516),(985,3514653),(989,3252489),(992,14315015690164528848900),(996,124824616366432827151122451),(997,1765436344710070278),(1001,126033652970117782307250201),(1002,8117504251668567629920),(1009,3514649),(1011,3219739),(1012,15237560108916392214578),(1018,3547421),(1025,9924807708507631837218),(1031,3547433),(1035,3481901),(1036,3547437),(1038,14295760960),(1042,3547445),(1043,2393542227302386202213211216969736),(1045,3449143),(1049,3383611),(1050,3416379),(1060,3219781),(1061,3252549),(1068,3481969),(1069,3514697),(1071,1769972933713297474),(1074,3514711),(1079,3449173),(1081,3514709),(1083,3383639),(1095,3514721),(1099,3449189),(1100,309521885859327508242703425577),(1103,3383655),(1106,869295343665283174),(1114,1116981777828708472),(1116,299608088568588428247082311721),(1119,12617996332616766644249),(1122,1396149973036736534),(1129,32644797613770723155132457),(1130,1026913082406707240),(1132,3416445),(1144,1031442525658071142),(1159,14647012061241271173124),(1162,120960775757920),(1163,2287666511357753344020),(1165,732932442902969873816969617444),(1180,106114751733918),(1187,881516071277998931781018525716),(1206,900812292571865128),(1215,13872496543862459277337),(1218,119860459012136),(1221,2693463350283608498201),(1232,117659959255191),(1251,119860459110452),(1254,11400583292892121530416),(1268,136903627710566),(1285,12483231802),(1289,9150539907251877355541),(1291,299617156656046260526568996889),(1295,3166831053069703132748883200831401373210902534),(1301,5534563710149014913091),(1303,21762362033678585266511876),(1312,163424709612943488351884935172),(1314,51509978324425546537373823031492870148),(1316,136354073247864),(1324,1139547059998621724),(1328,51343216404663848929828644010869293062),(1330,27404360062709431466254141568975897514718521327620),(1331,973128469113632278444939690020),(1332,262470491963644309505084358662),(1333,14610105065593773359110),(1336,102266795630643),(1337,163424709428498568361369796612),(1346,2804112281281264459785),(1352,262470491963644302907209203716),(1353,13134644787066249257001),(1354,262470491963644311155090112518),(1371,37178453918299658996064292),(1372,1387164214527172653),(1373,3416373),(1374,3088693),(1376,3449141),(1377,462800802524104501441175937416931626360838),(1379,3416405),(1380,1387141674270367764),(1381,3481957),(1384,14647012050793696116740),(1385,212522434562944746281378621978594027842483066687766532),(1386,7121289991998519247001),(1389,3383607),(1391,163421989087109479419942584324),(1393,1387177408666705940),(1395,37782916774040687840886804),(1399,11363649245956488470569),(1402,138552760860792),(1404,11363757354887399489581),(1411,7896107249999589056584),(1421,1071982616738316390),(1426,217896187293811511616619069460),(1427,255046175757377596626382954532),(1431,14228562004),(1434,107598235323386772274356229),(1438,36573843380488864300179485),(1444,114852565098906732856778781),(1445,574473094970082794893888233608),(1446,12544177830023884120084),(1454,3416421),(1456,13208364209366676987945),(1459,1387141124380139545),(1460,118761685852262),(1464,1396149973036736550),(1465,31133566426172603503026196),(1469,1031433177661751398),(1471,1387138925356941332),(1473,3394597273063037247507),(1474,1121523862913359968),(1480,88521357598816),(1486,30528623955077411402825733),(1487,136902687924377),(1490,8560118009301034098824),(1494,118210990096486),(1501,1121506270660337766),(1506,69217792367483099657945190),(1509,299612925305010656780795355165),(1511,2535603290470436162648534027829268),(1513,138554371768539),(1514,9150611980239077974053),(1517,2190750330402161762012256058769428),(1525,30528771542542449228791813),(1527,1121524407165583400),(1532,11363577188362316185625),(1533,36573843362459620236214308),(1540,1032479775680835256241600561188),(1542,11437512782895236112425),(1548,102761941677051505598177305),(1549,1387199398496583700),(1553,118757994004561),(1559,250090185208498722006635028500),(1562,102762421346442267177951261),(1564,13134568224771998818340),(1566,13134568225872584286281),(1576,70126146975193350909665413),(1577,11437373172956055093273),(1578,126033911292098154030465044),(1580,11363649243207575085076),(1587,995414278663307360),(1589,309517654655852345188011106340),(1590,118761014427744),(1592,1396146124611698710),(1594,13577880057941779415088),(1597,10920927384338698674184),(1598,240186059508878591315727818760),(1601,8818408463377465000094),(1621,8560081976655523119113),(1632,11363464595622852927529),(1634,309517654655852345188011122724),(1639,1603406818917769252),(1640,299612925305010659529708707885),(1643,564565343267803087557919940633),(1645,36573732681995178113146921),(1648,869298092913451057),(1649,13134568225872583958569),(1651,9298280528768270303304),(1652,11437445230550093045801),(1663,11363577187812694728733),(1664,8412471985915394564120),(1668,1121506821087109222),(1670,881516070503235680685217390612),(1672,7221379650771543236786418746949652),(1675,455615435660289574526656888980),(1677,89464348029135995418124293),(1678,12544348970109601751060),(1680,12214255668),(1686,8080435104440829116518),(1691,12544200349672429264915),(1692,495231025565569714135125794841),(1693,742796666782169733297973993489),(1695,990909026748538976),(1696,10920801280799883427865),(1697,139102986403949),(1698,25691703047370651400871958),(1700,26296424243129542303260697),(1709,13134568225872584024105),(1712,12544222866021097381913),(1713,4353823461293957480455),(1716,31133566412661804620914708),(1717,118211795796064),(1721,32644797613767974376046633),(1728,12544222869320035377172),(1729,1603340298196131876),(1730,7822230220408129495172),(1732,136352394838070),(1735,250090185208498718157673103389),(1737,1603340847951945795),(1741,9150314727822211350612),(1743,130307430383661),(1745,13134568226422339739683),(1749,11363577188362718978073),(1753,84628054184644544429195281),(1754,138553096503420),(1757,11437512782895235981337),(1760,89464348029139843910148101),(1761,139104864895028),(1762,60755311598650549368701024),(1774,13134563722822712401961),(1778,14056833363716612964420),(1784,703177749821822150881258446868),(1791,1121502422839517334),(1793,463926290647719977),(1796,7121204404911619604625),(1797,30528956027997586175721480),(1801,25691961333322227715874838),(1802,84628054247696038992486420),(1803,10920801279150615986201),(1804,250093207596888775321025060889),(1812,26297272802366881110859801),(1816,4381530368342877992108847482986632),(1819,302086991478316143573624832025),(1822,139102248345788),(1824,11363577191111229612061),(1828,107598382910851808959569961),(1829,3726625148993387438105),(1830,124824727087445609443172371),(1834,37782658375505168960921608),(1837,1387177408666705956),(1842,13134644787616005259300),(1845,15385071002865149321257),(1848,1135012663307706397),(1849,954846687443263509),(1853,250090185208498722006635028509),(1855,128106528039079),(1865,1603350193733672996),(1869,138549740183592),(1878,869298094726373546),(1889,125357748199465),(1897,7121294491744822140980),(1898,703179261901438377002587602964),(1925,869299193969320086),(1929,37782658519623655907237908),(1930,100063880609846),(1931,93091900251240875354857492),(1933,309515538777341526818572050452),(1938,138550679707702),(1948,309515537891785217990958850073),(1951,11437373172956055117849),(1959,1135043460841013357),(1961,138550545686580),(1963,136352327770232),(1972,13134568224772870971428),(2043,623990696393527666154492207129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c37280ad0119 0x23fc07a8097144e 0xa400780031422 0x7c4021829500f6) (w 0x23611d8d8e80f7 0x1ea053c5a10d9d 0x25c513407b903a 0x8c11d8308812f)) (q (w 0x1d0c372869f137a 0x3c0f885a5012e 0x1ec49a80290006 0x215406f4003903a) (w 0x1e6c54887b9059a 0x2e7411686d50dc6 0x136432681910692 0x1aec24a85890972))) (q (q (w 0x14845cf876503d2 0x2aa42a28343075e 0x24845238a8d13e2 0x56403582950f16) (w 0x2e12014c15b038a 0x1a24014407b875e 0xf22014c60b00f6 0xa204bc2bf0306)) (q (w 0xa9c0f440298f22 0x137405580730f16 0x24c03380e105e6 0x42908b9f1776) (w 0x19e09d839b052a 0xa60f880290f22 0x7c4035878b0621 0x1ea014c0290127)))) (q (q (q (w 0x1e4430540df8432 0x10c001802901be 0x24c0014029801e 0x13644ef40298052) (w 0x1ec35d862b13ce 0x8ec30583af173e 0x173c7188dc481eb 0x1e2c001414980f2)) (q (w 0x5566f2877082a7 0x54c55480f50535 0x3d60018043001e 0x8ec26c878b03d1) (w 0x45cf829b1776 0x3c07a839b0276 0x1e440018043052a 0xd5400140f58006))) (q (q (w 0xa407a804301be 0x24c001879103e2 0x320c1df40298006 0x17ac0c581850a06) (w 0x1ddc19387371492 0x77a049c33f0772 0x3fc0ac8a8b185e 0x56c0e2873713de)) (q (w 0x1ac08e80670126 0x24e2dd81d680cf 0x1ac08e873700ce 0x37e2dc833080cf) (w 0x7c4007879100cd 0x19e02180290006 0x2b7a034c0690239 0xdd418182170256))))) (q (q (q (q (w 0x20c1df843106e6 0x18dc52d8069010a 0x2b2c0e682e105ca 0x206c4108adb102e) (w 0x56411d830f0686 0xcac00786e500d6 0x3943ab891d1486 0x19c00089ef1516)) (q (w 0xc0f88737052a 0x44a021c0290086 0xefc281816f1722 0x24c02140678e6e) (w 0x7c4035811d0e6e 0xa014c0290006 0x2bd4014c0290f22 0xc3c880290e82))) (q (q (w 0x12541578a5a8007 0xfac66280770bda 0x3d3c35183891416 0x2aa41a18003001e) (w 0x93c4c88a7f17aa 0xa60e28003060a 0x17b424a82151275 0x282c2958cc500ee)) (q (w 0x24fc35186e10712 0x24ac680894b1292 0x3c0e283430052 0x2522014c003060a) (w 0xe0a021c73d02b6 0xae412789ef072e 0x252416e893080d3 0xc021802900d2)))) (q (q (q (w 0x261c55d8aee8053 0x1ae79f8e291052 0x8c07c8d63094d 0x294479c89868127) (w 0x10c423e83210126 0xfac0078cd700d6 0x7cc0918a9080d7 0xde46d18d830aae)) (q (w 0x1a8c03b8c0d1b76 0x2b6c3f18acb046e 0x28d448885f30c02 0x206c41188211312) (w 0x3e46d580930956 0x1b841f583430046 0x39608380608127 0x261c2e680f58d46))) (q (q (w 0x1194035809314fe 0xae41c48a0b07d6 0x1b840e28003060a 0x125452d406b801e) (w 0x18642c284f51a22 0x20842f688731596 0x3e46d584ab1046 0x13d4072409387d6)) (q (w 0x50c0498a7f130e 0x42049c3eb001e 0x1ac04980118b6e 0x282c0e2800f0dc2) (w 0x1ae00183050712 0x16346dd8c0d03e5 0x2a3456d87e30252 0x31644f4881b1046)))))) (q (q (q (q (q (w 0xc047fb80f914ba 0x1ac4c98aa91502 0x71401183891416 0xa40018465001e) (w 0x215c61184d680d7 0x176402f84950452 0x163448e814714b6 0xe72049c6a31516)) (q (w 0x21941f04107888e 0x38dc41784f30ca2 0x4a439a858d18a6 0x290c26485410a8a) (w 0x3c5458093123a 0x24e4c88003060a 0x186429785ed0049 0x6452240258372))) (q (q (w 0x35c068882900fe 0x51c2f685c70682 0x2c42d186a30dc2 0x64c5e982fa8033) (w 0x6ec0d5810906c2 0x108404782870032 0x3c218845102ce 0x41c59782b9060a)) (q (w 0x296c01283bf0006 0xd2c48e8a43060a 0xc59781071416 0x26440078aa90052) (w 0x24c008806b0e7a 0x41c505834b0ece 0x1ac39e8b2f1552 0x25e200cc0290006)))) (q (q (q (w 0x392c52d40259a72 0x9601282dd1322 0x1ae4f282dd14fd 0x27a403fc12513cd) (w 0x180403b88d3093a 0x29c472d8ae707d6 0x1b8411b86a31416 0x25e447b89db0712)) (q (w 0x71401280f905ba 0xa400c806b1b12 0x27c2012c00f0006 0x27ba014caa905ba) (w 0xa4012873d03aa 0x6600182b90032 0x960018305037d 0x33400183051a7d))) (q (q (w 0xedc1b584ba80d7 0xae43a4802500d6 0x640fd8003060a 0x31c0ae40198006) (w 0x11ec2408167004b 0xc1d68521056a 0x24e24a807680d7 0xd0c495893f1276)) (q (w 0x1bbc20080e4818f 0x35c1208bee81af 0x132c6ee813481af 0x21dc42d8acb099e) (w 0x206c41188211caa 0x3304030832900ee 0x28c44c38a5114ee 0x2e1450586cb01ae))))) (q (q (q (q (w 0xeb429082b504e6 0xc1828143018e 0x71420083430046 0x261a063c00f0dde) (w 0x43c78b87710aa6 0x225c3f4882511ba 0x19843b38893113a 0x9cc32686971416)) (q (w 0xc18283ad1a12 0x10041a1823b0046 0x173400786ef038a 0x299c6ee809e81af) (w 0x395424e88b11596 0x1dc1ab88210be6 0x15e403083291c06 0x24ac49b893f1982))) (q (q (w 0x1bbc06384c901ae 0xd0c007823b0802 0x90452e40c7838a 0x380c1398d091416) (w 0x264c5408311075a 0x64001800f018e 0x1f042bf40c7838a 0x12744c0879903c2)) (q (w 0x1ebc07c854b0be6 0x11d4282844902c2 0x208456586ef0802 0x294206bc23b15f2) (w 0x50c06b89871c2e 0x20845658ccf0f5e 0x3c377823b15f2 0x9ac2ab81c281af)))) (q (q (q (w 0x11d40b08da303c2 0x8ec35186990462 0x206c56d86ef0802 0x2b2c3d788230fc6) (w 0x3e41a18af91042 0x1124098824281cb 0x27a42d48988820f 0xc23280e50716)) (q (w 0x2b2c667881b15b6 0x8ec1a18af91042 0x39600780190dde 0x78448d850118e9) (w 0xca411886b902c2 0x3944c388d30d46 0x2b2c42c80d70992 0x1bbc57c88210f5e))) (q (q (w 0x3c00c823b0802 0x3960e280c70686 0x3fdc52e85cd048d 0xc1406380e51326) (w 0x24a063c1c50006 0x24e0078a5b1d86 0x39542f98a67013d 0xca41bc80610892)) (q (w 0x1bbc469823b0d46 0x216456583430802 0x1324521854d1042 0x15b407c810681cb) (w 0x1514072829d0b1a 0x2b2c04980111516 0x208c4108adb10e6 0x153420086ef1036))))))) (q (q (q (q (q (q (w 0x31c4c88aa914fe 0x3c0e2823b0686 0xa6a063c0190006 0xbc0a240e586a2) (w 0xe9423d825f00fa 0x4341d18367050e 0xa92017c41d060a 0x3b0c02f850f0652)) (q (w 0x8cc48e8a4314b6 0x1f60078aa90dde 0x21cc1f08243117d 0x226c43b834f034e) (w 0x16342a287571126 0x302443c41078696 0x4262c6855d07c2 0x1f8453487af03c1))) (q (q (w 0x4245e781f30be6 0x11243338da30936 0x72c21d843d020e 0xe2450582210ece) (w 0x290c23286a31c06 0x2aa43778233123a 0x2a2c2c685450252 0x1f42648011165e)) (q (w 0x3944c8802f1292 0x3c1b480c7165e 0x282a017c0190006 0x1eec031824102e2) (w 0x6c16180890f8a 0x205417282e10166 0x39541ab8ab709f2 0x1bbc200823b06fa)))) (q (q (q (w 0x274561401b8652 0x15642f98a650fd2 0x13e43b881010aa6 0x206443988dd1e2e) (w 0x226c44b8417104a 0x12543a58893113a 0x1bbc200823b0046 0x18e3b383450652)) (q (w 0x27c403ec39704b9 0x279204ec0030622 0x31e001893f00fa 0xc495807d12f1) (w 0x1f4351801a80fb 0xc007809d018e 0x6e0e2802f0032 0x8ec06b87310b05))) (q (q (w 0x1fa03ec00f0dde 0xe6447b89e906f2 0x1f42e686b90eca 0x23746678a9308ce) (w 0x2fe44108ac11596 0x3c11d84010dde 0x282c22286b880fb 0xe642e682730eca)) (q (w 0x392c03e89f114ba 0xbc00c8003001e 0x1b203ec1c50036 0x17c5058a51088a) (w 0xca41cc8e5504e6 0x1f454089e50802 0xbc00c8003001e 0x2fba036c01b038a))))) (q (q (q (q (w 0x173450587650b96 0x152c1cc898104e6 0x264c4c3897901f2 0xc007801b00da) (w 0x6e0e2802f0032 0x282c007806314b5 0x18e001839704e6 0x2ac36484c70075)) (q (w 0x4dc099830d02be 0x173c0378f0b070a 0xe5c06580630022 0x113453f8991060a) (w 0x1274092403b8006 0x23745458467169a 0x2b0400888731596 0x2fe452d88231042))) (q (q (w 0xec4a48a131c96 0x29fc4f784010dde 0x2644521891d1552 0x3c0e2823b0036) (w 0x6e01780190006 0xd4420e81d51a41 0x6e001802f0036 0xbe0018305037e)) (q (w 0xee0668d3f1291 0x8c428287b105c9 0x1dc4351832903c2 0x282c3b38c0d1b76) (w 0xec0a383b704e6 0x1ebc40b8acb11ba 0x206c4108ac115b6 0xc18283690a9a)))) (q (q (q (w 0x24744c8823b0046 0x3c37781c50802 0x143427080308077 0xe5c020860f0722) (w 0x3341828523005a 0x243c24f8076805b 0x142c04487c51096 0x16c02f805505ca)) (q (w 0x11d41ab8e55102a 0x100411d86a30652 0x27bc01689490dde 0x290c48e8aa90076) (w 0x3c0e2802f1322 0x6c2a780190006 0x1f2200cc01b0e92 0x124c53b81770256))) (q (q (w 0x294415a80e90932 0x342439785f71416 0x14141a3838905a2 0x1dc6c98d831b46) (w 0x1b847498f69198a 0x8dc1a180030d46 0x2b6c02288211596 0x3c2018aef1036)) (q (w 0x395200dc1c506d2 0x36ec3e58a9500b6 0x17dc505885f181a 0x364c6c185050712) (w 0x8c35186e1198a 0x1144108acb046e 0x100c577881b15b6 0xc007801b06d2)))))) (q (q (q (q (q (w 0x12ac183401b838a 0x261c46a860501fe 0x6e0e280030036 0x8dc35186e1068d) (w 0x714017c21f005b 0xee0fd89788063 0xc007801b0062 0xad46178a8c8037)) (q (w 0xc6001800f14ba 0x34243268b35016d 0x282c1f480310992 0x2484001894b01de) (w 0x1ebc40d8adb0546 0x3fc62c88211596 0x10600789930032 0x2a342a2858d14c1))) (q (q (w 0xe2452e8a0b13d2 0x316402083011c96 0x24844c98003001e 0x27c2020c01901fe) (w 0x2a04020805583f6 0x71400c80030036 0x3b4067847e8037 0x6542f684470c1e)) (q (w 0x3424344806b0916 0x8441d68521170a 0xffc00188d305a2 0xda400786ef0476) (w 0x1a245c240418686 0x261c4958347075a 0x1bbc11d80030082 0xb40074041801e)))) (q (q (q (w 0x11242fb844a80b7 0x8c40438e650916 0x8ec02d898b0d46 0x27a44c4405b801e) (w 0x18141a3800d0286 0x2b2c02d89870716 0x12c41087af102e 0x1bbc11d83ff0082)) (q (w 0xbc01d400d801e 0x64001800f001a 0x3422006c01b038a 0xc00780311ae6) (w 0xffc00180551326 0xca400786e501fe 0x66c546402f9326 0x338c1cc89e913e2))) (q (q (w 0x205c565876505ca 0x20842e687e310e6 0x3fdc0288a5d1046 0xca4017831100ae) (w 0x344c98a810dca 0x71400d83ff0476 0x1cf400c8003001e 0x3c01681c4801b)) (q (w 0x111c0bc401b9322 0x2b440758a1e805f 0x10f4535843b03ea 0xdc41074031869e) (w 0x27bc24388a50516 0x6a452d84310062 0x1124333849b092a 0x21bc44b8d3b05ce))))) (q (q (q (q (w 0x237441987f51032 0x1dc444c88d711c6 0x31ac0178a0b0ece 0x101410883a30512) (w 0x10c4a482330dde 0x290c0018465001e 0x296a017c605123a 0x225c54589470022)) (q (w 0x11cc3b888dd10de 0xfc453f80f30c0a 0xe245058f4f0ece 0x6c0178003001e) (w 0x344c88aa914fe 0x8c4225400d8032 0x1cec006401b9316 0x1a0c095817e805f))) (q (q (w 0x296c36684c30926 0xc6545891d001e 0xc4a4821101e9 0x1064c8800f0806) (w 0x148c7a78043038a 0xbc554800d1292 0xbc0018d890032 0x2a5406981408087)) (q (w 0xc46a08493018a 0x51c48e8a4314b6 0x3c4c8823706d2 0x13ac6dd8a0a8063) (w 0x112c6e08321152a 0x17dc30380310992 0x39946c180611b46 0x290c2a780030d46)))) (q (q (q (w 0xedc11b8023123a 0x2b6c0a3836906a2 0x208456587af1036 0xd0c20188d30096) (w 0x647a78991001e 0xbc0218aa9001a 0x46421e8a688063 0x31454540518696)) (q (w 0x71202dc11f0252 0x3401880638e92 0x35040a582a08063 0x52c6e0405f80be) (w 0x200402f844b1a36 0x39246d18d8310be 0x181c41087af1596 0x3c4662835f0bee))) (q (q (w 0x290c0e28bd50806 0x17e4c8800f0d46 0x17a035c1e703a9 0x2b2c007805f9ab6) (w 0x100c078835f1042 0x27bc0358bd5038a 0xc47a789910006 0x342a780190086)) (q (w 0x102018c02f1552 0x148c031800f0dde 0x640018d891292 0xc40178aa9001a) (w 0x17dc303801a8083 0xf340b080611bba 0x2b6c3d78acb06ee 0x8c1a1881b1042)))))))) (q (q (q (q (q (q (q (w 0x101437781c50ae2 0x12bc629401b9322 0x6a021c431088e 0x3c2a7805b0e92) (w 0x2084565805e8037 0x26442a781c50ae2 0x10400d800f0dde 0x640068aa90062)) (q (w 0x360068749005e 0x23c0dd816503f1 0x113c21084810033 0xae4182845102ce) (w 0xbe3c1800c8037 0x6a018c53d0fa9 0x10600183bf0aaa 0x161413f861b14b9))) (q (q (w 0x1f541fd80d080bf 0x7d429e872701f6 0x4b40958a5d035a 0x2a040628a8d0b2a) (w 0x2314133811f00be 0x1ecc3d78c0d16e2 0x208c4108cdb15b6 0x108405883e91036)) (q (w 0x59c2278a0d038e 0x1194218844708a2 0x1a9c52389210ea2 0x3544e982370422) (w 0x58c30c405f8622 0x18e54080618a46 0xc44020805f077d 0xc007802f1326)))) (q (q (q (w 0x28c0314041801a 0x1d6c37285550272 0x3c001800d0422 0x18e16481a880bf) (w 0x20dc40a83c5010e 0x1b941198357156e 0x1b6633862c80d7 0x842e78b691519)) (q (w 0x24843ad8a810146 0xca4188805f148e 0x3c0208e030dca 0x184006802f1326) (w 0xbc18880030422 0x10401780548083 0x186c1ef40418006 0x31454040558b0a))) (q (q (w 0x8e407b805f823e 0x2b1c5ae8a4506ea 0x231c4648a8d15b6 0x1541a5875d022e) (w 0x111c0b38a0d0162 0x1d443538a470862 0x3c00189f1077e 0x104006802f1326)) (q (w 0xb2a006c00303f6 0x3840b981990bda 0x236457183c70ee2 0xfac3b38abb106a) (w 0x24fc2c4893a805f 0x38c4a4873b004e 0x296a020c2130b0a 0x29fc521891d0522))))) (q (q (q (q (w 0x52407185230a42 0x1be1d480e280c3 0x25244a083ab0081 0x106109858500de) (w 0x9c53b85a314a5 0xae203eca8b0e76 0x294c0e284950ac2 0x9c39e8a770556)) (q (w 0x2a2c4f3873b0756 0x20a462989e480ff 0xae4538802f08e6 0x14ac37082ab038a) (w 0x10c439d83ab0e7a 0x282c3b381670426 0x9044ef402f888e 0x2761f781cb1a42))) (q (q (w 0x10c11d82eb0f39 0x9c04e89e5065e 0x111c50584310e76 0xc14206847c813b) (w 0x24fc120893a8147 0x71422286bb00f6 0x9c1d582b9050e 0x24ec617893080f7)) (q (w 0x1847398941127e 0x31e39e81c48157 0x1cec020807b0156 0x114449c8071004e) (w 0xeac0b382ab0426 0x1ee2238a0b0a56 0x71453b854b14a5 0x1cec15c8287013a)))) (q (q (q (w 0x114449c8071004e 0x1ec1d581670556 0xbc03e807e813b 0x1ec0b383ab00e2) (w 0xbc39e8194805f 0xeac0b382ab013a 0x1484037402f888e 0xbc1df407b8426)) (q (w 0x39fc208402f83f6 0x2e9408a8d6b032a 0x225c4a38d9b14fe 0x6bc3b888dd10de) (w 0x24540708f4f0bda 0x1d9c22785bb086a 0x1cc1d484471416 0x114449c84a907ba))) (q (q (w 0xbc0b380bf14b6 0x1f60078003001a 0xae414382410389 0x111c50584511272) (w 0x1fe0078a5b0006 0x7140aa86ef03cd 0x125403f80610c0a 0x1bc2918a7f0a8a)) (q (w 0x296c03e8a8b0082 0xea425480bf07ba 0x3c01780011292 0x342288939052a) (w 0x282c3b381670426 0x5f2020c003088e 0xf1468e84f90606 0x20cc43988dd06e6)))))) (q (q (q (q (q (w 0x208c56081271052 0x384c3e983491036 0x284c2d184951b56 0x1d9c48e8a4314fe) (w 0xfac01181470696 0x16bc066891480c3 0x2c40088a5b00c2 0xc0c36d811880c3)) (q (w 0x13e4789807d842e 0x18141b983c51692 0x29fc56d883311ba 0x12c02d881b1582) (w 0xfac03080f1082a 0x290c1d081c50046 0xa540b6834b0ece 0xa1c03081c480ff))) (q (q (w 0x2d2427c807c80c3 0x20cc46e8373078a 0x206c5608a7f15b6 0x8c20a804b00b6) (w 0x1d9c52181c5032a 0x16e1ee8a0b0696 0x159c11e814d0055 0x1f2c0cb849b0f36)) (q (w 0xb241628a1f0352 0xf141e38df1058e 0x23844198e4d0fea 0x1dc443788d711c6) (w 0x1d9c079860502ea 0x29fa015c6ef0696 0x16c0f3802b0e92 0x1fc15583dd00c2)))) (q (q (q (w 0xbc0b6891d1486 0xae0588a0b052a 0xf1c06681730369 0x245c41a8a7f01c2) (w 0x20a41f58d491c52 0xe842348043038a 0x1d9c0b382130862 0x4a42238a0b0696)) (q (w 0x2ae2021c29502da 0xa1c0e28f3f05d6 0x181c03140618572 0x20ac41a8175078a) (w 0x79c62987671052 0xaac1ee806100b6 0x1040158a8b0086 0x282c49c80b10696))) (q (q (w 0x10c4223845102ce 0xbc0b6891d1486 0x3414a800f0006 0x7fc16c402b877e) (w 0x14b2017c47b08f2 0x1bc11d8a530b0a 0x84c4a089cb0292 0x84c291806e8083)) (q (w 0xacc37e82fa8087 0x23c30e80d10a52 0xae3c1802a80b7 0x16ec21a81af03f1) (w 0x18e1c989ba80c3 0x11340b3807b0a7d 0x9c52e873b1502 0x1ee55483ab00e2))))) (q (q (q (q (w 0xcdc23f82110a7d 0x1f60138a5d0756 0x8d40e284a71295 0x282c05283dd083a) (w 0xc14139840908f6 0x1cec54080271242 0x2aa41d58071151a 0x1fc04680c680ff)) (q (w 0x1cec54089f100fa 0x1c4546802714ba 0x7ec03d8aa90756 0xdd4097805e804f) (w 0x232456d8825158e 0x1d7452e88c711a2 0x2a3402d80550a7a 0x291c490869f022e))) (q (q (w 0x252c00780270ea2 0xe844e983430752 0x59c218802b001a 0xc237846908e2) (w 0x14f41e1825080b7 0x13c40d8a5d15b6 0x13e506894b1572 0x2a344bf842714b9)) (q (w 0xfa455d8d491192 0x2834027805b05b6 0x10c4223816708e2 0x274c00780270ea2) (w 0x341d4894b0742 0x27c41df802b0006 0x184037405b8056 0x274c668804f0b0a)))) (q (q (q (w 0x10c44f88287051a 0x1a7c109844f088e 0xf7401384511272 0x2a02027c1670556) (w 0x5240218a5d1cf6 0x27c45468d490622 0x163c111405f8426 0x13b2030c5bb086a)) (q (w 0x17c030894b00aa 0x10c44f8875113a6 0x114434f844f088e 0x59c15583dd004e) (w 0x34015805b009e 0x26a02fc00f0006 0xb5c30e80330a36 0x19e416040338426))) (q (q (w 0x177407e8225056e 0x1b9405385031b6a 0x14ec5468a471242 0x10c52e8a810066) (w 0x45c18880730292 0x84c2188751151a 0x27c42238a0d0696 0x9c22889390d3e)) (q (w 0xaac0f3804f07ba 0x9f4540404382ce 0x1d2452e88290bda 0x16ec05f837b0c32) (w 0x291c490800f00e6 0x79c10989f10ea2 0xc4c11587aa80c3 0x291c490800f14ba))))))) (q (q (q (q (q (q (w 0x252c54080f30eb6 0x314540841b084e 0x2b1c1ba811f0246 0x1d7446388c915b6) (w 0x10c030894b00aa 0x1a7c027805f03ce 0x59c50682ab0696 0x27c43a88431088e)) (q (w 0xc006802b004e 0x7ec1df805b001e 0xc452d400d8006 0xedc53f801b0482) (w 0xee43a181c50e6e 0x111c505874102ce 0x24c01f8d428037 0x7141a583e9017e))) (q (q (w 0xe8c4c889ef14fe 0x11a43a081670e6e 0x3400d84471416 0xeda00dc00f0006) (w 0x3400d87430e6e 0x9e1dc80188037 0x17b40d181c103e9 0x14f4068860f0102)) (q (w 0x16145298c0d0e4e 0x1eac48b8adb0f66 0x3fc40d882317f6 0x272c0e3823707d2) (w 0x51c05889891222 0xae031834b069a 0x34430780fb07f5 0x7d4393853d14e6)))) (q (q (q (w 0x3034528812b025a 0x16142ca837506e6 0x208c66d8adb0f66 0x28c40e383e91036) (w 0x261c1978a77121a 0x10e1a581470162 0x1a0a027c69f001d 0x33fc1328977007a)) (q (w 0x234456d882506e6 0x2c1a01ec34b118e 0x130c01e875d08aa 0xfa42ca8bfa807b) (w 0xcbc53b8a51046e 0xd2c01e805b930e 0xfa413f403d869a 0xec4f289b913be))) (q (q (w 0x140c380803c8077 0x1dcc17b405f8e82 0x140c0b481b90186 0x1b3401d805f0b76) (w 0x3c0138063017e 0x113c0b384470862 0x11a43a0846f08e2 0x3400d804f0eb6)) (q (w 0x25ea013c0030746 0x111405e403b9c06 0x367a01dc03b1c06 0x36402fc61d1c7a) (w 0xf403140618772 0xec33f870100c2 0x11c42238431001e 0xe8c02784690e82))))) (q (q (q (q (w 0x6c3ad86cd004e 0x59c05f84c3001a 0xf9c4dc403b8006 0xec01ec4b313ae) (w 0x6c0278741088e 0x9c00183a3001a 0x271c20388b88077 0x13941a58627130a)) (q (w 0x31b41dc806307da 0xec15685bb02d2 0x3c1d18027017e 0x1d042388167088e) (w 0x9e00d800d0006 0x1d6c0138743076d 0x7ec1df800d0036 0x11dc30e401b8006))) (q (q (w 0x54453f4027922a 0x247454581c513de 0xec34f80de8077 0xeac1ca811d0bda) (w 0x9c1d487410742 0xea41d5816708e2 0x271a013c3bf0e82 0x1d74468882516ce)) (q (w 0xfc34f834d00ea 0xee42fd85b903b2 0xeac1d0829508ca 0x111c1d4811d072a) (w 0x36140dd4061877e 0x82c67f40718356 0x7144f78a7f14b6 0x2d745b3827480eb)))) (q (q (q (w 0x23444648825158e 0x67403a834d0eba 0x794004807103b2 0x1b4c2c285b70186) (w 0x1843bb89150c3a 0x11440b3844f08e2 0x1d0401383bf088e 0xe8414a800f05fe)) (q (w 0xea408e83950756 0x9e00680030036 0x1864dc83231395 0xfc02a8645138d) (w 0x17ec2dc81d907da 0xeac14a800f0772 0x3401383a9023a 0x59c223801b0742))) (q (q (w 0x73c501401b8006 0x1844dd40759572 0x1d74468882500ea 0x1b9434f834d05c6) (w 0x29fc10e8e2880c3 0x18454581c513de 0x6c02f877680c3 0xc006802708e2)) (q (w 0x11a41df401b877e 0x3200dc0030036 0xee430e40278e6e 0xa8c538806a80bf) (w 0x2644521891d038a 0x1d6007806307da 0x25dc4df88f30041 0x173c5e5842b00b6)))))) (q (q (q (q (q (w 0xf41a580250b0a 0xfb419082130036 0xc16a800f00c6 0x934006811d009e) (w 0xc109800d023a 0xc8c2154025819e 0x13da03dc2e3007a 0x1ec0dc85b70dca)) (q (w 0x1d4027834d004a 0x2c422684310e82 0x3c03183ed004e 0x1204067805f05aa) (w 0x111c0b382130036 0xef2012c003001a 0x1d0c012402f805e 0x6c0068003005e))) (q (q (w 0x107c0138074804b 0x94207842505fe 0x2c42268431001a 0x82013c00302ce) (w 0x2cf44df88f30652 0x18c2f680430056 0x8601e811d069a 0xae5fd827f160d)) (q (w 0x23cc76980ad1385 0xc402d802b137e 0xf7423282330042 0xf41a5811d069a) (w 0x107c212806305fe 0x162c3224021881e 0x844bb89871312 0x1d0420f82ff07ba)))) (q (q (q (w 0x16ec3ba81688043 0x8608e80210057 0x26fc4dc82310ae5 0x20944078b6712ee) (w 0x1d7446388d115b6 0x13c1a6802100aa 0x11b423580b1004e 0x11342288167089e)) (q (w 0x109403182ff0862 0xc012840f083e 0x861df800f001a 0x961558167005d) (w 0x2b2c31b806714b5 0x3fc0e485cb1042 0xc7a013c23b0e6e 0x9c53f802f8a46))) (q (q (w 0x84405787371b86 0x9420f842500c6 0x277a013c11d03a2 0x16145e589e5011a) (w 0x1403781490082 0xf7401586e50422 0x107c2128211015e 0x1144013811d004a)) (q (w 0x171c019402b82ce 0xc6002821100de 0x63c4d080dd1c11 0xcc29d89c70bd6) (w 0x109410880af0062 0x114408e800503a2 0xac012841f02ce 0x6c0108027009e))))) (q (q (q (q (w 0xc6001800f001a 0xab42dd8c6d138d 0x9420f802b0062 0x9c027811d0422) (w 0x3c001801b0042 0x84401783bf001a 0x9e0068003023a 0xfc52d85b70c31)) (q (w 0x1cdc0308a7f0482 0x103c03182ff038a 0x94218841f084a 0x2b421389c28057) (w 0x19144df88f3065e 0x1d6c1a6806100aa 0xf7421881670056 0x1b942078425083e))) (q (q (w 0x3c1df802505fe 0x6c01081fb004e 0x343a08003001a 0x3423683be801b) (w 0xc00d8021004a 0x6c410080968007 0x1e540c38002801b 0x40c45a401b8006)) (q (w 0x296400680218216 0x18fa006c33f03da 0x222403286350172 0xa640db40258f72) (w 0x80c1d4842508f6 0xae212847a804f 0xbe00d802702d5 0xa018c7891501)))) (q (q (q (w 0xd441da40338f1e 0xfe3c7836e807b 0x7140b68a1316fd 0xe242228a0a8083) (w 0xcc007801b038a 0x3cc28a80948087 0x81c0b3404f8bfa 0x252a02ac4790902)) (q (w 0xd4418c405b8f12 0xc3c780030086 0xea41d689908087 0x13045a5804680bf) (w 0x2a2c32980790d7a 0x153c104800b14b6 0x10c00d84650006 0x16d41ff800f0476))) (q (q (w 0x9240e283450e6e 0xb62017c02f0eda 0x2b54185847b09be 0x282c22381d1081e) (w 0xbe00d805f005e 0xeec13281a51a89 0x2a2c61c8a5b0d7a 0x104410863b1596)) (q (w 0x8ec001854f01f2 0x10c00786e5038a 0xeac0b6802f1292 0x6c1d585b50036) (w 0x59c0fb802a808f 0x11c02a833d1272 0xae0b5801b084a 0x1f9c3cd82710301))))))))) (q (q (q (q (q (q (q (w 0x36040418025145e 0x31f45c18beb1c2a 0x167c104818d1daa 0xd0c07881eb0bfa) (w 0x2b6c1ff823b06ca 0x21cc3d987e31036 0x16d41678823111e 0x290c48e894902da)) (q (w 0xbc0e28003001e 0xa012c7370056 0xbe554802b8f12 0x11e012801b0756) (w 0x14e2030c025005d 0x1cc1c680070216 0x1422881671272 0x1aec09f83bf0036))) (q (q (w 0x339c12840078086 0x10c422689f10482 0x3c6c40d8adb077e 0x8ec02d80f906ba) (w 0x16e1a286bb0eca 0x16c033c7890151 0xe24505821d000e 0x6c001804700c2)) (q (w 0x9400781c50086 0x1e01280031d36 0x8ec104801714b9 0x16141a1806700b7) (w 0x2e7c3b286e51e4a 0x3c002802f0d76 0x19e021801b0006 0x16c00585bd1519)))) (q (q (q (w 0xffc11d801706fe 0x2b9c183400b8b0a 0x39cc00580a90bfe 0x1aec3b286e50e76) (w 0xc023806700c2 0x71411d80430036 0x3a6c0038025001e 0x27a003c003004a)) (q (w 0x12146ee80b3085e 0x12743d78acb05ca 0x208445888150936 0x2ae4120835700ee) (w 0xca4372823b07ce 0xd140a3800b8d46 0x7bc6c08a64802f 0x126c24e87e310e6))) (q (q (w 0xd5c03b8823102a 0x2524509859f17f2 0x282c10e8345002e 0x1a8c2da854f0712) (w 0xc52186e50652 0x1c00781c50476 0x5e39b801b0086 0x2c5404025805e)) (q (w 0x282c3c48345028e 0xc012873b0712 0x3c0e280430036 0x200a005c017000e) (w 0xb1454280891b76 0xff434c823103c2 0x86c17282e1052e 0x205456d87af1596))))) (q (q (q (q (w 0x2ae41ab881b1042 0xa5411d80231296 0x1a8c19486e507ce 0x1c00b800b0f12) (w 0x3c0018043038a 0x1aa005c01b060e 0xd5c40a8d3b0a82 0x8ec1ff86a30686)) (q (w 0x103c1e940178dca 0x262012c01b088e 0x9ec38f88050a62 0xef434c8c7b0e02) (w 0x5c41084310f5e 0xd1416382c500d6 0xb0c0128063038e 0x34ec17282e1010a))) (q (q (w 0xc1ab88b1102a 0x71400583ff0476 0xca4372891d1486 0x1c00780430d46) (w 0x17c40cf4017828e 0x946b080630896 0x5846ee82c30e5e 0x21c1188da31ed2)) (q (w 0x21cc3d78acb05c2 0x208c41087f1102a 0x14d4078857106ae 0x1a8c00b894903d6) (w 0x8ec00186e50652 0x2c1ff8007001e 0x5e48e8a43038a 0x1bbc1ff86a308e9)))) (q (q (q (w 0x2aa400185ff001e 0x2c00381c5002e 0x2972012c737002f 0xb42fe80ff17b6) (w 0x1cec68486e50062 0x8ec021801b0006 0x167c027402d801e 0x2b2c5408da31bba)) (q (w 0x208c410873b10e6 0x21c17282cf010a 0x20544908a471296 0xffc11d83570f12) (w 0xb435183290dca 0x1c0058017004a 0xcc001800f038a 0x1e3c0018789007a))) (q (q (w 0x9c4c840078006 0xeac02a400b849e 0xae44c98aa9066e 0x19f465583c0802f) (w 0x1040098225096e 0x2845a6863b091e 0x12b402e8a8b0bae 0x247452c8777064e)) (q (w 0x284c4a48a7f02da 0x264435e8001038a 0x12b2009c7370a06 0x2a2c52c8777048a) (w 0x4c52d85db0222 0x29fc4c88949066e 0x1cdc48e816d0002 0x3c00b800b0b26)))))) (q (q (q (q (q (w 0x71400382b90006 0x1c5473540018036 0x10c46748b271052 0xd0c11b8701077a) (w 0x7402c88a08017 0x247453f800b16c2 0x51c12780691486 0x1c00d8003001e)) (q (w 0x147c0bd81208017 0x9b41348a691522 0x19bc0f78d811b06 0x227c3f188731596) (w 0xd6c40d88231042 0xc5c7568a0b068a 0x6f424e849b0e02 0x392c2cf89ef0636))) (q (q (w 0x29fc4a48a130602 0x2c39b8a43123a 0x6c15c80030d22 0x3c11b8023000e) (w 0x17e46c182768017 0x2b2c2c38545181a 0x2a2c56d887710e6 0x2eb440d88231042)) (q (w 0x6ec070815718b2 0x1084058808f00aa 0xae41df845102ce 0x290c10182370046) (w 0x345058069123a 0x2964264824f0d46 0x338414f400d849e 0x12dc341826516e2)))) (q (q (q (w 0x20a4404885709a2 0x14c402c859b092a 0x1a8c0068a5b0d9a 0x1a4521891d14fe) (w 0xae4001824f0406 0x3c11b8295000e 0xbf2005c01b0016 0x30346dd81ef1b02)) (q (w 0x1f8c4398acb1416 0x208c410838915b6 0x8dc0118c591036 0x167c0e2891d1486) (w 0x284c6c486a31292 0x2c39b81c514fe 0x71400d8003001e 0x364f48a8c8017))) (q (q (w 0x392c1808e1914ba 0x2a04014824f1296 0x714000800b1552 0x1c00d8003001e) (w 0xae419b81b68003 0xc3c780008017 0x10fc10681668003 0x6c02f816b015e)) (q (w 0xb9c05b4013800e 0x2b6c43987af1596 0x206c41188210092 0x1a4462c8b731ad2) (w 0x2ec78a401781fe 0x5a00ec01b000e 0x1cdc53f40258bfa 0x3c00e8025004f))))) (q (q (q (q (w 0x7600981470006 0x2b4c08c81e30235 0x9ac08f83e91456 0x231450580b104ce) (w 0x10c4223816716e2 0xefc1a185fd01fe 0x19ec1738d0d1b06 0x21cc5658045186a)) (q (w 0x208456d88330f66 0x2ec62c881b1046 0x1a8c2fe80ff046e 0x7401380bb1e2a) (w 0xc00781c50026 0x1e3c00d80070002 0x2eb452d40138006 0x21cc0a78c35023e))) (q (q (w 0x2dfc62a88230fba 0x762fe859f03d6 0x1edc4398c3500c9 0x33fc3cb8c7d1046) (w 0x282c058812307d2 0x10c42238167164a 0x17f42cf8beb03d6 0x7411683bf0686)) (q (w 0x290c48e89490076 0x27bc2fe81c51ce6 0x164c0fd80270e6e 0x360c54a8254803b) (w 0x38546d98d371b02 0x202424d88731596 0x2fac41188210fba 0xd0c62c8c550636)))) (q (q (q (w 0x25244f7859f0d46 0x17f411b8a43123a 0x3c73980030e6e 0x74013801b03f6) (w 0x4001800f038a 0x4e01980130036 0xbd40bb80810341 0x30f436986e30daa)) (q (w 0xb0415b86bb0526 0x8fc11687f51596 0x21d44388053044a 0x30d42cd8e0b04de) (w 0x145cf8a5d0d42 0x3fc5238921066e 0xfa41a283ad0bfa 0x7ec00b89f0800b))) (q (q (w 0x21cc61a8a5d1a12 0x264c11b81c91046 0x2aa40778a0b000a 0x1e3c0a385fd01fe) (w 0x306c160400593a6 0x24443a8053104a 0x2a342de8a5d186a 0x24844f8834302a2)) (q (w 0x2aa402b85fd01fe 0xeac3b281fb1296 0x252c5548057066e 0xc040a8800c802f) (w 0x264c4a5892113e2 0x342268dfe801b 0x29743ee804d023e 0x264c11b8ff718aa))))))) (q (q (q (q (q (q (w 0x6c0078aa9002e 0x167c2fe80ff000e 0xcc54080031296 0x4c4e98a81000a) (w 0x6c001800f0002 0x601980e7000e 0xc39e878f1551 0x152000c0010e86)) (q (w 0xe15c84510842 0x11ec0fb842108f1 0x2001c2b90006 0x1632b80018056) (w 0x11fa003c7450001 0xcdc1d482c1051e 0x3600086b706a6 0x2007c7390001))) (q (q (w 0x1d1c00040138e7e 0x6e19a8000802f 0x200ec0050941 0x23c40004025978a) (w 0xa635a8000804f 0x2015cb7b0001 0x1adc000402d9636 0xc66288000805f)) (q (w 0x2019c4d30001 0x14045400186a6 0x160028034807b 0x25b201ac1890365) (w 0xe2450640418d5a 0xb6141802c8087 0x9201bc03705f5 0x9601780311a5a)))) (q (q (q (w 0x419b80370065 0x15440164031800e 0xde14a8004805b 0x9c13281a518e1) (w 0xfe009803e804f 0x1162648783006d 0x2400a852500e1 0x59c00d808f020a)) (q (w 0xae425d803108a2 0x95c00383370002 0x601f8389005a 0x11541f38abd1b55) (w 0x2a041888037141a 0xd340008f530f06 0xfc1c48045000e 0x47c68b80388013))) (q (q (w 0x9941b983770862 0x38421a84c30056 0x234456d882506b2 0x283422a83e7118e) (w 0x1e0c54089f1006e 0xea40058f5314e2 0x1c1a683890012 0xfc0168257008a)) (q (w 0x89c14f4009827a 0x59412c400b84ce 0x6e1828618802b 0x52015c7830aa9) (w 0xac00d861d0b9e 0xc1415c8003076e 0xac09c4015807e 0xd0c1178a171296))))) (q (q (q (q (w 0x2a044f88993016a 0xcea015c0070f06 0x38406d81bb0182 0x2dfc22380a30aaa) (w 0x234427e8825141a 0x94c11788b90562 0x29744c983430b42 0x1043c18a8113e2)) (q (w 0xfc18280150056 0x3d4c0048007069a 0x10c5134009827a 0x23444128e4119fe) (w 0x2a0414a800508aa 0xd343c189f1000e 0x10a002cf530012 0x297200ace7107d2))) (q (q (w 0x162c1298a8d004e 0x2aec56d88c90eba 0x2a0400a86eb1036 0x2d44c989f1000e) (w 0x247a980050f06 0x160098017069a 0xfca004c5291491 0x5cc52085eb0bda)) (q (w 0xf1c52d8303042e 0x21cc5d68b71078a 0x208c08f8adb1066 0x36ac7098a8b1036) (w 0x2c43b383eb0396 0x10c422381671416 0x1c53f8a43077e 0x144f78343007e)))) (q (q (q (w 0x209c00f801c802b 0x213c13288491a8a 0xf425b84bd0d06 0x4a405086011832) (w 0x2a2c01d85450b1a 0xd0c0118a7f123a 0x1c509894913de 0xa42648005038a)) (q (w 0xeda008c03f0022 0x2922000c0030002 0x141df81670a76 0x17b400ec61d007e) (w 0x282c00086e90956 0x284c01f83050712 0x7144a48015000e 0x2642000c0050022))) (q (q (w 0x1b5c0198a910016 0x1b4c38e86e90e36 0x1cac2a388dd0ee2 0x20242478491092e) (w 0x15843258b831582 0x1814201804b07ea 0x4452d85a30002 0x29fc521891d1292)) (q (w 0x27bc0e28343000e 0x149430c4001800a 0x14004801a8023 0xfc10885cf0022) (w 0x8401a40118002 0xbc1d48ba5004a 0x59c06480cf000a 0x844292861d077e)))))) (q (q (q (q (w 0xae400c4015807e 0x1532001c2110006 0xc3748329139a 0xf4400a89910d5e) (w 0x1c042a881670a5e 0x149428183bf0c3a 0x410881c513de 0x140088a5b007e)) (q (w 0x84401f801c8007 0x240018001007e 0xe01f80050006 0xfc00080bf074d) (w 0x12a2004c0051552 0x8440068939032a 0x142006c451088e 0x20cc3d78c0d0016))) (q (q (w 0x1ba436b86e715b6 0x12ac40d88210e3a 0x344c886af1592 0x59c50580b10ece) (w 0x24742ee83bf088e 0x8c01f89ef1486 0x29fc07f86050002 0x7140018403000e)) (q (w 0x140048a5b1552 0x16ec03686188017 0x208c43985911516 0x2452d800b1592) (w 0xc30280ff0806 0x27bc0e280010422 0x1c0028a7f1552 0x2aa47ab8017007e)))) (w 0x60fd8013000a 0x3d5a001c013027a 0x4c0018aa90002 0x593001e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h63 h64 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z795,Z4056,Z795,Z795⟩,Z1518,Z2346⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨Z948,Z4138,Z948,Z948⟩,(R Z1658 u128 128),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z460,Z3910,Z460,Z460⟩,(R u7 Z1139 7),(R u37 Z1906 37),Z2806⟩,⟨⟨(R Z625 u5 5),Z3987,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1384,(R (R Z2221 u111 111) u123 123),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z4073,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1540,Z2370⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3786,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z994 u28 28),(R Z4157 u63 63),(R Z994 u28 28),(R Z994 u28 28)⟩,Z1735,(R u56 Z2659 56)⟩,⟨⟨Z494,Z3935,Z494,Z494⟩,Z1182,(R u37 (R u7 Z1962 7) 37),(R u57 Z2919 57)⟩,⟨⟨Z677,Z4004,Z677,Z677⟩,Z1431,Z2237,Z3323⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨Z887,Z4093,Z887,Z887⟩,Z1580,Z2472⟩,⟨⟨(R u71 Z363 71),Z3841,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1022,Z1799,Z2688⟩,⟨⟨Z540,Z3952,Z540,Z540⟩,(R Z1233 u120 120),(R Z2060 u120 120),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u7 Z710 7),Z4021,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1457,Z2259,Z3372⟩⟩,⟨⟨⟨Z162,Z3665,Z162,Z162⟩,⟨Z915,Z4114,Z915,Z915⟩,Z1600,(R Z2563 u58 58)⟩,⟨⟨Z440,Z3878,Z440,Z440⟩,Z1098,Z1857,(R u56 Z2764 56)⟩,⟨⟨Z581,Z3969,Z581,Z581⟩,Z1328,(R Z2140 u58 58),(R u122 Z3093 122)⟩,⟨⟨Z759,Z4039,Z759,Z759⟩,Z1502,(R u37 Z2285 37),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z799,Z4060,Z799,Z799⟩,Z1527,Z2351⟩,⟨⟨(R Z269 u5 5),Z3752,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z956,Z4142,Z956,Z956⟩,(R u37 (R u1 Z1678 1) 37),Z2647⟩,⟨⟨Z472,Z3919,Z472,Z472⟩,(R u7 Z1148 7),(R u37 Z1913 37),Z2850⟩,⟨⟨Z632,Z3991,Z632,Z632⟩,(R (R Z1391 u89 89) u123 123),Z2225,(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z868,(R Z4078 u63 63),Z868,Z868⟩,Z1546,Z2375⟩,⟨⟨(R u71 Z327 71),Z3805,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z999,Z4165,Z999,Z999⟩,Z1754,Z2663⟩,⟨⟨Z503,Z3939,Z503,Z503⟩,(R u56 Z1195 56),(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z682,Z4008,Z682,Z682⟩,Z1437,Z2241,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3633,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z4100,Z895,Z895⟩,Z1584,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u71 Z367 71),Z3859,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1032,Z1818,(R Z2695 u120 120)⟩,⟨⟨Z548,Z3957,Z548,Z548⟩,(R u57 Z1245 57),(R u57 Z2074 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u7 Z719 7),Z4025,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1471,Z2264,Z3382⟩⟩,⟨⟨⟨Z179,Z3691,Z179,Z179⟩,⟨Z921,Z4120,Z921,Z921⟩,Z1633,(R Z2590 u113 113)⟩,⟨⟨Z446,Z3897,Z446,Z446⟩,Z1109,Z1865,(R u56 Z2768 56)⟩,⟨⟨Z594,Z3973,Z594,Z594⟩,Z1341,(R Z2165 u105 105),(R u57 Z3123 57)⟩,⟨⟨Z770,Z4043,Z770,Z770⟩,Z1506,(R u101 Z2311 101),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z803,Z4065,Z803,Z803⟩,Z1531,Z2359⟩,⟨⟨Z289,Z3763,Z289,Z289⟩,⟨Z966,Z4147,Z966,Z966⟩,Z1723,Z2651⟩,⟨⟨Z480,Z3923,Z480,Z480⟩,(R u71 Z1165 71),(R u101 Z1934 101),(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨(R Z647 u69 69),Z3996,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1423,Z2229,(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z876,Z4085,Z876,Z876⟩,Z1553,Z2389⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,Z1009,Z1761,Z2667⟩,⟨⟨Z515,Z3943,Z515,Z515⟩,Z1209,(R u56 Z2028 56),(R u57 Z2927 57)⟩,⟨⟨Z699,Z4012,Z699,Z699⟩,Z1441,Z2251,Z3336⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3645,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z903,Z4105,Z903,Z903⟩,Z1589,(R u57 Z2497 57)⟩,⟨⟨Z386,Z3864,Z386,Z386⟩,(R Z1046 u5 5),Z1839,Z2722⟩,⟨⟨(R Z570 u28 28),Z3961,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1288,Z2122,(R u57 Z3003 57)⟩,⟨⟨(R u7 Z725 7),Z4031,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1487,Z2268,Z3388⟩⟩,⟨⟨⟨Z183,Z3712,Z183,Z183⟩,⟨Z928,Z4129,Z928,Z928⟩,Z1638,Z2617⟩,⟨⟨Z452,Z3902,Z452,Z452⟩,Z1121,Z1869,Z2772⟩,⟨⟨Z598,Z3978,Z598,Z598⟩,(R Z1362 u28 28),Z2193,(R Z3183 u58 58)⟩,⟨⟨Z777,Z4048,Z777,Z777⟩,Z1510,Z2333,Z3454⟩⟩⟩,⟨⟨⟨⟨Z35,Z3534,Z35,Z35⟩,⟨(R u1 Z830 1),Z4069,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1536,Z2366⟩,⟨⟨(R Z296 u69 69),Z3780,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z977,(R Z4152 u63 63),Z977,Z977⟩,Z1728,Z2655⟩,⟨⟨Z484,Z3927,Z484,Z484⟩,(R u71 Z1172 71),(R u101 Z1939 101),(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨Z659,Z4000,Z659,Z659⟩,Z1427,Z2233,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z880,Z4089,Z880,Z880⟩,Z1559,Z2437⟩,⟨⟨(R u7 Z341 7),Z3833,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1018,Z1773,Z2681⟩,⟨⟨Z526,Z3947,Z526,Z526⟩,Z1220,Z2050,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z703,Z4017,Z703,Z703⟩,Z1445,Z2255,Z3352⟩⟩,⟨⟨⟨Z157,Z3656,Z157,Z157⟩,⟨Z907,Z4109,Z907,Z907⟩,Z1594,Z2548⟩,⟨⟨Z410,Z3874,Z410,Z410⟩,(R (R Z1072 u69 69) u117 117),Z1850,(R u56 Z2757 56)⟩,⟨⟨Z576,Z3965,Z576,Z576⟩,(R (R Z1311 u28 28) u58 58),Z2130,(R Z3024 u63 63)⟩,⟨⟨(R u71 Z742 71),Z4035,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1498 u89 89) u125 125),Z2273,Z3427⟩⟩,⟨⟨⟨Z187,Z3718,Z187,Z187⟩,⟨Z940,Z4133,Z940,Z940⟩,(R Z1654 u128 128),Z2627⟩,⟨⟨Z456,Z3906,Z456,Z456⟩,Z1127,(R u101 Z1890 101),Z2798⟩,⟨⟨Z609,Z3982,Z609,Z609⟩,(R Z1366 u28 28),Z2205,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z788,Z4052,Z788,Z788⟩,Z1514,Z2340,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3501,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z796,Z4057,Z796,Z796⟩,Z1519,Z2347⟩,⟨⟨Z261,Z3745,Z261,Z261⟩,⟨Z950,(R Z4139 u63 63),Z950,Z950⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z467,Z3914,Z467,Z467⟩,(R u7 Z1141 7),(R u37 Z1907 37),(R u56 Z2807 56)⟩,⟨⟨Z628,Z3988,Z628,Z628⟩,(R Z1388 u89 89),(R (R (R Z2222 u105 105) u111 111) u123 123),(R u64 (R u56 Z3275 56) 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z859 u89 89) u113 113),Z4074,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1541,Z2371⟩,⟨⟨(R u71 Z319 71),Z3789,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z995 u28 28),Z4159,(R Z995 u28 28),(R Z995 u28 28)⟩,Z1737,(R u56 Z2660 56)⟩,⟨⟨Z496,Z3936,Z496,Z496⟩,(R u56 Z1189 56),(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z678,Z4005,Z678,Z678⟩,Z1432,Z2238,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3616,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z891,Z4097,Z891,Z891⟩,Z1581,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨(R u71 Z364 71),Z3853,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1023,Z1813,Z2689⟩,⟨⟨Z541,Z3953,Z541,Z541⟩,(R u57 Z1239 57),(R Z2061 u120 120),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u7 Z713 7),Z4022,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1468,Z2260,Z3373⟩⟩,⟨⟨⟨Z163,Z3666,Z163,Z163⟩,⟨Z916,Z4115,Z916,Z916⟩,Z1604,(R Z2565 u58 58)⟩,⟨⟨Z441,Z3879,Z441,Z441⟩,Z1101,Z1860,(R u56 Z2765 56)⟩,⟨⟨Z586,Z3970,Z586,Z586⟩,(R u122 Z1329 122),(R Z2141 u58 58),(R u122 Z3094 122)⟩,⟨⟨Z762,Z4040,Z762,Z762⟩,Z1503,(R u37 Z2290 37),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z800,Z4062,Z800,Z800⟩,Z1528,Z2353⟩,⟨⟨(R Z270 u5 5),Z3756,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z958,Z4144,Z958,Z958⟩,(R u101 (R u65 Z1692 65) 101),(R u56 Z2648 56)⟩,⟨⟨Z477,Z3920,Z477,Z477⟩,(R u71 Z1158 71),(R u37 Z1914 37),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z635,Z3992,Z635,Z635⟩,(R Z1392 u123 123),Z2226,(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨⟨Z61,Z3575,Z61,Z61⟩,⟨Z871,Z4079,Z871,Z871⟩,Z1548,Z2376⟩,⟨⟨(R u71 Z328 71),Z3820,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1000,(R Z4166 u63 63),Z1000,Z1000⟩,Z1756,(R u56 Z2664 56)⟩,⟨⟨Z509,Z3940,Z509,Z509⟩,(R u56 Z1197 56),(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z684,Z4009,Z684,Z684⟩,Z1438,Z2242,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3635,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,(R Z4101 u63 63),Z897,Z897⟩,Z1585,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z368 71),Z3861,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1034,Z1822,(R Z2696 u120 120)⟩,⟨⟨Z551,Z3958,Z551,Z551⟩,(R u57 Z1248 57),(R u57 Z2076 57),(R u122 Z2998 122)⟩,⟨⟨(R u7 Z720 7),Z4026,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1472,Z2265,Z3384⟩⟩,⟨⟨⟨Z180,Z3707,Z180,Z180⟩,⟨Z922,Z4126,Z922,Z922⟩,Z1634,Z2594⟩,⟨⟨Z447,Z3898,Z447,Z447⟩,Z1112,Z1866,(R u56 Z2769 56)⟩,⟨⟨Z595,Z3974,Z595,Z595⟩,Z1352,Z2170,(R u57 Z3124 57)⟩,⟨⟨Z771,Z4044,Z771,Z771⟩,Z1507,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z804,Z4066,Z804,Z804⟩,Z1532,Z2361⟩,⟨⟨Z290,Z3775,Z290,Z290⟩,⟨Z969,Z4148,Z969,Z969⟩,Z1724,(R u56 Z2652 56)⟩,⟨⟨Z481,Z3924,Z481,Z481⟩,(R u71 Z1167 71),(R u101 Z1935 101),(R u56 Z2862 56)⟩,⟨⟨(R Z651 u69 69),Z3997,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1424,Z2230,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z877,Z4086,Z877,Z877⟩,Z1554,(R Z2406 u63 63)⟩,⟨⟨(R u7 Z335 7),Z3829,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1010,Z1762,Z2675⟩,⟨⟨Z522,Z3944,Z522,Z522⟩,Z1210,(R u56 Z2030 56),(R u57 Z2928 57)⟩,⟨⟨Z700,Z4014,Z700,Z700⟩,Z1442,Z2252,Z3337⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨Z904,Z4106,Z904,Z904⟩,Z1590,(R u57 Z2499 57)⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,(R Z1047 u5 5),Z1842,Z2753⟩,⟨⟨(R Z571 u28 28),Z3962,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1305,Z2124,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z733 71),Z4032,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1495 u89 89) u125 125),Z2269,Z3390⟩⟩,⟨⟨⟨Z184,Z3713,Z184,Z184⟩,⟨Z932,(R Z4130 u63 63),Z932,Z932⟩,Z1640,Z2618⟩,⟨⟨Z453,Z3903,Z453,Z453⟩,Z1123,Z1870,Z2773⟩,⟨⟨Z599,(R Z3979 u63 63),Z599,Z599⟩,(R Z1363 u28 28),Z2194,(R u122 Z3201 122)⟩,⟨⟨Z782,(R Z4049 u63 63),Z782,Z782⟩,Z1511,Z2335,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3563,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z833,Z4070,Z833,Z833⟩,Z1537,Z2367⟩,⟨⟨(R Z298 u69 69),Z3782,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z980,Z4153,Z980,Z980⟩,Z1729,Z2656⟩,⟨⟨Z490,Z3928,Z490,Z490⟩,(R u71 Z1174 71),(R u101 Z1940 101),(R u64 (R u56 Z2870 56) 64)⟩,⟨⟨Z667,Z4001,Z667,Z667⟩,Z1428,Z2234,Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3601,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,Z4090,Z882,Z882⟩,Z1564,Z2439⟩,⟨⟨(R u7 Z343 7),Z3835,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1019,Z1787,Z2682⟩,⟨⟨Z529,Z3948,Z529,Z529⟩,Z1222,Z2052,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z704,Z4018,Z704,Z704⟩,Z1446,Z2256,Z3353⟩⟩,⟨⟨⟨Z158,Z3658,Z158,Z158⟩,⟨Z909,Z4111,Z909,Z909⟩,Z1595,Z2551⟩,⟨⟨(R u65 Z415 65),Z3875,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1073 u69 69) u117 117),Z1853,Z2758⟩,⟨⟨Z577,Z3966,Z577,Z577⟩,(R (R Z1312 u28 28) u58 58),Z2132,Z3052⟩,⟨⟨(R u71 Z745 71),Z4036,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1499 u89 89) u125 125),Z2275,Z3432⟩⟩,⟨⟨⟨Z189,Z3721,Z189,Z189⟩,⟨Z943,Z4134,Z943,Z943⟩,(R Z1655 u128 128),Z2630⟩,⟨⟨Z457,Z3907,Z457,Z457⟩,Z1128,(R u101 Z1891 101),Z2799⟩,⟨⟨Z611,Z3983,Z611,Z611⟩,Z1367,(R (R (R Z2217 u105 105) u111 111) u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z790,Z4053,Z790,Z790⟩,Z1515,Z2341,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z797,Z4058,Z797,Z797⟩,Z1520,Z2348⟩,⟨⟨Z264,Z3746,Z264,Z264⟩,⟨Z952,Z4140,Z952,Z952⟩,(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123)⟩,⟨⟨Z469,Z3916,Z469,Z469⟩,(R u7 Z1143 7),(R u37 Z1910 37),(R u56 Z2813 56)⟩,⟨⟨Z629,Z3989,Z629,Z629⟩,(R (R Z1389 u89 89) u123 123),Z2223,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,Z4076,Z864,Z864⟩,Z1542,Z2372⟩,⟨⟨(R u71 Z320 71),Z3791,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z996 u28 28),Z4160,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1749,Z2661⟩,⟨⟨Z497,(R Z3937 u63 63),Z497,Z497⟩,Z1193,(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z679,Z4006,Z679,Z679⟩,Z1433,Z2239,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z4098,Z892,Z892⟩,Z1582,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨(R u71 Z365 71),Z3854,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1025,Z1814,Z2693⟩,⟨⟨Z545,Z3954,Z545,Z545⟩,(R u57 Z1242 57),(R u57 Z2067 57),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u7 Z714 7),Z4023,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1469,Z2261,Z3375⟩⟩,⟨⟨⟨Z164,Z3668,Z164,Z164⟩,⟨Z917,Z4116,Z917,Z917⟩,Z1606,(R Z2566 u58 58)⟩,⟨⟨Z443,Z3881,Z443,Z443⟩,Z1102,Z1861,(R u56 Z2766 56)⟩,⟨⟨Z588,Z3971,Z588,Z588⟩,Z1331,(R Z2142 u58 58),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z765,Z4041,Z765,Z765⟩,Z1504,(R u37 Z2291 37),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3514,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z801,Z4063,Z801,Z801⟩,Z1529,Z2356⟩,⟨⟨Z285,Z3757,Z285,Z285⟩,⟨Z961,Z4145,Z961,Z961⟩,(R u101 (R u65 Z1698 65) 101),Z2649⟩,⟨⟨Z478,Z3921,Z478,Z478⟩,(R u71 Z1161 71),(R u101 Z1932 101),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z644,Z3993,Z644,Z644⟩,(R (R Z1393 u89 89) u123 123),Z2227,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3577,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z873,Z4080,Z873,Z873⟩,Z1550,Z2380⟩,⟨⟨(R u71 Z330 71),Z3823,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1002,(R Z4167 u63 63),Z1002,Z1002⟩,Z1759,(R u56 Z2665 56)⟩,⟨⟨Z512,Z3941,Z512,Z512⟩,(R u56 Z1200 56),(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z687,Z4010,Z687,Z687⟩,Z1439,Z2243,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3641,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z901,(R Z4102 u63 63),Z901,Z901⟩,Z1586,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z369 71),Z3862,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1038,Z1831,(R Z2699 u120 120)⟩,⟨⟨Z564,(R Z3959 u63 63),Z564,Z564⟩,(R u57 Z1251 57),(R u57 Z2080 57),(R u57 Z3001 57)⟩,⟨⟨(R u7 Z722 7),Z4027,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1473,Z2266,Z3385⟩⟩,⟨⟨⟨Z181,Z3708,Z181,Z181⟩,⟨Z924,Z4127,Z924,Z924⟩,Z1635,Z2615⟩,⟨⟨Z450,Z3900,Z450,Z450⟩,Z1115,Z1867,Z2770⟩,⟨⟨Z596,Z3975,Z596,Z596⟩,Z1358,Z2179,Z3158⟩,⟨⟨Z774,Z4045,Z774,Z774⟩,Z1508,Z2329,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3530,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z4067,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1534,Z2362⟩,⟨⟨Z291,Z3776,Z291,Z291⟩,⟨Z970,Z4150,Z970,Z970⟩,Z1726,(R u56 Z2653 56)⟩,⟨⟨Z482,Z3925,Z482,Z482⟩,(R u71 Z1169 71),(R u101 Z1937 101),(R u56 Z2863 56)⟩,⟨⟨Z652,(R Z3998 u63 63),Z652,Z652⟩,Z1425,Z2231,(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z878,Z4087,Z878,Z878⟩,Z1555,(R Z2408 u63 63)⟩,⟨⟨(R u7 Z339 7),Z3830,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1015,Z1763,Z2676⟩,⟨⟨Z523,Z3945,Z523,Z523⟩,Z1213,Z2033,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z701,Z4015,Z701,Z701⟩,Z1443,Z2253,Z3339⟩⟩,⟨⟨⟨Z155,Z3652,Z155,Z155⟩,⟨Z905,Z4107,Z905,Z905⟩,Z1591,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z389 1),Z3868,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1051,Z1843,(R u56 Z2754 56)⟩,⟨⟨(R Z572 u28 28),Z3963,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1309 u28 28),Z2126,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z736 71),(R Z4033 u63 63),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1496 u89 89) u125 125),Z2270,Z3401⟩⟩,⟨⟨⟨Z185,Z3715,Z185,Z185⟩,⟨Z935,(R Z4131 u63 63),Z935,Z935⟩,Z1649,Z2619⟩,⟨⟨Z454,Z3904,Z454,Z454⟩,Z1125,(R u37 Z1873 37),Z2796⟩,⟨⟨Z602,Z3980,Z602,Z602⟩,(R Z1364 u28 28),Z2195,(R u122 Z3203 122)⟩,⟨⟨Z783,Z4050,Z783,Z783⟩,Z1512,Z2336,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z4071,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1538,Z2368⟩,⟨⟨(R u7 Z303 7),Z3783,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z986,Z4155,Z986,Z986⟩,Z1732,Z2657⟩,⟨⟨Z491,Z3933,Z491,Z491⟩,(R u71 Z1175 71),(R u101 Z1941 101),(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨Z670,Z4002,Z670,Z670⟩,Z1429,Z2235,Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3610,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z4091,Z883,Z883⟩,Z1565,(R u64 Z2445 64)⟩,⟨⟨(R u71 Z361 71),Z3837,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1020,Z1788,Z2683⟩,⟨⟨Z535,Z3949,Z535,Z535⟩,Z1225,Z2055,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z705,Z4019,Z705,Z705⟩,Z1447,Z2257,Z3357⟩⟩,⟨⟨⟨Z159,Z3661,Z159,Z159⟩,⟨Z912,Z4112,Z912,Z912⟩,Z1597,Z2560⟩,⟨⟨(R u65 Z418 65),Z3876,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1075 u69 69) u117 117),Z1854,Z2760⟩,⟨⟨Z579,Z3967,Z579,Z579⟩,(R Z1313 u58 58),Z2135,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨(R u71 Z748 71),Z4037,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1500,Z2276,Z3433⟩⟩,⟨⟨⟨Z190,Z3722,Z190,Z190⟩,⟨Z945,Z4135,Z945,Z945⟩,(R Z1656 u128 128),Z2639⟩,⟨⟨Z458,Z3908,Z458,Z458⟩,(R u7 Z1135 7),(R u101 Z1898 101),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R Z621 u5 5),Z3984,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1373,(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z791,Z4054,Z791,Z791⟩,Z1516,Z2342,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z798,Z4059,Z798,Z798⟩,Z1524,Z2349⟩,⟨⟨Z267,Z3750,Z267,Z267⟩,⟨Z954,Z4141,Z954,Z954⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z470,Z3917,Z470,Z470⟩,(R u7 Z1146 7),(R u37 Z1912 37),(R Z2832 u63 63)⟩,⟨⟨Z631,Z3990,Z631,Z631⟩,(R (R Z1390 u89 89) u123 123),Z2224,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z866,Z4077,Z866,Z866⟩,Z1545,Z2373⟩,⟨⟨(R u71 Z321 71),Z3792,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z997,(R Z4161 u63 63),Z997,Z997⟩,Z1751,Z2662⟩,⟨⟨Z499,(R Z3938 u63 63),Z499,Z499⟩,Z1194,(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z680,Z4007,Z680,Z680⟩,Z1434,Z2240,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3632,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z4099,Z894,Z894⟩,Z1583,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R u71 Z366 71),Z3858,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1028,Z1817,(R Z2694 u120 120)⟩,⟨⟨Z546,Z3955,Z546,Z546⟩,(R u57 Z1244 57),(R u57 Z2070 57),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u7 Z716 7),Z4024,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1470,Z2262,Z3380⟩⟩,⟨⟨⟨Z178,Z3670,Z178,Z178⟩,⟨Z919,Z4118,Z919,Z919⟩,(R Z1627 u28 28),(R Z2567 u58 58)⟩,⟨⟨Z444,Z3896,Z444,Z444⟩,Z1105,Z1863,(R u56 Z2767 56)⟩,⟨⟨Z593,Z3972,Z593,Z593⟩,(R Z1335 u89 89),(R Z2143 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z769,Z4042,Z769,Z769⟩,Z1505,Z2299,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3515,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z802,(R Z4064 u63 63),Z802,Z802⟩,Z1530,Z2358⟩,⟨⟨Z287,Z3762,Z287,Z287⟩,⟨Z964,(R Z4146 u63 63),Z964,Z964⟩,Z1712,Z2650⟩,⟨⟨Z479,Z3922,Z479,Z479⟩,(R u71 Z1163 71),(R u101 Z1933 101),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R Z646 u69 69),Z3994,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1421,Z2228,(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z875,Z4081,Z875,Z875⟩,Z1551,Z2383⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3827,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1008,Z1760,(R u56 Z2666 56)⟩,⟨⟨Z514,Z3942,Z514,Z514⟩,(R u56 Z1201 56),Z2011,(R u57 Z2926 57)⟩,⟨⟨Z697,Z4011,Z697,Z697⟩,Z1440,Z2250,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3644,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z4103,Z902,Z902⟩,Z1588,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z370 71),Z3863,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1041,Z1833,(R u37 Z2719 37)⟩,⟨⟨(R Z569 u28 28),Z3960,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1253 57),Z2117,(R u57 Z3002 57)⟩,⟨⟨(R u7 Z723 7),Z4028,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1476,Z2267,Z3386⟩⟩,⟨⟨⟨Z182,Z3710,Z182,Z182⟩,⟨Z926,Z4128,Z926,Z926⟩,Z1637,Z2616⟩,⟨⟨Z451,Z3901,Z451,Z451⟩,Z1118,Z1868,Z2771⟩,⟨⟨Z597,Z3977,Z597,Z597⟩,Z1361,Z2191,(R u64 Z3174 64)⟩,⟨⟨Z776,Z4047,Z776,Z776⟩,Z1509,Z2330,Z3451⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3531,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z823 1),Z4068,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1535,Z2365⟩,⟨⟨Z293,Z3778,Z293,Z293⟩,⟨Z973,Z4151,Z973,Z973⟩,Z1727,(R u56 Z2654 56)⟩,⟨⟨Z483,Z3926,Z483,Z483⟩,(R u71 Z1171 71),(R u101 Z1938 101),(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨Z654,Z3999,Z654,Z654⟩,Z1426,Z2232,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z879,Z4088,Z879,Z879⟩,Z1556,Z2435⟩,⟨⟨(R u7 Z340 7),Z3832,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1017,Z1765,Z2677⟩,⟨⟨Z525,Z3946,Z525,Z525⟩,Z1219,Z2048,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z702,(R Z4016 u63 63),Z702,Z702⟩,Z1444,Z2254,Z3351⟩⟩,⟨⟨⟨Z156,Z3653,Z156,Z156⟩,⟨Z906,Z4108,Z906,Z906⟩,Z1592,Z2541⟩,⟨⟨(R u1 Z398 1),Z3873,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1054,Z1844,(R u56 Z2755 56)⟩,⟨⟨Z575,Z3964,Z575,Z575⟩,(R (R Z1310 u28 28) u58 58),Z2128,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z739 71),Z4034,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1497 u125 125),Z2272,Z3410⟩⟩,⟨⟨⟨Z186,Z3716,Z186,Z186⟩,⟨Z938,Z4132,Z938,Z938⟩,Z1653,Z2626⟩,⟨⟨Z455,Z3905,Z455,Z455⟩,Z1126,(R u37 (R Z1888 u5 5) 37),Z2797⟩,⟨⟨Z605,Z3981,Z605,Z605⟩,(R Z1365 u28 28),Z2196,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z787,Z4051,Z787,Z787⟩,Z1513,Z2339,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3566,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),Z4072,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1539,Z2369⟩,⟨⟨(R u7 Z305 7),Z3784,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z992 u28 28),Z4156,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1734,(R u56 Z2658 56)⟩,⟨⟨Z493,Z3934,Z493,Z493⟩,Z1177,Z1957,(R u56 Z2882 56)⟩,⟨⟨Z675,Z4003,Z675,Z675⟩,Z1430,Z2236,Z3322⟩⟩,⟨⟨⟨Z87,Z3613,Z87,Z87⟩,⟨Z884,Z4092,Z884,Z884⟩,(R Z1577 u63 63),Z2457⟩,⟨⟨(R u71 Z362 71),Z3839,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1021,Z1791,Z2687⟩,⟨⟨Z538,Z3951,Z538,Z538⟩,(R Z1231 u120 120),(R Z2058 u120 120),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u7 Z707 7),Z4020,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1456,Z2258,Z3359⟩⟩,⟨⟨⟨Z161,Z3663,Z161,Z161⟩,⟨Z913,(R Z4113 u63 63),Z913,Z913⟩,Z1598,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z424 65),Z3877,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1076,Z1856,Z2762⟩,⟨⟨Z580,Z3968,Z580,Z580⟩,(R (R Z1314 u28 28) u58 58),(R Z2138 u58 58),(R u122 Z3092 122)⟩,⟨⟨Z758,Z4038,Z758,Z758⟩,Z1501,(R u37 Z2278 37),Z3434⟩⟩,⟨⟨⟨Z191,Z3724,Z191,Z191⟩,⟨Z947,Z4137,Z947,Z947⟩,(R Z1657 u128 128),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z459,Z3909,Z459,Z459⟩,(R u7 Z1137 7),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R Z623 u5 5),Z3986,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1375,(R (R Z2220 u105 105) u123 123),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z794,Z4055,Z794,Z794⟩,Z1517,Z2345,Z3498⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
