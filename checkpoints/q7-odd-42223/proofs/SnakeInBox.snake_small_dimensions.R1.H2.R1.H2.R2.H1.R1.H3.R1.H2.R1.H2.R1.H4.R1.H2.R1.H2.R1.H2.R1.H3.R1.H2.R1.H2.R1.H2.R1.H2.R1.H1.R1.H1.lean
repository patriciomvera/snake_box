import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2459797 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139104127525053) (lf 286725) (lf 286725)) (node (lf 128104447402149) (lf 1376296) (lf 128104447402149) (lf 128104447402149)) (lf 1630279) (lf 64328745918501)) (node (node (lf 3288473609) (lf 3211535) (lf 3288473609) (lf 3288473609)) (lf 16040468655) (lf 62128917192777) (lf 1080992019110461640)) (node (node (lf 10805780617) (lf 3359035) (lf 10805780617) (lf 10805780617)) (lf 93694038668630720082395158) (lf 53332287348821) (lf 69826438324271)) (node (node (lf 2886000675) (lf 3440993) (lf 2886000675) (lf 2886000675)) (lf 35738356244527) (lf 1135030266232471756) (lf 2023603))) (node (node (node (lf 11074117765) (lf 115457101795695841518534718) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 1523770) (lf 58827831894059) (lf 58827831894059)) (lf 57729796874249) (lf 1892455)) (node (node (lf 10109185075051814371347) (lf 3490073) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 35737416572945) (lf 1080978823225868432) (lf 16040943787)) (node (node (lf 1279072875734892556) (lf 3178821) (lf 1279072875734892556) (lf 1279072875734892556)) (lf 35737953558569) (lf 123709622493337) (lf 1974385)) (node (node (lf 125905424130181) (lf 3506535) (lf 125905424130181) (lf 125905424130181)) (lf 96114251527134608588390430) (lf 123710025162911) (lf 2007269))) (node (node (node (lf 92918464454789) (lf 141304224686273) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055082509) (lf 1966192) (lf 26941055082509) (lf 26941055082509)) (lf 876635) (lf 135805726941383)) (node (node (lf 30238247673875) (lf 3522851) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607917) (lf 51133264076869) (lf 68726792429613)) (node (node (lf 14966579355) (lf 3260747) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550665770) (lf 16846151899) (lf 132507057660081)) (node (node (lf 10847144912193109418018) (lf 3441009) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 106115557171361) (lf 123710025212113) (lf 8523849851))) (node (node (node (lf 5167751181) (lf 3424517) (lf 5167751181) (lf 5167751181)) (lf 8707709974640019669132) (lf 14027432133) (lf 57731273269289)) (node (node (lf 118209782210711) (lf 3391789) (lf 118209782210711) (lf 118209782210711)) (lf 1499315) (lf 52232641372183) (lf 139104127590605)) (node (node (lf 53328528744465) (lf 3359063) (lf 53328528744465) (lf 53328528744465)) (lf 68723839311917) (lf 6510321741) (lf 974899)) (node (node (lf 57727112241161) (lf 3473789) (lf 57727112241161) (lf 57727112241161)) (lf 55530236715013) (lf 9445746397715736690848) (lf 16846250171)))) (node (node (node (node (lf 1196164) (lf 9445872513899808129212) (lf 1196164) (lf 1196164)) (node (lf 6789194545579406164104) (lf 123156845821996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 179227241136199) (lf 107598382910851810972958756)) (node (node (lf 82209907429036952849055752) (lf 3326223) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450033) (lf 12396644407632368042000) (lf 1080992018976014504)) (node (node (lf 3959676955) (lf 3522875) (lf 3959676955) (lf 3959676955)) (lf 93696104730989123407757334) (lf 53332287348761) (lf 132507192090855)) (node (node (lf 24741763391523) (lf 3539297) (lf 24741763391523) (lf 24741763391523)) (lf 35738356211743) (lf 53332690034719) (lf 1859795))) (node (node (node (lf 13221798021) (lf 1153061709118619886) (lf 13221798021) (lf 13221798021)) (node (lf 10994736881380318609451) (lf 117661971955796) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 99135754527527676485861384) (lf 108203214782563847118798918)) (node (node (lf 1728659) (lf 3277083) (lf 1728659) (lf 1728659)) (lf 91880723694654925561987088) (lf 6107603027) (lf 68727060930667)) (node (node (lf 6375612447) (lf 3162439) (lf 6375612447) (lf 6375612447)) (lf 12953526455) (lf 1008925627905540248) (lf 13577312605488510992464)) (node (node (lf 1026915284316102788) (lf 3391851) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738356260913) (lf 1008928926708973726) (lf 8523800663))) (node (node (node (lf 110512261177481) (lf 1157564759124213952) (lf 110512261177481) (lf 110512261177481)) (lf 59927477723173) (lf 1925339) (lf 9076870068535266394310)) (node (node (lf 47832447000599) (lf 3326247) (lf 47832447000599) (lf 47832447000599)) (lf 132503030800529) (lf 12544308436063486623812) (lf 132507057873125)) (node (node (lf 2214846489) (lf 3457357) (lf 2214846489) (lf 2214846489)) (lf 1126003273486450842) (lf 9224371956933029675162) (lf 8892402629997261095088)) (node (node (lf 127005875364007) (lf 3539313) (lf 127005875364007) (lf 127005875364007)) (lf 869298094524989600) (lf 123710025113761) (lf 8523833451))) (node (node (node (lf 112159850864772) (lf 3514795) (lf 112159850864772) (lf 112159850864772)) (lf 3288719399) (lf 15906480325) (lf 62129453998121)) (node (node (lf 31338296188951) (lf 3359023) (lf 31338296188951) (lf 31338296188951)) (lf 12282388627) (lf 103367511432038939215052822) (lf 9298240007368016167116)) (node (node (lf 123705863954585) (lf 3490135) (lf 123705863954585) (lf 123705863954585)) (lf 12953559227) (lf 8389369941) (lf 811091)) (node (node (lf 31339370061833) (lf 3383707) (lf 31339370061833) (lf 31339370061833)) (lf 11953868503918762827780) (lf 7181475939) (lf 14020088513050675347548)))) (node (node (node (node (lf 4630585349) (lf 69827243663455) (lf 4630585349) (lf 4630585349)) (node (lf 8560118009301034123400) (lf 139649520484396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15436792007) (lf 130307766132963)) (node (node (lf 10805715081) (lf 3490067) (lf 10805715081) (lf 10805715081)) (lf 62125695688745) (lf 132505178579145) (lf 7449960547)) (node (node (lf 10404369013426501148690) (lf 3350935) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 135801968320663) (lf 48933972287513) (lf 132507192058031)) (node (node (lf 55528357437477) (lf 3424613) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 69825364451415) (lf 2007157))) (node (node (node (lf 40133852209157) (lf 1148555360443678942) (lf 40133852209157) (lf 40133852209157)) (node (lf 102266259734699) (lf 126458199326806) (lf 102266259734699) (lf 102266259734699)) (lf 119310502125705) (lf 108203214782563847118569510)) (node (node (lf 1253523) (lf 3440925) (lf 1253523) (lf 1253523)) (lf 132503030849709) (lf 14430150867) (lf 68726792478765)) (node (node (lf 4228112407) (lf 3375433) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 6376087579) (lf 13577312605488242360368)) (node (node (lf 30239724216359) (lf 3309933) (lf 30239724216359) (lf 30239724216359)) (lf 35738222010417) (lf 53332690051153) (lf 7986667575))) (node (node (node (lf 900812294652502148) (lf 3195139) (lf 900812294652502148) (lf 900812294652502148)) (lf 90673421238059478307602444) (lf 6241787981) (lf 9076870068535266164902)) (node (node (lf 10256777044239291965458) (lf 3457321) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 8855301943827497287824) (lf 14832804051) (lf 130307900350637)) (node (node (lf 53330676293663) (lf 3293521) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 6510321755) (lf 974965)) (node (node (lf 1384489) (lf 3252619) (lf 1384489) (lf 1384489)) (lf 1153027619828400288) (lf 123709890961569) (lf 8255135803))) (node (node (node (lf 1433745) (lf 3211529) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 15906480269) (lf 128108608659625)) (node (node (lf 48932092911641) (lf 3195187) (lf 48932092911641) (lf 48932092911641)) (lf 16443220153) (lf 122609976533143) (lf 1957999)) (node (node (lf 123708011454617) (lf 3211615) (lf 123708011454617) (lf 123708011454617)) (lf 16980091067) (lf 123709890928845) (lf 2023669)) (node (node (lf 89462576903014139050622984) (lf 3506559) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 112713432342661) (lf 13060772241828668530722) (lf 114852565098911132447113276)))) (node (node (node (node (lf 1122437) (lf 14093884496544902529086) (lf 1122437) (lf 1122437)) (node (lf 32438613270563) (lf 131953610063926) (lf 32438613270563) (lf 32438613270563)) (lf 44535120453641) (lf 8707908163813707907236)) (node (node (lf 14027202705) (lf 3375385) (lf 14027202705) (lf 14027202705)) (lf 62125695672361) (lf 123709085524113) (lf 15906726115)) (node (node (lf 2214813709) (lf 3473729) (lf 2214813709) (lf 2214813709)) (lf 9076626847213796245654) (lf 123709622509769) (lf 140203773452463)) (node (node (lf 95119098552453) (lf 3359079) (lf 95119098552453) (lf 95119098552453)) (lf 69823216705567) (lf 123710025195735) (lf 16980549861))) (node (node (node (lf 40134926016521) (lf 141304358904033) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131685) (lf 1835104) (lf 26941055131685) (lf 26941055131685)) (lf 8560226109437932765320) (lf 131407277777063)) (node (node (lf 1745029) (lf 3359011) (lf 1745029) (lf 1745029)) (lf 106114751766697) (lf 14430134419) (lf 68727060930637)) (node (node (lf 10805829787) (lf 3539273) (lf 10805829787) (lf 10805829787)) (lf 864792845495894168) (lf 14832853203) (lf 132507192107217)) (node (node (lf 56628540137507) (lf 3309935) (lf 56628540137507) (lf 56628540137507)) (lf 11806208975238779568160) (lf 12986944728738600517664) (lf 16577781975))) (node (node (node (lf 3020038157) (lf 3293443) (lf 3020038157) (lf 3020038157)) (lf 6936768500368374268044) (lf 7315497029) (lf 57731273498697)) (node (node (lf 118209782161559) (lf 3244331) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 9003002018649834406084) (lf 132507057823917)) (node (node (lf 4362346513) (lf 3424597) (lf 4362346513) (lf 4362346513)) (lf 4094124077) (lf 53332555767885) (lf 958515)) (node (node (lf 31339370061863) (lf 3375485) (lf 31339370061863) (lf 31339370061863)) (lf 55530505183301) (lf 9445746397716005191888) (lf 16980598971))) (node (node (node (lf 1140957193) (lf 3195149) (lf 1140957193) (lf 1140957193)) (lf 7449600047) (lf 62127843418185) (lf 132506789388489)) (node (node (lf 10330573028832560988168) (lf 3424567) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1098981675520901284) (lf 9076770979996205891734) (lf 69826572574823)) (node (node (lf 1008911880453079192) (lf 3318163) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139101174472877) (lf 1008927827197329612) (lf 2007219)) (node (node (lf 89464347826477860678582280) (lf 117657945423896) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907840311429) (lf 128658297356515) (lf 141304224768189))))) (node (node (node (node (node (lf 286739) (lf 9445872513900345131228) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 102266124582956) (lf 97318121824393) (lf 97318121824393)) (lf 56630687899719) (lf 59930162274341)) (node (node (lf 5435957257) (lf 3244303) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 53331750363153) (lf 1080992019110461608)) (node (node (lf 14563877001) (lf 3391803) (lf 14563877001) (lf 14563877001)) (lf 93696104730989123407855654) (lf 48934106603593) (lf 69826438291503)) (node (node (lf 3422871587) (lf 3473761) (lf 3422871587) (lf 3422871587)) (lf 35738356244511) (lf 1826911) (lf 2056419))) (node (node (node (lf 13221601413) (lf 141304358985967) (lf 13221601413) (lf 13221601413)) (node (lf 58827831861283) (lf 138550948364346) (lf 58827831861283) (lf 58827831861283)) (lf 99135754527527676485877828) (lf 61029942616135)) (node (node (lf 1237139) (lf 3522841) (lf 1237139) (lf 1237139)) (lf 62126769446953) (lf 1080987069898653840) (lf 9224444023324234498218)) (node (node (lf 1302559) (lf 3195205) (lf 1302559) (lf 1302559)) (lf 35737953558553) (lf 123709622395033) (lf 62129856946257)) (node (node (lf 11611185285) (lf 3539303) (lf 11611185285) (lf 11611185285)) (lf 96114251522628260181950494) (lf 140202833862815) (lf 2007253))) (node (node (node (lf 92919001325701) (lf 141304224555201) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416805) (lf 2064508) (lf 59926672416805) (lf 59926672416805)) (lf 181426532859980) (lf 135805726941351)) (node (node (lf 47830433718291) (lf 3211559) (lf 47830433718291) (lf 47830433718291)) (lf 132503030833297) (lf 102762974726248130400632900) (lf 59930162339885)) (node (node (lf 14966579351) (lf 3293515) (lf 14966579351) (lf 14966579351)) (lf 94905178124558541550665754) (lf 14967070875) (lf 141303419314353)) (node (node (lf 100617059377319) (lf 3457393) (lf 100617059377319) (lf 100617059377319)) (lf 106115288670369) (lf 141302345490653) (lf 8389615723))) (node (node (node (lf 9887797121270329483268) (lf 3449251) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488437388) (lf 14832771277) (lf 62129454227529)) (node (node (lf 819742003801809042) (lf 3440941) (lf 819742003801809042) (lf 819742003801809042)) (lf 1532083) (lf 103367511432038939215151174) (lf 139104127590573)) (node (node (lf 53330676293657) (lf 3408215) (lf 53330676293657) (lf 53330676293657)) (lf 8389140541) (lf 8389402717) (lf 1007715)) (node (node (lf 26940786647049) (lf 3506557) (lf 26940786647049) (lf 26940786647049)) (lf 55531042086981) (lf 9445746396616225063072) (lf 16846119099)))) (node (node (node (node (lf 1089541) (lf 9335178535360133824700) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 131952938975276) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023060679) (lf 107598678058756990325784612)) (node (node (lf 10805715085) (lf 3457297) (lf 10805715085) (lf 10805715085)) (lf 26941189365801) (lf 12396716465226405969936) (lf 1925227)) (node (node (lf 3959644179) (lf 3277117) (lf 3959644179) (lf 3959644179)) (lf 93696104730988573316399126) (lf 48934106505241) (lf 140203907735787)) (node (node (lf 55528088969251) (lf 3309923) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956087) (lf 69825498701911) (lf 1859763))) (node (node (node (lf 1122313) (lf 1153061709118619870) (lf 1122313) (lf 1122313)) (node (lf 10994736881380318601250) (lf 123159530176596) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 119310502125765) (lf 108203214782563847118798886)) (node (node (lf 10403111059) (lf 3326235) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 5704933395) (lf 62129722712109)) (node (node (lf 2080595991) (lf 3211591) (lf 2080595991) (lf 2080595991)) (lf 12416639145) (lf 1008925627771322520) (lf 13577312605488510992432)) (node (node (lf 1368103) (lf 3457387) (lf 1368103) (lf 1368103)) (lf 35738356260897) (lf 1144037465621479582) (lf 8523800631))) (node (node (node (lf 110512261243017) (lf 1157564758318907584) (lf 110512261243017) (lf 110512261243017)) (lf 59926403915789) (lf 15705260236) (lf 9076870068535266394278)) (node (node (lf 47832446984211) (lf 3375401) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607889) (lf 12544308438262509879364) (lf 139104396091627)) (node (node (lf 4362346527) (lf 3178833) (lf 4362346527) (lf 4362346527)) (lf 1126003273486385306) (lf 1810525) (lf 9445818464107209818288)) (node (node (lf 100067236446375) (lf 3359091) (lf 100067236446375) (lf 100067236446375)) (lf 1153027620096901296) (lf 141302345490593) (lf 8523833435))) (node (node (node (lf 112161729912964) (lf 3522821) (lf 112161729912964) (lf 112161729912964)) (lf 4228259887) (lf 13758931085) (lf 13282160193960349040712)) (node (node (lf 31337759301641) (lf 3457327) (lf 31337759301641) (lf 31337759301641)) (lf 12550824083) (lf 103367511432038389123694614) (lf 8855504637150434525356)) (node (node (lf 123708011454623) (lf 3539287) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187757) (lf 123709890978005) (lf 811059)) (node (node (lf 57728186064937) (lf 3408255) (lf 57728186064937) (lf 57728186064937)) (lf 11953940561512800755716) (lf 6778806307) (lf 14020088513050675347516)))) (node (node (node (node (lf 4630618117) (lf 69826975096895) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034107016) (lf 109963377180726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1646665) (lf 130307497681061)) (node (node (lf 11879456905) (lf 3227927) (lf 11879456905) (lf 11879456905)) (lf 62126769446959) (lf 132506252353741) (lf 7449960491)) (node (node (lf 120409073868947) (lf 3375425) (lf 120409073868947) (lf 120409073868947)) (lf 828762948696850582) (lf 53332287234073) (lf 140203907735727)) (node (node (lf 55528088969221) (lf 3457381) (lf 55528088969221) (lf 55528088969221)) (lf 34638576148511) (lf 69825364418591) (lf 8389566565))) (node (node (node (lf 40134925950981) (lf 141304359002353) (lf 40134925950981) (lf 40134925950981)) (node (lf 128654538801323) (lf 131955757547606) (lf 128654538801323) (lf 128654538801323)) (lf 128106595147913) (lf 108203214782563297027211302)) (node (node (lf 1745043) (lf 3490077) (lf 1745043) (lf 1745043)) (lf 106114751783081) (lf 14698586323) (lf 68727060930661)) (node (node (lf 6375596055) (lf 3408201) (lf 6375596055) (lf 6375596055)) (lf 12953526441) (lf 6107586587) (lf 13577312604388730732592)) (node (node (lf 56628003282983) (lf 3211631) (lf 56628003282983) (lf 56628003282983)) (lf 35738222010401) (lf 53332689952801) (lf 17114783975))) (node (node (node (lf 1155085) (lf 3227907) (lf 1155085) (lf 1155085)) (lf 97318390292645) (lf 7315529805) (lf 9076870067985174806694)) (node (node (lf 100615582834835) (lf 3506473) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 14832836821) (lf 139104127639725)) (node (node (lf 2214797329) (lf 3342673) (lf 2214797329) (lf 2214797329)) (lf 35738222026797) (lf 68725718605909) (lf 1007733)) (node (node (lf 26940786663461) (lf 3449251) (lf 26940786663461) (lf 26940786663461)) (lf 9445602263833815416992) (lf 123709890896033) (lf 17114833147))) (node (node (node (lf 1433759) (lf 3227913) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 8707854109071898083468) (lf 132506789404873)) (node (node (lf 10330428900450345598984) (lf 3227955) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1515685) (lf 9076798002144061571270) (lf 62129856929895)) (node (node (lf 123708011454609) (lf 3244383) (lf 123708011454609) (lf 123708011454609)) (lf 139100906021037) (lf 139103322218709) (lf 2056437)) (node (node (lf 89464347826477860678582308) (lf 3539327) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125908377215173) (lf 15504023779) (lf 14020088509751603462204)))) (node (node (node (node (lf 11074084997) (lf 14093884496544902398014) (lf 11074084997) (lf 11074084997)) (node (lf 58826892337187) (lf 1490998) (lf 58826892337187) (lf 58826892337187)) (lf 44535120437257) (lf 9003056068993060733092)) (node (node (lf 7674638256168252833928) (lf 3408153) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 132505178546321) (lf 16846266603)) (node (node (lf 1279055281669750796) (lf 3506497) (lf 1279055281669750796) (lf 1279055281669750796)) (lf 1107986675685179542) (lf 123709622509721) (lf 1080995317913796782)) (node (node (lf 125905692598437) (lf 3408231) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672815) (lf 140202833862875) (lf 16980549845))) (node (node (node (lf 40134926082057) (lf 141304358904001) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131661) (lf 139653010145376) (lf 26941055131661) (lf 26941055131661)) (lf 8560262138234951729288) (lf 128108608413863)) (node (node (lf 116558434287748) (lf 3391779) (lf 116558434287748) (lf 116558434287748)) (lf 97318390276241) (lf 14698569875) (lf 68727060930605)) (node (node (lf 10805829783) (lf 3162443) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 16846135515) (lf 132507192107185)) (node (node (lf 56628540203047) (lf 3342703) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238779502624) (lf 12986944728738332016672) (lf 16577781943))) (node (node (node (lf 42334217707533) (lf 3326211) (lf 42334217707533) (lf 42334217707533)) (lf 8707709976289488486564) (lf 5167947789) (lf 57731273498665)) (node (node (lf 100615985488019) (lf 3309867) (lf 100615985488019) (lf 100615985488019)) (lf 3959840803) (lf 1761367) (lf 139104396091597)) (node (node (lf 6509830161) (lf 3473749) (lf 6509830161) (lf 6509830161)) (lf 68723570860077) (lf 68725987057749) (lf 1007735)) (node (node (lf 26940786663433) (lf 3391869) (lf 26940786663433) (lf 26940786663433)) (lf 42336097181701) (lf 8302034753247350751392) (lf 17114816747))) (node (node (node (lf 3288473613) (lf 3244301) (lf 3288473613) (lf 3288473613)) (lf 91277957943850287122169894) (lf 62128917192781) (lf 132506789388457)) (node (node (lf 84628054252200188107210760) (lf 3473719) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1499191) (lf 9076798002144061472918) (lf 62129856897071)) (node (node (lf 1008911880453030032) (lf 3342687) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 16980091053) (lf 1135030266232520916) (lf 2056439)) (node (node (lf 89464347826477860678565896) (lf 123155503644696) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125908377182341) (lf 1876069) (lf 139105067180221))))) (node (node (node (node (node (lf 141839281831940) (lf 9445872513900345131196) (lf 141839281831940) (lf 141839281831940)) (node (lf 128104984289447) (lf 109962706092076) (lf 128104984289447) (lf 128104984289447)) (lf 179226167279687) (lf 107598678076773038304280644)) (node (node (lf 5436088337) (lf 3260687) (lf 5436088337) (lf 5436088337)) (lf 16040452267) (lf 62127843385361) (lf 1049465172316979368)) (node (node (lf 7969822190145161576584) (lf 3440955) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 93696104730989123407855638) (lf 48934106603545) (lf 13503521126143666995246)) (node (node (lf 87650737709102135901454371) (lf 3490145) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956091) (lf 53332690034775) (lf 2056403))) (node (node (node (lf 1351813) (lf 141304358887647) (lf 1351813) (lf 1351813)) (node (lf 10994520702001000833058) (lf 1572928) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 99135754527523827993837576) (lf 61029942616103)) (node (node (lf 1269907) (lf 3195163) (lf 1269907) (lf 1269907)) (lf 62125695639569) (lf 1728595) (lf 1941613)) (node (node (lf 2214846487) (lf 3227973) (lf 2214846487) (lf 2214846487)) (lf 31339772715033) (lf 1008925627905638552) (lf 62129856716849)) (node (node (lf 15369347237) (lf 3228009) (lf 15369347237) (lf 15369347237)) (lf 1581121) (lf 140202699612375) (lf 2023543))) (node (node (node (lf 110512261111941) (lf 141303419248833) (lf 110512261111941) (lf 110512261111941)) (node (lf 59927477755949) (lf 2080894) (lf 59927477755949) (lf 59927477755949)) (lf 1794253) (lf 131407143297191)) (node (node (lf 30238650343447) (lf 3227943) (lf 30238650343447) (lf 30238650343447)) (lf 106114751733905) (lf 12544200349672429731908) (lf 68726792233005)) (node (node (lf 999887088878043286) (lf 3342667) (lf 999887088878043286) (lf 999887088878043286)) (lf 846779546229620890) (lf 14698569883) (lf 9445818464107210014928)) (node (node (lf 127005338443943) (lf 3482023) (lf 127005338443943) (lf 127005338443943)) (lf 141300197695665) (lf 123710025212065) (lf 8389615707))) (node (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (lf 1433647) (lf 15906513101) (lf 62129454227497)) (node (node (lf 963857191877664914) (lf 3457325) (lf 963857191877664914) (lf 963857191877664914)) (lf 1466515) (lf 103367511432038939215151126) (lf 130307497500845)) (node (node (lf 53330676293649) (lf 3424599) (lf 53330676293649) (lf 53330676293649)) (lf 8389107757) (lf 68725718556749) (lf 1007699)) (node (node (lf 57728185999397) (lf 3539325) (lf 57728185999397) (lf 57728185999397)) (lf 46734412128261) (lf 1859683) (lf 9372081034554964132026)))) (node (node (node (node (lf 872488965) (lf 9445872510601273245884) (lf 872488965) (lf 872488965)) (node (lf 8560081976655523119240) (lf 1409068) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14362935495) (lf 107598678076771388835266596)) (node (node (lf 11879456909) (lf 3490065) (lf 11879456909) (lf 11879456909)) (lf 35737416622125) (lf 12396716473473078755344) (lf 7449976939)) (node (node (lf 6107389979) (lf 3277119) (lf 6107389979) (lf 6107389979)) (lf 101717107859607) (lf 53332287332425) (lf 132507192090799)) (node (node (lf 55528357404707) (lf 3375461) (lf 55528357404707) (lf 55528357404707)) (lf 69823350956079) (lf 53332690001951) (lf 1728691))) (node (node (node (lf 13745036271621) (lf 1153061709118554334) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816082665643) (lf 1736788) (lf 102816082665643) (lf 102816082665643)) (lf 119311039013063) (lf 108202919607636519910162470)) (node (node (lf 14161207443) (lf 3375389) (lf 14161207443) (lf 14161207443)) (lf 91882494649641645491191824) (lf 6107619411) (lf 68726792478821)) (node (node (lf 4228112411) (lf 3227975) (lf 4228112411) (lf 4228112411)) (lf 12416639129) (lf 1794139) (lf 111225344864161882050265136)) (node (node (lf 30239321546787) (lf 3506539) (lf 30239321546787) (lf 30239321546787)) (lf 35738356228145) (lf 1144036915530088606) (lf 7986798679))) (node (node (node (lf 756688309946753156) (lf 1157563658807279808) (lf 756688309946753156) (lf 756688309946753156)) (lf 90673421238059478307651620) (lf 1679437) (lf 8781695141208057757862)) (node (node (lf 47832447049751) (lf 3408169) (lf 47832447049751) (lf 47832447049751)) (lf 7084346957107568115856) (lf 12544308438262711230532) (lf 132507057873069)) (node (node (lf 35736342749209) (lf 3211601) (lf 35736342749209) (lf 35736342749209)) (lf 9224218816401005428890) (lf 53332555817045) (lf 9445818464106941382832)) (node (node (lf 126455515512999) (lf 3391859) (lf 126455515512999) (lf 126455515512999)) (lf 1153027620096901280) (lf 123709890961617) (lf 8523833403))) (node (node (node (lf 148437157003280) (lf 3547567) (lf 148437157003280) (lf 148437157003280)) (lf 7449485359) (lf 15906611405) (lf 132506789404901)) (node (node (lf 48929945346057) (lf 3178801) (lf 48929945346057) (lf 48929945346057)) (lf 12685090995) (lf 119311441748119) (lf 9298240007368015970476)) (node (node (lf 106113677861009) (lf 3359067) (lf 106113677861009) (lf 106113677861009)) (lf 139101174472891) (lf 139103322218715) (lf 679987)) (node (node (lf 57727649128457) (lf 3441023) (lf 57727649128457) (lf 57727649128457)) (lf 117111747322053) (lf 7181492323) (lf 14020088513050675216444)))) (node (node (node (node (lf 4630814725) (lf 69826438225983) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 117659958689846) (lf 1400875) (lf 1400875)) (lf 44535120453701) (lf 9003074085041039229124)) (node (node (lf 14026940553) (lf 3277079) (lf 14026940553) (lf 14026940553)) (lf 35737416605737) (lf 132505178579089) (lf 109412288176133265261609002)) (node (node (lf 102265185853586) (lf 3408193) (lf 102265185853586) (lf 102265185853586)) (lf 1107986675685277862) (lf 123709622509781) (lf 140203773485287)) (node (node (lf 55528357404677) (lf 3506533) (lf 55528357404677) (lf 55528357404677)) (lf 69823216705591) (lf 12913153249393756520478) (lf 8389566549))) (node (node (node (lf 22541666230281) (lf 141304359002337) (lf 22541666230281) (lf 22541666230281)) (node (lf 128655344124075) (lf 1753174) (lf 128655344124075) (lf 128655344124075)) (lf 8560262142083443769540) (lf 131407277777123)) (node (node (lf 1253509) (lf 3522845) (lf 1253509) (lf 1253509)) (lf 132503030849705) (lf 14295916691) (lf 62129722662989)) (node (node (lf 6375858207) (lf 3424585) (lf 6375858207) (lf 6375858207)) (lf 12953526425) (lf 104576584825608357357961242) (lf 132507192107241)) (node (node (lf 56628540153895) (lf 3244399) (lf 56628540153895) (lf 56628540153895)) (lf 96716463925156082222497824) (lf 12986944728738600517712) (lf 17114783959))) (node (node (node (lf 1140957189) (lf 3252619) (lf 1140957189) (lf 1140957189)) (lf 103915728511141) (lf 5436448781) (lf 1908841)) (node (node (lf 100615985504407) (lf 3522857) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 14564368581) (lf 139104396091621)) (node (node (lf 4362346521) (lf 3375445) (lf 4362346521) (lf 4362346521)) (lf 4362575931) (lf 6241869909) (lf 958563)) (node (node (lf 22542605918217) (lf 3187075) (lf 22542605918217) (lf 22542605918217)) (lf 1613893) (lf 141302345441489) (lf 16980599019))) (node (node (node (lf 11678236816) (lf 3326217) (lf 11678236816) (lf 11678236816)) (lf 4228243495) (lf 1712209) (lf 132506789404841)) (node (node (lf 10330573015638421454856) (lf 3359031) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1548453) (lf 8191327264458147414166) (lf 69826572574827)) (node (node (lf 864779649745617040) (lf 3277151) (lf 864779649745617040) (lf 864779649745617040)) (lf 12953559213) (lf 139103322218701) (lf 2007267)) (node (node (lf 89464347790445215167578120) (lf 92369177608216) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 125907571875973) (lf 15772459235) (lf 141304224768237)))) (node (node (node (node (lf 13221568645) (lf 14093884496544365527102) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 109963645616186) (lf 58827831877675) (lf 58827831877675)) (lf 57729259970569) (lf 9003074083391570215076)) (node (node (lf 1204243) (lf 3424537) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 132506252353681) (lf 15906726059)) (node (node (lf 1279072873855795212) (lf 3522881) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 1107986125593821334) (lf 119311441666201) (lf 1144046262788374702)) (node (node (lf 11342749829) (lf 3424615) (lf 11342749829) (lf 11342749829)) (lf 69823216672799) (lf 123710025195679) (lf 2072821))) (node (node (node (lf 9740205143287027277828) (lf 141304358772929) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926403964965) (lf 1867876) (lf 59926403964965) (lf 59926403964965)) (lf 8560262142083443769480) (lf 131407143526567)) (node (node (lf 1237015) (lf 3457315) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 981902380739747986) (lf 62129722466349)) (node (node (lf 14966595743) (lf 3195211) (lf 14966595743) (lf 14966595743)) (lf 34638576115739) (lf 14832853147) (lf 141303419363561)) (node (node (lf 10846928735012546469922) (lf 3375473) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 11806208975238511067168) (lf 12986944727638820388896) (lf 16577650871))) (node (node (node (lf 3020005381) (lf 3350935) (lf 3020005381) (lf 3020005381)) (lf 8707655931444491223180) (lf 7315496973) (lf 62129454243913)) (node (node (lf 118208171532435) (lf 3326251) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 52232775721031) (lf 139104396091565)) (node (node (lf 6510092321) (lf 3490133) (lf 6510092321) (lf 6510092321)) (lf 8389107771) (lf 6510321749) (lf 974947)) (node (node (lf 57727649128487) (lf 3416479) (lf 57727649128487) (lf 57727649128487)) (lf 55531042054213) (lf 9445746397716005191840) (lf 17114816731))) (node (node (node (lf 5435957261) (lf 3326221) (lf 5435957261) (lf 5435957261)) (lf 11879702699) (lf 53331750395921) (lf 128108474212521)) (node (node (lf 10330573028833030774792) (lf 3506487) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 34638441930791) (lf 9076798001593970114710) (lf 69826572574767)) (node (node (lf 2617548835) (lf 3375457) (lf 2617548835) (lf 2617548835)) (lf 1135012671898730668) (lf 1135030266232520908) (lf 2023651)) (node (node (lf 97318121824421) (lf 1245208) (lf 97318121824421) (lf 97318121824421)) (lf 954875284611965060) (lf 57731139264581) (lf 141304224653533))))) (node (node (node (node (node (lf 1204357) (lf 9445872513900345000124) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 117659287601196) (lf 128105521160359) (lf 128105521160359)) (lf 179227241021511) (lf 107598678076773038304280612)) (node (node (lf 5436219409) (lf 3293455) (lf 5436219409) (lf 5436219409)) (lf 16040452263) (lf 62128917192721) (lf 1080992019110232232)) (node (node (lf 1269787) (lf 3473723) (lf 1269787) (lf 1269787)) (lf 93696104703966975552176150) (lf 53332287348809) (lf 13503584176538450182190)) (node (node (lf 1351717) (lf 3514795) (lf 1351717) (lf 1351717)) (lf 35738356211759) (lf 69825498701915) (lf 2056371))) (node (node (node (lf 1613957) (lf 9445881521099734106334) (lf 1613957) (lf 1613957)) (node (lf 10994736874783114616866) (lf 1638472) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 99135754527527676485877768) (lf 61029808136231)) (node (node (lf 1466515) (lf 3244315) (lf 1466515) (lf 1466515)) (lf 62126769446929) (lf 5839167571) (lf 62129722712165)) (node (node (lf 4228128799) (lf 3342661) (lf 4228128799) (lf 4228128799)) (lf 35737953443865) (lf 977398781112287384) (lf 62129722499121)) (node (node (lf 15369281669) (lf 3359083) (lf 15369281669) (lf 15369281669)) (lf 35738356260921) (lf 140202699579551) (lf 8523800679))) (node (node (node (lf 110511187435657) (lf 1157564759124345056) (lf 110511187435657) (lf 110511187435657)) (lf 59926672416781) (lf 1925325) (lf 135805189808295)) (node (node (lf 47830836387863) (lf 3309863) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607913) (lf 12544308438262711230546) (lf 110016382146554406048989228)) (node (node (lf 1318945) (lf 3440973) (lf 1318945) (lf 1318945)) (lf 1126003273486450858) (lf 16846119067) (lf 9445818464107210014896)) (node (node (lf 127005875314855) (lf 3506545) (lf 127005875314855) (lf 127005875314855)) (lf 141300197695649) (lf 123710025179297) (lf 8389615675))) (node (node (node (lf 112709673787525) (lf 3490053) (lf 112709673787525) (lf 112709673787525)) (lf 3288719403) (lf 14832738501) (lf 57731139051561)) (node (node (lf 1253401) (lf 3522861) (lf 1253401) (lf 1253401)) (lf 12550856883) (lf 103367511405016791359471638) (lf 139104127393965)) (node (node (lf 106113677910169) (lf 3473751) (lf 106113677910169) (lf 106113677910169)) (lf 11658900736126696767532) (lf 6241820749) (lf 1007667)) (node (node (lf 57727112224777) (lf 3359103) (lf 57727112224777) (lf 57727112224777)) (lf 55531042021381) (lf 6913040483) (lf 2072701)))) (node (node (node (node (lf 2483101701) (lf 2089087) (lf 2483101701) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 138550008840236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15436677319) (lf 107598678076773038304034852)) (node (node (lf 14026940557) (lf 3358995) (lf 14026940557) (lf 14026940557)) (lf 35737416622121) (lf 123709085556937) (lf 7315742763)) (node (node (lf 50029859659795) (lf 3326271) (lf 50029859659795) (lf 50029859659795)) (lf 100617327796375) (lf 53332287332377) (lf 140203907735783)) (node (node (lf 24741763391493) (lf 3391845) (lf 24741763391493) (lf 24741763391493)) (lf 69823350956063) (lf 69825498701855) (lf 9224480056518695862450))) (node (node (node (lf 22541666164741) (lf 1153061708850118878) (lf 22541666164741) (lf 22541666164741)) (node (lf 129205167038635) (lf 123159664394326) (lf 129205167038635) (lf 129205167038635)) (lf 128107668906183) (lf 108203214755541699262988326)) (node (node (lf 14161240211) (lf 3391773) (lf 14161240211) (lf 14161240211)) (lf 106114751783085) (lf 5839151123) (lf 59930565189677)) (node (node (lf 6375596059) (lf 3342663) (lf 6375596059) (lf 6375596059)) (lf 106115288719529) (lf 6376104027) (lf 13577312605488510795824)) (node (node (lf 56627600613411) (lf 3539307) (lf 56627600613411) (lf 56627600613411)) (lf 35738356228129) (lf 1843297) (lf 7986798647))) (node (node (node (lf 900803498022609028) (lf 3187075) (lf 900803498022609028) (lf 900803498022609028)) (lf 90673421238059478307651596) (lf 5436448837) (lf 9076843046387410583718)) (node (node (lf 10256777031044749778962) (lf 3424553) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 8855234388183685070992) (lf 119311307530437) (lf 139104127639781)) (node (node (lf 53328528793625) (lf 3244369) (lf 53328528793625) (lf 53328528793625)) (lf 1126002723126591642) (lf 68725987057755) (lf 9445818463007429755056)) (node (node (lf 126456052433063) (lf 3539315) (lf 126456052433063) (lf 126456052433063)) (lf 1153027620096835744) (lf 141302345474265) (lf 8255266875))) (node (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 14832738445) (lf 128108608659657)) (node (node (lf 48930482233353) (lf 3309873) (lf 48930482233353) (lf 48930482233353)) (lf 12685090981) (lf 122610110881943) (lf 9298226494919463764140)) (node (node (lf 123705863905425) (lf 3162463) (lf 123705863905425) (lf 123705863905425)) (lf 12685107373) (lf 139103053766869) (lf 111830139851395718072385586)) (node (node (lf 57728185999369) (lf 3473791) (lf 57728185999369) (lf 57728185999369)) (lf 125907840344261) (lf 6913024035) (lf 14020088513050138345532)))) (node (node (node (node (lf 9592613182895642705925) (lf 14093884496544902529118) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 32438747504683) (lf 126456051843126) (lf 32438747504683) (lf 32438747504683)) (lf 57729796874311) (lf 9003074085041039229092)) (node (node (lf 11879587985) (lf 3326231) (lf 11879587985) (lf 11879587985)) (lf 26941055115281) (lf 132506252353737) (lf 16040960235)) (node (node (lf 119857371898002) (lf 3440961) (lf 119857371898002) (lf 119857371898002)) (lf 1107986675685277846) (lf 119311441764553) (lf 140203773485231)) (node (node (lf 11611218085) (lf 3539301) (lf 11611218085) (lf 11611218085)) (lf 69823216705583) (lf 12913288357382577635358) (lf 7852564565))) (node (node (node (lf 40133852274697) (lf 141304359002305) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 138552827412566) (lf 1417261) (lf 1417261)) (lf 7969930299079227113608) (lf 128108608643271)) (node (node (lf 1745049) (lf 3522847) (lf 1745049) (lf 1745049)) (lf 132504104607919) (lf 14698602707) (lf 62129722662957)) (node (node (lf 86441664369572614550798358) (lf 3457353) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115288604825) (lf 14967087323) (lf 141303419363565)) (node (node (lf 30239724199971) (lf 3285391) (lf 30239724199971) (lf 30239724199971)) (lf 11806208975238779568176) (lf 106389051217826615441096736) (lf 17114783927))) (node (node (node (lf 24740152582149) (lf 3285391) (lf 24740152582149) (lf 24740152582149)) (lf 130304007577765) (lf 6241755205) (lf 62129454243941)) (node (node (lf 118208171548823) (lf 3195179) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 14832804037) (lf 132507057823949)) (node (node (lf 6509830169) (lf 3391829) (lf 6509830169) (lf 6509830169)) (lf 68723839311931) (lf 8389369947) (lf 958547)) (node (node (lf 57727112241189) (lf 3219847) (lf 57727112241189) (lf 57727112241189)) (lf 46734412161093) (lf 141302345375905) (lf 16980599003))) (node (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 53331750395977) (lf 128108608430249)) (node (node (lf 10330573028833030774806) (lf 3408183) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 2007229) (lf 9076798002144061571222) (lf 62129856929839)) (node (node (lf 1008894837821472912) (lf 3293535) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 16980123837) (lf 139103053717709) (lf 2007251)) (node (node (lf 89464347826474012186542088) (lf 116558433779736) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125908377247941) (lf 15772475619) (lf 141304224768221)))) (node (node (node (node (lf 1155205) (lf 14093884494345342271550) (lf 1155205) (lf 1155205)) (node (lf 58827026554915) (lf 117660227125306) (lf 58827026554915) (lf 58827026554915)) (lf 48933703852041) (lf 9003074085041038983332)) (node (node (lf 1812127763) (lf 3473689) (lf 1812127763) (lf 1812127763)) (lf 62125695672337) (lf 1008921229187940496) (lf 16846282987)) (node (node (lf 1279072875734892570) (lf 3547567) (lf 1279072875734892570) (lf 1279072875734892570)) (lf 1515577) (lf 123709622493385) (lf 1144045712696983726)) (node (node (lf 15369314469) (lf 3457383) (lf 15369314469) (lf 15369314469)) (lf 96114251527134608856825886) (lf 140202833862871) (lf 16443547861))) (node (node (node (lf 9740205152083120300036) (lf 141304224686305) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 33538393350181) (lf 1884262) (lf 33538393350181) (lf 33538393350181)) (lf 8560262142083443753096) (lf 127008828350631)) (node (node (lf 17044108140563) (lf 3506467) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766673) (lf 1744981) (lf 68726792429645)) (node (node (lf 10671579287) (lf 3244363) (lf 10671579287) (lf 10671579287)) (lf 34638576050203) (lf 14967070931) (lf 132507192074449)) (node (node (lf 10847144907794660253730) (lf 3408241) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 11806208974138999439392) (lf 123710025212121) (lf 2056315))) (node (node (node (lf 42334217674757) (lf 3391749) (lf 42334217674757) (lf 42334217674757)) (lf 8707709976289488486540) (lf 100344827939109294114897932) (lf 62129454243881)) (node (node (lf 118209782145171) (lf 3375405) (lf 118209782145171) (lf 118209782145171)) (lf 11289668611578869858322) (lf 47834326425623) (lf 132507057627309)) (node (node (lf 35736342700049) (lf 3539285) (lf 35736342700049) (lf 35736342700049)) (lf 4362575917) (lf 68725987057741) (lf 974931)) (node (node (lf 57728185999399) (lf 3441021) (lf 57728185999399) (lf 57728185999399)) (lf 46734143692805) (lf 9445746397716005126304) (lf 17114816699))) (node (node (node (lf 2214731785) (lf 3162383) (lf 2214731785) (lf 2214731785)) (lf 11879702695) (lf 62127843418129) (lf 132506789159081)) (node (node (lf 10805780631) (lf 3522871) (lf 10805780631) (lf 10805780631)) (lf 34638307581975) (lf 1777753) (lf 69826438324327)) (node (node (lf 3422855203) (lf 3408225) (lf 3422855203) (lf 3422855203)) (lf 35738356244535) (lf 1135028616763703500) (lf 2023635)) (node (node (lf 92919941079177) (lf 94569274638376) (lf 92919941079177) (lf 92919941079177)) (lf 1026937276964839556) (lf 59930430971973) (lf 141304224653501))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x291e05880b50011 0xfcc26c4a4993fa 0x15442c285b89497 0x11ec2b085bc949b) (w 0x6ec37d862a8ac3 0x13143ab84cc949f 0x32428484e6898b 0x1dac18144cd8f62)) (q (w 0x6d419087578c56 0x294e0ce800894a3 0x23b643f89d511d9 0x1d3252ac56d0895) (w 0x201252bc49d0592 0x274449f4a5986ee 0x296e002844310a6 0x29762b685750895))) (q (q (w 0x245452fc9dd12ad 0x15bc2bb844a94c3 0x2476436891c8aef 0x214a531c9c51325) (w 0x21ec429c00510aa 0x48408f80630216 0x21444eb888090ab 0x42443dc00500da)) (q (w 0x48408f805d0216 0x299e4e9891694cb 0x23d2534c0070351 0x29b64898a6b93d2) (w 0xa540da83b50606 0x2662537c7af0642 0x29ce4c68a7193d2 0x6440da86070c56)))) (q (q (q (w 0xf2a53ac7af0bce 0x12742ef4a778666 0x29ee4ee89da94f3 0xee43f68a7d922a) (w 0x2a064ee891494ff 0x29fa541ca7d0771 0x8d412f4a7f82c6 0x2a1e434895c950b)) (q (w 0x185a530ca61098d 0x16e2544c6d9034a 0x21744444a8b8ac6 0x2a36497888980da) (w 0x1ebc315876b060d 0x21fc4ea886e951f 0x1dba548c06d007e 0x15a43f649cb9396))) (q (q (w 0x2a564f489d89527 0x13ca54bc9dd1135 0x23c3a74a998962 0x23e36c82c304c6) (w 0x18aa54dc9e91225 0x1d543a88a9d836a 0x27b44e98964953f 0x23e64e988f89543)) (q (w 0x12c427b4aa393da 0x2a9e0d38008954b 0x16e2554c155077d 0x2ac0714aab8b16) (w 0xb940044aad827e 0x17cc338864a955f 0x2ace3ec878e9563 0x2ad64ce89d313d9))))) (q (q (q (q (w 0x279a55bc3270779 0x5742dc4ab993d2 0x21b447f4abb8aba 0x26764e9899c91ff) (w 0x224f3ca9b13cd 0x2ae44de4a9b8166 0x2afe3958817157b 0x25fa560ca7b137d)) (q (w 0x276e4ed8ac393ba 0x261c4c24ac58b72 0xefa563c91b130b 0x1f4c4024ac994fa) (w 0x1e24267861a9597 0x2b364eb893c899f 0x2b3e03684431102 0x23d647a89e91131))) (q (q (w 0x26f2568c3951035 0x50408b4ad393d2 0x2b5e53588ca95ab 0x25f256cc78b0c35) (w 0xdfc5374adb9572 0x2b7e4f383ba95bb 0x28e2570c2c70e99 0x2dc516417182e2)) (q (w 0x2b960168a4895c7 0x1d24c8c9d31321 0x148c51c4ae782ce 0x2ba633f8a408a47) (w 0x1872540ca81115d 0x275c46b4aeb87de 0x66c33e820c91af 0x1e64371880495db)))) (q (q (q (w 0x2bc6458812095df 0x822579c1971419 0x2bd615c81970666 0x16f4561cac312ad) (w 0x23864ee88e095ef 0x13da452c9d71149 0x2c45534af98f6a 0x2bf625384c895f7)) (q (w 0x201440687d50aed 0x218e431898095ff 0x10f421d846107fd 0x2c0e36e88049603) (w 0x26fc4c7c9dd131d 0x2c1e399860f160b 0x2392584c2b300e9 0x2c2e4f088e5938a))) (q (q (w 0x48445ac86d1169 0x261c4f14b0d92be 0xc4c3c0831a961f 0xae40cb82128637) (w 0x264c4e2895a9623 0x1e7c1f9861a9627 0x2c5e4e289e0962b 0x2c2e1288b0b0fd5)) (q (w 0xc5c58cc77b0691 0x25644e988b09637 0x2c7e3228830963b 0x1fb2590c7650fd9) (w 0x29cc3174b238f8e 0x1f0436087ea964b 0x102c3dc84f8964f 0x2cae3ef834e9653)))))) (q (q (q (q (q (w 0x20a2596c37f0769 0x1f4c4014b2f8e1e 0x1e741bd82f89663 0x11a423388029667) (w 0x65c15e8212966b 0x178c09e8174966f 0x1b5430b4b398bb2 0x2cf635287489677)) (q (w 0x185a457c9dd115d 0x185259fc1a50dc6 0x2b4c4cc4b418be6 0x2b4e2ad85bc9333) (w 0x206c5a1cab913b1 0x2d1e3eb844a968b 0x1dc44034b498faa 0x2d363ce8a429697))) (q (q (w 0x206a5a7c1390691 0x21744a24b518b16 0x2d4e3c284f690bb 0x2d562cf87b51055) (w 0x1edc18b4b57906a 0x21a643488b296b3 0x110a459c36f0691 0x102c27e4b5b927a)) (q (w 0x2b2e41b8aca96bb 0x202a5afc7bd062d 0x1be43944b618f06 0x2d961f9861496c7) (w 0xd1a588c3331621 0x1d9c3f64b67845a 0x2dae25284f696d3 0x202640487731019)))) (q (q (q (w 0x20363d583950609 0x277c4acc9d312b1 0x1d843b3881a96db 0x2dc63e6834096df) (w 0x207640f875b1039 0x28fc2f387a70c55 0x139240fc1ab038e 0x1fc1de4b73894e)) (q (w 0x1bc0bd4b758102 0x197c528417982f2 0x5ee3d5838b0df2 0x201c36586db168d) (w 0x1f043f54a519012 0xd242a18830968f 0x104433b840c96ef 0xa9c243873296f3))) (q (q (w 0x213c49d844296f7 0x24ec4ea8920909f 0xa0403a493b87d6 0xadc03a4b7d812e) (w 0x1f4c5974b7f8596 0x2e0e15a80749703 0x24025c2ca6b13b1 0x12dc2794a95952a)) (q (w 0x17dc3244b878b32 0x1b2c3a24b898e12 0x17625c6c70b1717 0xfdc2254b8f8b32) (w 0x13643ea87d707ef 0xfcc337861a9723 0xddc5654b938be6 0x2e463c28b909597))))) (q (q (q (q (w 0x4f45cac09700e9 0x22144db890c972f 0xe8e03683a3121b 0x2e661b482e305f1) (w 0xf425cdc7a1066a 0x2e760b682c5066e 0x2e7e052853d022d 0xd225d0c69d0895)) (q (w 0x27a44b04ba385ce 0x20142338b4892c3 0x19840fb4ba594a2 0x4fc08b4ba7836a) (w 0x2ea61a383450fc6 0x2eae32d81b503e5 0x1faa593c793164d 0xeda5d6c6070ec6))) (q (q (w 0xdfc3f58baf94fa 0x2d143f54bb18f8e 0x2d163e383950f56 0x2ece3d781b50605) (w 0x1ee4205866f0c9d 0x12042134bb58be6 0x8bc1304bb78cd2 0x299c44e4bb986e6)) (q (w 0x2ef61fa861a9777 0x1e0c2fa8a5d1005 0x261c4504a5d8f32 0x2f061418234977f) (w 0x2f0e0d883910605 0x215e22188571281 0x7ea4a0c353076d 0x19fc3a74bc5831e)))) (q (q (q (w 0x2f26163874e978f 0x3f25e5c6710c2d 0x2f3e2888bcd8076 0x2f325e8c3d50989) (w 0xf742624bd382ae 0x2f5e1ee8afc97ab 0x2f522dbc5830b6d 0x1da42644bd58a1a)) (q (w 0x2f525edc60b17b3 0x58c07b4bdd8aba 0x198c3074bdf8a1e 0x179c3024be187ba) (w 0x2f964c788cc97c7 0x227a4abca9712ad 0xee254bc8d1138a 0x24fc2214be782aa))) (q (q (w 0x2fa63e98a44927f 0xc625f5c35517cd 0x152c2624bed81be 0x2fc624085bc97df) (w 0x16f2533ca67119d 0x19b430b4bf3958e 0x67c19982f897eb 0x233e4e988ce97ef)) (q (w 0xc5a5fcca6703f5 0x1e1c3bd8bfb8146 0x2ffe10c8a5a97fb 0x21fa600c1c70629) (w 0x300e036894b13aa 0x18a2432c86511a1 0x301620188d18bce 0x228a440c88100d9))))))) (q (q (q (q (q (q (w 0x274c44e486d90da 0x228e35987ea913b 0x2c3c4504c078f26 0x30262898bd29143) (w 0x2fc2605c37505f1 0x2c5c4c94c0d8a26 0x2c5e0ab85bc9327 0x1b2607c9930c09)) (q (w 0xaa615488ed91da 0xafe15f82af00e9 0xc12608c4030c5d 0x1cca609c0c90f62) (w 0x305e3f58c159582 0x1fc460ccb6d098d 0x160c27e4c1b8f2a 0x2f8e1ee8be2983b))) (q (q (w 0x21ea5d8c3571761 0x2fda60fc0c50182 0x1d942634bf78f42 0xed45368c129843) (w 0x29b6191837f05aa 0x308e3ca855b098d 0x30962f685ef14b5 0xf742648b130c09)) (q (w 0x181a613c4a70a06 0x1d9c3b587f11326 0x26042de4c298f26 0x30b63c486529857) (w 0x30be6118b6d0fd9 0x10c627b843109f9 0x181a618c56f0a91 0x179c32d8bab17ca)))) (q (q (q (w 0x3ec5dd83be97cb 0x2da63ac8b689867 0x1fb24a2c9450885 0x30de3e38c358ac6) (w 0x24400c8101009d 0x64080804c9873 0x1b6c40141018122 0x259261dc77b0ee2)) (q (w 0x55c27285b910c6 0x274443948638192 0x259606080f890e7 0x3e261ec04b0421) (w 0x27444924c3f8192 0x31064ef87e8924b 0x310e3cc81a10c2d 0x1c7a622c6a10465))) (q (q (w 0x15ea623c5f30bea 0x18522bdc581088a 0x120439945818cf2 0x312e25384e69893) (w 0x1862626c75f098d 0x130a30cc61f0eea 0x1fca30fc7ed0eca 0x20b24aec95d161e)) (q (w 0x1c6a416c82f0ef6 0x1e1c34f8315038e 0x1a7e3db882d1056 0x10d2417c2c51611) (w 0x1392584c46708c6 0x14dc2794b0f817a 0x1a5c2254c4f8a72 0x1d343a7846d18a3))))) (q (q (q (q (w 0x31560e1831498a7 0x13ca62bc4a7098d 0x2d4c4154c598816 0x2d4e3da859f0a32) (w 0xd2262dc7c11035 0xd1262ec53b0a7a 0x22121a2c34b0f0e 0x2434036434b936e)) (q (w 0xe7e14882a5073e 0x13ea442c93b0885 0x1fb2486c7b90816 0x1dfc27d493b8f82) (w 0x1be431844f589ea 0x1c5441444fb836a 0x2ac63dc8ab0936f 0x138a62fc6f10ca5))) (q (q (w 0x181220ac5b5082a 0x16445674c6187ba 0x45c1a44c638b26 0x319e36c861898cb) (w 0x31a6231846d0e95 0xd1a635c70b1051 0xb9c3f08c6d845e 0x31c660c87ec98df)) (q (w 0x97a639c59f1061 0x20aa63ac46d08de 0xc5a63bc53b0a6e 0x237263cc7bd01c2) (w 0x26ca42ec44310ba 0x110c382893d13ae 0x31ee3f08346927b 0xac616182b100e9)))) (q (q (q (w 0x17624e5c9e91395 0x31f62cf84970a32 0xc5a58fcb1f0639 0x27a44804c7f81be) (w 0x242648f89089203 0x1ccc37a82a5159d 0x6d40fb4c818e52 0x32161ee84249907)) (q (w 0x25c2428c8510009 0x1654566c443159a 0x1df43b8861c990f 0x1edc3ef88309913) (w 0xd2e1a5806c9917 0x323625380c909c9 0x323e3dc840b0c91 0x18aa648cc210fd9))) (q (q (w 0x325637c8c938bce 0x73a622c2851889 0x1e7c5c94c978506 0x2a263d08a889727) (w 0x2d9a406c2d51019 0x20cc5c64c9985ce 0x2ee63698bb8971b 0x293a618c4b31861)) (q (w 0xb9c58d4a4f8f5e 0x2f863cb8be09637 0x29d2646c5051919 0xd4c56e4a758cb6) (w 0x2dde3f18b7695bb 0x2f4a613c797184d 0x1e5c5ed4bd38a1a 0xe7e151839e97b7)))))) (q (q (q (q (q (w 0x299220ac5070829 0x216c0024a6586b2 0x1642c800490b7 0x5a42cc85f002d) (w 0x218400b485f90ce 0x5e435801690c3 0x1b2433c88300d9 0x221c036486b90fe)) (q (w 0x21fe446808880db 0x282044c88b0111 0x223c05048839122 0x4de45b81368143) (w 0x612443c8bb0309 0x22e40c2488b917a 0x223e45f8184911b 0x9ea0c2c8c10309))) (q (q (w 0x23a413d489191d6 0x22de47882de84f7 0x110a16fc8f305bd 0x252422f44439286) (w 0x117e4a3845e9173 0x17c229ac96d0a69 0x26a434a45f19316 0x22f64d586949177)) (q (w 0x1a5245fc9af0d29 0x26b434a48c1934e 0x23a64e6876e8d2b 0x2823b7c9cf0edd) (w 0x27a444640a193d2 0x9ee4f4827a911b 0x230229ac9e90a69 0x271449b48c193d2)))) (q (q (q (w 0x23c64e2899e91d7 0x222479c9c51385 0x27144454089938a 0x22464e288909117) (w 0x22f245cc9c51171 0x261c4b448bd938a 0x217e4c3885e926f 0x220a43fc98710fd)) (q (w 0x27744814883930e 0x21664ee88589207 0x22ea443c9dd110d 0x277447448bb93ba) (w 0x24d64e9893491d3 0x239a430c9d310c1 0x247c46a48e7923e 0x5e48f801691ab))) (q (q (w 0x61209bc91f026d 0x27544944185923e 0x24a64ea896e923f 0x21e2435c9d510d5) (w 0x275c491487993ae 0x21464eb88509247 0x22da4a1c9d716b5 0x274449648b793ae)) (q (w 0x224e4e88892925b 0x2692462c9d11189 0x274416f494793a2 0x25264bc897685bf) (w 0x124a8c97912a1 0x25e4036400592f2 0x110e4bc844280db 0x21f243ac91110e9))))) (q (q (q (q (w 0x244444b487d9222 0x22ae48888aa912f 0x2372464c9111191 0x244448748dd9222) (w 0x216e488885a921f 0x3232488c7d71861 0xb5456e49698f62 0x25be089800892db)) (q (w 0x1936326877d0ca1 0x272a328c79f0c39 0x1e0458c49778bd6 0x261e2f489ca92f3) (w 0x26a4c5c7df0691 0x1f7c1a3499f8082 0x1f8c4b78348934b 0x269e3cf8a4a92df))) (q (q (w 0x2caa4d4c2eb0011 0x17d43c749ab85ce 0x1ee420749ad8f3e 0x15224d7c4f509ee) (w 0x44e3f181130b32 0xc4c18b87bb0399 0x1c542fb86a28627 0x2716444897a9387)) (q (w 0x273614986a9159d 0x273e2b1815d023d 0x85c181875b0681 0xc0a4e8c2d50362) (w 0x6440fd49d38f56 0x164241887e93ab 0x277603782ce93af 0x864181875d110d)))) (q (q (q (w 0xb5460f81ad0312 0xd45028a1d13a2 0x3dc07e802f0076 0x245c5358901113a) (w 0x27a61dc8913122a 0xec1df8bbb01f9 0xdfc5018a1d052a 0x28160aa89e993d2)) (q (w 0x280e1aa835f1405 0x186c30b846907f9 0xc8419189f4943b 0x1eac3e6881a93eb) (w 0x292e2c1859f148a 0x20d405e880d1489 0x102c52585dd09ea 0x290c51a8a39147e))) (q (q (w 0x14441bf896d144e 0x2ae4535850f0a0a 0xa540aa83bf1226 0x2c6614e873295bb) (w 0x7da595ca8d0811 0x7e25adc1ad0312 0x30c660f81b10516 0x30aa646c2990e65)) (q (w 0x32762408c9b913a 0x327e47e893709cd 0x2032650c3df0989 0x29d2651c0f911ea) (w 0x329637c87970d6e 0x2744653c1ad183d 0xb5453589010606 0x21ea654c035005e)))))))) (q (q (q (q (q (q (q (w 0x1645324cab842e 0xc0c4e88121035a 0x226c5358901115e 0x3132656c2d51132) (w 0x32a42ae8c4d8ea2 0x146407e80f71472 0x245c51a8a5f113a 0xedc5368913122a)) (q (w 0x28841bf8155140a 0xc9427f8a03052a 0x281601d8ca29407 0x292c0fd88d513e5) (w 0x14ac01d85df0cd2 0x32be1928527144e 0x329a658c5830b71 0x63c42c4ca78362))) (q (q (w 0x216602e83df0066 0x1f543eb86e70895 0x274a659c8071012 0xc0a51dca3b194e) (w 0x28ec2ae8ca7189a 0x3f407b802f006a 0x28fc5948a269477 0x2f3c05480a3146a)) (q (w 0x29ac44e8c131766 0x2fac0048913122e 0x288416a837f02aa 0x31364fa8a2d13fa) (w 0x28e427e855d1961 0x289c3dc85190816 0x2a40518a35147e 0x26146098bb3179e)))) (q (q (q (w 0x245c48d8a6b113a 0x5545f580091226 0x27f451082d506fe 0x27d462684ff145a) (w 0x20346538302989b 0xe543d582d5064a 0x2ecc56b81f29963 0x143c64e8bd2996b)) (q (w 0x206264ec1570aba 0xa544a04cb79572 0xd0c48189149283 0x32e614a8353076e) (w 0x192465dc78909e5 0x58c5e74cbd8816 0x1446d8226997f 0x160c20084f4800b))) (q (q (w 0x32163338c849983 0x962661c47b159d 0x194c0e5827f0506 0xa8c332872b0de2) (w 0x289c5208a3d0816 0x1b743718a35147e 0x304c5d98bcf0d4a 0x29ac44e88f31016)) (q (w 0x1e2c3c08787003e 0x2ccc48989171232 0x31340d1815517d6 0x27f451689f506f6) (w 0xb5417d83a50672 0x290c3ce8a2106fe 0x1d6c10c8340989b 0xbc01a8ca9183e))))) (q (q (q (q (w 0x274416a8bdf01fa 0x24041a9837f14d6 0x13d24e8c50f02c6 0x102c05e8a391496) (w 0x2b744f480f713a2 0x28d451f8a0302aa 0x2ae444e8c131766 0x2504489891714d6)) (q (w 0x27d46268a0d06a6 0xdfc16a89fd145a 0x2a8c40c49d19442 0x1eac0d886fd0606) (w 0x27d625584c693d3 0x32c401a82a503f5 0xc94332860f07ce 0xc940ab8a3a9407))) (q (q (w 0x94251dc50f0b5e 0x16e2525c29700b2 0x3040504add8aba 0x1bc453a4c4d8956) (w 0x8642f7888c998b 0x163c2d88c80998f 0x27b4263881b0a9a 0x181c47c83e30ed2)) (q (w 0x143c3d58a030c1e 0xb5419287cd13d2 0x255446586650f2e 0x307a501c9bd131a) (w 0x3f407b8c81806a 0x64c6404cc9864a 0x320607e80f70316 0x27a428788991406)))) (q (q (q (w 0x55c16a83250f9a 0x102c61684fc9997 0x6ac2c186f10f72 0x206451a8a3f017a) (w 0x2ecc40683031036 0x332c5358ab91826 0x1b8c51e8c9d144e 0x28e419282d50d4a)) (q (w 0x1eac4208a411086 0x289441b8a450f9a 0x121c5674c2d941a 0x27b440c86f50b1e) (w 0x16e42de88f90b0e 0x25544be8a3b0ac2 0x27a428787ab1132 0x28ee2ae8157064a))) (q (q (w 0x28fc05e858316b9 0x2ecc406881b146a 0x28ec5358ab91826 0x1e143bd8c9d144e) (w 0xc9416a8c2d1016 0x210452088431472 0x20dc52287cd0f56 0x30b651283770f3a)) (q (w 0x19a4324840b144d 0x3322665c7b90caa 0x1ccc0d6802f0b66 0x17cc66581f303f6) (w 0x1bc437c8a35147e 0xc9440d88190b16 0x26f446588990f56 0xec33481fa9997)))))) (q (q (q (q (q (w 0x6ac5da8a27199b 0x2ecc1818a35147e 0x332c4f988ff1826 0x143c3d58a03147a) (w 0xb5419287cd13d2 0x16cc3994a039196 0x328c4f681e71036 0x5846588c1f11f2)) (q (w 0x280c0c781891992 0x1f344f4850f0f56 0x226414c82d5064a 0x218422f41e7937a) (w 0x11ec2ac805f07ca 0x32c4444802f128a 0x17e192880d018a 0x22402d805714b5))) (q (q (w 0x58424380fd113e 0x17a02bc299006a 0x143c02b8cb1031e 0x1bd4192880d0182) (w 0x206c40c81ad0b0e 0x79c5358ab90606 0xc943e689e90f56 0x32a407e405785aa)) (q (w 0x157451d8cad01ee 0xc9416a835902ae 0x16e28787cd0f56 0x17e01a816101f9) (w 0x2262c3858f159d 0x2cac5da8bb7144d 0x28fc06281ab005e 0x20341818cb1146a)))) (q (q (q (w 0x27cc47f8c131766 0x27a43d580891036 0x17c16a83250f9a 0x79e19288991262) (w 0x160c5da852b09ed 0x28d451f80bd0356 0x2ecc40683031036 0x79c5358ab91826)) (q (w 0x202c51e87850ef6 0x1a9435b86ab0d7a 0x1e741bb8c2d00ae 0x2104520832505aa) (w 0x20dc52287cd0f56 0x28944218a390a1e 0x32ca02bca2d13fa 0x28340f3c3790f3a))) (q (q (w 0x304a02dc80f00b6 0x14644f68a3511f2 0x6442c18caf1036 0x119451e85df0bc6) (w 0x1f543eb844b0dc2 0x1e741bb88071012 0x1f343d5832505aa 0x283414c805b1472)) (q (w 0x16e51689fd03ce 0x79e1bc86dd1011 0x1f5c1f2c79d100d 0x202436586db0896) (w 0x16e02d8a4106ee 0xf9222fc7991479 0x16c5f483e586ee 0xf9202bca2500ae))))) (q (q (q (q (w 0xe545228be9106e 0x28844e88a2500ae 0x199c1ee8bda80af 0x196c2f3862e80b7) (w 0x101a35ec7af036a 0x290a4e8c867125a 0x1be440c405780ae 0x1ea45a84a038f4e)) (q (w 0x2d4637a89429477 0x2ede4e389850b79 0x30b624184770111 0xe141db89e71405) (w 0x12045834ca98f9a 0x138a583c2990d6e 0x72a656c8171542 0x2ed4657c649050e))) (q (q (w 0x1312665c40b0be6 0xc9c65f4ccf8aba 0x280a65fc917113a 0x15742634cd18f9a) (w 0x26144e34cd38a1e 0x2ede5db873099ab 0x2262582cb050e55 0x32fc1de4cd792c2)) (q (w 0x32fe19382a302c6 0x1c6a66cc0a301c9 0x2f407c4cdb8d2e 0xb840fc81ab0632) (w 0x337e0c8860699bb 0x33863e683851475 0x3092671c7a91035 0x11e41ef85910186)))) (q (q (q (w 0x109427184e70c52 0x24e44b589a3084e 0x1be420187ad094e 0x226c52f8bd499cb) (w 0x33a64cb860a99cf 0x339e2ae8ce717a5 0x33ae245884f1295 0x33b61c6838f10cd)) (q (w 0x33be4898ab91039 0x220a02dc51100b5 0xc72441c10b017e 0x21da678c1ab017a) (w 0x42c4284cf3909e 0x33de1c28bea99eb 0x984131827d0469 0x1f5c30e844b08d6))) (q (q (w 0x1b8c40587830faa 0x33e63ce837b034a 0x291467dc8351471 0xefc1c2816319fb) (w 0x33fe1a983271282 0x3dc4a280c71111 0x14140aa8a4b00c2 0x14b419384b7146a)) (q (w 0x28e42ae8a649a03 0xd441a81551a07 0x197c65481fb148a 0x34043c785f3147e) (w 0x112c10c8217043a 0x1b843678251049a 0xc9c3ce86a50fea 0x245447088af06a6))))))) (q (q (q (q (q (q (w 0x33fc48b88cf113a 0xfbc2254d018546 0x1e0c3ea87d70c2a 0x289c3ce8d011016) (w 0x33fc48b88cf199a 0xc5a680c3270546 0xbbc0d38009015a 0x341617086170f1e)) (q (w 0x6cc0d788351a05 0x7ec0f98a45006a 0xd4c193865f1952 0x245c4678915115e) (w 0x340e0aa82a319fe 0x340c51f85f31a09 0x1e7468087f90ffe 0x32a451f47f985c2))) (q (q (w 0x1edc3dd8a451a03 0x19bc6818a3e9a0b 0x233c6668a270ff2 0xd4c6828cff122e) (w 0x93a3fcc3270546 0x2a4004424f842a 0x185c01387f50f1e 0xb843ce85f30c36)) (q (w 0x222405f885a9a07 0x1bec379852d128a 0x1ccc395844b08f6 0x1b843678b7b17be) (w 0x20d44058a390d4a 0x197c6548a4517d2 0x22743ce8d03147e 0x33fc48c88f3122e)))) (q (q (q (w 0xc9c15183531a0a 0x1fe40c78189030e 0x333a5bdca2d13fa 0x291441a8a390a1e) (w 0x17cc1ea8a3f1952 0x2dec3ff86170c32 0x297c1a983270f3a 0x61c1518cff122a)) (q (w 0x2dee51689fd0ff2 0x333e3ea86cf1015 0x9ea681c5db1471 0x75410b83810df6) (w 0x17c2ae80fd14ca 0x291441a8a390a1e 0x289c3378a3f1952 0x6245bd8155179e))) (q (q (w 0x245c457889d0ff2 0xd4c67f8913122a 0x28845168cf9141a 0x75615189fd064e) (w 0x334413dcabd0e55 0xb423fcc3850df2 0x15225bdc07300de 0x16e425281070b06)) (q (w 0x143c2ae8cd3023e 0x31c1f18ace99f3 0x3f407b84c9006a 0x129425b8a350a0a) (w 0xd02683c52d0f2e 0x237442d822705ba 0x62c0c983e3128a 0x1e3c2f286070c0a))))) (q (q (q (q (w 0x1f3437a86fd1a0e 0x28e441a8a45070a 0x1cac225852d19f2 0x202c35286d30dce) (w 0x240411b86650f2e 0x263c52f88af1226 0x23cc48b889d122a 0xefc48d89851232)) (q (w 0xa8c193835502aa 0x341e3d48a3485bb 0x193c378840b1032 0x2341684d098c96) (w 0x8d40c3825b04c2 0x2360d581c903e6 0x176c51a858319c5 0x13ca168c42f0816))) (q (q (w 0x1ea42c18a350a32 0x194c3788819103a 0x34040468d0905a2 0x212c2258385091e) (w 0x1f543eb8be90fea 0x1e0c3c287bf0fa6 0x233c5e78a2705ba 0x244c48b8ab9113a)) (q (w 0xd540aa8d05077e 0x1e745108a2d06f6 0x27f419383a505c2 0x28f433282a30e42) (w 0x220c036408d83aa 0x70446188c710a2 0x1dac3b485e707ce 0x1ccc03e8219042e)))) (q (q (q (w 0x934303860f03e6 0x263c46788f304a2 0x245c48c891b11c2 0x33fc35b8191122a) (w 0x19940468a0d06a6 0xa8c0ea8a3d0f2e 0xc9c50d8a21145a 0x11d4239408d93fa)) (q (w 0x16f40eac05307aa 0x297c4c28121098a 0x2fac48a891b115e 0x1f5c22583550aba) (w 0xdec36e880b0faa 0x143c0b1879d1442 0x34444b895285a3 0x42408580610916))) (q (q (w 0x17c08f81210b7a 0xc9c2ae8bd317be 0x33841a9850f02c6 0x2ae4457889d130a) (w 0x244c48a89171236 0xb44506829519fe 0x20cc51c8a45070a 0xc9c0468a41107e)) (q (w 0x23651089fd145a 0xbe440582570791 0xb841bb879d0652 0xbe4012800917fa) (w 0xb841bb879d0652 0x6a4309878e84af 0x9417080bb0152 0x197c37c8abe85a3)))))) (q (q (q (q (q (w 0x28d451f858b05bb 0xb443d287bd0f76 0xb8417c880b0d4a 0xb4650682990f3a) (w 0x10be1f7866f0c29 0x95c1688bfd0175 0x28e452080250f9a 0x210c42082f9148a)) (q (w 0x28941bb8329106e 0xb843ce8a21011a 0x10b4324408d9436 0x28e437885dd0bbe) (w 0x1f3467087a91032 0x20ac5224257870a 0x14fc51a825705a3 0x17cc337878f096e))) (q (q (w 0x289c4898ab91a0a 0xefc48b889d179e 0x95e51283270546 0x28d451c850515b9) (w 0x209c2c185a50b36 0x32a43958a450de2 0x112c12b8a3f0cbe 0x200c35286e10d9e)) (q (w 0x261448c88f31a0a 0x55419383bf1236 0x2894151880706a2 0x230c2aa894284af) (w 0x8742f381c114ca 0x7cc13b80610432 0x292c128824d0c0e 0x1e5c33281910e56)))) (q (q (q (w 0x233c4798257147a 0x246445788e1131e 0x5541df8915122e 0x289450683270546) (w 0xd441bb837b0d4a 0xb843ce88071006 0x33d446142579436 0x4c3b581c11972)) (q (w 0x181c0f98219042e 0x233c128824d0c1e 0x245448b88e1131e 0xe141a987f91282) (w 0x6443328299064e 0xbe401281a88383 0x1e5c0e08a250652 0x1a943708a0d147a))) (q (q (w 0xb843ce88091966 0x112c5f487bf1436 0x23412b87d50fae 0x70651689fd1442) (w 0x1ccc12881d50c1d 0x1e5c33286b70322 0x2f3c513842f147a 0x23844c7889d11e6)) (q (w 0x28fc48a89171232 0xe14654815517d6 0x289450683270546 0xd441bb837b0ff6) (w 0x1f5c5f4844b0382 0x28b412b87830faa 0x2343ce8a2113fa 0x222405f80f68383))))) (q (q (q (q (w 0x178c4a284ff10b6 0x86410b821d092e 0x292c51c806100ba 0x14b467c8251049a) (w 0x28f422587970322 0x1a9436a86cb0db6 0x289c52883511006 0xfbc2c040bf979e)) (q (w 0x29e46698a3883ab 0x207440c85830ebe 0x28fc3788711059a 0x195432d87450e9e) (w 0x19cc68442578f2e 0x11ce2ef8a38885b 0x206c53285830aba 0x28fc3d381b3035e))) (q (q (w 0x7ec0d58035085a 0x28f40c8825703e6 0x112c1c2849103aa 0x1f543eb8be90ff6) (w 0x2fc3c1877b0f7e 0x233c4c28bcf144e 0x22bc4708a5f113a 0x245448b891b1572)) (q (w 0xa540aa83bf1226 0xdec5128a0d064e 0x2904528835106ee 0x28b43ce808d0382) (w 0x206a046ca2113fa 0x1a9c39540bf8732 0x153426341c18dea 0x17a430342578952)))) (q (q (q (w 0x1c9440e442d8d4e 0x1e9c40b45818b76 0x15c04645db8df2 0x15742408bb680af) (w 0x15c521408d82ae 0x184e1c28cd080af 0x192a3fac1ab18bd 0x15c50047f98de2)) (q (w 0x1fee5b0861c80af 0x10b430783e31285 0x250637e88189107 0x2d4253cc7cd072e) (w 0x2afe399872b08f6 0x4a609381291035 0x131c264845707d5 0x220449088510956))) (q (q (w 0x4cc05f4add90d6 0x161c29a40bf8f9a 0x131a5a8c4a90a9a 0x3da5b0c4a90a5e) (w 0x202a5dbc14d0266 0x332a62fc6e30f32 0x165265cc7b90cde 0x2d8429a4ccb96c2)) (q (w 0x338e254810d0aaa 0x115e26384570991 0x25dc1f54cf59286 0x213c42d892105b6) (w 0x180c3954977928a 0xa4413a827903e6 0x114422784c484eb 0x15362a685b88523))))))))) (q (q (q (q (q (q (q (q (w 0x214c44086f7127d 0x5741dc46f790a2 0x121c4404cf986aa 0x16f255fc733157e) (w 0x57c07e4cff82b6 0xca417c4d01806a 0x62c3034d0585c2 0xe741cd88809a13)) (q (w 0x3436370844a9a17 0x343e01a815301f9 0x34463cc86d51005 0x323a689c1630771) (w 0x160c40d4d158de2 0x9dc60184889a2f 0x132268cc72b0e66 0x180c4a2885b0956))) (q (q (w 0xc52353c6b50d4e 0x250a68dc2e10652 0x220e21688830d6a 0x165a1c9c3930609) (w 0x7e2490c9211252 0x5f40fc4cf199e2 0x64c0fd417d83f6 0xb6c4e54d1d805e)) (q (w 0x33c667880fa9a3f 0x34861818ca70609 0x348e0c481ad03e5 0xf325e2c02f1789) (w 0x1bcc3144d258652 0x2d763dc8b5c9a4f 0x185a694c799167d 0x3422695c5f30cde)))) (q (q (q (w 0x252c2444d098bd6 0x34be35c87e89a5b 0x31e415f4d318aca 0x1bd440c4d338792) (w 0xa840af83be9a6b 0x34e638088189a6f 0x26c269dc4a90985 0xab2363c6c70886)) (q (w 0xe5440c42ad91de 0xf9c0c98bda9363 0x302a69ec98f14be 0x34fe3d08c0b834a) (w 0x3506147838d076d 0x250c6858941159d 0x24fc2f588529283 0x1c2c3ed88269a87))) (q (q (w 0x351e3b4862e9a8b 0xe4e16a80c50725 0x24f25e1c2d51785 0x49407c4d4984da) (w 0x1f1c1ae8a929a97 0x9dc13681f29a9b 0xb6c2f588e89a9f 0x354e4d987049aa3)) (q (w 0x4cc2dc4d5591ae 0x1c343a54d57824a 0x35662f48cde8e1b 0x130a6adc5f31511) (w 0x13126aec9df12b2 0x2b3a6afc9df12b2 0x29ec3f64d6180c2 0x12ec172878e9ac7))))) (q (q (q (q (w 0x2ecc5518cd09acb 0x29fa6b3c2d5072a 0x308a53fc7950ab6 0x2f643024d698a1e) (w 0x35ae49a89de97b3 0x1444240815715a5 0x4240a4811e9adb 0x121c0b08ad29adf)) (q (w 0x141462b4d718a1e 0x35344ed8d6c98af 0xa8c5544d738f2a 0x35d6475895a9553) (w 0x156c6bbcd5f0fd1 0x2bf26bcc7950a1e 0x12e45944afd8a0a 0x2b646054d7b81be))) (q (q (w 0x24dc47e4ad9834a 0x1aec14c8c169817 0xc9c0aa8bce9afb 0x360645589449aff) (w 0x360e30287690985 0x319a6c2c3dd0cce 0x255c07c4c67834a 0x337a6c4c4c91b0f)) (q (w 0xdd41e94d8b8d82 0xa5c60f4d8d8582 0xc1c0fc818f1b1f 0x1ebc0da8ba716b6) (w 0x35325d3c03b0cc2 0x36463ca85691abe 0x1fb44ef895917a9 0x205a6c9c55b0f2a)))) (q (q (q (w 0x1faa6cac7a90b16 0x1b046cbca6313c2 0x22744c04d999b16 0x3676560872a9b37) (w 0x1c5c4144d9f968e 0x368e3c284f29b43 0x1fca5d3c325174d 0x1edc6354ac99592)) (q (w 0x2142635c7e11072 0x2f926d2c2d705b2 0x2f960c882990d6e 0x369e06380c310f5) (w 0x296a6d4c2e90011 0x35626d5c4ad095e 0x1d9c40c4d598d5e 0x36be01780fc9b5b))) (q (q (w 0x23ea6d8c351079d 0x125c21f4db391e2 0x36de09d80e29b6b 0x10126dcc76919a5) (w 0x1d7c6694a8d951a 0x18a40d98a8c9b77 0x24b449f4a8d8c56 0x21e44404dbd880a)) (q (w 0x47c090812d00c6 0x36fe173831690f3 0x65c171836f05f1 0x18a439184229b83) (w 0x25544ad8a7111d6 0x1eb42018c2715fa 0xf743cb85e70a22 0x2e0e1648b82984f)))))) (q (q (q (q (q (w 0x302e6098c0b12d1 0x183a6e1c2830465 0xf743338bd51626 0x24ac2024bd58f2e) (w 0x12ac31788511b8b 0x20a26e3c75f094e 0x29ac1814dc9850e 0xeec53e87ea9b97)) (q (w 0x35326e6c29d0d76 0x30663ca85691832 0x373e1c481510771 0xefa59dc67b1675) (w 0x160c4d74bf997f2 0x17cc3274dd1817a 0x37563678d0c9ba7 0x375e19382a31999))) (q (q (w 0x33562de8cd50e65 0x18526ecc9371341 0x1b544028ba50f06 0x376e0ab80f6974b) (w 0x3da6eec37717ed 0x201a6efc4e519ae 0x57466a4de18fae 0x33562ae84810a1a)) (q (w 0x554263895701ed 0x265c46a8ccc92af 0x2c4e58984c29bc7 0x138c6f2ca5f12c5) (w 0x3e26f3c4a7098e 0x20126f4c30711ea 0x1d946ca4deb8faa 0x267449b89ed09c6)))) (q (q (q (w 0x112a4d0c6291342 0x1b2c36d85771bc2 0x26643144aff95fe 0x2ade0b18ab69333) (w 0x1caa6f0ca5f098d 0xa41fe4ded8d6e 0x1db43af8d209bdf 0x37ce20084e89be3)) (q (w 0x37d627287651475 0x1d3c3a282810e3d 0x37e656d8d949bef 0x1392306c7690c19) (w 0x3242848c130eda 0x330e2438cc29bf7 0x2b3a6fec7cb102d 0xa4c1de4dff8f96))) (q (q (w 0x29c44984e01871a 0x381625384e29c07 0x18526ffc7c91bfd 0x65c5994def9bde) (w 0x24dc4f68df49c0f 0x20626fac8fd11f2 0x38263928cc30f92 0x382e50187630c51)) (q (w 0x38a706c46707fd 0x13cc0a18e0f8146 0xdd46824e1189f2 0x38561ea86049c27) (w 0x301270bc1a30011 0x3252602c7a90df2 0x1be44684c958cae 0x18c2468c6570f4e))))) (q (q (q (q (w 0xe340d98a03156a 0x152c26c4e198df2 0x37866f0897e9c37 0x13126bacd750851) (w 0x55c5454e1d8836 0x120432e8b629c3f 0x64012820e9c43 0xee45dd80fa9c47)) (q (w 0x2b1656287ec9c4b 0x30be253855b185d 0x389e37e86f5159d 0x273456787c30fd5) (w 0xe3c56749cd8526 0x13bc18b4e29871a 0x30543f944ef9056 0x38ae478895a982b))) (q (q (w 0x38b62c68585159d 0xefa717ca7b12c5 0x1fb2718c2a102ca 0x17cc0e74e338f8a) (w 0x280c37c827a9c6b 0x38e66d283069c6f 0x26ba13dc27b1031 0x62c52d4e3b817a)) (q (w 0x2b6c2dc4e3d8d5a 0x1db42734adb9036 0x143c2ad85b89c7f 0x37c2721c1631c83) (w 0x1dac3174df1864a 0x259c47f88f1060e 0x18ba4b3c7af12d6 0x1db43b483071b66)))) (q (q (q (w 0x142c201896709ce 0x13e24b3c7af0192 0xc1c31780bd0802 0x38a6d9ca6b14e2) (w 0x25842744e458286 0x39266cd80fa9c8f 0x21ee0d881ad10f5 0x297c2ad8b211ad1)) (q (w 0x264c5a34b2194f6 0x215c4ba85969c97 0x393e0b183be9c9b 0x39463e186b10fd5) (w 0x3f2729c1ab041d 0x1d943f84e55828e 0x6d43b5862a9caf 0x168c03a4e599766))) (q (q (w 0x396e3a5882d093a 0x2d9272ecd4709c5 0x20e44134b658f3e 0x1e645d24e5f8b3e) (w 0x2bfe3cd8afe9cc3 0x192a48fc91f1295 0x82a731c7090bee 0x323a732c2c70666)) (q (w 0x8d2733c7090bee 0x39a613182590d9a 0x18526adc66d1ab5 0x39b62f98e6b8f32) (w 0x1ecc5c04e6f8cda 0x9a43154b819066 0x155c7194e7184da 0x39ce37c862a9c67))))))) (q (q (q (q (q (q (w 0x16e26a1c5e91a85 0x18122a8c5510b0e 0x1ab43f54e758ed2 0x30843f44e778f86) (w 0x39ee1ac83429cf3 0x39f601d851301f9 0x1b6c73fc6cb0895 0x1d8c3b48cac9d03)) (q (w 0x1ea4283858b1342 0xb8c45949a18806 0x297c4c78bda995b 0x3a160d080089d07) (w 0x30d25f6c2e917d9 0x158c5624c358f82 0x82c049820e9d0f 0x3a2e2b48c569d13))) (q (q (w 0x32da746c01d07fd 0x2d1c6cf89d9075a 0x32de3e087a70df2 0x3a3e2cd87dd1055) (w 0x88649f822110cd 0x39f2748c13f01c9 0x28d2749c163064e 0x1edc3de8a450b16)) (q (w 0x28841c28a249d2b 0x230274bc37106ee 0x84a74cccc30e4a 0x36c18b4e9b8092) (w 0x27ec28089f89d3b 0x141451749f793ee 0x142451449f98a1e 0x27de4fb89f91456)))) (q (q (q (w 0x27e62f386570c55 0x27ee16a83950615 0x1be44ec8a7113f1 0x218e2ae88629453) (w 0x28ae2b181571589 0x1d2517c8a101e9 0x1e9c5144e9d9d3a 0x3a7274fc7e91453)) (q (w 0x2a8c51d4e9d85d2 0x1ea4064839513f6 0x35363ca8d4c9d43 0x3252751ca5f18ad) (w 0x1f0474f4ea58f4e 0x1e546174e9f8d66 0x37866f085b8985f 0x3a9e2f386570c0d))) (q (q (w 0x342c440858f1035 0x1acc7534ea98f56 0x160c5874eab8f26 0x3ab64b08b72961f) (w 0x3342757c6bf1289 0x37945b94eb1872a 0x1acc7258eaa9d67 0x10e423483fe9c97)) (q (w 0x16e4751897e9d6b 0x31c63ca8c709d6f 0x14243ca855b1d6d 0x3ae61b08b269d6f) (w 0x2b1275dc1631d6d 0x3acc6114ebd875e 0x3a62538eb701d2 0xd2275bc54b100d))))) (q (q (q (q (w 0x3afe3ec82e306e2 0x131a760c56918e1 0x25763ca856912ba 0x392a761c8b510f1) (w 0x1acc6cf4e4b8f26 0x129c4314ec58f26 0x1ea42c580e890c7 0x16d43918d9481d3)) (q (w 0x277c4c089ed0fd2 0x156c3ca858b0f82 0x15746f047238a02 0x1c0c40c4de182ba) (w 0x6f2763c7a7071a 0x230446286330302 0x2b3c43386ad0dfe 0x179c3d38a710f82))) (q (q (w 0x3b2e56087e89d93 0xc5453881ab13f1 0x1acc32b872b137a 0x3a424fcc7a70df2) (w 0xac21c4e918156 0x1aec5a34ecd88ea 0x3b460e383189d9f 0x3b4e02283f50871)) (q (w 0x1fba074c50901d1 0x139a3f7c7f30ea6 0x66410947f39a8e 0x8426a3c2bb0082) (w 0x3aaa76ac20b0036 0x139a6cbc6b31b2e 0x1d8c3b2862f1bb2 0x276c3f74ed78f5a)))) (q (q (q (w 0x276e0ab85630b7a 0x187a76cc9930fdd 0x2f8a30fca5f14f6 0x3b663c9855b1db2) (w 0x360a5f1c79717c5 0x1fc44ef89591322 0x144c24089da9b07 0x3b6e3e9882a93b7)) (q (w 0x3b7625385691835 0xff276fc7c1102d 0x297c57e4ee1804e 0x19642f3862f1336) (w 0x3b8e20183dd0f2e 0x3b961ee87970c15 0xf861ec83e114b5 0x304632c85e71821))) (q (q (w 0x3b9e25c80df09f9 0x186a774c58315b5 0x29ec3f74eeb87aa 0x3bbe5a18cd09ddb) (w 0x55c2ae8af717b9 0x186c13f8e3495ef 0x6471180270426 0x197437c89a09c6b)) (q (w 0x3bce02082129de3 0x3a4418b4ef5858a 0x35d42614ef79746 0x3be605180089aeb) (w 0x315277dc4d9004e 0x13c1074efd85ce 0x31e403a4eff9d12 0x26744f68cd09e03)))))) (q (q (q (q (q (w 0x374e3388dd29e07 0x36f62c585871b79 0xc52782c7bd1d21 0x3b9c0044f0785ce) (w 0x3c260248041081e 0x2ef2785c2c51d35 0x3c04004878b0ef2 0x1ef433e8f0b1d3a)) (q (w 0x71c3dd8dd29e1b 0x1df43b886169ba7 0xbac003896e9e1f 0x179c32c860685d7) (w 0x28b42588a3492df 0x2aa61938aa89e23 0x3a62789c9170779 0x19844b347278e4e))) (q (q (w 0x3c56007860a9d33 0x3da74cc1b51d31 0x264c3f84f179776 0x3242848dda9327) (w 0x3c6636988049bb7 0x182a78dc22f0699 0x38ac2644f1d931a 0x100c28183dd0c5e)) (q (w 0x3c7e2f38797094e 0x255a790c0a30209 0x23fc3b749578ad2 0x2e92791cc130edf) (w 0x10146934ba586ee 0x12ac42d892f128a 0x21040f34d278952 0x270e3ed89c283cf)))) (q (q (q (w 0x39ba667c799199d 0x19cc7334e6f8daa 0x3b9e3de8ee69ccf 0x44a5f6c7bd17d9) (w 0x1b5c0ea41138972 0x10be2f9842e83ab 0x2cea5a8c7cb16a1 0x17cc5fa4b3b8f32)) (q (w 0x397e3da8e5e97eb 0x27ea792c7b718a9 0x19f476949fb8f56 0x2f8e32c8be29da7) (w 0x3a6273bc7931ced 0xd8c4e74e99864a 0x313616c8c4c939f 0x3402663c2db198d))) (q (q (w 0x1e643fd4d01864e 0x34de1938d368ff7 0x362a698c7951a61 0x1e8456c4d8b8f26) (w 0x301632b8c0495b3 0x275a61bc35d186d 0x74402b415b82b6 0x309e32e8c2693af)) (q (w 0x3872590c7951641 0x1404617441f883e 0x2bde2888af6985f 0x3a7a70ec7cd1d41) (w 0x1e5430f4e9f8f26 0x3a863c48efa8c3f 0x338a6cbc7931b2d 0x1e4c6cc47d18fa2))))) (q (q (q (q (w 0x36163cb8d8499c7 0x396216ec7a705b9 0x1ec46fd4d998f5e 0x396632c8ed89bf7) (w 0x2f6273cc7951cf1 0x143c4314bd98f2e 0x2c1e3348b0690c7 0x232441c7971105)) (q (w 0x199413a408d8a22 0x396e41c8e5a84eb 0x360a70cc7a71c31 0x1ef47844d838f2a) (w 0x255e3ca89569db3 0x371a690c3251a41 0xcbc7864dc78ed2 0x33962818ce49df7))) (q (q (w 0x2732300c6010d4d 0x1be424546a7854e 0x101c227886b1296 0x16d40428867125a) (w 0x9e45b981310b72 0x278c4c284151476 0x138c4ef89590986 0x258425387a90b16)) (q (w 0x276455c8d950a02 0x156c3ca87c10fda 0x16d63ba8ea0882b 0x218a4e6c3611b99) (w 0x1eb477148638f62 0x2c1e0c88b069b9b 0x2502672c65d19c9 0x1a741a749418f56)))) (q (q (q (w 0x1c243514ea18fc2 0x1fe2771c22f0d9a 0x257c26447f98356 0xd245104f098f2e) (w 0x275633389d49e1b 0xc5a47ac8f50609 0x1b242254f278662 0x153c5674f298dae)) (q (w 0x39dc5a387ed0d7e 0x22540684f2b8f82 0x1a7463d48958696 0x3cbe36486169e5b) (w 0x39e652f8a7b1cf1 0x3cc636083dd1b05 0x3cce0b0803501f5 0x3cd640d8279102d))) (q (q (w 0x2c2a79bc6cb1011 0x3ce63c986c10322 0x1d2a79dc55b0989 0x1b342254f3d8e16) (w 0x103c27e4f3f8dbe 0x1d3423287469e83 0x1e5c1ee8b069e87 0x2c1637c8b04960f)) (q (w 0x29024e9c39513a5 0x3d165228a391072 0x3d1e402846d100d 0x28ea7a4c6b30c1d) (w 0x1acc5214a3b8f82 0x34b27a5ca3d1482 0x1d84180484f909e 0xf9c7a443018612)))))))) (q (q (q (q (q (q (q (w 0xc2633287930326 0x3da582cb051d4d 0x3041834d2d8262 0x640264f4985b2) (w 0x29f45a341038206 0x29b60aa8a6c9e9b 0x3d3e33d819f1cc9 0x2f8a7a8c29b159d)) (q (w 0x2c962f38403164a 0x274a7a9c7711009 0x6e442849d385aa 0x3d5e00f82629eab) (w 0x6d418041998332 0x3d6e14a8e4e9eb3 0xc5265dccbb0ca5 0xd846714f5d8f7a))) (q (q (w 0x3d8605e84e89ebf 0x1fa27b1c5eb1119 0x1acc2618f6596da 0x37827b3c79507ba) (w 0x33427b4c4a70b16 0x40421b4adf95be 0xc54782831a9ed7 0x32560da8c949e0b)) (q (w 0xeda7b6c6bb0fd5 0x1ae43f74f6f8546 0x3dce20184e29ee3 0x2a427bac6a91281) (w 0x121c67f4f77801e 0x59415383be99ff 0x3dee0088a909ef3 0x37726fac58b1be9)))) (q (q (q (w 0x224c0684f7d85c2 0x16e422885ba9eff 0x289c5da8a3c88a3 0x289a2ddca3f146a) (w 0xfd40044f818a22 0x112c3ea8f189f07 0x3e1665985750ada 0x1adc7c3c66519bd)) (q (w 0x3e2e33286069f13 0x3e263ae87511f11 0x3b8e2fb87e11dc5 0x112a2a0c5410f1d) (w 0x2a645848f8d8a6e 0x3e3e73386730816 0x25604a80990421 0x1812108cf651ad1))) (q (q (w 0x9c26c4f9194c6 0x3e4e25b8dd489b3 0x112a7cacf851419 0xfe430c4f9798ba) (w 0x391427943f98dca 0x28563d68a149c8b 0x286650c87b11465 0x285e50b87b11461)) (q (w 0x285650b87af1429 0x393a50bc70f0c95 0x6ac18d4a31853a 0x186a7ccc0bd1467) (w 0x3ea0cdc5f30336 0x1d444514f9b8262 0x103c27948a38eb6 0x3e7e38980749f3b))))) (q (q (q (q (w 0x169e41588290b4e 0x13ba108c55b0421 0x1d12277c7730ef2 0x1e3a7d0c6db0922) (w 0x2cac2124fa385ce 0x3e8e3ef8fa29657 0x3e963a78b7d0e89 0x397a62cc51918b1)) (q (w 0x15bc2254e5f8e1e 0x3e9e3cd88071e8e 0x314a7d4c70b0895 0x2cc27d5c2cb0936) (w 0x3eb63cc85750dc2 0xc727d7c4b90f1d 0x20cc4034fb185ce 0x71c76a8da89f67))) (q (q (w 0x28d43d68a3e9dab 0x3ede367861c9f6b 0x192a660c0bd1981 0x112a5bcc65316f2) (w 0x31fc0044fb99d1e 0x357449d4fbb9b52 0x3efe43281f89f7b 0x1d26cecd9d0fd5)) (q (w 0x2b1c1df4047808e 0x24a649488769f83 0x1d1a7e1c5710895 0xdcc40240998132) (w 0x3f1e6ea8d2a9f8b 0x112a7e4c3ef0c35 0x21e2368c6e50da2 0x2832372c45b0026)))) (q (q (q (w 0x8745ff4f3f9e7e 0x5b60b68ae697ff 0x22573c2cb0e9d 0x1f6c4db4fcb804a) (w 0x3f36013861c936f 0x186a7e7c37915dd 0x341c5224fd1804e 0x3f4e05c80089a0f)) (q (w 0xa421c4fd58166 0x3f2c17c401b8036 0x256423a8c2a9faf 0x29fc4098ac49857) (w 0x1d6c3a8850f0ab6 0x279c6704fd982c6 0x24f440b4fdb99f2 0x299c6a74f359e6a))) (q (q (w 0x2012533c93d1a82 0xa45fa4d4f8fb2 0x3f7673786d507fa 0x212a0a8c1510b71) (w 0x3f7e403880b0dba 0x214a7f0c4671fb9 0x162c7024fe38316 0x9d613a83a29fcb)) (q (w 0x52e0a5815910cd 0x3a1a7f3c2a119d9 0x7327f4c15d06c6 0xc741a38feb8506) (w 0x1b5433c86169fdb 0x201c36a884a9fdf 0x16e27f8c7991016 0x1f647e24ff38756)))))) (q (q (q (q (q (w 0x3fd63cb8a3c9f8b 0x179c1ee8b130c15 0x38be7178c4a9627 0x20463b188110c55) (w 0x3b1c7fbc6ff0111 0x345c27e4ff99032 0x18ba68bc4a50eca 0x29c427187691466)) (q (w 0x3a5c5214a3392c2 0x380e70184249ff7 0x186a7fec5e71479 0x161c2a64fff8f32) (w 0x40061738fec8a9b 0xbe25b5cb6b098d 0x362a801c79d06e2 0x2b3a802c5e70cb6))) (q (q (w 0xefa803c451149a 0x35040a583b91fce 0x12f62a284bc8297 0x10f27f3c13109c9) (w 0x2a1c4f850098936 0x25847b08a32a017 0x3d862808aba9467 0x4022806c5f50d45)) (q (w 0x3e0c21d50098cfe 0x2f5a807ca3d0cfa 0x1d8c2ed4bd78f2e 0x40465388ab90c56) (w 0x22809c5011459 0x34c00440438086 0x405e4998424a02b 0x182a7facff51459)))) (q (q (q (w 0x6ac326501987ce 0x1d8c7c8501b8de2 0xb8c5594f9192b6 0x32be657864e9567) (w 0x28fc80ec661144d 0x28941908a1aa03f 0x2a0c49d50219402 0x408e3ca8a8386c6)) (q (w 0x1e7433785f3167d 0x409604185bc967f 0x20642c186f11975 0xc140d5876716de) (w 0xc0a65dc7b90602 0x1e245b7881d0fea 0x2f465d47f58b06 0x29ac205890d1977))) (q (q (w 0x64c80c50279572 0x2c04014843aa033 0x3d862c58f60a053 0x1b470488ef0555) (w 0x36b418148ef810e 0x40ae134826d1c13 0x324a816c1b513a5 0x12dc08b4c93836a)) (q (w 0x16f403e811ca05f 0x27ac1d98d62a063 0xece3e08c5b15b6 0x1f041d983a71d79) (w 0x23fc478817a8767 0x1be440e89f313de 0x2044501417b8716 0x23ec47881b50cbe))))) (q (q (q (q (w 0x206a408c8f913da 0x358e3e689d31546 0x280c4088ab51b31 0x2eca6ccc6f90cbe) (w 0x20464088d990ece 0xa8c37c8cef0779 0x36662868bf099df 0x207440d87cb1c4d)) (q (w 0x389c6ff88189d7b 0x33e44f38cd0a067 0x404637c901099f3 0xfda81ac3f50c31) (w 0x102c65d456f8ade 0x158c5414cbb9652 0x374462d4a8382ba 0x40de5358ab9060a))) (q (q (w 0x24f44dd847d1111 0xee223eccc30e0a 0x3caa81cc15d06c6 0x374440d4f2b8f26) (w 0x18243aa860e9ba3 0x19842018e5c8c13 0x20440bd45078a0e 0xee20bdc3210716)) (q (w 0x16f2307c15d06be 0x2b1c1dd481191de 0x40ee10e8c2c9cbb 0x5941de80870b79) (w 0x40fe13488eea07b 0xef42de826d11dd 0x5462c7815091df 0x40fe1de903f0b79)))) (q (q (q (w 0xa2414e8ae90425 0x1adc2408b1895d3 0xd8420a4b198cc6 0x41065218a0d146a) (w 0x26444ac860d0985 0x28fa821c9df0c1b 0x4f42d550458cea 0x41263388a3ea08f)) (q (w 0xaec034504b8806 0xdcc1178bb904b6 0x17d47db504d8da6 0x29c455c8e0a9f6f) (w 0x391c4894e0b8df2 0x3366e780cd0b1a 0x1f2c2c38ff31035 0x1f2c2c3881a9b9f))) (q (q (w 0x3fce0a8903e9c8f 0x16f234acbbf0d29 0x2394483503f9312 0x241e2c78e2691cb) (w 0xef4819858f0b01 0x11ec2de45819c02 0x1bf4448504f8ab2 0x414e1f184c4a0a3)) (q (w 0x15e2155c8ed0555 0x8bc12d48ed98ba 0x3d1c47650558da6 0x39ba82bc80711db) (w 0x272a7f0cd111fc2 0x11441f550598956 0xc068858b15fa 0x408a001c50f15ba))))))) (q (q (q (q (q (q (w 0x39447a840d18ad2 0x2064483881a88a3 0xfc43a8952920f 0x20c148841b0916) (w 0x143c26285bd01fa 0x13dc215840e95bb 0x9c05d80a31dce 0x19ec59d86190f12)) (q (w 0x10ae3de86d517ea 0x21e23fbc7f713ad 0x34dc009845b052a 0x13141df83b91a82) (w 0x22bc52f89170242 0x275e193889b113a 0x16061de82a70b01 0x1d243368ff9147d))) (q (q (w 0x1312728c8190de2 0x3a4a7a8c995150e 0x19cc647505b90da 0x21ac3e48d38a0bb) (w 0x122c4a6894b1286 0x113c229860c929b 0x34e682e8a3e88a7 0x308282ec19f1479)) (q (w 0xcac7eb4c218ea6 0x41861708fd6a0bf 0x28f2831c41b1299 0xa3c6738dff1ca2) (w 0x372c4aa4e518512 0xcac3b38c211436 0x23bc7f98e071032 0x1c844a68e511402)))) (q (q (q (w 0xb8c1de8a0d0dba 0x2aec2a68cf71442 0x16f423a903d02a2 0x23be28781630aba) (w 0x9b413487630c65 0x24b41a58ec7080a 0x2d7445388a9147e 0x47405e809f0222)) (q (w 0x29c443688b501ee 0x289c4aa895f0a72 0x11dc22a82910af2 0x160c51a88ef089a) (w 0x3d840a885bd207a 0x1574287854d1576 0x9a667b8163077a 0x1a447fa86071479))) (q (q (w 0x28fc6a48d5b0d1a 0x161c40c87211ff2 0x28f433c8c668d1b 0x7b43468a2707c6) (w 0x163c13682ab0076 0xf546108adb1032 0x263c07e84c516ea 0x26244bf886d14be)) (q (w 0x28843ec8fdf04d2 0x143c3ce83bd19ee 0x28342ae8a4902c6 0xa4483141ed8e42) (w 0x15340a885bd0106 0x22744c284c501fa 0x245448b891b14be 0x29240b1850f03da))))) (q (q (q (q (w 0x21aa0f6c7210aba 0x122c56e894b051e 0x40f400882910836 0x3f426281510b7a) (w 0x21b452f8985077a 0x27cc4f589f1123a 0x58c287872103da 0x23b20f6c55d1492)) (q (w 0x33dc51087d905c6 0x389a134c79d1966 0x16f482788190106 0x308407e854d02a2) (w 0x246c52f889d130a 0x143c1348915122e 0x28342ae8a4902c6 0x9a60f68a411096))) (q (q (w 0x40f46cc82a31ef5 0x380407e84c502a2 0x21b452f8985077a 0x27cc4f589f1123a) (w 0x143c0f68a4104d2 0x7b62ae8a4902c6 0x9a620d89071299 0x5442de845b00b2)) (q (w 0x131461080fd0a9a 0x297c44e89850242 0x245c48d8ab9115e 0xd7c3078913122a) (w 0x58c28781ed0837 0x2bc20f6c55d1492 0x104c4a6806108a6 0x16f42c18ee7081e)))) (q (q (q (w 0x15742a68abb02a2 0x1a3614d829d06be 0x308422d8ff915b5 0x22d452f8121098a) (w 0xa6c346898912fe 0x3fe2346c35f0aba 0x308455d845b00b2 0x297c4c28121098a)) (q (w 0xeec48a891b115e 0x1a361af855d0d1a 0x1db4440888b10a1 0xa3414d805d0476) (w 0xeec09084c702a2 0x247445a8a5f130a 0x27cc4f589f113de 0x71c51f85e70d1a))) (q (q (w 0x3da451a8bed0356 0x67c1af8ff5147a 0x3f5c17c8a0d013a 0x286c50082e11c0e) (w 0x7b418f8323064e 0x58c287879d0aba 0x407c0fd409d9492 0x227c51e88651ab6)) (q (w 0x104c01d8e9319ce 0xb841958e0683db 0x36bc031811c8d1b 0x275a348c86d116a) (w 0x143c74981ed0752 0x1a4481f41ed82c6 0x21ac4a988770916 0x260481846919112)))))) (q (q (q (q (q (w 0x343c44d889d115e 0x28040f686918d22 0x3d1c42587210d1a 0x41c29e8579089a) (w 0x28343ec8ebf1fbe 0x143c3ce8a1b1442 0xe341c783850716 0x15745248163013a)) (q (w 0x2196171834683db 0xd7c1df8a81023d 0x3afc0838163114f 0xcac0528fd691df) (w 0x23ba540c2e10f3a 0x3afc5408a01052a 0xe141c58a1b1442 0x15740f68a49013a))) (q (q (w 0x28045408ebe83db 0x7b41938a1b1442 0x292404e838b070a 0x30841488268813b) (w 0x227428780fd098a 0x245448b8ab914be 0x143c2de854d1226 0x25fc52f8c2083db)) (q (w 0x5462c7815115b6 0xa8c71383d7007d 0x2fcc1de42698022 0x3f2477c2a7090e) (w 0x246c44e8985204a 0x22747894add922e 0x2bc60b1805f0542 0x15e45bd846d04c5)))) (q (q (q (w 0x7b25bacc5d173e 0x26140b1850f02a2 0x2dee56e81ed9236 0x4848278059120d) (w 0x246c55c88af130a 0xa741dd8913122a 0x1f3428781630aba 0x143c20d490786aa)) (q (w 0x3a5c20dc55d02c6 0x4825cfc37b141a 0x3b1c5328bf380b2 0x245455c8cc7115e) (w 0x2c4a6a4c7cd1226 0x103c32a84f3094a 0x2ba4109852b144e 0x28fc6a483bb0512))) (q (q (w 0x2ba618a81ab038e 0x3b9c21881c7081d 0x2ec05180a917da 0x3fd451e8ae90032) (w 0x28d452082f50856 0x161c2c58e95120e 0xb843e68adb0b06 0x3a5c5108a0d1402)) (q (w 0xc7c19183271436 0x1e74523855d173e 0xd4452481630a1e 0x27604e837106f6) (w 0x58c2878b7b17d5 0x1652574c55d070a 0x27451c4b13938a 0x2e7e78b83bc813b))))) (q (q (q (q (w 0x312c66bccd701f1 0x31a41428a849a93 0x231a6e5cc7508de 0x290a4a4c5951292) (w 0x27f40b1855d2046 0x3c4e523809d1ca3 0x1e5435f84531881 0xf7482187e888a7)) (q (w 0x114c567848b0d5a 0x156c3e0854d0b7a 0x114e44489530f2a 0x2f7c49288930006) (w 0x38c45548daf1afe 0x226c4bf89590296 0x30d459089df122a 0xe2c521879506c6))) (q (q (w 0x58c287838d071e 0x27478989fd1402 0x2d0c3f44003948e 0x2d0e457889a9127) (w 0x2f40838bdf139e 0x1dc43b98317195a 0x286c171832b1b82 0x27f45218a0d1442)) (q (w 0x28f2620c3850716 0x114c1098f138cf6 0x3b641448a4114a6 0x28c406f81c700ee) (w 0xc5c18a8075077e 0x31e448e89851dfa 0x160c74a82e10656 0x410451089e513c6)))) (q (q (q (w 0xd8449d8ac51436 0x290c3e0855b0f2a 0x8dc4fe850f02c6 0xe141c7838d1882) (w 0x2740018e510716 0xd8c5904003948e 0x25fc4084a319486 0x20641b183bb04da)) (q (w 0x161c518891513d6 0x58c3e08adb0b1e 0xc9c2878a430ab6 0x3c4c3a6426d9492) (w 0xa3414d847508a6 0xeec2de86f10512 0x2ae448e89851032 0x29044ec89e513c6))) (q (q (w 0x2b6c4e6893b0b1e 0x1f042ad879506c2 0x58c1938a431402 0x21241368a490a1e) (w 0x18ac20b840484db 0x214c49685ef0c66 0x1dc51f800b19da 0x71c7dd89f50b7a)) (q (w 0x25644c280750356 0x31e418a8efd14e2 0x3a544ec89df13c6 0xb8449d8a35102a) (w 0x156c3ca80e9158a 0x286c5108a010f82 0x27f428783271486 0xe2c1c283af074e)))))))))) (q (q (q (q (w 0x291c001831f04da 0x1bc459e4003813a 0x2ae453d88190fd2 0x2763e08913122a) (w 0x9b625c80df09ed 0x1d2412d822d188d 0x2dba20bc6d91512 0x69420b44539542)) (q (w 0x1a944498818882f 0x1f043a6874f0de2 0x29ec1b1893a9023 0x224e2ad879512fe) (w 0x28c61b781a505f1 0x203c1d284bf0005 0x2f7c04388948007 0x245444d84ab1c9e))) (q (q (w 0xd442c58b2118e2 0x224c17c8e430b7a 0xe341c78a2105c6 0x156c3e083850716) (w 0x2a42449c50f02c6 0x1d407a8077083e 0xc5c63c81c3017a 0x107e193838d062a)) (q (w 0x29044088ff92089 0xeec3928289010e 0xa4400a841f1032 0x25642de84c508ea) (w 0x245444d897f13d6 0xd8c49d8b2113be 0xc9c50081630f82 0xb842c780e9146a)))) (q (q (q (w 0xecc1918a1b1d2a 0x29243ca855b0a1e 0x1f9c1d288490006 0x224c53f4015901e) (w 0x207a074c7c106c6 0x78c5008a910842 0x16f407d8087001e 0x21b44c280bd1c9e)) (q (w 0xc5418b8a71123a 0x27644f289e3102a 0x24ec5628a1b147a 0xe341c581630f82) (w 0x156c3ca8363071e 0x1e843b887790a1e 0x2ada007c18701d2 0x143c57881e303da))) (q (q (w 0x29240078a8281d3 0x3e3ca8003002a 0x27d40f1889501f5 0x21b44ac8d371c9e) (w 0x24ec4f289df123a 0x58c2ad8795082a 0x286c1958a010a1e 0xe3c1c6838b063e)) (w 0xc0078a4906c6 0x2b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67704531902892044058107940),(2,32038231518424479794610180),(7,554652752873588645650187853889),(10,554635525606840624146540929087),(11,15975186632399147565061),(13,8560226109437932511365),(33,92919001399433),(35,905319193217540233),(43,66498742336053757865033852),(45,881516070392483148200608563225),(47,84628386437721898168295441),(54,222654191878160),(68,38387305919409498479771664),(70,279807698175895007659091689497),(71,633898146455067160037731631249),(74,8560230603689764896913),(76,77380144857966264442298513),(78,436962606825892071978596578733439968837694),(80,15237379927543069720595),(95,14093884494341919203351),(102,19608080549462806971002760873529237535),(104,38388006841624610300428320),(116,1416257949502636893487367746497416221771898889),(128,11275608201),(129,119308287082633),(137,8302025745498272915603),(148,14093884496544901898271),(155,130869688240410236721250326),(165,119695462630048353239892009),(168,21103887997606946541682671338547052575),(173,129660873150808442737401864),(182,106114550341785),(184,106113677860960),(188,123158188531864),(189,38387748713329258855325737),(190,89464347826477860678557704),(194,130869835760325128897200163),(204,8707709976289488478341),(205,73753035326200002047746217),(224,111225861386506195044180016),(234,9003096601389707141321),(243,1139543211641413805),(246,436943663014482594033403908075644455690256),(264,309521886338974382107000455193),(272,119686976898087566174306320),(295,90675745743992145096056844),(299,12544308441011691651157),(308,2943871248426035102204995537452195367943798793),(310,9076798002144061350035),(314,33617838340421239973197370697986258600763939078160),(317,2576168112700828914875934930616368),(328,1531272257522507853),(340,19344621101943065130811408),(341,33851730937318615227285520),(342,122105640140007374858846224),(344,132503030833310),(351,106114751766686),(360,1153058960070918270),(366,314473646385435442063478226985),(367,14646976032994008252434),(373,120409141239955),(384,11437260579666835849238),(388,107599010140682712871411717),(393,6789226075725136986262),(397,101167352037526),(418,103366643761306),(421,220455168622608),(457,93696104717478324525588505),(463,38085332565780143012126750),(465,38083487868852574695440400),(496,32040260867454665727688722),(498,1153060609606779073),(507,1053968221517553861),(508,8560320687227452817541),(522,4686035998007800537148),(523,5152328796552606924261443448996013),(525,2576158202832620858501529615048729),(533,344406301666488923080419988600831301943448),(534,107598678099292685909925924),(535,9003074084491283243209),(536,74357129229057803381031049),(545,222658218901580),(552,517249969260242969977497582559422878949406),(553,1544804497485185075),(555,12544308436063486623821),(559,16980549732),(569,9445732885816805687392),(574,274854729019146898384798203934),(606,963886882651070610),(610,1531274456747122756),(614,103366736637259346346434585),(615,73753035317186206864400548),(620,9003002018649834406021),(631,633902378212016718843485814967),(634,999917878962077846),(637,7261417110544757609586150143877161),(643,59489889687644416874026913983208169510),(657,119310501748832),(666,124826092304153396034289690),(672,74357940935343790536409266),(678,106390158035981287140532256),(680,12987079838376621965344),(688,12987016787981637361696),(695,9335106469518751998149),(699,139103926198485),(701,138553499295956),(704,285878492840040711033850605073749037630560468451393568),(723,77380661420849022000357520),(730,1022438076189417623),(731,106393699810843989130215456),(733,747653619948109896),(749,14093884496544566927454),(760,14905446649199623692322),(768,56494482003045594499138172182635757572),(772,13134568226422339960868),(774,8539181677871191242982996369244196),(775,11806353092076257083437),(777,14093884491596093202491),(780,1062977070777794724),(783,126035128795223068785541180),(806,1071984270166769830),(808,8707894651364685938852),(838,139100503253161),(840,83817211270733686695104979847715407591591035850145817),(842,84931540328937024473808938),(847,633902377990552189023452250281),(851,63140865388220205011102408398063673374),(862,13208332683067693391913),(867,33853944816854227697106988),(872,130307497607341),(882,47189460002902817658622040752059973645),(891,2292187135104995111894308496736260),(902,77380144848958513820860591),(913,126941897095542867908812885),(915,562166743172481012388667231381406129405982),(939,59489240650539215899052608955766726694),(951,93998484012079937745469490),(1000,124834135183648175243829307),(1015,1711436585126035516),(1017,59489889687644719326815724927050891286),(1018,4259864323932777642917659065996000869873025079),(1019,5213205741666275139436277922758697),(1020,9076843046387409870887),(1021,76473265985273360310304932),(1028,1153060608667254972),(1030,11437553315291949621270),(1038,1720444884026638398),(1039,886420382720331313990486261861),(1046,140754603065566),(1047,106114751733918),(1063,32040076400018327148757008),(1064,216056316706820),(1065,218255339962372),(1066,47189460020233071477350152784534700036),(1067,220459195646028),(1068,15384967403577287188485),(1069,224852409729028),(1070,164384102629452),(1071,15827612679809471152133),(1072,15532464774630118326277),(1073,3579091736499086352409),(1074,137451571470506),(1075,217706389553168),(1076,3514653),(1077,213858098855952),(1078,3547417),(1081,3252489),(1082,3350793),(1084,47189460020233978208617364600647712772),(1085,16624242828372074685399044),(1086,3350797),(1087,129660245848911147956273160),(1088,215507366297616),(1089,973128469445687188618243383332),(1090,32040223973968167777640452),(1091,126034132481866612198375459),(1092,224853215133712),(1093,128451984121095870547787811),(1094,124825206662251983023669283),(1095,129358678485806842428817443),(1096,128452426897000134244384806),(1098,25993897577256564964868112),(1099,3350807),(1102,3449113),(1104,3121433),(1105,14020088511401206521916),(1106,3219739),(1107,27807692180094023691927578),(1109,3350811),(1111,3416349),(1113,1126002723126616218),(1114,3547421),(1115,14499402080404331839506),(1116,128452353245149422426816524),(1117,126035018195834416413818922),(1118,128452869835063674763231274),(1119,130568490019389275818967082),(1120,124826092376219787239112746),(1122,3252519),(1124,3350823),(1127,3449129),(1128,13208440776058035019846),(1130,3547433),(1131,3219755),(1134,3350827),(1136,3416365),(1138,2580781),(1139,3547437),(1140,126035018231867610875183154),(1141,3481929),(1142,42540427933790804188362471513144123570),(1143,2292152473388800892540878122647569),(1144,3481959),(1145,3481969),(1146,84931392538783061891235862),(1148,3449143),(1151,3547447),(1152,3383611),(1153,3416379),(1155,172883050800927039732746933998598865920025),(1156,3547451),(1158,8523395679932774949014),(1159,3350847),(1160,1139532766214004890),(1166,3547457),(1167,2761031),(1168,11990951153697100054558),(1169,3219781),(1170,3252549),(1172,2875661),(1174,3252551),(1178,3449161),(1179,3514711),(1181,14020097521899197399100),(1182,33854018603831622046941230),(1183,217710416576588),(1184,63473212966840922344452638156892913680),(1185,216061149134924),(1186,224307486343244),(1187,3252585),(1188,10884011401285705842718),(1190,519972560543228716715035439482432471154704),(1192,3318097),(1195,309511609325692414004578951190),(1196,3449173),(1198,4612172455571360464956),(1200,3383639),(1202,84628054252212832490905608),(1203,257522661221276436268543426585),(1204,12617996332616766644249),(1206,31132238197548901095252000),(1207,107598678076772488548261924),(1211,37726371519693595086924356438105571789191977779204),(1212,135802304028826),(1218,3514721),(1219,1022575349041176431039385059378),(1221,1148521271623303322),(1223,3416421),(1224,3449189),(1225,107901241636127014692552764),(1228,111527760786504077349240902),(1230,3449191),(1231,62870636635070970534658181),(1232,38387453524891685003911241),(1234,1148521271623303338),(1235,8449599696438547857609),(1236,12550824068),(1237,1148520721598988442),(1238,75566940582470409327886514),(1239,8191327264458147430550),(1240,115457101795695841518247991),(1243,1153061708850094311),(1249,1148547663124029610),(1250,192967377928208),(1253,124826092412252981700476978),(1254,309521886338996882511407456288),(1255,1279091020160049178),(1256,3763460089245669244944),(1257,11437553315291949621286),(1258,732891031327367254858969456648),(1259,46691709445772400530670816211046236185),(1261,37783101313559911037632537),(1262,8855234388183685071007),(1267,3137857),(1268,2576168111187789829238609527824425),(1274,12544308438262711230483),(1275,1008923978503487577),(1276,40877493286893091262608111814178545712),(1277,11437553315291882373142),(1281,14093884496544566927422),(1282,2576083919175749546769181778845718),(1290,126458199982199),(1291,77078097884011944036024486),(1292,1080981570527879280),(1294,604184865318429938479321612420),(1300,14056991003448674394150),(1301,309521886338924840862033084441),(1303,14056815318527750881288),(1304,9003042535101615718573),(1305,68625127698885075373531547731101409350),(1309,14093884498192760496190),(1315,153),(1316,24),(1317,90673421238057828771725329),(1318,12986944727089064632352),(1319,108203030288100962167349295),(1320,9445872510601608790204),(1321,11342749842),(1322,1139539363686490316),(1323,77380144857964064948953233),(1324,9445872513900345131201),(1325,3911115109376611991556),(1326,9445872506202757030113),(1327,3416405),(1328,11843332163461748269138),(1329,3481957),(1330,703177749784870123635600523280),(1331,11601918239148144921601668024386146781935824085028),(1332,1026915284316102803),(1333,3383607),(1334,26296534923596183718199321),(1335,2089249140121793214143371439054880),(1336,3383655),(1337,2941285),(1338,287235338559208272290812108841),(1339,1153027620096835753),(1340,14093884494345543311407),(1341,3416445),(1342,3121473),(1343,2535603287145631800695834573996057),(1344,1139514072100053147),(1345,38388006981253791136333880),(1346,584378427639960483573290868876),(1347,3514709),(1348,1085495068914892973),(1349,12987070831177568550944),(1350,487303957775044286251988678992109318160400),(1351,7261870194180952373614738944606230),(1352,21762362033678585266511876),(1353,14020088513050675159100),(1354,3121467),(1355,2433305),(1356,9076798002144061595846),(1357,1745028),(1358,886400735498763035597200613417),(1359,108203177889075699699343401),(1360,3137879),(1361,3137847),(1362,9076798002144061595798),(1363,15369281682),(1364,11806425149670160670745),(1365,106390158035981836896362528),(1366,100065961246871),(1367,1466500),(1368,8781690636508180324518),(1369,9335160520960953172155),(1370,3137895),(1371,96717644530288697490612249),(1372,3383679),(1373,12986944728738332057665),(1374,3137905),(1375,61147063951932887628704169165414842398),(1376,3121521),(1377,2892117),(1378,2535603292888472296343975930331168),(1379,2892097),(1380,2535588435189964634488698168541216),(1381,1148557009576886465),(1382,192971404951628),(1383,3911115109377417396240),(1384,115457101795695840444506167),(1385,106390084249003342833516576),(1386,122610177499282),(1387,2548009),(1388,8560320682280992833709),(1389,2576168112700238546999185020272672),(1390,794786825066937048360963743761),(1391,2576145825244878850845877811413024),(1392,77380144857964063808299177),(1393,1253460),(1394,1140924421),(1395,77380144848956864553558161),(1396,314472436869216413391098675225),(1397,73753182891143743806185636),(1398,69218419556783805007446152),(1399,9445872513899338105005),(1400,240186966387751278720489562129),(1401,11342749740),(1402,869289847181066376),(1403,3726679198787797852185),(1404,9408839395470833500310),(1405,15369281689),(1406,12544308435513730695193),(1407,1153060609002741948),(1408,574473094970082794893887996036),(1409,77380587633871627650302125),(1410,2576153255909015721329265832493092),(1411,34155881083312061513310249),(1412,8560284664479895593158),(1413,2535603292888877971567018068181004),(1414,1535778054495010828),(1415,103371385505016089722675282),(1416,1044941228033253512),(1417,29017724957496353558347792),(1418,8560320698775009566884),(1419,12986944727638820388889),(1420,111225344823623436009480237),(1421,6936818046012461629590),(1422,2793757),(1423,5172633493308279950214277662916758),(1424,15385147560759206051865),(1425,14020088509750529458235),(1426,2393591759715254546336093397655590),(1427,14020097521898190503981),(1428,8523368657784919367830),(1429,446467747433240150984278497232619707695112),(1430,792301272401087145672706490400),(1431,9445881521099734130919),(1432,9445881522748867313884),(1433,1139511872741286052),(1434,9445872513900344877253),(1435,8892375579808234807432),(1436,633893310309008307953238999184),(1437,9335137994716478775460),(1439,1139537714687320237),(1440,9003074085041173471428),(1441,2335001),(1442,314474553190480612527532630071),(1443,14020097521899197530172),(1444,16980598988),(1445,9445872513900546326716),(1446,2007164),(1447,9224218816401005355167),(1448,15237582615369187237914),(1449,9445881507353758081174),(1450,1153061709118447831),(1451,1148557009979449559),(1452,1148519072331612310),(1453,732891937394538162075562434568),(1454,8523395679382683590806),(1455,968375087236792470),(1456,12544308439912180023381),(1457,111225861386506744800010320),(1458,8707908163813708046537),(1459,9224218816401005469869),(1460,1711436584052031539),(1461,56497179843332090279079678533438210133),(1462,3121493),(1463,1720444882952634419),(1464,94905362591999278646181930),(1465,103367511432038939215175702),(1466,21925022544270619997533192343187797238602540474508),(1467,77078097870493995442331826),(1468,74357719596934553090203814),(1469,3579442487414641410322552247203667400775172121),(1470,131403519107230),(1471,132504104607902),(1472,140204713058535),(1473,132503030800542),(1474,3121463),(1475,9076811514592278274246),(1476,9076883580983483097286),(1477,77380587593335932066791632),(1478,9408979020804519690448),(1479,77379554481081765521449168),(1480,76473819455154515420578005),(1481,1040457422299799716),(1482,97318457319582),(1483,122607426191521),(1484,1098984424501346468),(1485,1031430430090625177),(1486,1153027618821578897),(1487,217897094246444159215878742038),(1488,130306759295147),(1489,1126003273486491802),(1490,77380587606848380014993601),(1491,51513588684945883987831368965108867097),(1492,6936818042713054306450),(1493,732891636823294734149783724068),(1494,7708197100478817945883887129821220),(1495,14056711752231344865328),(1496,309520072654903379307241332784),(1497,93695551328666912121307177),(1498,1040457422434017446),(1499,84628312650750552139096089),(1500,9335110950025413558412),(1501,2629913),(1502,73753035317191153861034117),(1503,3514649),(1504,128655344099495),(1505,93696104717478324525719593),(1506,732891937394506636878170759173),(1507,77380144848943669944123561),(1508,77380144848956864553558185),(1509,73753182900152593737392292),(1510,84628054328774576985866265),(1511,84627943648310134728556569),(1512,1531332181376041045),(1513,84628386424220446141784089),(1514,267425577441670136964386725924),(1515,12544240882069210308681),(1516,881516070650823149021779632196),(1517,881516070503235678486194061348),(1518,1531279405153427529),(1520,107598567396306945705582628),(1521,13134568225872584286281),(1522,287236245069096510587331256361),(1523,11806208975238779568153),(1524,16980598910),(1525,11806208975238712459289),(1526,968375087236694163),(1527,1531345375247114308),(1528,106389641527147773028802592),(1529,10478164998021112397841),(1530,9003096605238333579428),(1531,1031430430157848745),(1532,2109531549120834369277268628602888),(1533,1107986675685277843),(1534,138001058816147),(1535,27203635112165480195047428),(1536,9076838516946374115497),(1537,185270796533776),(1538,108203546837467422882717769),(1539,14020088513050473963580),(1540,10330613570577136689177),(1541,232759024658453856363122933785),(1542,106389641527147772021833753),(1543,115154464449364470646194244),(1544,108203214751036999385817126),(1545,93694961032856553415655449),(1546,2535588436701712380475322606780464),(1547,2535603292889062655211325952065584),(1548,562998337637859387),(1549,309521886043754414385807376444),(1550,9076766473646993752159),(1551,16624427273292065200537604),(1552,1531291499445813333),(1553,12544348973408136634450),(1554,3800475185030400983044),(1555,34155954888303855178162201),(1556,309517654655852345188011106340),(1557,12581620763924523319328),(1558,38387305919409498815537198),(1559,4612235510914080219196),(1560,3300651856152882949797695300215089977597427716),(1561,1785012995462407642489164067422216),(1562,14020097521899197440060),(1563,1711436585662947387),(1564,13423091849),(1565,9445872512250876231885),(1566,70125113957525223174881433),(1567,84628054391824972708519944),(1569,76473265998789109007851653),(1570,16040427691),(1572,111225344855152483302449200),(1573,103367511405016791560798230),(1574,15237393441090730926099),(1575,9076793500193768792262),(1576,131407546106060),(1577,77380144830936419401334960),(1578,9076626847213796319401),(1579,12544308438262644121625),(1580,74357461315493724436447433),(1581,14093884498194169839678),(1582,995415926790119602),(1583,9335178527112722612397),(1584,881448370804924729788667174985),(1585,38387305910397901178519568),(1586,75565907353110007013163154),(1587,1085495068914647213),(1588,9445818464106203160752),(1589,9408924974309784903863),(1590,9224430486133851701421),(1591,1058449279075934381),(1592,37783433282890696774795324),(1593,9408965512754617917655),(1594,8154384221869138354346),(1595,1153061708849979611),(1596,968375087236792479),(1597,1058449279075893418),(1598,77380661380305079072645321),(1599,9076766459352336187539),(1600,46525028593736398275396635206265077785),(1601,732891939128536614101445804040),(1602,812119194395164532798566768648),(1603,32040076422541273759055902),(1604,1112518865702125732),(1605,1148548761762881719),(1606,111225344855152482161369129),(1607,8781695141208057897161),(1608,940937193163764738970788470844),(1609,886400735498763035597401940009),(1610,886403455877045606089044189225),(1611,126456052408487),(1612,9224218816401341014189),(1613,10367507069172064059424),(1614,34155733455309678097801241),(1615,93998336303003415255498774),(1616,12544200349672429658117),(1617,314463368523486144181328592904),(1618,314470925933374892578030592041),(1619,16624242828369326241873924),(1620,314470925933212749247818432560),(1621,146090526637718666236546646020),(1622,137451504246938),(1623,74357498236005667501949096),(1624,767561209928672056132652630020),(1625,9445872510600199241901),(1626,17282053186914574332031971726914273316),(1627,21104030021522241194728418450864570425),(1628,8523427204579471048872),(1629,4259864321440170894869544279904479809655734327),(1630,609138438975003869461706629321),(1631,279803768465896887926399508505),(1632,972895723387936791),(1633,34156065550755547924774942),(1634,591770401612141241859758727209),(1635,124825391170226766032961571),(1636,5679292583093809250455823604457476),(1637,7099685195567189678545216538845214),(1638,732894658104826098746225098777),(1639,1139539913710731452),(1640,14093884491596093177915),(1641,12544308441011288948761),(1642,279807093712985200344504475696),(1643,12654862782119964491784),(1644,117658348617879),(1645,1080995318115123374),(1646,3300891446510976962897089979700700395805548552),(1647,881448370804924729788666847273),(1648,14093884482798926438459),(1649,309521885896220999688657412137),(1650,8762315419703454934987397010759688),(1651,30528955996465790573682713),(1652,130568268631434944645201956),(1653,33853834064321745101848592),(1654,1783495275789672464),(1655,2576145825245948775514051157762080),(1656,27040902729817757025141439980965672546820732166152),(1657,147891428212812),(1658,973123633853098195695608438866),(1659,11806488200064876871705),(1660,314470925933356867184874709048),(1661,141304359002208),(1662,141304223744096),(1663,12987016787981905887249),(1664,10330573033781437079569),(1665,8191345279406278180960),(1666,1098984424568447140),(1667,17047404663),(1668,107598678076773038303813667),(1669,1765480877145907216),(1670,1139541013557977306),(1671,10330573028833634754577),(1672,9445872513900143747292),(1673,96717644530288698296041497),(1674,8560329705974398525551),(1675,7748489600081334899592378496737342),(1676,500914421643819637894367853433639535886352),(1677,135252883726502),(1678,732891939054749633958316810245),(1679,1022575349041176426090307477539),(1680,6287839149721668752245907385352196),(1681,732891937394538163725098360867),(1682,1153027620096893088),(1683,32702415033070578003113039550061421117133556039684),(1684,1139538264443338925),(1685,9003074084491283210404),(1686,84628054283738580108173337),(1687,114852565098911132782657613),(1688,14020088513050473832525),(1689,532372554500314458727791304864),(1690,115457101795695841719967806),(1691,11806208974137992618001),(1692,8892402624498562048102),(1693,102762974726249779869425732),(1694,126034354072504369630486533),(1695,1031430429889413293),(1696,96718751334932021089001513),(1697,3726688208735562776580),(1698,9445881518900375281886),(1699,8560118007651766509701),(1700,2393542236975084175347634990661640),(1701,84628054252200738265702408),(1702,208915598581819),(1703,9445872510601272983739),(1704,1032478869355459469938767912995),(1705,14462751817976563679278),(1706,11031657420266587078702),(1707,12986944727638819987479),(1708,107598678072269438676475945),(1709,132506655170733),(1710,115154464377298079441371204),(1711,1715922041469313092),(1712,32039854840911264733069325),(1713,314472436758432362858675626022),(1714,9224480056518695936147),(1715,38387564200828335626313769),(1716,12544348973407935283225),(1717,3121481),(1718,106390084321065884673712153),(1719,10478164998022051913753),(1720,106390084321065884673318929),(1721,37783101264013718066782233),(1722,19275915537287626663686616996913905672),(1723,309521886338974379358422736964),(1724,37783433354953238614933529),(1725,8523368657784315240595),(1726,2535603292889062637183731960750121),(1727,10330559527382212223001),(1728,155588009607244),(1729,20771662155537440301522509057554415676),(1730,7221379650771432515789579843346473),(1731,12581075805825126285320),(1732,2352977417163207235220784388685832),(1733,107599010100150317097525289),(1734,9445818439364708245664),(1735,1115653860228999157785186401443844),(1736,562998337637744699),(1737,37783433323428041223381052),(1738,14093884496544365551703),(1739,37783433377474536360345636),(1740,106389641527147772827476000),(1741,2892057),(1742,2535603292889062664220725840674864),(1743,2576175539736601717350269737992240),(1744,9445881521099734081711),(1745,9261373532570816012486),(1746,216057726263300),(1747,26295833830209098598187012),(1748,12282388612),(1749,3911101602428839280644),(1750,14093884494345342009395),(1751,84628054252205136379322373),(1752,1153027619291398205),(1753,37727754299303043124454777736270461246021935972390),(1754,72846340934460285912645768),(1755,819743653069250706),(1756,12544308442111605907481),(1757,12544321962256336855065),(1758,38387305919409498479984711),(1759,1107988325019869334),(1760,1098981125765046441),(1761,128654404575399),(1762,215510050996295),(1763,7261360160768445546277880891457540),(1764,9445881521099733590183),(1765,42540184510210216843025164645447368877),(1766,31133566489239492302782489),(1767,63477776521382655188393969444926791741),(1768,63475018331581814569481299687585071127),(1769,1040457421293019305),(1770,139104127590618),(1771,89464679944441726964629529),(1772,2941271),(1773,10330613578273718198297),(1774,1139536612759584937),(1775,2393557092557860895834081910267926),(1776,35062427860561294908866625),(1777,883923342897642492283918254105),(1778,2810197),(1779,292188911588520834529724375110),(1780,2393542227604802178607948161531912),(1781,9445872510601273368764),(1782,111225344864159682825420845),(1783,4949492321115697447297210518143141),(1784,767547911855336759653988171780),(1785,103370499912668569821437974),(1786,770037092184147794407211909142),(1787,633902075796053851399440351440),(1788,13023973340269211557975),(1789,6937351636593147726148268479406105),(1790,14093884494345342271579),(1791,4686026979260921790480),(1792,96718751551107551981854752),(1793,108504929629537204097810440),(1794,103367511432038939215175750),(1795,1139511872741286057),(1796,7748648029807043737514206829142054),(1797,1022576860198437436877838008382),(1798,1026942225304035460),(1799,100066162573463),(1800,74356907868128918665347224),(1801,1098984424232820900),(1802,107601666485343975495213154),(1803,11611185298),(1804,2576168111189339567418230960414761),(1805,9002984002601856041053),(1806,38386973832960382815485977),(1807,12987070831177568550937),(1808,111225861386506744732852297),(1809,1044936279962468485),(1810,1785012996067018162277865350152200),(1811,38387564236874176417480720),(1812,38387305887873854989656080),(1813,2941269),(1814,32040113316027771239383056),(1815,115154538146259426014183446),(1816,96717644530287598515855377),(1817,1711436585662898236),(1818,604184865318240770800217260165),(1819,314473646385435442613838135344),(1820,973114566983012863045458378756),(1821,8191327264458147430423),(1822,2535571101913720717392102952157188),(1823,103367511405016790554009622),(1824,106390084249006641368006681),(1825,106390084249006641368277017),(1826,4990007617582793537179848369430674),(1827,14093884494344469831742),(1828,106690950460167170545598472),(1829,38388006967746293205008420),(1830,38085074455495893823619102),(1831,96717644530287598515912729),(1833,8560118005452407636007),(1834,10330901809199625478152),(1835,114852565071885135562563644),(1836,309517654618958859791048974396),(1837,77077913403062606678589614),(1838,13023694084103609909280),(1839,9408965510005369086167),(1840,9445872508951737442492),(1841,9076883580983483097254),(1842,8892375584755768672420),(1843,1085496718316462281),(1844,596743925312056704696082268300),(1845,9335115478367811158212),(1846,9335115478367945400516),(1847,1139543212379906244),(1848,108203214755541699262816303),(1849,886403455877045606638934573094),(1850,107598678076773038304157764),(1851,1711436585059000380),(1852,15385147566806989996117),(1853,94905178124557991190831130),(1854,84628386370167903757795353),(1855,1139543212782469324),(1856,139104396091610),(1857,126034354072504369630707748),(1858,125905424130194),(1859,309521886338924840862033084448),(1860,8560118005452542083217),(1861,12544348983853429989401),(1862,1026937276964839561),(1863,1153061708850012379),(1864,117658147291287),(1865,10330613570577740668953),(1866,135801967747167),(1867,139100905529407),(1868,3800421132487614603289),(1869,70125113957525223174865041),(1870,9076626847213527654544),(1871,38388006967746293205270566),(1872,1067482316853887130),(1873,15385107025613915070489),(1874,13208440776058035019814),(1875,107598678099293235598630948),(1876,970660447901533819813868453904),(1877,13134644792563942072356),(1878,124825944730198607066210326),(1879,15053106174030913511514),(1880,14093884491596093153335),(1881,103065279977135281921499158),(1882,4807505549160268381303404256886916),(1883,9445872513900344737885),(1884,14020097521898190544941),(1885,37782510954693660796002329),(1886,7748194941032397654710043956985872),(1887,16980074650),(1888,4612235505966143651900),(1889,71946331441728036341450771098369130500),(1890,314474553079809160784839671856),(1891,14093884496543895527471),(1892,37726427281082337590363286934213750183708812623888),(1893,13614260143429065211996),(1894,8560194582591138570249),(1895,114852638899398226502713389),(1896,74357461130824696754151574),(1897,8449545644995675234437),(1898,70126220762173494709846185),(1899,304564685535939171768556896278),(1900,69521425950584441127706761),(1901,1153061709319946462),(1902,37783433354948290946965564),(1903,14093884498194169970782),(1904,116561924391109),(1905,1085496718316232877),(1906,107598235323386772274618404),(1907,999917328065290387),(1908,4523291815260892357877393992957984),(1909,9003056068993060470853),(1910,1878069771338743868),(1911,14056991003448674074683),(1912,4685981958111478079561),(1913,70124486732194071404748933),(1914,70124818809616195195641989),(1915,5071211532096714180510736499228824),(1916,1237124),(1917,567041525171968865198253875364),(1918,9076640358562769789097),(1919,574464631308560197744541761668),(1920,7932928714643804110992),(1921,13245334264205453803579),(1922,6789226075724600008856),(1923,1107988325019869350),(1924,15938441791631633563716),(1925,70125113998062017867710609),(1926,1126003272882274362),(1927,1112518865903722660),(1928,14160674900),(1930,881448370657337264748827320325),(1931,11843206042877214007318),(1932,77380587633871627247648941),(1933,75566534542408513138040986),(1934,124523639533361798771671076),(1935,292185285143143915815728390182),(1936,7969822190145161552008),(1937,166077403523357974247707965192843230068761),(1938,9408668240540568248489),(1939,9076667379610442473622),(1940,132507057823962),(1941,7707630123940271789831983196258320),(1942,1067482316921069746),(1943,73753367385609378811625636),(1944,20771662145633012960815346511126167597),(1945,693275741697817789794676293649),(1946,63473212966842433723160157218182742092),(1947,9445872508951938695356),(1948,309521885785355860172880551948),(1949,12544348973408136634436),(1950,77380661380311127393173680),(1951,132507057733676),(1952,74357424408490929508909206),(1953,9445818464106941358256),(1954,141295700803680),(1955,9445872513900344877244),(1956,93696104703966974746763283),(1957,138554573095021),(1958,11843381721201470439484),(1959,1085493417231065254),(1960,1607835650412421188),(1961,9445872513900546457788),(1962,14499604742936513888260),(1963,8707709976289488437381),(1964,93695551328666912121233430),(1965,792310943992116007042155880473),(1966,968375087236792486),(1967,309521885896220999688992956457),(1969,124825317342716425280978979),(1970,12581242475301330321500),(1971,2535603291981925496576195246571593),(1973,65289669010057028514939041),(1974,114852565098911132782395437),(1975,96718234826099057001693225),(1976,14020088508101262155836),(1977,846786653983331405525146026057),(1978,519972560685230349693739383560400038772752),(1979,21762362033682434496790537),(1980,96718234970215894344990737),(1981,21763210610933072167829513),(1982,1139536612759625897),(1983,14647102133782165250066),(1984,109957136162841),(1985,125907571875986),(1986,9445872510600534786221),(1987,881448370989410184924271845417),(1988,13134617770966043172905),(1989,881448370989410184924271812644),(1990,128657827537100),(1991,609139345632430052991292842185),(1992,103065464543666207076425796),(1993,1139541013222318291),(1994,9445872510600534786092),(1995,8634071634176523067570),(1996,101167350997015),(1997,693273020692386448246155976712),(1998,74357424408491479600349384),(1999,1148550412170936464),(2000,77380587593335931865243849),(2001,77078097897519442973647031),(2002,77380144848956864553296030),(2003,9445872513899673854140),(2004,1148550412171428044),(2005,633898146455031147735266369681),(2006,9445881522747860590797),(2007,75566940623001156840734867),(2008,1107988324952621206),(2009,77078356178967970356887740),(2010,15436791927),(2011,9335151508814097318052),(2012,9445881518899905437900),(2013,1108003718182658180),(2014,2576175539735826855007336274624572),(2015,128452205509049651562856456),(2016,13023694083003829846048),(2017,1053966022695665877),(2018,9445872510601272975533),(2019,76473561142190688196698276),(2020,73753035317191154129772708),(2021,1351826),(2022,9003074083391569952901),(2023,9445872513899338145965),(2024,9003056068993060470917),(2025,1745042),(2026,213),(2027,1098981675520901266),(2028,2576175540642705673637249776287769),(2029,38386973832963681820303416),(2030,626471413245770012428850528456),(2031,5152358512554269436051270160318637),(2032,5192923331761572853466408125366472),(2033,14647169680630219948036),(2034,846789374619841371450957799494),(2035,846786653651262990050518360095),(2036,37783433390982036238041153),(2037,126455314186407),(2038,5071211536932417458968703106613398),(2039,76473561187226685007274148),(2040,628950013739467289273566757052),(2042,15302557813),(2043,314470321470447076363901190160),(2044,519972560624373214339712840870015934119952),(2045,103912372666431),(2046,15301664867),(2047,9335097462319832662180),(2048,619044377066945490596765434006),(2049,1139513522411421860),(2050,13134644787066249257001),(2051,58488181990143066109975961608384659472),(2052,72845750530553638397550728),(2053,3137877),(2054,9224444023324234522794),(2055,65289410742113251424796772),(2056,1022576860198437436877838204966),(2057,116554742833239),(2058,100615582834820),(2059,125732122559045669837373448),(2060,881448370657337264749968433157),(2061,1044962120431427623),(2062,109958210052137),(2064,105565331456057),(2067,562184856114998418182146034727170290942007),(2068,574473094970082794893888233608),(2069,7748648029807043521338126113316911),(2070,93696436957031684236566569),(2071,968389928965857426),(2073,63473212956937401439810727507025707024),(2074,8707908163812029923461),(2075,4605397923188855557510342835183903074507218994),(2076,11806479210458210877496),(2077,2576106208746360424797226668498987),(2082,132506788896870),(2083,1144037465621479585),(2084,128108473950310),(2085,8597214155577890512967),(2086,626468691797418628885884731524),(2087,106389641527145573804253216),(2088,1052287420956589408367241674790),(2089,12544240884268300673101),(2090,76473228907119484884852900),(2091,5192923331761572776894766347935922),(2092,1022575349041176426090508730387),(2093,15975317257132863463449),(2094,11342749796),(2095,9002857885317467545746),(2096,1098981675520942226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2459797,get4 s2459797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2459797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xece50d832b1401 0x3c18f80151505 0x8c1fe400f8f2a 0x8e19389fc802b) (w 0x290c20fc2e32005 0xe14210ca21030e 0x290c20f8a208e4b 0x28f467386909023)) (q (w 0x1c843a183f90a1e 0x11b47a38b7504c6 0x242bc801f089a 0x12fc11b8fdf18ba) (w 0x29408387d903a2 0xb8c3ce83711d7e 0x283414a88a687f3 0x41c0b183a507f2))) (q (q (w 0x290c2ae81871d7e 0xe3c3928a49063e 0x203c001800f071a 0x3c392838b0766) (w 0xece1c28a210006 0xdc41b7841b141d 0x21b47bb80fc87f3 0x3664827858113e6)) (q (w 0x143c47781ed1c02 0x9a4262458182c6 0x21b452f881901fa 0x25f44c4897f1572) (w 0xef456d85870b02 0x7b4700886b10de 0x9a6287816311de 0x16066108ac30b01)))) (q (q (q (w 0xf7451f8d5b1479 0x25345068a411ff2 0x13142de85b90522 0x297c4c08dcf1842) (w 0x227411f82a31572 0x344c55b88991136 0x3a40a881ed01fa 0x15742878af102c6)) (q (w 0xecc5248a470046 0x25644fa40238006 0x220453288511162 0x2532074c28d0536) (w 0x2f742de806100fa 0x22bc52f89850242 0x244c48a891b1572 0x6540c680e90776))) (q (q (w 0x29042158ff5147a 0x162c2c38a35120e 0x15740a88adb0b06 0x1a3417c8a0d06a2) (w 0x280450d87cd05c2 0x290c19188110f3a 0x58c0c384bf063e 0x29475f40e98a1e)) (q (w 0x16020f6c1990176 0x290422582690a5a 0x3f7c0f686dd08da 0x280450687d920aa) (w 0x290c3ce81871442 0x3a4574841b097e 0x291c001800f0046 0x15740a883a5101e))))) (q (q (q (q (w 0x292428781630766 0xa245bd83bc82a3 0x3a4287855d02a2 0xc00783b30046) (w 0x5465248163148e 0x5441fc8ae91441 0x29240118a4701d2 0xe001800f0766)) (q (w 0x1fe440c400f9472 0x8e5358ab913a6 0x3a65298e1713fd 0x54629984ab0221) (w 0x8fe00c80271b69 0x2802134c7bb1801 0x1adc58243b394a6 0x18c220dc19107f3))) (q (q (w 0x140c2018c4b1bb2 0x106e3cb841a8857 0x14ce01280a50011 0x160635d86f91b3d) (w 0x1a4622487e118c9 0x3b123a1cf210011 0x3c7a3fcc6f90cae 0x154c3f648498cb2)) (q (w 0x2c143e684209127 0xa7418f86b71c6e 0x1b5452e8b3a8843 0x129c2818f72920f) (w 0x32dc1d88e36929b 0xd8c54943b18f82 0xd8476749ff8f2a 0x195c35983b0941f)))) (q (q (q (w 0x26445f18a3c8763 0x2a4e3ca87eb13be 0xeea561c6611401 0x1df43514ae98536) (w 0x20142b68e8095e3 0x1f34510837114a2 0x2cee41f879d0f7e 0x5661af815915d1)) (q (w 0x1e542b48d5d13fd 0x1b5452e861495d3 0x2cf63cc883f0cf6 0xff422384931bed) (w 0x1b5459e8a5d1886 0x197451e8a41107e 0x28fc20986550cb2 0x277c4c88be287fb))) (q (q (w 0x2ba259eceb90d82 0x182a574c4a70a06 0x241a11ecbe3047a 0x39d42654907907e) (w 0x2dee3dc8cbc96eb 0x389a5efc7690995 0x434097848508f2 0x23cc73d881b0e66)) (q (w 0x244c48c89011572 0x37aa620c7cd04f6 0x15d42b6844b1d02 0x1f5c2d64c4394a2) (w 0x200a2d6c8030bbe 0x3a0422585df8aea 0x263c11e8340988f 0x8f61ee85e71206)))))) (q (q (q (q (q (w 0x3bba483c19f120d 0x2bf2632c9ff070a 0x388c77f4cbd96da 0x28c46328a209b6b) (w 0x32da632c6bb141a 0xec632b83b1074e 0xec465bc269147d 0x280418f8a3d1e96)) (q (w 0xc8c50d82e1064e 0x29243908a430f2a 0x1e843e08c648763 0x14c402c8b1298cb) (w 0x15a408f812118ae 0xe3c1d78dc1141a 0x280c2ed8ec71442 0x2ae445a89590c26))) (q (q (w 0x1fac4ec89e513be 0xd8c3e0879518ca 0xb843d083271402 0x32dc18f83231436) (w 0xc7c00785af0762 0x286c17083271402 0xec65248a430646 0x31966e08d911441)) (q (w 0x28c35281990011 0xc7c1d383171526 0xc540d58dcc9b9f 0x345a6ecc31f146a) (w 0x27fc76089d91572 0x6643e080090146 0xbdc6e78a930d4a 0x31943b88dd90f82)))) (q (q (q (w 0x14441ee8b3d141a 0x28f418f83271402 0x29241918a1b05c2 0x103c50682bd06c6) (w 0xc9c5008413167a 0x28f41d88a411486 0x2a4217bca49147e 0x24005856917e6)) (q (w 0xc5c05e80a301ea 0xc9c18f838f075e 0x2a4e1918a1b05c2 0x251442d84ab1d81) (w 0x18140c6819507c6 0x179c3e087950c0e 0x4bc7644b3d8d82 0x564090811f00c2))) (q (q (w 0x22d448e81550ad2 0x276455c8ec713ca 0x2cf431187c11d72 0x206440d86ff16c2) (w 0xc9c3ca83231526 0x25644f288b510da 0x2ae476389df1322 0x290c3e08eb913b2)) (q (w 0x129c76046239492 0x286c31187bd146a 0x290c50687c10646 0x1ef47dd46239492) (w 0x2cf613680089527 0x8fc5f9ca931469 0x3c31184ff0a0a 0x19fc1918a1b063e))))) (q (q (q (q (w 0x29041938a01144e 0xaaa311ca490762 0xeec763812100f6 0x279404e8ab9116a) (w 0x27fc2b4812313b2 0x70c1c2807502aa 0x370410580491442 0x8dc0cb82bd166e)) (q (w 0x286c18f83630c46 0x290c3e087950646 0x125c1938a010cfe 0x29241d88a41144e) (w 0xd84311409d801e 0x22091ca43141a 0x48c59b804517f6 0xb8418f809d0ee2))) (q (q (w 0x289c33f83231436 0xec452083271402 0x3a6c03a409d9492 0x82a091c67f1706) (w 0x19fc5c181230386 0x28fc17b809c8c47 0x280418f8269147a 0xc8c50d82e1064e)) (q (w 0xd3c1be409d9492 0x319c36487831b86 0x41c1ea86190c36 0x22d44ac811f098a) (w 0x27fc2b489e513be 0x104c2888db502aa 0xbe433d80e7074a 0xbde17087a1033e)))) (q (q (q (w 0x14642d0823f1679 0x277c4ac8c57146a 0x19ec3ca89ff0ad2 0x1faa59ec19f0c46) (w 0x28d435283d5197a 0x1df43de8f0f0c36 0xd8c17b8a27167a 0x2743d0819f0cf6)) (q (w 0x1e543e083b11482 0x280418f800f1486 0x29241918a1b064e 0xec61708314813b) (w 0x2b7e1c2835515bd 0x67c51e8ff507f1 0x2b7c1fe8811030e 0x203c0e38a3f02aa))) (q (q (w 0x283414e87e7063e 0x28041918a1b0d1a 0x55456f43f9864e 0x28f4408c19f1022) (w 0x1eec51a8a3f184e 0x12fc1fc83b10f7a 0x283414e87e7063e 0x28041918a1b0d1a)) (q (w 0x331c78e43f9864e 0x207a56fc5e7031a 0x216c4cd89450dfe 0x15543b684ab047a) (w 0x2b7c26284c90ace 0x296a613c3dd0356 0x48408d85550216 0x182c37f86c30496))))))) (q (q (q (q (q (q (w 0x22d4531881f17c6 0x25544af895b14e2 0x6ac56f85e7184e 0x5c674481f87ba) (w 0x2b7e02e81950062 0x23ac62580eb0849 0x2f5c4aa895b12c2 0xec43de8a350806)) (q (w 0xff42f38adf103e 0xc7c40784bf147e 0xf74288868d141a 0x207e0e383b081d7) (w 0xc7c0758adf8f76 0x3fec1b88a2102aa 0x310c51e8ff506a2 0x290441f8b3b120e))) (q (q (w 0x1f9c00784bf07f2 0xc8c50d809d0f3a 0x3ae52483271402 0x195c58287250841) (w 0xc7c51e8ff50d6e 0x1f9c18f8811053a 0x286c3468a0d053a 0xfe61938a010646)) (q (w 0x29041fc8adf147d 0x286c04e831f097e 0x29241938a010646 0x10e428c841087f3) (w 0x125c33f8045047e 0x1b2c38f423f804e 0xffa210c74d0e9e 0x80c18d4725966a)))) (q (q (q (w 0x104421087250872 0x28c5fd877b0f7a 0x188c039823f0176 0xb84073880f05ea) (w 0x310c25f84970cfe 0x2804483879d107e 0x289c1fc823f84d2 0x286c170809d01d6)) (q (w 0x292419383231402 0x27fa04ec00f063e 0xd8c55480eb94fa 0x106e32f841a87f3) (w 0x342210c5e71ebd 0x228407b40d182aa 0x228601d81f89023 0x2b7e1a08181037d))) (q (q (w 0x5542b489d71afd 0x22744678cdc93af 0x375c74188cc97f7 0x309e332851107ba) (w 0x20460aa881113fd 0x3e24ebc51113ad 0x369c07c4cbd9136 0x21b446a8d3702fa)) (q (w 0x235414a8bc5123a 0x5fc0c181f682fb 0x34dc6a08881116e 0x316a0bfc91d11aa) (w 0x24e44f9842509c2 0xc0416b81be8307 0x29ac4628c13037f 0x2eec67b41f790ce))))) (q (q (q (q (w 0x263c02d48b79afe 0x6444ea88cd14be 0x16e01d809d052a 0x24e65018ab51809) (w 0x2f5a0dec8c50379 0x6fc18245038a06 0x389c4a180c51186 0xa9c42741bf8dea)) (q (w 0x1814395872907c6 0xf743318bd8909f 0x1a642fc48c58a22 0x2ad60aa8b9e93ab) (w 0x32b25ddc6dd1f89 0x2f161708fed1d22 0x29245ebc7c107f1 0x33765218a411402))) (q (q (w 0xd8414e8baf141d 0x32b43b98dc0941f 0x47c14e8107141a 0x279448e88b5077e) (w 0x5541b1856913fe 0x2745108a1b0656 0x33741c583850f82 0x3445244baf9492)) (q (w 0x2ebe04e8baf19bb 0x33a60af82a70779 0x2d865db8b61159d 0x3da5d7cbaf1481) (w 0x36941824bb782aa 0x36d65d78a429a83 0x317a6e7c0e100e9 0x1eec51f4dd78a96)))) (q (q (q (w 0x37de14181ca9bd7 0x36fa4dbc7b3136d 0x1edc7d84e238f6e 0x394641a8fac9c6f) (w 0x9b273ac7991f6d 0x19c40cd426d8f7a 0x3a0e3db8fa28337 0x3eca267c79f099d)) (q (w 0x1e745594e9b8fa6 0x30463d68c109567 0x4022762c7991fdd 0x1eb44a64ec98092) (w 0xdce1b99054929b 0x2e92518c7a11461 0x1eb44244ba58f32 0x32563d38c949093))) (q (q (w 0x3f72536c35514d9 0x1ea47f24ecf8f32 0x324e32d8c929dff 0x3f6a789c7972031) (w 0x20fc6214f1d870a 0x386632f8e189887 0x2c9271ac1a11c69 0x1edc2d34b258cb2)) (q (w 0x13be3b884ee8b4f 0x382a6b1c3951ac5 0x111c8264e0b8f4e 0x3c863d390109e3f) (w 0x10aa540c3711501 0x1e5c306442b8f5a 0x27a61cd89e88c1b 0x3e3a5d6c7931759)))))) (q (q (q (q (q (w 0x1edc58f4f5f8f72 0x345e3af8d16963f 0x141a56ec16115b9 0x195c58245078f5a) (w 0x1d5e3d78756960b 0x3c8a066c7b10199 0x1eac8134f238f62 0x8f632c823c9ec3)) (q (w 0x349a1b0c36108a1 0x11944044d278ebe 0xb8c5184f6988c6 0x2e964208ba49463) (w 0x324a77fc5011dfd 0x1e9c0bd4c938f5e 0x2c963d68b2482f7 0x3d7a6b1c7ab1ac5))) (q (q (w 0x5944774f5f8a2e 0x8f63cb823c82cb 0x349a1b0c28d06c1 0x1a3450648ef894e) (w 0xf8c35a8b749a4f 0x2ee400f8f1e96eb 0x15542b390329773 0x3dce1758aa69e3f)) (q (w 0x202c1a686a5049d 0x48408d854b020e 0x2dbc182411b8fb2 0x2ae4535812f0256) (w 0x17cc7d78aa6849f 0x6c4704434d8f72 0x2dbe55c8a6b0dfa 0xb543e68adf13a5)))) (q (q (q (w 0x4a43b3830495bf 0x2f5c5214125824a 0xcac18a4bd79492 0x28fc5eb8a01038e) (w 0x36d43d387a505c2 0x36d43d58a1b0e42 0x1acc4624bd78e42 0x100c1ee8e029b6b)) (q (w 0xec51a8a3d180a 0x28fc52485110cd2 0x21b41d58bce980b 0x28d45068ce502fa) (w 0x19a401d838d064e 0x28720beca490a22 0x5f451f4ce59fa2 0x104c3438c051a52))) (q (q (w 0x3a4418e877d0e42 0x3fac52480e71d7e 0xdc417087d9068e 0x10ea0bec1d117ae) (w 0x9c00c84390baa 0x28347c280a50012 0x1e7451e8a270836 0x3c15183711d7e)) (q (w 0x2744271443b97ae 0xc9c680845716c2 0x10ec51f45d5894e 0x74420887210d06) (w 0x2474554417d82fa 0x1cac50689c906be 0x10ee15186a50dc6 0x229c2258c6f1419))))) (q (q (q (q (w 0x202c2a585750ada 0x1be432f81550876 0x292419382a3147e 0x5f421dcbd70fb2) (w 0x3afc083800f0f3a 0x2aca0becbd706e2 0x283463785f9205e 0x3afc51f8a3d0836)) (q (w 0x1ef480080df01c2 0x106e1b887d903a2 0x10ec5eb817d0546 0x1e741b88ebf020e) (w 0xe14510800f17ae 0x7e446a8f0882fb 0xc9c151803b07ba 0x19942538a490a0a))) (q (q (w 0x7cc0c58da68bf3 0x21b446a8bb71a1e 0x3efa453c505064e 0x1754567889f006a) (w 0x115c26381c10aaa 0xa8c4af896b1392 0x19942538505064e 0x36bc45345d59492)) (q (w 0xa8c0aa85d510da 0x19945248505064e 0x3fd451e85f90bab 0x18841c6838f097e) (w 0x2bc25e45f982fa 0x6ac2fc8a34815f 0x29240738e91063a 0x3afc057878f0be6)))) (q (q (q (w 0x1f643ce82e1097e 0x12f60be87bb17ae 0x13245ec84a90c01 0x62c0c98a5f131e) (w 0xf746bf8c271136 0x24322fcc6650a22 0x2e1c08b80e10282 0x289c20585191af6)) (q (w 0x12fc7fa87bb0bf2 0x3f3244fcebf147a 0x12e425b80bb1baa 0x227c2f9834d1566) (w 0xb843ce80e7097e 0x12f444fc7d90f76 0x5f40078a4917ae 0x382a0bec3851442))) (q (q (w 0x2e7c677891309c2 0xc9c1518155077a 0x28d452485050cbe 0x10ea25eca3f02fa) (w 0x1e7420d8ebf020e 0x12f45eb83710546 0xd54654441b801e 0xa8c51f841b1442)) (q (w 0x175220dca49064e 0x246406385f920a2 0xef45cf8ff5147a 0x1e3c0aa81ab0be6) (w 0x3a440578215063a 0x39c25f8ebf068e 0xb8419382a30f3a 0x106c3dd862102fa)))))))) (q (q (q (q (q (q (q (w 0x14145eb83710fb2 0x292444f8a49146a 0x10ee20d800f17ae 0x389c262845b0241) (w 0x206468785911e3e 0x297c44e8a791036 0x245c0638ab9115e 0xd545cf8913122a)) (q (w 0xc9c151815517d6 0x28d452485050f9a 0x2ccc50644bd9442 0xc340f981870322) (w 0x1e2451e86530356 0x2dec27986550cde 0x20642c186f1121a 0x233c20585191036))) (q (q (w 0x244c48b8a271572 0xa8c5eb8beb116e 0x3c1708a49064e 0x12f451087cd0f76) (w 0x5f60be841b0876 0x1f6444f884b20ad 0xe941c28e971442 0x1e745248721097e)) (q (w 0x203c68382e117ae 0xc360be87a7147e 0x106e3ce8aa71f8d 0x15a21dc5d71ed5) (w 0x7c21d82610ffa 0x3e1470b80bb004e 0x28f47c48a0d06f6 0x2dc45c382150836)))) (q (q (q (w 0x263c20585191af6 0x244c48a8a271202 0x12fc5f58355116e 0x7443ce87e701ce) (w 0x28843b087a5064e 0x1e9c51f830d113e 0x203c5248bd71a0e 0x297c669441b82fa)) (q (w 0x106c51c8ab7122a 0x5f43a8875f061a 0x2ad20bec2a31492 0x286c1c585050192) (w 0x2924151832702fa 0x3d843fa8cba861b 0x35fc513840b0a32 0x245c5358ab9113a))) (q (q (w 0xa8c0aa83bd1226 0x1ee41c58a49064e 0xc3451a817b147e 0x286a0bdc17d1436) (w 0x5f40bd830d8f56 0x5ec186800e82f7 0x2a0475f417b82fa 0xc361c28a2102fb)) (q (w 0x138420f88d120b9 0x1be4668881d1442 0x244c5388ab9196e 0xb840aa8ab5077a) (w 0x1a34506829d0656 0x2f5c0bd8a01061a 0x103a20dca490a0a 0x3f5c773826d0a32))))) (q (q (q (q (w 0x2074510858306e2 0x1e7451f86f919a2 0x2ae440f832b05c2 0xef451a89130f7a) (w 0xa7404e800f0836 0x554186868d141a 0x2f5c0bd8a010656 0x207c51f430d9492)) (q (w 0xcac18687a50f4e 0x304a186c17b1402 0x1eac5358ab91b5a 0x106c44c8bb68837) (w 0x14141c58a3f0df2 0x286c52483230192 0x7da21dca35061a 0xa9c14988990b26))) (q (q (w 0x55455a8bb71bbe 0x14143d5838b0646 0x188452480c9094e 0x286c0bd8a350876) (w 0x115c56641f7861a 0x1d943e487cb1996 0x297c501881d0ea6 0x31448989151572)) (q (w 0xe2c1918ab5077a 0x1be43d5800f0b5e 0x2eda21dca4902aa 0x2c4a25ec32311ea) (w 0x1d9c3e584bd018a 0xe2c5248a03103a 0x1be43d5800f0b5e 0xc47aa87568b27)))) (q (q (q (w 0x28f2018ca3f07fa 0x4446884c51bae 0x24bc0188a91080a 0x31406088811112) (w 0x297c4788bb701fa 0x27ac4f7886d11fe 0xa74506859313e6 0x12fc21d82a70526)) (q (w 0xc8c5008bd7101e 0x1be43d5800f0716 0xc65248155147e 0x1a9451e8657109d) (w 0x7b21fec80b18be 0x3e141fe843b8ffa 0xef4144829d141a 0x29ac4c788f31226))) (q (q (w 0x1e7425f88f711f6 0xff61b887d90b5e 0xa9c674887f1235 0x250c1a5805508fe) (w 0x25cc4b8897510a6 0x3b40dc81bb0b2a 0xc1418180c50182 0x1d8c3e487cb07fa)) (q (w 0x280c40e87530ece 0x5ec5008bd701ce 0x3c2d7838b0646 0x136c1868a1b0f56) (w 0x14440aa86f903ee 0x4478a40559492 0x18a4202892b10a2 0x8345768655147a)))))) (q (q (q (q (q (w 0xb5c16c802b0356 0x3cc18087590ed6 0x7b2076ca27060a 0x10144688a3d0dc6) (w 0x3b40628889125e 0xa2414e8a0d032e 0x23c467483bd1c02 0x247443688ff131e)) (q (w 0x1544f989eb13de 0x1f641b880310a22 0x28045eb80e7097e 0x1eac1c5832302f6) (w 0x1be40fb84db1436 0x29240aa830d147e 0x184c4f38bea8063 0x292419180311442))) (q (q (w 0xc3451f8a1b0716 0x25cc439803e8063 0x17475e8ccb118a 0xd7c08d805900c2) (w 0x3c2d7817b0f3a 0xb8c0fb84db0f56 0x3143cb8bd706e2 0x297c47088af156a)) (q (w 0x227407e8915131e 0x5541c583bd122e 0x29241868a1b0646 0x17943318c6080ab) (w 0x12dc5ae8ab3144e 0x1b4c373844b0b32 0x2f5c3528055141a 0xc43dc87ab001e)))) (q (q (q (w 0x2ad405e879703ee 0xe2c1de8915131e 0x5541868a1b0646 0x173c5b540559492) (w 0x2014405854b0b86 0x2f448a8a5f00aa 0xc8c3ce8ab5077a 0x286c3d5800f0716)) (q (w 0x7dc01887b9061a 0xdc43ec8a4902aa 0x83202ac79717ae 0x6427e863f0c6e) (w 0x15240048ab3155a 0x112c0898599096e 0x1f643dc880b0dce 0x65c1b9879d06e2))) (q (q (w 0xa745068f850876 0x3b61b8879d0512 0x67c5598f930c2d 0x1ee43ce85f30ce2) (w 0x1e2468a881c8227 0x19dc7b08cbb0b06 0x15427f8511144e 0x29ac55c8113147a)) (q (w 0x12fc07683bd1226 0x5ec5008bd701ce 0x1eac007838b0646 0xc40fb830d1436) (w 0x2b7a02aca4902aa 0x29e440d810d1292 0x240455c83930686 0x2fac1aa891314d6))))) (q (q (q (q (w 0x15451082d50f9a 0xe2c524832302f6 0x286c3d5800f0b5e 0x18840fb84db061a) (w 0xcac5af40318062 0xbe406f8fca80ab 0x3b42076c32b00aa 0x9a2089c32b0f76)) (q (w 0x27c44a411b8656 0x3ff4314417b8256 0x18120f6c6550cf2 0x23244dd420d8d7e) (w 0x9dc3498adf0e0a 0x2ae44e98b711032 0xa9e16a8a6b1202 0x6541f38ae510c1))) (q (q (w 0x231c428806d00ba 0x245c5358adf1186 0x2dc410c82171226 0x196c210430d85aa) (w 0x179c3b78bb28727 0x6f60de893e87fb 0x1aa435c848518c5 0x27b439587310bb6)) (q (w 0x1f04538899d137a 0x1b7450644218df2 0x11fe40a86288877 0x3f0a2c9c0290011) (w 0x17d479745c38ad6 0x106c80d83008b9f 0x138a20dc0c914d6 0x38a2297c52f095a)))) (q (q (q (w 0x39dc2eace330d7e 0x184e43680f28baf 0x226c53d85d70fd5 0x389461980fb0542) (w 0x55419387930f82 0x1acc7a68aa88baf 0x162c7f446378f26 0x108446846718f82)) (q (w 0x196c3e082a31c32 0x136454d44218806 0x1d4e71f8c1289b3 0x20323abc29517f1) (w 0x2ae453587cd1ba2 0x1eee44e8e928edf 0x1d4a3e5c6df0e9d 0x8a3a9ca6b12c2))) (q (q (w 0x3243a940238f56 0x1fd62f686288ea7 0x207e3e083dd15d1 0x212e435894b0919) (w 0x182c35f81931b55 0x1094499898f0c0a 0x138c25684af07c2 0x18a40d788150dfe)) (q (w 0x1e4c4b08a711822 0x12b620185e70cce 0xf6442583631a6d 0x244c4988425084e) (w 0x199c1c7838d095a 0x142c4078d070076 0x28d420184211492 0x30c1f08182895b))))))) (q (q (q (q (q (q (w 0xc9c1dc8e25123a 0xd8c285803b0cce 0x30440d78a4902aa 0x199c53886290dfe) (w 0x316c2c885e70806 0x12b44078d071572 0x289c5218a3d0b5e 0xa8442544af946a)) (q (w 0xef4063828f09c7 0xf640aa832701f6 0x244c4988425084e 0x100c25684af1132) (w 0x199c2d78a430842 0x292451a850b0076 0x38a2210ca27147a 0x29ec73b893b0a5e))) (q (q (w 0x1e4c42584271266 0x1faa256c38d071e 0xf6435f84251ad6 0xa8c25644af8f26) (w 0x12bc1938d37077e 0x1f04333803b0a16 0x109c35984e2895b 0x233c49a8b4719e2)) (q (w 0x245448b8a7b113a 0x1e4c3e084af095a 0x142c01d8667064e 0x16bc0aa838d071e) (w 0x292451a880f1a0e 0x2922256c36305ce 0x279473b44e38c6e 0x205c4e5870502fe)))) (q (q (q (w 0x369c27084df0bd6 0xc9c3c987c10186 0xe3c03689b91572 0xb7c4c3417f871a) (w 0x5fc40b80010e0a 0x175c06184e109be 0x34dc676806d1372 0x292419d87930f82)) (q (w 0xd8c1c6838f05f6 0x38cc79a40019572 0x2d1c07d86bf09c2 0x245c53d889d1cee) (w 0x1e4c3e08001122a 0x2ae41b18a49064e 0x5fe0aa8a488003 0x199c4b080010959))) (q (q (w 0x142c4078d070076 0x138c6f58a49146a 0x2d1a000c17f06c6 0x276469b8e770baa) (w 0x29241b180011226 0x299a000ca3d0f26 0x12bc73b8b470c06 0x24742708a7b0306)) (q (w 0xee471284e3122a 0xec33383270f26 0x1f0440c8a490a16 0x203c6838c5b0b22) (w 0xd8c1dc89e7146a 0x4524832702aa 0x289c5218a3d0842 0xd8c2eb8a488003))))) (q (q (q (q (w 0x142c0008a1b0192 0xec51e8a43146a 0x65138a491402 0x1e8c0c1c5c309b1) (w 0x275c5168f110a2a 0xe4c506836f18de 0x136c3e08a271492 0x292216fca4306c6)) (q (w 0x1d5a1c9c36313ae 0x3b8c0c144218322 0x5fc5208421141a 0x3c4428a87a309c6) (w 0xb7c51f8393145a 0x199c1938a4306c6 0x2924500803b147a 0x5fe00084db144e))) (q (q (w 0x29ec49d854b09b1 0x60e3d183b9122a 0xb7e524832701a1 0x3c4428a81550305) (w 0x136c3c982df145a 0x5fc50d838b0002 0x28f45218a49064e 0x652183631402)) (q (w 0x2764538847f1465 0x1e8c6e08a0d1d72 0x142c201881f145a 0x179c3d3832b1492) (w 0xb9c08d8a3f0cb2 0x274288881082ff 0x60e3d387c11492 0x60c16fc0b91459)))) (q (q (q (w 0x28d45498055017a 0x289c08d8a3f02fe 0x5fe19582e71486 0x29240c1c09d01a1) (w 0xf640de43939486 0x25bc37f8605031a 0x179c32c8ec71822 0xf666f58c00837b)) (q (w 0x20642c881bd196d 0x29c455c899118b6 0x1b0475c89d913be 0x28b43d18dc1141a) (w 0x203c51a8d070726 0x290c3c987c1144e 0xcac17382fb03a2 0x373c1d98e88837b))) (q (q (w 0x44c0e3867501be 0x60a1c9c32b03a2 0xe4c0c1ca3f0f4e 0xb9c52480311482) (w 0x11fe19587bd1dfa 0x11fc256cfd51459 0x28f4521817f037a 0x290a000c00102ff)) (q (w 0xe2c524832301a2 0x12b423fca1b037b 0x145426c40018002 0x82a26fc4b1095f) (w 0xe4c06f82b50766 0x28fc08981c70cea 0x2743d38d0705c2 0x29040e8880f063e)))))) (q (q (q (q (q (w 0xf746c842b58062 0x290c5138a490a22 0x1e8c0598fd68727 0x28841c984ac89c3) (w 0x28d2000ca3d0002 0x289c28987930ce2 0x290c51e80011472 0x416c4f243939492)) (q (w 0xe3c1938e311e56 0xa8467844e3871a 0x29ec44e88cf1e56 0x58c2718915122e) (w 0xec33383270a26 0x28041b1838d071e 0xe3e3de82e71492 0x138e68987bb122d))) (q (q (w 0x1e4c1c9838f1505 0x28e45008a27064e 0x29245218a3d0002 0xe141ab84e2871f) (w 0x28e4521838f1442 0x292450083270002 0xe2c541438f944e 0xc9c1c78a1b0727)) (q (w 0x28f43c98a491402 0xe3e0008a391486 0xc7c15a82df1525 0x5fe0bf838e85bf) (w 0x1f0452482b514fd 0x28841c28357095a 0x451c8a4302fe 0xc8c1c9417f871e)))) (q (q (q (w 0x451c817f1436 0x290c5248a3d0f26 0x154c2548c708003 0x28041b189d682ff) (w 0x289c5248a2d1486 0xe4e3f089ac871f 0x25121c7cfd5071d 0x12ba271c6c50d62)) (q (w 0x2a0c49d8a390a96 0x12c4000879f1486 0x170e15a84ac8a5f 0xcac17b45d5871e) (w 0x290c3e08baf1486 0x203c68384ad1492 0xbde000838f144e 0x292440880bd00a9))) (q (q (w 0xb7c52485110f82 0xb7e1c28a2105ce 0x28b419580b91525 0x289c1b182f705be) (w 0x12b216fc38f1486 0xb7c52485d501a2 0x55471242df9486 0x3242858a010076)) (q (w 0x286c1c583630646 0x28fa17bca491486 0x1eac3a9841b0806 0x244c5f3441b8a16) (w 0x1d4c825841a8bab 0x175420dc50b0f56 0x289c51a840d05ee 0xc8c521800106c6))))) (q (q (q (q (w 0xb7c50d838b1492 0x17566ad8a3e85ef 0x29222ebc6d70c31 0x2ab42a4463797ce) (w 0x103c1fb867189fa 0x186478785cf0f06 0x152c33d861717ea 0x2d1c49d8a410d4a)) (q (w 0x29ec0cf80e7141e 0x2ae462d8583122a 0x3c443cf86371226 0x136c1c781bd145a) (w 0xd8c524832305ee 0xe2c52187ab0002 0x3baa382c2df1436 0x2904211877d0cf6))) (q (q (w 0x189c31284fd185a 0x28fc20786ff1406 0x6ac13b8a391562 0xc0c05e84ff0a2a) (w 0x1c143ac8305206e 0x316c40c85830de2 0x245c5358ab9126a 0x1f040cf86371226)) (q (w 0x29241918a4306c6 0x1e7c78887ab0716 0x136c1c781bd145a 0x289c16f8a1b05ee) (w 0x337452141bd8002 0x245453d852e84ef 0xbdc13b8a2d0c6e 0x290c1b18a490646)))) (q (q (q (w 0x14be16f8a1b0716 0x29043be867b1511 0x28fc2078a0309fa 0xc0c05e81ab1562) (w 0x1bc42978759060a 0x2ae462d88190b06 0x3c4431b891314d6 0x41b187c104ee)) (q (w 0xe2c52483231486 0x136c16f8a1b0f56 0x6f4506838f05ee 0x30b41f084228003) (w 0xdec02d8a0c837b 0x3c520879d1886 0x45248a2d0062 0x3f545008a3d144e))) (q (q (w 0x12b202dc80f1a0e 0xdc46218a4103ee 0x2faa13bc0010f3a 0x274281895f123a) (w 0x28d44078d07145a 0xe1451e8a271492 0xf6216fc2771442 0x310450d82d30656)) (q (w 0x1adc0aa8a6d0776 0xd441bd8a0d053a 0x16c4078d071492 0x24e451f86630002) (w 0x289c3e68a3d146a 0xb8450d42d3870a 0xbde18f832309c2 0xe3e170832b09c1))))))))) (q (q (q (q (q (q (q (q (w 0x37ea16fcfd505bd 0x3246fa8c1308a6 0xbdc1c78a1b0716 0x401a1ecc58b1492) (w 0x268427486ff018e 0x162c28586590806 0x71c2da864e8847 0x28fc6f586750226)) (q (w 0xeec170828d0846 0x24dc4c28a1b02b2 0x2904191854b123a 0x3c7456d89f313e2) (w 0x28343e68ce105a6 0x3fec1b8837b1442 0x162c51683d906a2 0x28e4294800302c6))) (q (q (w 0x43f380e705be 0x142c206880f1a0e 0x28f45138a49146a 0xdc41c7405b80b6) (w 0x27450d8a01145a 0x45248323064e 0xa365018a3e82b3 0x47a169c3710001)) (q (w 0xd24506810706be 0xe2c50d82e718de 0x162c2dc8989116a 0xdca16fca4902c6) (w 0x183c1448a0d034a 0x262448e82df077a 0x3fc42a585770b72 0x58c2c58a2d05a6)))) (q (q (q (w 0x56413b8a390006 0x341c00083a50fb2 0x292451a850b101e 0x12b2001c05b144e) (w 0x2764078d07013a 0x289c51a850b1799 0x2741dc8917113a 0x28841c28a4902aa)) (q (w 0x374c14641598006 0x106c4838a1b1482 0x244c55c81591402 0x103451a8a270772) (w 0x28843e6838500b6 0x5541a8809d0006 0x286a13bca490002 0x5645368a01071e))) (q (q (w 0x7dc5168a351492 0xa740018a2106a6 0x1e6413b8c431482 0x2e420acc00100b6) (w 0x69462f87fb09aa 0x15cc0ac8a0d0dc6 0x310c52081f7145a 0x402d879904ee)) (q (w 0x16c78e8a3880b7 0x2740018a21146a 0x3c442b984ae8007 0x280415a805b945a) (w 0x292419183271436 0x43ce800309b6 0xc3410b817a813b 0xd041a1823d017e))))) (q (q (q (q (w 0xdc3b6875f0956 0x22dc5db80fd0992 0x28b47fa851107ba 0x1f3400184db144e) (w 0x2ae44808a3d02aa 0x227448a8a5f1226 0xde5248beb122e 0x27401b857309bd)) (q (w 0x3a5c1a8879d0006 0xdec50683711442 0x170c50040378002 0x292419183271436) (w 0x29044838a00813b 0x289c5248031116e 0x27400083711442 0xc26d805b006e))) (q (q (w 0xec201bc0010f3a 0x286c0e3809d8656 0x1e943d387ab147e 0x2904018805a817f) (w 0xc26d80371886 0x6f201bc0010f3a 0x189c37f81b90182 0x274c40686591d8e)) (q (w 0x206c5358513054e 0x16e3e68ab91032 0x2fc5008327116d 0x289c5248a2d001e) (w 0x41b88a21006e 0xad451641599faa 0xc9c17b8a1b1402 0x2f3a0dcca490646)))) (q (q (q (w 0x58c1ee8f0910da 0x6f65008a390a26 0x9b43ec904700ad 0x11142338aa7069a) (w 0x1b547378ecf17ea 0x286c17081bd147a 0x1d7c3d387ab147e 0x14ac018800f1482)) (q (w 0x2924073880f145a 0x1e740018a270fce 0x5640dc80370002 0x7de1af8420837b) (w 0xb8c7ef8c6d0aed 0x39f211ec79d0fb2 0x288467b8917113a 0x7dc506823d04ef))) (q (q (w 0x2804513803b0cce 0x6f451c81630372 0x2924000803702b2 0x7de51e83a5101e) (w 0xce40598aa705f1 0x3fc42bb83930f7a 0x12c43ce87d905c6 0x28040de81f704ee)) (q (w 0x4073880f074a 0x29240b18003144e 0x5640dc80371472 0x28b405f800e837b) (w 0x3f4a05fc1bd006e 0x1e744058e8105d6 0x43ec8159017e 0x134c71d80f683ef)))))) (q (q (q (q (q (w 0x152c2dc85830962 0x261458c8a4103ee 0x246448d889d11e6 0x58c001860f122e) (w 0x289c01b8a390a26 0x286c1c581b91492 0x6f40ac80bf071e 0x3f7c5dc857683ef)) (q (w 0x1f640fb8a0d032e 0x43ce880f074a 0x2fc0de8159006e 0x2c642c3805a83ef) (w 0x2ae449a88f31036 0x18dc48989171232 0x28e45138a4906a6 0xe2c0e881b9006e))) (q (q (w 0x2fc1c78a1b0f56 0x28843e681bd02b2 0xb4214423d83ee 0x33e42b08663037e) (w 0x16c1f08c2d000a 0x3040c0826f0d26 0xd0440d88190aa2 0x24d44c2880d13a6)) (q (w 0x246c53589011572 0xd5467b8913122e 0x1eac1c5851302c6 0x288411e82d50f9a) (w 0x28e45138a4903ee 0x286c0e881b9006e 0x6f40ac80bf071e 0x15dc26b8e74800b)))) (q (q (q (w 0x1fea02dc7d91fe2 0x16f46ea854b09aa 0x160c3498c2d1222 0x206c40c826f020e) (w 0x26144e983410686 0x29ac4808ab90ede 0xd5467b89131236 0x16c51087cd05aa)) (q (w 0x1eac0028a3d033e 0x12c41c78a1b0716 0x5640dc81bd017e 0xdc51c81630a26) (w 0x4524880f074a 0x301a000c003144e 0x1e2426c40038f82 0xde03d8120800b))) (q (q (w 0x3b0202dc3ed0895 0x292428287c106c6 0x2fe5218a35094e 0x10f400483f11d19) (w 0x102c6bd8673086a 0x3cc0ed862e82b3 0x47c496817b080a 0x22d469b83bf0296)) (q (w 0x2794538891d10da 0x5544ff856913b2 0x104c52483270cb6 0x1e9c1b187c10002) (w 0x674311414b8bce 0x28041958a9318f2 0xb8c0ac8a3f0296 0xe2c1c68a211436))))) (q (q (q (q (w 0x290424b8a3d070a 0x146426d8a2d0062 0x5640c1414b8002 0xc452084971492) (w 0x52c0008519145a 0x286c19180d08297 0x2fc0a5847e8307 0x3fa205fca2d1486)) (q (w 0x143c3ca87c11026 0x52e0078a491472 0x29243ca83271505 0x280415a8a828373) (w 0x1eac50d87950372 0x2fc51c800f0296 0x105a05fca2d1486 0xa2414a8a0d06de))) (q (q (w 0x27fc4f2891d077e 0xd8c33c832702aa 0x6e6253895c8297 0x28d435281bd8a0a) (w 0x67c59e87bd1e1e 0x19e40a58a010656 0x288450d849706c6 0x292440783850716)) (q (w 0xc452087c10002 0xc9c15a8a008297 0x40d400441bf9492 0x6fc06841f7954e) (w 0x29240c1814b1492 0x2fc5218a2d0296 0x3f640df8a1a817f 0x2fc51c800f0f56)))) (q (q (q (w 0x290c5248a2d06c6 0x385c17c40bf9faa 0x1e8c171836f0166 0x52e5948a3e81a3) (w 0x2e4c0c1c0b3154d 0x3d7c51f423d947e 0x1d7c4098de084ef 0x310c51c800f051b)) (q (w 0x28b40188a411d2e 0xa9e05f879d09fe 0x28fc01a81131401 0x354438086ff1b4e) (w 0x115c2aa83e712ee 0x315c57e80c31442 0x341c40c8371094e 0x146459d8c43146a))) (q (q (w 0x1e7427f8413101e 0x2f452f8ab905c2 0x28e46dd800e856b 0x227407e80f7056a) (w 0x244c48a891714be 0x452481550772 0x6fc0188a41017e 0x28f451682a709fe)) (q (w 0xa247ab42b59fea 0x3b9c1de80091c2e 0x257c2c186dd123a 0xd7c6698de1141a) (w 0x1e746218a3902c6 0x1e9c51f840b06a2 0x310c00785250ebe 0xad41a8879d054e))))))) (q (q (q (q (q (q (w 0x2fc0008a4901ce 0x6fc7fa80311482 0x22ea153c4ff145a 0x350c10b86af0e02) (w 0x36bc0618da712ee 0x115c3e88bb71a02 0x297c6a8889d0992 0xed44898915122e)) (q (w 0x129c0008413052a 0x8fa15aca4902aa 0x283415a8a010656 0xd441b8837b1442) (w 0x1e741708b3b1886 0x40df80bf1492 0xa3211fc0311482 0x310c51c800f0a1e))) (q (q (w 0x2fc524879d1d2e 0x3fd451680311482 0x1843458c86851b 0x47c090844b021a) (w 0x15d42b68c571ade 0x16bc2c185d90a96 0x28fa15aca5f115e 0x203c3d38d0702b2)) (q (w 0x1d3c33f8a0085a7 0xed416fc289052a 0xad42ec89151002 0x125c41f81550b06) (w 0x1f5438f42b586a2 0x25c740874b1006 0x178c59c859900e2 0x358217bc83f0bb2)))) (q (q (q (w 0x1f44381830d80b2 0x297c41081211ade 0x244c48a8ab9115e 0x112c34582df076a) (w 0x152c2ba856d1002 0x28d40ac8a3f05ee 0x39c40783a5047e 0x2cec41f8155147a)) (q (w 0xad424b82d306a2 0xdc4510837b141a 0xa9c146879d1886 0xc45208ff5037e) (w 0x292400080bf145a 0x1c0c086830c847f 0x208408f81211ade 0x244c48a8ab9115e))) (q (q (w 0x112c16f868b076a 0x152c2ba856d1002 0x28d40ac8a3f05ee 0xb4c15a823f0a0a) (w 0xdc41bd8a21141a 0x125c59d8c4306a2 0x39c40783a5107e 0x3fd40188a410002)) (q (w 0x1e7414682a7037e 0x28b45248155017e 0xb4c61584c682b3 0x3c287855d0ebe) (w 0x29240aa81591472 0x28b40188a410002 0x28d20acc2a71fea 0x146425e823f8192))))) (q (q (q (q (w 0x20045c7428d89fe 0x28fa153c83f1d02 0x19fc3398a0112da 0x2ae441086f10e8a) (w 0xa9c16f83b51226 0xa3415a8c0b146a 0xdec5108a0d05aa 0x2cec621835106e2)) (q (w 0x20fc1c583230f3a 0x1eac0078497017e 0x5540188a410002 0x56450d828d9492) (w 0x2fba0acca2d1fea 0x2a4c51a85ad0a0a 0x2454037809714be 0x241c17783b5059a))) (q (q (w 0x6fc40783a51d2e 0xa241a88a4902aa 0x1d3c12a87450502 0x3b140148c43092e) (w 0x20fc52e861507aa 0xc452086790daa 0x5643cc8001145a 0x102c7734029817e)) (q (w 0x378451f858303ee 0x1d443af87a71a0e 0xa451c800f0a1e 0x2fc36a8a49101e) (w 0xc452081590cf2 0x16ea014c001145a 0x28040e58c1314de 0x29ac14689070eb2)))) (q (q (q (w 0x5541da8a0d1226 0x3b14144828104aa 0x29743a7874506a2 0x3c41f84971886) (w 0x286c191838b0f56 0x1e6436a86790052 0xc452081590bf6 0x42098a49145a)) (q (w 0x2802000cfd5017e 0x3e151829d1a4e 0xa610e86ff1179 0x34ea018c5091555) (w 0xfbc2eb40bf8aa6 0x6fe6f7861682b3 0x3c6a00ac46b0029 0x38f430242558fc2))) (q (q (w 0x2fe05f8d430c16 0x2012140c32b0c45 0x8645b8428d8daa 0x1f1444942a785b6) (w 0xb362b28f70856b 0x2d5215ac7950569 0x281c3ef82d39072 0xbbe5088a091416)) (q (w 0xad45b4888d14b5 0xc362c1896885ef 0x2b3c2b286bf0fdd 0x39021a9c2b51cee) (w 0x255a1b9cb2112fe 0x21e21c2c8110eca 0x484040800d08ba 0x257c43688b501fa)))))) (q (q (q (q (q (w 0x15a44ff87ef1842 0x3422d88788717 0x3f409084c50102 0x277c43688b512b2) (w 0xe2e2b4838b13ca 0x297c53d8c2113fd 0x15a41c583bf122a 0x2ec0748f568717)) (q (w 0x3a61b78cad014a 0x27fc3f787bf0d4a 0xa242b484bf01ce 0x1f7c522438d941a) (w 0x47c0838cad0727 0xe341d8c9e5116a 0xe362b48001141a 0x116422e8b0d0995))) (q (q (w 0xd4c3b287c30d8e 0x1e5415a89ff0fde 0x1b9426543538ad2 0x256408f812102a2) (w 0xd4c4f289df116a 0xe7c150834b1152 0xcec2b48795071a 0x28321a9c3890002)) (q (w 0x41c3df838d995a 0x22bc53d811f13fe 0x4401f439f8ad2 0x39c0748a0c87b3) (w 0x15a43f786a5097e 0xbdc22c84ca87c3 0xbc10a80a112b2 0x22b445881e303b6)))) (q (q (q (w 0xdbc08f80f3068e 0xe8c177812d0262 0x1f0c1f082a10546 0x1fbc3df87630eca) (w 0xb8c3ca89ff16d2 0xd4c144889b0ad2 0x14141cf8915077e 0x419d838b0a1e)) (q (w 0x4b403d83a28143 0x279445a811f0242 0x24541df83530142 0xcec2b48001073e) (w 0x1ec13583be80f7 0x48a03dc39f122a 0x167c63c826d14a6 0x280451c8a271e96))) (q (q (w 0x14445228a1b146a 0x315c6108d6909fe 0x8b408f88b112b2 0x1d946568347020e) (w 0x44ff87ef0f7e 0x15a417187950fce 0xec4050ca3106de 0xc7c1918327141a)) (q (w 0x1ee000856900f6 0x11440edc6c50fdd 0x28d2150c795056a 0xbde7a282ef96aa) (w 0x1e542b286c51591 0x28d43da8c7286a7 0xf8652283b19472 0xfb6415858316e5))))) (q (q (q (q (w 0x3cc17f8f63183d 0x132c28883eb007e 0x3694437815112ba 0x21ac1d18927114a) (w 0x17403088891102 0x4b411d82470482 0x22d44ac811f0242 0x27644f289df10da)) (q (w 0x4b613585690f2a 0x256407983d90995 0xe144588511113a 0x138c098812110ea) (w 0x1fbc1508765048e 0x409682b513fe 0xa6c2b4833b0f2a 0x4b603d829504d6))) (q (q (w 0x308426585111109 0xad44ff805d0eca 0x22bc52f8a7b0242 0x2b2448a86c10d62) (w 0x1e5409683bf06a6 0x286a096c56900f6 0x1a846e141318646 0x150c7a2882a8483)) (q (w 0xd3c09f80ab022e 0x388c18a83b10482 0x2ae1718a450f6e 0x41c1a78c4507c1) (w 0x1fbc4f288b5023e 0x8dc17180ab0d76 0x311441440ab8ad2 0xd3c5228f450f6e)))) (q (q (q (w 0x1aec45a811f020e 0x141462b895d12be 0xb8c3ca80ab094e 0xc7c1c98569046e) (w 0x403d812d0262 0x165c1488acc8157 0x1da42548959117a 0x25744ef89e10eca)) (q (w 0x138a135c5690fde 0x308c12b81511156 0x277c45a8959139e 0x39320a8c79513ca) (w 0x1b143588151056a 0x546287800104d6 0x48420c805d007d 0x138c45a8c4b10ea))) (q (q (w 0x16144ae895f0eb6 0x5442538c57185e 0x20c4b183730f2a 0x25fc2de889b01ea) (w 0x9c42b4850f1642 0x3d404183a304f2 0x3a542de8317017a 0xdcc44d897f026a)) (q (w 0x15a4055850f1642 0xc7c19183270262 0xcec000807b025a 0x76a03dc15505c6) (w 0x1e8450e40838aca 0x322c5bb8ad48157 0xd8c03d412d8f6e 0x47c58e8c5680f7)))))))) (q (q (q (q (w 0x1e5451c856905ee 0x38dc6358dc282a3 0x255c05e80c91436 0x41c2538505069e) (w 0x28e4520815105ee 0x150c56a41518002 0x9ae06f805483b7 0x1a5c51e81f7144d)) (q (w 0x28fc38d86570cba 0xb8408d832b1e4a 0x113437642718caa 0x1c543d0834d1a56) (w 0x28fc51e8a270912 0xa6e32f86650cd2 0xb8402a80df04e1 0x34dc601829a84e3))) (q (q (w 0x1cbc39582711402 0x27944f0891d11e6 0x1bc435d829d0fd6 0x2d541d882f71072) (w 0x16bc17087e709b6 0x674779429b941a 0xb841958a931e02 0xc8e1938f5a8543)) (q (w 0x100c1ea8435144d 0x2f425384e70986 0x28d429284111f6a 0x12fc19582a1062e) (w 0xd3651f87b705c2 0xaec34b86a104b9 0xcac7928f010e36 0x2aa450081970236)))) (w 0xbdc14d83b10e42 0xa6e51a82e10b5e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(1,14020097521898996146236),(2,1099003118413873365),(7,1139511318622511153),(10,116561655931021),(11,15975186632399147565061),(13,8560226109437932511365),(17,562187348620351752458918858281664356220983),(20,8620338555198160893675308820422701),(24,106390158035981836828803097),(27,10478164998021380833297),(33,92919001399433),(35,905319193217540233),(42,968374537145360534),(43,66498742336053757865033852),(45,1053962173867958469),(47,84628386437721898168295441),(54,222654191878160),(61,6899645280254400389145),(65,14020088492707092594733),(68,38387305919409498479771664),(70,279807698175895007659091689497),(71,633898146455067160037731631249),(74,8560230603689764896913),(76,77380144857966264442298513),(78,135252212523174),(80,4237396149507028328287655785139307753804922905),(85,70126147164364328548991108),(87,117661972979867),(95,32522202727456799511994850879101747558432737738756),(102,1967611635297845671606734394155039),(104,117110539223213),(116,5071186772691428620064131213787176),(117,1445724208050643009),(118,9002979485256521236649),(128,11275608201),(129,119308287082633),(137,1040432131183288470),(141,127005875388585),(145,72845197051657039306326174),(146,7748648029807043521338126113185823),(148,14093884496544901898271),(150,631421358058629056096818651282),(152,100059920670745),(155,130869688240410236721250326),(165,7969961829224621981798),(168,190836491818367966047568484158258566251611272077639705),(172,8892375604549394178212),(173,129660873150808442737401864),(178,279803768724218858952743911441),(182,106114550341785),(184,106113677860960),(188,123158188531864),(189,3173083200348500451344),(190,139100771770537),(191,4612235507615612444732),(193,15369674917),(194,130869835760325128897200163),(204,8707709976289488478341),(205,9003051565391419908265),(220,4612172455571494707260),(222,4612172455021604470809),(223,604186074354943536047022768328),(224,111225861386506195044180016),(234,9003096601389707141321),(237,14966546578),(243,1139543211641413805),(246,886437914506052084987870371910),(251,1062977070777835666),(262,881451091183166767883663024196),(264,309521886338974382107000455193),(272,119686976898087566174306320),(286,125908377215078),(287,117651435364375),(288,131403183644839),(295,1022576860198207726905341501467),(298,8670816494189718904986),(299,12544308441011691651157),(308,1040432681274720425),(309,968374537145360531),(310,999917878961954963),(312,631421964403232859718742319209),(314,33617838340421239973197370697986258600763939078160),(315,8892326057257448579174),(317,2576168112700828914875934930616368),(320,8892235967669762031774),(326,77380587633871627650638012),(328,1531272257522507853),(333,16070943775134349947894450518642497141604396597456270212186137),(336,8560257624738243133609),(339,94905362591999278646140963),(340,19344621101943065130811408),(341,33851730937318615227285520),(342,122105640140007374858846224),(344,132503030833310),(346,1711436583985127484),(351,106114751766686),(358,14020088508100792393788),(360,1153058960070918270),(361,1148555360108028119),(366,314473646385435442063478226985),(367,633898146602546544174810144813),(373,120409141239955),(375,1153061709118447702),(379,77078245385848657571217494),(384,11437260579666835849238),(388,107599010140682712871411717),(390,12618577296968697438233),(393,6789226075725136986262),(397,101167352037526),(401,96717644530287597777657881),(418,103366643761306),(421,220455168622608),(422,17176234732788384287256695702262974237098136611910652367929429),(432,7707625169459625631235503152275486),(441,37782510954692559606382617),(450,37782178872755840803348502),(453,170155806692588633364583851510925936033817),(454,137451504091180),(455,117110606323881),(457,16845856894),(463,1032498514658142993313656307744),(472,1148555359905644630),(473,11074158632),(498,1153060609606779073),(502,56829689748088675369865694250766344214),(507,1053968221517553861),(508,37783433377464638339620889),(510,166077403523370357879341187646794332782633),(522,4686035998007800537148),(527,139100771778724),(533,272378244514514779922241994774),(534,107598678099292685909925924),(535,9003074084491283243209),(536,74357129229057803381031049),(541,139104396091436),(545,222658218901580),(559,16980549732),(569,9445732885816805687392),(574,274854729019146898384798203934),(598,84),(606,292180448037737249717100945430),(610,1531274456747122756),(614,103366736637259346346434585),(615,8560320693827207323812),(620,1098999269854716114),(625,1837537374759501869),(631,77380661398315079199817911),(634,999917878962077846),(637,7261417110544757609586150143877161),(641,1531279404482338889),(643,7261949420227588158694346490978342),(657,119310501748832),(665,1351835),(666,124826092304153396034289690),(672,74357940935343790536409266),(678,106390158035981287140532256),(680,12987079838376621965344),(688,12987016787981637361696),(695,9335106469518751998149),(701,138553499295956),(704,2576175539736601690325920241811501),(713,13221798034),(723,77380661420846271476195472),(730,1022438076189417623),(731,106393699810843989130215456),(733,747653619948109896),(743,9003096604688644874404),(746,132506520494182),(749,14093884496544566927454),(751,77380587633871627315060941),(760,14905446649199623692322),(764,287236244995237486044975013913),(768,56494482003045594499138172182635757572),(772,13134568226422339960868),(774,1042378157802076468892043608100),(777,15975132587005468393480),(780,1062977070777794724),(783,126035128795223068785541180),(806,1071984270166769830),(808,8707894651364685938852),(824,41543364890752995782598201984075350168),(838,139100503253161),(840,8670816494189718782098),(842,84931540328937024473808938),(847,633902377990552189023452250281),(851,63140865388220205011102408398063673374),(862,13208332683067693391913),(872,130307497607341),(891,2292187135104995111894308496736260),(902,77380144848958513820860591),(913,126941897095542867908812885),(914,633901773896676366566060236932),(915,562166743172481012388667231381406129405982),(929,7969822190145161461892),(997,77380144830929271703077037),(1000,124834135183648175243829307),(1015,1711436585126035516),(1017,59489889687644719326815724927050891286),(1018,108203214782565496453390406),(1019,5213205741666275139436277922758697),(1020,38388006967746293205008432),(1028,1153060608667254972),(1030,11437553315291949621270),(1038,1720444884026638398),(1046,140754603065566),(1047,106114751733918),(1060,3800484190580992712742),(1064,216056316706820),(1065,218255339962372),(1066,47189460020233071477350152784534700036),(1067,220459195646028),(1068,15384967403577287188485),(1069,224852409729028),(1070,164384102629452),(1071,15827612679809471152133),(1072,15532464774630118326277),(1073,3579091736499086352409),(1074,137451571470506),(1075,217706389553168),(1076,3514653),(1077,213858098855952),(1078,3547417),(1081,3252489),(1084,47189460020233978208617364600647712772),(1085,16624242828372074685399044),(1086,3350797),(1088,215507366297616),(1089,973128469445687188618243383332),(1091,126034132481866612198375459),(1092,224853215133712),(1093,128451984121095870547787811),(1094,124825206662251983023669283),(1095,129358678485806842428817443),(1096,128452426897000134244384806),(1098,25993897577256564964868112),(1099,3350807),(1102,3449113),(1104,732891938021731965830582026265),(1105,14020088511401206521916),(1106,3219739),(1111,3416349),(1113,1126002723126616218),(1114,3547421),(1116,128452353245149422426816524),(1119,130568490019389275818967082),(1120,124826092376219787239112746),(1127,3449129),(1130,3547433),(1131,3219755),(1134,3350827),(1136,3416365),(1138,2580781),(1139,3547437),(1140,126035018231867610875183154),(1141,3481929),(1142,42540427933790804188362471513144123570),(1143,487303126885849985665942617435662641807364),(1144,3481959),(1145,3481969),(1148,3449143),(1151,3547447),(1152,3383611),(1153,3416379),(1156,3547451),(1158,8523395679932774949014),(1159,3350847),(1166,3547457),(1167,2761031),(1168,11990951153697100054558),(1169,3219781),(1170,3252549),(1172,2875661),(1174,3252551),(1181,14020097521899197399100),(1182,33854018603831622046941230),(1183,217710416576588),(1184,63473212966840922344452638156892913680),(1185,216061149134924),(1187,3252585),(1190,12618036868861838139465),(1192,3318097),(1195,309511609325692414004578951190),(1196,3449173),(1198,4612172455571360464956),(1200,3383639),(1202,84628054252212832490905608),(1203,257522661221276436268543426585),(1204,12617996332616766644249),(1207,107598678076772488548261924),(1212,135802304028826),(1218,3514721),(1221,1148521271623303322),(1223,3416421),(1224,3449189),(1225,107901241636127014692552764),(1228,111527760786504077349240902),(1230,3449191),(1231,62870636635070970534658181),(1234,1148521271623303338),(1235,8449599696438547857609),(1236,12550824068),(1237,1148520721598988442),(1239,8191327264458147430550),(1240,115457101795695841518247991),(1243,140754603040999),(1249,1148547663124029610),(1250,192967377928208),(1253,124826092412252981700476978),(1254,309521886338996882511407456288),(1257,11437553315291949621286),(1258,130307564798179),(1261,37783101313559911037632537),(1262,8855234388183685071007),(1268,314473646385201228491623096361),(1274,12544308438262711230483),(1275,1008923978503487577),(1276,40877493286893091262608111814178545712),(1277,11437553315291882373142),(1279,1711436586065502273),(1281,14093884496544566927422),(1282,2576083919175749546769181778845718),(1290,126458199982199),(1291,77078097884011944036024486),(1292,1080981570527879280),(1294,604184865318429938479321612420),(1300,14056991003448674394150),(1301,309521886338924840862033084441),(1303,14056815318527750881288),(1304,125906632245421),(1309,14093884498192760496190),(1315,153),(1316,24),(1317,90673421238057828771725329),(1318,12986944727089064632352),(1319,108203030288100962167349295),(1320,9445872510601608790204),(1321,11342749842),(1322,1139539363686490316),(1323,77380144857964064948953233),(1324,9445872513900345131201),(1325,3911115109376611991556),(1327,3416405),(1328,11843332163461748269138),(1329,3481957),(1330,703177749784870123635600523280),(1332,1026915284316102803),(1333,3383607),(1336,3383655),(1337,2941285),(1338,287235338559208272290812108841),(1339,1153027620096835753),(1340,14093884494345543311407),(1341,3416445),(1342,3121473),(1344,1139513522344239259),(1346,584378427639960483573290868876),(1347,3514709),(1348,1085495068914892973),(1349,12987070831177568550944),(1350,487303957775044286251988678992109318160400),(1351,7261870194180952373614738944606230),(1352,21762362033678585266511876),(1353,118209849516164),(1354,3121467),(1355,2433305),(1356,9076798002144061595846),(1357,1745028),(1358,886400735498763035597200613417),(1359,108203177889075699699343401),(1360,3137879),(1361,3137847),(1362,9076798002144061595798),(1363,15369281682),(1366,100065961246871),(1367,1466500),(1370,26598766387505390529224726),(1372,3383679),(1373,12986944728738332057665),(1374,3137905),(1375,61147063951932887628704169165414842398),(1376,3121521),(1377,92366024007753),(1378,2535603292888472296343975930331168),(1379,2892097),(1381,1148557009576886465),(1383,3911115109377417396240),(1384,115457101795695840444506167),(1385,106390084249003342833516576),(1387,2548009),(1388,8560320682280992833709),(1389,2576168112700238546999185020272672),(1390,97019876106803838911193105),(1392,77380144857964063808299177),(1393,1253460),(1395,77380144848956864553558161),(1397,73753182891143743806185636),(1399,9445872513899338105005),(1400,9224484556820459643050),(1401,11342749740),(1402,869289847181066376),(1403,3726679198787797852185),(1404,9408839395470833500310),(1405,15369281689),(1406,12544308435513730695193),(1407,1153060609002741948),(1408,574473094970082794893887996036),(1409,77380587633871627650302125),(1410,314471832996706020120185929764),(1411,34155881083312061513310249),(1412,8560284664479895593158),(1413,2535603292888877971567018068181004),(1415,103371385505016089722675282),(1416,1044941228033253512),(1418,8560320698775009566884),(1419,12986944727638820388889),(1421,6936818046012461629590),(1423,631424986422665525106750931094),(1424,15385147560759206051865),(1425,14020088509750529458235),(1426,32644797613785568709779494),(1427,14020097521898190503981),(1429,446467747433240150984278497232619707695112),(1430,792301272401087145672706490400),(1431,9445881521099734130919),(1432,9445881522748867313884),(1434,9445872513900344877253),(1435,8892375579808234807432),(1439,1139537714687320237),(1440,9003074085041173471428),(1441,2335001),(1442,314474553190480612527532630071),(1443,14020097521899197530172),(1444,16980598988),(1445,9445872513900546326716),(1446,2007164),(1447,9224218816401005355167),(1448,15237582615369187237914),(1449,9445881507353758081174),(1450,1153061709118447831),(1451,1148557009979449559),(1452,1148519072331612310),(1453,732891937394538162075562434568),(1454,8523395679382683590806),(1457,111225861386506744800010320),(1458,8707908163813708046537),(1459,9224218816401005469869),(1462,3121493),(1463,8376949638745599293726225085095977),(1464,94905362591999278646181930),(1466,7221379653189726930926950045884493),(1468,74357719596934553090203814),(1469,71939646596774211337511113),(1470,131403519107230),(1471,132504104607902),(1472,140204713058535),(1473,132503030800542),(1474,3121463),(1476,9076883580983483097286),(1477,77380587593335932066791632),(1478,9408979020804519690448),(1481,1040457422299799716),(1482,97318457319582),(1483,122607426191521),(1484,1098984424501346468),(1485,1031430430090625177),(1486,1153027618821578897),(1488,130306759295147),(1489,1126003273486491802),(1490,1139543212447015105),(1491,51513588684945883987831368965108867097),(1492,6936818042713054306450),(1493,732891636823294734149783724068),(1494,940942028867007175288410308644),(1496,309520072654903379307241332784),(1497,93695551328666912121307177),(1498,1040457422434017446),(1499,10330573033782443712534),(1500,9335110950025413599396),(1501,9445872510601608519853),(1502,73753035317191153861034117),(1503,3514649),(1504,128655344099495),(1505,93696104717478324525719593),(1506,41543364910558221878610616234055893144),(1507,77380144848943669944123561),(1508,77380144848956864553558185),(1509,73753182900152593737392292),(1511,84627943648310134728556569),(1512,1531332181376041045),(1513,84628386424220446141784089),(1514,267425577441670136964386725924),(1517,881516070503235678486194061348),(1518,1531279405153427529),(1519,12544308442111270363204),(1520,107598567396306945705582628),(1521,13134568225872584286281),(1522,287236245069096510587331256361),(1523,11806208975238779568153),(1524,16980598910),(1526,968375087236694163),(1528,106389641527147773028802592),(1529,101167351758934),(1531,1031430430157848745),(1533,573076383388147243197018627334410191708168),(1534,138001058816147),(1535,27203635112165480195047428),(1539,14020088513050473963580),(1540,10330613570577136689177),(1541,232759024658453856363122933785),(1542,106389641527147772021833753),(1543,115154464449364470646194244),(1544,13208332683068834390054),(1545,93694961032856553415655449),(1546,2535588436701712380475322606780464),(1547,2535603292889062655211325952065584),(1548,562998337637859387),(1549,309521886043754414385807376444),(1550,9076766473646993752159),(1551,16624427273292065200537604),(1552,1531291499445813333),(1553,12544348973408136634450),(1554,3800475185030400983044),(1556,309517654655852345188011106340),(1558,38387305919409498815537198),(1559,4612235510914080219196),(1560,3300651856152882949797695300215089977597427716),(1561,1785012995462407642489164067422216),(1562,14020097521899197440060),(1563,1711436585662947387),(1564,13423091849),(1565,9445872512250876231885),(1566,70125113957525223174881433),(1567,84628054391824972708519944),(1569,1139544862318403772),(1570,16040427691),(1571,633901773896676373714362441946),(1572,111225344855152483302449200),(1573,103367511405016791560798230),(1574,15237393441090730926099),(1575,9076793500193768792262),(1576,131407546106060),(1577,77380144830936419401334960),(1578,9076626847213796319401),(1579,12544308438262644121625),(1580,74357461315493724436447433),(1581,14093884498194169839678),(1582,995415926790119602),(1583,9335178527112722612397),(1585,38387305910397901178519568),(1586,604170356142302473658722590788),(1587,1085495068914647213),(1588,9445818464106203160752),(1589,9408924974309784903863),(1591,1058449279075934381),(1592,37783433282890696774795324),(1594,8154384221869138354346),(1595,1153061708849979611),(1596,968375087236792479),(1597,1058449279075893418),(1598,77380661380305079072645321),(1599,9076766459352336187539),(1600,46525028593736398275396635206265077785),(1601,732891939128536614101445804040),(1602,812119194395164532798566768648),(1604,1112518865702125732),(1605,1148548761762881719),(1606,111225344855152482161369129),(1607,8781695141208057897161),(1608,940937193163764738970788470844),(1609,13208364209366676987945),(1610,108203546837467422882455593),(1611,126456052408487),(1612,9224218816401341014189),(1613,10367507069172064059424),(1614,34155733455309678097801241),(1615,93998336303003415255498774),(1616,12544200349672429658117),(1617,314463368523486144181328592904),(1618,314470925933374892578030592041),(1619,16624242828369326241873924),(1621,146090526637718666236546646020),(1622,137451504246938),(1623,74357498236005667501949096),(1624,767561209928672056132652630020),(1625,9445872510600199241901),(1626,17282053186914574332031971726914273316),(1628,8523427204579471048872),(1630,15348087416881559027720),(1631,279803768465896887926399508505),(1632,972895723387936791),(1633,34156065550755547924774942),(1634,591770401612141241859758727209),(1635,124825391170226766032961571),(1636,5679292583093809250455823604457476),(1638,732894658104826098746225098777),(1639,1139539913710731452),(1640,14093884491596093177915),(1641,12544308441011288948761),(1642,279807093712985200344504475696),(1643,12654862782119964491784),(1644,117658348617879),(1645,1080995318115123374),(1647,881448370804924729788666847273),(1649,309521885896220999688657412137),(1650,73753035317191154599526564),(1651,30528955996465790573682713),(1653,33853834064321745101848592),(1657,147891428212812),(1658,973123633853098195695608438866),(1661,141304359002208),(1662,141304223744096),(1663,12987016787981905887249),(1665,8191345279406278180960),(1666,1098984424568447140),(1668,107598678076773038303813667),(1669,1765480877145907216),(1670,1139541013557977306),(1671,10330573028833634754577),(1672,9445872513900143747292),(1675,945860546884928576610397478974),(1676,500914421643819637894367853433639535886352),(1677,135252883726502),(1678,732891939054749633958316810245),(1679,1022575349041176426090307477539),(1680,6287839149721668752245907385352196),(1681,732891937394538163725098360867),(1682,1153027620096893088),(1685,9003074084491283210404),(1686,84628054283738580108173337),(1687,114852565098911132782657613),(1688,14020088513050473832525),(1689,532372554500314458727791304864),(1690,115457101795695841719967806),(1692,8892402624498562048102),(1694,126034354072504369630486533),(1695,1031430429889413293),(1696,973114566983039885194119266308),(1697,3726688208735562776580),(1698,9445881518900375281886),(1699,8560118007651766509701),(1700,2393542236975084175347634990661640),(1701,84628054252200738265702408),(1702,208915598581819),(1703,9445872510601272983739),(1705,14462751817976563679278),(1706,11031657420266587078702),(1707,12986944727638819987479),(1708,107598678072269438676475945),(1710,115154464377298079441371204),(1711,1715922041469313092),(1713,4685896365526550503462),(1714,9224480056518695936147),(1715,38387564200828335626313769),(1716,12544348973407935283225),(1718,106390084321065884673712153),(1719,10478164998022051913753),(1720,106390084321065884673318929),(1721,37783101264013718066782233),(1722,19275915537287626663686616996913905672),(1723,309521886338974379358422736964),(1724,37783433354953238614933529),(1725,8523368657784315240595),(1726,2535603292889062637183731960750121),(1727,10330559527382212223001),(1728,155588009607244),(1729,20771662155537440301522509057554415676),(1730,7221379650771432515789579843346473),(1731,12581075805825126285320),(1732,2352977417163207235220784388685832),(1733,107599010100150317097525289),(1734,9445818439364708245664),(1735,1115653860228999157785186401443844),(1736,562998337637744699),(1737,37783433323428041223381052),(1738,14093884496544365551703),(1739,37783433377474536360345636),(1740,106389641527147772827476000),(1741,2892057),(1742,2535603292889062664220725840674864),(1743,2576175539736601717350269737992240),(1744,9445881521099734081711),(1745,9261373532570816012486),(1746,216057726263300),(1748,12282388612),(1749,3911101602428839280644),(1751,84628054252205136379322373),(1752,1153027619291398205),(1753,37727754299303043124454777736270461246021935972390),(1754,881516071278052979924349296665),(1755,819743653069250706),(1756,12544308442111605907481),(1758,38387305919409498479984711),(1759,1107988325019869334),(1760,1098981125765046441),(1762,215510050996295),(1763,7261360160768445546277880891457540),(1764,9445881521099733590183),(1765,42540184510210216843025164645447368877),(1766,31133566489239492302782489),(1767,968374536876777616),(1770,139104127590618),(1772,40878101759181199927169012907425341465),(1773,10330613578273718198297),(1774,1139536612759584937),(1775,2393557092557860895834081910267926),(1776,35062427860561294908866625),(1777,883923342897642492283918254105),(1778,2810197),(1779,292188911588520834529724375110),(1780,2393542227604802178607948161531912),(1781,16577388646),(1782,111225344864159682825420845),(1784,767547911855336759653988171780),(1785,103370499912668569821437974),(1787,100067035119783),(1788,13023973340269211557975),(1789,6937351636593147726148268479406105),(1790,14093884494345342271579),(1791,4686026979260921790480),(1794,103367511432038939215175750),(1795,1139511872741286057),(1798,1026942225304035460),(1799,100066162573463),(1800,74356907868128918665347224),(1801,1098984424232820900),(1802,107601666485343975495213154),(1803,11611185298),(1805,9002984002601856041053),(1806,38386973832960382815485977),(1807,12987070831177568550937),(1808,111225861386506744732852297),(1809,1148520721666203798),(1811,38387564236874176417480720),(1813,2941269),(1814,32040113316027771239383056),(1815,115154538146259426014183446),(1818,73753035317168062841823365),(1819,1148520721598955670),(1820,973114566983012863045458378756),(1824,106390084249006641368006681),(1825,106390084249006641368277017),(1826,4990007617582793537179848369430674),(1827,14093884494344469831742),(1828,106690950460167170545598472),(1829,38388006967746293205008420),(1831,96717644530287598515912729),(1832,1148557008570163405),(1833,8560118005452407636007),(1834,10330901809199625478152),(1835,114852565071885135562563644),(1836,309517654618958859791048974396),(1837,77077913403062606678589614),(1838,13023694084103609909280),(1839,9408965510005369086167),(1840,9445872508951737442492),(1841,9076883580983483097254),(1842,8892375584755768672420),(1843,1085496718316462281),(1844,596743925312056704696082268300),(1845,9335115478367811158212),(1846,9335115478367945400516),(1847,1139543212379906244),(1848,108203214755541699262816303),(1849,886403455877045606638934573094),(1852,15385147566806989996117),(1853,94905178124557991190831130),(1854,84628386370167903757795353),(1855,1139543212782469324),(1856,139104396091610),(1857,9408938480159858057399),(1858,125905424130194),(1859,309521886338924840862033084448),(1861,12544348983853429989401),(1862,1026937276964839561),(1863,1153061708850012379),(1864,117658147291287),(1868,3800421132487614603289),(1869,9408979022454189686972),(1870,9076626847213527654544),(1871,38388006967746293205270566),(1872,1067482316853887130),(1873,15385107025613915070489),(1874,13208440776058035019814),(1875,107598678099293235598630948),(1876,970660447901533819813868453904),(1877,13134644792563942072356),(1878,124825944730198607066210326),(1879,15053106174030913511514),(1880,14093884491596093153335),(1881,103065279977135281921499158),(1882,4807505549160268381303404256886916),(1883,9445872513900344737885),(1885,37782510954693660796002329),(1887,16980074650),(1888,4612235505966143651900),(1889,71946331441728036341450771098369130500),(1892,8892303531561723437201),(1893,13614260143429065211996),(1894,8560194582591138570249),(1897,8449545644995675234437),(1898,70126220762173494709846185),(1899,304564685535939171768556896278),(1900,69521425950584441127706761),(1901,1153061709319946462),(1902,37783433354948290946965564),(1903,14093884498194169970782),(1904,116561924391109),(1905,1085496718316232877),(1906,107598235323386772274618404),(1907,999917328065290387),(1908,4523291815260892357877393992957984),(1910,1878069771338743868),(1911,14056991003448674074683),(1912,4685981958111478079561),(1914,70124818809616195195641989),(1915,5071211532096714180510736499228824),(1916,1237124),(1917,567041525171968865198253875364),(1919,12618144956902162473030),(1920,7932928714643804110992),(1921,13245334264205453803579),(1922,6789226075724600008856),(1923,1107988325019869350),(1925,70125113998062017867710609),(1926,1126003272882274362),(1929,107598235323386772274356229),(1931,11843206042877214007318),(1932,77380587633871627247648941),(1936,124826276857169123925016614),(1937,20273079937896535517608669670483050521),(1938,9408668240540568248489),(1939,9076667379610442473622),(1940,132507057823962),(1942,1067482316921069746),(1944,20771662145633012960815346511126167597),(1945,693275741697817789794676293649),(1947,9445872508951938695356),(1948,309521885785355860172880551948),(1949,12544348973408136634436),(1950,77380661380311127393173680),(1951,132507057733676),(1952,74357424408490929508909206),(1953,9445818464106941358256),(1954,141295700803680),(1955,9445872513900344877244),(1956,93696104703966974746763283),(1957,138554573095021),(1959,1085493417231065254),(1960,1607835650412421188),(1961,9445872513900546457788),(1964,93695551328666912121233430),(1966,968375087236792486),(1969,124825317342716425280978979),(1970,12581242475301330321500),(1971,2535603291981925496576195246571593),(1972,1153060606855192764),(1974,114852565098911132782395437),(1975,96718234826099057001693225),(1977,1031444723809083557),(1978,519972560685230349693739383560400038772752),(1980,96718234970215894344990737),(1981,21763210610933072167829513),(1982,1139536612759625897),(1983,14647102133782165250066),(1984,109957136162841),(1985,125907571875986),(1987,881448370989410184924271845417),(1988,13134617770966043172905),(1989,881448370989410184924271812644),(1990,128657827537100),(1992,103065464543666207076425796),(1994,9445872510600534786092),(1995,8634071634176523067570),(1996,101167350997015),(1997,693273020692386448246155976712),(1998,74357424408491479600349384),(1999,1148550412170936464),(2000,77380587593335931865243849),(2002,77380144848956864553296030),(2003,9445872513899673854140),(2004,1148550412171428044),(2005,633898146455031147735266369681),(2007,75566940623001156840734867),(2010,15436791927),(2012,9445881518899905437900),(2014,2576175539735826855007336274624572),(2016,13023694083003829846048),(2020,73753035317191154129772708),(2021,1351826),(2023,9445872513899338145965),(2026,213),(2027,1098981675520901266),(2032,5192923331761572853466408125366472),(2033,14647169680630219948036),(2035,846786653651262990050518360095),(2037,126455314186407),(2042,15302557813),(2043,314470321470447076363901190160),(2047,9335097462319832662180),(2048,619044377066945490596765434006),(2050,13134644787066249257001),(2053,3137877),(2054,9224444023324234522794),(2055,65289410742113251424796772),(2057,116554742833239),(2058,100615582834820),(2059,125732122559045669837373448),(2062,109958210052137),(2064,105565331456057),(2068,574473094970082794893888233608),(2069,7748648029807043521338126113316911),(2070,93696436957031684236566569),(2074,8707908163812029923461),(2076,11806479210458210877496),(2077,2576106208746360424797226668498987),(2082,132506788896870),(2084,128108473950310),(2087,106389641527145573804253216),(2089,12544240884268300673101),(2091,5192923331761572776894766347935922),(2092,1022575349041176426090508730387),(2095,9002857885317467545746),(2096,1098981675520942226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2459797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f42cb807d1389 0xa6c51c850f06e6 0x47c62b8053021a 0x22d44ac89850242) (w 0x27944ef89e3123a 0x286c0aa8d4d0ad2 0x1f1c1ab87950002 0xdfc1c183811442)) (q (w 0x336214dc07b1442 0xcac0e642bb81ce 0x29121a9c31d062e 0x3e7a14dc0010536) (w 0x20e441588290b46 0x28841bf8a1a8747 0x9721f0c07b07b3 0x19c150837d0e6a))) (q (q (w 0x20b45c183b31fae 0x31e46e780df1526 0xc5c0e887730b3e 0xcac3c38f25046a) (w 0x1f743ed844b0ef6 0x105e2d78f451482 0x15a411b8ec313c9 0x11341be81551a9a)) (q (w 0x112c03b8fd70016 0xe946e780df1526 0x1f6c3ee87730fce 0x1ec510838106ae) (w 0x1dec19583171e4a 0x106e1f0829b0f0e 0x28d425385051831 0x1ec510841b0843)))) (q (q (q (w 0x1040bc809a8837 0x2a4c5c1849500ce 0xcac63c844b1482 0x1e145a98f4080cf) (w 0x18a211c59f0ef6 0x48423682df005e 0x176451383bf01e6 0x144448e886d116a)) (q (w 0x15a41c289e509fe 0x21ac43b81551a9a 0x108c05e8dcf00ee 0xc9c416870f0e26) (w 0x28047a2844d0926 0x1f6c3ee844b1482 0x167c2d7800106ae 0xa6c3df8a0107f2))) (q (q (w 0x1ec51083830702 0x2832017c41b07c2 0xa543a583858dbe 0x108451043e18512) (w 0x10863688a0c87f3 0xbe03d802f07f1 0x279448e83230715 0x143c2ad83270fda)) (q (w 0x1e5451c8a0102c6 0xe041ab829b0f7e 0xbc20d807b1442 0x1ee158874a805f) (w 0xbe000802f1489 0xa6e225844d159d 0xc8e2818de51299 0x1f2a1abc1271a59))))) (q (q (q (q (w 0x288a161c4950586 0x3ea21c5c7d30fbe 0x20ac4148f470b4a 0xfe6419879d06e2) (w 0xfe420dc02f1485 0xbc1c58a210f6a 0x201462e8e7e87f3 0xdc41718e9b1e8e)) (q (w 0x28dc50f88330f3a 0x290401783f90716 0x11462ae811e87f3 0xe2c5aa88351485) (w 0x1a7452a4453805e 0x3d1c4028807068e 0x28dc41a879d06e2 0xe2c229845785c6))) (q (q (w 0x36647bd4453805e 0x25fc07e84c51ef2 0x22bc44e8959122a 0xe242ae84511162) (w 0x41c51c8a1b070e 0x106c22981d11d7e 0x14cc20f438787f2 0xe9407383870672)) (q (w 0x28e21c3c41b1d7e 0x114c1c3838982c6 0x24544578450870f 0x3afc083800f1c9e) (w 0xe2420d8a3908b3 0x28841fc838708a6 0xe265ab8a38870f 0x290c1c4845713ed)))) (q (q (q (w 0xe2c1c3850f1442 0xe1e01784bf01ce 0x20a2032c06504b9 0x19a1c5c8330e7e) (w 0x73418e406785c2 0x6bc66343f985c2 0x22bc53284538312 0x2f45db88991136)) (q (w 0x28340338a0107f2 0x2014598837b0a96 0x1c42d2870b1d02 0x20ac4148a3f00ee) (w 0x58c4198b810b4e 0x39c50d8a391482 0x2fa45ab87b5074a 0x20121fcc79d0002))) (q (q (w 0x2f45db446b98a2 0x2aea23fc2e100aa 0x7ca24ac82b0b06 0x5ea257c6650322) (w 0x15745db811f1a1e 0x22bc44e847f1402 0x393c0b18915122e 0xfe450d800f1472)) (q (w 0x5ee0008be916ae 0x5ea1fcc4a9098d 0x106c1c3837f0702 0xe2451a417b946a) (w 0x143c5218be9070f 0x5ee017800102f6 0x286223fc0c91435 0x377a264ca151702)))))) (q (q (q (q (q (w 0x377a269c58302aa 0x129c419882b0b06 0x29040008be90a0a 0x132626d84c902aa) (w 0xdc462188ed1d35 0x29041bf88331442 0x11fc26487811436 0x1e740008be9097e)) (q (w 0x137e6e481cc8993 0x290419588331702 0xb843db8317063a 0x20ac7da84d289c3) (w 0x129c26d88331702 0x43db8be90a0a 0x132427080bd1482 0x112a264c00117d2))) (q (q (w 0xdc41a38f470d42 0x3d1c23544d38f3a 0x3afc2a184d288d7 0xdfc51084d385c6) (w 0x2fa441588291436 0x31745d044e18002 0xd1c7a38807100a 0x286c1bf8a2106e2)) (q (w 0x45f484e10f02 0x2d0c22844e18f3a 0x41c0b18bb709cf 0x28e41bf8a211d7e) (w 0x11fc27088351436 0x2704396447f8a0a 0x19942fc88cf0912 0x28f47fa86a5095e)))) (q (q (q (w 0x11342ba8e511006 0x16bc0008be9097e 0x112c4db81cc89c3 0x11ac1bd8a0d09c2) (w 0x1d403b888912a6 0x20ac3ce8e8f0b46 0x37240d588290de2 0x1386500800117d2)) (q (w 0x393c294cac70929 0x1382297c00117d2 0x1edc18b831d0656 0x28f2270c00f05c2) (w 0x46c2f98a011f12 0x226c7da878f131e 0x3945db8ddf015a 0xdec50684e1017a))) (q (q (w 0x28e474785a308d6 0xe041c181550a5e 0x20a42c184d31442 0x1e7428284a71056) (w 0x2fa400782e10f6e 0x11fc07384db0002 0x58c22c40ad8992 0x1d540c4888c88b3)) (q (w 0x21e4532833d067e 0x15742288cd31a1e 0x36bc22c8a210702 0xc7419581ab1402) (w 0x1edc25380bd062e 0x297c457891305c2 0x413c48b889d122a 0x3c727891b130a))))) (q (q (q (q (w 0x20d451c81630a0a 0x3dc264847f015a 0x58c7278917113a 0x3c05688351472) (w 0x2b628284c908fe 0xcf635082850e35 0xcfe3ce837120ad 0x20a44038c7708d5)) (q (w 0x11fe29f878e88b3 0xc721a9c2e106a5 0x106a264c7b709be 0x2baa056c17b015a) (w 0xd5450f417b834a 0x115e5f48b5708ae 0x112c23184651015 0x102c269c5450872))) (q (q (w 0x28f43318a2716ba 0x64418871b0336 0x29405d81db004e 0x19543da8a410f3a) (w 0x107c0528e168337 0x102c33b84d289bf 0x1c6c0468a2716ba 0x9c00c88310de2)) (q (w 0x66c05280bb03b6 0x8bc11684df0672 0x29043da835f141a 0x2ab44198a351472) (w 0x288475f8347067e 0xd4425f83a501ce 0x2363ce800117d2 0x2b420d84570752)))) (q (q (q (w 0x2b41aa8001005e 0x343c2438c9a8337 0x1e3c276831c8753 0x10e421b86350c72) (w 0x3b9c00480270032 0x11d4418871b0816 0x1e7455d85bd0b06 0x28f2269c55d0f6e)) (q (w 0x400459f835704ea 0x23cc5db84c5017a 0x260c43688d514be 0xea4269898912fe) (w 0x32746378c99144e 0x15745008a21141a 0x143c076835506be 0xeac51c8a351482))) (q (q (w 0x20cc17d802f08ae 0xd443ce87b708b2 0x106c0cd800117d2 0xd5451040ed815a) (w 0x2b407682e30337 0x28e46218a4081db 0xd5e3ce835104eb 0xd54419833f1441)) (q (w 0xd5c2d7833f9482 0xd5e0008be9097e 0x28e41af88351f29 0x115e3ce83a986a2) (w 0x3fd451384751da5 0x334c6cc85bd0802 0x260405280bb099a 0x226c44e896114be))))))) (q (q (q (q (q (q (w 0x286c19c8ddb1132 0x129c25f83a501ce 0x3782266c55d0a0a 0x18f47fa88310b06) (w 0x38dc74190010be6 0x137c26687b71502 0x283475f8e91015e 0x39c1aa835f1442)) (q (w 0x45f48351097e 0x1e7428284a709b6 0x2b41d5835708ae 0xf62056c41b01da) (w 0x2b605682e105c6 0x1e7417c80a30765 0x20ac2d18cd8815f 0x3b61c48a39106a))) (q (q (w 0x2e0c150838b133d 0x139c07a43578f6e 0x36642cb8a910a62 0x157428780011576) (w 0x331c1258cd48713 0x29942628a91083a 0x22d452f80f50242 0x25f44c4897f10da)) (q (w 0x25ec1ab8a410712 0x2c03b8889003e 0x28d45498c791e02 0xc5c05e800117d2) (w 0x1edc18a8f250356 0xb84500811b147e 0x3ab21abc55d0a1e 0x1254415897d0b06)))) (q (q (q (w 0x20c4345871a8713 0x29342de85831986 0x2a421c5c55d1576 0x1314201801100b2) (w 0x297c62580f50242 0x25fc4b0886d116a 0x29041c5897d1312 0xd5c3d683891066)) (q (w 0x16bc287855d02f2 0x46c7928a3f01da 0x2fa41d280e71402 0xb8418b80bd0002) (w 0xe041c180118f6e 0xdc41bd8a21141a 0xc7c1708317015e 0x1edc1d683a7075e))) (q (q (w 0x2b41938a430262 0x143c1c3402f805e 0x2cd43708e6c815b 0x15d43738b3086af) (w 0xbc0008a448703 0xe0e0aa811e805f 0x28e21c3c4a514c1 0xd821c4ca431642)) (q (w 0x3d12041c083056a 0x1a9a1b0ca0d053a 0x28e215ac2cd056a 0x53415a438b8a1e) (w 0x295a1d3c3b9076e 0x1b3450643ab8cfe 0xa543a5844b075b 0x1d121d7c28907c2))))) (q (q (q (q (w 0x1a8a1ecc6d70cf2 0xf8636485f50462 0x1edc22587db0745 0x107641c8c7c8837) (w 0xb9c4158b0f0991 0x10e222bc7b70fbe 0x169433844958092 0x156482944c9896e)) (q (w 0x3ae07583b8899b 0x255a26fc7df16a9 0x28d425384e78192 0x141417b44df89be) (w 0x16bc00087df09be 0x1c3c41644df9436 0x28843e380ea89db 0x290c0aa802f09be))) (q (q (w 0x129c28284e689bf 0x103c26444e7946a 0x3514623856d083a 0x10763da859f1cbe) (w 0x1ec451082d50979 0x28d41b885050192 0x137c5f48275083a 0x40738a1b1482)) (q (w 0x177a13ac5af005e 0x1b2c4e1441d8db6 0x3046c0811089bf 0xc141c182cd018a) (w 0x1f1c53588af14f6 0x1d9c3ad87c30f8a 0xee40758913122a 0xbc50d8a430ad2)))) (q (q (q (w 0x2fa45ab42cd82aa 0x413a82cd060b 0xdc475b8c568a5f 0xb5444d8a2114be) (w 0x1ec425e8bb70eb2 0x286c51a85050192 0x14ce0008be9005e 0x9d613a82cd0a5e)) (q (w 0x103c5008ee720bd 0x2a1450682df052a 0x88216fc2e10512 0x131c4fa84a91efe) (w 0xd046b78bb714be 0x245c48088af113a 0x1e540178913122a 0x972110c7c70ad2))) (q (q (w 0x1fc212ece17046a 0x22bc53d812108ba 0x1e540aa89150442 0xa6a110c7c70ad2) (w 0x1fc4147810d0d5a 0x29ec1da8d6f0706 0x268c4cd891d116a 0x10045008a3d03da)) (q (w 0x314c21b867f0cf2 0x554017844508ce 0x7b63e385690f2a 0x1fc4133868f0535) (w 0x29ec1da83411ade 0x1dc1108901115e 0x1db425488991136 0x1c4c4ab8bb700ea)))))) (q (q (q (q (q (w 0x108c41680bd01c2 0x1e5417d8155005e 0x167c6a284db0ad2 0x28843ee87bf0f6e) (w 0x13b413a8a430fbe 0x1bc40f642218b3e 0x10cc03b809718d2 0x102c7d28175147e)) (q (w 0x13cc513846d01c2 0x14442f085d915f2 0x112c249822109fe 0x1e143ef87dd1442) (w 0x290c1d280e716aa 0x9d43db859f1a8a 0xb7c12e837c83db 0x9bc14d425d874a))) (q (q (w 0x35bc3f8868f021a 0x29ec1a083430c5a 0x24544808a71115e 0x100412e83b51226) (w 0x119c62984370caa 0x554017844508da 0x28fc52185690f2a 0x31a4378826d1442)) (q (w 0x10cc03b8071012e 0x3842058fa502ea 0x13cc513846f08da 0x124c2f085d915f2) (w 0x88422584ff0a22 0x2d543c287df0fba 0x7b43b0875b0eba 0xe94073859f1a8a)))) (q (q (q (w 0xb0a04bc2750f6e 0x5441d18457040e 0x5541738e231c6e 0x2f413a87b70b5e) (w 0x2584253850512ae 0x1e5451a8c5712aa 0x25c7da8a430ad2 0xb6c42a41519482)) (q (w 0x306c61282471396 0x54451087c7021a 0x255c0618955089a 0xed40408383094e) (w 0x3f4006802f123a 0x22d4090850510da 0x1e5451a8c5712be 0x3ed40aa8a430ad2))) (q (q (w 0x54651f8a41012e 0x5d63db8c6b1f71 0x117442a8c251a3d 0x1f1c0868c1b048e) (w 0x28fc0a881751442 0x30c4aa82751f6a 0x2041c184a712ae 0x34017891d076a)) (q (w 0x484282886d01fa 0x28d462b895f116a 0x15a43ca8a41012e 0x1edc59781551486) (w 0x21aa0a8ca4104ea 0xb6c43b834104ce 0x91c22e885500c6 0x1efc3ef8c1b1442))))) (q (q (q (q (w 0x484040800d02a2 0x21b445a83b501fa 0x257c0638901123a 0x141462b895712aa) (w 0x15a404b8a35094e 0x5540178a430f2a 0x1edc74740819482 0xf847fa8c56812f)) (q (w 0xac41da891514be 0x12742a5874b0512 0x200c385807100de 0x12fc7408c470836) (w 0x10740ba8155005e 0x45f48b57146a 0x2904040809704ea 0x1edc1d1408184ea))) (q (q (w 0x1d438c882882a3 0xb8408941758f6e 0x297c62b82ee8227 0xee407589150f7e) (w 0xbc52187950ad2 0xe1c3c740eb82aa 0x283414e82e1076a 0xc1407541ed8f6e)) (q (w 0x99427042078002 0x2fa441487210e36 0xd4a110c7b70002 0x2f406382210e2e) (w 0x20a441585831bbe 0x3ac5f487b702aa 0x3ed400082750102 0x31e1038a35094e)))) (q (q (q (w 0x31c056c5050159 0x31e00080eb17d2 0x350c0898f871401 0x15541f380bd0186) (w 0x227462b8afd176e 0x245448b8a5f131e 0xe04506829d076a 0x31c5ab8a35089a)) (q (w 0x45f4802f02aa 0x2040758b310d4a 0x28f425f8ff504ea 0xfc7c48e048187) (w 0x140c07e83e7080e 0x297c4c7889d15fa 0x244c48a891712c2 0x250c1da892b10e2))) (q (q (w 0x28342aa8567053a 0x1a2c2fb86d303da 0x28f403b80c30896 0x168c6ea81751fea) (w 0x188425f85830b36 0x5540638b57146a 0x2cc40008be9005e 0x5d613a808101d6)) (q (w 0x30e0758e510185 0x19bc5538f830c35 0x35fc3c78a270976 0x44c3758a010be6) (w 0x2edc05e82e106f6 0x3c1da8917113a 0x209c38a80c30896 0x1edc4038b3102ea)))))))) (q (q (q (q (q (q (q (w 0x45f480c70e42 0x55413a808101d6 0x26dc2254081805e 0x3ac04085750ada) (w 0x3ac5f480ad018e 0x245481c40818002 0xbc52180ad8712 0xbc1dc40c39472)) (q (w 0x26142dc40c782aa 0xe2c0aa80c71236 0x2042c18a390aba 0x30c5f4882a818f) (w 0x30c29987b50002 0x3d8a063c0c70102 0xfc10f81b70316 0x36944a1834b07d6))) (q (q (w 0x25d4492887310a6 0xee2075c97312e2 0x2fa406387b70a52 0xbc0008a390186) (w 0x206040838b02aa 0x31e17b87df082d 0x289c51e842b1bb2 0x1d3c32a867f0cf6)) (q (w 0x1bc4385844b0926 0xc5c72d81ab017a 0x3c943db8e8f062a 0x1c842d7831f05c2) (w 0xbe43ef837c8227 0xb240fe82bd02a2 0x1edc18f83150226 0x4c400083a505c2)))) (q (q (q (w 0x44e04083271402 0x31e2d780c71469 0x25543df896107d9 0x129c3d68c571836) (w 0x1edc18b80bd018e 0x44c352879505c2 0x41d28a430ad2 0xc9c5008131063e)) (q (w 0x311a063c7210102 0x12741648e811e7a 0x31c5f48151012e 0x28040988001147e) (w 0x280408d8081064e 0x20409882e1064e 0x3ed47598c56812f 0x2f42c1859f146a))) (q (q (w 0x3c943db83170d3e 0xc5a063c7950ad2 0x2fa417087b701da 0x25c0638a430002) (w 0xc9c50085af05c2 0x20409880e7063e 0xb841938a010236 0x283204bc0810262)) (q (w 0xf7472c8c650d82 0x19fc33d8a27147a 0x26a063ca01063e 0x3c0409080531db2) (w 0x129c4f28a35116a 0x1d3c352895d0fde 0xc7c1708f25018e 0xe940bc8a010262))))) (q (q (q (q (w 0xa241b98583147e 0x11d401789150776 0x5541c4897f0b7a 0x157407383271486) (w 0x1a7c04080971472 0x55452183730b06 0x4c418f82e11e4a 0x25c51c83271402)) (q (w 0x19c2d440c78102 0x20a40a1870b00ea 0x1edc63b83171056 0x19e39082e11e4a) (w 0x200a076c49b178d 0x19e50080e700ce 0x1edc41589d508fd 0xb8403386d51d02))) (q (q (w 0x160c72e85b880cf 0x19c5208edb053a 0x31c5f4868d141a 0x5540178001074a) (w 0x1edc1938a01063e 0x25c51c855d0262 0x4c4170811b0102 0x19e04083271402)) (q (w 0x1bc1d981230d3d 0x28d42cf8f0104da 0x1444282838b144e 0xb84792806709fe) (w 0xc7c19381311402 0x20e41c440678102 0x4c07540819066 0x2fc426285310b2e)))) (q (q (q (w 0x114404f81330242 0x15842ae8ddb15ba 0x28e45db80fd1576 0x290416688350716) (w 0x297c44e89850102 0x245448b891b115e 0x4c450d83b91226 0x25e0aa802f0002)) (q (w 0x1fbc51086bb073d 0x20d452185691a9a 0x24540408a4114f6 0x31e01781550772) (w 0x6ac1f5818d198d 0x283449188511442 0x1a344388e230632 0x1edc500803f0656))) (q (q (w 0xa1c0e6403f85c2 0xb843db831d1062 0x244c51f803f03a2 0x24544578121001a) (w 0x18e421c403f8772 0x1edc18e8831163e 0xf54170803f01d7 0x16f42628a2708ea)) (q (w 0x27c015858317e2 0x2b742288be9017a 0x3f455d85610aba 0xe2c51c80c3176e) (w 0x22744c28a41018e 0x246c4578a5f0102 0x41dc8915122e 0xfe04b8155005e)))))) (q (q (q (q (q (w 0x1aec4ef80a11419 0x30644ae89591442 0xc9c18f8155098e 0x2152040c5690f2a) (w 0x116c1a08acf0446 0x288432a8e710212 0x2c1dd83830242 0x37046328d4700ee)) (q (w 0x2404538891d116a 0x27945068dcf1526 0x27fc4e68a3513b2 0x1d943b484a9094e) (w 0xc5c040876d0ebe 0xc7c17d8155005e 0x1e5417083271402 0x3c943db8a3f0ad2))) (q (q (w 0x280404b831f05c2 0x290c00085af1e8a 0x19c01f8327106a 0x25c1708a010236) (w 0x206033803f064e 0x21dc5108d6f10d5 0xa7414980631b82 0xeec0908b7506c2)) (q (w 0x247445a89591322 0x3d2c3f789e513be 0x10fc32a867d147a 0x126405d800b004e) (w 0x3c0413680770092 0x14145138a350b3e 0x15a404084ff0a22 0x20e47a28a430f2a)))) (q (q (q (w 0x12fc07385af106a 0x3c940aa802f0002 0x280404b831f05c2 0x206033803f064e) (w 0xac0418b371419 0x28d407a89df0b1a 0xd3415080bd12b2 0x3c943db80e7062e)) (q (w 0xc9c500831f05c2 0xdcc3ca855d0716 0x20e1448a3902aa 0x35bc133823b0555) (w 0x240445a83410242 0x30644ec89e50eda 0x20a050cd4d0f8e 0x2884645811b0e7a))) (q (q (w 0x16f423a80870142 0x226c4bf85830776 0xdcc390891512c6 0xe94521884d0712) (w 0xc9c5008155005e 0xe2c04b803f05c2 0x2242041ca390aba 0x6ac3788011042e)) (q (w 0x3afc18a88311442 0x45f482e10f6e 0x55401783bb1232 0x2aec083812f0b06) (w 0x246c45789850706 0x283400783bb122a 0x20c419868d1482 0x2041c58a390aba))))) (q (q (q (q (w 0xfc18f83271402 0x19c0aa802f012e 0x463ca8e8a801f 0x19e44d803f94be) (w 0x12f444d87591d45 0xb4a040c0c91bb6 0x316204bc00f0ee6 0x28e2050c7770ee2)) (q (w 0x25c3ce802f015a 0x277c1d34097801e 0xbc4cb8991123a 0xbc78b83b8815b) (w 0x279443680f88187 0x3dbc14982b51522 0x18ba063c02f076e 0x23cc45182b51a32))) (q (q (w 0x245448c8a7114f6 0x5340af80c71226 0xf9c1f18be30186 0x195c2f380ad0c0a) (w 0x279448e8be68187 0x2f406184c10fde 0x14642798af90802 0x195c5f18605144e)) (q (w 0x1ddc3b8802f0bce 0x3d2c51e859f0b5e 0x290405687a10f3a 0x30e0078791012e) (w 0x1d8c6038b6d1b69 0x289c1ee86630c0a 0x2b40618a3f0142 0x1e4451e8f4b1482)))) (q (q (q (w 0x3c04b87a10f3a 0x29f43f740a18b3e 0x28e40b1855b0772 0x25c050802f1e96) (w 0x290c00787a10f3a 0x290a04bc00f0f3a 0x25c27340a188be 0x30e01f8914815b)) (q (w 0xbc06181550769 0x20e41d58a01075e 0x2b450d8151093a 0xc8c513859b0ee6) (w 0x1e8451e8a3f0b06 0x30e0078097146a 0x196c3158e2b0021 0xc7419581ab1402))) (q (q (w 0x30c37882bb062e 0x1bc51a87710ef2 0x1dcc0568a1b02a2 0x28fc2f380971f6a) (w 0x20ac00787a1147a 0x3c3b988390ee2 0x20e43b88773165e 0x2c8448a40ad801e)) (q (w 0xbc51c81630772 0x6f451a40ad815a 0x1f9c3d08f4b012e 0x3c5a6800f015a) (w 0x2b641c82ee812f 0x2b2061c7a11479 0x19fc75a40ad8ee6 0x1c513804901da))))))) (q (q (q (q (q (q (w 0x10440d580e51b9a 0x46c18a8317147e 0x1bc18f84bf01ce 0x127405684db0592) (w 0x1dc43b9883902a2 0xc9c50080c30f42 0x187a056c7790262 0x390c513897f07ba)) (q (w 0x13bc27885831d92 0x30c3b980551056 0x2b451c855b0716 0x3c943b88f01169a) (w 0x4c418f83271402 0x31e0078779012e 0x31a076c52b1f39 0x2d3405687e70106))) (q (q (w 0x3aea063c00f012e 0x1dc43b9882b0b06 0x3c5a680ad1472 0x20c04b80c7146a) (w 0x3c5a687e7015a 0x1dcc5aa4083812e 0x45c4d540ad801e 0xa240328360818f)) (q (w 0x31c51087c71b3a 0x336c0ce84490d42 0x37c37882710e36 0x1541d8811b1526) (w 0x1bc51a8a411e4a 0x451a8f01015a 0x280479287730f22 0x1de4098831f064e)))) (q (q (q (w 0x1e845a687e71e96 0x16bc04b800f0106 0x1f9c7a581b880ab 0x15428287a1169a) (w 0x20aa02ac00f0106 0x278c4c28e430b06 0x28e4426855b0fde 0x1e840418f4b00aa)) (q (w 0x1dc43b98b4d0fce 0x452283a5001e 0x1565218363001f 0x1963f487631f15) (w 0x20e25b85a509ed 0x112c0cc86e11479 0x20c05d8af70512 0x2ab40528481011a))) (q (q (w 0x12fc0738ebf067e 0x16bc19d800117d2 0xb8c1a88bb90752 0x28340cb87e7169a) (w 0x1ed426d800f06be 0x25e4198b028107 0x21b40418ddb1469 0x25c5208d991312)) (q (w 0x15742d78a0d0a56 0x286c1d4815506be 0x3c1a884bf01ce 0x2d34513800117d2) (w 0x1540be80550fce 0x112a041c00f0336 0x102c3fe86e70992 0xa24418871b01d2))))) (q (q (q (q (w 0x23405281db045a 0x39c22c8ebf068e 0x288417185af097e 0xd7c506809706aa) (w 0xea41a8800117d2 0x7443da84db001e 0x28340cb8bb90d1a 0x3c1aa8a2106be)) (q (w 0x28d43d88080811b 0x28343468a1b011a 0xea41af855d0a1e 0x1f9c007802f169a) (w 0x131a040c08300aa 0xce46f88a311fea 0x280425f80e71436 0x326417184d28107))) (q (q (w 0x3ac5e2408d98de 0x11d4041808d0f6e 0x16f41ea802b0b06 0x13146d780fd1576) (w 0x29ac52f889d130a 0x244c48a89171236 0x2ad41de8a27017a 0x15741518cbf02ca)) (q (w 0x25c1d48a410a1e 0x28845a68a0d05c6 0x28040aa835506be 0xd4401783a501ce) (w 0x1545f487e7001e 0x3072017c0810002 0x48c3744055894a 0x290c0578e228103)))) (q (q (q (w 0xb841aa83631442 0xbc18f83270262 0x4522800f06a2 0x3e9a017c4ad001f) (w 0x31fa041c79b1e32 0x1b5c3a7408d85d2 0x2b60938f9a812f 0x2be0cf867b0425)) (q (w 0x392063c7dd0a91 0x1b045d640df8276 0x3a6170826a81cb 0x1be432f81b5151d) (w 0x12ba075ca7114d6 0x112437741138532 0xa2c126411b888a 0x239c5258a65042e))) (q (q (w 0x1f1c3f889e5116a 0x158c1ac87930d82 0x1f64403414d82ae 0x111422486ea82a3) (w 0x57e3d98a1682ab 0xe5c1a082731031 0x5741af83be82cb 0x5e637987f482eb)) (q (w 0x206a0ccc36d1a9d 0x66e1cc8343025e 0x6f63b9877916cd 0x1e5452f8a7b1921) (w 0x81e492894e83db 0x87e3e186ad0fd1 0x88635d83650fdd 0x35a2111cc0f0fd1)))))) (q (q (q (q (q (w 0x129c4b4896314be 0x2941a4423b8b16 0x19e0338dda848f 0x228212ec9810061) (w 0x1d6466942678cc2 0x226c5358a5f060e 0x129c0648ddb1132 0x9b633c8e6084d7)) (q (w 0x13e2137c7c71395 0x35da138c0bd094a 0x1f344d842758ad2 0x1cac3aa8998851f) (w 0x7e2149c6f91b3e 0x18c201cc039054a 0x18220fcc6fb0366 0xa6e361825108b6))) (q (q (w 0x36da14ec7db1b41 0x25ba07fc0ff0146 0x264a150cc1114e6 0x42c65542a38d82) (w 0x1f341a18b710212 0x1e4c15190048557 0xac62b182208547 0x9a633a8ed504d1)) (q (w 0xad60c4818f14b5 0x2f2a15dc67d2069 0x1c243a342bd8be6 0x21c0fd42c38ce6) (w 0xd60b080350b7a 0x1e4c35986630c09 0x263c0c880e48593 0x2d6c61840e594f6)))) (q (q (q (w 0xb4e6aa8226859b 0xb7e1a18a950fd5 0xcb417080d3062d 0x5360c8814c81a7) (w 0x1114076808104c5 0x1a4408b81db0466 0x5cc0468ba31752 0x373c63c882f0792)) (q (w 0x972040c7bd062e 0x3fac78240ed92b2 0x1f6475f834702fa 0x8ca0bec2e1148e) (w 0x1fda0edc25304fa 0x157458b42338fce 0x9761718bf684a7 0x3392177c1530241))) (q (q (w 0x333217bc2f90f16 0x3b72182cbcf152e 0x52407b43198f8e 0x42c62640c5818a) (w 0xc7617189a48293 0x2b42191c35b1ed9 0xe6c5b7432b8f9a 0xce635d8c8c865b)) (q (w 0xcee3e2854f0fd1 0x5fa19fc8331661 0x156c591417f8f8a 0xd4e7e08bf0869b) (w 0x1921aac3791e31 0x1cca032c9e3132a 0x109a1b0c487054a 0x1f1c191407f80fe))))) (q (q (q (q (w 0xdce41d882a8647 0x320a0b0c1610b79 0x154c1fc437d8076 0xe0e36487448703) (w 0x29621c3c79d1595 0xda44c543898f3a 0x3e44261438b85c6 0x1e5c286855b1ece)) (q (w 0x1884343439787ba 0xe7e3368a3e8733 0x1a021d1c621081d 0x188434143a78c42) (w 0xeae310871e8753 0x28fa1d7c6210821 0x17dc51f43b18be6 0xee631e8a3e876b))) (q (q (w 0x28fa1ddc63f147d 0x190c51f43bd8c82 0xfb63878a3e87c3 0x28fa207c649147d) (w 0x192c51f44118c9e 0x106e3268a3e882f 0x73a20ec653147d 0x188438d41cf8c42)) (q (w 0x73631081cc8847 0x28fa213c621192d 0x19bc51f442b8ce6 0x115e31086848867) (w 0x28fa22cc677147d 0x1ecc51f445b8f72 0x117e3238a3e88bb 0x28fa0e3c1c7147d)))) (q (q (q (w 0x1c5451f446f8e12 0x12be38c8a3e88ff 0x28fa25ec711147d 0x18ec51f440b8816) (w 0x13263228a3e8983 0x28fa0e2c1c5147d 0x2ed451f41c98392 0x13865c98a3e89a7)) (q (w 0x28fa273ccb9147d 0x10bc51f44ed9a56 0x13be6bd8a3e885f 0x28fa278ce6f147d) (w 0x399c51f45039cc6 0x14be6478a3e8a53 0x28fa299cb5d147d 0x243451f454f9dc6))) (q (q (w 0x15563108fea8aa7 0x28fa2accb79147d 0x18847da45659682 0x15de59f8a3e8acf) (w 0x28fa2c2ccaf147d 0x2dec51f45a79fc2 0x170e5c48a3e8b5b 0x28fa011c023147d)) (q (w 0x137c51f435786ae 0x175e3108cda89bf 0x28fa0afc15f147d 0xaf451f426984d2) (w 0xb0e1618a3e857b 0x20219ec6210679 0x18840be40818c42 0x177e1b48a2082fb))))))))) (q (q (q (q (q (q (q (q (w 0xe5c3b287690445 0x1e5433183dd0d66 0x1db460d42238ab6 0x30843f843978ece) (w 0x17de2c188208be7 0xc5227cce4509f1 0x12522fcc7790ee2 0x3afa24ac67f0936)) (q (w 0x145c279460f820e 0x163c09485b88c3f 0xec16680f88253 0xb3646a886d1a1e) (w 0x72a155c3590555 0x116c3c7462184fe 0x59c15f46238962 0x2e52313c3cd0796))) (q (q (w 0x18b61e6827f0276 0x18be4b08a710fe5 0xf3a31ac3310799 0x1042071c0e30276) (w 0x54c60f4637881a 0xaaa31cc0fd01f2 0x11bc351463b854e 0x52a31ec7d5076a)) (q (w 0xfb4413463f8a2e 0x6a41cf8ba48c83 0xddc3ce8d05004a 0xf2c0b38b7e8353) (w 0x190e6f18be082cf 0x12d625a8aa7099d 0x42267c5691e61 0x19163ca85691eca)))) (q (q (q (w 0x3dba323c3252059 0x395c26546498642 0x26544c88a8713be 0x1e541ee86670c12) (w 0x19361d8878e8c97 0x193e1cf83b102bd 0x9a2329c3371879 0x3b5a134c32f058e)) (q (w 0x9ba336c65d0806 0x19f45de426f85aa 0x19c6378841c8cdf 0x13cc41683a307d9) (w 0xd942b485f28ce7 0x61233aca7b14be 0x27946e38219031a 0x1fc41cb899b07ce))) (q (q (w 0x19d46c18f311836 0x1b041ad87c70ad2 0x102c70841858bce 0x4e458d467788b6) (w 0xdd453b46818276 0x1da416446838572 0x189a164c3dd0996 0xe5401144cb86d6)) (q (w 0x11dc2af85bc8047 0x189e163865288ef 0x194e22d840b0821 0x1a163cc86e1085d) (w 0x28e2343c46f1715 0x210c51c451f8a3e 0x1a3e41e8a388d1b 0x28e2348c83f1471))))) (q (q (q (q (w 0x148451c45738ae6 0x1a764228a388a43 0x28e22dfc5bf1471 0x123c51c46a19072) (w 0x15d62ba8a38891f 0x28e22b8c5711471 0x167c51c44938926 0x166e2cd8a388b3f)) (q (w 0x28e22cec59d1471 0x172c51c45a38b46 0x16862d08a388b97 0x28e22e0c5c11471) (w 0x125c51c45c58b8a 0x126624c8a38892f 0x28e22e4c5c91471 0x173451c449d893a))) (q (q (w 0x174e2e98a388b9b 0x28e228cc5191471 0x145451c451b8a36 0x171e2e38a388a2b) (w 0x28e22e8c5d11471 0x15b451c456b8ad6 0x16662cc8a388adb 0x28e20b5c16b1471)) (q (w 0x5cc51c416982d2 0x5be0b78a3882e7 0x28e22f1c5e31471 0x177451c45d98bb2) (w 0x17862f08a388bbb 0x16a22bdc5af0af5 0x16bc2d545a98b5e 0x128e2d784a28b57)))) (q (q (q (w 0x213224fc5af093d 0x16bc2bc46a78b5e 0x15f62d7857c8af3 0x14920bbc5af02ed) (w 0x16bc29545258b5e 0x16be2d788468a57 0xf62361c7a71489 0x1e4c10f43d98922)) (q (w 0x1b1e19783cc843f 0xa3a195c7ab0655 0x19fc313428f8f56 0xe633480388c4f) (w 0x59a0fcc65f03f1 0x1eac12741678662 0x9ae3d8826a849f 0xdf2196c7ab0659))) (q (q (w 0x49c092437d8cc2 0x49e3e6819a824b 0xb7a0b2c7cd02c9 0x1acc032419b8f8e) (w 0xb7e3d783fc80cb 0x2fa1fec3590c75 0x5c42f140bf8f26 0x12f43a646cd8a46)) (q (w 0x201a372c07516fe 0x125c3a745738ae6 0x1c162ba88088e03 0x1c263da859f1a89) (w 0x102c294805b0869 0x16e24b851f0b32 0x1d402384990879 0x10d228ec51d0b42)))))) (q (q (q (q (q (w 0x1782387c40b0a32 0x20ba388c49902e6 0x5c408283d101ae 0x20b206bc5190096) (w 0xb1c1598b970bae 0x20dc1c383cb079a 0x5e2082c33306ee 0x25c44968943080a)) (q (w 0x1e3a0bcc59712e6 0x15022a2c5450a8e 0x1e54108453f8a7e 0x29144fc8a408423) (w 0x15063b880c31486 0x34320b3c1670c69 0x2a6a2a3c7d70faa 0x1e0c2a38651004a))) (q (q (w 0x175e3ea87d707ee 0x341231ac07313b9 0x4512465186ee 0x8ca38bcbe90e2b) (w 0x18742338809078e 0xcd46ea8b491402 0x1e6438b837705f2 0x1f5c3ec87870f06)) (q (w 0x377451242338bae 0x2fa400087870466 0x1c6680a8f268467 0xa6438dc8cd1999) (w 0xa6419283048e3f 0x283452089fd1436 0xc5c5168a271402 0x15c0a383c70146)))) (q (q (q (w 0x2c423383ef1012 0x39ac5d285930896 0x1dec3c387830fce 0x175c3eb87d50fb2) (w 0x6940cf8547030e 0x2ff202bc3770466 0x175c51643058652 0x6d41928cb48a8f)) (q (w 0x286a2ebc2d5072a 0x290414c85d7060a 0x2c4219867913fa 0x2a9c5008a0d144e) (w 0x61c5f487d91442 0x195411981a5033e 0x21641fe45d780ae 0x240446685111a1e))) (q (q (w 0xb544698bbf1196 0xc943ec8a21072a 0x290239ec0b113fa 0xdf40fd839f0532) (w 0xc1450d83250e7a 0x283405889fd0076 0x61c5f48aa71402 0x195411981a5033e)) (q (w 0x15e2eb854700ae 0x2fa2119c68d0e09 0x15c38b43058002 0x151e1928d6680af) (w 0x36006845500c5 0x175e2b8856b0895 0xf3a320c45d0c81 0xe0a382c1730596))))) (q (q (q (q (w 0x37ac3c7438388de 0x42c08f471785c2 0x187c215805a8e7b 0x16e258845b0816) (w 0x12ce259856b134d 0x1a740b9816b0dc9 0x10f45848e8c8c3f 0x102c30f870f0bc6)) (q (w 0x1b9624b842b0a32 0x16aa387c4970c3d 0x1f1c15145ab8a86 0x13d40e4851c8e7f) (w 0x148c06c84d30816 0x19fc38040d989ce 0x63c1458d8e8a3b 0xec1be826716b6))) (q (q (w 0x15c1464701836a 0x3cda146c7a106ee 0x34421b6c36d0af2 0x5cc03a475180ae) (w 0x29c4547475382d6 0x1a0415f475594d6 0xdbc19483cd0796 0x132e19a84ca86df)) (q (w 0x17623abc55119d5 0x102c62747598a32 0x1124374475b88b6 0x102c34446e9888a) (w 0x1e840d284ec8d13 0xf340b5882e8ebb 0x296a3b0c3330796 0x13923b3c10b021a)))) (q (q (q (w 0x76c5cc476f9b56 0x4e43b987e1068a 0xf2c1e6882f169e 0x14d20edc33305c6) (w 0xaac3b38557102a 0x1f400981271c4e 0x18246cf876b0ed2 0x3e246ac8d090536)) (q (w 0x19946be8ce31e72 0x1f0435b81910532 0xaae55c890106b6 0x155e5b18abd19a1) (w 0x17823b5c5751005 0xa723c3c5dd08c6 0x178213ec27d15e2 0x112a14ec16b0b42))) (q (q (w 0x19023c8c56d0aea 0x36c18d46418b36 0xf2c3408b7e8f4b 0x1a0619483691a4a) (w 0x1d123d9c54b08e5 0x19423dcc61508c2 0x1a746c646518f3a 0x1f0e0cf85ce8f77)) (q (w 0x1f163de8c551e01 0x13e23e5c67d1629 0x105a27cc78d05ca 0x26c03a47df8762) (w 0x3c4c1f18a5a8fc3 0x34243f487630c0a 0x2f7c78947eb843e 0x6b442847f387ce))))))) (q (q (q (q (q (q (w 0x36946a083030182 0x1fde0d686388feb 0x20623fdc2e51f5d 0x1a741e547fd8736) (w 0xf2a400c32f058e 0x1a34363816b105e 0x5c41e846c7865e 0x210414648118d3a)) (q (w 0x204e1d88616851b 0x6ac17f8df30835 0x6860d0866e902b 0x178a053c0a7048d) (w 0x149a123c51f092e 0x19be23985dd092e 0x1bc4312845b0fbd 0x20aa312c1ab0caa))) (q (q (w 0x126403a47df8ee2 0x15ce3cd85728933 0x5a60b7816900e9 0x30ba088c8a50221) (w 0x15a40f6416f8f8e 0x207e34e8a408f37 0x3b9241ac849144d 0x2f0241cc5e70cb2)) (q (w 0x1edc4188c8b0fb6 0x684004483d867a 0x6863c5877905d2 0x2b3a174c0270011) (w 0x2c923bcc10d0212 0x28f41d386b71ca6 0x2721d3ca270e42 0x2765008deb038e)))) (q (q (q (w 0x27f40e3c02f1449 0x1aec149483f948e 0x291432883511486 0x1dc43db83b31fae) (w 0x31e42b383150f4a 0x274500832f05c2 0xd4418c8a209087 0x1aec3d08bf71732)) (q (w 0x19445168a43074e 0x210c10181fd1faa 0x31e451a850b0806 0xa2452389fd05c2) (w 0xae4506832f0826 0xb1c520865d105e 0xc6604e8a01107e 0x19f410780450011))) (q (q (w 0x1fe41a89060841f 0x28f4742820e874f 0x290c52085f9074e 0x1e54191420f81b6) (w 0x147c7508a2d1442 0x29ec2328d950dda 0x1cbc4de89bf1572 0x403c76982bb08ea)) (q (w 0xc4400489f9147a 0x83c10181fd061e 0x38409f8a35075e 0x20bc197828901b6) (w 0x1be415c8a0d0d76 0x290c1638a410f82 0x1f2c3228a2c81b7 0x1aec0d083170efa))))) (q (q (q (q (w 0xcbc5068a411486 0xb842a08d048407 0x290440787f906a2 0x80c51a420f9486) (w 0x7f41078a3d1df6 0x27f43e080db0636 0xb1c159832f0512 0x1a3a06dca430572)) (q (w 0x50c232869f0946 0xaec1d783170872 0x11477d81a107ea 0xcbc3db8e9d0012) (w 0x2584716876e8343 0x1bcc243847b031a 0x305c6cb89d90df6 0x1f1c1ad83231b3a))) (q (q (w 0x26ac3478a210a12 0x28d42b3883d0d3e 0x2f40708143027e 0x290432b86bb065e) (w 0xb845ac40e18f26 0x8140d08a3d01c2 0x2834163828903fa 0x240058a430572)) (q (w 0x1edc16282b31d3a 0x1edc68d882f065e 0x36e4fe80db148a 0x1e94070c3b30ca1) (w 0x289c06d882f065e 0x2804523809d0632 0x6840fe86508343 0x2745238a0101b6)))) (q (q (q (w 0x27f40e38319144e 0x144426740db948e 0x55c5178c348343 0x7f6051831a838f) (w 0x3f5419780190176 0xcbc06d8a470412 0x1b1a101c83f1402 0x3b72102ca4306ee)) (q (w 0xeca107c5050d82 0x20fc197820303fa 0x392c52041fd9402 0x80e347869d148a) (w 0x25e2159ceef0645 0xb9c1b58f071e0a 0xb1651480028577 0x1a74187c75307a1))) (q (q (w 0xc3e347830e8623 0xb845ac8a4719b1 0xc6641f8a01065e 0x11442b0812f02f1) (w 0x55c70f8d6d0ebe 0x25644c28c2307f2 0x277c4f18a71116a 0x156c28789d913ca)) (q (w 0xda45d441798f2a 0xb840bc834d1442 0x3f5451687951482 0xd74510431b9486) (w 0x195418d8351063a 0x3a454983b31dea 0x27f441e831909b6 0xb845ac880f148e)))))) (q (q (q (q (q (w 0xcbc0fe81c3061e 0x28040828a4301b6 0xc76037883f013a 0x3f54140852b0ce5) (w 0xc3c52380e90766 0x280419781fd0386 0x1e1441d806f01b6 0x1edc41f831d06e6)) (q (w 0x2d64523806f19b2 0x20fc500832f05c2 0x28840b78a2c863b 0xf241c58fd506a2) (w 0x3c0409d813f146a 0xc3c1708b5900ea 0x36c19781fd0386 0x27450081051486))) (q (q (w 0x1bc18c413f907e 0x2bc51e416f827e 0x2884118831b030a 0xf2c506835106d2) (w 0xb845ac880f0d06 0x1e54197830f0a1e 0x4145218fd5145a 0xd740bc834c830b)) (q (w 0x4b41c541798f2a 0x29040bc8a2106d2 0x28b40c2883b104a 0x10477a8fd50caa) (w 0x136c0748a930766 0x290c09f831d02de 0x27f44078105061e 0xcbc06d809d148e)))) (q (q (q (w 0x7f40e181ab107e 0x202020c2e11402 0xecc3b987770116 0x3f5c1c7817d0792) (w 0x291c1b480e917ee 0x7f40e180db013a 0x280441f832f0f8a 0x3fdc315408185c2)) (q (w 0x1db43b4829102ca 0x19546388e1f04a6 0x143c3e680771dea 0x276455c8a711202) (w 0x278c4c289df12b2 0x1e541ae855b1276 0x1f147ea8a2d1526 0xeca082c2e1065e))) (q (q (w 0x291c4fe810501d2 0x27436181fd0356 0x2045108a01107e 0x382082c041148a) (w 0x20fc0828a4301d2 0x2c0441a40e19402 0x6741c78a2d0a4a 0xddc51e81ff0402)) (q (w 0x28d40d58f7d0ca2 0x149481440e9875e 0xe3c1a88a2a820b 0x1b041508a27020a) (w 0x67c5068a3d0f26 0x61c0cb81ff0402 0x28d428483af0356 0x4160748a4313fa))))) (q (q (q (q (w 0x28843b887731ded 0x10541a8835d1a0a 0x1f040828fd5145a 0x28d42c580e91486) (w 0xcbc04e8a4701c2 0xb8450081fd107e 0x1912070c041148a 0xb845fb88011e96)) (q (w 0x290c3e08fd5145a 0x3b02074ca450ca2 0x141425380e906a2 0x290c3e08fd5145a) (w 0x289a074ca450ca2 0x1b045208be30502 0x138c0144105858a 0xf5c0b28889159e))) (q (q (w 0x36440bf876d0ed2 0x3bec51385111d82 0x26446b78105147a 0x27844808ab9116a) (w 0x35344ec89e513be 0x1b0c1ba8a0d0ad2 0x29143e08fd5145a 0x28d43e2806f00ee)) (q (w 0xd74170832f01d2 0x2902014c6511486 0x2fdc4008a3d058a 0x204510835d0052) (w 0x194452180e9146a 0x6ac04e8a4713fa 0x3840208a4505c2 0x20fc50081fd0386)))) (q (q (q (w 0xcbc10183d08053 0x36c1a883c88083 0x70c0708753065e 0x206500883f03fa) (w 0x28f404080410409 0x1d4c0148187033e 0x20fc0fe81c301c2 0xa6500809d01b6)) (q (w 0x87445f890916e1 0x177c1e440418dfe 0xb5431d4081872a 0xaaa04ec05d00b2) (w 0x27944ef88e71322 0xd6c3c9800313b2 0x17c6cd8d7081b7 0x3a632f84fa81c3))) (q (q (w 0x272a082c7990c99 0x21c154412d8be2 0x4fe0b58b7e810f 0xf2a09dc13b00e9) (w 0x5c41e6416f8c5a 0xf3409f83ca82f3 0x15c082413f8d3a 0x20641ce8594820b)) (q (w 0xb6482c417d902e 0x65e3d082f6830b 0x21e39580870e51 0x1da4255820d017d) (w 0x340c41285e2817f 0x18741cf86ec833b 0x1fa20e1c3b10c36 0x16aa0fec21f1d5e)))))))) (q (q (q (q (q (q (w 0x60416941ff8282 0xa3c0b28b710d26 0x147c259418185aa 0x80e35087088403) (w 0x1262102c70f048d 0x1d4c2ee85e30b46 0xfcc2198564841b 0x150c0a085a88503)) (q (w 0xa866d78cc88283 0x2012154c563162d 0x3d1c37542ab80ae 0xb4e3c183b5100a) (w 0x1cca17bc25714b5 0xa450d430f890a 0xc6e28989fc8633 0x1d9a04cc099093d))) (q (q (w 0xd643e68e7b054e 0x12ac2548a5a863b 0x161c6fe434d8986 0xe2e28a8a9886e7) (w 0x179c1ee83e311dd 0xe9e1bc8a0c871f 0x31141188283082d 0x5c434683cc8767)) (q (w 0x1faa24cc377066a 0x263c53d89f50676 0x342a19dc55b14be 0xdac0de44a390a2) (w 0x1fbc53e8648837b 0x12ce1b58a0c8953 0x130a267c2c11419 0x34f405f44c3817e)))) (q (q (q (w 0x10a44998a5f131e 0x199c28883dd1aea 0x34f426140bf8076 0x14441ee8a5f131e) (w 0x21ec71c44298cce 0x130e3d5839d1a16 0x13ee2ad87950fd1 0xe548168aa31041)) (q (w 0x15c2d345418f9a 0xf540d6834c8a87 0x914124856503e2 0x1fb435286b10d8a) (w 0x25544ec8ca10fd2 0x7c63ca803b1196 0x6be2f781af1ce5 0x91616a839516e1))) (q (q (w 0x17821a6c55f1a5d 0x21403f455f82d2 0x16362c68fe680ff 0x1fba2d3c36512b9) (w 0xce635d83391582 0x127c04a8071039d 0x160204ac74d1e86 0x1ebc6d945818532)) (q (w 0x16ae5448a0c8b53 0x30ca2f8c5051a91 0x2894521816306c6 0x3d1441d88330a12) (w 0x20a44fe8a41101e 0x28d452389fd0192 0xfb43c1841b0816 0x199c5208a2702be))))) (q (q (q (q (w 0x19540d58a3d0cca 0x11740f081dd03be 0x77c66b415f836a 0x16ec28480c903c2) (w 0x6d43278a410cd2 0x58e0d5815f0bf6 0x312c51681831629 0x1044200850902c6)) (q (w 0x289c32a845d0762 0x19a42dd80c90f62 0x17ec0da864f1482 0x112a0b1c1ab02be) (w 0x147c100820d08da 0x60e347879f0502 0x58c0c185f11459 0x10040f081df0192))) (q (q (w 0x105c257847f0822 0x289432a845d0762 0x19a42dd87b1144e 0x17ec0da864f1482) (w 0x11a0b1c1ab02be 0x308a023c5e10b46 0x26fa0c1c9df12b2 0x35940fb420d9cf2)) (q (w 0x58c52445f18f42 0x1fbc17f8e2e82c7 0x12a6280855b0952 0x5d22fcc75d1419) (w 0x874786462d923a 0x2384557824d0a8a 0xedc43d89150016 0xbfc06584871986)))) (q (q (q (w 0x25ac4e48c4b0e5e 0x77c0d880cd0c5a 0x104420081dd03ae 0x17ec2dd87b10de2) (w 0x1ffc352852d0f32 0x1a1422588230be2 0x11741d8841708fe 0x1a9c2bb8a0d0caa)) (q (w 0x19a45138163074a 0x6d40af864f1482 0x28b4809835f0356 0x16ec2bb823d141a) (w 0x58c1d286a70bf6 0x193c5208669144e 0xede0da81ab02be 0x1f4c577835f1419))) (q (q (w 0x18ee1a883631486 0x14e43c781a7155d 0x4c262465d8f32 0x21ec48a88e104a2) (w 0x16cc0658487077e 0x3814625872f0b62 0x18b44af896b1392 0x200c35286e3141a)) (q (w 0x1f4c1ab844b0cba 0x1ec437881d70f32 0x404c31d80cd145a 0x11fc51383b7047a) (w 0x16ec0ef81dd082e 0x104420085fb0cd2 0x290422e86550762 0x6ac0da815f0c9e)))))) (q (q (q (q (w 0x1aec2fc401382c6 0x1ec420084a90d4a 0x1044513823d145a 0x193c52086690b76) (w 0x58c1db863b0bf6 0x57c22e81ab0762 0x1312065c1b50caa 0x2724702872f0b62)) (q (w 0x2834316895f12d6 0x186c35286e307aa 0x290c050801309da 0x8f451690130196) (w 0x104420081dd03be 0x11741d884170de2 0x1ec451381630caa 0x193c52086690b76))) (q (q (w 0x6ac0af85fb036a 0x5a429185dc8027 0x15b4516800f13fa 0xd5c22582010b36) (w 0x32e3cc87d319f6 0x10fa066c59b1055 0x5a41f7848f008e 0x1f7406640478a46)) (q (w 0x3c4fe80470896 0x244c221812c808f 0x2ec432486b90d52 0x6b41bf82d50f8e) (w 0x3360ee81df036a 0xb8c37685451165 0x33451087a10be2 0xd8c3d884450a5a)))) (q (w 0x1e542fd85bb094e 0x32c52180471046 0x29043348a270026 0x11fc25781630c9e) (w 0x6ac0af83b1082e 0x32e32a81b508ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,14020097521898996146236),(2,1099003118413873365),(6,9887819639268466335753),(7,5704785945),(8,1531292598621872153),(9,9408312408882750496807),(10,116561655931021),(11,15975186632399147565061),(13,8560226109437932511365),(17,68626385329631267472830494568171896887),(20,1499176),(23,532505),(24,106390158035981836828803097),(26,479166756170136185399664706306570014892049),(27,10478164998021380833297),(28,89464679944436779162320913),(31,1878069769929400345),(32,172883715313537646902699256969453604585517),(33,92919001399433),(35,348491517859458819342787940873293854842945),(42,9076766467046702309459),(43,16980599013),(45,8892299034559366611040),(47,84628386437721898168295441),(50,1059714456840302059865380298788),(51,37782510923167361946542105),(54,222654191878160),(61,77380144857966262831390878),(63,99135754527523827993550865),(64,58337459990946486665338935),(65,9445872513898264363181),(67,61146779990770796269457309277274570782),(68,38387305919409498479771664),(70,1108003718182658195),(71,633898146455067160037731631249),(74,348489191548201957477573004847304990842977),(75,77380144830940816776732848),(76,5192893617573557357046250717380705),(78,777464730353658090669857939469),(80,16442687588),(83,137451571470483),(85,70126147164364328548991108),(86,84628054283738580041015304),(87,8892362069009554022536),(95,2535588433074344540246085917286425),(97,2007140),(98,10330573028834574327833),(99,9408839397670125191322),(101,77077101147261588480532519),(104,117110539223213),(105,135252212392083),(107,633890287293379400592226721888),(108,574473397164594652662899458144),(109,38388006967745190874685481),(111,963858841145106578),(112,2535581004225035434384021384273937),(113,633883637721706630220229042322),(114,126035128849273409461657641),(116,886403455877045606086963814441),(117,1022576860013924933752968257558),(118,103065612032041606598361113),(127,12215132311),(128,11275608201),(129,119308287082633),(130,9335160512713541959782),(136,14499546197790021607442),(137,89464680070537568997154854),(141,1135037413527871660),(145,72845197051657039306326174),(146,945879886451055114052243300383),(147,945881095376874730880709836831),(148,7748752016770491319457928920629279),(152,100059920670745),(155,130869688240410236721250326),(157,95668317380752),(159,1085473625686343776),(160,122609909063777),(164,15237393443291700338707),(165,7969961829224621981798),(166,309515538777224425530873626649),(168,9445872510600199241915),(170,1080994217999425708),(172,8892375604549394178212),(173,129660873150808442737401864),(175,9408866356034963578919),(176,106389051208817216625778705),(177,9408312390740808638503),(178,945881095376874730880709836847),(179,9445818439364976763033),(180,95668317397088),(181,106113677910112),(182,106114550341785),(183,9445602263833815343255),(184,106113677860960),(185,106113677795424),(186,11806353092075854364717),(187,725166411626971233),(188,9445602263833815228512),(189,73753182891143743806185645),(190,63477735956564657585717054817606221879),(191,562999987106652220),(192,4259869748676089753491601264032602384387899431),(193,14056981987452319866962),(194,1022575349041176426090508771347),(203,70126147101307335890895012),(204,9445872510601273024699),(205,309520072654889869058316320794),(206,77077839535010522290454624),(208,2535603289261842370909834196656153),(212,76473450290564168244592742),(215,886403455877045606638934106147),(220,4612172455571494707260),(222,1103488024128643245),(223,604186074354943536047022768328),(224,111225861386506195044180016),(225,5111771405590002187492511458820198),(226,96218610196582),(227,2576175539736011322434325649211400),(228,100617059360870),(230,95668787273831),(231,100067236438119),(234,9003096601389707141321),(237,1153027620096925865),(243,1139543211641413805),(246,15385147558010628513852),(248,20690823209106314529989440122258766778280922863964120898936857),(251,1062977070777835666),(252,108203214796074094030086185),(254,1010273924621969215449662718042),(255,139652943274081),(256,1031444725486919776),(257,1148550411902967904),(258,5192893615759578246241156544118880),(259,2761029),(262,13614260135730873040981),(263,309521885785477477704791334937),(264,37783433354953238615048217),(271,1711436585059000412),(272,1711436585461579821),(273,4612194980717128228937),(281,9335115463521987952736),(285,38388006895679902000275481),(286,125908377215078),(287,117651435364375),(288,131403183644839),(290,11585127268431583174698),(291,77380144776888824685133920),(295,124826276627459151428313115),(297,12986944725439595806745),(298,8670816494189718904986),(299,12544308441011691651157),(302,1031430430157922473),(307,732891635790277062173288349721),(308,1085473625350676582),(309,29319661241960341291974681),(310,9445872508951535886524),(311,1022576255735541137062188507191),(312,9076770979995399643159),(314,37783433390988083149316164),(315,8892326057257448579174),(317,2576168112700828914875934930616368),(318,633902378359559156682473218223),(320,9003074083390697840742),(326,139104396026049),(327,1720444884026351671),(328,1531272257522507853),(329,21104030026474001351869939550796611632),(333,7221280614359363798183568682098724),(334,77379222417164391754752096),(336,5679292583396372769274654231887897),(337,309521885859327508242703425577),(339,94905362591999278646140963),(340,12987070831177165832217),(341,9445872510601273319612),(342,122105640140007374858846224),(344,1711436585461620781),(345,314474553190503135473606025261),(346,32039854976019254292553746),(349,58337570707452373413183640),(350,9003074083387744747622),(351,106114751766686),(353,77380144848958513351098470),(354,38388006967746293205008422),(356,7221379655909920746056704592617545),(358,71946574860356863271360601993230098436),(360,1153058960070918270),(361,5192923329948036491542877756031078),(366,314473646385435442063478226985),(367,20273079950280167150831123621585764393),(372,1613970),(373,120409141239955),(375,10478164998019770097676),(379,56494542842845556218817055704096063492),(384,11437260579666835849238),(386,16980598849),(388,107599010140682712871411717),(390,12618577296968697438233),(391,111225344855152481691631633),(392,8892199939422968725600),(393,6789226075725136986262),(396,442408),(397,83569393999945),(398,6368991084355941403851754108723204),(401,14020088509751938736173),(405,1720444882952609847),(406,124826276857142732424339497),(412,309519165813086324480763338793),(413,69288544868723930282629439414008979497),(414,131957435752551),(415,9408979022454189818076),(418,103366643761306),(421,220455168622608),(422,114852565098911132782698573),(425,18777313062001057206856291759597944864),(426,77380587633871627247689901),(427,633901773896676368766224408678),(432,111225344855152483302187025),(438,42540427911505163176730027970444877921),(439,1153027620029784237),(441,14093884494345342296155),(446,732891635790277066021579030553),(448,12544348983853698449493),(449,77380144844453266335596646),(450,132507057627180),(451,140204713017537),(452,1153060609606910145),(453,9076798001594171441248),(454,137451504091180),(455,59485244981182859689042600359226523652),(457,16845856894),(459,37782916774056632907169843),(460,1080992017096704103),(463,132506789388390),(465,13423403111),(467,139101174472748),(468,1080992018975752295),(469,1144045712696524903),(470,132507057872940),(471,14362927207),(472,15369789542),(473,74357498213465677387620454),(474,15772442726),(476,131406874599526),(477,124807925784678),(478,135805726679142),(492,9445818464106740031689),(496,135805726416998),(498,1153060609606779073),(502,140203907735654),(507,1053968221517553861),(508,12544308438262912581717),(510,777464730353653582121756917764),(517,118210990497894),(519,9076870068534930620518),(520,9076843043636752203878),(522,4686035998007800537148),(523,9076870068534930358374),(525,1071984267951915110),(526,9076870065234516426854),(527,139100771778724),(528,130307497607212),(529,1080995317913337959),(531,100067035111527),(532,8458074324795143337359763824779289),(533,132506789159014),(534,107598678099292685909925924),(535,9003074083390160969830),(536,74357129229057803381031049),(537,128108474212454),(541,139104396091436),(545,222658218901580),(552,10478187529764151230490),(553,15237474508084322050083),(555,1049464070926041191),(556,128106594902118),(557,16577650790),(558,17114783846),(559,135803042062438),(565,77380587633871627516330172),(567,132507192090726),(569,9445732885816805687392),(571,106390084249003342296588320),(574,274854729019146898384798203934),(575,140203773485158),(583,114912724066400),(585,132505178579040),(586,8892235975917911220369),(587,132505178546272),(588,139101174177888),(590,132505178087520),(591,941364485729419361),(593,38385719310234436111564804),(598,84),(599,140203772993638),(601,106115557187628),(602,1044961022195704019),(606,132507191599206),(608,128106460668006),(609,51510160858682525777925392121121079300),(610,1531274456747122756),(612,131404995551334),(613,1153027620029702297),(614,12544240887017079742541),(615,132504104607788),(617,1031442525658071142),(620,1098999269854716114),(623,9408979020804519182438),(624,1031441426146426982),(625,1837537374759501869),(627,8449577170191993077862),(630,9003074083389892231270),(631,7969961824275611672678),(632,1139543212245418086),(634,999917878962077846),(636,74356907868122320521814168),(637,14020088513050138386517),(641,9076883580983482564710),(643,7261949420227588158694346490978342),(650,119311441764448),(652,119311441666144),(653,119311441272928),(654,77380144848939819975647328),(655,119311307448416),(656,119311307055200),(657,119310501748832),(658,977398781111894113),(660,1085496717242605670),(661,977397680794959969),(663,8781695138458540515430),(665,8191322758109136601190),(666,124826092304153396034289690),(671,9076897086833958805682),(672,2576158206762293985638467903086633),(673,633901773675301927432419344486),(675,38387564200828335559090201),(678,106390158035981287140532256),(679,1085496715363328102),(680,12987079838376621965344),(681,8191327264457543041126),(682,94019519832167),(683,314470926117855854011290730555),(684,74357719574409954863661158),(687,77379443782596874621624416),(688,12987016787981637361696),(690,9003074085041038983270),(691,14362271847),(693,121510733455456),(694,139103053766752),(695,9335106469518751998149),(696,121510330736736),(697,9445872513898264363104),(698,139103053652064),(699,1139536613296414822),(700,995415378645057633),(701,138553297895521),(702,1135028616763637857),(704,2576175539736601690325920241786921),(706,74357498213472275128451174),(710,846786653761943454492775669791),(713,13221798034),(716,122610245099616),(717,140202699612256),(718,122610244640864),(719,140202699579488),(720,122609976205408),(721,140202699120736),(723,4612172455571360464941),(724,4605438757239141006398939833099897351342276646),(725,1085495068914892844),(726,71939646556238516089069670),(727,1157564759124344929),(730,1022438076189417623),(731,106393699810843989130215456),(733,747653619948109896),(735,122610379333728),(736,122610379268192),(737,9076883580983482826854),(738,122610378874976),(739,122610110439520),(740,122609573568608),(741,141302210764896),(742,121510599204960),(743,9003096604688644874404),(744,121510598811744),(745,121510061940832),(746,132506520494182),(747,128657693253728),(748,9445732885817342951520),(749,14093884496544566927454),(750,9445732885817342558304),(751,12953559098),(752,9445732883617782431840),(753,9445723876418527690848),(761,7708157486397560813708492415868988),(763,115460643593078191449555006),(764,1062975419630534700),(768,56494482003045594499138172182635757572),(772,13134568226422339960868),(774,1042378157802076468892043608100),(775,16980074523),(777,15975132587005468393480),(780,1062977070777794724),(783,72846340857886445178503264),(784,100067437772967),(785,75566866754954021261688934),(786,1031442519617773607),(787,8892235973167320187033),(791,8376927351593282970459234346778646),(794,1080961228892078239),(795,74357498213481072429416550),(796,5679292583396372769270805337014276),(798,9335137998565373460582),(799,7933059333877948137574),(800,77380661420846271743967328),(801,18777536190788711387962550160942465049),(802,4612235516961394171929),(803,93696436957031684169343001),(805,2535568626033715974157838368186404),(806,75566940623002805772632166),(807,1148550411499913318),(808,139101174423716),(809,8560307181928007909478),(822,304567405619033304684401311766),(823,5192893612737263701714228334493792),(824,9076816006643677257830),(826,126035128903320455160176685),(827,65289927305008105422782566),(832,1153054008711536823),(833,140750441783465),(834,1139536613565079654),(835,77380587593334282597826662),(836,72544146386555025029922918),(838,141304224292960),(839,141304358510688),(840,141304224686176),(842,84931540328937024473808938),(846,141303418986592),(848,141304358903904),(862,13208332683067693391913),(870,77379369959587935748825184),(872,130307497607341),(882,5192893614550467954682190646526048),(884,1135039063399366875),(891,2292187135104995111894308496736260),(896,49183545469678380126444314332902924311),(898,9445818439364976451680),(902,77380144848958513820860591),(904,77379443782593027605930080),(906,1572991),(907,9224471039422762508390),(908,9076667379610442473604),(909,1030000267533317364722014912537),(911,1030000267533317363072747470873),(913,126941897095542867908812885),(914,633901773896676366566060236932),(915,562166743172481012388667231381406129405982),(926,10478164998022051921939),(927,309516143387856812470385877033),(929,7969822190145161461892),(936,1153060609002873052),(937,106114550341728),(938,1022571721747150178252203802646),(939,479138676391006790312927500746468809244688),(940,77379443800615123703898208),(941,8154447287659701805158),(942,1062975419631116390),(944,1153027620096778336),(947,3911052049635980042244),(949,77380587633871627314896992),(956,3911052049636785348624),(963,9445732883617581105248),(968,139103926198368),(973,1878069769996509244),(985,9445732879216514170973),(988,5192901046120561239042211402498253),(989,8892199939422767284320),(993,9003096604688644874409),(994,7932928714643804070032),(1000,124834135183648175243829307),(1007,1153061709118611678),(1008,62870636657588969543925896),(1015,1711436585126035516),(1017,7221379653189394876017876119396357),(1018,7971754532725062739510226304835588),(1019,46524764843183085725897970215934820356),(1020,38388006967746293205008432),(1021,9224480056518695903379),(1022,115457101795695841518215215),(1028,1153060608667254972),(1030,11437553315291949621270),(1032,8892199939422968553568),(1033,9003074085041038721126),(1034,465545827186529631992651023750842288627751),(1038,1720444884026638398),(1039,141300197097568),(1046,140754603065566),(1047,106114751733918),(1052,13134545706773861965860),(1055,192),(1064,216056316706820),(1065,218255339962372),(1067,220459195646028),(1069,224852409729028),(1070,164384102629452),(1071,15827612679809471152133),(1072,15532464774630118326277),(1073,3579091736499086352409),(1074,137451571470506),(1075,217706389553168),(1076,3514653),(1077,213858098855952),(1078,3547417),(1081,3252489),(1085,16624242828372074685399044),(1086,3350797),(1088,215507366297616),(1089,973128469445687188618243383332),(1091,126034132481866612198375459),(1092,224853215133712),(1093,128451984121095870547787811),(1094,124825206662251983023669283),(1095,129358678485806842428817443),(1098,25993897577256564964868112),(1099,3350807),(1111,3416349),(1114,3547421),(1116,128452353245149422426816524),(1120,124826092376219787239112746),(1130,3547433),(1131,3219755),(1134,3350827),(1138,2580781),(1139,3547437),(1140,126035018231867610875183154),(1141,3481929),(1143,487303126885849985665942617435662641807364),(1144,3481959),(1145,3481969),(1148,3449143),(1151,3547447),(1152,3383611),(1153,3416379),(1156,3547451),(1159,3350847),(1167,2761031),(1168,11990951153697100054558),(1170,3252549),(1172,2875661),(1174,3252551),(1181,14020097521899197399100),(1182,33854018603831622046941230),(1183,217710416576588),(1184,63473212966840922344452638156892913680),(1185,216061149134924),(1187,3252585),(1192,3318097),(1196,3449173),(1198,4612172455571360464956),(1200,3383639),(1202,84628054252212832490905608),(1203,257522661221276436268543426585),(1204,12617996332616766644249),(1218,3514721),(1223,3416421),(1224,3449189),(1230,3449191),(1236,12550824068),(1239,8191327264458147430550),(1250,192967377928208),(1253,124826092412252981700476978),(1257,11437553315291949621286),(1261,37783101313559911037632537),(1268,314473646385201228491623096361),(1274,12544308438262711230483),(1276,40877493286893091262608111814178545712),(1277,11437553315291882373142),(1281,14093884496544566927422),(1282,2576083919175749546769181778845718),(1294,604184865318429938479321612420),(1304,125906632245421),(1309,14093884498192760496190),(1315,153),(1316,24),(1317,90673421238057828771725329),(1319,108203030288100962167349295),(1320,9445872510601608790204),(1321,11342749842),(1325,3911115109376611991556),(1327,3416405),(1329,3481957),(1330,703177749784870123635600523280),(1332,1026915284316102803),(1333,3383607),(1336,3383655),(1338,287235338559208272290812108841),(1339,1153027620096835753),(1340,14093884494345543311407),(1341,3416445),(1347,3514709),(1348,1085495068914892973),(1349,12987070831177568550944),(1350,487303957775044286251988678992109318160400),(1353,118209849516164),(1358,886400735498763035597200613417),(1359,108203177889075699699343401),(1360,3137879),(1362,9076798002144061595798),(1363,15369281682),(1366,100065961246871),(1367,1466500),(1372,3383679),(1375,61147063951932887628704169165414842398),(1376,3121521),(1377,92366024007753),(1378,2535603292888472296343975930331168),(1383,3911115109377417396240),(1385,106390084249003342833516576),(1387,2548009),(1388,8560320682280992833709),(1389,2576168112700238546999185020272672),(1392,77380144857964063808299177),(1393,1253460),(1395,77380144848956864553558161),(1401,11342749740),(1402,869289847181066376),(1405,15369281689),(1407,1153060609002741948),(1410,314471832996706020120185929764),(1411,34155881083312061513310249),(1413,2535603292888877971567018068181004),(1416,1044941228033253512),(1427,14020097521898190503981),(1429,446467747433240150984278497232619707695112),(1430,792301272401087145672706490400),(1432,9445881522748867313884),(1442,314474553190480612527532630071),(1443,14020097521899197530172),(1444,16980598988),(1445,9445872513900546326716),(1446,2007164),(1447,9224218816401005355167),(1448,15237582615369187237914),(1453,732891937394538162075562434568),(1458,8707908163813708046537),(1462,3121493),(1464,94905362591999278646181930),(1466,7221379653189726930926950045884493),(1470,131403519107230),(1471,132504104607902),(1473,132503030800542),(1474,3121463),(1478,9408979020804519690448),(1484,1098984424501346468),(1485,1031430430090625177),(1486,1153027618821578897),(1489,1126003273486491802),(1490,1139543212447015105),(1491,51513588684945883987831368965108867097),(1493,732891636823294734149783724068),(1497,93695551328666912121307177),(1501,9445872510601608519853),(1502,73753035317191153861034117),(1503,3514649),(1504,128655344099495),(1505,93696104717478324525719593),(1508,77380144848956864553558185),(1511,84627943648310134728556569),(1512,1531332181376041045),(1513,84628386424220446141784089),(1514,267425577441670136964386725924),(1517,881516070503235678486194061348),(1518,1531279405153427529),(1519,12544308442111270363204),(1521,13134568225872584286281),(1522,287236245069096510587331256361),(1524,16980598910),(1526,968375087236694163),(1529,101167351758934),(1531,1031430430157848745),(1533,573076383388147243197018627334410191708168),(1535,27203635112165480195047428),(1539,14020088513050473963580),(1540,10330613570577136689177),(1541,232759024658453856363122933785),(1542,106389641527147772021833753),(1545,93694961032856553415655449),(1546,2535588436701712380475322606780464),(1548,562998337637859387),(1549,309521886043754414385807376444),(1551,16624427273292065200537604),(1552,1531291499445813333),(1556,309517654655852345188011106340),(1558,38387305919409498815537198),(1562,14020097521899197440060),(1563,1711436585662947387),(1564,13423091849),(1565,9445872512250876231885),(1567,84628054391824972708519944),(1570,16040427691),(1572,111225344855152483302449200),(1574,15237393441090730926099),(1579,12544308438262644121625),(1581,14093884498194169839678),(1582,995415926790119602),(1583,9335178527112722612397),(1585,38387305910397901178519568),(1587,1085495068914647213),(1592,37783433282890696774795324),(1594,8154384221869138354346),(1596,968375087236792479),(1597,1058449279075893418),(1600,46525028593736398275396635206265077785),(1602,812119194395164532798566768648),(1604,1112518865702125732),(1609,13208364209366676987945),(1610,108203546837467422882455593),(1614,34155733455309678097801241),(1615,93998336303003415255498774),(1616,12544200349672429658117),(1617,314463368523486144181328592904),(1618,314470925933374892578030592041),(1619,16624242828369326241873924),(1622,137451504246938),(1624,767561209928672056132652630020),(1625,9445872510600199241901),(1630,15348087416881559027720),(1632,972895723387936791),(1634,591770401612141241859758727209),(1639,1139539913710731452),(1641,12544308441011288948761),(1643,12654862782119964491784),(1644,117658348617879),(1647,881448370804924729788666847273),(1650,73753035317191154599526564),(1651,30528955996465790573682713),(1653,33853834064321745101848592),(1657,147891428212812),(1658,973123633853098195695608438866),(1662,141304223744096),(1663,12987016787981905887249),(1665,8191345279406278180960),(1666,1098984424568447140),(1668,107598678076773038303813667),(1669,1765480877145907216),(1671,10330573028833634754577),(1675,945860546884928576610397478974),(1677,135252883726502),(1678,732891939054749633958316810245),(1680,6287839149721668752245907385352196),(1681,732891937394538163725098360867),(1688,14020088513050473832525),(1689,532372554500314458727791304864),(1690,115457101795695841719967806),(1692,8892402624498562048102),(1694,126034354072504369630486533),(1695,1031430429889413293),(1697,3726688208735562776580),(1701,84628054252200738265702408),(1702,208915598581819),(1705,14462751817976563679278),(1707,12986944727638819987479),(1710,115154464377298079441371204),(1711,1715922041469313092),(1713,4685896365526550503462),(1714,9224480056518695936147),(1715,38387564200828335626313769),(1719,10478164998022051913753),(1720,106390084321065884673318929),(1721,37783101264013718066782233),(1724,37783433354953238614933529),(1726,2535603292889062637183731960750121),(1730,7221379650771432515789579843346473),(1731,12581075805825126285320),(1732,2352977417163207235220784388685832),(1733,107599010100150317097525289),(1734,9445818439364708245664),(1736,562998337637744699),(1737,37783433323428041223381052),(1738,14093884496544365551703),(1739,37783433377474536360345636),(1741,2892057),(1742,2535603292889062664220725840674864),(1743,2576175539736601717350269737992240),(1745,9261373532570816012486),(1748,12282388612),(1751,84628054252205136379322373),(1752,1153027619291398205),(1756,12544308442111605907481),(1758,38387305919409498479984711),(1759,1107988325019869334),(1760,1098981125765046441),(1762,215510050996295),(1763,7261360160768445546277880891457540),(1765,42540184510210216843025164645447368877),(1770,139104127590618),(1773,10330613578273718198297),(1774,1139536612759584937),(1778,2810197),(1779,292188911588520834529724375110),(1780,2393542227604802178607948161531912),(1781,16577388646),(1782,111225344864159682825420845),(1787,100067035119783),(1788,13023973340269211557975),(1789,6937351636593147726148268479406105),(1791,4686026979260921790480),(1795,1139511872741286057),(1798,1026942225304035460),(1799,100066162573463),(1800,74356907868128918665347224),(1801,1098984424232820900),(1802,107601666485343975495213154),(1803,11611185298),(1805,9002984002601856041053),(1806,38386973832960382815485977),(1807,12987070831177568550937),(1808,111225861386506744732852297),(1811,38387564236874176417480720),(1818,73753035317168062841823365),(1824,106390084249006641368006681),(1827,14093884494344469831742),(1828,106690950460167170545598472),(1834,10330901809199625478152),(1842,8892375584755768672420),(1844,596743925312056704696082268300),(1848,108203214755541699262816303),(1852,15385147566806989996117),(1853,94905178124557991190831130),(1854,84628386370167903757795353),(1856,139104396091610),(1859,309521886338924840862033084448),(1862,1026937276964839561),(1868,3800421132487614603289),(1869,9408979022454189686972),(1870,9076626847213527654544),(1871,38388006967746293205270566),(1874,13208440776058035019814),(1875,107598678099293235598630948),(1876,970660447901533819813868453904),(1877,13134644792563942072356),(1880,14093884491596093153335),(1888,4612235505966143651900),(1893,13614260143429065211996),(1894,8560194582591138570249),(1902,37783433354948290946965564),(1903,14093884498194169970782),(1904,116561924391109),(1907,999917328065290387),(1908,4523291815260892357877393992957984),(1910,1878069771338743868),(1912,4685981958111478079561),(1916,1237124),(1919,12618144956902162473030),(1920,7932928714643804110992),(1921,13245334264205453803579),(1923,1107988325019869350),(1925,70125113998062017867710609),(1936,124826276857169123925016614),(1937,20273079937896535517608669670483050521),(1940,132507057823962),(1942,1067482316921069746),(1945,693275741697817789794676293649),(1948,309521885785355860172880551948),(1949,12544348973408136634436),(1951,132507057733676),(1953,9445818464106941358256),(1954,141295700803680),(1955,9445872513900344877244),(1956,93696104703966974746763283),(1957,138554573095021),(1959,1085493417231065254),(1960,1607835650412421188),(1961,9445872513900546457788),(1964,93695551328666912121233430),(1966,968375087236792486),(1972,1153060606855192764),(1977,1031444723809083557),(1978,519972560685230349693739383560400038772752),(1984,109957136162841),(1989,881448370989410184924271812644),(1990,128657827537100),(1995,8634071634176523067570),(1996,101167350997015),(2000,77380587593335931865243849),(2005,633898146455031147735266369681),(2014,2576175539735826855007336274624572),(2020,73753035317191154129772708),(2021,1351826),(2023,9445872513899338145965),(2026,213),(2033,14647169680630219948036),(2042,15302557813),(2047,9335097462319832662180),(2053,3137877),(2054,9224444023324234522794),(2057,116554742833239),(2059,125732122559045669837373448),(2062,109958210052137),(2064,105565331456057),(2069,7748648029807043521338126113316911),(2070,93696436957031684236566569),(2077,2576106208746360424797226668498987),(2082,132506788896870),(2084,128108473950310),(2087,106389641527145573804253216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2459797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x340c23680c30ac9 0x32c22583ef091e 0x5a42918047104a 0x4c2fd800f13fa) (w 0x193c5208669144e 0xec420b847f095e 0x6d432a845d0356 0x672023c16302be)) (q (w 0x1194236843f0202 0x80414083f30896 0x11c516879f0a3e 0x29043348a270026) (w 0xec4327841708fe 0x6ac0e8845d02be 0x289a009c655036a 0x106a023c669047a))) (q (q (w 0x140c237845b081a 0x8f4794856507ee 0x6ac3cf80471482 0x6fa065c655036a) (w 0xe0c28184970ee2 0x149a066c3b1088e 0x11cc2f185a1148e 0x17ec061856508ce)) (q (w 0x124c3a78b7f0c3e 0x30c0ea41018d3a 0x3ca4066844b0202 0x289432a8a410d3a) (w 0x3361d885fb0002 0x2a9c32280b113f9 0x1e842b2861b0d4a 0xfbc3428a430f82)))) (q (q (q (w 0x206a080c3b1148a 0x2ae463184eb05fe 0x2764030805912c2 0xd942b482211616) (w 0x1e543e084a70f56 0x283420d8401025b 0x375436886971486 0x291432a81ab0d4a)) (q (w 0x1e546c4415f8d16 0x58e28280c9094e 0x58c521868d0555 0x451280b113fa) (w 0xf540d585fb0b76 0x19540fb87a10aca 0x13747de4163944e 0x1aec5a28569025a))) (q (q (w 0xda45218a210f2a 0x28340b1835106ee 0x57c2b2875d07aa 0x29140008a250f42) (w 0x404225868b094e 0x6ac2fd85bb144e 0x28b406686690caa 0x6d40d881ab0196)) (q (w 0x7840ee81d703be 0x202a065c013148a 0x1a141bb80cd8af2 0x45128669144e) (w 0x2840658013148a 0x37540da80570bf6 0xd5c2bc41019486 0x40452088410ea2))))) (q (q (q (q (w 0x6d452180a100ae 0x29140008a250caa 0x28606585fb0026 0x276422d80230bbd) (w 0xd4420a87ed146a 0xec40008a250caa 0x8e2ad87950f82 0x160c4d78aad0689)) (q (w 0x14ac0f88ab91dbe 0x1fec05887e513fa 0x204c62285930972 0x2a243d08a0d0aca) (w 0x189428684170a06 0x28d42dd845b09a6 0x1eac32a81ab05f6 0x1f043f383b10bf6))) (q (q (w 0x28b405080230ab6 0x77c0098a450196 0x204a011cf29036a 0x1e8405885650b26) (w 0x3ca4011823b13fa 0x32c51680a10caa 0x8e0da8013148a 0x129c8098959098d)) (q (w 0x290433485bb0e46 0x2843ca855b0046 0x29140da81ab145a 0x3f5406585fb0026) (w 0x11e0238a408047 0x2894346856d07c9 0x28652180570002 0x27f40648cd712d1)))) (q (q (q (w 0x2842c59013148e 0x19a42dd8047145a 0x77c0da81ab1482 0x8c0098a4503c2) (w 0x19545218ba50bf6 0x4c5228001144a 0x158c776889a808f 0x13845138c0906ca)) (q (w 0xf544fe8d79145a 0x204c30d8b9b0d4a 0xec41b482eb154e 0x942050ca0d0f42) (w 0x279448088e7013a 0xe543f780cb93b2 0x4ac444410186b6 0x19ac0ad880d1cf6))) (q (q (w 0x27cc4f888ff1212 0x24fc49e89471032 0x40427186b10d8a 0xb543e087ab0ac6) (w 0x28340508a21072a 0x77c32a81b11512 0x28940f081dd03ae 0x6d41d885fb0002)) (q (w 0x11c3e080230a5a 0x2863908013148a 0x1fc2095c0c91491 0x1e5435287390f66) (w 0x14543a98a2d037e 0x166420b84f7097a 0x28d422d84d3096e 0x11141d880bd0256)))))) (q (q (q (q (q (w 0x272095c7a10d3a 0x14844fe412d872a 0x104c44481bf1a1e 0x251c410866b025e) (w 0x138c362893f127a 0xec42fd86550d4a 0x4be27f87a10f82 0x6c4097812d04a1)) (q (w 0x1eac0ee81d703be 0x1c84011852d088a 0xd0c5b8821d0142 0x19545448a0d06b6) (w 0xb541ca81b50762 0x4c52280470f82 0x6fc2b584d8825f 0x251c25d866b0826))) (q (q (w 0x1b14409893f154e 0x4bc09682510d4a 0x240c4f68b71043a 0x4ac40688f711f2) (w 0x2a243d08a0d06b6 0x19540d5889911be 0x28940ee81d703be 0x6d41d885fb0002)) (q (w 0x1f04011852d088a 0xb540508721008e 0x4be0098a45072a 0x4512835b0255) (w 0x16ac535880d0f82 0x77c32a81ab025e 0x11c01181b50762 0x4ae0098a450142)))) (q (q (q (w 0x159442d83d5002d 0x4b412886a509c6 0x28341ad8343013e 0x239c4068a890f42) (w 0x27644f28a6b1202 0x6b416a83950256 0x7740eb81df0caa 0x14b40da83b103c2)) (q (w 0x291402387c10046 0x3dcc40940178026 0x2dfa095c7a106d2 0x187c3a784730b3a) (w 0x1443f0412d8d3a 0x178c23985210b3a 0x12f439d87390ea6 0x188c206841b00d6))) (q (q (w 0x1f8c34e84451352 0x9430d412f8ad6 0x1e7c100812f07f6 0xda47b9412f8762) (w 0x3242828d8882b7 0x27f420985bb094e 0x186c1ea8b9b19ca 0xec42fd80c302b6)) (q (w 0x4ac0978a2d0f2a 0x45128655046e 0x5c2d58a21148a 0x19540d581d10142) (w 0xec400981e103be 0x5e0238023036a 0x191469f833513f9 0x13841fa8a2d155e))))) (q (q (q (q (w 0x1d740d286a50c36 0x289432a8a0d0f42 0x29143e083b10002 0x4040958a208143) (w 0x28b40008a250ad2 0x8dc35d86ed16ca 0x19a42dd8a270142 0x11c3f380171482)) (q (w 0xec401184450892 0x19540da81ab0bf6 0x4c52281dd03ae 0x20143b88502802f) (w 0x18fc13b85b48047 0xd1a023c7890a2e 0x102c3c1841b188a 0x1cec1e540a18ca6))) (q (q (w 0x27f40cc841b066a 0x3bfc4b48b4d0802 0xda42c584150af6 0x30e25f8001144a) (w 0x3242828d8718ad 0xf3419a89fd0257 0x28d406184970c3e 0x152c51e87970142)) (q (w 0xb8c0008a2506d2 0x15c463d844a8143 0x8543fb85090ad6 0x239c128824d00ba) (w 0x1b043f889e510da 0x290c51a87930f82 0x2dc57f827713fa 0x6c40d580a1145a)))) (q (q (q (w 0x75c0ef8655036a 0x199452081e103ba 0x5c51e8667144e 0x28941b4854b046e) (w 0xb8c0098a450002 0x21b428487f68143 0x279402e89fd146a 0x1fc479c80b704ee)) (q (w 0x15ec3c987c10d82 0x6c434e88411486 0x7840ee81df036a 0x199c51386651482) (w 0x28942a58017147a 0x2de0098a450002 0x1e4c3e086c10fe1 0x93410a83468187))) (q (q (w 0x2d343ec81990d4a 0x239c53d80c31486 0x2dc050896b12c6 0x5c51e81dd03ae) (w 0x451283690a96 0x2861718013148a 0x2de0cc8c5d1d01 0xd945218b4d1082)) (q (w 0x28941b482e30142 0x29040098a450002 0x28600b8a3d0cca 0x4be5b888e50499) (w 0x404c4e585fd0c19 0x2f42998a35094e 0x237c4718a6b101a 0x28b43e682d50f56))))))) (q (q (q (q (q (q (w 0x240c4f5882082b7 0x18404e893d0112 0x8740ad8a4b04a2 0x15b429c8537025e) (w 0x6c43528e810a5a 0x7740eb81df036a 0x152c3338a270f56 0xd643e6839505aa)) (q (w 0x2bfc7fa80a11442 0x451283771082 0x19945208013148a 0x2082097c017147a) (w 0x162c77f815b9542 0x8cc51a84010de2 0x2d243298411082e 0x4bc40287830ef6))) (q (q (w 0x21041bb8aff145a 0x19540da81ab0f3a 0x29040008a250f56 0x28f43338a270cca) (w 0x28843e68395002e 0x4be0098a450142 0x290c36080cb0185 0x28841ca8359025e)) (q (w 0x29140ee81d70142 0x152c00b8a3d0026 0x1bc4205841a8143 0x2ae451d8819146a) (w 0x289434e87e913b2 0x2052061c7c10002 0x162c2848d950de2 0x2d3452840cb8f56)))) (q (q (q (w 0x1424743412f9486 0x57e3e081570b16 0x28941078a2d040a 0xd943e087930002) (w 0x7b444d80fc82c7 0x1b94287855b02ae 0x28d43298047145a 0x28f40008a2502c6)) (q (w 0x125c366416386ca 0x4bc0b18a48833b 0x6742b18100825f 0x2884360816313fa) (w 0x4bc1bb83691486 0x28f45228001144a 0x279417f86128203 0x158c0ab8b270186))) (q (q (w 0x1b043c987ab06ca 0x21045218a4713fa 0x4040008a250d3a 0x7843328a410142) (w 0x199c51381d703ba 0x4c5228017147a 0x6ac0da865503be 0x240455c81808143)) (q (w 0x1eac61b835d13b2 0x2840da8a21072a 0x210452187930d3a 0x5c51e86651482) (w 0x4c5228001144a 0x290c2b1869c8203 0x7c004412f9082 0x60670b826302c7))))) (q (q (q (q (w 0xcd451a80cb13f9 0x20420589611572 0x1fa4061841b13b2 0x1eac0d586a50e6e) (w 0x210452187c10d3a 0x602061c001144a 0x7fc29941d786d6 0x12e43c18cad155a)) (q (w 0x392401841ed8ca6 0x7b451a85090192 0xbec19a89fd02ae 0xf245228001144a) (w 0xb040f080c303ae 0x404097836b0f26 0x199c51380a1141a 0x290c0d581b50caa))) (q (q (w 0x4512869d1082 0x5c51e86651482 0x30e0ef8013148a 0x27f40f6823b1469) (w 0x4be52282fb0162 0x1cdc3ba8771082d 0x4bc70b81d71732 0xb041e380d1145a)) (q (w 0x28944208a430d3a 0x4040618a450002 0x289c32a81b50356 0x4c0508a0d0cce) (w 0x5c51e86651482 0x37ec3b280ca8187 0x29ac4b08ab909ca 0x142406480fb1132)))) (q (q (q (w 0x7b40a38a350b16 0x1eac0d582fb079e 0x132c4fe83750582 0x28345228001144a) (w 0x15a40958a348197 0x2cc51680d18dca 0x1d3c36e8a430f26 0xb0451e80cb092e)) (q (w 0x451284cb13fa 0x342065ca0d148a 0x34651e8793097e 0x344516856b048d) (w 0x1b7436f8a430896 0xb0424b861f0e9e 0x1ce421c40d18a9e 0x106c0c080270032))) (q (q (w 0x2eea07dc0090816 0x28d411d8a43169a 0x2405c8a2d01f6 0x132c4fe80cb01a2) (w 0x28941ba82c10356 0x32e5068a450002 0x3f5431c85051459 0x304c47e8bbf0016)) (q (w 0x12f400f8e6881a3 0x34451a840b0836 0xdd416080b513fa 0x327a068ca2105aa) (w 0x129c0648c130a0a 0x2894068800881f7 0x291451083950002 0x6b40d881ab1c2e)))))) (q (q (q (q (q (w 0x28406180cb141a 0x19945208667144e 0x77c0f08017147a 0x34600981b50caa) (w 0x100407d80b31459 0x187c1e741018f56 0x1bc4410858b092e 0x23e44f681010836)) (q (w 0xdd416087ab1826 0xe5416a8001144a 0x4065228a210f9a 0x226427e8ab90bed) (w 0x51c65180fd017a 0xf3c3e683950f56 0x28b437286f10a1e 0x102c25c80470836))) (q (q (w 0x40451a845b0ca6 0x288406880b113fa 0x6d40d583750196 0x289c0f081df0caa) (w 0x28450682c10cce 0x4c5228001144a 0x5c51e86651482 0xdac51040138186)) (q (w 0x208200bc3950796 0x141407c4047872a 0xb2c3a440a18192 0x1d442b785428187) (w 0x1782065c4f10f32 0x148c30f819d0a6e 0xdac1e740d1892e 0x1a2420b41018582)))) (q (q (q (w 0x49409b412b883a 0x163c1ce8d57049e 0x7e2092cab914d6 0x2a342f680891b7a) (w 0x121c23d858b0b1e 0x4be32f86f90902 0x18a44a1858d1b89 0x1d8c3b287c91bfe)) (q (w 0x3c8440e88170366 0x29c455c8373025e 0x1204243847b12c2 0x157a097c65f0df2) (w 0xd940724137892e 0x11542988cf281cb 0x16e42de8079001a 0x261407e8121023e))) (q (q (w 0x360ab8bbf10d2 0x283203cc08f1419 0x1ef41c5408f8db2 0x67662f8a0c8303) (w 0x2ef20d8c89709c5 0x28320d9c1a70866 0x1e8430e81a5834a 0x1ee20efc6a50d76)) (q (w 0x67c7e441e18dae 0x10ac30f41ed8f42 0xa646f641f1892e 0x7fe1bd8a0c83f3) (w 0x274c40c81ab0ce1 0x79a100ca6b1572 0xde442082c11b96 0xa6450641e78dce))))) (q (q (q (q (w 0x91e03682ac840b 0x1caa13bc3f10e49 0x81635286e3040a 0xa0624b86790e9d) (w 0xcd4155c7bb1419 0x1f2469a42ad82e2 0x96612c8a0c8583 0x3a92116c22d1419)) (q (w 0x15c7e742ff9e06 0x177423184a086c7 0xde66af87f086d7 0xa2c42980ad10cd) (w 0x2d6c0c78f59052e 0xec1be870104ce 0x1da466f40ad836a 0xa2e52f898f098e))) (q (q (w 0x5ba14bca5f1e75 0xdee7838dbf06d2 0x28321bac3751419 0x1b8c50641a38346) (w 0x98e1318a0c876f 0x283212dc25b1419 0x984506425f84be 0x8c611b823084c3)) (q (w 0x2832167c237059d 0x8dc37542b98572 0xf1e11b86ee877f 0x1bb21f9c6d31419) (w 0x8bc50643f7846e 0x1ae11b806a845f 0x2832157c2af1419 0x2c4450643fb95ea)))) (q (q (q (w 0x115611b8c44887f 0x2832250cc751419 0xafc50644a99966 0x12ee6998a0c857f) (w 0x2832265cd3f1419 0x319c50644d395b2 0x13766e08a0c89b3 0x2832270cd8d1419)) (q (w 0x384c50644e59c0e 0x13c65188a0c89d7 0x902281ce171419 0x9545064241846e) (w 0x5ee0bd8a0c84ab 0x29a2041c0831419 0x8dc08d4509846e 0x6f60de8a0c8237))) (q (q (w 0x2832290c5771419 0xd5450645458baa 0x6a611b81a886ab 0x18d22a7c6831419) (w 0xdbc506455f846e 0x15965dd8a0c86df 0x70a03dc07b1419 0xaec50641c3846e)) (q (w 0xb4e11b82d28577 0xeca0aac23702a9 0x75c5064237846e 0x5e00b8a0c83af) (w 0x2832080c1011419 0xd8c50641e783ce 0xc861908b2c86c7 0x328a0e9c1d30589)))))))) (q (q (q (q (q (q (q (w 0x1912162c3250192 0x1f541aa43b38d66 0x1fc42528e1a86ab 0xb543e3835d11d2) (w 0x1e4c2f386b31c2a 0x182a2b7ca7b131e 0x366c6ed45778f26 0x39f22c6c1570062)) (q (w 0x2f6a2c9cc0d1b36 0xf9c1c7459d87ce 0x3b60768c56871f 0x19a2d8c32519cd) (w 0x261412945b3864a 0x2afc37a847d138e 0x18722dac50f04f6 0x38322eac1a5076e))) (q (q (w 0x173a2efc4d7004e 0x86444345ed8cf6 0xb7c69e88f11b8e 0xe5416a88f711f6) (w 0x1e5c0da8325205a 0x6443e6865b0bce 0x17c66f2896885bf 0x57a107c365041d)) (q (w 0xd940d0415f86ca 0x135626a861a8343 0x96a271c88909c5 0x124c04b45f7845a) (w 0x4ce0998596812f 0x149a042c0850919 0x12362f184730b32 0x11cc5bf85a10a4d)))) (q (q (q (w 0x6dc44545fd8bc6 0x28940f38b48836f 0x1e7440283050faa 0x2b20f3c43b03fe) (w 0x2b601d832512ca 0x2a9a182c333083d 0x15c32887170152 0x1d4c08040a98762)) (q (w 0xafc1e7441f8d3a 0x182e3348c488877 0x183635d836513b5 0x1e740f3c56503cd) (w 0xce624083388acb 0x182e14c86bb0c15 0x672309c5d30e99 0x4d4043419d80ae))) (q (q (w 0x8e42c78726810f 0x8e624a8074826b 0x6a63ce81a903cd 0x138a0f3c6411489) (w 0x1fc410b810d0212 0x24144ef83410686 0x2dfc40844958f8e 0x10f413b8e8c89c7)) (q (w 0x100c3174277886a 0xcfc3b888288c4b 0x1b2c3e986910b82 0x18b63ce833e8c53) (w 0x1f4c414462f8d96 0x8c231ac6910e16 0x18d43b8880506e2 0x168c3e9827d00f6))))) (q (q (q (q (w 0x1c2c36586290e96 0x177c21b407b8d22 0x1a8c1d785f508ae 0x18bc2df807b09be) (w 0x9f45c180750126 0x168c3148b8d0e96 0x1b2c38582030d22 0x3c512407b8fa6)) (q (w 0x80e516809393fa 0x1c2c348807b1059 0x9f63c8847280f7 0x28b41b880b30229) (w 0x27f4225800f018e 0x17440b48c3b1d36 0x1c4c3bf877100f6 0x1a44415882d144a))) (q (q (w 0x1ec13e806f0fa6 0x1ec13e406f8d22 0x152422540c78d22 0x31c2e881391876) (w 0x1dfc389806f00ea 0x1f4c348882b105a 0x1ce4598406f80f6 0x1f4c415882d0ee2)) (q (w 0x1a4403785cd00eb 0x1bc2df862c80df 0x1be037859b1d02 0x166c2b680750bb1) (w 0x1be03786911d02 0x166c2b687df067d 0x1d603787d30d22 0x1d603a807b0895)))) (q (q (q (w 0x1bc03a85750c59 0x3a0203ac38700df 0x1bc1f280750ada 0xb12037c6910fa6) (w 0x85c3bc40758076 0x181a03dc3411cf6 0x8ca063c5e90d5e 0x456740844b06ee)) (q (w 0x4e63a985d30e19 0x8ce36587d50711 0x4ea08ac691022a 0x4ee18a83170392) (w 0x1bc52281150e29 0x1bc38a8a44822b 0x9f62cc875880df 0x1d3c3a584570979))) (q (q (w 0xcfe25e8746858b 0x1f5c2b683e500dd 0x3d12037c691022a 0x456390869d0e2a) (w 0xd0c113810d10b9 0xda41e642278682 0xcbc3e24387866a 0x1e243e68200865f)) (q (w 0x2f0412c42018efe 0x6400f83fb0572 0x4fa21bc1a306ee 0x34422544df86d2) (w 0xe0c1d887a103aa 0x3eaa068c69d092e 0x10f42f1804d0eb6 0x1a74205851901b2)))))) (q (q (q (q (q (w 0x30a06cc49703e2 0xf5479d40c38936 0x28f20f8c7a10c36 0x135221eca270cce) (w 0xd6c51044d58f3e 0x17366fb86a28a93 0x16322e8c3691e59 0x2bfa2c6c563064a)) (q (w 0x2b9a2efc84106ee 0xca409f449b8936 0x1fc45c2902c8beb 0x14642cc85e08c53) (w 0x4460888d0a8c5b 0x2e6a317c3b10e2d 0x6c4067463595f6 0x43404f810904a2))) (q (q (w 0x39ec19281e503d6 0x239c4e9830b013a 0x1eac00988ff1212 0x27e16a83950f82) (w 0x33e52188410351 0x2d3442080b702a1 0x2de1b482e31486 0x25fc07e8ecd0551)) (q (w 0x9d473c83d51136 0xaa2084c1570a1e 0x21b44c08d0f0eae 0x17fc79d895f12b2) (w 0x6a634e86e482a3 0xf4c39d86210835 0xf2a0d8c33502da 0x102c2c241e5856e)))) (q (q (q (w 0x27e40e98ea683d7 0xe00189df1322 0x1d120e9c87b03e5 0x77412640998132) (w 0x86416d8d09111a 0x9620eec1910bd6 0xff216dc3750572 0xbbe16a809d05de)) (q (w 0x2912185c69d0e09 0x1a8452243fd8b3e 0xdfe1bf83028b0b 0x20122cfc1570241) (w 0x1a943608a43169a 0x1a343eb83e48bd7 0x346c0b783168bff 0x10320b7c32905c2))) (q (q (w 0x166c52246238c46 0x18e6367900c8b37 0x28920f6c67d03d9 0x1ef404641318262) (w 0x18ee365863c811b 0x56212ec36904b9 0x15b42ff41598cf2 0x18e63ea86388bff)) (q (w 0x3282002c7750009 0x1e541c0463d8a22 0x18fe33d87c28703 0x76a1c1c39f0705) (w 0xec40d941db86d2 0xdee194837a8367 0xb6a2eac7990ba9 0x1e642a142db95e6))))) (q (q (q (q (w 0x93e1ce824e8a87 0x94a0bdc7a102f5 0x1e641ab42538a1e 0xdf6192837c86af) (w 0x3a227cc78109f1 0x1ebc54e40e98f4e 0x5e619881788c83 0x4da0d7c7a7035d)) (q (w 0x19940fc41378a46 0x4ee6f5813a83f3 0xdfa02dc05b0351 0x15742cf41a985aa) (w 0xdfe2828edc8663 0x19d2032c79300c9 0xcdc06b459f8f2a 0xb4e3ba82d281af))) (q (q (w 0x3ea1d9c7c10765 0x1e9c2a040fb8f62 0x160632f85808a83 0x3392312c7ad0c49) (w 0x1e5c5ba46498f42 0xa4e3d382928c9f 0xb2213ac79504e9 0x1e542f942c98f2a)) (q (w 0x19763cb87f28be7 0x40aa0fec79303f9 0x198438046678736 0x5f63d5817c8cd7) (w 0x272020c7cf0081 0x1e5c145409d86b2 0x10a63c984288517 0x2fa097c7a7025d)))) (q (q (q (w 0xdb403740bf8f2e 0x4963d5812486db 0xb32338c76911dd 0x195c2b742cd864a) (w 0xd6e1ad84948adf 0xa03dc35900f5 0x1e5419d40038f26 0x2b628880ac8677)) (q (w 0x291224ac5171549 0x1ed452245178f6e 0x19d63ed8a448ce7 0x2912341c7dd1489) (w 0x20dc522445d88ba 0x1a2e4198a448d13 0x2912348c83b1489 0x1c4c52243ed87da))) (q (q (w 0x12be2578a448d3f 0x29122d2c5a51489 0x1a3c522447f88fe 0x168e2d18a448d1f) (w 0x2912350c82d1489 0x209c52246a39052 0x1abe4188a448d4f 0xeaa35cc80f0e39)) (q (w 0x203c2d743ab901e 0xace1ca82b28b5f 0x1032361c32d0541 0x11fc353841d07fa) (w 0x352c5e746c7876a 0x30fa366c5110076 0x21c50146d18a16 0x2ae44798a4f0bb6))))))) (q (q (q (q (q (q (w 0x1be44ec89e114e2 0x1b4e1178346810f 0x1b662c180bd0a65 0x19cc1fe8495135d) (w 0x2f2224ac4b10a2a 0x16c44fe44b1a08a 0x33c5008a1b148e 0x3da45138a3d0962)) (q (w 0x150c03787e70db6 0x112c4208a2d06ee 0x2f52067c8410466 0xddc2b281910bd6) (w 0x15740378841147a 0x21042a1806f145a 0x33e51380cf0fae 0x8ce1bb82c714ed))) (q (q (w 0x33c2a1c8411402 0xd5c2378098819f 0x15c06586d5073e 0x21446a9409980de) (w 0x914153828f043a 0xe544808ab902ca 0x33e2ef80ce8197 0x11aa153c84115fd)) (q (w 0x72a1abc7750f06 0x12f41ab86530ca2 0x1b6c3a2801b0962 0x14a4205844b0922) (w 0xd5e06788410856 0x13240b385250869 0x12c43a787450c42 0x1a1c22586db07e2)))) (q (q (q (w 0xfc6215806f1082 0x1d1c1418231099d 0x11bc365863b06da 0x21041f884910896) (w 0x1b2c01142318856 0x1b6c1c440238faa 0xe540ad42839082 0x286c3d4858b1dfe)) (q (w 0x5bc5168a351442 0x1f64208840102b7 0xa0c3c1877b0f7e 0x124436d87450de2) (w 0xd5c11880230896 0x2104215806f0012 0x56a118c2a7019e 0x210403784010816))) (q (q (w 0x1f6437882a7019e 0x1d141de82830f7e 0x8c22584910db6 0x8e067842b1082) (w 0xb0c1b68237099d 0x3e8422586cb0c76 0x8c264845f0776 0xa9c067842b1082)) (q (w 0x1b2c7a985c28047 0x1dc4208415b8faa 0x1dec20842378eea 0x72c11b88050f06) (w 0x119c21c804d02ce 0x126c40484b1097a 0x112c24886db1f42 0x8c4003802302b6))))) (q (q (q (q (w 0x8e067842b1082 0x10e40818091079d 0x1492026c00707fe 0x1340d880e309fa) (w 0x14dc29c844500de 0x9dc40384bd0e76 0x10ac402841b0e72 0x33c420826d054e)) (q (w 0x1942026c0230fae 0x149477380090036 0x14dc037804d02ce 0x106c39c8277100e) (w 0x9b4153842b100a 0x8c3eb80cf1082 0x3741ff82388037 0x149429980e3000e))) (q (q (w 0x9dc00d82690c4e 0x106c25e873b0e72 0x33c136842b00de 0x14e44028445054e) (w 0x21043eb88070a6e 0x210453b40078046 0xcd40bb401b858e 0x1cc0f283cf009b)) (q (w 0x1bc0e5862100e2 0x21040b740919082 0x1e74003801b0122 0x106c1998090800f) (w 0xcd429282770e72 0x33c136842b00de 0x20146f5845b054e 0x21043eb80070ee2)))) (q (q (q (w 0x1d041e5401b8046 0xf4c16381b08123 0x24413b852502da 0x37ac402801b03ca) (w 0x1bc003877108b6 0x33c420826d0856 0x1e01187d7054e 0x6e2c590131bcd)) (q (w 0xbe428480250175 0x28d43d4801a804b 0x1bc51683e50a96 0x210413682a71fea) (w 0x102c20080230fae 0x1e1bb80cf000e 0x1a8a00dc2b7067d 0x1c22e8be907da))) (q (q (w 0x152452140079082 0x1a0c33a844a8047 0x280405f89fc8123 0x174a067ca3d144e) (w 0x1c3a683cf0afa 0xed431185c281bb 0x174c1e882ed0896 0x1e8c06e857d092e)) (q (w 0x3763a680070afe 0xdd41e7804d0795 0x1cc24f823d078e 0x1c2b581cb00e2) (w 0x374224874d0e8e 0x28d470e89fc809b 0x1c2bd40e39442 0x193408d404d809a)))))) (q (q (q (q (q (w 0xf441ba82f105da 0x14e402685d3079e 0x1d343a3800701ba 0x27f43e0837e809b) (w 0x1d206eca43146a 0xb8c7cb40758a16 0x15fa081c46d06d2 0x1bc081815b8892)) (q (w 0x14144fe416788da 0xd7406e416d946a 0x1a940d8ca431442 0x59c19a806f0397) (w 0x3f2c0cb4167945a 0x1a7403981370162 0xa8c2688716832f 0x286c26f8a210f8e))) (q (q (w 0x1e8c1938325144a 0x28f450089fd06ca 0xc7c2a5806f1486 0x1a641d6869b0d92) (w 0x11b4037844b0afe 0x8c628b82d083cb 0x2dfc143861307a1 0x184468d8c79039a)) (q (w 0x1ef43d0878f0762 0x8c41ba81b10236 0x286c26f82e10bea 0x28b41938325144a) (w 0x15ac4fe81151402 0x79429b853b0a72 0x291c18f86a500de 0x2d4069800883cb)))) (q (q (q (w 0x1e8431740d38a2e 0x5c40a284e2846f 0x15fc29e84e301aa 0xa206ac46d00de) (w 0x8e60f2814583a2 0x171411ec69f0d41 0x9a634e83d10622 0x1d34109849d009d)) (q (w 0x2440f3844a809f 0x1d4c155426d8b0a 0x2e605c857e8507 0x2e400480b30afd) (w 0x112405cc46d00de 0x4c609889fc8587 0x19fc24b869d15c1 0xb1c34e83d0864f))) (q (q (w 0x19ec1e3854e867f 0xb1c19f85d30e9a 0x11b403781310d3a 0xb0c11c81e5063e) (w 0xf1c5794131948e 0x3e343504357833e 0x359400e800886db 0xaac1e387a10386)) (q (w 0x1c5430f83e10772 0xa1c10987390756 0x1cec03783570416 0xaae34b844b0e6a) (w 0x14ec15581cf07d9 0x82c14382390896 0x1bc236869706ae 0xc7c39a873b03ca))))) (q (q (q (q (w 0x2c402141318262 0xdd409f40438426 0x80a058c69f0e2a 0xa0c09fc44b0ad6) (w 0x291c34b846d0162 0x7961ba85f48163 0x28b438a80d30125 0xa1c7ae40d38ad6)) (q (w 0x9a406a83ab01ba 0x1a94170823701a6 0x14ec29b83c70e76 0xd942b58a2d0a72) (w 0x2c423686970896 0x16ea069c06f1486 0x2ecc17781ab0c7a 0xaac1ca89d31402))) (q (q (w 0xb5434b83c70bf6 0x22d44ec890114d6 0x1fc44ef895913ca 0xd943e3837f0f2a) (w 0x356352806f1486 0x1cec06a869f0621 0x10a06ac4df1442 0x354524420386ae)) (q (w 0x14ec05881310a96 0x1a5c225856b145a 0x3560698a1b08da 0x1a5c39a806f0405) (w 0x167c4cd42038e76 0x280456181b50c62 0x146c51a84030406 0x1ebc2f08a2709fe)))) (q (q (q (w 0x1a7c1f68169026e 0x286c06a87150126 0x14dc2b58a2d01a6 0x1bc43528a430896) (w 0x11b405887390e6e 0x17ca058c69700de 0x4fa069ca5f14f6 0x356523869708da)) (q (w 0xb4209fc06f1485 0xe5a0b4c5270ce6 0x255453583071b62 0x18b451a80c90022) (w 0x1a7c3a985e102d2 0x5a60da87af13fa 0xe5c47b88cd174d 0x289c1a8837501a6))) (q (q (w 0x23da101c62d079e 0x28841ae902d01a6 0xa1410183c1068a 0x5a40b383ab04ca) (w 0x1a5c09886a50a96 0x14dc09f87390e76 0xca450d853d0a76 0xcd44fe83331402)) (q (w 0x1cdc51680b101aa 0x28841ae862882d3 0xa143e083450407 0x17841e087530d3e) (w 0x1a942a5816909fe 0x4fc3ca87390262 0xca450d853d0a6e 0xccc39b8a2d1402))))))))) (q (q (q (q (q (q (q (q (w 0xf1a09fc0b101aa 0xbb41ba878f0762 0x59c22d83cf05e2 0x14e409f83ed0c3e) (w 0x1cd4236806f0a76 0x35439c873b0d2e 0x11b422587370162 0x2c634b85d70d2e)) (q (w 0x13a026c6210099 0x84c3d081c3003a 0x13841ab83c70086 0x1d342bf85d30892) (w 0x1bc19982c7064e 0x3f5434e80b108da 0x70c0138a1c803b 0xbd41d887a1004f))) (q (q (w 0xf4c2bf811b0892 0x1bc3a085d309c2 0x10e34e8fd508da 0x35942f0845b0a4d) (w 0x15fc05d85370a76 0x11b403783b10f42 0x14dc17a819681ab 0x1bc0d380d50afe)) (q (w 0x1d345bf861f1faa 0x11b4058869d0086 0x1b243d083b1004e 0x133c7ea846d00de) (w 0x2c434e80430e9a 0x35608d857e804f 0x10c3a684cf004e 0x3f54058846d00de)))) (q (q (q (w 0x11b406a40278d3a 0x10e0378fd5099e 0x1d3423a80cf1485 0x2c42a5806f0086) (w 0x7434e8fd5145a 0x132021c027066a 0x116c20b844b0a76 0x1b241d8826d02ce)) (q (w 0x11b401383290086 0x747ea869d0162 0x40c06881ca803b 0x1b241d8826d0a5e) (w 0x3f54516846d00de 0x133c06a842b0162 0x1bc24b842b0e9a 0x3f5434e80b108da))) (q (q (w 0x112c29d81e6804f 0x10e34e846d0586 0x28045108a05144d 0x40c0e5404d93fa) (w 0xab40218fd5145a 0xe7c037846d078e 0x405a021c027003a 0x289c21483dd0076)) (q (w 0x290c4fe8a01147a 0x4fe7c089fc81a3 0x10a401d80bd1979 0x280451e8a2709fa) (w 0x290c068840113fa 0x14dc29c804308b6 0x152c09890450caa 0x11b41e382ad027e))))) (q (q (q (q (w 0x9c00e839f00de 0x11b42258fd5145a 0x11b40378fd502b6 0x2f8c1ee8f50803b) (w 0x1a942a58a3d144e 0xcfa013c13f003a 0x280419982c70c26 0x195480e869d0162)) (q (w 0x640274043803a 0x19ec0cf80af009f 0x56e34e8333058e 0xca43de8e7117f5) (w 0x1b346878a1b112a 0x12ac4ef80ad01f2 0x266c44d88cd0ed2 0x1fc406e837f11ee))) (q (q (w 0xec1b280d31836 0x289c50087950f82 0x10c0ad8a4313fa 0x1bc09f8027011e) (w 0x2c409886a50a96 0x291c256801d0f4e 0x1bc06a81e4804f 0x40c0d8404388da)) (q (w 0x14dc31681370d42 0x1d3415b87530afe 0x125c7ea8679145a 0x1a7423686a500de) (w 0xdb206ac0b10d92 0x11b405880d5004e 0x1d4a06ac6c90d3a 0x3e634e85c5047a)))) (q (q (q (w 0x1a841c687c10405 0x14dc29d853d0236 0x286c2bf86a50a96 0x3543ca8a010086) (w 0x747ea8a2d064e 0x1a74098846d0162 0x24a00ec06f1486 0x2c43504043948e)) (q (w 0x9a058c537022a 0x2e40588715003a 0x2c617185d0804f 0xe2a05cc5170d45) (w 0x1a9a06ac3fd0ce6 0x46e1fe81038ce6 0xd1a098c4d71dc1 0x1a3c1e84137845a))) (q (q (w 0xfb434886a282b7 0x103c08d840c82cf 0x19d42e6841c8237 0x289a0b4c45d08fe) (w 0x65e5208a3d0cc6 0x59a0e1c3fd05a1 0x1a20e5c45d0122 0x8612f825b0042)) (q (w 0xc5209bc393026d 0x5542bc41e78482 0x80e238806882ab 0x3d2105c51702dd) (w 0x19cc0a042138056 0x5061c986a10d46 0x37dc3c186b90255 0xd141c68255045a)))))) (q (q (q (q (q (w 0x4da095c45b05c6 0xcf422e423785c6 0xe4c350834705a2 0x8f633382468473) (w 0x8c2120c8410ac9 0x1a5c29742318b36 0x168c15f42558d32 0x53c2c78ada84cb)) (q (w 0x38628780e0829f 0x72a134c0270bb1 0xe4c05c42839e86 0x117433a86c6850b) (w 0xa140f3834e8557 0x15da0f3c5170726 0x10f451383dd17be 0x2922142ca3d0f2e))) (q (q (w 0x3e5128a2d001e 0xab6521806f1481 0x19cc161c39305a1 0x9a428e42ed87fa) (w 0x35743f84269892e 0xc4637886ae85e3 0x190a19fc3dd144d 0x99411c4347864a)) (q (w 0x8dc3a9841f079e 0x8de1ba868f05c6 0x1af4168840b1b45 0x216c28c892f080a) (w 0xb241848d09144e 0xff4339868f0cca 0x4fc6c24265946a 0x17621a7ca2d144e)))) (q (q (q (w 0x146424b85e101f2 0x26441328a41069e 0xff4538814912b2 0x1fc451a89d913be) (w 0x39c2b4868f06fe 0x3e63e3835d145a 0xb14132c753079d 0x133c34780cf08ea)) (q (w 0x1a7c1324357907e 0x133c1ab84970e96 0x288407c86a51e96 0xdd41058a1b046e) (w 0x15a441f868f147a 0x290c5168a4901ce 0x181a11bca011fea 0x23dc53183070026))) (q (q (w 0x34c1cb876312b6 0x83c00880c90f62 0x28841768a3502da 0x15a4347832501f2) (w 0x1b040c88a2d01ce 0x1c4478040f986ca 0x28d40e483fd0a32 0x28843e3820f0546)) (q (w 0x145c170837b1a36 0x289c07c8a1b0652 0x64436083650c96 0x28b42b48a49046e) (w 0x28f45008ff51486 0x177207cc83f0d1e 0x8de1fe849501fe 0x82a07ccfd501f1))))) (q (q (q (q (w 0xe4c432426586ea 0x11fc35142ed86d2 0x27f21abc45d0cea 0xdb641783d1066e) (w 0x153a1bdc69f064d 0xe2e41f80f90d1e 0x1a3c0edc1db1441 0x12bc0e28558875b)) (q (w 0x822002c45d000a 0x19644b381ab1872 0x1d4c2e285c7000a 0xccc05983d114a6) (w 0x74418c868f144e 0x1f1c51a820f145a 0x168c417838b075a 0x20fc07c8a4907fa))) (q (q (w 0xac07943b9947a 0x226c18381ab0412 0x14520856f11ee 0x51c3a985c506f6) (w 0x1e8c05983d114a6 0x28b41dc851f0666 0xeb43e382d5041e 0x28d406487b10716)) (q (w 0x28f40e8868f0632 0xff407c883f105e 0x12b2002ca490b46 0x28843e3802b86fe) (w 0x28d42a783690d82 0xc7c1e580f386a2 0xff451e868f000a 0x3e441f85a3105e)))) (q (q (q (w 0x3bc42f40059492 0xf8c42884c5032a 0x299403d88810232 0x35bc10c821d042e) (w 0x52445a83410686 0x27644f289e31202 0x15a41ad87f112b2 0x1b0416a87c70f26)) (q (w 0xa7406b836a80f7 0xf441638b9d0a36 0xbc206bc33702e2 0x1e1c27f8523067e) (w 0xd5c16886830896 0x276413785e708ba 0x1e4c25385690fe2 0x288457187c70f62))) (q (q (w 0x1b0406b8a35070e 0xf441b683510572 0x27f419b8171079a 0x20fc00283190d1e) (w 0x35e07c81d1147a 0x3be41f833301f1 0xf341e5816b16f9 0x14441ee83788233)) (q (w 0x8da0a4c7930ad2 0x383a104c5150ae2 0x146424784f7053a 0x8245168149144e) (w 0x112c1ae854f0d82 0xe4c34186751442 0x19cc16887850f7e 0x20fc00280290d1e))))))) (q (q (q (q (q (q (w 0x39c07c81d1147a 0x3bc08c80f301ae 0x28f400286a101ae 0x1607c883f0d1e) (w 0x290a06bc6730385 0xcd441f4005800a 0x6647a383be81df 0x3e634b83be81e7)) (q (w 0x1a3c2d185c50875 0xb443b8846a8387 0xf942b681c30d42 0x20fc3478be9074e) (w 0x3e41c441c3800a 0x1a8c03783e50aea 0x1441f868f17d2 0x190c50942098386))) (q (q (w 0xa24500819117ca 0x28b413b83cf1482 0x17142df85c11fea 0xe241f285730d4a) (w 0x11741d483af06ee 0x1bc51e82090ee2 0x35c07789fd063e 0x1441f868f17d2)) (q (w 0x3d1c07c40ef8386 0x1dc41bb838901f3 0x70c07786a105a2 0x1bc5f4883f0d1e) (w 0x3e4402406f800a 0x20fc194806e81df 0x2d2a037c83f0666 0x46435086a30b8a)))) (q (q (q (w 0x1bc5f4868f079a 0x20fc1bb883f000a 0x4c0d44005800a 0x20140aa880680df) (w 0x7fc04140f99e8e 0x4663398a348107 0xcc20aac38f19a5 0x20e4302824b0492)) (q (w 0x257c4ad88b514c6 0x6a62f38bdd07ba 0x1cfa0e1c0bd0425 0xbda104c3590ac6) (w 0x8ca109c55d13ea 0x3e210bc83f0d12 0x280410b80f99faa 0xddc344879d000a))) (q (q (w 0x28d210bcbe9107e 0x29d413586f10206 0x28b429b8325036a 0x177c7408a1b1fea) (w 0x85c1c486a507ca 0xddc1058a4713fa 0x1441f868917d2 0x8fc1834103947a)) (q (w 0x232c3518a6b0ce6 0x1ebc0da82d51756 0xa6450d83250322 0xefc0588a211482) (w 0x27f410b810301de 0x1e747a38a47147a 0xddc1058be90712 0x1a82058c83f0d12))))) (q (q (q (q (w 0x19fc3a684750b6e 0x2b3a081c2c70d22 0x1ec37888c10722 0xf9c02c810317fe) (w 0xcc42668d6f144e 0x143c0a483811e76 0x26144ef895913b2 0x279445a873d13c6)) (q (w 0x1b043c987c70fe2 0x12b41b2856302ae 0x2c45218a010632 0x20fc2f38a4713fa) (w 0x28040ed8a3d000a 0x502081c83f0d22 0xb8c1a48a1b198a 0x28841c9868106d2))) (q (q (w 0x1e4c36081030412 0x1451e86911486 0x12b2081c0b1107e 0x3aac302818d02aa) (w 0x277c53889591322 0x290c3c982b113b2 0x290435b865713fa 0x291c05881030bce)) (q (w 0x1a8a058ca3d000a 0x3e400241038726 0x1a2400383770f3a 0x3e65f480b1107e) (w 0xfb482282c70505 0x20fc50080b10d22 0x14cc0e184388283 0x28d42c183d50816)))) (q (q (q (w 0x390426284a508ea 0x143c4ae8ad30022 0x276c51381570ac6 0x261422c84ad02ab) (w 0x278c513886d12b2 0xac44ed89e513be 0x1adc52189fd06ca 0x5045208a471402)) (q (w 0x3e40588005147a 0x290c0038a4081f3 0x5320a0c0b1107e 0x277c473899103ba) (w 0x158c3f889d913ca 0x40c51080230f8e 0x20fc002869107da 0x27f407c80b108ba))) (q (q (w 0x1b043c987e7148e 0x40e5208a3d0282 0x1a8a0a0c6891485 0x20fc5f4837701de) (w 0x40c39080b108ba 0x20fc5a681411486 0x7d417e83a0829b 0x14d401e858903f6)) (q (w 0x8ac0868cd30686 0x235c4a1890f07d2 0x26cc4dd892510e6 0x1d8c3b48707136a) (w 0x1824684827300ba 0x9341288f8b085a 0x2404473899103f2 0x1204243847b150e)))))) (q (q (q (q (q (w 0x27944ef88cd137e 0x30a460a806513b2 0xd942b182b101ca 0xe94002814d0f26) (w 0x1adc0c880b1107e 0x40c14c8a3d0cca 0x14dc168403d81f2 0xed423f84168163)) (q (w 0x10dc55740e588ba 0xccc57984e51732 0xd5407cc79d1402 0xf441f86890207) (w 0x9ac08c414d8f3a 0x46619281b505a2 0x4640e1c45d05a1 0x292450d8a2d0a6e))) (q (q (w 0x99400280830896 0x1e747a383e506aa 0x20fc344803d06ea 0x20e521814d17d2) (w 0x5361e482b91401 0xcc42cb892900c5 0x27941f388b51ade 0x30dc6c8817f06fe)) (q (w 0x387c3c9835d0f8e 0x156c2878e7912fe 0x2d3c374811683b7 0xe34053814d03ae) (w 0x76c510839305c6 0x25fc6b88157209e 0x143c5208f4b1cf2 0x153c51686910ab6)))) (q (q (q (w 0x28047ea83330572 0x20c3f38005147a 0x292441f803d06ea 0x5361998a00822f) (w 0x1a403984470469 0x96c045801f02ee 0x169416841dd84c6 0x2ea0fdc6730d06)) (q (w 0x77400f8393014e 0x7ec79f82f304c6 0x19c51a83cb079e 0xdd40418005097e) (w 0x286c19284cf01ce 0xf4520869104ca 0x12b408b8a49107e 0x1945438cd283bb))) (q (q (w 0x1cac29981e3094a 0xbb435786f1067a 0x160c0ed8a210726 0x3f45458561017a) (w 0x25fc4df867301ee 0xcec5138a351136 0x143c111806701c2 0x199435987210f26)) (q (w 0x12b419281570ac6 0x20c524811703ba 0xf451e8005107e 0x160c188872a80cb) (w 0x3d407b8e4103d2 0xcec44d897f137e 0x1dcc3d18a2d0a1e 0x1acc051850309d6))))) (q (q (q (q (w 0xca418b80bd0cca 0x19450d851705c2 0x1451e81dd02ae 0x292441f803d0106) (w 0xa9c5164005822e 0xc3451a403d9482 0x19e349831c80cb 0x290c00085431449)) (q (w 0xb7c05b8a208107 0x2de51e8007000a 0x286c17083290049 0x74432d81a9016e) (w 0xf47fa850f0106 0x2d341bb85df000e 0x45128a3d1486 0xf652389fd000a))) (q (q (w 0x288401182d50195 0x86c0db40838f56 0x252c429886b031a 0x1642458ceb129e) (w 0xe5c266876900ba 0x94c2a689f50252 0x143c2d381490662 0x55c3e086c10f26)) (q (w 0x27842b18a4713fa 0x279445a89d91572 0x278c4c289df12b2 0x28f401e8365164e) (w 0xc6425680050f56 0x7bc05e81c680b3 0x102c6c585330212 0x12943b485830856)))) (q (q (q (w 0x143c2d38e41069e 0x28d40ab86c1097e 0x26444ac879302be 0x2c9c4f1898513be) (w 0x143e083650546 0x1642568563147a 0x290452389fd007a 0x203410086d8807b)) (q (w 0x2ae453583950656 0xa3a05bc40b00b3 0xb541ca824500ce 0xf4156406786b2) (w 0x3f638a80048197 0x137c37880471441 0x9a419983270b06 0x2dfc55c8a010632))) (q (q (w 0xa744ec87a70546 0x3743f8805b0a32 0x1e4c3f383650ad2 0x32c3e08a3d0d82) (w 0x1a7452480e7000a 0x12b401e849701fa 0x1b041b28148807b 0x1406587c1147a)) (q (w 0x12b401e8a271492 0x183c5a8403d9482 0x194c14386b8808f 0x4d2065c52f04aa) (w 0x293c395872906e6 0x179c32b8eab0bb6 0x1f0451e86b70df2 0x276455c8a71007a)))))))) (q (q (q (q (q (w 0x278447989df1322 0x19da073c0050f56 0xccc51240fd8a32 0x22208bc0050002) (w 0x2b6c243847b0376 0xd64020855705fe 0x1adc3e6839505aa 0x195c2f380050f56)) (q (w 0x294a020ca3d007a 0x2263ec8305014e 0xc6450080411442 0x140008a2506ee) (w 0xddc04440418aba 0x22bc4bf82528113 0x29e4160833108fa 0x240455c809d051e))) (q (q (w 0x2b6c2c3814f06b2 0x1f34287855d072a 0xa3a09ac7ab02ae 0x274713890313d6) (w 0x25f419884cd19fe 0x161c09a88ad12aa 0xe541ac814f15b6 0x1040448a210f9a)) (q (w 0x28f42ae81570a1e 0x28040008a25007a 0x10600283190f56 0x17a452f8cf51255) (w 0x3c8c47b8591080e 0x28f46098c0b01f6 0x22628284a7000a 0x2924020868d0ec1)))) (q (q (q (w 0x45128a2d06ee 0x1060028a011486 0x161c2da40fb9faa 0x55c2878adb029e) (w 0x292413d86fd0aba 0x28b433287ab072a 0x1adc7fa8299160a 0x28f407d8191007a)) (q (w 0x3f2a09ac0050f9a 0x286c32881a98a12 0x289452181d1026a 0x4d607d80050002) (w 0x3dc6d78ca70225 0xa2c44d88cd00be 0x143c19286650d6e 0x28b4524855d02ae))) (q (q (w 0x6de51e80fb007a 0x286c1948a470049 0x4d451082e3036e 0xddc3ce80fb03a2) (w 0x140008a251486 0xca40bc8024826b 0x1a341bb879d05c2 0x146528a3c804b)) (q (w 0x2b5c4e94179807a 0xf40028a3d0226 0x3bc3c28e108227 0x116c08981ab083a) (w 0x22451a85190816 0xb5424c89fd064a 0x1e7420987cd072a 0x286c0bc82d31fea))))) (q (q (q (q (w 0x3ec51681d1004a 0x1a3401e872106ee 0x140008a25026a 0x3cb407940259486) (w 0x28843ec82e30332 0x1c8409a868d004a 0x290c1bb879d007a 0x3f540028001144a)) (q (w 0x11640aa8a48804b 0x279443686b701ce 0x278c4c289df12b2 0xf451e8365180e) (w 0x28b401280050f82 0x128a044c3191402 0x6140c68195053e 0x179c6cb87f91406))) (q (q (w 0x301c4ec8ab90f26 0x1eac3e0803d147a 0x2d43a140e7800a 0x12e0b885230096) (w 0x6541f3802d10c1 0xe54177807b013a 0x22d44ec890113be 0x28f41b28c0713ca)) (q (w 0x15a400287c1007a 0x160c37885ac805b 0x1ee3e08c5b1032 0x13cc08387850691) (w 0x2040a385cb023e 0x28941b4876108b6 0x11541a240ef8002 0x16842a985ad155a)))) (q (q (q (w 0xda403d80ef105e 0x102c27c802d1442 0x27f41078a350a32 0x22407384590096) (w 0xc6401487ab022e 0x2ae40008a251402 0x301c4f288b513b2 0x1f0401e8a3d06ca)) (q (w 0x945168569000a 0x43c5a88488805b 0x214c4a8806d0886 0x1bf411588d911b6) (w 0x7e4126829b018e 0x35f452583091a12 0x64414c866501b6 0x104c35b8a2d005a))) (q (w 0x279447389d90f26 0x278447989df1322 0xf451e8365180e 0x3f5401280050f82) (w 0x4b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1040449),(1,2743242137651021444081956061057020397110132777),(2,1867902),(3,139104395731046),(6,8701416192574740835405725776052249),(7,1736896),(8,1531292598621872153),(9,57728051781671),(10,116561655931021),(11,633883637574105629088780050476),(13,77380144848956863546777702),(14,8892398118149216018528),(16,71334150475618693183307820),(17,138550947848237),(18,15302467629),(19,132507057758304),(20,1499176),(21,4612235516961393967129),(23,532505),(24,106390158035981836828803097),(26,479166756170136185399664706306570014892049),(27,10478164998021380833297),(28,89464679944436779162320913),(30,15301738541),(31,1878069769929400345),(32,1026937271594885160),(33,1572949),(35,124830925769954715138482261),(38,4056942485205441052270080718987286),(39,2854823457162870435656277834316665657589047392),(42,9076766467046702309459),(43,16980599013),(44,68625756498172809354598458356903903287),(45,72846193315463453087678560),(47,84628386437721898168295441),(50,12618577366787685802009),(51,945881095376685579146335985668),(53,112159649464365),(55,767558491542723423892247339049),(58,38386604835028513841291289),(60,633898146455067160037127495724),(63,99135754527523827993550865),(64,58337459990946486665338935),(65,68626506910168484301070170845589159940),(66,12396716473473078755361),(67,4248464844035498660633657783203838786277834792),(70,118209849516179),(71,132507057823788),(72,16845996158),(73,12886147157),(74,348489191548201957477573004847304990842977),(75,77380144830940816575168608),(76,9445872508951535878246),(78,94905362591998728621891597),(79,71947041447394982680282580274173550633),(80,84628017489329626034675720),(83,137451571470483),(84,9335151505513146409062),(85,70126147164364328548991108),(86,421999322097139948265497162241276593381401),(87,8892362069009554022536),(88,9445859000900896120958),(91,8377167541278241038719094742253623),(92,1153058959533727870),(95,309515538592874097627690770457),(97,72846562344937562421338257),(98,10330573028834574327833),(101,594282856272101880658188558438),(102,5132068673496698148992555393974369),(103,564561110403904761448157061200),(104,41875306751841278784181130109502791750),(105,126035128867282862048190524),(106,968391031161602144),(107,1153058957989757024),(108,40047699459090163030734400402341281888),(110,76170222526802155291713596),(111,963858841145106578),(112,309519165554800369056023257105),(113,64684394222795049658671142),(114,1058473466921992294),(116,108203546837467420802080809),(117,1022576860013924933752968257558),(118,314471832406338143370275455001),(124,1139539361537556520),(126,64987511342120867013116000),(127,12215132311),(128,9445818439364909465644),(129,9445872510598386122792),(130,9335160512713541959782),(132,2587160062953485217912324605319034214495485977),(136,2576088867913555241248216557174800),(138,17248952416),(140,42540367017201683257020690696965005337),(141,42540367076656659825509152104693678176),(145,72845197051657039306326174),(146,71952842778573054391566855205376417823),(147,945881095376874730880709836831),(148,7748752016770491319457928920629279),(149,326708959603164381791095264283889081565228),(150,4888645092304410363104644838506592),(151,1022576860013924956295171547177),(152,121509726716101),(153,12913288357382577635351),(155,6936818042713389645868),(156,5192893616969057504202394837459040),(157,6789226075724264374374),(159,109961364054101),(160,141300197212284),(162,1499305),(164,309521886043794945132380782617),(165,7969961829224621981798),(166,12953526312),(167,2576168112700238537989784997191705),(168,6378301694741608153576385844795808958861401008657692839116825),(172,1085493418036633764),(173,7121271971551084789856),(175,38388006981253792612589593),(176,106389051208817216625778705),(177,1196173),(178,945881095376874730880709836847),(179,9224480054867213140070),(180,584378731273421983326170759270),(181,106113677910112),(182,117657945448533),(183,1153056757490614455),(185,106113677795424),(186,11806353092075854364717),(187,725166411626971233),(189,8707894651364149108780),(190,7748747065010334141907482415120439),(191,562999987106652220),(192,8191322759758202986592),(193,14056981987452319866962),(203,131956697792617),(205,309520072654889869058316320794),(206,1139536614571606060),(208,309521885896220992542704246809),(209,11074052140),(210,15369281580),(212,125355601207341),(215,108203546837467972772372515),(216,76170222679938287792914517),(217,1099004216649752678),(220,4612172455571494707260),(222,1103488024128643116),(223,604186074354943536047022768328),(224,111225861386506195044180016),(225,1153058958459519078),(226,96218610196582),(227,2576175539736011322434325649211400),(228,100617059360870),(229,1085479673335365734),(230,95668787273831),(231,100067236438119),(233,402911603534287470364420850797956930076676),(234,9003096601389707141321),(235,8707732500335140421676),(239,8449626707035289428077),(240,633899053481513820926045339853),(242,1085473625350078508),(243,633881824185407760386063581229),(245,609136625364841449492237844582),(246,1031448573240746153),(248,6896593738639138200507520475922517),(251,1062977070777835666),(254,123324453689205225488613466),(255,16980090924),(257,130301792723076),(258,911200342216918585003840700457),(259,2761029),(261,1153027620096893054),(262,13614260135730873040981),(264,37783433354953238615048217),(265,6896306499370795436867316370128900),(271,1711436585059000412),(272,1711436585461579821),(273,4612194980717128228937),(275,427414925729758033690672811787629699104802),(278,102816082649132),(279,129205167022124),(280,9445858986054938247264),(284,77380107892394131686047870),(285,38388006895679902000275481),(286,4259864304158219018464700833369092117988884496),(288,139104395730988),(290,11585127268431583174698),(291,33852284353152725176008720),(295,15237582592826782507035),(297,1585320400853270553),(299,12544308441011691651157),(300,6936768498718703976492),(301,8707709976289287110700),(302,125907034923177),(303,8707709976289286914092),(304,8707709972990349377580),(305,8707709976288884260908),(307,732891635790277062173288349721),(310,8892384597999451160672),(312,9076770979995399643159),(314,4612235516961461280836),(318,77379370009135229238321248),(320,77380144848955214816215136),(322,7221379687042859708176036301971492),(326,139104396026049),(327,1720444884026351671),(328,1531272257522507853),(329,2576175538829722858174211936452656),(331,15385147560759407583300),(334,77379222417164391754752096),(336,5679292583396372769274654231887897),(340,12987070831177165832217),(341,77379923325862104066211936),(343,106114751782956),(344,1711436585461620781),(345,314474553190503135473404665901),(346,32039854976019254292553746),(348,106114751733804),(349,58337570707452372943306796),(350,9003074083387744747622),(351,106114751643692),(352,14093884494345543704638),(353,1153056759436763262),(354,5192893616968799191242416038731944),(356,881516071278052979924819157065),(358,8782540876508406156545663531425796),(359,8855234388183416438829),(360,1153058960070918270),(365,869288197913411628),(366,314473646385435442063478226985),(372,1613970),(373,120409141239955),(374,106115422830718),(375,427441843022642893995041324955038136868868),(384,11437260579666835849238),(388,107599010140682712871411717),(389,1085473625686024288),(391,111225344855152481691631633),(393,6789226075725136986262),(396,442408),(397,83569393999945),(400,792301272401087145122480857120),(401,14020088509751938736173),(403,8892402610753190043744),(405,1720444882952609847),(406,124826276857142732424339497),(407,7932969247040450404496),(408,10478187529764151173132),(412,2535581006340987691637493727600681),(413,8458074322377402419133942455771177),(419,18777536190788711387958046561315094553),(421,220455168622608),(422,114852565098911132782698573),(425,18777313062001057206856291759597944864),(426,9445872510601205915692),(427,140753259970662),(432,111225344855152483302187025),(433,1153060608197271596),(439,1153027620029784108),(442,12953559084),(446,89464311009554755215458329),(447,37783433354947741056729113),(448,1531292598890332245),(449,9445818462457472614502),(450,132507057627180),(452,1153060609606910145),(457,16845856894),(459,37782916774056632907169843),(460,1080992017096704103),(463,132506789388390),(465,13423403111),(467,139101174472748),(469,1076488965479981159),(472,15369789542),(473,38388006967745192754061337),(475,139104127590444),(492,9445818464106740031689),(498,1153060609606779073),(502,132507191197798),(505,139104127639596),(507,9298240007368015970349),(508,12544308438262912581717),(509,869287647956238380),(510,122609975935072),(517,118210990497894),(519,9076870068534930620518),(522,4686035998007800537148),(527,8892199941072101310508),(528,130307497607212),(529,1080995317913337959),(531,100067035111527),(532,1032479775422526787216770146329),(533,132506789159014),(534,107598678099292685909925924),(535,9003074083390160969830),(536,74357129229057803381031049),(537,128108474212454),(541,9445602263832204656684),(542,125357748199465),(543,1044941227764547628),(545,222658218901580),(552,10478187529764151230490),(553,15237474508084322050083),(554,16040419373),(555,1049464070926041191),(557,16577650790),(558,16576921702),(569,9445732885816805687392),(571,106390084249003342296588320),(575,131407411134566),(582,5192841618348624176098336503431264),(583,114912724066400),(585,132505178579040),(587,132505178546272),(588,139101174177888),(590,132505178087520),(592,8154384221869138329644),(596,9445872510600199241772),(598,84),(599,131403384602726),(601,106115557187628),(602,1044961022195704019),(605,532372554500314458727791198252),(608,128106460668006),(609,51510160858682525777925392121121079300),(610,1531274456747122756),(613,1031430429889413164),(614,12544240887017079742541),(615,132504104607788),(617,8560320682280992833580),(618,8560320698775278100644),(620,1085495068914647084),(622,1098981125765013548),(623,1085473625619234912),(627,8449577170191993077862),(629,1098984424232747052),(630,9003074083389892231270),(631,7969961824275611672678),(632,125906632245292),(634,999917878962077846),(636,7969961822626277384344),(637,14020088513050138386517),(641,11074158636),(643,7261949420227588158694346490978342),(651,16577388670),(652,119311441666144),(656,1139536613295833132),(661,977397680794959969),(666,124826092304153396034289690),(671,9076897086833958805682),(672,314470019238978642115173998633),(674,132506519912492),(675,38387564200828335559090201),(679,140750441750572),(680,12987079838376621965344),(681,8191327264457543041126),(682,94019519832167),(687,1080961228623568941),(688,12987016787981637361696),(691,14362271847),(700,995415378645057633),(704,314474553190503135473471692841),(706,141303418437728),(710,38388006895679899986894873),(713,279803768724151300009121546265),(716,122610245099616),(717,122610244370528),(718,881516070503235678486193799173),(719,15385147566806721536045),(720,122609976205408),(722,122610245099646),(723,4612172455571360464941),(724,4605438757239141006398939833099897351342276646),(725,1085495068914892844),(727,1157563658806485089),(729,37782510923167361879318553),(740,122609573568608),(743,9003096604688644874404),(746,1139536614974324780),(748,9445732885817342951520),(750,9445732885817342558304),(753,9445723876418527690848),(758,9003096604688443056292),(760,12581102844469347541017),(762,1085473625686335584),(763,71333560175304735185993772),(764,1062975419630534700),(766,348489191183069069428713506585020611100768),(767,139102919336032),(768,56494482003045594499138172182635757572),(773,111225787599524400567001129),(774,4612194978516494032921),(780,1062977070777794724),(786,1022569908321459731210250272790),(794,125907034923161),(795,74357498213481072429416550),(796,1139541563380900010),(798,12544200348022356516869),(799,1099010816002007209),(800,108202919607636519910039593),(802,4612235516961394171929),(803,93696436957031684169343001),(804,8560320698774942449828),(807,881516070835290589759143583821),(808,139101174423716),(814,881516070503235680685217095685),(821,6003848280393949724850974777090071),(822,304567405619033304684401311766),(823,5192893612737263701714228334493792),(824,59485244981182859098737778953176760324),(825,16577650814),(826,16846250110),(833,16846119038),(834,1139536613565079654),(836,141304224292990),(837,141304224686206),(838,141304224292960),(839,141300197212256),(840,141303418986622),(842,84931540328937024473808938),(846,141303418986592),(847,132507191599230),(848,140753462083710),(849,1153058960071049342),(851,9445859000902036996222),(855,1126035162746568830),(865,562192995709388634408121439086438101811225),(870,84627943648310134728548377),(872,84628017435286430506229768),(873,9224430486133851701292),(891,2292187135104995111894308496736260),(906,1572991),(908,9076667379610442473604),(909,1030000267533317364722014912537),(911,1030000267533317363072747470873),(937,106114550341728),(938,1022571721747150178252203802646),(941,8154447287659701805158),(947,3911052049635980042244),(949,77380587633871627314896992),(968,139103926198368),(973,1878069769996509244),(1000,124834135183648175243829307),(1015,1711436585126035516),(1018,7971754532725062739510226304835588),(1022,115457101795695841518215215),(1030,11437553315291949621270),(1039,141300197097568),(1064,216056316706820),(1065,218255339962372),(1067,220459195646028),(1073,3579091736499086352409),(1078,3547417),(1085,16624242828372074685399044),(1086,3350797),(1088,215507366297616),(1089,973128469445687188618243383332),(1091,126034132481866612198375459),(1095,129358678485806842428817443),(1114,3547421),(1116,128452353245149422426816524),(1120,124826092376219787239112746),(1130,3547433),(1134,3350827),(1141,3481929),(1145,3481969),(1148,3449143),(1151,3547447),(1152,3383611),(1153,3416379),(1167,2761031),(1168,11990951153697100054558),(1174,3252551),(1181,14020097521899197399100),(1182,33854018603831622046941230),(1184,63473212966840922344452638156892913680),(1185,216061149134924),(1196,3449173),(1198,4612172455571360464956),(1200,3383639),(1202,84628054252212832490905608),(1204,12617996332616766644249),(1218,3514721),(1223,3416421),(1224,3449189),(1230,3449191),(1239,8191327264458147430550),(1250,192967377928208),(1253,124826092412252981700476978),(1257,11437553315291949621286),(1261,37783101313559911037632537),(1268,314473646385201228491623096361),(1274,12544308438262711230483),(1276,40877493286893091262608111814178545712),(1277,11437553315291882373142),(1281,14093884496544566927422),(1315,153),(1316,24),(1325,3911115109376611991556),(1327,3416405),(1333,3383607),(1336,3383655),(1341,3416445),(1347,3514709),(1353,118209849516164),(1359,108203177889075699699343401),(1366,100065961246871),(1367,1466500),(1372,3383679),(1376,3121521),(1378,2535603292888472296343975930331168),(1383,3911115109377417396240),(1389,2576168112700238546999185020272672),(1401,11342749740),(1411,34155881083312061513310249),(1429,446467747433240150984278497232619707695112),(1442,314474553190480612527532630071),(1443,14020097521899197530172),(1446,2007164),(1462,3121493),(1471,132504104607902),(1484,1098984424501346468),(1489,1126003273486491802),(1497,93695551328666912121307177),(1505,93696104717478324525719593),(1511,84627943648310134728556569),(1512,1531332181376041045),(1513,84628386424220446141784089),(1526,968375087236694163),(1529,101167351758934),(1531,1031430430157848745),(1535,27203635112165480195047428),(1545,93694961032856553415655449),(1548,562998337637859387),(1549,309521886043754414385807376444),(1551,16624427273292065200537604),(1552,1531291499445813333),(1558,38387305919409498815537198),(1562,14020097521899197440060),(1564,13423091849),(1574,15237393441090730926099),(1582,995415926790119602),(1592,37783433282890696774795324),(1596,968375087236792479),(1600,46525028593736398275396635206265077785),(1602,812119194395164532798566768648),(1604,1112518865702125732),(1609,13208364209366676987945),(1610,108203546837467422882455593),(1614,34155733455309678097801241),(1619,16624242828369326241873924),(1624,767561209928672056132652630020),(1632,972895723387936791),(1639,1139539913710731452),(1641,12544308441011288948761),(1644,117658348617879),(1651,30528955996465790573682713),(1653,33853834064321745101848592),(1662,141304223744096),(1666,1098984424568447140),(1668,107598678076773038303813667),(1669,1765480877145907216),(1671,10330573028833634754577),(1675,945860546884928576610397478974),(1677,135252883726502),(1678,732891939054749633958316810245),(1680,6287839149721668752245907385352196),(1681,732891937394538163725098360867),(1688,14020088513050473832525),(1692,8892402624498562048102),(1694,126034354072504369630486533),(1697,3726688208735562776580),(1702,208915598581819),(1713,4685896365526550503462),(1714,9224480056518695936147),(1715,38387564200828335626313769),(1719,10478164998022051913753),(1721,37783101264013718066782233),(1724,37783433354953238614933529),(1726,2535603292889062637183731960750121),(1736,562998337637744699),(1737,37783433323428041223381052),(1741,2892057),(1742,2535603292889062664220725840674864),(1743,2576175539736601717350269737992240),(1748,12282388612),(1751,84628054252205136379322373),(1756,12544308442111605907481),(1759,1107988325019869334),(1770,139104127590618),(1774,1139536612759584937),(1780,2393542227604802178607948161531912),(1781,16577388646),(1787,100067035119783),(1788,13023973340269211557975),(1799,100066162573463),(1800,74356907868128918665347224),(1807,12987070831177568550937),(1808,111225861386506744732852297),(1811,38387564236874176417480720),(1818,73753035317168062841823365),(1827,14093884494344469831742),(1834,10330901809199625478152),(1842,8892375584755768672420),(1852,15385147566806989996117),(1868,3800421132487614603289),(1870,9076626847213527654544),(1871,38388006967746293205270566),(1874,13208440776058035019814),(1876,970660447901533819813868453904),(1880,14093884491596093153335),(1888,4612235505966143651900),(1893,13614260143429065211996),(1904,116561924391109),(1908,4523291815260892357877393992957984),(1912,4685981958111478079561),(1916,1237124),(1925,70125113998062017867710609),(1936,124826276857169123925016614),(1940,132507057823962),(1945,693275741697817789794676293649),(1949,12544348973408136634436),(1951,132507057733676),(1956,93696104703966974746763283),(1957,138554573095021),(1959,1085493417231065254),(1978,519972560685230349693739383560400038772752),(1989,881448370989410184924271812644),(1996,101167350997015),(2021,1351826),(2026,213),(2033,14647169680630219948036),(2047,9335097462319832662180),(2053,3137877),(2062,109958210052137),(2064,105565331456057),(2070,93696436957031684236566569),(2077,2576106208746360424797226668498987),(2082,132506788896870),(2084,128108473950310),(2087,106389641527145573804253216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2459797 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc24c834713f9 0x2c1c0c88001144a 0x28f40128a27000a 0x3412016c03d0532) (w 0xddc0168a1b0352 0x290c02081d1169a 0x28b40028001144a 0x65c0d08a48805b)) (q (w 0xb400287c10e42 0xf40128a27145a 0x13ea012cfd5147a 0x943598657010e) (w 0x28f42f380050f82 0x1f541f980cc805b 0x2d3407c84470892 0x940008a25074e))) (q (q (w 0x1a201ec0051486 0x11416d825b070a 0x399421f8f0b084e 0x19fc1ba8af30666) (w 0x289401282b9144e 0x290401480050002 0x1dc43bb8e108083 0x2bcc19984f905f2)) (q (w 0x104c1d1852b06ea 0x451280250082 0xc6411d8a350052 0x28b452389fd007a) (w 0x4f41e44041800a 0x3ba2025c1230862 0x14ac61c89af0102 0x2ec25c80a30096)))) (q (q (q (w 0x10fc0e2801902ae 0xdd457983331cca 0x2904020845b208a 0x289401282b90f82) (w 0x143c3d5855b0002 0xf418c823b146a 0x145168a4713fa 0x84407f8d168033)) (q (w 0xdd419983d3002e 0x116c4ec840b1572 0xb42d784fb144e 0x6439086b30446) (w 0xa44fe823b146a 0x291c51e8a2d0632 0xae401e87c10fce 0x140008a25004a))) (q (q (w 0x66785832e802f 0x130a00bc0171401 0xb6183830105b2 0xda020c2a5061d) (w 0xde6b7824702a6 0xb040e082a51a15 0x1451e8a5b10a2 0x1b60de84dc8097)) (q (w 0x343c19680c5159d 0x12ec0b9813a80f7 0x1bc4649842a810f 0x22624b874b0e9e) (w 0x28f475281d913f1 0x40a051c31f000a 0x945a68a430d1a 0x31e0028001144a))))) (q (q (q (q (w 0x28f4359881f0a9d 0x140008a25004a 0x1140248202819b 0x8541fd82db04b6) (w 0x24044e982450356 0x5244ec8a2714d6 0xc6415c80cd0fe2 0x29245008af306ea)) (q (w 0x1e5c0008a25004a 0x15a400287cd147a 0x12a2022c0c706ba 0x290c34683550f22) (w 0x94024cb4d06ea 0x31e0028001144a 0x2f0c4e981ad044d 0x1f340128a6b1202))) (q (q (w 0xb5400283950f56 0x16c378854081b7 0x25d4142874b0b2a 0x8442b81870926) (w 0xd0c10a810d04b6 0x133c40f87cd048a 0x35bc4c682d5072a 0x4451a8569115a)) (q (w 0x17d450d80db12aa 0x140008a2506ea 0x860128a4906ba 0x4fc68e8d0f183d) (w 0x22401b8013035a 0x26745e1880d13a6 0x232c010890511f2 0x1eac06d8899115a)))) (q (q (q (w 0x133c2fa830b1436 0x1ab435f8f4b103e 0x11451e86a50d66 0x31c1ae85690fce) (w 0x451283751442 0x4e0128a49000a 0x143d58647016d 0x21a010ca6b1492)) (q (w 0xca43de8a410006 0x8450d81e505c2 0x52451a89d9144e 0xdd4009837f0fe2) (w 0x451280251492 0x143e68a3d0f2e 0x31c1ae8569008a 0x3f451340039442))) (q (q (w 0x25644c88a030592 0x28d44ec89df1572 0x290432287e90102 0x137c06687770ea6) (w 0xae419984dd00da 0x28f43cb8a0113fa 0x1f040008a25004a 0x4e17d8569000a)) (q (w 0x1022010c0c70006 0x321422b8085123e 0x24cc3a78bcf0da2 0x2fc21484751136) (w 0x74420985110076 0x1acc40f86bf0d4a 0x1f9c7a584cf147a 0x140008a25004a)))))) (q (q (q (q (q (w 0x17642c18816806f 0x28f4359881f0f82 0x1160028001144a 0x8b462e84a10895) (w 0x133c25987530272 0x28d428c80450202 0x1bc452f89ed0022 0x2243a5899b133a)) (q (w 0x133c01b8a27092e 0x1a943598f4b103e 0x45128025147a 0x143d585690fce) (w 0x14c08e403785c6 0x8b4095825f020e 0x51c0b58753057e 0x451280250966))) (q (q (w 0x168421d4045800a 0x16e28c84b30bba 0x15fc231829d0875 0x1464022805b0eb6) (w 0x264464a82c9144e 0x277c53888b512b2 0x1fa451a89d913ca 0x28f43cb8a410766)) (q (w 0x451280250966 0x15a43e087e71faa 0x1160e8800505f6 0x33c23a82c5083d) (w 0x74406385690006 0x289401284cf0042 0xeaa02dc0050002 0x61c12d822d045e)))) (q (q (q (w 0x10ac4c785e70c0e 0x1d2c3a7899b0caa 0x133c02d84970112 0x12cc51e8797008a) (w 0x140008a25004a 0x31c01089fd006e 0x129429a40458006 0x154c0a5804b0b06)) (q (w 0xbec0838aad189a 0x325455c86650f56 0x4ac51e800514e2 0xb246848a270a32) (w 0x23cc64a865d0c9e 0x278453889591322 0x199451a89d913be 0x207c025c6450fd2))) (q (q (w 0x28f43cb80450d3a 0x451280250966 0x1417d85690f82 0x844fe803703a2) (w 0x2902022c003018e 0x12cc51e87970096 0x1f040008a25004a 0x74400282fb0ad2)) (q (w 0x226c72a404b93fa 0x11d420c8429091a 0x4fc21e8a2701a2 0x15a43f38a3d019e) (w 0x4512869d03a2 0x3cfc01380051faa 0x844fe80370096 0x1140128003018e))))) (q (q (q (q (w 0x160c0a3847280b7 0x2584436896901ee 0x44064895512be 0x125c13e816d146a) (w 0x1a740138f3f00b6 0x9401b80450096 0xc0028001144a 0x864fe8021018e)) (q (w 0x6ac51a8e9f010d 0x207c7a582bb0c8a 0x28f41b781e50652 0x1f043f380250966) (w 0x289417389fd0ad2 0xc50d80050002 0xe5238021018e 0x1ef453880a3010d))) (q (q (w 0x19143f48a3513b2 0xb845208f4b0ad2 0xc9450d837503ca 0x1e5c0008a25004a) (w 0x27f4001831f147a 0x143e087e7148e 0x4840a383c88043 0x91410a82db00a6)) (q (w 0x27644f28901116a 0x15a4510835d0fe2 0xae41ba80cd0026 0x1f0401083191402) (w 0x140008a25004a 0xc18f8a3d0f2e 0x28940128049148e 0x3f5451680050002)))) (q (q (q (w 0x4e25f80170007 0x9401a823d03a5 0xc9400287ab0006 0x35e200bc8cd11ee) (w 0x1f0451e86bf07c6 0xb2010c003000a 0xd84684887b183e 0x3d2c332832d0612)) (q (w 0x264453587e71482 0x25644fa89e111e6 0x1eac51e879713be 0x4c192855b024a) (w 0x143c00289e3130a 0x27944ec8a4713fa 0x62c60f40278006 0x348400b839b0986))) (q (q (w 0x17c262876d07ce 0x29ac53d800118e2 0x25644fa886d1572 0xc9409287ab13be) (w 0x143c4f189850026 0x1e5c3f689e513b2 0x156c00287c1147a 0x13ea00bc7210006)) (q (w 0x1f043f38f4b004e 0x253a013c003000a 0x329c24581f31fc6 0x36bc129823d0182) (w 0x25fc68780c501ee 0x9447b889b119a 0x840ab850f0002 0xc9467380050f56))))))) (q (q (q (q (q (q (w 0xde51e80130006 0x221c11482730ff9 0x1db452d88dd035a 0x87c0fe8d430c06) (w 0xcec4fa8cd304ae 0x297c53d8d3d052e 0x28f43cb8025006e 0x143c009855b0f82)) (q (w 0x143d580210006 0x87c6758252806f 0x29ec4c28d0f04ae 0x27ac4f8886d14be) (w 0x143c2ad879713e6 0x4c0018ce70042 0x1ab40a84045947a 0x195432d840b0212))) (q (q (w 0x156c00287c10f2e 0x339c01081570a1e 0x12651e80130006 0x12400b835d006d) (w 0x289c0138721008a 0x4c50d832519ce 0x1e5c0ab80ed146a 0xc002855b147a)) (q (w 0x5ba00bca4713fa 0x1f9c01285af06ea 0x3b451a80170f7a 0x156c51e879702ae) (w 0x291c4fe8003000a 0xf7469c8a26804f 0x9643ba8d790aaa 0x22c68286a50e6e)))) (q (q (q (w 0x2340bb850303ae 0xdbc15d83c918f2 0xd7451082e10652 0x4c0e887c106a2) (w 0x1e5c0ab80ed146a 0xc002855b147a 0x133c00b8a4713fa 0x18a009c025004e)) (q (w 0x122c4a9887d07ce 0x94c19884c500fa 0x277c4bf88b512b2 0x364c3f6879b13ca) (w 0x8401387210026 0x1e5c01289fd0a1e 0x156c00287c1147a 0x291c0498a470006))) (q (q (w 0x220c2c38d628027 0x27d42ce888110f6 0x25544be898d006a 0x28f433287971196) (w 0x53c19282d513d2 0xc28787cd072a 0x255200bc0050f56 0xc0028257008e)) (q (w 0x223a010ca3d0f2e 0x27a41b38229001a 0x1db40d6890b11b6 0x84c6a188570886) (w 0x19744fa84cd098e 0x4c0028001004a 0xc94001855d0a1e 0x28f43328797085a))))) (q (q (q (q (w 0x21b402f8ea8804f 0x9c4aa895f065a 0xc28780051106 0xd651e8665064a) (w 0x131c2dc80bd00a9 0x21b4543898501ee 0xde2878997132a 0x257c35a886d00f5)) (q (w 0x1d8c6108f8b12aa 0xc2ae850f000a 0x19943cb842d064a 0x402c0134045947a) (w 0xda013c045006a 0x29c464a845b0816 0x1e5c0018005131a 0xa8201ac325147a))) (q (q (w 0x23644f482250d2a 0x350c429876d0dea 0x133426382130c02 0x1e5c012800513ea) (w 0xc0ab855d0a1e 0x28f40c58193064a 0x257c43686c2806f 0xda022c32512aa)) (q (w 0x9c0c580451842 0x143c5218a210042 0xc946738a27006a 0x28f43cb80ed146a) (w 0x29242ae8157000a 0xc25f8013007a 0x226464080168043 0x359c4f4840b00b2)))) (q (q (q (w 0x143c01087cd05aa 0x15743cb80ed146a 0x289c00287ab02ae 0xf450d832519ce) (w 0x28f400184bf0026 0x90452040179492 0x45128025002e 0x5e0098a43000a)) (q (w 0x1944194808d0a05 0x451280131486 0x1e5c0768a35004a 0x55c2ae8005147a) (w 0x28b400b8a490006 0xcc21240019faa 0x162fd80008007 0x22009c6bb13b5))) (q (q (w 0x22e200bc6831aca 0x30b404186c507b6 0x182c10e810b127a 0xa3c0b2832b1c8e) (w 0x23cc04e82450686 0x27644f089011572 0xb5401187ab0f82 0x862b18a21072a)) (q (w 0x9634786830461 0x2013c67d0001 0x1e64000403387de 0xde3d08000806b) (w 0x201ec19f0001 0x1e400040478daa 0x12e33d80008093 0x2029c08f0001)))))) (q (q (q (q (q (w 0x186400040558b56 0x16e30e800080b3 0x2031c6170001 0x1b84000406d8c2a) (w 0x20636b800080f3 0x2002c00507d5 0x19e4000408387ea 0x21e0d38000810b)) (q (w 0x2044c61b0001 0x2fdc000408b8d9e 0x24e6448000811f 0x2051cdd50001) (w 0x333c00040bf83aa 0x3366ee8000818f 0x2067c4d30001 0x38d400040d189b2))) (q (q (w 0x39e7a7800081b7 0x2076cfff0001 0x173c00040ef8c92 0x3e60fb800081e7) (w 0x207dc1bf0001 0xf6400040fd82f6 0x2be057800081ff 0x2081c42f0001)) (q (w 0xe7c00041099e52 0x43627380008217 0x2087c4330001 0x13b400041138a8a) (w 0x4761d88000822f 0x2091c2bd0001 0x1a140004125a092 0x4d625a80008257)))) (q (q (q (w 0x209cc5f90001 0xe0c000413b8c7e 0x4fe1468000827b 0x20a3c1e10001) (w 0x414000405780ae 0x5260d98000820b 0x20a5c4cb0001 0x77c000414f833a)) (q (w 0x54e278800082a3 0x20aac1ed0001 0x1084000416b8502 0x5ce1b1800082e3) (w 0x20bcc1a50001 0x1484000417b876e 0x62e1028000830b 0x20c6c5d50001))) (q (q (w 0x25c000419189aa 0x2a60548000812f 0x20c9c25d0001 0x7c400041958bda) (w 0x66631c8000832f 0x206cc0d90001 0x564000419d8c6a 0x2ae055800082b3)) (q (w 0x18da000c0990001 0x2666f5811d17da 0x5ca025c04b1481 0x1a2c000419f8d12) (w 0xaac08780e48003 0x6966d487188343 0x202c06380790895 0x22c0b440c780ae))))) (q (q (q (q (w 0x43c0f5408b823a 0xabc11a4169823a 0x112400a826304c2 0x69e7ea811d00b6) (w 0x32e08e810f0195 0x48e01b803d0245 0x36e17280db0011 0x4940d4c333019a)) (q (w 0x119c09841b3806a 0x1a4407f81ca8263 0x36c04741b787da 0x53a047c333006e) (w 0x4740c681850262 0x256479d40db83fe 0x27f43f8850f13be 0x1a941ea87c706ba))) (q (q (w 0x48c0448a21148e 0x49401b8193007a 0x290c3ca855b023a 0x4e2098cfd5145a) (w 0x289a0a7c1130196 0x28d40a78185993a 0x44c192823b1482 0x53e7ea8a2d1492)) (q (w 0x28b411d810d1469 0x6365248a1b1faa 0x6ee30586bb1d95 0x6744fe832517a5) (w 0x21b40c68a270042 0x53c1b2893b13ca 0x290c3ca855b1436 0x4c45008fd5145a)))) (q (q (q (w 0x4e400b81708043 0x117401b811d0292 0x44c1928a41030a 0x3f545168a1b1492) (w 0x60c11040179402 0x43451a84a70a02 0x28b42ad81b71482 0x4c401080171faa)) (q (w 0x1aec10641139486 0xe4c0b38a410c16 0x28b4286845d0ab6 0x1694084414f9faa) (w 0x103404880fb0d4e 0x42c348840f028e 0x11747ea811d07da 0x1f1c0a78a2082cf))) (q (q (w 0x289c0b38a410376 0xdc01080170226 0x1e542ad81311402 0x10c7ea8a2d1486) (w 0x290200bcfd5145a 0x156c32a810b0672 0x218a010cfd5145a 0x28b40868a350b16)) (q (w 0x286c52389fd1faa 0x61438a80170366 0x6cc4fe8a01064a 0x1c540038a41148e) (w 0x5c50d8fd5145a 0x3f540d9800e8227 0x2724396400f802e 0x289c2408669059a)))))))) (q (q (q (q (q (q (q (w 0x24378800b0292 0x14dc2878d650d4e 0xf944fe86a50146 0x291c52082990712) (w 0x474003819f0d12 0x15c01a8fd5145a 0x14e42bc400788ba 0x3b42808bd08263)) (q (w 0x35940b48fcb146a 0x5d448a8a5f018e 0x28b42ae8057023a 0x36c51282952042) (w 0x3c50d8a01000e 0x2abc0828131021e 0x44c22e80350292 0x31e7ea80170256))) (q (q (w 0x5c01a82f5022d 0x1bc0c540ed818e 0x28d435387b10de2 0x1ffc0b4853f1482) (w 0x23cc07680a3008e 0xc84489891914d6 0x2abc06383711442 0x15c01a811d0292)) (q (w 0xd7c0ae902108ba 0x1c06d8a25052a 0x5c50d81131402 0xd4c5204047801e) (w 0x11c51380010a1a 0x36c0ae835f052a 0x28040038a252042 0x5c089855d001e)))) (q (q (q (w 0x67ea8a2d1436 0x4741f685850235 0x51c048400788ba 0x1dcc08e83ed0b0a) (w 0x14c3a74007800e 0x3e34e8497099e 0xc0a001c3df0005 0xb5c0d680391a16)) (q (w 0x5f41ce89c4802f 0x1aa437a82c10082 0x296a01cc7c10882 0x9b200bc943002e) (w 0x1c24b80ff027a 0x1e1f6810b0b0a 0x1a3c2a7835707ed 0xf40448469000e))) (q (q (w 0x48c01b8125023a 0xd403c876a8083 0x37dc0cc404780ae 0x684260847f01ca) (w 0x32c2037ccfd0116 0xe288800300fe 0x2c07880b70155 0xbbc6c88121146a)) (q (w 0x22d41ea87ab06fe 0x2764480809d13ca 0x1f0409186a50fe2 0x290c2b4835d0f2a) (w 0x23c1ba8fd5145a 0xdc08e803d0112 0x64c5108395024a 0x1e65248a1b0e2a))))) (q (q (q (q (w 0xbac06e86a501f1 0x290402a810d06ca 0x290c7ea8a2d023a 0x43c38a807906d2) (w 0x1a9435d813880ff 0x2260868a350c8a 0x1f047ea8a2d00fe 0x1fe03c89fd1486)) (q (w 0x42c07782eb1f95 0x1ea045cfd5023a 0x26fc4f5832d0072 0x39e44ec83d71136) (w 0x1eac3f4864504ea 0x15a419287c10f2a 0x54201cc6690a22 0x22c52080391dc2))) (q (q (w 0x1114296807f144e 0x3f545168001023a 0x1e45008a431436 0x1ee38a836913fa) (w 0x125c05f813d0895 0x408e8a41103e 0x1c547ea8a2d0112 0x1e401b8a430f82)) (q (w 0x17f203fc07b13fa 0x124c04b84670ea6 0x42407d806d0036 0x474520881f0216) (w 0x2caa00dc0011faa 0x23ac36680a11a1e 0x257c4ad832d10da 0xec19284c512aa)))) (q (q (q (w 0xfe2036c6690a22 0x54401c87e916da 0x15a400d806d07aa 0x1ec03f8a270a22) (w 0x1c5450d8001023a 0x1f047ea8a2d0f2a 0x1e450080371486 0xfc47b407b93fa)) (q (w 0x28b40868a351826 0x27f41928a431faa 0xe5416a80791402 0xfe50d807b1442) (w 0x2f3c04f84010005 0x24cc05e89e509fa 0x166425b88f71136 0x167c02687f108b6))) (q (q (w 0x1a942b481b100ea 0x42c02a80fb0046 0x1e54000811d1482 0xc9401b8a430f82) (w 0x288403c8a011436 0xfc513851100f6 0x11147ea8a2d13fa 0xdc0bc81a68007)) (q (w 0x1bd455c8940809b 0x276423c8485049e 0xc8c6be819b1b3e 0x1f0401186bb0532) (w 0x290c510839505aa 0x47407740558cd2 0x1a9401c40759faa 0xc02a8375009a)))))) (q (q (q (q (q (w 0x1e5438a80010a5a 0xc947ea8a2d1486 0x1e45008a1b13fa 0xe01f8a2700f6) (w 0x1545a285310335 0xe5416a80230d76 0x1b2011ca431442 0x5c402d856907aa)) (q (w 0xc00d802302f2 0xc9403d803f144e 0x1c5450d811d13fa 0x3f545168a430f2a) (w 0x291c03c8a01006e 0x17fc05183888007 0x8e346801b80ae 0xe00087150006))) (q (q (w 0xc000868f0385 0xfe2cd82d08073 0xc347845d0d06 0x123c048404d8002) (w 0x4347803908e6 0x12bc35040558006 0x1a3c02a806d8ea6 0x4202ac0030002)) (q (w 0x160c1fe8a350be2 0x15fc236810280f3 0x1e4026803700aa 0x286c0018a4313fa) (w 0x1560008fd5145a 0x34c0c3871f02f1 0x28840a8805b06ba 0x2441c9846508c2)))) (q (q (q (w 0x290408e803908e6 0xc9401b868f000e 0x286c00180790ad2 0x3f5451685110002) (w 0x1b6347806c8073 0x5e414c859f0e35 0x119c0a8805b030e 0x1b401c857f08da)) (q (w 0x1e402a8a270a22 0x4744fe8325009a 0x290450d8fd5145a 0x280401b8a43000e) (w 0x291c00080030082 0xe67ea8a2d0086 0x33f402b845d007d 0x112c091806e807f))) (q (q (w 0x33f4023803f0146 0x600080030072 0xe04181a300b1 0xe624582070009) (w 0x3f54516841517e5 0x52c1b280370292 0xfe00082e10652 0x1aec28781b91469)) (q (w 0x2452089fd011a 0xd9401f81b7034a 0x28b46f583290296 0x52400082e11faa) (w 0x3f545168043006e 0x21c549403f9486 0x28d44ac81970083 0x30d420a802113be))))) (q (q (q (q (w 0x14343ca8029023a 0x52c1b28fd5145a 0x8600082e10652 0x29041588ac10c15) (w 0xca40a5802102ce 0x417080370052 0x290c01f8043144e 0x36fa010cfd5145a)) (q (w 0x41948deb1df2 0x14ec352812c807f 0x112c0d880091aca 0x125c05f813d01b2) (w 0x37ac08e8a41103e 0xa40e88fd5145a 0xfc000810f0042 0x3e2023c0370292))) (q (q (w 0x28d428c80cb09de 0x11c39086bb06fe 0x847ea8a2d13fa 0xca40a58365021e) (w 0x290c3e0800105c2 0xdfc51a4047948e 0x29044fe808d0d76 0x1f1c00381a50012)) (q (w 0xd9401f8a21008e 0x28b46f583290296 0x290c00082e11faa 0x10c01b81490042) (w 0xfa023cfd5145a 0xca401b8b99010e 0x25c035403f8002 0x3a7424e82cb0136)))) (q (q (q (w 0x14404c81c90ea6 0x45403a80871f96 0xa40e88deb0216 0xca40a580470042) (w 0x49a026c00105c2 0x27ac2428e271202 0x5fc4ec875f07ae 0x39e41cb8d7d1b3a)) (q (w 0x19a45a3895d04ea 0x13452086bb0532 0x1e5401489fd0a22 0x28b42b48047144e) (w 0xca40a583651faa 0xfc510800105c2 0x1365238a430f82 0x62415a86f71181))) (q (q (w 0x1f440fa8bff0ed2 0x35bc31e8c1b13ea 0x19a414c85110076 0x279446a88b513b2) (w 0x1aec3f889df12b2 0x1f1c1b287950ad2 0x27f405a81a480a3 0x56c167807700a2)) (q (w 0x7242258753089a 0x346c1ab8a410356 0x13400380250d1e 0xca40a5803f1442) (w 0x7447ea8a2d1bd6 0x290c00082e10052 0x10c0238a270042 0x10a003cfd5145a))))))) (q (q (q (q (q (q (w 0x3f5451680370152 0xb2000c0070002 0x2794535886d1e66 0x1ebc19281b513b2) (w 0x21400740078002 0x867588000801f 0x192014cd670001 0x4542f184730a32)) (q (w 0x2484002402d892e 0x35bc227805d00ce 0x22d406782530662 0xf544bf89eb1202) (w 0x5fc3cd89d913ca 0x158c6a68d91158a 0xd74287879502ae 0x286c5168a210f8e))) (q (q (w 0x9c0c9833313fa 0x167ea84db0826 0x1a403883ab0185 0x564029800304c6) (w 0x404280f3099e 0x95c1a68f748007 0x29ec73c89ed018a 0x266c4ce886d14be)) (q (w 0x143c3ca85631346 0x1146dc403f8f82 0x1be401f81af0c56 0x1ebc0ab80e10cbe) (w 0x143c3ca81b5064a 0xdd4001403f8002 0x1142001c03702f2 0x17c45a8bb30222)))) (q (q (q (w 0x1db4255858f205a 0x2b1447b889b13ca 0x1e6c3f68ec102fe 0xfc520800306ca) (w 0xc940ab85630f82 0xe000850f0f2a 0x124131808300d1 0x133c068805302b2)) (q (w 0xdd40bc80850d22 0x34379862a807f 0x1e6c4f187691336 0x158c1ae8d4d1832) (w 0x5c2006c0010a1e 0x1abc1e281d70b4a 0x29c36984230d46 0xb8c0a98393026e))) (q (q (w 0x290432f800d1442 0x43398375007e 0x17bc13c8632801b 0x214c3fa834b080a) (w 0x25cc4b88975125a 0x3dc0628e1f0266 0x25fc7a4805f1b5e 0x5fc47b899b1136)) (q (w 0xc00683650f36 0x1ebc0ab84db0826 0x28b428781b5064a 0x27f450d8a010002) (w 0x62001cfd5000a 0xb841948027007a 0x17403e8038800b 0xaa419884c50522))))) (q (q (q (q (w 0x277c4bf88b512b2 0x160461a879b13ca 0x143c3ca83650ac6 0x114c338400d8002) (w 0x25fc4ec865f209e 0x353460c8a411336 0x5dc1e886910f36 0x2c0e6807104fe)) (q (w 0x15541768a210176 0x3463c8d1b011a 0x55c18c8a2d0a1e 0x52c1b287bd05f6) (w 0x27f4000832905c2 0x104c0018fd5000a 0x1a9403140039486 0x272c1bf85e5000b))) (q (q (w 0xb541ae87c712aa 0x28843ca8011094e 0x27f45168a350632 0x9c01e81931faa) (w 0xdc001856703a2 0x1ac41bf400b8002 0x28843e384530ece 0x184083869103ce)) (q (w 0xcc408f8a4100ba 0x52c1b2815f0562 0x16cc50d832905c2 0x257c4ac88b513be) (w 0x55c3ca801112aa 0x27f45168a01146a 0xc2b1800b1faa 0xe5238a430002)))) (q (q (q (w 0xc9c005c2870755 0x401b813b01ce 0x7413e8108801b 0x146414e8b7f0e9e) (w 0xc4a00cc085092e 0xb40a18a1b0652 0x111c224857f0cde 0x2dfc17287530756)) (q (w 0x3e43a28961056e 0x44352895502d6 0xd9400c8a3501ba 0x3c24b8085001a) (w 0x27f40018a41103e 0x360008fd5145a 0x13ac1ba8027011d 0x3a200ec03702f2))) (q (q (w 0x29c40758f211982 0xb600081b50cbe 0x1e0c3f180fd0895 0x8bc00f8009014e) (w 0xdd41e2825b04c6 0x17da004c17902a6 0xf3c00fc7530786 0x240bc837502a6)) (q (w 0x1cc423a829c8073 0x2401c8289057e 0x26f44ec87e90d4a 0x1be43e08519005a) (w 0x28040148a210cbe 0x5e42758a1b003a 0x2552014c001006e 0x28d400880c901d6)))))) (q (q (q (q (q (w 0x286c00e8a010052 0xdc001817909d6 0x4600085690f2a 0xc640c982b31441) (w 0x41b285811402 0xb61928a1a8053 0x7400884eb1402 0x1e54006802902f2)) (q (w 0xdc7ea89fd145a 0xbb422a8744801b 0x30642d38a210d4a 0x6451a816d094e) (w 0x29040078497010a 0xc006868f145a 0x6d43aa400f9faa 0x197c3f88a1b13b2))) (q (q (w 0xa1c50081511a36 0x108c0aa8033017a 0x19d404886f109ee 0xd743e387830f0a) (w 0xb0c51080d70d42 0x1e5428c83fd0ce6 0xc3478a2d0ad2 0x3c3908fd5001a)) (q (w 0x1e450d40118002 0xb8c1b4820b0472 0x346c01640198d1e 0x108c0aa82871402) (w 0x1a843c186750122 0xff4339801101ae 0x344fe80030d1e 0x46000800f0e42)))) (q (q (q (w 0x28d428284a718e1 0x28841ae87c70022 0x27f400787210032 0x3f540068a2d0ad2) (w 0xe5218a470006 0x6bc2de8d9b0541 0x55c538812f065a 0x2882006c0010cbe)) (q (w 0x740048a010a8e 0x4fc520817b02e6 0x6a2004c0010006 0x3e0018035004e) (w 0x1cac06086ab14b5 0x3dc69185510ac2 0x232c4be89bd1b5e 0xc9400682991132))) (q (q (w 0x240078a010cbe 0x143c50d81570aba 0x290437c8fd5145a 0x260008003027e) (w 0x2a4c51a8df90061 0x2945d18a210f9a 0x21c7e581570aba 0x1be400483290ca2)) (q (w 0x4fc520837700ae 0x47ea8a2d0006 0x14dc08c8a008013 0x82c0518a1b001e) (w 0x24344838907ca 0xddc4fe8fd5145a 0x8c000800300ae 0x28d2001ca470006))))) (q (q (q (q (w 0x120c0b040099de2 0x3e040874a801b 0x464f088f31c41 0x29c42838f9909d1) (w 0x4201858b12c2 0x760018a268033 0x52c13182e502c5 0x5e41ba8053099e)) (q (w 0x59481d82a8804f 0x240c4c289ed048a 0xd9447b88fd11f2 0x158c1ca8adb05aa) (w 0x40ab87a70f82 0x13f43be81908053 0x2f427a852b026a 0x2b6c2c1802913f6))) (q (q (w 0x6ac51080e3072a 0xf40c9804b01ce 0x1f043d380030746 0x40ab831b0ac6) (w 0x9c5008a1b13fa 0x9e0a6801d1482 0x3f542958e111469 0xe8c0a587810f1a)) (q (w 0x9c778814d0006 0x42014c001003a 0x9c01482210d76 0x291c000801d0ac6) (w 0x226c46680ac8023 0x9e000866111ee 0x3423b8551159d 0x1bfc381856302ae)))) (q (q (q (w 0x1e24708400d8002 0x14ac00a809300b6 0x133c51a82631faa 0x286c520858d00a6) (w 0xe8c0bc83751492 0x400880370006 0x30d40068a9e802b 0x2ae453d89850252)) (q (w 0x232c46688d314e2 0x158c33087c10f4e 0x1fba006c0010a26 0x19ac0c78243000e) (w 0x144c006837d04ce 0x286c4fe81b5064a 0x4400e801506ca 0x164a003c0010ac6))) (q (q (w 0x292450d8157064a 0x1c2b18011003a 0x2c0004007948e 0x39c16380af009e) (w 0xf4199804b032a 0xc520869d1402 0x12b2005c007006e 0x844f58a7b1a9a)) (q (w 0x28040c98a211436 0x402005ca470016 0x5e426783cb003e 0x912006c37500a6) (w 0x191c1ae88f71206 0x96c10a800d1442 0xdd45208053099e 0x36000881f02f2))))))))) (q (q (q (q (q (q (w 0x28b4288879b004d 0xc51383651faa 0x2c50d89fd001a 0x5a003ca47000e) (w 0xe0431e8d310d52 0x297c53d8e7912ca 0x266c43688ff11aa 0x15a42f286411346)) (q (w 0x3f5451680ef0a22 0x29241cc83250076 0x7443e087a70006 0x7432f86f90e42) (w 0x36000800b000e 0x272446a837d13f9 0x5e435d82990e56 0x1be400e800d030e))) (q (q (w 0x400580070cbe 0x2902003ca471436 0x2e0038a43027e 0x16a006c0071485) (w 0x3343c582e505d2 0x23cc71086a5001a 0x2c01b802113de 0x740c98a21007a)) (q (w 0x290a006c0011402 0x1c00680118046 0xc9464e84ac801b 0x34008801d13fa) (w 0x291c50d800b000e 0x2bc61c83d0800f 0x1a440018333058e 0xff434786a08017)))) (q (q (q (w 0x1cc707400d800e 0x1e1433a84fd0846 0x1c33980030746 0x35cc25640118002) (w 0x1a444fe8a41144e 0x64c51080070006 0x1a7c0e740159402 0x12c07382c7012a)) (q (w 0x27f451380131482 0x28841ae80150a9e 0xc500814d0326 0x16a2009c001000e) (w 0x334c252876d0ed2 0x226444d867314be 0x3a645e9852b146a 0x289c4fe8661064a))) (q (q (w 0x4c0da80070006 0x47ea8a2d0f2a 0x28c3c080b08027 0x15c1c483e5019a) (w 0x5600381411486 0x28d405186730161 0x3a6402b838907ca 0xc4fe8a43144e)) (q (w 0x5450080070282 0x4e00980158002 0x2f427e878501ad 0x144451082d51bd2) (w 0xff43398a2d0586 0xec74c8a3501aa 0x2c50081b5064a 0x4c34787af0746))))) (q (q (q (q (w 0xc51389fd000e 0x4406b40178002 0x1c34783fd001a 0x340158a34801b) (w 0x28841b286bb0f8e 0x4c34781930a9e 0x5c52089fd000e 0x3f2c0028c1a801b)) (q (w 0x13f43c484a50972 0x1f1c1ae8de9017a 0x14442b48a2105aa 0xff43398a2d0586) (w 0xec74c8a3501aa 0x28041cc81b5064a 0x27f45138017001a 0x1ebc01b80030746))) (q (q (w 0x400380130d1e 0x165238a1b002a 0x1e546388271038d 0x1ef47ea8a2d0a56) (w 0xbec18c803b0746 0x644be40078a26 0x102006ca350062 0x1a008c0050652)) (q (w 0x289c1b285630f82 0xb84194814b0006 0x34000800513fa 0xc643d383290ac6) (w 0xc513851305f6 0x400289fd02ae 0x29040088008800f 0x1c521813f0ca2)))) (q (q (q (w 0x40028003144e 0x29043ca8580800f 0xb84194814b145a 0x1a004c001000a) (w 0x1c40e64007948e 0x31e45bf83d102ee 0xc640e885171a36 0x1834520869105f6)) (q (w 0xb84194814b13fa 0x1c0028003144e 0x226407a400d8002 0xec0068a350c4a) (w 0x289c80e851302ae 0xbec001831913fa 0xc5c05e8d1b0356 0x1c28b82e10652))) (q (q (w 0x82a006c001000a 0x34521814106ee 0x1e5238007000a 0x2302006c1811469) (w 0x114c52d86ff0d62 0xf7c1eb89d917fe 0x35340bf87690956 0xd943e08ec11b22)) (q (w 0x52c7ea8a2d0002 0x7417d831905c2 0x1419484df1442 0x160c0064011800e) (w 0xa6414982dd0806 0xe8c0048a410d76 0xb84194814b0006 0xc6433087c1000e)))))) (q (q (q (w 0x26000800505f6 0x2400885110959 0x52c00e836513fa 0x2600282e10652) (w 0x19d42e4800f0895 0x1a7c0ad80b90d42 0x1c012868f056e 0x2c0e680050652)) (q (w 0x145c19482e1062a 0x56a005c001000a 0x2cc66c80df0abe 0xb8419483170296) (w 0x35400580050a2e 0x400380030746 0x360048005028a 0x1a8433a82870845))) (q (q (w 0x3e00083fd01ae 0x28d4288866d06fd 0x28b435d89fd144e 0x52c001800d1482) (w 0xc5c05e816f06a2 0xc54005800f0356 0x1a3c19482e10a2e 0x40038009000a)) (q (w 0x1a345214001948e 0x6a001c0070002 0x40018a43000e 0x524802f144a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h60 h64 h74 h81 h90 h95 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2459797 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3204,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1000,(R (R Z3996 u60 60) u124 124),Z1000,Z1000⟩,Z1765,Z2559⟩,⟨⟨(R u7 Z340 7),Z3384,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1165 71),Z2028,(R Z2694 u124 124)⟩,⟨⟨(R u74 Z583 74),Z3589,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1362,Z2224,Z2821⟩,⟨⟨(R u1 Z823 1),Z3760,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1555,(R Z2381 u78 78),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3237,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,(R (R Z4062 u60 60) u124 124),Z1038,Z1038⟩,Z1837,Z2594⟩,⟨⟨(R Z410 u10 10),Z3437,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1199,(R Z2060 u103 103),(R u101 Z2742 101)⟩,⟨⟨(R u14 (R Z678 u10 10) 14),Z3632,(R u14 (R Z678 u10 10) 14),(R u14 (R Z678 u10 10) 14)⟩,Z1399,Z2262,Z2859⟩,⟨⟨Z906,Z3791,Z906,Z906⟩,Z1578,Z2415,(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨⟨Z179,Z3305,Z179,Z179⟩,⟨Z1088,(R (R Z4162 u60 60) u124 124),Z1088,Z1088⟩,(R u37 Z1885 37),Z2637⟩,⟨⟨Z496,Z3486,Z496,Z496⟩,Z1223,Z2128,Z2771⟩,⟨⟨(R u71 Z746 71),Z3666,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1469,(R u101 Z2316 101),Z2901⟩,⟨⟨(R Z943 u3 3),Z3828,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1644,Z2463,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3332,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1127,(R u101 Z1932 101),Z2657⟩,⟨⟨Z538,Z3528,Z538,Z538⟩,(R u121 (R u90 Z1265 90) 121),Z2188,Z2796⟩,⟨⟨Z776,Z3716,Z776,Z776⟩,Z1515,(R u14 Z2344 14),(R u57 Z2922 57)⟩,⟨⟨Z980,Z3877,Z980,Z980⟩,Z1728,Z2486,(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3208,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1017,Z4010,Z1017,Z1017⟩,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2564⟩,⟨⟨Z360,Z3390,Z360,Z360⟩,Z1182,(R Z2033 u39 39),(R Z2699 u124 124)⟩,⟨⟨(R u14 Z602 14),Z3596,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1366,Z2230,Z2833⟩,⟨⟨Z865,Z3764,Z865,Z865⟩,Z1559,Z2386,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3259 u95 95),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1047 u5 5),Z4132,(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z1844,Z2615⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3446,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1203,(R u57 Z2070 57),Z2755⟩,⟨⟨(R u7 Z714 7),Z3642,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u90 Z1421 90),(R Z2274 u124 124),(R Z2880 u64 64)⟩,⟨⟨(R Z913 u81 81),Z3803,(R Z913 u81 81),(R Z913 u81 81)⟩,Z1608,(R Z2430 u103 103),(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z186,(R Z3313 u124 124),Z186,Z186⟩,Z1094,(R u101 Z1901 101),Z2641⟩,⟨⟨Z503,Z3506,Z503,Z503⟩,Z1227,(R Z2141 u10 10),Z2780⟩,⟨⟨(R u14 Z759 14),Z3675,(R u14 Z759 14),(R u14 Z759 14)⟩,(R Z1496 u95 95),Z2325,Z2908⟩,⟨⟨Z961,Z3832,Z961,Z961⟩,(R Z1653 u95 95),Z2470,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3337,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u7 Z1135 7),(R u101 Z1937 101),Z2666⟩,⟨⟨Z552,Z3536,Z552,Z552⟩,(R u121 Z1277 121),Z2195,Z2800⟩,⟨⟨Z791,Z3722,Z791,Z791⟩,(R u90 Z1527 90),(R u14 Z2348 14),(R u57 Z2926 57)⟩,⟨⟨Z987,Z3881,Z987,Z987⟩,(R Z1734 u33 33),(R u57 Z2493 57),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3225,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1021,Z4016,Z1021,Z1021⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2568⟩,⟨⟨(R u71 Z365 71),Z3408,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1189,Z2049,(R u37 Z2712 37)⟩,⟨⟨(R Z625 u5 5),Z3613,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1387,Z2238,Z2839⟩,⟨⟨Z877,Z3778,Z877,Z877⟩,Z1564,Z2394,Z2946⟩⟩,⟨⟨⟨Z156,(R Z3263 u95 95),Z156,Z156⟩,⟨(R (R Z1070 u69 69) u81 81),Z4142,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z1853,Z2619⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3454,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1212,(R u121 Z2093 121),Z2762⟩,⟨⟨(R u7 Z722 7),Z3652,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1426,(R u37 Z2291 37),(R Z2884 u64 64)⟩,⟨⟨Z922,Z3816,Z922,Z922⟩,Z1617,Z2437,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3319,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1102,(R u37 Z1907 37),Z2645⟩,⟨⟨(R Z519 u3 3),Z3512,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1233,(R u74 Z2150 74),Z2786⟩,⟨⟨Z768,Z3694,Z768,Z768⟩,Z1500,(R u14 Z2333 14),(R u57 Z2914 57)⟩,⟨⟨Z970,Z3854,Z970,Z970⟩,(R Z1657 u95 95),Z2474,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3352,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1143 7),(R u101 Z1941 101),Z2677⟩,⟨⟨Z565,Z3555,Z565,Z565⟩,(R u90 Z1327 90),Z2214,Z2806⟩,⟨⟨Z803,Z3752,Z803,Z803⟩,(R u90 Z1533 90),Z2366,(R u121 Z2930 121)⟩,⟨⟨Z991,Z3885,Z991,Z991⟩,Z1751,(R Z2511 u33 33),Z3183⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3233 u64 64),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1028,Z4046,Z1028,Z1028⟩,Z1825,Z2590⟩,⟨⟨(R u71 Z370 71),Z3432,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1195,Z2055,(R u101 Z2732 101)⟩,⟨⟨(R u14 Z654 14),Z3617,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1391,Z2254,Z2850⟩,⟨⟨Z902,Z3784,Z902,Z902⟩,Z1569,Z2409,(R u121 Z2977 121)⟩⟩,⟨⟨⟨Z160,Z3298,Z160,Z160⟩,⟨Z1077,(R (R Z4150 u60 60) u124 124),Z1077,Z1077⟩,Z1867,Z2627⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3477,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1219,(R u121 Z2106 121),Z2767⟩,⟨⟨(R u71 Z733 71),Z3660,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1445 u124 124),(R u101 Z2307 101),Z2888⟩,⟨⟨Z932,Z3824,Z932,Z932⟩,(R Z1629 u64 64),(R Z2458 u64 64),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3325,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1123,(R u37 Z1911 37),Z2650⟩,⟨⟨Z529,Z3521,Z529,Z529⟩,(R u57 Z1251 57),Z2164,Z2792⟩,⟨⟨(R u14 Z772 14),Z3710,(R u14 Z772 14),(R u14 Z772 14)⟩,(R u14 Z1508 14),Z2340,(R u57 Z2918 57)⟩,⟨⟨Z975,Z3873,Z975,Z975⟩,Z1724,Z2482,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3373,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1149 7),Z2023,Z2685⟩,⟨⟨(R Z570 u10 10),Z3575,(R Z570 u10 10),(R Z570 u10 10)⟩,(R u90 Z1336 90),Z2220,Z2811⟩,⟨⟨(R Z807 u78 78),Z3756,(R Z807 u78 78),(R Z807 u78 78)⟩,Z1541,(R Z2377 u78 78),(R u121 Z2934 121)⟩,⟨⟨Z995,Z3952,Z995,Z995⟩,Z1757,(R (R Z2537 u81 81) u97 97),Z3188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3205,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,Z4001,Z1002,Z1002⟩,Z1773,Z2560⟩,⟨⟨(R u7 Z341 7),Z3385,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1167 71),Z2029,(R Z2695 u124 124)⟩,⟨⟨(R u74 Z587 74),Z3591,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1363,Z2225,Z2824⟩,⟨⟨(R u1 Z825 1),Z3761,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1556,Z2382,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3239,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,Z4063,Z1041,Z1041⟩,Z1839,Z2600⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3439,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1200,(R Z2061 u103 103),Z2748⟩,⟨⟨Z705,Z3633,Z705,Z705⟩,Z1400,Z2267,Z2862⟩,⟨⟨(R u90 Z907 90),Z3792,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1579,Z2418,(R u121 (R u90 Z2982 90) 121)⟩⟩,⟨⟨⟨Z181,Z3306,Z181,Z181⟩,⟨Z1089,(R (R Z4165 u60 60) u124 124),Z1089,Z1089⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2638⟩,⟨⟨Z497,Z3500,Z497,Z497⟩,Z1224,Z2138,Z2772⟩,⟨⟨(R u71 Z749 71),Z3668,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1470,(R u101 Z2317 101),Z2903⟩,⟨⟨Z948,Z3829,Z948,Z948⟩,Z1649,Z2464,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3333,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1128,(R u101 Z1933 101),Z2659⟩,⟨⟨(R Z540 u67 67),Z3530,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u121 (R u90 Z1268 90) 121),Z2191,Z2797⟩,⟨⟨Z777,Z3718,Z777,Z777⟩,(R u14 Z1516 14),(R u14 Z2345 14),(R u57 Z2923 57)⟩,⟨⟨Z982,Z3878,Z982,Z982⟩,Z1729,Z2487,(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3209,Z35,Z35⟩,⟨Z1018,Z4013,Z1018,Z1018⟩,Z1799,Z2565⟩,⟨⟨(R u71 Z362 71),Z3395,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1183,(R Z2034 u39 39),Z2700⟩,⟨⟨(R u14 Z605 14),Z3602,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1367,Z2232,Z2834⟩,⟨⟨Z868,Z3773,Z868,Z868⟩,Z1560,Z2388,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z141,(R Z3260 u95 95),Z141,Z141⟩,⟨(R Z1049 u5 5),Z4133,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1846,Z2616⟩,⟨⟨(R u65 Z424 65),Z3449,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1205,(R u57 Z2074 57),Z2757⟩,⟨⟨(R u7 Z716 7),Z3644,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u90 Z1422 90),(R Z2275 u124 124),(R Z2881 u64 64)⟩,⟨⟨Z917,Z3806,Z917,Z917⟩,Z1609,(R Z2432 u103 103),(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z187,(R Z3315 u124 124),Z187,Z187⟩,Z1095,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2642⟩,⟨⟨Z509,Z3508,Z509,Z509⟩,Z1228,(R Z2142 u10 10),Z2781⟩,⟨⟨(R u14 Z761 14),Z3689,(R u14 Z761 14),(R u14 Z761 14)⟩,(R Z1497 u95 95),Z2329,Z2909⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z3833,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,(R Z1654 u95 95),Z2471,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z3338,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u7 Z1137 7),(R u101 Z1938 101),(R Z2668 u60 60)⟩,⟨⟨Z554,Z3540,Z554,Z554⟩,(R u121 Z1280 121),Z2196,Z2802⟩,⟨⟨Z794,Z3724,Z794,Z794⟩,Z1528,Z2356,(R u57 Z2927 57)⟩,⟨⟨Z988,Z3882,Z988,Z988⟩,(R Z1735 u33 33),(R u57 Z2497 57),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3230,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1022,Z4038,Z1022,Z1022⟩,Z1818,Z2574⟩,⟨⟨(R u71 Z366 71),Z3425,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1191,Z2051,(R u37 Z2716 37)⟩,⟨⟨Z644,Z3614,Z644,Z644⟩,(R Z1388 u95 95),Z2241,Z2841⟩,⟨⟨Z880,Z3780,Z880,Z880⟩,Z1565,Z2401,(R u57 Z2951 57)⟩⟩,⟨⟨⟨Z157,Z3292,Z157,Z157⟩,⟨(R (R Z1072 u69 69) u81 81),Z4143,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z1854,Z2620⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3456,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1213,(R u121 Z2096 121),Z2764⟩,⟨⟨(R u7 Z723 7),Z3653,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u90 Z1431 90),(R u37 Z2294 37),(R Z2885 u64 64)⟩,⟨⟨Z924,Z3820,Z924,Z924⟩,Z1618,Z2444,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z247,Z3321,Z247,Z247⟩,Z1103,(R u37 Z1908 37),Z2646⟩,⟨⟨Z522,Z3514,Z522,Z522⟩,Z1235,(R u74 Z2156 74),Z2788⟩,⟨⟨(R u14 Z769 14),Z3696,(R u14 Z769 14),(R u14 Z769 14)⟩,Z1502,Z2335,(R u57 Z2915 57)⟩,⟨⟨Z971,Z3861,Z971,Z971⟩,Z1658,Z2476,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3353,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1145 7),Z1957,Z2679⟩,⟨⟨(R Z567 u10 10),Z3557,(R Z567 u10 10),(R Z567 u10 10)⟩,(R u90 (R u74 Z1328 74) 90),Z2217,Z2807⟩,⟨⟨Z804,Z3753,Z804,Z804⟩,Z1535,Z2367,(R u121 Z2931 121)⟩,⟨⟨Z992,Z3886,Z992,Z992⟩,Z1752,(R u121 Z2516 121),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z3234 u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R (R Z4047 u60 60) u124 124),Z1030,Z1030⟩,Z1831,Z2591⟩,⟨⟨Z386,Z3433,Z386,Z386⟩,Z1196,Z2056,(R u101 Z2734 101)⟩,⟨⟨(R u14 (R Z673 u10 10) 14),Z3618,(R u14 (R Z673 u10 10) 14),(R u14 (R Z673 u10 10) 14)⟩,(R Z1392 u95 95),Z2256,(R Z2855 u103 103)⟩,⟨⟨Z903,Z3786,Z903,Z903⟩,Z1571,Z2411,(R u121 Z2978 121)⟩⟩,⟨⟨⟨Z161,Z3299,Z161,Z161⟩,⟨Z1079,Z4152,Z1079,Z1079⟩,Z1868,Z2630⟩,⟨⟨(R (R u74 Z488 74) u78 78),Z3479,(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,Z1220,(R u121 Z2109 121),Z2768⟩,⟨⟨(R u71 Z736 71),Z3661,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1447,(R u101 Z2310 101),Z2889⟩,⟨⟨Z935,Z3825,Z935,Z935⟩,(R Z1630 u64 64),(R Z2460 u64 64),(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z263,Z3327,Z263,Z263⟩,Z1124,(R u37 Z1912 37),Z2651⟩,⟨⟨Z531,Z3524,Z531,Z531⟩,(R u57 Z1253 57),Z2170,Z2793⟩,⟨⟨(R u14 Z773 14),Z3712,(R u14 Z773 14),(R u14 Z773 14)⟩,Z1509,Z2341,(R u57 Z2919 57)⟩,⟨⟨Z976,Z3874,Z976,Z976⟩,Z1725,Z2483,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3375,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1151,Z2025,Z2686⟩,⟨⟨Z571,Z3577,Z571,Z571⟩,Z1341,Z2221,Z2813⟩,⟨⟨(R Z810 u78 78),Z3757,(R Z810 u78 78),(R Z810 u78 78)⟩,(R u90 Z1544 90),(R Z2378 u78 78),(R u121 Z2935 121)⟩,⟨⟨Z996,Z3953,Z996,Z996⟩,Z1758,Z2541,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3206,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z1003,Z4005,Z1003,Z1003⟩,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2562⟩,⟨⟨(R u7 Z343 7),Z3386,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1171 71),Z2030,(R Z2697 u124 124)⟩,⟨⟨Z597,Z3593,Z597,Z597⟩,Z1364,Z2227,(R Z2829 u39 39)⟩,⟨⟨Z833,Z3762,Z833,Z833⟩,Z1557,Z2383,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3245,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1044 u5 5),(R (R Z4076 u60 60) u124 124),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z1842,Z2601⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3443,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1201,Z2064,Z2753⟩,⟨⟨(R u7 Z710 7),Z3635,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1402,(R Z2272 u124 124),Z2869⟩,⟨⟨(R u90 Z908 90),Z3795,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1606,Z2420,Z2999⟩⟩,⟨⟨⟨Z183,Z3310,Z183,Z183⟩,⟨Z1091,(R (R Z4166 u60 60) u124 124),Z1091,Z1091⟩,(R u101 Z1891 101),Z2639⟩,⟨⟨Z499,Z3501,Z499,Z499⟩,Z1225,(R Z2139 u10 10),Z2773⟩,⟨⟨(R Z754 u95 95),Z3670,(R Z754 u95 95),(R Z754 u95 95)⟩,(R Z1494 u95 95),(R u101 Z2320 101),Z2906⟩,⟨⟨Z950,Z3830,Z950,Z950⟩,Z1650,Z2465,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z285,Z3335,Z285,Z285⟩,Z1129,(R u101 Z1934 101),Z2660⟩,⟨⟨(R Z541 u67 67),Z3531,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u121 (R u90 Z1271 90) 121),Z2193,Z2798⟩,⟨⟨Z778,Z3719,Z778,Z778⟩,(R u14 Z1520 14),Z2346,(R u57 Z2924 57)⟩,⟨⟨Z985,Z3879,Z985,Z985⟩,Z1730,Z2488,Z3155⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3210,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1019,(R (R Z4014 u60 60) u124 124),Z1019,Z1019⟩,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2566⟩,⟨⟨(R u71 Z363 71),Z3397,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1184,(R Z2035 u39 39),(R u37 Z2703 37)⟩,⟨⟨(R u14 Z609 14),Z3610,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1375,Z2234,Z2836⟩,⟨⟨Z871,Z3775,Z871,Z871⟩,Z1562,Z2389,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z152,(R Z3261 u95 95),Z152,Z152⟩,⟨Z1051,(R (R Z4137 u60 60) u124 124),Z1051,Z1051⟩,Z1849,Z2617⟩,⟨⟨(R u65 Z428 65),Z3451,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1206,(R u57 Z2076 57),Z2758⟩,⟨⟨(R u7 Z719 7),Z3645,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u90 Z1423 90),Z2276,Z2882⟩,⟨⟨Z919,Z3808,Z919,Z919⟩,Z1611,(R Z2434 u103 103),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z3316 u124 124),(R Z188 u67 67),(R Z188 u67 67)⟩,Z1098,Z1905,Z2643⟩,⟨⟨Z512,Z3509,Z512,Z512⟩,Z1229,(R Z2143 u10 10),Z2783⟩,⟨⟨Z764,Z3690,Z764,Z764⟩,Z1498,Z2330,Z2910⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z3835,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,(R Z1655 u95 95),Z2472,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3339,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u7 Z1139 7),(R u101 Z1939 101),Z2674⟩,⟨⟨Z555,Z3545,Z555,Z555⟩,(R u90 Z1315 90),Z2200,Z2803⟩,⟨⟨Z801,Z3733,Z801,Z801⟩,Z1530,Z2358,(R u57 Z2928 57)⟩,⟨⟨Z989,Z3883,Z989,Z989⟩,Z1749,(R u57 Z2499 57),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3231,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z4042,Z1023,Z1023⟩,Z1819,Z2588⟩,⟨⟨(R u71 Z367 71),Z3427,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1193,Z2053,Z2722⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z3615,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,(R Z1389 u95 95),Z2250,Z2843⟩,⟨⟨Z883,Z3782,Z883,Z883⟩,Z1566,(R Z2404 u39 39),(R u57 Z2952 57)⟩⟩,⟨⟨⟨Z158,Z3293,Z158,Z158⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z4144 u60 60) u124 124),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,Z1865,Z2621⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z3458,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1215,(R u121 Z2100 121),Z2765⟩,⟨⟨(R u7 Z725 7),Z3654,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u90 Z1432 90),Z2299,Z2886⟩,⟨⟨Z926,Z3821,Z926,Z926⟩,Z1627,(R Z2456 u64 64),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u14 Z258 14),Z3322,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1113,(R u37 Z1909 37),Z2647⟩,⟨⟨Z525,Z3515,Z525,Z525⟩,(R u57 Z1248 57),(R u74 Z2158 74),Z2790⟩,⟨⟨(R u14 Z770 14),Z3707,(R u14 Z770 14),(R u14 Z770 14)⟩,(R u14 Z1503 14),(R u14 Z2336 14),(R u57 Z2916 57)⟩,⟨⟨Z973,Z3866,Z973,Z973⟩,Z1712,Z2478,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3359,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u7 Z1146 7),Z2011,Z2680⟩,⟨⟨(R Z568 u10 10),Z3572,(R Z568 u10 10),(R Z568 u10 10)⟩,(R u90 (R u74 Z1331 74) 90),Z2218,Z2808⟩,⟨⟨(R Z805 u78 78),Z3754,(R Z805 u78 78),(R Z805 u78 78)⟩,(R u90 Z1537 90),Z2369,(R u121 Z2932 121)⟩,⟨⟨Z993,Z3940,Z993,Z993⟩,Z1754,(R u121 Z2519 121),Z3186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3235 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,Z4053,Z1032,Z1032⟩,Z1834,Z2592⟩,⟨⟨Z387,Z3434,Z387,Z387⟩,Z1197,Z2057,(R u101 Z2736 101)⟩,⟨⟨(R u14 (R Z674 u10 10) 14),Z3619,(R u14 (R Z674 u10 10) 14),(R u14 (R Z674 u10 10) 14)⟩,(R Z1393 u95 95),Z2258,(R Z2856 u103 103)⟩,⟨⟨(R u90 Z904 90),Z3787,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1572,Z2412,(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3300,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1083,(R (R Z4155 u60 60) u124 124),Z1083,Z1083⟩,Z1869,Z2633⟩,⟨⟨Z493,Z3483,Z493,Z493⟩,Z1221,(R Z2112 u97 97),Z2769⟩,⟨⟨(R u71 Z740 71),Z3663,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1459,(R u101 Z2311 101),Z2890⟩,⟨⟨(R Z938 u3 3),Z3826,(R Z938 u3 3),(R Z938 u3 3)⟩,(R Z1631 u64 64),(R Z2461 u64 64),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3328,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1125,(R u37 Z1915 37),Z2653⟩,⟨⟨Z532,Z3525,Z532,Z532⟩,(R u57 Z1254 57),Z2175,Z2794⟩,⟨⟨(R u14 Z774 14),Z3713,(R u14 Z774 14),(R u14 Z774 14)⟩,(R u14 Z1510 14),(R u14 Z2342 14),(R u57 Z2920 57)⟩,⟨⟨Z977,Z3875,Z977,Z977⟩,Z1726,Z2484,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3380,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1158 71),Z2026,Z2689⟩,⟨⟨(R Z572 u10 10),Z3578,(R Z572 u10 10),(R Z572 u10 10)⟩,Z1346,Z2222,Z2815⟩,⟨⟨(R u1 Z814 1),Z3758,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1550 u78 78),(R Z2379 u78 78),(R u121 Z2936 121)⟩,⟨⟨Z997,(R (R Z3957 u60 60) u124 124),Z997,Z997⟩,(R Z1760 u97 97),Z2544,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3207,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,Z4009,Z1005,Z1005⟩,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2563⟩,⟨⟨(R u7 Z344 7),Z3388,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1174 71),Z2031,(R Z2698 u124 124)⟩,⟨⟨Z599,Z3594,Z599,Z599⟩,Z1365,Z2228,(R Z2832 u39 39)⟩,⟨⟨Z864,Z3763,Z864,Z864⟩,Z1558,Z2385,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3258,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1046 u5 5),(R (R Z4111 u60 60) u124 124),(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1843,Z2613⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3445,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1202,(R u57 Z2067 57),Z2754⟩,⟨⟨(R u7 Z713 7),Z3641,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1411,(R Z2273 u124 124),Z2875⟩,⟨⟨(R u90 Z910 90),Z3801,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1607,Z2427,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z185,(R Z3311 u124 124),Z185,Z185⟩,Z1092,(R u101 Z1892 101),Z2640⟩,⟨⟨Z500,Z3505,Z500,Z500⟩,Z1226,(R Z2140 u10 10),Z2776⟩,⟨⟨Z758,Z3674,Z758,Z758⟩,(R Z1495 u95 95),(R u101 Z2322 101),Z2907⟩,⟨⟨Z952,Z3831,Z952,Z952⟩,Z1651,Z2468,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z286,Z3336,Z286,Z286⟩,(R u7 Z1132 7),(R u101 Z1936 101),Z2663⟩,⟨⟨Z546,Z3534,Z546,Z546⟩,(R u121 Z1274 121),Z2194,Z2799⟩,⟨⟨Z790,Z3721,Z790,Z790⟩,(R Z1522 u26 26),(R u14 Z2347 14),(R u57 Z2925 57)⟩,⟨⟨Z986,Z3880,Z986,Z986⟩,Z1732,(R u57 Z2490 57),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3211,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1020,Z4015,Z1020,Z1020⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2567⟩,⟨⟨(R u71 Z364 71),Z3401,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1187,Z2048,(R u37 Z2710 37)⟩,⟨⟨Z612,Z3612,Z612,Z612⟩,Z1381,Z2236,Z2837⟩,⟨⟨Z876,Z3776,Z876,Z876⟩,Z1563,Z2392,(R u121 Z2945 121)⟩⟩,⟨⟨⟨Z155,(R Z3262 u95 95),Z155,Z155⟩,⟨Z1058,Z4140,Z1058,Z1058⟩,Z1852,Z2618⟩,⟨⟨(R u65 Z431 65),Z3452,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1210,(R u57 Z2080 57),Z2760⟩,⟨⟨(R u7 Z720 7),Z3651,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1425,(R u37 Z2278 37),(R Z2883 u64 64)⟩,⟨⟨Z921,Z3809,Z921,Z921⟩,Z1612,Z2435,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3318,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1100,(R u37 Z1906 37),Z2644⟩,⟨⟨(R Z515 u3 3),Z3510,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1231,Z2145,Z2784⟩,⟨⟨Z765,Z3691,Z765,Z765⟩,(R Z1499 u95 95),Z2332,Z2911⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z3841,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R Z1656 u95 95),Z2473,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3351,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1141 7),(R u101 Z1940 101),Z2676⟩,⟨⟨Z564,Z3550,Z564,Z564⟩,(R u90 Z1325 90),Z2203,Z2804⟩,⟨⟨Z802,Z3750,Z802,Z802⟩,(R u90 Z1531 90),Z2361,(R u57 Z2929 57)⟩,⟨⟨Z990,Z3884,Z990,Z990⟩,Z1750,(R u57 Z2503 57),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),(R Z3232 u64 64),(R Z61 u10 10),(R Z61 u10 10)⟩,⟨Z1025,Z4045,Z1025,Z1025⟩,Z1824,Z2589⟩,⟨⟨(R u71 Z368 71),Z3430,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1194,Z2054,(R u101 Z2729 101)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z3616,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R Z1390 u95 95),Z2251,Z2847⟩,⟨⟨(R u90 Z901 90),Z3783,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1568,(R Z2408 u39 39),(R u57 Z2954 57)⟩⟩,⟨⟨⟨Z159,Z3294,Z159,Z159⟩,⟨Z1076,Z4145,Z1076,Z1076⟩,Z1866,Z2623⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3467,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1217,(R u121 Z2102 121),Z2766⟩,⟨⟨Z728,Z3656,Z728,Z728⟩,Z1437,(R u101 Z2304 101),Z2887⟩,⟨⟨Z928,Z3823,Z928,Z928⟩,(R Z1628 u64 64),Z2457,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z259,Z3324,Z259,Z259⟩,Z1115,(R u37 Z1910 37),Z2648⟩,⟨⟨Z526,Z3519,Z526,Z526⟩,(R u57 Z1250 57),(R u74 Z2161 74),Z2791⟩,⟨⟨(R u14 Z771 14),Z3708,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1504,(R u14 Z2339 14),(R u57 Z2917 57)⟩,⟨⟨Z974,Z3868,Z974,Z974⟩,Z1723,Z2481,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z334,Z3372,Z334,Z334⟩,(R u7 Z1148 7),Z2022,Z2683⟩,⟨⟨(R Z569 u10 10),Z3574,(R Z569 u10 10),(R Z569 u10 10)⟩,(R u90 (R u74 Z1333 74) 90),Z2219,Z2810⟩,⟨⟨(R Z806 u78 78),Z3755,(R Z806 u78 78),(R Z806 u78 78)⟩,(R u90 Z1539 90),Z2372,(R u121 Z2933 121)⟩,⟨⟨Z994,Z3951,Z994,Z994⟩,Z1755,(R u121 Z2525 121),Z3187⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3236 u64 64),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1036,Z4057,Z1036,Z1036⟩,Z1836,Z2593⟩,⟨⟨(R u1 Z398 1),Z3436,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1198,(R Z2059 u103 103),(R u101 Z2740 101)⟩,⟨⟨(R u14 (R Z675 u10 10) 14),Z3620,(R u14 (R Z675 u10 10) 14),(R u14 (R Z675 u10 10) 14)⟩,Z1394,Z2260,(R Z2858 u103 103)⟩,⟨⟨(R u90 Z905 90),Z3789,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1577,Z2414,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3304,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1087,(R (R Z4159 u60 60) u124 124),Z1087,Z1087⟩,Z1870,Z2636⟩,⟨⟨Z494,Z3485,Z494,Z494⟩,Z1222,Z2117,Z2770⟩,⟨⟨(R u71 Z742 71),Z3665,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1461,(R u101 Z2313 101),Z2891⟩,⟨⟨(R Z940 u3 3),Z3827,(R Z940 u3 3),(R Z940 u3 3)⟩,(R Z1632 u64 64),Z2462,Z3105⟩⟩,⟨⟨⟨Z266,Z3330,Z266,Z266⟩,Z1126,Z1931,Z2654⟩,⟨⟨Z535,Z3527,Z535,Z535⟩,(R Z1256 u26 26),Z2185,Z2795⟩,⟨⟨Z775,Z3715,Z775,Z775⟩,(R u14 Z1514 14),Z2343,(R u57 Z2921 57)⟩,⟨⟨Z979,Z3876,Z979,Z979⟩,Z1727,Z2485,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3382,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1161 71),Z2027,Z2692⟩,⟨⟨(R u74 Z573 74),Z3579,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1358,Z2223,Z2817⟩,⟨⟨(R u1 Z819 1),Z3759,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1554,(R Z2380 u78 78),(R u121 Z2937 121)⟩,⟨⟨Z999,Z3980,Z999,Z999⟩,(R Z1763 u97 97),Z2553,Z3199⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
