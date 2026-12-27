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
private def s2459797 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 132503030833297) (lf 12913288357932669026334) (lf 8523849841)) (node (lf 1253523) (lf 4362575917) (lf 135805726941383) (lf 3440941)) (node (lf 4362346521) (lf 99135754527527676485861384) (lf 139104396091621) (lf 3539303)) (node (lf 97318121824393) (lf 8191327264458147414166) (lf 2023635) (lf 97318121824393))) (node (node (lf 13745036271621) (lf 12282388627) (lf 123710025212113) (lf 3326211)) (node (lf 118208171548823) (lf 35738356244511) (lf 57731273269289) (lf 3350935)) (node (lf 2886000675) (lf 7315496973) (lf 69826438324271) (lf 3375485)) (node (lf 128654538801323) (lf 119311441764553) (lf 2007253) (lf 128654538801323))) (node (node (lf 3020038157) (lf 828762948696850582) (lf 7181492323) (lf 3260687)) (node (lf 10330573028833030774792) (lf 106115221553312) (lf 1080992019110461608) (lf 3342667)) (node (lf 15369281669) (lf 132506252353737) (lf 111225344864161882050265136) (lf 109963377180726)) (node (lf 8707709976289488437388) (lf 16846135515) (lf 8389615675) (lf 8707709976289488437388))) (node (node (lf 5436088337) (lf 12953526441) (lf 130307766132963) (lf 3440925)) (node (lf 4228128799) (lf 954875284611965060) (lf 68726792478821) (lf 3211615)) (node (lf 126456052433063) (lf 1744981) (lf 974947) (lf 1867876)) (node (lf 35737416605737) (lf 139103053766869) (lf 139104127525053) (lf 35737416605737)))) (node (node (node (lf 872488965) (lf 132504104607889) (lf 123710025195679) (lf 8523751489)) (node (lf 1745029) (lf 106115557187757) (lf 9076870068535266394310) (lf 3359031)) (node (lf 53330676293657) (lf 8560226109437932765320) (lf 139104396091565) (lf 3211631)) (node (lf 8560118005452542083208) (lf 9076798001593970114710) (lf 2056371) (lf 8560118005452542083208))) (node (node (lf 22541666230281) (lf 1548473) (lf 123709890961617) (lf 3490053)) (node (lf 118209782145171) (lf 69823216705591) (lf 62129453998121) (lf 3522881)) (node (lf 55528088969251) (lf 14832738501) (lf 140203907735787) (lf 3473789)) (node (lf 26941055082509) (lf 123709622493385) (lf 8523800631) (lf 26941055082509))) (node (node (lf 112709673787525) (lf 1107986675685179542) (lf 15772475619) (lf 3522835)) (node (lf 7969822190145161576584) (lf 55531042054213) (lf 7315742763) (lf 3391829)) (node (lf 56627600613411) (lf 1008921229187940496) (lf 132507057660081) (lf 1490998)) (node (lf 7449485359) (lf 9224371956933029675162) (lf 16980599019) (lf 7449485359))) (node (node (lf 14026940553) (lf 94905178124558541550665754) (lf 9003056068993060733092) (lf 3391779)) (node (lf 4228112407) (lf 56630687899719) (lf 62129722662989) (lf 3514795)) (node (lf 57728185999399) (lf 12544308436063486623812) (lf 1007699) (lf 2080894)) (node (lf 62126769446957) (lf 139103053717709) (lf 1139548160517701820) (lf 62126769446957)))) (node (node (node (lf 11074084997) (lf 3691405347) (lf 140202699612375) (lf 8389402689)) (node (lf 47830433718291) (lf 139100906021037) (lf 9076870068535266164902) (lf 3506487)) (node (lf 106113677861009) (lf 181426532859980) (lf 139104127393965) (lf 3539313)) (node (lf 32438747504683) (lf 48934106603545) (lf 8389566565) (lf 32438747504683))) (node (node (lf 92919001325701) (lf 1098981675520901284) (lf 1013431976714764448) (lf 3178761)) (node (lf 1253401) (lf 4362592305) (lf 128108608659625) (lf 3211591)) (node (lf 55528088969221) (lf 1712209) (lf 140203907735727) (lf 3383707)) (node (lf 90673421238059478307651620) (lf 977398781112287384) (lf 17114783975) (lf 90673421238059478307651620))) (node (node (lf 1302673) (lf 35737953558553) (lf 64328745918501) (lf 3326231)) (node (lf 6107389979) (lf 11953940561512800755716) (lf 15906726115) (lf 3539285)) (node (lf 56628540203047) (lf 6107603027) (lf 1085498367650955440) (lf 1572928)) (node (lf 16040468655) (lf 53332555767885) (lf 17114816731) (lf 16040468655))) (node (node (lf 1812127763) (lf 1126003273486385306) (lf 108203214782563847118798918) (lf 3309863)) (node (lf 10671579287) (lf 127008023060679) (lf 68726792429613) (lf 3457381)) (node (lf 89464347826477860678582308) (lf 14832804037) (lf 679987) (lf 89464347826477860678582308)) (node (lf 132503030849709) (lf 1135028616763703500) (lf 8523735135) (lf 132503030849709)))) (node (node (node (lf 1351813) (lf 1499315) (lf 1144036915530088606) (lf 3195139)) (node (lf 10256777031044749778962) (lf 16980091053) (lf 57731273498697) (lf 3440955)) (node (lf 864779649745617040) (lf 15705260236) (lf 1957999) (lf 3252619)) (node (lf 10994736874783114616866) (lf 53332287332377) (lf 16980549845) (lf 10994736874783114616866))) (node (node (lf 110512261243017) (lf 93696104730989123407855638) (lf 1859683) (lf 3244301)) (node (lf 10330573015638421454856) (lf 106115288670369) (lf 132506789388489) (lf 3162443)) (node (lf 15369314469) (lf 123709085556937) (lf 1080995317913796782) (lf 3211649)) (node (lf 6936768500368374268044) (lf 6376087579) (lf 16577781943) (lf 6936768500368374268044))) (node (node (lf 1187857) (lf 12416639145) (lf 107598382910851810972958756) (lf 3490073)) (node (lf 1279055281669750796) (lf 125908377215173) (lf 16040943787) (lf 3473751)) (node (lf 127005875314855) (lf 14698586323) (lf 958563) (lf 131955757547606)) (node (lf 1450033) (lf 6241820749) (lf 2072701) (lf 1450033))) (node (node (lf 1466515) (lf 68723839311931) (lf 108203214782563847118569510) (lf 3506473)) (node (lf 1318945) (lf 1646665) (lf 139104396091627) (lf 3408231)) (node (lf 89464347826477860678565896) (lf 103367511432038939215151126) (lf 2007267) (lf 89464347826477860678565896)) (node (lf 106114751766697) (lf 69825498701911) (lf 140204511772910) (lf 106114751766697))))) (node (node (node (node (lf 1204357) (lf 106114751733905) (lf 12913288357932668993566) (lf 8523849825)) (node (lf 1745043) (lf 8389140541) (lf 135805726941351) (lf 3457325)) (node (lf 6509830169) (lf 128106595147913) (lf 132507057823949) (lf 3228009)) (node (lf 128105521160359) (lf 9076798002144061571222) (lf 2023603) (lf 128105521160359))) (node (node (lf 22541666164741) (lf 12550824083) (lf 123710025212065) (lf 3350935)) (node (lf 118209782161559) (lf 69823350956091) (lf 62129454227529) (lf 3375425)) (node (lf 87650737709102135901454371) (lf 14027432133) (lf 69826438291503) (lf 3391869)) (node (lf 128655344124075) (lf 123709622509769) (lf 2023543) (lf 128655344124075))) (node (node (lf 3020005381) (lf 1107986675685277862) (lf 6913024035) (lf 3293455)) (node (lf 10805780631) (lf 869298094524989600) (lf 1049465172316979368) (lf 3178833)) (node (lf 1026915284316102788) (lf 123709085524113) (lf 132507192107241) (lf 117659958689846)) (node (lf 1433647) (lf 14832853147) (lf 8523833403) (lf 1433647))) (node (node (lf 10805715085) (lf 12953526425) (lf 9003074085041039229124) (lf 3490077)) (node (lf 2080595991) (lf 1026932878649892996) (lf 59930565189677) (lf 3277151)) (node (lf 1384489) (lf 102762974726248130400632900) (lf 974931) (lf 1884262)) (node (lf 26941055115281) (lf 123709890928845) (lf 1139548161054703836) (lf 26941055115281)))) (node (node (node (lf 4630618117) (lf 7084346957107568115856) (lf 140202833862871) (lf 8523620417)) (node (lf 116558434287748) (lf 139101174472891) (lf 9076870068535266394278) (lf 3408183)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 132507057627309) (lf 3285391)) (node (lf 8560118009301034123400) (lf 1777753) (lf 1859795) (lf 8560118009301034123400))) (node (node (lf 40134926082057) (lf 16443220153) (lf 123709890961569) (lf 3514795)) (node (lf 118209782210711) (lf 1581121) (lf 13282160193960349040712) (lf 3547567)) (node (lf 55528357404707) (lf 15906480325) (lf 132507192090799) (lf 3506557)) (node (lf 59926672416781) (lf 123709622493337) (lf 7986798679) (lf 59926672416781))) (node (node (lf 112159850864772) (lf 1107986125593821334) (lf 128658297356515) (lf 3211543)) (node (lf 1269787) (lf 46734143692805) (lf 7181459499) (lf 3424597)) (node (lf 30239724216359) (lf 1080978823225868432) (lf 1085498367919587536) (lf 117660227125306)) (node (lf 3154468903) (lf 1810525) (lf 16980599003) (lf 3154468903))) (node (node (lf 11879587985) (lf 846779546229620890) (lf 9003074083391570215076) (lf 3522851)) (node (lf 10805829787) (lf 179226167279687) (lf 62129722662957) (lf 3375461)) (node (lf 57727112241161) (lf 12544308438262509879364) (lf 1007667) (lf 57727112241161)) (node (lf 62126769446953) (lf 1008927827197329612) (lf 9335178535360133824700) (lf 62126769446953)))) (node (node (node (lf 13221568645) (lf 3691405331) (lf 140202699579551) (lf 7584096321)) (node (lf 30238650343447) (lf 12953559213) (lf 9076870067985174806694) (lf 3522871)) (node (lf 123705863905425) (lf 1794253) (lf 8855504637150434525356) (lf 3359091)) (node (lf 32438613270563) (lf 53332287348761) (lf 8389566549) (lf 32438613270563))) (node (node (lf 110512261111941) (lf 1499191) (lf 1013431976714698912) (lf 3211529)) (node (lf 31337759301641) (lf 4362592289) (lf 132506789404873) (lf 3342663)) (node (lf 55528357404677) (lf 62128917192777) (lf 140203773485287) (lf 3408255)) (node (lf 90673421238059478307602444) (lf 1008925627771322520) (lf 17114783959) (lf 90673421238059478307602444))) (node (node (lf 1433745) (lf 31339772715033) (lf 59930162274341) (lf 3375385)) (node (lf 120409073868947) (lf 117111747322053) (lf 16846266603) (lf 3359063)) (node (lf 10847144907794660253730) (lf 5704933395) (lf 1085497268139327664) (lf 1638472)) (node (lf 11745452199) (lf 68725987057749) (lf 17114816699) (lf 11745452199))) (node (node (lf 10109185075051814371347) (lf 1126002723126591642) (lf 108203214782563847118798886) (lf 3375401)) (node (lf 14966579355) (lf 14362935495) (lf 59930162339885) (lf 3506533)) (node (lf 89464347790445215167578120) (lf 9003002018649834406084) (lf 111830139851395718072385586) (lf 89464347790445215167578120)) (node (lf 106114751783081) (lf 1135030266232471756) (lf 8523735103) (lf 106114751783081)))) (node (node (node (lf 1613957) (lf 1532083) (lf 1843297) (lf 3227907)) (node (lf 10256777044239291965458) (lf 1135012671898730668) (lf 57731273498665) (lf 3473723)) (node (lf 1008894837821472912) (lf 1679437) (lf 62129856929839) (lf 3449251)) (node (lf 102816082665643) (lf 48933972287513) (lf 2072821) (lf 102816082665643))) (node (node (lf 756688309946753156) (lf 93696104703966975552176150) (lf 6913040483) (lf 3162383)) (node (lf 10330573028833030774806) (lf 106115490054320) (lf 132506789388457) (lf 3195211)) (node (lf 125905424130181) (lf 132505178579145) (lf 1144046262788374702) (lf 1245208)) (node (lf 8707709976289488486564) (lf 104576584825608357357961242) (lf 16577650871) (lf 8707709976289488486564))) (node (node (lf 3288473613) (lf 12416639129) (lf 107598678058756990325784612) (lf 3522841)) (node (lf 1279072875734892570) (lf 125907571875973) (lf 9224444023324234498218) (lf 3490135)) (node (lf 127005875364007) (lf 14698602707) (lf 958547) (lf 1753174)) (node (lf 26941189365801) (lf 8389369941) (lf 8389500989) (lf 26941189365801))) (node (node (lf 1728659) (lf 4094124077) (lf 128108608413863) (lf 3522857)) (node (lf 2214846489) (lf 44535120453641) (lf 132507057873069) (lf 3424615)) (node (lf 97318121824421) (lf 103367511405016791359471638) (lf 2007219) (lf 97318121824421)) (node (lf 132503030833321) (lf 69825498701855) (lf 140204511772894) (lf 132503030833321))))) (node (node (node (node (lf 1196164) (lf 132504104607913) (lf 123710025195735) (lf 8523849793)) (node (lf 1253509) (lf 8389107757) (lf 131407143297191) (lf 3522861)) (node (lf 4362346513) (lf 8560262142083443769540) (lf 132507057823917) (lf 3359083)) (node (lf 6789194545579406164104) (lf 9076770979996205891734) (lf 2056419) (lf 6789194545579406164104))) (node (node (lf 40133852209157) (lf 12685090995) (lf 123710025179297) (lf 3391749)) (node (lf 100615985488019) (lf 69823350956087) (lf 62129454227497) (lf 3408193)) (node (lf 1351717) (lf 14832771277) (lf 13503521126143666995246) (lf 3416479)) (node (lf 1417261) (lf 123709622509721) (lf 8523800679) (lf 1417261))) (node (node (lf 5167751181) (lf 1107986675685277846) (lf 15504023779) (lf 3326223)) (node (lf 10805780617) (lf 1613893) (lf 1080992019110232232) (lf 3342673)) (node (lf 1368103) (lf 132505178546321) (lf 132507192107217) (lf 126456051843126)) (node (lf 3288719403) (lf 14967070931) (lf 8255135803) (lf 3288719403))) (node (node (lf 10805715081) (lf 106115288604825) (lf 9003074085041039229092) (lf 3522845)) (node (lf 4228112411) (lf 1026937276964839556) (lf 68726792478765) (lf 3318163)) (node (lf 57727112241189) (lf 12544200349672429731908) (lf 974899) (lf 1966192)) (node (lf 62125695672361) (lf 139103322218709) (lf 1139548161054703804) (lf 62125695672361)))) (node (node (node (lf 9592613182895642705925) (lf 8855234388183685070992) (lf 123710025162911) (lf 8389533793)) (node (lf 1237015) (lf 12685107373) (lf 8781695141208057757862) (lf 3424567)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 139104127590605) (lf 3441009)) (node (lf 8560118009301034107016) (lf 53332287348821) (lf 1859763) (lf 8560118009301034107016))) (node (node (lf 9740205152083120300036) (lf 1515685) (lf 123709890896033) (lf 3522821)) (node (lf 819742003801809042) (lf 4362592317) (lf 132506789404901) (lf 3178821)) (node (lf 24741763391493) (lf 15906611405) (lf 140203907735783) (lf 3539325)) (node (lf 59927477723173) (lf 123709622395033) (lf 7986798647) (lf 59927477723173))) (node (node (lf 112161729912964) (lf 1515577) (lf 1876069) (lf 3227927)) (node (lf 3959676955) (lf 55531042086981) (lf 109412288176133265261609002) (lf 3473749)) (node (lf 56628540153895) (lf 1728595) (lf 1085498367919587504) (lf 1523770)) (node (lf 11879702699) (lf 68725718605909) (lf 16980598971) (lf 11879702699))) (node (node (lf 14027202705) (lf 1126003273486450858) (lf 9003074085041038983332) (lf 3211559)) (node (lf 10805829783) (lf 179227241021511) (lf 68727060930605) (lf 3391845)) (node (lf 57728185999397) (lf 12544308438262711230532) (lf 811091) (lf 57728185999397)) (node (lf 91882494649641645491191824) (lf 1135030266232520916) (lf 1139544861982818492) (lf 91882494649641645491191824)))) (node (node (node (lf 1155205) (lf 3959840803) (lf 1008928926708973726) (lf 1729451533659799616)) (node (lf 47830836387863) (lf 16980123837) (lf 1908841) (lf 3359035)) (node (lf 123708011454617) (lf 1925325) (lf 9298240007368015970476) (lf 3391859)) (node (lf 58827831877675) (lf 48934106505241) (lf 7852564565) (lf 58827831877675))) (node (node (lf 110511187435657) (lf 93694038668630720082395158) (lf 1013431976446263456) (lf 3178765)) (node (lf 48930482233353) (lf 96716463925156082222497824) (lf 132506789404841) (lf 3408201)) (node (lf 11611218085) (lf 12396644407632368042000) (lf 140203773485231) (lf 3441023)) (node (lf 97318390292645) (lf 1794139) (lf 17114783927) (lf 97318390292645))) (node (node (lf 1433759) (lf 35737953443865) (lf 107598678076773038304280644) (lf 3408153)) (node (lf 102265185853586) (lf 125907840344261) (lf 15906726059) (lf 3408215)) (node (lf 100617059377319) (lf 5839151123) (lf 974965) (lf 1736788)) (node (lf 16040452267) (lf 6510321749) (lf 16846250171) (lf 16040452267))) (node (node (lf 1237139) (lf 1548349) (lf 108202919607636519910162470) (lf 3408169)) (node (lf 14966579351) (lf 15436677319) (lf 68726792233005) (lf 3539301)) (node (lf 89464347826474012186542088) (lf 1761367) (lf 2023669) (lf 89464347826474012186542088)) (node (lf 132503030849705) (lf 1826911) (lf 115457101795695841518534718) (lf 132503030849705)))) (node (node (node (lf 13221798021) (lf 1466515) (lf 106389051217826615441096736) (lf 3252619)) (node (lf 100615582834835) (lf 35738356244535) (lf 62129454243913) (lf 3506491)) (node (lf 1008911880453079192) (lf 6241755205) (lf 69826572574823) (lf 3187075)) (node (lf 129205167038635) (lf 53332287234073) (lf 16443547861) (lf 129205167038635))) (node (node (lf 900803498022609028) (lf 93696104730989123407757334) (lf 7181475939) (lf 3211535)) (node (lf 10330573028832560988168) (lf 106115490054304) (lf 128108474212521) (lf 3244363)) (node (lf 11611185285) (lf 132506252353741) (lf 1144045712696983726) (lf 1376296)) (node (lf 8707655931444491223180) (lf 14967087323) (lf 2056315) (lf 8707655931444491223180))) (node (node (lf 2214731785) (lf 106115288719529) (lf 107598678076771388835266596) (lf 3375389)) (node (lf 1279072875734892556) (lf 125908377247941) (lf 1941613) (lf 3539287)) (node (lf 100067236446375) (lf 14430134419) (lf 958515) (lf 138552827412566)) (node (lf 35737416622125) (lf 123709890978005) (lf 114852565098911132447113276) (lf 35737416622125))) (node (node (lf 10403111059) (lf 68723570860077) (lf 131407143526567) (lf 3326251)) (node (lf 4362346527) (lf 99135754527523827993837576) (lf 139104127639781) (lf 3457383)) (node (lf 92919941079177) (lf 122610110881943) (lf 2056439) (lf 92919941079177)) (node (lf 106114751766673) (lf 69825364451415) (lf 140204511707358) (lf 106114751766673))))) (node (node (node (node (lf 1089541) (lf 132503030800529) (lf 140202833862875) (lf 8523751521)) (node (lf 1745049) (lf 12953559227) (lf 135805189808295) (lf 3309873)) (node (lf 35736342700049) (lf 7969930299079227113608) (lf 139104396091597) (lf 3391851)) (node (lf 8560118009301034123428) (lf 9076798002144061472918) (lf 2056403) (lf 8560118009301034123428))) (node (node (lf 40134925950981) (lf 12685090981) (lf 123710025113761) (lf 3424517)) (node (lf 118208171532435) (lf 34638576148527) (lf 57731139051561) (lf 3440961)) (node (lf 24741763391523) (lf 15906513101) (lf 132507192090855) (lf 3441021)) (node (lf 59926403964965) (lf 119311441666201) (lf 8523800663) (lf 59926403964965))) (node (node (lf 9887797121270329483268) (lf 9076626847213796245654) (lf 15772459235) (lf 3358995)) (node (lf 14563877001) (lf 46734412161093) (lf 1925227) (lf 3375445)) (node (lf 30239321546787) (lf 132506252353681) (lf 132507192107185) (lf 131953610063926)) (node (lf 3288719399) (lf 14967070875) (lf 17114833147) (lf 3288719399))) (node (node (lf 11879456905) (lf 94905178124558541550665770) (lf 8707908163813707907236) (lf 3359011)) (node (lf 6375596059) (lf 1630279) (lf 68727060930661) (lf 3490145)) (node (lf 57727649128487) (lf 12544308438262711230546) (lf 1007715) (lf 2064508)) (node (lf 35737416605713) (lf 139103322218701) (lf 1139548161054572732) (lf 35737416605713)))) (node (node (node (lf 1122437) (lf 3959873587) (lf 140202833862815) (lf 8389533761)) (node (lf 30238247673875) (lf 16980091067) (lf 9076843046387410583718) (lf 3473719)) (node (lf 123708011454623) (lf 8560262142083443753096) (lf 139104127590573) (lf 3482023)) (node (lf 1400875) (lf 48934106603593) (lf 9224480056518695862450) (lf 1400875))) (node (node (lf 92918464454789) (lf 1548453) (lf 1013431976714764496) (lf 3547567)) (node (lf 963857191877664914) (lf 4362592313) (lf 128108608659657) (lf 3162439)) (node (lf 55528357437477) (lf 14832738445) (lf 132507192058031) (lf 3359103)) (node (lf 59926403915789) (lf 1008925627905638552) (lf 7986667575) (lf 59926403915789))) (node (node (lf 148437157003280) (lf 35737953558569) (lf 57731139264581) (lf 3277079)) (node (lf 3959644179) (lf 55531042021381) (lf 16040960235) (lf 3490133)) (node (lf 56628540137507) (lf 5839167571) (lf 1085498367919390896) (lf 138550948364346)) (node (lf 11879702695) (lf 6241869909) (lf 17114816747) (lf 11879702695))) (node (node (lf 7674638256168252833928) (lf 1126003273486450842) (lf 1892455) (lf 3227943)) (node (lf 14966595743) (lf 179227241136199) (lf 68726792429645) (lf 3424613)) (node (lf 57728186064937) (lf 14832804051) (lf 811059) (lf 57728186064937)) (node (lf 106114751783085) (lf 1135030266232520908) (lf 2089087) (lf 106114751783085)))) (node (node (node (lf 11074117765) (lf 3959840787) (lf 1144037465621479582) (lf 3187075)) (node (lf 47832447000599) (lf 139101174472877) (lf 62129454243941) (lf 3391803)) (node (lf 123708011454609) (lf 1925339) (lf 9298226494919463764140) (lf 3539315)) (node (lf 58827831894059) (lf 53332287332425) (lf 16980549861) (lf 58827831894059))) (node (node (lf 110512261177481) (lf 93696104730989123407855654) (lf 1013430876934635680) (lf 3195149)) (node (lf 10330428900450345598984) (lf 106115557171361) (lf 128108608430249) (lf 3457353)) (node (lf 11342749829) (lf 12396716473473078755344) (lf 140203773452463) (lf 3539327)) (node (lf 103915728511141) (lf 6376104027) (lf 16577781975) (lf 103915728511141))) (node (node (lf 11678236816) (lf 12953526455) (lf 107598678076773038304280612) (lf 3424537)) (node (lf 2214813709) (lf 112713432342661) (lf 16846282987) (lf 3424599)) (node (lf 127005338443943) (lf 14430150867) (lf 1007733) (lf 126458199326806)) (node (lf 16040452263) (lf 8389402717) (lf 16846119099) (lf 16040452263))) (node (node (lf 1269907) (lf 35738222026797) (lf 108203214755541699262988326) (lf 3424553)) (node (lf 999887088878043286) (lf 15436792007) (lf 132507057873125) (lf 3359079)) (node (lf 89464347826477860678582280) (lf 103367511432038939215151174) (lf 2056437) (lf 89464347826477860678582280)) (node (lf 132504104607919) (lf 69825498701915) (lf 1148555360443678942) (lf 132504104607919)))) (node (node (node (lf 1122313) (lf 12550856883) (lf 123710025212121) (lf 3285391)) (node (lf 100615985504407) (lf 35738356244527) (lf 62129454243881) (lf 3522875)) (node (lf 1008911880453030032) (lf 5167947789) (lf 69826438324327) (lf 3219847)) (node (lf 102266259734699) (lf 123709622509781) (lf 2007269) (lf 102266259734699))) (node (node (lf 900812294652502148) (lf 93696104730988573316399126) (lf 6778806307) (lf 3244303)) (node (lf 84628054252200188107210760) (lf 106115489988768) (lf 132506789159081) (lf 3260747)) (node (lf 15369347237) (lf 132505178579089) (lf 1974385) (lf 1409068)) (node (lf 8707709976289488486540) (lf 14832853203) (lf 8523849851) (lf 8707709976289488486540))) (node (node (lf 3288473609) (lf 106115288719513) (lf 107598678076773038304034852) (lf 3391773)) (node (lf 2214846487) (lf 125908377182341) (lf 62129722712165) (lf 3359067)) (node (lf 126455515512999) (lf 14698569875) (lf 1007735) (lf 1835104)) (node (lf 35737416622121) (lf 139103322218715) (lf 139105067180221) (lf 35737416622121))) (node (node (lf 14161207443) (lf 8389107771) (lf 127008828350631) (lf 3375405)) (node (lf 2214797329) (lf 99135754527527676485877768) (lf 139104127639725) (lf 3506535)) (node (lf 128104447402149) (lf 9076798002144061571270) (lf 2023651) (lf 128104447402149)) (node (lf 132504104607917) (lf 12913153249393756520478) (lf 140204243271902) (lf 132504104607917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dae04080850009 0xb641b9476d8e76 0xd942ad836c8edf 0xdb609b800486cb) (w 0x15422adc3df0631 0x17923b8c347040e 0xf942f14773852a 0x186c38c86bc8eeb)) (q (w 0xc623bbc0010622 0x1b223bcc3df07ce 0x1df6352877b8e4a 0xfa61f083e90631) (w 0x1bc2354c62f0d51 0x187430d477f8e1e 0x33c31c861b8002 0x187606e80db008e))) (q (q (w 0x13c30c871f0c79 0x33c06686398002 0x1e0606e80db0086 0x50a3c1c71b0d4d) (w 0x1cc434447858006 0xad411b86a30f0f 0x16b412781e1029a 0x1bde39886f6849f)) (q (w 0x53422b84730dd6 0x1e262d6843b025e 0x1c8a3c5c2610575 0x68c0df47238e4a) (w 0x1b3e31586ce8f1b 0x154a3bec77d06cd 0x4fc232478f83b2 0x188c32247918a0a)))) (q (q (q (w 0x83c11d4645809e 0x15bc11d4793812e 0x18c23cac5ad08e6 0x13c016863b0e3a) (w 0x1c4e38985728c63 0xdfa3cbc7250ca9 0x534239479986ae 0x1cd438d86d68f37)) (q (w 0x1a3638d868c8daf 0xd5c1c1479d8e6a 0x1e860a080048f3f 0x1f6078807d0159) (w 0x1cba078c21d0009 0x18bc349472f8e62 0x1bee38d86fa8d27 0x1b9a3d1c0830009))) (q (q (w 0x171c2f246e78dd2 0x1e9e38f86ba8f4b 0x1ea602783110c7a 0x1a2634487310ca5) (w 0x93a3d5c7870ce5 0x8142a847ad853a 0x45608a875e8f5f 0x1db23d8c0870ea9)) (q (w 0x1c6c37740218042 0x1ece08580568ddf 0x17921d6c3ad0ebd 0x1cfa287c5970a1e) (w 0x9840c247b5826a 0xe0a3dbc1f9026a 0xd3c1b447b98b66 0x17b42e483e88f77))))) (q (q (q (q (w 0xc8c17247bd8bca 0x1792185c30d0616 0x1c9437647bf8a12 0x1f060f980568ddb) (w 0x1992341c70f0d05 0x160c12446658c5e 0x1c3c36642498482 0xb6423447c38de2)) (q (w 0x1c3c39447c58b3a 0x9142be826e8e53 0x1b2c38d86608f8f 0xbc42db83848cc3) (w 0x1f2e29685f88f93 0x8c23e6c5c70bc5 0x178a3e7c59b0532 0x4623e8c32b0652))) (q (q (w 0x1f4e217843701de 0x197a3eac50108c9 0x1114231465f8e4a 0x1f662e583188faf) (w 0x15d42f347db8b92 0x1f7e30887668fbb 0x9ba3f0c59b0ecd 0x188c36047e381d6)) (q (w 0x1f962c383828c47 0x1f9e20585b30bf5 0x198a3f4c5b50489 0xa34137462b8c56) (w 0x1fae35d83108cc7 0x9123f6c2f10711 0x15dc2f647ef8b76 0xaa411c45e98bd2)))) (q (q (q (w 0x1c6c36545ed8b52 0x99a3f8c7270d97 0x169423947f38b86 0x5140ac87630876) (w 0x1fde1a783788feb 0x47608e8051023d 0x179c27c85070fb1 0x12dc179411f8bd2)) (q (w 0x1c7c30c44b785ee 0x185c35c83108fb3 0x1ac0e880568c2f 0x8240fb80568d73) (w 0x1fee2e387ca8ff3 0x1c823fec1f500ad 0x112424447ff8f0e 0x13e42a548018a4e))) (q (q (w 0x10ba402c5291007 0xb7418c4807880a 0xdcc2e485cb05bb 0xb6425784689013) (w 0xa543d2480b888a 0x20262c388088f4b 0x3bc406c06b00ad 0xa1c10d823081df)) (q (w 0x20462cf8263101f 0x44410182650581 0x205626a83189027 0x1f6a369c7310da5) (w 0x205e08f85e50652 0x20660a684a102e9 0x206e24d814d02e1 0x20762d6814d046d)))))) (q (q (q (q (q (w 0x16dc17884af091d 0x1e0c32b481f888a 0x208616d84688f07 0x161422387790bc5) (w 0x1ba432c47798b2e 0x208e0e981a28cb3 0x20960a582a7046d 0x187e188861f0d7d)) (q (w 0x154a35fc4bf0aa5 0x12c42324827840a 0x20ae01580c09053 0x40c415482d8736) (w 0x20be16483649057 0x1072418c2c90f75 0xe5c417441d87ea 0x20ce2b68368905f))) (q (q (w 0xf54417483588b6 0xb24251845e906f 0x20ee21d84549073 0x1b2241ec6ed0ce9) (w 0x1af418846c98f2e 0x1e5e2e387688d7b 0xd9241fc0a9048d 0x12b423248418796)) (q (w 0x4e413082309087 0x19de38d8676908b 0x15f4423c0750489 0x64c3bb48498b12) (w 0x21360ac82429097 0x196a31ec63d009d 0x1c6c32b462f8c5e 0x196e14982308caf)))) (q (q (q (w 0x15a378c7290de1 0x8e20f7c1fd03de 0xd9a0fec0970b5e 0x1ca62c985dd0fe2) (w 0x18e23f8c2c91075 0x2112049c093011e 0x15a41b3483b8b3e 0x164c1e98366908b)) (q (w 0x11042218776909f 0x206c41e84568883 0xc4241ec43b0936 0x31401e46c18d82) (w 0xea428c065001e 0x316032800f018a 0x15f42ba85070bc5 0x215604780bc90a7))) (q (q (w 0x2f242bc0390315 0x4ec2324859812e 0x13640d0485b8b2e 0xfcc18983ec90bb) (w 0xfce25c846287db 0x119a42fc34f06f5 0x17f2233c46d0af2 0x14e2236c5ff0afa)) (q (w 0x162426b824302b2 0x135e2da846d0bf6 0xc122fec2030f81 0xde22ffc329064a) (w 0xef41bf47c1811a 0x133c18c4861877e 0x15442a9832d10c7 0x219e0aa824290cb))))) (q (q (q (q (w 0x17ea434c34f06cd 0x16cc20583a30fca 0xf041e1826e8fcb 0x9c42c4826a90d7) (w 0x9c6385864084d7 0xe061c08581070d 0x153a1c3c5330bf1 0x17e2320c325065a)) (q (w 0xcbc0df470b8a52 0xef42fd486d865a 0x2ac122486f8782 0x188c33e48718b76) (w 0x1c7c38446238622 0x149618885250d76 0x15a33ec5d504d9 0x1c4a0f8c20103e2))) (q (q (w 0xe8c21746bb8e62 0x912384c40b0682 0x1cc434a47138152 0x1a7e355869e8d2b) (w 0xbf2439c14d02e9 0x186400048758592 0xc443d386e08c33 0x192a370c3ff0623)) (q (w 0x13a3d3c0010fb2 0x25c1bc427184e2 0xbc424447d9869e 0x10ec23948778b6e) (w 0x21760ea885c90f3 0x1e42405c59d1015 0x83c2f647918b3e 0x1f1e10f87c68bdb)))) (q (q (q (w 0x1f6241cc5951071 0x126c3c447d98722 0x1eb613b87ac8f13 0x20d21cbc3971055) (w 0x9ec3c0482b8b2a 0x631080008f03 0x32310c6250019 0x189c00646258c52)) (q (w 0x36316800c8c4f 0x13a314c63f009d 0x190c027462d8c76 0x18ee3238072809f) (w 0x48a039c64900e5 0x199c091463f8cd2 0x48e33581228c87 0x13321ddc6df0775))) (q (q (w 0x1c1426646478e0e 0x192638a8572899b 0x18ea2b9c7170ae5 0x1cc4321463b8e62) (w 0xeee39883ba8c87 0x1ada266c7310999 0x1c3c37e46678e1e 0x19ae37486da8cd3)) (q (w 0x1a5a312c6e90c49 0x1c9431046978e4a 0x18fe392863e8c43 0x1922323c7250c8d) (w 0x1c6c31346498e4a 0x1a1635586848c4f 0x3233dc6ab0cf5 0x1aac039400d8d56))))))) (q (q (q (q (q (q (w 0x48e355812280e7 0x18b2355c71d0d5d 0x1c7c31b462d8e3a 0x186638f86188c6f) (w 0x1932357c71f0fd5 0x1c64337464d8e32 0x1ade38c87028cdf 0x1942027c6e5009d)) (q (w 0x1a8400046518d42 0x1a862d787d88003 0x1236dc20f0f59 0x15fc24840d381a6) (w 0x1674235448d891a 0x1b7e21f86ba8923 0x34e2eb80d304dd 0x12372c59d0edd))) (q (q (w 0x16dc17a46e98446 0x57a37ec3810706 0x90612082450b72 0x1c0e299844909b5) (w 0x5e2382c5a9046d 0x1441064707825e 0x1c563c180c08e1f 0x11a4232832b05c1)) (q (w 0x51c09381748e2f 0x52c0ed817682eb 0x19ac1bd47198126 0xb2c1b2471b8d22) (w 0x2f434485ec8e3b 0x165427587888e3f 0x51c049451d8a3a 0x1cc60c886388e4b)))) (q (q (q (w 0x1c923b7c02b0e3d 0x4b431047258296 0x188602182cb004e 0x17242e585110631) (w 0x8da3d6c5e70bd2 0x83c12985ed0e4a 0x5c2392c2a90b52 0x20723ecc81d0f56)) (q (w 0x129c43a47eb8f0e 0x21d60c98266906b 0x6ca43dc35306cd 0x18ea43ec1e30082) (w 0x1e22047c353011e 0x110c321463b8a32 0x12a40bc44438326 0xfec3d4487f8056))) (q (q (w 0x14242f443f787ee 0x166c2f343fb852e 0x220e2cb87609103 0x20aa440c2951101) (w 0x11da442c4a70592 0x16b40a6849b0876 0x12240eb815c910f 0x22261788445103e)) (q (w 0x222e1cc83d506cd 0x2ba446c6d30ca5 0x133c29c488f80ea 0x91c04680bc9123) (w 0x224e10c8177028a 0x20ba44ac12f08ad 0x116a44bc6550ef6 0x225c1cb48998dea))))) (q (q (q (q (w 0xe6c442489787aa 0x226e2d3875a910b 0x227616a84af08c5 0xfca44fc5fb0ed1) (w 0x10cc3af43f385aa 0xd4c3d3809a9143 0xedc1b347a7869e 0x12bc44443b786a2)) (q (w 0xedc1dd48898b6e 0xede1a880d1079e 0xc761b3831d06d1 0x1b7c16848a38d5e) (w 0x185c00086ad042a 0x146c35e42d18d82 0x146e30c861b0c7a 0x41e01481070181))) (q (q (w 0x185e10c82570461 0xc62356c12908ad 0x3fc06046df8a1a 0x14042f140298052) (w 0xd4c1b448a58b2e 0x137c22986c10002 0x95c121445389d2 0x4c40bc44df8432)) (q (w 0x85435d44e98046 0x22a612b82bc914f 0x11923f6c5b70fd9 0x1ab2455c445095e) (w 0xd441b146ad887e 0x7b634381ec915b 0x1dec16781311055 0x4fc32d46878dda)))) (q (q (q (w 0x10fc30d465b8b3e 0x173c2fb48af8d7a 0x15b423b48b18a52 0x209610788249167) (w 0x192206fc0df0179 0x153a45ac215087e 0x1b2c1b1452b8a56 0x1b2c1b248b78e4e)) (q (w 0x1143d448b98e4e 0xd7c10e858e9177 0x213e1cc884e917b 0x36a419c83308a9) (w 0x21a207dc0cd01f6 0x199c36648698722 0x1eee1c887ba917f 0x2306054835d0f91))) (q (q (w 0xaf2461c66b0d21 0x40441648c58526 0x15b41b148c784aa 0xb2425388c988aa) (w 0x233636480bc9197 0x13c444a48cf86d2 0x7fc14982c291a3 0x23560f1809291a7)) (q (w 0x5d411d8177025a 0x12842d6814d1032 0x14d42fc48198056 0x23662c3837e91af) (w 0x1c2a40cc2531031 0x1862385c5d50b6a 0x20f2108c2110426 0x20f609781e509d6)))))) (q (q (q (q (q (w 0x18e604a80910c71 0x30246dc2210009 0x9d415f48dd8046 0xf8c19e843691bf) (w 0xdcc00d82e291c3 0x238e334868e85c7 0x2b2472c341061d 0x18dc31e48e781da)) (q (w 0x36c06e80e5008e 0x23a610f824481cb 0x1a823fec2070ff9 0x682461c1fd1186) (w 0x1f0c22f48eb83a6 0x165416484a7105e 0x186435882ea8f87 0x158c1a7835308ee))) (q (q (w 0x20be0eb85f88ac7 0x22923eac4bb0fa9 0x13f436f48ed8f2e 0x9540f5887e91df) (w 0x23ce35382b491e3 0x118a335c66b0dfd 0x14042f288170b0a 0x205e08180ba8dff)) (q (w 0x2ea41dc2951075 0x179a1bcc379111a 0x1b2405d48f58b96 0x23de08083670d93) (w 0x1bd637a867b10fd 0x1b5247cc6cf0d21 0xd9c1bb88fb8ef6 0x1a2405e48fd869e)))) (q (q (q (w 0x17242f248ff8476 0xfa447a83189203 0xfa63de84f90a0e 0x14f23dec01d05c1) (w 0x23d62a9854b03a2 0xdda481c56d08b9 0x1ef42314905869e 0x4d609a87ce8f7b)) (q (w 0x2b23e7c32905c9 0xdfc07a890780ea 0xb1422a4909870a 0x243609e80049217) (w 0xc02487c3cb06e5 0x640c448bf917e 0x19a43664911801e 0x245622281609227))) (q (q (w 0x245e27081290eed 0x102c1bf85870bf5 0x8ec2b784769233 0x1b7436c86930cd2) (w 0x238c23b456f8b5a 0xdec2b8856d0476 0x25c1ca82e90ade 0xb9c1c2456f8b5a)) (q (w 0x1bdc11d8477011a 0x3e406043858f0e 0x246e2b485dc8db3 0x11b41a3840f00ad) (w 0x16c42fc491d8a9e 0x102c2fb491f8a5a 0x248e2cb86fe9243 0x1b0a1f4c59907d1))))) (q (q (q (q (w 0x112424546ab8d56 0x9840c346c38a4e 0x112443b4925840a 0x13ec0d149278a4e) (w 0x118a494c1c10372 0x24b6222892b8b2e 0x16c43fd492f895a 0x7240e384728ff7)) (q (w 0x7262cc8774838f 0x9a23bac43d115d 0x13e418c48af84f6 0xb8a499c5071263) (w 0xd5c1cf859907ca 0x198e10d866285c7 0x20ae3bd86ed1055 0x62241fc221107d))) (q (q (w 0x21a20c4c18700ce 0x4c172493587b6 0x101c2e885fa926f 0x1af40cb86289273) (w 0x1d341518750832f 0x63249dc28f052a 0x294122493d806e 0x1f0249fc22100ae)) (q (w 0x23ec3fb47c187ea 0xc2419582e49283 0x25161e585e69287 0x173410d828f04dd) (w 0x91e0ac8246928f 0x252601982db0611 0xdea4a5c5c10e51 0x440c548b39166)))) (q (q (q (w 0x19ac1bd494d830e 0x16ac2b3856908ee 0x1fc62ca87f08ad3 0x1c9c36586ef1191) (w 0xf6c39448c98bba 0x1dec3dd494f869e 0x126421d84770df2 0x254617482c90b2a)) (q (w 0x254e164859508b5 0x25561ae80a90711 0x63423481cf1229 0x244600789110036) (w 0x80c48ac02f0319 0x22fe45f83628407 0x6c4abc0750009 0x21c402b495986e6))) (q (q (w 0x257610f824292b7 0x34e111800301a5 0x88e3aa83570eb5 0x257e0a684a10add) (w 0x205a378c6f10bb9 0x179240bc0970726 0x1bac22d496189fe 0x11dc489836892c7)) (q (w 0xd3c174838f0592 0x23da23bc43b0b2a 0x1a4c2b948f787b6 0x1bfa4b2c1fd0ae7) (w 0x173c38146ff852a 0x24be280892e8e07 0x2552493c4b3124d 0x16ec41f49558b76)))))))) (q (q (q (q (q (q (q (w 0xfce28183f2907f 0x1f5244ec4451139 0x111442147d58b2e 0x24862d989209087) (w 0x2522433c5b510cd 0x12643f84949897a 0x257e129895e8fe3 0x110a047c213011d)) (q (w 0x9540834213842a 0x110e2c888d0820f 0xeda468c58b12b1 0x165446543b78b8a) (w 0x20ce2ca88328b8b 0x23da464c5931191 0x15b42b148cb8b26 0x114622884528ac7))) (q (q (w 0x2542229c57911a1 0x149c26d48d18b56 0x1c1a47bc19d09f6 0x19dc4794707894e) (w 0x1a26344823891e7 0xc624a8c25f0489 0x26a4acc50309ee 0x19f2327c2710c9e)) (q (w 0x13dc232496789aa 0x13c416488c892d3 0x25b627c85e892d7 0x153a1e9c3d306c9) (w 0x13ec18c496f8a52 0xbd41c449718a16 0x1544193854c92e7 0x1c16154870492eb)))) (q (q (q (w 0x25de2f2832d0bcd 0x1d9a4bcc4e708bd 0x25ee3b0876509ce 0x8d611e85650469) (w 0x164409882cf12f1 0x3c01d423d894a 0x4e449240c7818e 0x16cc48c49258976)) (q (w 0x25e62ba85e49233 0x8d2382c20f0e09 0x16ec1214235829a 0xdde174837692fb) (w 0x26a4bfc2191075 0x207c3b0464d8c9a 0x26063b1875b0ea6 0x124c1c39b0ea5))) (q (q (w 0x17244b0498585b6 0x1eb41f383df0632 0x22562528894930f 0x15562b0855509d6) (w 0x23de22485d511ed 0x17fc4c4c3bd0631 0x249c25982f10f32 0x1a4036818a9317)) (q (w 0x62e00d837280d3 0xc624c3c9870e7d 0x16ac3a1498d90d6 0x1d1c2d787588e87) (w 0x1d142d787568e8f 0x1d142d687428e8b 0x1d16296848a8e87 0x15a074c0e9017d))))) (q (q (q (q (w 0x17e420987578a62 0xcec2a547598bf6 0x1ae42a5498f8a0e 0x14b449049918aa6) (w 0x25dc1f083189243 0xc624c9c5990bce 0xd1443249958a52 0x14343e649978412)) (q (w 0x24624ccc59707ce 0xe8c21a499b85e2 0x267e10f824a933b 0x25360ac894d11b5) (w 0x26863ad85ab0ec5 0x122a4d1c60f0ec9 0xc6225bc493096e 0xe8c4cd49a59272))) (q (q (w 0x236c38980049337 0xd601a8056934f 0x1792036c06d0a99 0xb5423442918522) (w 0x25c64b8873e9353 0x1eca425c1951095 0x8242a941118222 0x26ae00c80048f67)) (q (w 0x143a1c3c5cf070d 0x6c234450f852e 0x226e44d8768935b 0x26be04180890009) (w 0x46008801d0611 0x17924d8c9ab0461 0x7442149b38b9a 0xca4497850105c2)))) (q (q (q (w 0x26d61fc89049087 0x3f607e81050c51 0x26de28084b908c9 0x1d82148c5cd0521) (w 0x24ec3b349b98b2a 0x26f621d87609377 0x110e21d849b0885 0x20c24dfc44709b5)) (q (w 0xe343aa48318b2a 0xc601880049383 0xbf24e1c09d0009 0x26e43aa49c58d6a) (w 0x271e25087529373 0x21e24e4c14d0e09 0xb6c2334879829a 0xf861f082dc85b7))) (q (q (w 0x116622c855908bd 0x1bbc365890306c5 0x119e25a876288bf 0x1a6a258c4b10ec5) (w 0xb341b245598d06 0x25dc43583ea8d37 0x2294421892e9207 0x1bcc36783649087)) (q (w 0x155e2ab88449397 0x4d2422c2591361 0x2f24e6c21904b2 0x273e42f888d911a) (w 0xcbc32081d50f19 0x12d429e49d190da 0xd74054838293a7 0x275e305875e93ab)))))) (q (q (q (q (q (w 0x2396007801b11c9 0x1cf2426c5b91099 0x19ac23c49d986da 0x19ae1c782e910be) (w 0x1f5223bc49908ed 0xdda3eac5010ef2 0x1cf21bbc34f071e 0x15fc26d49db8942)) (q (w 0x17941ef89328aff 0x170c3a6828f023e 0x118a4eec59b0b7a 0x165c25d85010ef2) (w 0xc5419e88f493bf 0x277c3bc885b05c2 0x12743b087650a02 0x1d8c17c84950932))) (q (q (w 0x1fc40d3845a85c3 0x1a7c37687f3034f 0xb2421d87370e66 0x216e2b6836a8e6f) (w 0xf7c18c89331201 0x106247ac11f07ce 0x10662f184330b96 0xc64480c3e70bc5)) (q (w 0x69c13349df9266 0xb2421d86970dda 0x1f5609c87d4834f 0x1d6c121814511a1) (w 0x16ec4d349e1849a 0x1ff449e8056934f 0x5540c3493d897e 0x278e25f87fd127a)))) (q (q (q (w 0x90a302c6050ecd 0x84c4b149e58432 0x1fd24b1c43b0256 0x437c86c10a3e) (w 0xf3c2b88353034e 0x258c1b2836907b2 0x1dda4f3c2c9028a 0x37406c83cf019e)) (q (w 0x116c28f84f3035e 0x19943bf87f50fe2 0x1b1c36886cd0dee 0x5144b1843b13ce) (w 0x3444c47f58592 0x22660218133004a 0x199c42f80b305f9 0x20c436386cd0da6))) (q (q (w 0x27942dd875b05d2 0xb8421d88990fea 0x9342f783610ec6 0xb241cd89cd0e7e) (w 0x16e40ac89e48167 0x1d34080824d0166 0x26e413a89bb051e 0x27743ea88f50ec2)) (q (w 0x275c1b086090eca 0x1d24302859b0bb2 0x1db412a873d04a2 0x1fd630487648167) (w 0x239418483a305ed 0x6c1a084bf0066 0x154c27c853c8067 0x1f4417248998aa2))))) (q (q (q (q (w 0xc240c0824891cb 0x16ec17b889911ca 0x22c03a88470afa 0x8bc4f180550066) (w 0x12fc10c80b10bde 0x166c47a83610682 0xce426873d0faa 0x181405987530fea)) (q (w 0x94439e87490432 0x275c126876d04aa 0x5de01581768167 0x486133812102a5) (w 0x54e32b86771125 0xb24478882b0ce9 0x2f20c0c4a50736 0x1bb4442482b8caa))) (q (q (w 0x4bc38386750ef6 0x211e01580b303c2 0x112a1c7c38f1061 0x1b24418488589a2) (w 0xa42364c39b0202 0x40405d42918a12 0x224e05580569063 0x57244cc5b90ec5)) (q (w 0x16c41c348f183a6 0x258e2da88e8870f 0x27524cfc5b5133d 0x171c2f349bb8b76) (w 0x26de2cb89b693ab 0x1bfa1bbc5ab06ed 0x16ac23b46ff8b2e 0x26d62d389b488ef)))) (q (q (q (w 0x244243cc49b10f1 0x16d43ac413b8276 0x19ae2d5866a8eb3 0x262a22fc59508bd) (w 0x16bc4b249118b6e 0x69e24c81a692cb 0x262e19283270bd1 0x21e21c6c38d1369)) (q (w 0xe8448848798b5a 0x69e2ca81a69223 0x1e824dac9cd0e7d 0x48438249cd81a6) (w 0x1c5a090c20f0b86 0xd4422849ad935a 0x1dec37683691066 0x60432a81290262))) (q (q (w 0x12941cd82c9118e 0x4c618e83108253 0x60612886891061 0x91a188c2590fdd) (w 0x2132123c2590b72 0x26f4238445184b2 0x11522dcc4950972 0x17c4482468989de)) (q (w 0x11c637c86d508e2 0x4cc16780210c4d 0x19c430c804f0086 0x1a9c3c381210cda) (w 0x1fcc0c981910d46 0x1a0c3474021841e 0x13cc09081330366 0x35c3d4866f0c36))))))) (q (q (q (q (q (q (w 0x8415a810501fa 0x65406780cd01a2 0x1fcc13481910326 0x15cc40e4021841e) (w 0x142439f40fd8876 0x4862238968820b 0x154a0c5c18b0f45 0x27640c444f38a16)) (q (w 0x56425a80a91126 0x62612c8163048e 0x62a2b9c9af0ea9 0x27640c34627873e) (w 0x12d40c480a903ea 0x8643b1824702b2 0x93405985a51136 0x18243b281630bde))) (q (q (w 0x168404189b08313 0x19b6308875e83eb 0x1b02337c7df0ebd 0x15ca338c4f509ca) (w 0x1f41e446838312 0x23cc38346c18712 0xcac2f4470783c2 0xb8c1f283730452)) (q (w 0x9dc383422986ae 0xa64423873e84ef 0x275c3b2859b11ea 0x18143b687550c12) (w 0x26bc39e87610ea6 0x1fd2383c5ef1136 0x166c14787df91ea 0xba423847ef8c0a)))) (q (q (q (w 0x91c3b182e10876 0x25c3bd87490432 0x2cc364838f011a 0xe542f7889b0eaa) (w 0x1d843a9876d0eb6 0x7d2170c6050e0e 0xb820fac21904b2 0x275a170c9d7135e)) (q (w 0x2cc2b944718fde 0xad2059c5ef1136 0x1cf401581e10e2a 0x40430487650faa) (w 0xe5413a82990e7e 0xb843a9876d0eb6 0x11c43a682a30c0a 0xb842cb87df0166))) (q (q (w 0x189a059c9d70c0a 0x6243aa822307ca 0x94412a87490e7a 0x166c05983750eda) (w 0x1a0c39e42238c0a 0x1db412882550e92 0x9de015827685c3 0xc4439b820f0e91)) (q (w 0x10cc1fa837d0bea 0x14c02a81190fa6 0x12d428c87630a7a 0xcf42a9854f092a) (w 0x17242e585df0632 0x24ec13a85ef0b12 0x1d342e182990e7e 0x564225437d851e))))) (q (q (q (q (w 0x9642dd858f13ca 0x1172219c59b0432 0xda406c856d0352 0x1a7436586ef0c56) (w 0x1d2410782690d32 0x10141e480cb0866 0x137449984f906b6 0x166c0ec837d0bc6)) (q (w 0xa6439f893b04ea 0x26e4147874d0b86 0x3663b087550592 0x33401081930f4d) (w 0x9413481a704ce 0xda441880c10ae2 0x1a9c34a877b0cae 0x170c15a86a30d4a))) (q (q (w 0xb241cd810104ee 0x9612c89e48043 0x16a43b1874902b2 0x21d20d3c5a30b4a) (w 0x1a543328781042a 0xf2c1b286c70da2 0x7740f381a701b2 0x26e41cd82c90042)) (q (w 0x2cc05882ab0eaa 0x18243b285c304ea 0x1d8411182770e7a 0x1d3414c873f0202) (w 0x1d4c302893b051e 0x274c2a740218eda 0x1f4c0298207031a 0xc5419e832b10a2)))) (q (q (q (w 0xdcc4708229045e 0xf941ab839f05c6 0x88c13b873d0042 0x2c42f782ab0ec2) (w 0x24ec2cd80b30ea6 0xa6439f828f0e9a 0x1d943b686050202 0x20240e440218c12)) (q (w 0x231c3aa83e5073e 0x78415a86a70cae 0xb8428087d50e7a 0x40430487650042) (w 0x9d449d82990e7e 0x166c05987530eda 0x18142cd87df0c0a 0x99c10a86188043))) (q (q (w 0x193c04d81910c96 0x8601089d68167 0x37206cc58b0315 0xb4c18c405b80b6) (w 0x1416b8936834f 0x23042598305061a 0x62439e41a985e2 0x120c4c76d04aa)) (q (w 0x1d8a0e4c7a105b6 0x20c3d042238f92 0x9de3b1880b0453 0x1d32169c9110ec5) (w 0x191a151c2a308e2 0x1dd40c884e30a42 0x2374048863905a2 0xc741db8831020e)))))) (q (q (q (q (q (w 0x1dec45a865706d2 0xad435186a50d4e 0xd3c01082f903c2 0xca083c76d0202) (w 0x1cfc083873d04b2 0x9d414782990e9a 0x166c10c89dd11ea 0x840c486050eda)) (q (w 0xa8c019c6090eca 0x1d7c1d1875b1136 0x842f7838b0c16 0x41e3aa89b90ec2) (w 0x34402284c70dc1 0x3ec06d80dd0632 0xf2c1f383df10d2 0x197c20d83f5085e))) (q (q (w 0x6a43b142d18ef6 0xb6e2f785a51136 0x7842a984bf0e79 0x178415a82e183b2) (w 0xfd4168842f0d4a 0xb4613a83410202 0x153c2f185c90a79 0x1014029806b1266)) (q (w 0xb8e21784370fa6 0x148c18ec0411175 0x17d406e80fb076e 0x1a94397865f0ef6) (w 0x131c17082b50d46 0xf9c1ef85e10632 0x6a43b182e30796 0x17bc15580330eb6)))) (q (q (q (w 0x277408087610162 0xb441a082db04ea 0xa3c3a682990e7e 0x41c151859b11ea) (w 0x18243b289b90312 0x1db401086050eaa 0x148c068831c8067 0x17d406d80dd01f6)) (q (w 0x1a8c352872f0cbe 0xc6417084c7056a 0xf2c1f383df0bc2 0x1d6c0d4876305c6) (w 0xb6c16880330722 0xa3c14c874d0e7e 0xd044ee88f504ea 0x8405885ef0556))) (q (q (w 0x6244dc86090eca 0x18142cd82a3020e 0x275c3aa876d0202 0x41e04b875a8067) (w 0x6a61c583a30302 0xa8e49985e1100d 0x12cc39e86db0ec5 0x17d428c854b097e)) (q (w 0xb8415a86a30e5e 0xb44461875b0546 0x1d3439f820f0352 0x23d413a828f0532) (w 0xa94128859b13ba 0x16a44eb83410c0a 0x40430487650042 0xcc3a482a38eda))))) (q (q (q (q (w 0x2102019c7551372 0x269c3ad84190722 0x1a94028806b0ef6 0x1f5411382b50416) (w 0x6242f782ab1276 0x76413a876d0202 0x154c0db854b03a2 0x26dc00e88f50682)) (q (w 0x14043bc8463058a 0x1d5430487650972 0x181401985970042 0x93c4c0401d93ae) (w 0x157439e815d03fa 0x1a8c3c382a30faa 0x6dc08082b50e7e 0x9d44db81d903a2))) (q (q (w 0x23d43bc85530a96 0x94415289d70682 0x140425c801d0e92 0x1d94019844d0b2e) (w 0xbe43b687550c12 0x764d786050042 0x7ac0f489b50e79 0xce0f0873c8043)) (q (w 0x24a0c4c0cb01b5 0x8dc11c8151029e 0x5461e688ac829f 0x11520dbc7bd08c9) (w 0x5443ba845b122e 0x74601b806e82a3 0x1fca0f5c5010bc9 0x1a82105c2150326)))) (q (q (q (w 0x174c3b4422787ea 0x93e331873e846f 0x1fda151c7e70eb5 0x1d22152c5fb07ea) (w 0x1364475425184a2 0xb6e2cf871685a3 0xa8c06d866110d1 0xb8e2c9875f07b6)) (q (w 0xc7610d826f0196 0x1d244cf870b11d5 0x9cc465808d012e 0xa8c065834f0722) (w 0xb8e3af876505c6 0x184410d831d051a 0xacc15682af0c1e 0x7411b801d0ed2))) (q (q (w 0xc460548310855b 0x24520e8c7fd03a1 0x9644d3895b026e 0x2c4447431d8432) (w 0x91412c815e86d3 0x14c41b483738496 0x17ec2fc840f0a5a 0x1d9410c85b50fce)) (q (w 0x184430787490ebe 0x1da4156874d053a 0x103c3ab437d803a 0x6f220cc5fb0bf2) (w 0x12418e829b0a86 0x11b43fe89d91362 0x21c444980a9134e 0x9140b185770816))))))))) (q (q (q (q (q (q (q (q (w 0x9642c488670346 0x17442e783190afa 0x47403740a98eca 0x1ff419f8049005e) (w 0x21c418c8765134e 0x1f944b9404984b2 0xc76205857d0b0e 0x7842a7850b0e7d)) (q (w 0xe44465443383b2 0x9143ad808d069e 0x176415582590152 0x392225c57d0b12) (w 0xd942ee800b0ce2 0x197c3bd872301ba 0x20c4465865506a2 0x39222ec3db0b26))) (q (q (w 0x19ec37784e90886 0x11c639687270cca 0x3441dd865d01b5 0x177427087a906a2) (w 0xfcc24a876108e2 0x10bc3a9806b10ca 0x11741c5839b086a 0x191437183db0806)) (q (w 0x234449805904e2 0x14c42968763063a 0x741ba840b08da 0x16f42bb85850b26) (w 0x1d24150829f04f2 0xc6419e831b053a 0x9c63af85d10b9e 0x39432280d10ce1)))) (q (q (q (w 0x199446e802901b6 0x21a439486d10c5e 0x1d6c1a7839107b6 0xc6c225873d04e2) (w 0xc643a4875f0eca 0x173c2e885bd0b26 0xa8414f827906fa 0x1844156874d053a)) (q (w 0xac415982af0c1e 0x9c60f8854e81cb 0x39600e80e50ed1 0x9e618c831b0f51) (w 0xab61c788fb06ed 0x13ca158c0090c61 0x1d3a100c33f0402 0x2652159c5c70ba6))) (q (q (w 0x17ec2fc89770822 0x25da19fc59b051e 0x1d9a1bbc59b051e 0x16cc19f837d81ca) (w 0x1d9c1bb8318867f 0x17e429485fb0822 0xcfc3a643778b66 0x24c219fc0e50566)) (q (w 0x27544bb85e510d6 0x1d2c2cd828f0436 0x39419f82b30eba 0xf5406d433f8eca) (w 0x39415987e68807 0x9b426a855a8897 0xa3c4bb85e50bce 0x112c10d875d0b36))))) (q (q (q (q (w 0x1d7a159c0e50566 0xcfc159844b8c26 0x1f9c3af42b38e9a 0x12610c8048867f) (w 0x117610c815f0495 0x52609381490425 0x194c32a865f0f02 0x1cf422e808d1062)) (q (w 0xa641e5873f0092 0x14a449985e50f9a 0x1d8c02c80530822 0x1fec3ac85fb0bf2) (w 0x1d243af87650212 0x1f9c2d982ab0162 0x4262cd801d0f2e 0x5c2109c8630bc9))) (q (q (w 0x4220b8c4a5025e 0x743cb87e70896 0x112e1a883668213 0xacc14e829f0211) (w 0x1d6a084c75b06fa 0x1d9c3cb82b3867e 0x39400e81090732 0x42604b874881cb)) (q (w 0x11763a187fb0e8d 0x11c61fa810106f1 0xd3c2fd83f506f1 0x40400e87970722) (w 0x275222ec37508ba 0x1d3414788f51206 0x160c3a48765053a 0x1e5c1b0810908ba)))) (q (q (q (w 0x57a084c59b003a 0x9643fd845d905e 0x16d4122824b0eca 0x268423844d58432) (w 0xd3c1ba87fb0bf6 0x742da87970722 0x42426a808d0eca 0xc62084c01d0f2e)) (q (w 0xa3c136897709b2 0x25dc10944718b36 0x251c1e384708427 0xa743a684718436) (w 0x1e5c2fd85f90e92 0x21ac40a44e3803a 0x9b44bb85e70bca 0x1d2414e874d051e))) (q (q (w 0x743cb84e30b06 0x1c342a0429d8b36 0x12940948677066a 0x1d844dc84dd02e2) (w 0xc6c1f389990bc6 0x106c00e879706c2 0xc641c3815e8253 0x84c14c873f0252)) (q (w 0x15c02c86450d8a 0x17ec2cd8939081e 0x20bc0a285f90a32 0x96439e801d0f2e) (w 0x8642da82450496 0x15543b041298042 0x1bb422884450e7a 0x1fc32a89a10b1e)))))) (q (q (q (q (q (w 0x234057883106f2 0x84c14c873f0252 0x184c3af8939081e 0x1d3414f82a10202) (w 0x17ec2fc83f508e2 0x16d42cd8391069e 0xdd400e87970432 0x1fe084829d0162)) (q (w 0x42626c81d50a71 0xdca14ec3c50b1d 0x1174125429f8432 0x1fc1be42a18b6a) (w 0x23d43b2407f81ca 0xa044c340e58ebe 0x223a19ac2750ebe 0xcfc3af85fb081e))) (q (q (w 0x1fe157807e867f 0x24b2157c3990565 0x1f32159c7d10a1a 0x1da21b9c3e70a22) (w 0x36a03fc07f003a 0xd343be437d8202 0x1d6c3f3866e878b 0x11c61cc875e88bb)) (q (w 0x100226cc4bf0ee1 0xee407384cb0262 0x1a5c3bd826904ce 0x1cfa098c9650d16) (w 0x153c18c83b989f6 0x10060ec843303c2 0x132e28184b90a95 0x13dc223819f09b5)))) (q (q (q (w 0x8e409888c289c7 0xe441a78097041e 0x238c44341318b82 0x164c0984239903a) (w 0x173c20c41318b5e 0x2672279c5b50632 0xa8227dc3410816 0x174c10f85fb0f82)) (q (w 0xdc18442a18b6a 0xd6c20886c08a43 0xf461e8869a8a47 0x15c41c4808d0301) (w 0x1ee22adc07f069a 0x60417a808d0352 0x1fc1a685710ab6 0x1d8c2d6840b0b66))) (q (q (w 0x16262e987e68ab7 0xd3c2d1c0971195 0xa8a2efc5890eb6 0x1d242e985df0722) (w 0x1786296846c8bbf 0xe243dc81a905e9 0x156c2d688cb011a 0xa8c2c385e10ec6)) (q (w 0x1d243a6820f00fe 0x1d6c2d987650816 0x219407686b88353 0x117449c831d08da) (w 0xd0427d8709097e 0xe6c48c875305e2 0x16cc20581a90716 0x177c3a681310eb6))))) (q (q (q (q (w 0x1d2420d807f003a 0xd9a098c7670eca 0x1d8c2ad881d11f2 0x1e0c46341a980fe) (w 0x266c2198753056a 0xc6419e81a90a5a 0x40403f82a30ba2 0x22c41ba83db0b26)) (q (w 0x83c2d987650816 0xad20d4c7490e9a 0x1a8c28284b90f1e 0x8e439f87870ec2) (w 0xd043b186db103a 0x24643a982e705e2 0x83c0d4838b0736 0x40403f85890e9a))) (q (q (w 0x1cf43b387650e92 0xe442d141318262 0x4c40d4c75b069e 0x148a098c7490ece) (w 0x277c1ef870905ea 0x16cc20589211162 0x1d3410781808473 0xa3c1c880970b5e)) (q (w 0x1e5c07282390eb6 0x2c43a487650262 0x39620d807f003a 0x1c0a098c5071201) (w 0x183c3b3423989f2 0x10cc3cb87e68867 0x13ee00e80e508bb 0x1dec147894510d1)))) (q (q (q (w 0x157410786550e9a 0x25c2d781811062 0x1fc3a4875b0722 0x13ec0c0c01d0f2e) (w 0x2112072c0e50866 0x78417a873d12aa 0x7643c6873f05c2 0x19340cb42e18432)) (q (w 0x1dec1b3887b06a2 0x195c13380fb1062 0x1a9435386950cbe 0xf6c2c9807f0d46) (w 0x68c0de41978b82 0xc842ee41bd921a 0x65c32f872301ba 0xf6c2c981010d4a))) (q (q (w 0x138413c41978b82 0xdf42ee81df01a2 0x199439182b501f6 0x16e438086f90d52) (w 0x12e4173873d0ec2 0xca44328307097e 0x164c080807f0626 0x9e20efc5c107b6)) (q (w 0x3ec2ee81c50992 0x197c39182b504ce 0x195402c81970d2a 0x15c2b883510ca6) (w 0x2ac29888cb1062 0x1fc18e846d011a 0xf6c2c982330202 0x16d420588b106ea))))))) (q (q (q (q (q (q (w 0x174c3a685d10b7a 0x102c2f080e50ece 0x190428c81de832f 0x1d8c181805900d6) (w 0x2ac17889910232 0x1ee41bf8753065a 0xe2c1cd8435085e 0x1d3418c833d032e)) (q (w 0x1f9c2c385d30ba2 0x22c43b382ab0162 0x77e07285b50816 0xaac17081bd0535) (w 0x3440e58278837b 0x11d407d85dd0992 0x197c391826704d2 0x1a8c35286950dee))) (q (q (w 0x125417381bd056a 0xcb41948865060e 0x164c080807f0626 0x1d343b1876707b6) (w 0x1ac32085191376 0x464181805900a6 0xcb405582f11322 0x1ee41bf8753065e)) (q (w 0xe6c19e8435085e 0x17440cb83190716 0x15843f385870ba6 0x22c40ef85650abe) (w 0x16d415580b10816 0x60c100406b81ca 0x267c17184190542 0x106c080821f12c6)))) (q (q (q (w 0x232c04680e50b6a 0x1b1c369834f0722 0xf6c2c9875b10d2 0x1d9403589a10ece) (w 0x1aec10a861c8157 0x34439484410356 0xc6c055874d0b82 0xd3c46580910d8e)) (q (w 0x1aa415a805f06fa 0x18bc060800900fe 0x1b4433280dd0722 0xf6c2c9875b10d2) (w 0x1ac4d081010ece 0x2692055c7630eca 0x229a08cc5b50e16 0x6ac190861d0882))) (q (q (w 0x1d342e080d10e52 0x26843b180ab0232 0x232c04886c701ca 0xad402f837d069e) (w 0x304004807f0d52 0x199406e83910c5e 0x1ac3ad88690da2 0x1d9c1ed85930eca)) (q (w 0x3942da87cb0202 0x71431640ab8eca 0x11c10a863504ce 0x1d340d583210c3a) (w 0x2ac2de85d30e52 0x30406e805f0012 0x1aa43178665056a 0x1b1c36880950d2a))))) (q (q (q (q (w 0xd3c1c888691196 0x164c1ed806b0eb6 0x1d94080807f0ece 0x1ae2da893880bf) (w 0x1dec27189b910d1 0x7640f882b50d4a 0x1441a383cb0a9e 0x13cc2f1852900a6)) (q (w 0x1fc1b0893313be 0x1d6c09881190202 0x39400e87970fce 0x3943b2805f00d6) (w 0x2ae2da841880bf 0x16d402b85370bf1 0x4c610c82468233 0x86415a83c50b1d))) (q (q (w 0x60e2da873f03d2 0x65e00e845d00bd 0x14fc29c81c30251 0x16d400e87970bf2) (w 0x4a429a829e8253 0xfd41bc808d012a 0x16d408085f90bf6 0x39402f84330f2e)) (q (w 0x1d6c1a789a1003a 0xe441574129832e 0x10cc3cb8129032f 0x1cf2094c01d00be) (w 0x2443ba8131112a 0x20c41e782cf011a 0x1bb432b88690f76 0xad435286a70ef6)))) (q (q (q (w 0xc6c1b9873f03d2 0x40409487e70eb6 0x137400e879700fe 0x39402f84330f9a) (w 0x6ae3b083611372 0xbb401685551209 0x1eec1c780c1059e 0x1b4c3bd86ed0cae)) (q (w 0x18cc35186a50d4e 0x7a435782b50d62 0x60c39f83cf07b2 0xc64263844909fe) (w 0x26e43b080590356 0x101c20788ef0232 0x1d6c237836107ea 0x1fc08081290fce))) (q (q (w 0x10cc3e6801d0f2e 0x6aa016c0e500be 0x46602f84331332 0x12bc3d0898508d1) (w 0x231c2c7875306be 0x4c4289873d088a 0x20c404682190532 0x8415a86a70cae)) (q (w 0x17dc29981190632 0x16d42f387cd005a 0x743cb81290a7e 0x404072805f0866) (w 0xe1c18c402180fe 0x10cc01083e707be 0x1e5c0cb812900be 0x8600e805f0866)))))) (q (q (q (q (q (w 0x1f3449984110bf5 0x53a02fc5b3005b 0x2c072c74d041e 0x1dec06e836506ee) (w 0x194c32a87870cbe 0x764037801f0182 0x11c4080807f056a 0xf5415580b1023a)) (q (w 0x19bc3cb85d90ebe 0x46602c85ad003a 0x304004837701c9 0x1e1c32f865701ba) (w 0x46435186a50d4e 0x17e4298805700b2 0xf54238810100fe 0x19bc3cb85d90ebe))) (q (q (w 0x1d242d685b3003a 0x104c1f58325065e 0x60402f83610822 0x84337801d0f2e) (w 0x19bc3cb85fa8013 0x6042d9801d00bf 0x1d8c00480210cde 0x19bc00e8797123e)) (q (w 0x184c3b240098042 0x843af800901cb 0xb62da802c8013 0xa6402480330e7d) (w 0x24cc1f585e5062a 0xaac05883610822 0x1e5c3b280090eb2 0xce00e80210cde)))) (q (q (q (w 0x16d400e802100bd 0x1d9401680330012 0x8433787970012 0x251c3a6402d803a) (w 0x192c31b80470166 0x1c418f800b0136 0xd9441880cb01c6 0x195c20180dd0aae)) (q (w 0x1a9c34a865f0ef6 0xb415a86a30d4a 0x1fc1ba875900b2 0x1d7c1ea84710202) (w 0x74010866f0f2e 0x2e3b280090466 0x3743f880950561 0x19943bf88310182))) (q (q (w 0x79c36886cd0c5e 0x1cfc43481e103ba 0x137428489b90ec2 0x741b087cd11da) (w 0x1d7c1ea84710202 0x1352016c0210cde 0x17ec1de841501ea 0x74010866f0f2e)) (q (w 0x1d6c01680090b6a 0x2e3b287630016 0x195c418808d09a9 0x1fc00582b50d4e) (w 0x19bc3cb84710202 0x1fec004801d0042 0x184c010866f0eca 0x2a2004c0210ebe))))) (q (q (q (q (w 0x2784005c2a30ba6 0x12ec3a987610cd6 0xcf42a98495097e 0x23428c85290632) (w 0x90c122891d028a 0x86443385b51272 0xa6a010c53f049a 0x7ec05582310ba6)) (q (w 0x90c010820702f6 0xaac10c85b5049a 0x2412a873d04a2 0x2e005875a8043) (w 0x1b1c2de86d30549 0xd3c2d588690e52 0x16d4122808d0016 0x8426e85930432))) (q (q (w 0x934155876707b6 0x2412a873d04a2 0x25bc4ef400b8a7e 0x1ac1a382071266) (w 0x1d8c00587970156 0x95439e8251003a 0x95439e84510012 0x2e00482510432)) (q (w 0x1d6c4d0894110d1 0x135c04683f50816 0xf6c43385b5048a 0xcfc12240218b26) (w 0x743cb82190b6a 0x86400580210ece 0x93412a873d0836 0x114400482510162)))) (q (q (q (w 0x94410c82550e7a 0x86337800b8012 0x14a402b80490829 0x9142fd85f901ea) (w 0x86443385b510de 0xd1435f402d8a7e 0x2c401685e28067 0x221414e402d8e7a)) (q (w 0x140449985b50bf6 0x1e5c0728219005a 0x93400e82ab0042 0x2c3af825104aa) (w 0x94410c84510012 0x2e00482550e7a 0x1444ec893d09ad 0x1d6c205895b1376))) (q (q (w 0xe6c1c884710ea6 0x864433800b0716 0x93412a82510e7a 0x164c49a40098012) (w 0x1954010c77b0017 0x242bb87e6805b 0x242cd87670cda 0x1264418766808f)) (q (w 0x1a9202fc0470351 0x40415a406b8042 0x1cf4200807f00d6 0x1d24055834709b2) (w 0x1d4c203857700be 0x1d843b183f5055a 0x24023875b0b3e 0x11cc489800a80d7)))))))) (q (q (q (q (q (q (q (w 0x9640a2873d0936 0x14641b482450496 0x1d6c2ba857b00d6 0x17c3a480ab00a2) (w 0x10ec02389a10aee 0x242cf87610ec6 0x242bb85750bf6 0x242ba85770f96)) (q (w 0x243f089a30cda 0x17e2cf8760808f 0x250a035c5770545 0x1d4c01b8033097e) (w 0x51405788d10006 0x90c122876305ee 0x9341b080b108a2 0x1ac1ba820700a2))) (q (q (w 0x15d42bb80ab068e 0x95439e805f0b3e 0x1f84336857b04a2 0x1f82019c009008e) (w 0x1da400480331346 0x1d9c1418009803a 0x1cfc3df80e48067 0x2413a83350502)) (q (w 0x17643f0801d0f2e 0xce2b980098066 0xde2cc89611325 0x154a023c2210e25) (w 0x384074406b8a06 0x4e425d818c80ff 0x26e2e883c8812b 0xc42054c0ed015d)))) (q (q (q (w 0x7940b840ab8432 0xc4c18b8516815f 0x6440ed81b08167 0x1994342887d0f02) (w 0x13c42e085dd0e5a 0x40c1eb827b0b22 0x38e2e685e681c3 0x3a618983170a25)) (q (w 0x26ca080c5b10e89 0x1dec42741198516 0xfe41a786a10daa 0x1de03b826e823b) (w 0x5da016c02d102d 0x157444541298942 0x19543c3877b0476 0xd3c04b88170ca6))) (q (q (w 0x53e25c89228263 0x235a0b8c5c10d75 0x1d447341778b9e 0x13c437840c38186) (w 0x33406787308303 0x60e2e182690fe6 0x6062c881810885 0x65e25a894d1099)) (q (w 0x6a6093812d0eed 0x15320d5c4451051 0x11520dec4b30a4e 0x7162c884e70946) (w 0x9120e5c1750e31 0x27612d8219013a 0x682070c12f01c1 0x3720d0c1b5039a))))) (q (q (q (q (w 0x16344d641b581fe 0x33c04741dd8462 0x77e14b8960811f 0x21ca02ec05d05fd) (w 0xf3422541e18056 0x7a627b854a83cf 0x1dca0f8c59b0f49 0x11bc26241fb8b36)) (q (w 0x81e25687628403 0x130210fc46f05e9 0x11bc29e422188de 0x92e23782f6848f) (w 0x1d8a12cc4450ec5 0x11f43b1425b8892 0xa0623f876284f3 0x1d8a141c4810ec5))) (q (q (w 0x14b43b1429b8906 0xa7e2448762853b 0x1d8a150c48f0ec5 0x12343b142a38916) (w 0xab62498762854b 0x14e20b0c46f02c1 0x11bc0af42af88de 0xac6259876282bf)) (q (w 0x130a15ac4af0ec5 0x16dc3b142e188de 0xbd62d8876285c7 0x1d8a17bc4870ec5) (w 0x149c3b1415982b2 0xc0e299876285ff 0x1d8a188c5370ec5 0xbc43b1431d8a5e)))) (q (q (q (w 0xc7e23d876285e3 0x1d8a190c4850ec5 0x56c3b1415782ae 0xcbe40f876282b7) (w 0x1d8a19ac8890ec5 0x22743b1433f9156 0xda6460876286a3 0x1d8a1b9c92f0ec5)) (q (w 0x249c3b143758d86 0xde643b876286ef 0x1d8a1bec7ed0ec5 0x12dc3b1438791ee) (w 0xf163eb8762871f 0x1d8a1e6c46f1341 0x20043b143cf9086 0xace159876287b3))) (q (q (w 0x224211cc2390ec5 0x4043b1440188de 0x65e0cb87628203 0x1d8a0d5c1ab0ec5) (w 0x11bc08441bd837a 0x15ac2b887288213 0x10662ab85dc8807 0x1482219c3f50be9)) (q (w 0xdfa221c4bf068a 0x72c05e437f8742 0x19ec31780290056 0x60e13d81828397) (w 0x163a222c1cf02b9 0x7ba224c35705c6 0x112e15e82bb0216 0xaf40e780ed1019)))))) (q (q (q (q (q (w 0x1b4c37b88b2839f 0x117612f82bc88a3 0x2b605680ed057d 0x24a237c2f30541) (w 0x11c606080bd01fe 0x136a0c1c20b0305 0x11d62e4825b05fe 0x17da111c3a10445)) (q (w 0x81c37f447b853a 0x166c30b80190286 0x42c3fc4143852a 0x1bd441c410b8576) (w 0x11fe1ed896a88fb 0xdaa240c2531391 0x1bbc36787271236 0xb2425384590de6))) (q (q (w 0x9642c744598b26 0x81c12c81008907 0x121e1328856890b 0x65e12e8205032d) (w 0x122624e82e90ad1 0x10620b8c20f02e1 0x1c8c3bd828507b6 0x64c09581228917)) (q (w 0x1be4167872d0ac6 0x25ac39485dd0806 0x17041ed848b1192 0x48e21d84f104fa) (w 0x4ae07680eb0f8d 0x12360fc82930f15 0xb241b5856d0389 0xdae144844a838b)))) (q (q (q (w 0xa82225c205090d 0xd42243c2e305e2 0x200a247c5970a1a 0xea43af449385fe) (w 0xf961f2875e8753 0x1d7a1d5c3ab0ebd 0xce43af441f883e 0xf9e1f3875e8673)) (q (w 0x1d7a1f1c3e30ebd 0x102c3af433d867a 0x101e203875e8817 0x1d7a204c4090ebd) (w 0x10343af440f881e 0x1086210875e881b 0x1d7a211c4230ebd 0xd0c3af43418682))) (q (q (w 0x109e213875e8687 0x1d7a1a3c3470ebd 0x10b43af44298852 0xe8e1d1875e885b) (w 0x1d7a1d2c3a50ebd 0x10943af439f873e 0x10ae215875e884b 0x1d7a1eec3dd0ebd)) (q (w 0x10143af43df87be 0x43e087875e880b 0x1d7a086c10d0ebd 0x44c3af4117822e) (w 0x10de21b875e8227 0x1d7a217c42f0ebd 0x10d43af44318862 0xfb620d83ec886b))))) (q (q (q (q (w 0x105a20ac41b0829 0x106c1a444178836 0xfae20d83ea8693 0x46a1f7c41b07dd) (w 0x106c1d7411b8836 0xece20d83b2875f 0x112a20dc33b0995 0x1440e8444b897e)) (q (w 0x42e12f810a83a3 0x782098c5af0261 0x16b407e41e18942 0x127613d818281fb) (w 0x10da0a8c59102a1 0x1542256c3ad022a 0x12be02b87f9063a 0x154a1f2c3e50bcd))) (q (q (w 0xf9c2f444b38682 0x16cc20588b0896b 0xddc0d38304896f 0xd041d4840505e2) (w 0xd41a1830c834f 0xe9e1d3840d00ae 0x130617883a30609 0x130e1a181170869)) (q (w 0x32416080a10bf9 0xe61d18039022a 0x7cc077840108d9 0x7c415d82bd040a) (w 0x1172050c261052a 0x172436f40c98216 0x643d140ef8b96 0xb742c280ef0922)))) (q (q (q (w 0x1c3a085c5c90b96 0xa5430b440180aa 0x124600e875088bb 0xca42f444c58f2e) (w 0x23bc3ed846b098f 0x16142cb84c5052a 0x270c4a844c98b96 0x135633a887e8997)) (q (w 0x131c18c44d983ca 0x172c2e485851256 0x2122077c29501de 0x42c3aa44c784ae) (w 0x53412987d88217 0x1d22271c20f0552 0x1d940f284e3098e 0x20415a84b90e76))) (q (q (w 0x1e8439e873f0ea6 0x4943cb85cd0e9a 0x1254264813f0272 0x188424e44e381de) (w 0x1a5433a839b0052 0x83c33c86590ce6 0x94c2e6874d0552 0x1d92279c0810e76)) (q (w 0x7840bc820703ca 0x131c3a4825309e6 0x1cfc040873b0056 0x4943cb87a10e7a) (w 0x1254264813f0272 0x3be271810b01de 0x1312085c01d0f2d 0xf7418c40ef81de))))))) (q (q (q (q (q (q (w 0xbd423d417987c6 0x45c10482be88f7 0x7a617f81e8898b 0x131e10c88990b1d) (w 0x69a264c0cf01b5 0xb8c178837f0562 0xf7437241a786ae 0x43c257435986b2)) (q (w 0x17fc49b437f822e 0xdfc2608437061a 0xd0415883a305e2 0x13061a0837e895f) (w 0x60220bc3c7082d 0x56c1d344e38b82 0x28c19782f10702 0x12ca051c335075a))) (q (q (w 0x76c46a4381897e 0x7840948175025a 0x7aa1d3c14d0056 0x7ae2cf829501de) (w 0xa2e14583eb12d9 0x15a259c0ef1149 0x1e5208bc10f022e 0x7ba279c7870dee)) (q (w 0x95c15e82bb0256 0x98c1b5428d851a 0x13ee1d1842e86d7 0x13fe17182f110c1) (w 0x148608781ef0575 0xaec15e810f0bf9 0x3443bb452384c2 0x6844074527819e)))) (q (q (q (w 0x3ac2bb85d504d6 0xaec15e85fd0fc6 0x178a0d0c2610436 0xc9421a452d87ce) (w 0x15fc0bb452f8862 0x103421a4177839a 0xf9c18c41cd821e 0x101c23d453387be)) (q (w 0x296052824888f7 0x22a415d812b0ff1 0x2282095c257050e 0xc8c2a545358796) (w 0x166c22e453788c6 0x14e609c812088bb 0x11c229ec06f00ad 0x4541604555828e))) (q (q (w 0x156e12c84648aaf 0x10da03bc07900ed 0xec203cc3a90682 0x157645084310682) (w 0x15a2afc5750bf5 0x16641f243438686 0x44c086805687cb 0x1da43008766821b)) (q (w 0x11de23b87528227 0x158621d849912a5 0x159606880cd0f51 0x1cf444c81590049) (w 0x5660198750804b 0x1d922b4c76b0e76 0x1d9c102856b8c02 0x97407a84d68af7))))) (q (q (q (q (w 0x135c10c87e889af 0x17f412e81f3040a 0x11720f9c57b0ed2 0x97405284d793b2) (w 0x29639e81f30bfa 0x7cc052817b08b9 0x1dac39d81590e7a 0x5661cd847e814b)) (q (w 0x22c03ac0750491 0x6144d7825d001e 0x1cf412e80a50ed6 0x13c44a7417b8ad2) (w 0x1d44ec41f38722 0x1cf42b4825d02f6 0x5ee1a281d080eb 0x223a0e8c1170581))) (q (q (w 0x97410c87e90ed6 0x1d92124c5690e7a 0x15ee3b3847f8c1a 0x1fa402b80ed0581) (w 0x97403a81550432 0x3b62b4873d014a 0x92607680510491 0x15ec09180950ec1)) (q (w 0xaec39f82870e9a 0x9740e88399091a 0x1d9c4d787550b26 0xbc10184950142) (w 0x92405589a713b2 0x943b5873b01da 0x5142b4825d014a 0xbe39e807502aa)))) (q (q (q (w 0x28601786030ed1 0x2843b380ab09ad 0x11da050c73d0ad2 0x7d43aa83af0616) (w 0x1d840be817f026e 0x5144bf845d052a 0x1d9a055c24b0eb6 0x28405580ed8c06)) (q (w 0x1d42b480250ed6 0x9601787690e7a 0xb02017c1130ec9 0x94052811704ba) (w 0x15a439e807502aa 0x1041078182804b 0x43c3fc40758086 0x2960e782ba8143))) (q (q (w 0xaea055c1150579 0x772050c2bd0142 0x1a240a841238b3e 0x145209bc56d06a6) (w 0x964234846b040e 0x556079841682a3 0x1e20bec3a906b1 0x103c1a1417f8982)) (q (w 0x60e08b8431086e 0x73e16c82b50789 0x3ce1e380f30829 0x144a0eec0ef0bc9) (w 0x161412d85e512ee 0x80e012874883eb 0x149a036c06d0691 0x9ec2e188af0416)))))) (q (q (q (q (q (w 0x9261cf87988417 0xa8a12ec2970e7d 0xc2e42e819f03a6 0xd0e14a82630155) (w 0x1cfa1acc2890e7d 0x4dc1b143c783fe 0x1bb4343813686c7 0x22fc18086b50ef6)) (q (w 0xac253839b0592 0x1bb43438362826f 0x129c1cd82c90ef6 0x27243ce85f48603) (w 0xf3a1b1c5c30552 0xaa43f943cf81de 0x43421a4415841e 0x176030805c882f))) (q (q (w 0xd24034805302c1 0xe12034c55112ea 0x1e4439f43858b5a 0x13061c889ce88ef) (w 0x40414e85850bf1 0x5143b084a50eca 0x4060a682f5092a 0x25c0b581691119)) (q (w 0x1d9425489810726 0x404226814d090a 0x8a43e244d7828a 0xe4c26b885f0eaa) (w 0xbd412c82a105ce 0x25c2d78753092a 0x12143b284a91302 0x514080844d029a)))) (q (q (q (w 0x60c19683188453 0x16740e783a902fa 0x60c26087548307 0x5ac0b480970452) (w 0xc4418182a105ce 0x125417a82590546 0x26042d787530ea2 0x53424287650952)) (q (w 0x60e0a28101089a 0xd621a840f0069 0x184c0c1c1830ed9 0x4040a684850eca) (w 0x101c2fd4229828a 0xce401a830e8983 0xd61d6810d05aa 0xd418c85d10981))) (q (q (w 0x1d4c11480090e76 0xc4424287650952 0x51412c82a30606 0x4040a6849505ea) (w 0x31421b40358306 0xc64193832d061e 0xea40be81cf05b2 0x8a401a87550b3a)) (q (w 0xc0c3b284a90ea6 0x40412c84850546 0x5340a2816305ea 0x9dc3a94035892a) (w 0xbcc15240c58952 0xb741ba82ff05c6 0x1d9413b8959078a 0x5340a2859d018a))))) (q (w 0x15d40db4101892a 0xc540f483750682 0x1dac1d8418384b2 0xca44508437081a) (w 0xdfc226805f078a 0x73e19e85530ff2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224852409729028),(4,5704785945),(5,1531292598621872153),(6,15975186632399147565061),(8,8560226109437932511365),(14,1040449),(16,1878069769929400345),(18,1499176),(20,10330573028833634754577),(22,37782510923167361946542105),(23,17047716080),(24,92919001399433),(25,532505),(26,1148475633031258151),(27,1139548158973935789),(28,64987179264699843875119200),(35,1108003718182658195),(36,16442687588),(39,222654191878160),(45,10478164998021380833297),(46,99135754527523827993550865),(47,2007140),(52,40047821160970891077406837174342312033),(53,8892375604549595537584),(54,596759038729728515754388160609),(57,15975249690491451785235),(58,777464730353658090669857939469),(59,137451571470483),(60,8892321552557503938656),(62,100065961246871),(63,84628054283738580041015304),(71,15237393443291700338707),(73,16624427273292065200537604),(74,8892362069009554022536),(77,9408839397670125191322),(78,135252212392083),(80,1085473625686343776),(81,574473397164594652662899458144),(82,869298094524915863),(84,963858841145106578),(85,869298094524801120),(86,58337607591929471877439634),(87,89464680070537568997154854),(89,1135037413527871660),(97,12215132311),(98,8449568114609058791465),(99,119308287082633),(100,1085473625686335641),(105,120409141239955),(108,1099003118413873365),(111,84628054252200738265702408),(112,309515538777224425530873626649),(113,1139544860908814523),(114,16106922049),(116,1080994217999425708),(118,16912474209),(119,16980599013),(120,1466500),(121,122609909063777),(125,10478164998022051913753),(126,20273079950280167150831123621585764393),(128,69219046912678106298130471),(130,139104396091436),(131,117651435364375),(132,131957435752551),(133,16980598849),(134,95668317397088),(135,106113677910112),(136,106114550341785),(137,17047715953),(138,106113677860960),(139,106114550341728),(140,1139544861982597307),(141,725166411626971233),(142,38388006895679902000275481),(143,1139544862318362812),(144,9003096604688644874404),(145,70126147101307335890895012),(148,732891635790277062173288349721),(149,132504104689847),(152,29319661241960341291974681),(154,1139511872741286057),(155,2535588433074344540246085917286425),(157,73753035317168062841823365),(161,76473450290564168244592742),(164,15237474508084322050083),(167,1139543212245459132),(168,5111771405590002187492511458820198),(169,573076383388147243197018627334410191708168),(170,139652943274081),(171,96218610196582),(172,2535603289261842370909834196656153),(173,100617059360870),(175,95668787273831),(176,100067236438119),(184,1022576255735541137062188507191),(186,732891937394538162075562434568),(187,77078245444455934121615535),(188,128657693253728),(189,8892235959972576501900),(190,1031444725486919776),(191,596757224750617710660214898784),(192,309521885859327508242703425577),(193,4888645093211547494711579233796192),(196,1279107512498880544),(197,1098999269854716114),(203,1085473625350676582),(208,106115490078889),(211,8892299034559366611040),(212,32039854976019254292553746),(213,9003074083387744747622),(218,10478164998019770097676),(219,604186074354943536047022768328),(222,8892393622246169903206),(226,7221379655909920746056704592617545),(227,108203214755541699262816303),(228,1062977070777835666),(229,71946574860356863271360601993230098436),(230,7969961828124573556832),(231,40047780596160449519379459456270909536),(232,869295894964846688),(238,1139544861982892220),(239,9335178535360066494637),(240,732891635790277066021579030553),(243,12544348983853698449493),(244,8892389116999154401382),(245,139104396026049),(246,122105640140007374858846224),(247,106114751766686),(248,140204713017537),(249,309521885785477477704791334937),(250,626471413208863012381426810982),(253,139105000063169),(254,93694961032856553415655449),(256,1080992017096704103),(257,442408),(259,132506789388390),(261,6368991084355941403851754108723204),(264,216057726263300),(265,9335178535360335134908),(271,13423403111),(272,1080992018975752295),(273,7933059333877948137574),(275,12618577296968697438233),(282,93695551328666912121233430),(283,16845856894),(284,9408979020804519182438),(286,107599010140682712871411717),(288,6789226075725136986262),(291,1144045712696524903),(292,9076798001594171441248),(293,14362927207),(295,137451504091180),(296,100059920670745),(300,15369789542),(301,15772442726),(302,139101174472748),(309,103366643761306),(312,8892402629995650195614),(315,125908377215078),(316,131406874599526),(320,124807925784678),(321,135805726679142),(325,5132046387855243808202041473851489),(326,106115422937261),(328,1139544862318092461),(333,135805726416998),(334,140203907735654),(335,9076870068534930620518),(336,9076843043636752203878),(337,9076870068534930358374),(338,1071984267951915110),(342,9076870065234516426854),(343,1080995317913337959),(344,132506789159014),(345,76473782561668017872805990),(346,128108474212454),(360,131403183644839),(361,8892326057257448579174),(365,70126147164364328548991108),(368,1049464070926041191),(369,16577650790),(376,118210990497894),(378,17114783846),(379,135803042062438),(383,132507192090726),(384,8458074324795143337359763824779289),(385,140203773485158),(389,74357498213465677387620454),(392,140203772993638),(398,132507191599206),(399,128106460668006),(400,131404995551334),(407,1031442525658071142),(410,8449577170191993077862),(412,114912724066400),(414,132505178579040),(415,9003074083389892231270),(416,132505178546272),(417,139101174177888),(419,132505178087520),(420,941364485729419361),(424,9003074083390160969830),(428,106115557187628),(433,2576158206762293985638467903086633),(434,1531274456747122756),(436,7969961824275611672678),(437,106115422855321),(438,11342749842),(441,1139543212245418086),(442,9076883580983482564710),(443,1085496717242605670),(444,8781695138458540515430),(446,8191322758109136601190),(447,72846340857886445178503264),(448,8892393603552794452064),(450,4605438757239141006398939833099897351342276646),(451,1085496715363328102),(454,12618144956902162473030),(455,74357719574409954863661158),(459,84628386424220446141784089),(463,119311441764448),(465,119311441666144),(466,119311441272928),(467,49183545469678380126444314332902924311),(468,119311307448416),(469,119311307055200),(470,119310501748832),(471,977398781111894113),(473,977397680794959969),(475,124834135183648175243829307),(476,132507057872940),(477,124826092304153396034289690),(482,9003074085041038983270),(483,132504104607788),(486,14362271847),(487,76473561187226684067741798),(488,12544240887017079742541),(489,12544348973408136634436),(492,9076883580983482826854),(494,121510733455456),(495,139103053766752),(496,9335106469518751998149),(497,121510330736736),(498,1139548158973935712),(499,139103053652064),(500,139104395894972),(501,995415378645057633),(502,138553297895521),(503,1135028616763637857),(505,9003096601389707141321),(507,38387305919409498479771664),(509,1139543211641413805),(512,1080961228892078239),(513,37782916774056632907169843),(514,122610245099616),(515,140202699612256),(516,122610244640864),(517,140202699579488),(518,122609976205408),(519,140202699120736),(522,11585127268431583174698),(523,8191327260607440429152),(524,7708157486397560813708492415868988),(525,1085498367449604297),(526,106393699810843989130215456),(527,122610379333728),(528,122610379268192),(529,122610378874976),(530,122610110439520),(531,122609573568608),(532,121510599204960),(533,121510598811744),(534,121510061940832),(535,999920078052524128),(536,999920078052130912),(537,115460643593078191449555006),(538,999917878492004448),(539,990910679237263456),(544,3800475185030400983044),(545,8892235975917911220369),(546,100067437772967),(548,75566866754954021261688934),(549,8892235973167320187033),(552,8376927351593282970459234346778646),(553,1022438076189417623),(556,2535568626033715974157838368186404),(558,139101174423716),(559,1042378157802076468892043608100),(563,132506788896870),(566,17114710238),(567,74357498213481072429416550),(568,5679292583396372769270805337014276),(570,9335137998565373460582),(571,1085495068914892844),(573,9408965510004562772064),(574,18777536190788711387962550160942465049),(575,16107151457),(576,93696436957031684169343001),(577,75566940623002805772632166),(579,8560307181928007909478),(580,304567405619033304684401311766),(581,126035128903320455160176685),(582,12953428137),(583,1139536613565079654),(584,1572991),(585,9335137998015416631398),(590,777464730353653582121756917764),(598,8117504251668567629920),(599,596756015640326151694317305952),(600,128108473950310),(601,139104396026076),(602,1139540461855670368),(603,1148550411902967904),(609,8191327256760424734816),(610,1085473625686024288),(611,9224471039422762508390),(612,10478164998022051921939),(613,9076667379610442473604),(614,124826092376219787239112746),(618,1030000267533317364722014912537),(620,1030000267533317363072747470873),(623,135252883726502),(625,309516143387856812470385877033),(628,732891939054749633958316810245),(633,1022571721747150178252203802646),(637,8191345278856522702944),(639,8154447287659701805158),(647,1139548160047718573),(653,2292187135104995111894308496736260),(654,314470925933374892578030592041),(656,7121289990348513484896),(657,106115489931360),(658,33854018603831622046941230),(659,3911052049635980042244),(661,8892393622246639665327),(662,9335178535360133701728),(663,999917878290677856),(665,139103926198368),(666,999913477223743581),(667,604187585733610511715073278157),(668,9003096604688644874409),(670,62870636657588969543925896),(682,46524764843183085725897970215934820356),(683,869295894964674656),(684,2580781),(685,9003074085041038721126),(686,596754202436073183732005273696),(687,140204511764702),(688,13134545706773861965860),(689,7261360160768445546277880891457540),(690,3911052049636785348624),(692,192),(693,16107167869),(695,257522661221276436268543426585),(697,84),(701,16913399905),(738,7221379650771432515789579843346473),(756,139104060407996),(758,11437553315291949621270),(766,106114751733918),(779,1098984424568447140),(780,216056316706820),(781,218255339962372),(783,220459195646028),(784,15384967403577287188485),(785,164384102629452),(786,15827612679809471152133),(788,217706389553168),(791,3547417),(797,591770401612141241859758727209),(798,215507366297616),(799,126034132481866612198375459),(801,124825206662251983023669283),(802,224853215133712),(804,126035018231867610875183154),(807,25993897577256564964868112),(808,3350807),(812,3514649),(813,1031430429889413293),(817,137451504246938),(818,3547421),(819,3481929),(820,3481959),(824,1837537374759501869),(829,3547433),(830,1058449279075893418),(834,3547437),(835,126034354072504369630486533),(838,3449143),(841,3547447),(842,3383611),(843,3416379),(847,3547451),(848,12617996332616766644249),(853,2761031),(854,107598678076773038303813667),(859,3252585),(860,131403519107230),(861,124826092412252981700476978),(862,217710416576588),(869,3449173),(873,3383639),(875,3137879),(876,10330901809199625478152),(883,3514721),(884,12550824068),(886,3416421),(887,3449189),(891,3383655),(893,3449191),(894,8191327264458147430550),(895,1139543212447015105),(898,11437553315291949621286),(907,604184865318429938479321612420),(909,93998336303003415255498774),(910,12544200349672429658117),(911,314463368523486144181328592904),(913,3416445),(914,767561209928672056132652630020),(916,309521886043754414385807376444),(919,3383679),(949,153),(950,24),(951,2576083919175749546769181778845718),(955,3911115109376611991556),(957,3416405),(959,3481957),(960,703177749784870123635600523280),(962,1026915284316102803),(963,3383607),(964,287235338559208272290812108841),(965,106115489988777),(968,1085495068914892973),(969,767558490878613613991604568089),(971,16980598910),(973,886400735498763035597200613417),(975,9076798002144061595798),(976,15369281682),(980,3911115109377417396240),(981,2548009),(982,1139544860908814509),(983,8892402627796627103913),(984,1253460),(985,8892393620597372362897),(986,11342749740),(987,869289847181066376),(993,267425577441670136964386725924),(998,1148557009576886492),(999,1026942225304035460),(1005,16980598988),(1006,1139548161255899324),(1008,2007164),(1013,124825391183743613369991209),(1016,13134568225872584286281),(1017,94905362591999278646181930),(1020,132504104607902),(1022,132503030800542),(1023,3121463),(1026,9408979020804519690448),(1031,1098984424501346468),(1032,1031430430090625177),(1033,106114214731921),(1036,51513588684945883987831368965108867097),(1037,732891636823294734149783724068),(1038,93695551328666912121307177),(1040,73753035317191153861034117),(1041,128655344099495),(1042,93696104717478324525719593),(1043,8892393620597372362921),(1045,15348087416881559027720),(1046,84627943648310134728556569),(1050,812119194395164532798566768648),(1051,1531279405153427529),(1053,1139536612759584937),(1054,287236245069096510587331256361),(1055,968375087236694163),(1061,27203635112165480195047428),(1064,13423091849),(1065,1139546511585804493),(1066,84628054252212832490905608),(1068,84628054391824972708519944),(1069,12544308442111270363204),(1070,16040427691),(1076,12544308438262644121625),(1077,995415926790119602),(1078,8154384221869138354346),(1080,968375087236792479),(1084,13208364209366676987945),(1085,12544308438262711230483),(1086,90673421238057828771725329),(1088,139104999932097),(1091,13208332683067693391913),(1093,12544308441011288948761),(1094,12654862782119964491784),(1095,117658348617879),(1099,30528955996465790573682713),(1100,16577388646),(1103,137455464071294),(1104,999920077515260000),(1105,973123633853098195695608438866),(1111,94905178124557991190831130),(1115,115154464377298079441371204),(1116,1715922041469313092),(1118,9224480056518695936147),(1121,232759024658453856363122933785),(1122,106115221528736),(1126,12581075805825126285320),(1127,2352977417163207235220784388685832),(1129,1085473625417818272),(1132,9261373532570816012486),(1133,12282388612),(1135,106114684551229),(1138,76473782561665817708634244),(1140,1107988325019869334),(1143,139104127590618),(1144,100067035119783),(1149,2810197),(1150,292188911588520834529724375110),(1151,2393542227604802178607948161531912),(1155,100066162573463),(1156,74356907868128918665347224),(1157,107601666485343975495213154),(1158,11611185298),(1159,9002984002601856041053),(1170,1085493417231065254),(1172,596743925312056704696082268300),(1177,139104396091610),(1179,1026937276964839561),(1183,9076626847213527654544),(1188,8449545644995675234437),(1189,309517654213071936777011822651),(1191,37783433354948290946965564),(1194,999917328065290387),(1195,1237124),(1196,132507057823962),(1197,7932928714643804110992),(1198,1107988325019869350),(1199,3800421132487614603289),(1202,20273079937896535517608669670483050521),(1203,1067482316921069746),(1208,132507057733676),(1210,1085498367650930864),(1211,1139548161054449852),(1212,1139548161256030396),(1213,138554573095021),(1214,968375087236792486),(1216,747653619948109896),(1217,109957136162841),(1220,128657827537100),(1221,139102248345788),(1222,8634071634176523067570),(1223,9335137999664684048585),(1227,72846340916446986914766993),(1233,16107151425),(1235,118209849516164),(1236,73753035317191154129772708),(1237,1351826),(1238,73753035317191154599526564),(1239,213),(1244,15302557813),(1247,9224444023324234522794),(1248,116554742833239),(1250,125732122559045669837373448),(1251,109958210052137),(1252,93696436957031684236566569),(1253,1607835650412421188),(1254,1031444723809083557),(1256,4888645092908910103338716476342445),(1258,1148557009576755388),(1261,92366024007753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2459797,get4 s2459797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2459797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc640e7805f07e5 0x12543b289590306 0x964226801d0ea2 0x73e47781128307) (w 0x25c1a78593119d 0x7743b342298722 0x2604040873b0452 0xf141628145089a)) (q (w 0x1d4c24a81c90b3e 0x77414a811283bb 0x1da400e8751039e 0x4043aa81830952) (w 0x5ac0b4814d028a 0x17aa080c0350ed2 0x1d4c247829507d6 0x1da400e87510952))) (q (q (w 0x11340248101006a 0x1d9c477814d01de 0x12cc15983ea8227 0x12407781130eca) (w 0x113424a814d0ece 0x1da408086030202 0x1d92024c9af006a 0xf7c44040c5818a)) (q (w 0x1d9c077801d0ea2 0x25c44686a08203 0xfe44e0876b0e76 0x260406287550202) (w 0x5340a287650952 0xd43b4816b02d2 0x1d9c37f844d0092 0x1da400e8751092a)))) (q (q (q (w 0x1d40d940c5806a 0x1c8439686950d0a 0x1da430180c48203 0x25c3b64113806a) (w 0x151429a85dc8307 0x1d540db859309ba 0xe0c18e839f022e 0xcbc1ad84050546)) (q (w 0x2340c1875b05c6 0x60e2cf831304b2 0x1cea0e7c2a900e9 0x19140db80290756) (w 0x17d425580e705f2 0x13d435e85250d6e 0x113424a84dd0ce2 0xe2c2cf85bf04b2))) (q (q (w 0x39c0e781b281cf 0x59c0b281690296 0x1241da83130b52 0x1fcc0ca81130a7e) (w 0x1e4439f827d04d2 0xaa40a68259092a 0x1da406285bf041e 0xf740c540e7806a)) (q (w 0xd7c25582f9036e 0x156c35e87a10d6e 0x73c0d984dd09ea 0x1cd43f9819501ce) (w 0x17b4345868d0d2e 0x167c39f827d0306 0x514329867f0f22 0x59c0b28169092a))))) (q (q (q (q (w 0x964226801d0ea2 0x1241da8313029a 0x44c29f80c50b7e 0xd43b482a9041e) (w 0x1d4413e818281cf 0x1e1c2f685bf003a 0x12540a280e708ee 0x1240a6825902d2)) (q (w 0xd43b48113018a 0x4162800c81cf 0x6cc26e8671078a 0x9f41348071039e) (w 0x17b43c8859f0e7e 0x1cb43c386950d0a 0x83c15480e70e42 0x5940b48495028e))) (q (q (w 0x53412c816b02ce 0x3142df8049076a 0x156a006c0350ed2 0x39e2cf8287139a) (w 0x154c45084090ff1 0xfc29e418386fe 0x10dc45083ab0812 0xc742a38545022e)) (q (w 0x112417982a5009a 0xf742eb83130dd2 0xb7c00c84688317 0x9642ce817d0316) (w 0x62e14389cc82fb 0xd3c04b8391119d 0x26b439d82f91302 0x62c23482c51022)))) (q (q (q (w 0x164c12c844d00be 0x694073817d0eaa 0x1da400e8751092a 0x44c00684770e9a) (w 0x5a424a814502c6 0x53412c803502d6 0x176401780c50092 0xdd2006c035018a)) (q (w 0x114a017c5e50aea 0x162c1d0822305a6 0xa9442e826c8093 0x17e24382f10b0a) (w 0xa9413185470575 0x1f84173873b0232 0x180c1f6838d0d42 0x743a8828707f2))) (q (q (w 0x233443440c586c2 0x1cec073c0970722 0xd041bf82bd04c6 0x165402f875b018a) (w 0x1d4414383cb0ec2 0xc6202fc21b003a 0xe4c1ee83e30cfa 0x6c4021818f0aaa)) (q (w 0x1cb431786850366 0x16442df84f10bba 0xb4c39d87670eb6 0x17c3aa808707d2) (w 0x12540a6814b028a 0x5ac0b3816502d2 0x129c3a984a50eca 0xf2c0d2800d0ec2)))))) (q (q (q (q (q (w 0x1da400e8751050e 0x177202fc21b006a 0x21e2c885bf09e2 0x13740d8818f04d9) (w 0x1d9c3f085cd0232 0x1b543428723010e 0x59c0b2805f0dba 0xa1c1e5800d0ec2)) (q (w 0xd43b4801d0ea2 0x21ac499405f8436 0x1d9c3f080c58232 0xa1c10d805f050a) (w 0xd43b4801d0ea2 0x343b084a50eca 0x1fcc2ac81b080bf 0x1aec227845e8227))) (q (q (w 0xdf43ad834f1382 0x1a043c385ed011a 0x170c10785a90cfe 0x1ccc2fa417d8eaa) (w 0x1d429283f70d2e 0x5f443e81b3008a 0xefc1de8113032a 0x137449983b507be)) (q (w 0x5940b4814d0296 0x129c3a985a902ce 0x170c154820f0796 0x26e402f874d04f6) (w 0x743a8829507d2 0x12943b280350ed2 0x17d2089c00d0ec2 0xfe41c6817d8dae)))) (q (q (q (w 0x12d43ad82e70a32 0x1f6c24382a10546 0x44c2f285850afa 0x166c14a83e90eaa) (w 0x16a424a814d028a 0x12943b2801d0ea2 0x343b084a70ea6 0x17c3a685c30552)) (q (w 0x21a089c0350ed2 0x44c3b384f10202 0x17c3a682a904f6 0xd43b4816702ca) (w 0x17e1e5800d0ec2 0x21e3b387e1023d 0x7cc3aa860302fd 0xa142df801d0ea2))) (q (q (w 0x12430184ae8203 0x1d44080875b090e 0x12b2080c761003a 0x4043b641138682) (w 0x180c0894087810e 0xa543b381010e76 0x1da400e8751010e 0x1d4c252876500be)) (q (w 0xd40068761094e 0x17e0a2814d092a 0x24340e080150009 0x1f40aa837c810f) (w 0x121c1ae85850cc6 0x1d541f480ec80fb 0x2fc32986d30d42 0x1d6c1fc8393012e))))) (q (q (q (q (w 0x8cc15f807d01f2 0x1cec14981ff028a 0x1da400e875106d6 0x39c3ad407d8e7e) (w 0x1d5405fc4af07b6 0x14243b385910106 0x1d8403e83410aa6 0x1d441b5873b03fe)) (q (w 0x1f639f8769003a 0x1d842c88361017d 0x1d541ee8078817f 0x142c3b38319017e) (w 0xd041bf85530a12 0xc2203cc38703fe 0x21c00d800f0a8a 0x21e00282f1054a))) (q (q (w 0x4743b387e10521 0x2243aa80870eb6 0x1cec03e8079000a 0xa4c0ff814506d6) (w 0x1cfc3b4801d0ea2 0x11c41c8875480f3 0x1a4432c8007135e 0x54494407d83fa)) (q (w 0x1d6c17882a5063a 0x7fc042873b00fa 0x1f63a6820f0526 0x25c0fe83910e35) (w 0x1f40024087869e 0x1d34154801d0ea2 0x52c0a2890d0ed2 0x17c03c873f028e)))) (q (q (q (w 0x12943b284a70ea6 0x5a40b5800d0ec2 0x1f601a814d092a 0xb9c04380830ea9) (w 0xdfc15f40bf8b52 0x14642fa83f90682 0x1a3439a80bf054a 0xa4c0ff85a903fa)) (q (w 0xaa4107801d0ea2 0x2fe3b4874d0b86 0x194c1c4872f0865 0x3e438f80c1011a) (w 0xafc2e182a90b52 0x1d5425785190732 0xbc41ae8049054a 0x2fc3ad82e3090e))) (q (q (w 0x1d3403e80810e76 0x5340a2829300f2 0x1d4c0b58169092a 0x17c39f81ff094e) (w 0xd43b4801d0ea2 0x343b084a50eca 0xd615485f4801b 0x12604b83910179)) (q (w 0x165c25983e1079d 0xef421a405f86e6 0xd041d6837f0226 0x7fc14482be80f3) (w 0x2fe1a0841680fb 0x19c2060c5050e7d 0xad441040e78ca2 0x4fc39f41018282))))))) (q (q (q (q (q (q (w 0x13b42cf846b0227 0x140c29b411d89ba 0x167c09c89a8823f 0xd04158837e827f) (w 0x55614c873e8297 0xa5c0ff89d107f5 0x13c0f641658a22 0x5a616b88e4809f)) (q (w 0x5ae1a084b90aa5 0x98c0bfc8d30e7d 0x6e439f418b822a 0x66e0cd873e8373) (w 0xd2a0e7c0ef0a1d 0xdea0eec431064a 0x33c1aa80730dba 0x22e42ee4073842e))) (q (q (w 0x186c03f8628819f 0x4b411a81e303b6 0x7841d3812902ea 0x29203fc14d0056) (w 0x4a64ae88e9050e 0x1cfa096c2930e7d 0x70439f413d827a 0x6ee0dd873e82eb)) (q (w 0x67a0dfc1bf0e7d 0x694106419f834a 0x76e0fc873e8383 0x145a0f1c1a50a25) (w 0x69428a41ed834a 0x6760ce873e83f3 0x1cfa026c1a50099 0x21b439f41ff8f6e)))) (q (q (q (w 0x88e3d6873e841b 0x1cfa0f7c1ef0e7d 0x231439f42298cb6 0x4d609a873e846b) (w 0x1cfa144c1a505a1 0x6943c24037806e 0x2ce0d280b28527 0x50a0efc1df0e7d)) (q (w 0x123439f4143834a 0xa660d28400852f 0x1cfa146c28d0e7d 0x9c439f42918522) (w 0xb16290873e84e3 0x7d20a8c1a502a1 0x69407441f5834a 0x6960d2830a81d3))) (q (q (w 0x1cfa03ec07d0e7d 0x73c39f416582ca 0x94c04b871e839f 0x77e2e481de85a3) (w 0x19242ee834d121d 0x242c10785c104fe 0x1bb42c8843b09ce 0x164422d42d38e46)) (q (w 0xb76129889685b3 0x1f3a16fc2530059 0x482185c3710036 0x64c31f41218976) (w 0x3f434386690ac6 0xaa4107868b0d1e 0x16540a682531392 0x4bc2e1849b0876))))) (q (q (q (q (w 0xc3e47d86a081fb 0x5620f9c28503e5 0x19143384159850a 0xcbe0cd81ba864b) (w 0xcda035c33d00d5 0x10141d8406180c2 0xec219bc4371142 0x10dc45087f9081a)) (q (w 0x1d440b287da8697 0x166c2f2810b0b92 0x1fa082c10502aa 0x1fe015825310aa) (w 0x1174263807b0f41 0x1f203dc25901de 0x7bc15f410b822e 0x416148810482cb))) (q (q (w 0x10b42a842918b36 0xd7e221805686ab 0x4162cd81430209 0xc920a1c47b0ed1) (w 0x17740c880d1019a 0x1a64393826704d2 0x1fe42ab43258b82 0xc340b4893686d7)) (q (w 0xba42284169860a 0x1f342ba85f886e3 0xdce27c85c70842 0x13e41bac59b0f99) (w 0x14a42e385f886f7 0x1794147819e870f 0x5dc13883870aea 0xdcc2a7840f0b8e)))) (q (q (q (w 0xc1a138c52909f2 0x92c22382e10616 0x107c138823909b6 0x1ff402b806706f6) (w 0xdcc402854f02ee 0x13e429484b7081e 0x243a840678b8e 0x8e63aa81778e76)) (q (w 0x19e294806708d9 0x352138c5331141 0x26c3aa828f0106 0x275439d83190012) (w 0x19c215810d10a6 0x1d4429885810aea 0x1442e385fb08da 0x9c2028c06704e2))) (q (q (w 0xf2418c409b80ce 0x26c21580eb10a6 0x1604298805100ae 0x19c2e385fb08da) (w 0x15d42a287cc80a3 0x26e2e385fb08da 0xdd2028c0510852 0x101c4998051083e)) (q (w 0x26c217405180a2 0x144499840707be 0xf7c2af87cc80a3 0x26e02885c7080e) (w 0x19e04d80670631 0x14403383e706e9 0x24ca033c1f100a3 0x144440806707be)))))) (q (q (q (q (q (w 0xac16840518b8e 0x22bc0c8856480cf 0xa5425a409b84ce 0x14aa06ac9330632) (w 0x7ea075c117085a 0x3540f8c4f90b92 0x35602887690922 0x14602884910ed1)) (q (w 0xc72138c40509f5 0xa3e2a9854f05c2 0x142168c31d0a99 0x3542e583df1102) (w 0x664068862280a3 0xaf206ac26704d2 0x6e20ccc263050e 0x540ff81db1046))) (q (q (w 0x4f609e8295001e 0xc620dcc2870141 0x9642cf83f300f2 0x265a03cc34103d2) (w 0xc3421b803b09fe 0x52c17883a30146 0x129c3b040a38682 0x9f43a641ff8ea6)) (q (w 0xc2e47884da860f 0xfa2186c28712cd 0xd143d94373852a 0xdd612b80a0868b) (w 0xdee2ee87ff1391 0xe1e1d184050869 0x2621c9c259098d 0x1c406681b301ce)))) (q (q (q (w 0x94c0b6816f01a2 0x1c1411f8075115e 0x34349869f0d0a 0x83c15485bf0b52) (w 0x266082876680e3 0x1d9c3f080c501c5 0xa92062c2870436 0x4441618547088a)) (q (w 0x7dc15d40cd84c6 0x1834162823481c7 0x1d944d18751025a 0x1b6036854a81cf) (w 0x1ab432181670361 0x4bc21f8193042a 0x1d40da849c820b 0x102c3b44075841e))) (q (q (w 0x37608180dc82cf 0x13c43b387e10bc9 0x172c440416d89ba 0x137c052824482df) (w 0xbca052c2570432 0x101c3b441b18892 0x6d627e89be8367 0x1d4209fc4bd027d)) (q (w 0x16ec023421584a2 0x8d627c8474808f 0x6d20b7c3df02dd 0x15e406c41b58b92) (w 0x8fe1cd871c81b3 0x14e20f3c59303cd 0x81c0f442518976 0x68614381a083d3))))) (q (q (q (q (w 0x402162c2050701 0x95c094410184b2 0xe9e2cb83ce8253 0x782159c5970565) (w 0x16b43cd41e184a6 0x2ae12f80aa8757 0x12ba05fc3ad017d 0xf5406e41a7834e)) (q (w 0x97e1c8894e81bb 0xe21dac5930915 0x15e40fa403984ca 0x21e2d7808683eb) (w 0xd8a039c09100e5 0x16ac1b840918b4a 0xdc62cf89ac86c7 0x10620e2c5930389))) (q (q (w 0x164418043c58b26 0x4de2ca81368603 0x72a145c28b00a1 0x125c16941cb84a6) (w 0x9f613e832485a7 0x1fa04dc27b0135 0xe843cf407f8736 0xe862da8768864b)) (q (w 0x1da21e4c5b30ed1 0x17443b443cf8b9e 0xbd617a876887c3 0x1da214ec29d0ed1) (w 0xc443b443f78a62 0xfee20987688623 0x1da2200c4110ed1 0x103c3b443038606)))) (q (q (q (w 0x10262368768880f 0x1da2205c5f90ed1 0x17bc29d440d8bee 0x91e2f78246881f) (w 0xbca208c40700ad 0xc0c20682ad02ce 0x37c416441384b6 0x216206fc39b0056)) (q (w 0xc9437e4417872a 0xd5c1cf83c902ce 0xd5e2338826864b 0x1d243b582dd0e75) (w 0x1d841ab80990e7a 0x1764283898b0ea6 0x1d5414a83a700a2 0x1f0a04cc1f10632))) (q (q (w 0xa54148812f02da 0x1d541ea80510ec2 0x2642e583a700a2 0x8143c540998ea6) (w 0x1cf40f8c29502db 0x1b204cc09905bb 0x140410382b305fe 0x17e02880ef00be)) (q (w 0x84a036c3730131 0x57204cc5790b0a 0xc7404c848708ba 0x141c2a5801106ae) (w 0xddc17883190676 0xc1204cc06d0562 0x111419080c9075e 0xb5c1ab85530a96)))))))) (q (q (q (q (q (q (q (w 0x14424983190a0e 0x67c1e342b38562 0x8d4145854d03a6 0xcec18c82ff09f2) (w 0xba0cfc2b10566 0x7ea017c5c909f2 0xaa40be41d38a0e 0x1d242d383f9071a)) (q (w 0x2943aa875b0e9a 0x173415082e702fb 0x74c2c2857d0b7a 0xcec283854b0a32) (w 0x2640cf802f0632 0x1b41588051000a 0xbc40be409987d2 0xfa4036805105ce))) (q (q (w 0x74c2de85cd0a32 0xcec283854b0506 0x1b4158802f0632 0xa2c0d283c6805f) (w 0xc6427c8235037a 0xc8417b8281131e 0xfa403682b1005e 0x13e44bc83d8805f)) (q (w 0x15d4150417d8b92 0x15f4150419f8af2 0x5740cf85e50b0a 0xca4184803b0192) (w 0xd142f48357063a 0xc6419d8507131e 0x264001802f02fa 0xafa017c06d0562)))) (q (q (q (w 0xb9418480c700ca 0xe241d7403b8006 0x14401d80cd015a 0x151c1de83bf0626) (w 0x15140b485e7063a 0xfa415885e5054a 0xbc2e5806d029e 0x14008845c8077)) (q (w 0xec06483af12aa 0x5a42f383bd00a2 0xac42f282a50a8a 0x172c036814f07d2) (w 0xb941af4011805e 0xdf40568003014e 0x440cb844b075e 0xc742a3854502d2))) (q (q (w 0x53c1588051054a 0x179418983e900da 0x172c2f383bd077e 0x98c08d4003805e) (w 0x15407182bf0023 0x1440ae844500a6 0xc0b680a50077 0x98401d40038b36)) (q (w 0xebc0b48545054a 0x53c158805104c6 0x226417183e900da 0x172c00185750bca) (w 0x152415d403b805e 0xb0c10280cc80cb 0x1940b483af0222 0x22642f2803b01c6))))) (q (q (q (q (w 0x144001857505c6 0xfa4036814f0562 0x23f2001c02f0b96 0x22a01dc3f91382) (w 0x6611882930032 0xf2c3ad85a70075 0x26e402887551102 0xbc2e5814f07d2)) (q (w 0x1b400182f105ce 0x7dc1684003852a 0xee14e840a805f 0xe00182f50f2e) (w 0xc62032c3070ecd 0x1cea036c3e1079e 0x1d843a9873d026e 0xafc1f7842c8133))) (q (q (w 0xf62053c0030aa2 0x89418c825b0362 0xfbc1a0842d0582 0xc1f885a1014e) (w 0x4415d40a78aa2 0x9dc0f6812d057e 0x57402980550692 0x15442a6800307ba)) (q (w 0xfb2008c0a7062e 0x2ca008c0110006 0x4b411582250906 0x4421682bf0582) (w 0x153400180a7077e 0x16fc12f40118aa2 0x29e3b3875b0e76 0x2632033c39500cd)))) (q (q (q (w 0x2b619682870436 0x2b4063c31707e1 0x1cea064c32d00a2 0x29a066c75b0722) (w 0x38e3b3874d04fe 0x98c028811189ba 0x48a064c7550192 0x15405f80811356)) (q (w 0x6041b784c68247 0x1d240dc874d0b82 0x168412a82530ea2 0x1d8439e873b050a) (w 0x9341e580510ece 0x13441dc84d309ee 0xcb4028831907e2 0x5b61d0889e82bb))) (q (q (w 0x1fe40eb83550581 0x118426f887102be 0x16ec2cf858f04b2 0x5b409680e30166) (w 0x1d240dc821906ea 0x1d5412a82530ea2 0xefc1ee873b0e7a 0x1440ae83bd0782)) (q (w 0x5763b5824d09ba 0xe84042809d0009 0x5f62cf8392813b 0x27c08a80f706d5) (w 0x1441f883c306d6 0x58c012409f865a 0x10220cbc15d01ef 0x744211819f87ee)))))) (q (q (q (q (q (w 0xd1c01e41a58582 0xc6201ec551031a 0x5fa0d8c06d0286 0x2241f841bd822e) (w 0x1404183f08113 0x22619680510112 0x85439d41d3862e 0x12fc1a087ae842b)) (q (w 0x8d610282c08463 0x154425d81ed052d 0x8541028235085a 0x574126832d00a2) (w 0x8563b581d3032e 0x95609c81ed0f69 0x1213bc9890811 0x167c0a888bd0026))) (q (q (w 0xa6c13c817f03da 0x1514123849106fe 0x9540c381d7031a 0xc642a1854700a2) (w 0x58414e4279899e 0x65c18c83c104f2 0x133c12a818703ae 0x151c0ae8051065a)) (q (w 0x57610a824d0a86 0xc60c680810061 0xfdc248812d0141 0xc641ee82388103) (w 0xcb404081bd0143 0xdd2040c76b099e 0x2740bb4187825a 0x2761ee87550922)))) (q (q (q (w 0x91c05381d712f9 0x5f404e81a5013e 0x7b42a384dd0432 0x1d541df83c1077a) (w 0x133c18c828507ba 0x1443b38081065a 0x51411f8980813b 0x1c1439e881d00ea)) (q (w 0x7b422682790552 0x1a543c3820f099e 0x1b2c39686650e42 0x97c2c985dd0e4e) (w 0x1443b382850b82 0xfdc0e8407589ba 0x6e43a6854700ea 0x27e12a803080eb))) (q (q (w 0x5741e580750ed9 0xf743aa83c10102 0x1d2419684cf0632 0x14404f4075813a) (w 0x27e2a384cf0a86 0x53423c83b50df1 0xba404f873d13b6 0x1d4c1c583a50eb6)) (q (w 0x43405f85ad086a 0x12440bb83f7053a 0x1d5404e874900ea 0x1d9c18c83bd07ba) (w 0x2042a2851909ba 0x1d62678051065a 0x2063bd87230789 0x1dac267832d0141))))) (q (q (q (q (w 0x27e0288766813b 0x2861d883c9113d 0x1e1c11d88df0805 0x1d6c04b800b0d8e) (w 0x45c21a80a1070e 0x5342d6873b07ee 0x1a2c33a88188143 0x9d409680810806)) (q (w 0x4361c382bf0ea6 0x9fc4e480810d15 0x43415b826b0e9a 0x32412381c303aa) (w 0x57426e83cb0142 0x27c2a28547099e 0x1d241e183c1077a 0x1cec130873d04ae))) (q (q (w 0x1d5403a809d04c6 0x1d3413f837a8143 0x7542df826b021b 0x10d415b811707ee) (w 0x13741e580a10716 0x27c2c9854502ba 0x95c3a483c3077a 0x27413087550e7a)) (q (w 0x9640f6409f80ea 0x8ac112812d0b1e 0xdfc06482e3057e 0xf041df809f053a) (w 0x133c2a1832d00a2 0x1d404e85450a8e 0x5e4267832d0632 0x11140084075899e)))) (q (q (q (w 0x544009803c8023 0x7b4018818d0b3e 0x10b418b817f04aa 0x814118855107e2) (w 0x1d4196805104c2 0x6c38b4031935e 0x9642cf809d82a2 0xfc40598317045e)) (q (w 0x1524216817f0586 0x27e4d7832d00a2 0x22f421a82e30761 0xfc404583bd0782) (w 0xcb402882590b3e 0xef411781228143 0x1440a080a107e2 0x15443fc837f135e))) (q (q (w 0x2741968075013e 0x14427b859f04b2 0x15441e389af065a 0xfc204ec075013e) (w 0xf1c04e80a18166 0xcb4028809f0aa2 0x28204ec9af00ea 0x1444d783c7065a)) (q (w 0xcc404c8766813f 0xf2c028809f0aa2 0xc44d7875500ea 0x4204fc09d04c6) (w 0xb8c15183190782 0x13dc12c81b10192 0xcb404e8257013e 0x4601889af00ea))))))) (q (q (q (q (q (q (w 0xde405680790221 0x14427b82590362 0x1d44d78755065a 0x15441e380a10562) (w 0xcb402883410562 0x50a018c9af00ea 0xcb40e983190782 0x1d343b7875280f3)) (q (w 0x44204ec73b0e7a 0x1e44d78755015a 0x14419681ed0316 0x1e60188011040e) (w 0xc04164802b1389 0x1cec39e87610ea6 0x260c39d409f8ece 0xac046882a8193))) (q (q (w 0x1d843a983890602 0x27c173873b0e7a 0xefc03c82e30ece 0x5742338495077a) (w 0x7b40c580c90796 0x441038051065a 0xc644d787550062 0x1444d780c7065a)) (q (w 0xb244e54011865a 0xf2c3b087530fe2 0xc6064801109ba 0x98410283550469) (w 0x12544e380750e7a 0x3c01e40798022 0x12ec09c8095001f 0x54a01ec261040a)))) (q (q (q (w 0x193c12b85bb038e 0x2f406f80290e92 0x15b41a9872700fe 0x1a2c37c86550cea) (w 0x1ca42ee80a704be 0x16fc01582850102 0x1cec3a9873d0b26 0x30403c803d0ece)) (q (w 0xf2c02880c90062 0x169403a815d09ba 0xc63b585730022 0xcb402880a1030d) (w 0x102405680e2807b 0xfc41de8387017e 0x1d542a881f7022e 0x1441a089af0972))) (q (q (w 0x1d427b832d09ba 0x1e4018827680f3 0x1e627b832d00ea 0x286211819f022d) (w 0x102412785bf0219 0xef41e083c30166 0x1d241f884dd0796 0x1e42c9873d007a)) (q (w 0x444d787550462 0x1d9c0ae832d00ea 0x1dac0bb401180a2 0xef403a8408807b) (w 0x1244008803080eb 0xc32018c08900ea 0xe8420540758436 0x59c1e4824880f3))))) (q (q (q (q (w 0x2b61e4840c8113 0x66c13640b382ce 0xa7c05982f2817b 0xf3c18582ac8167) (w 0x1d4a05fc2f50606 0x31e3b287610946 0xea06fc167113d 0x12a01dc2f500da)) (q (w 0x5e0df81bb002e 0x90a05ec2370179 0x3a41f5410d8512 0x4461d080a481d3) (w 0x102420583c901e5 0x86c05e40f3846e 0x227c08482f4817b 0x42611b840904da))) (q (q (w 0xde2091c1b302d9 0x7ba0a1c4d1099e 0xc42174151880e 0x5764ba803a82a7) (w 0x104a0b6c23700f1 0x9ca0bbc2f5079e 0xe8411b816d021a 0xb2442d82d8821b)) (q (w 0x1d842ca81ff0ea6 0x1d54004876c82db 0x1443b240098ea2 0x8dc44f41798ece) (w 0x5fe0b383c902fb 0x54e1a081530701 0x1d4a0c5c8b70bb9 0x94c23e418d8592)))) (q (q (q (w 0xafc0a88108832f 0x86c05e81170216 0xbc446c40bd825a 0x1acc1758887113e) (w 0x1ab43a980010746 0xf2425281c5047a 0x1712000c75b02ce 0x5463aa87530192)) (q (w 0xd0421a80a1085d 0x43b281510746 0x1bdc04786cb0dde 0x1d6c390872702ce) (w 0x2c41ed825f0bba 0x62e0827f0eaa 0xa3c050c117057d 0x15a41e380990662))) (q (q (w 0x153c1fb80a082a3 0x25ec1e381510682 0x2f43a6800109ba 0x1d8409681110e92) (w 0x1db405883db0ad2 0x1cf44dc87670eaa 0x8ec00684568143 0x159c366868b0efe)) (q (w 0x25c2d780810806 0x1d6c06681f30016 0x94c000874d02fe 0x4bc3aa80b107b6) (w 0x256a000c28509e2 0x56c0b383a30986 0x17040f981810eb6 0x86409484df0e9a)))))) (q (q (q (q (q (w 0x43a482570742 0x13c414284590ea6 0xf6c3b680a1025e 0x1cf44dc87670eaa) (w 0x10c2000c5690ec2 0x2860b383250186 0x442000c9af0001 0xc0c20540bd825a)) (q (w 0x1cea061c2f5079e 0x4a62fe82c104ca 0x20a8c3f70461 0x1d320bfc569052e) (w 0x55c1c7419f8342 0x36617a80d90622 0x15bc0a288510309 0x108c21280d90932))) (q (q (w 0x20c160836d022e 0x58c101875304c2 0x17043ad81f30eaa 0x101c2fe817f033e) (w 0x15a4000876d02ce 0x7c05b41578ec2 0x195411d8145030a 0x3643b282d30d16)) (q (w 0x3e408b842302a2 0x168404182c106da 0x1d540ab83a904c2 0x67c2e0820f03e6) (w 0x1d6c04b85af02fe 0x17f43b081630406 0x101c0b380010ad2 0x97c2b9401f8eda)))) (q (q (q (w 0x13c43a685c1016f 0x9d43ad8297050e 0x7c12682bb01b3 0x101c2fe81670ec2) (w 0x7e3b680010ad2 0xd9409980b50c49 0x18f406b82cd0c32 0x6540c887810136)) (q (w 0x99c13480fb0326 0x1cac34a808f0cca 0x177436587210e5a 0x17042c883db04fa) (w 0x772047c4f1041e 0x204c1d281cd0072 0x99408a82c1040a 0xeb40c6818a8073))) (q (q (w 0xf8418c852f0716 0x10ec17a80c3113e 0xf6c2ee872102e2 0x17042d78591069e) (w 0x1d6c0cc874d0f62 0x9d40ed84f10072 0x45415e82c10252 0x7c101873b04ca)) (q (w 0x40b187610ad2 0x15a413080008073 0xaec08786b88137 0xb2406740b5857a) (w 0x33e2c883db0736 0x2861cf83e30141 0xce41c181cd120d 0x1d5406787530746))))) (q (q (q (q (w 0x9fc14b84f10142 0xf841e7874d0632 0x227c2c385bd046e 0x15a400f80250792) (w 0x2c400081630ec2 0x26c05a80d90072 0x1d8400f84090072 0x37a000c0010ad2)) (q (w 0x43b3401f8792 0xe613185688003 0x26e08c897703c5 0x592050c4cf03c5) (w 0x84a06bc4070846 0x35c204889f0aea 0x1e5c12e888107be 0x7ea06bc0010ad2))) (q (q (w 0x14444083e70142 0x42b487970816 0x11f43a040d981ae 0x76439e812f107a) (w 0x1d540b482bf0eca 0x108c20f84211372 0x7ec44083e509ba 0xbd4110824b052a)) (q (w 0x1443b080d90aea 0x7c01c873b049a 0x35c00085690f2e 0x2864bb80a08073) (w 0x227c2ba829503f6 0x15a406b80390812 0xe600080510f2e 0xe2028c0a10bc9)))) (q (q (q (w 0x15a4130856904ae 0x102c21187dc8073 0x1e5c15e80b50812 0xa542b480010072) (w 0x179a000c0010ad2 0xe64bb85e501d2 0x1d6a01bc155006d 0x6b406e40a18792)) (q (w 0x1dfc2b08455035e 0xb2436886cd0cca 0x138a05ac43b106e 0x15a206bc27b07ae) (w 0x26bc01c40d983e2 0x439e80d90073 0x1e5c2b482950b36 0x1464056875a81b3))) (q (q (w 0x94c0a687890262 0x1d244dc8755077a 0x137444083731266 0x1dac39d80d903f6) (w 0x15a43cb82950222 0x8ea056c7610002 0x102c3c383c9020e 0x534107881b0ce6)) (q (w 0x1d24129812f0b5a 0x1d43a6876503ca 0x364056805103c6 0x25dc3b587610e76) (w 0x4443cb81fb0b36 0x102203ac569052a 0x12fc2a88331083a 0xa9c3d440ad840a))))))))) (q (q (q (q (q (q (q (q (w 0x212c0478519099a 0x1d4c1678041015a 0xf4c06e83d101f6 0x1c841cc80cf03ce) (w 0x1cac37387270d96 0x177439686650992 0x40c27885910b82 0x80c2b9828507ae)) (q (w 0x1cec03a87670e7a 0x42b4843b0ed6 0x15a439e819f0ec2 0x1d2431d80f28083) (w 0x4ac143821b04de 0x10406b874d046e 0x1d843b3859109e2 0x15ec03a85690002))) (q (q (w 0x102a020c00100ea 0xe40004075846e 0x15a400182950b36 0x57201cc7970082) (w 0x10414e8467040a 0x42bd85690e7a 0xc3b240398072 0x23e02085690ece)) (q (w 0x1a14377810501c1 0x1774390872d0e4e 0x1d3403285c107ae 0xbd4000829d00ea) (w 0x1dac39d80390082 0x23c27885910bb2 0x102a01cc7650ec2 0x15a43cb829500a2)))) (q (q (q (w 0xe429f804105ea 0x430687e10ece 0xef444f40398072 0x96c18182a28083) (w 0x4f4078407585ea 0x9843da8135101e 0x15a40ef859b0e7a 0x282047c59b0072)) (q (w 0x94c0a6889f0262 0x2b617a889e8143 0x1d243aa83bd0142 0x401b83190eda) (w 0x25dc44081df017a 0x15a401c812d0b36 0xde3b3808f0f2e 0x1cf2047c3f70a99))) (q (q (w 0x35e2b48039052e 0x68a06cc2610e79 0x46c0258055062a 0x5d40dd8063002a) (w 0xf84200889e8097 0x1dc04540638792 0x5d40258015046e 0xafc0318971045a)) (q (w 0xd84016875b0576 0x2c409680370002 0x2f43a48253078e 0x1db42b480390eca) (w 0xdc306857301ae 0xfa43aa40018002 0x89c3ad40158eca 0x7416e8750805b))))) (q (q (q (q (w 0x3143a640378ece 0x1d84001800101fa 0x86412b80188073 0x126c05a80390e92) (w 0x26e41cc803702c6 0xa541b98003002a 0x1d443b087670fc2 0x1dac39d8001003a)) (q (w 0x200ac0010c06 0x543b240378c06 0xb0201cc179002b 0x12e13082050296) (w 0x1d3203bc4910001 0xfd40dc8519006a 0x80c0a982610462 0x6043fc872f0e7a))) (q (q (w 0xe8c0e687210b4a 0xf6c05385dd034e 0x13c42c885d9050a 0x401c85bf0ec2) (w 0xd0403b876d0162 0x33a00ac573002a 0x16fc3b084f1050a 0x1d4c3b680010072)) (q (w 0x563b28573002a 0x50c24381d7081d 0x181c00a403586f2 0x228c35840398002) (w 0xff4176843d0ef6 0x230c04389650d16 0xd3c000876103fa 0xe429140778722)))) (q (q (q (w 0x1d9c00e8751052a 0x26aa043c0010e7a 0x2ac00c408b8526 0xa542cd821904ae) (w 0x428e87608033 0x1eac38240ab802a 0x540008761015e 0x1442c38908815f)) (q (w 0xb8c0578145055a 0x1dc3ad83a305e2 0x83c1a1873b04a6 0x166c17c85c30552) (w 0x1d2405581f51372 0x21c3aa81630032 0xe400a853f052a 0x1d9c000801d0ea2))) (q (q (w 0x4644b3809a8033 0x643a685cd0436 0xa542cd80150a7e 0x400e87510ece) (w 0x180400a4019935e 0x1cea00cc0190002 0x1d442758343032e 0x4303812f003a)) (q (w 0x7943b080190ea6 0x22c30b4039802a 0x1f8414a80390e92 0x1d443b3808702c6) (w 0xe63aa8001003a 0x14fc06381590ed9 0x1d5401c80010b7e 0x1d8400a80190ea6)))))) (q (q (q (q (q (w 0x3fc02d4015935e 0xac200cc0fb009e 0x153c2a9851910f2 0x5414b40398682) (w 0x1cf4000801d0ea2 0x77c2998222809f 0x1463f0812d0ece 0x400e8751002a)) (q (w 0x1c140a380d480b7 0x543c38695104a 0x415485a90b86 0x14640484077841e) (w 0x5b42a783ff034e 0x187c092833d0dc6 0x63c06881bb002e 0xf1c2e1841504d2))) (q (q (w 0x3ec375820f0552 0x2c3ad83db0cba 0xdd43a480770d8e 0x400e8751025a) (w 0x5e00a876d04fe 0x32427480290125 0xe400c800d028e 0x1bec41285ed0e0a)) (q (w 0x19cc00b86990d1a 0x16a403b86530cba 0xf1c1ba84c50e92 0x139c27084ef12f6) (w 0x1764027876109ba 0x1d3402d827f07b6 0x400e8751025a 0x15aa006c0150eda)))) (q (q (q (w 0x743a88481095e 0x1e1c3b68001135e 0x1d240c3856a802f 0x1d6c3908753002e) (w 0x3412f85dd019e 0x743a880150eda 0x42e187610b2a 0x16c13f83db009e)) (q (w 0x6e4073400d8e9a 0x1d4400a873d04c2 0x16c0068001003a 0x18435582ee802f) (w 0x20b420b883505c2 0xcc432a86b50aa6 0xe6c01581370602 0x13bc26e816305f2))) (q (q (w 0x25ec1e3876109ce 0x743a880150bb2 0x176c0c440198002 0x3e408b819b04d6) (w 0x1d4400a8359086e 0xc62014c001003a 0x3ac0cd886b041a 0x1f41e38359022e)) (q (w 0x2c3ad83a30052 0x1c0437c86650ef6 0x643a983410072 0x1d8426e897b078e) (w 0x176400e8751002a 0x6610d800107b6 0x42a014c56b0001 0x3404c8331051e))))) (q (q (q (q (w 0x5c0b1805b07b6 0x743a88015078e 0x67412340618002 0x115c09281bb0336) (w 0x125415886ed0876 0xe42a785530df2 0xa41e380610682 0x541ac87610b2a)) (q (w 0x64000801d0ea2 0x3402d80170e76 0xcdc32a86d88033 0x27c19882fb0602) (w 0x26406481ff0ea6 0x58c1ed85d90ec2 0xa44b88031135e 0x5402d80170e76))) (q (q (w 0x3e445040178032 0x18bc35080bb07ea 0x25c36386d10da6 0x9c4066875b0016) (w 0xc44b880170682 0x16c00a80190052 0x5414640178e76 0x1d24000801d0ea2)) (q (w 0x363b58017001a 0x94c3a4818701cd 0x93400e8751002a 0x43b5873b001a) (w 0x1d4400a8051009e 0x26bc3aa8001003a 0x1d9200bc037001b 0x543b386070522)))) (q (q (q (w 0x600680170002 0x48a006c02705f9 0x12f4000401587c2 0x6616a8000802f) (w 0x200ec5970001 0x4e400040278b3e 0xde28080008053 0x201cc4bb0001)) (q (w 0x11dc000404f8182 0x16e235800080a3 0x2030c4650001 0x1434000407788c6) (w 0x22e2818000810f 0x2048c4b90001 0x11a400040938282 0x26e27e80008133))) (q (q (w 0x204fc8ef0001 0x20ec00040ab87e6 0x2c609d8000815f 0x205ac9490001) (w 0xdc400040bb924a 0x3160e480008183 0x2063c1b70001 0x25400040c98836)) (q (w 0x3361a88000812b 0x2067c9590001 0xcd400040d1840e 0x35e15a800081ab) (w 0x206fc33f0001 0x6ac00040e184b2 0x3ae258800081d3 0x2078c14f0001))))))) (q (q (q (q (q (q (w 0x7a400040f384a2 0x3fe0f5800081fb 0x2082c11f0001 0x40400040ef81de) (w 0x41e11480008203 0x2085c11d0001 0x5ac000410f827e 0x4660e78000822b)) (q (w 0x2089c1130001 0x1ec000406b80d6 0x476090800080f7 0x208fc1b50001) (w 0xb6c00040a38146 0x602f80008243 0x2264070883f08dd 0xe601c876480bf))) (q (q (w 0x48e0bb80d700e9 0x2fa094c8db0995 0xd204dc0e10136 0x3a201ac0e101ae) (w 0x1205fc0270052 0x984057821d0162 0x3a600e80eb0163 0xee14e80c90075)) (q (w 0x11fa078c0f10001 0xee3b380ed0076 0x31c2068401019d 0xa7c08282f300da) (w 0x26bc070829d01a2 0x3b401d847f05ea 0x1d9201dc767004e 0x124400180ed8c0e)))) (q (q (q (w 0x3a4004412b8076 0x1502004c03b135e 0xccc25481cb0e22 0x146400381010ea6) (w 0xe6445e840d000a 0x1cec26e809f077a 0x1d940f281fb1102 0x38400181190ed6)) (q (w 0x3bc00e89af0eaa 0x3c4072400385ea 0x1d2439e80030ea2 0x3a601d812b0012) (w 0xec00e822f01bd 0xdc07240df81d2 0x1cf4001875101be 0x2401d87490256))) (q (q (w 0xdc00080e4806f 0x2439e80030ea2 0x63a4803b0256 0xbd4070829d0165) (w 0xa74082806c8007 0xe001857701c2 0xd041e3804f0aa5 0x36165800c8013)) (q (w 0xd0406480fd0361 0xe14e80d10006 0x81409080130129 0x3ac04c89af0096) (w 0x4e013802901c2 0xc14b80c303f1 0x38401480990656 0xde05f802701d6))))) (q (q (q (q (w 0x3bc00e80870a59 0x1d4478811e8097 0x26c091831f0606 0x3402e872480eb) (w 0x4c2b5405d8736 0x12443b3800104c2 0x29c26e80c48027 0x14406a828501a6)) (q (w 0x26bc3aa80e10eca 0x124400982870ece 0x21e3b3860101ae 0x34406080d31355) (w 0x21c2b589af01c2 0x21e24882870ece 0xd0405580fd0631 0x180400080e10eca))) (q (q (w 0x26604380270ece 0x1ac19481170695 0x31c03b802f067a 0x3843b280d1019e) (w 0xbe3008001135e 0x1d9c24880870132 0x843454077804e 0x1d5406a875b03fa)) (q (w 0x1cec1298767135e 0xaa410780130e7a 0x863a480770e9a 0x20b403882e700b9) (w 0x1ad4046872d0712 0x10141ad868b0caa 0xed404e85dd05c6 0x13741ed80e300ce)))) (q (q (q (w 0x34402880c700ca 0x164c00080e10eca 0x94c01387670b7e 0x1d34009873d0e92) (w 0x843a9839b00ee 0xc4c4d787550e76 0x26bc07080c08027 0x1d9c300801280a3)) (q (w 0x1d9c2488021005e 0x7ea009c76b004e 0x86077816f013e 0x4e00084910026) (w 0x6cc44f402f815a 0x4c17a83e100bb 0xce403640658002 0x4c000802f1142))) (q (q (w 0x45c188840880cf 0x4c000806700e3 0x1d6c187800a80cf 0x33203bc3f502ce) (w 0x9c03383f1065a 0x1d9c39d807700ca 0x26bc3aa87490026 0x136408940678002)) (q (w 0x16c13f8081024a 0xc9c191874d0216 0xbc450806d046e 0x9c001876501c2) (w 0x4c03b83db04a6 0x1d541cd80010e92 0xed426a402f935e 0x16c092811303ca)))))) (q (q (q (q (q (w 0xfc419683290216 0x1d4c1cd8071005e 0x94c032807700ce 0x26bc3aa80e10e76) (w 0x1d9c00187650e92 0x4c01b873d004e 0x1d5401e876b0002 0xbd402e402f935e)) (q (w 0x2fc03a403781de 0x12c01b809f0632 0x60008013005e 0x23a2009c093134d) (w 0x412b889912ae 0xf0426e8182805f 0xc640718005117a 0xd0405580fd0146))) (q (q (w 0x1d5444c80e10eca 0xec0128163135e 0x404017800101ae 0xda40624037804e) (w 0x97c3ad83a3006a 0x1cec01b853f09da 0x35c01d89af0eaa 0x86412b8107050a)) (q (w 0x1dac3b385bf0002 0x13b412f875a806b 0x143b2873b008e 0xd42e080030252) (w 0x41c142802f0e9a 0x26bc3aa889904ae 0xec3b380010432 0x1d5401e80270202)))) (q (q (q (w 0x24c0174005935e 0x412b8027101e 0x1bc035804c805f 0x45c49f83470412) (w 0x26ac01f805f02b6 0x226406880510126 0x1401d802502c6 0x410c8257020e)) (q (w 0xd63b587670ad6 0x49c0d4851b0999 0xedc0b9884b0ada 0x3ec11f872910f6) (w 0x12a40f2839b0056 0x1cb433d86650e42 0x13b42ee87270d96 0x1704142859307b6))) (q (q (w 0x1cec0428128806f 0xb040e08059006e 0x56c18c81170636 0x137c0618765028a) (w 0x1d3401a8003002a 0x226412b8107005e 0x940b189af0eaa 0xec3b380010432)) (q (w 0x1d5401e80050ea6 0x1ec01e4003935e 0x44d78755004e 0x15dc05540018006) (w 0x23c02b40038b0a 0x24400440058ff2 0x22841d1802c8013 0x1b2012c341086e))))) (q (q (q (q (w 0x141fd889f0006 0x24403180cf068a 0x183430187650792 0x137403040038ece) (w 0x1aec12f8439000b 0x83c13f85c10d8e 0x1d342c9800b069e 0x1cec3aa875b0406)) (q (w 0x5c01481a1135e 0x9c00183cd02c6 0x139412f402d8002 0x1d342e081490a4e) (w 0x10c02280cb021a 0xa1430180dd01b6 0x1d2412b8219020e 0x1b1c368866505be))) (q (q (w 0x1cf43ad81030016 0xb44d7873b0eaa 0x1d9c000800307ae 0x5ec20840038ed6) (w 0x45c045804d1142 0x240a882c5016a 0x91a016c0030682 0x2ec118802f83ae)) (q (w 0xd6000802701e6 0x154c0088271019d 0xd041d181cd0ff2 0x95c12040118122) (w 0x157401280f50e92 0x91c18a831707e2 0x7dc3fc821d022e 0x454062854b0da6)))) (q (q (q (w 0x29c00584dd0d8e 0xd414280110eb6 0x1d9400483410122 0x26bc3aa873b0006) (w 0xae419740098002 0x94c3a44025822e 0x263008008806b 0xc16280310059)) (q (w 0x4540fb815e805b 0x8c10840318002 0x53404b80490476 0x33c01840238002) (w 0xc61d0801509be 0xc43a482530045 0x1e1c31786150e72 0x2c39e86c70da2))) (q (q (w 0xf34125875b005a 0x1cec15587650022 0x26bc00180090eaa 0x53427940118002) (w 0x127c2ee87490e42 0x75c39e810b09be 0xabc0878019011a 0xf3c03685190706)) (q (w 0x9fc2e085850b0e 0x5f43a6801f0812 0x164c1d181670792 0x24001875507b6) (w 0x4008853f135e 0xa14276894a8033 0xf6c0d082970e9a 0x42403b87488047)))))))) (q (q (q (q (q (w 0xb610d82870222 0x75c39e84df0069 0xf3c03682af021e 0x6400f84090b0a) (w 0x1cec00181670792 0x4008853f0012 0x9340a687928033 0x1cf405e80e70e92)) (q (w 0x1b1c01184ed0f0e 0xe44005834f04be 0x170400c83cd0eb6 0x14fc016874d04fe) (w 0x243aa873b0022 0x1dac0008003135e 0x5c05840038ece 0x3b2004c003003a))) (q (q (w 0x5e001801181fe 0x241de80a10e79 0x2204088809f0e92 0x26bc3aa801703f6) (w 0xc07782950e76 0x1dac00180210002 0x26045854e8007 0x1fa00bc0030ea5)) (q (w 0x128434586550cea 0xbc00040198002 0x2ec1028095001e 0xa41308039023a) (w 0x9c00187650e7a 0x3e3b586010c06 0xf1c15d802500f9 0x76096804f0226)))) (q (q (q (w 0x9fc34586970829 0x63c00e874d0902 0x1d9402783c70376 0x760008113025a) (w 0x7842f987eb0ce5 0x6a422085710756 0x21ec0f383670e02 0x1dec0e584f509ca)) (q (w 0xf6c00c86210102 0x26bc3aa839b0b26 0x1d4c14282530942 0x1d2439d801d0006) (w 0x1dac0008603001e 0x3fc3b2400f8c02 0x66303800f0ece 0x3c00c80210ecd))) (q (q (w 0x25442882c0801f 0x660018261040a 0x7600781670811 0xe241578055120d) (w 0xc10f8587079e 0x8e000800f0792 0x81403483f702c1 0x18343b280390176)) (q (w 0x3c001873d01b2 0x15b41c240258002 0x1dec445834d0ae2 0x1d6c32986550792) (w 0x94c4af83970766 0xc3a9873b0942 0x164c012814d001e 0x9600089af0eaa))))) (q (q (q (q (w 0x2bc04f85830081 0x1d9c07781fb1102 0xf240204029801e 0x7ec440875b013e) (w 0x1d9c3a9895f01de 0x1cf400780030e76 0x94014c0010052 0xe242c3801e804b)) (q (w 0x1d3410788ff011a 0xf243aa817d0736 0x257c3ad808902ce 0x1cf40a682530056) (w 0x942d6821f0032 0xc3a9873b001e 0x8c00f402d8002 0x760078167003a))) (q (q (w 0x170400e80b70eb5 0xa5c3a6828509da 0x1d9439d80250342 0x14394401d805a) (w 0x162c1a6835d1356 0x9fc47f808d0712 0xf6c3a6820f0b82 0xf243aa817d0736)) (q (w 0x257c3ad808902ce 0x8040a682530056 0x1d4c016801d0e7a 0x9c001821f0e76) (w 0x400780250b5a 0x163b587490052 0x3e00282570025 0x4630180110ecd)))) (q (q (q (w 0xb0408d805302bd 0xe8426f88710ff2 0x1d94119820302c6 0x1410c82570c1a) (w 0x2e2009c0010022 0x4c3ad83630ca6 0x271c1ce81030056 0xc101873b0ea6)) (q (w 0x23426f81450466 0xe8410c8257048a 0x4e00080050022 0x4c3b382950221) (w 0x463b58011000a 0x4e0028257134d 0x15c410b83bb0eed 0x11cc2f985f10416))) (q (w 0x139402d85270872 0x41c01384dd09ea 0x1694002821904ae 0x437b86950b7e) (w 0x3b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,102),(1,1646785),(2,1581238),(4,1085498366040318128),(5,1531292598621872153),(6,812120101089529243770447798277),(7,14429986981),(8,1581153),(9,14429986948),(10,120408805195872),(11,1581128),(12,16174817449),(14,37727196749358626590254107434648910505963304534020),(15,137453382910048),(16,16980123744),(25,532505),(57,35666558697440187982749715),(60,137454926880894),(68,968391031161602144),(82,135252883767479),(83,76170222526802155291713596),(84,963858841145106578),(123,1499305),(131,106115221569580),(164,15237474508084322050083),(175,95668787273831),(179,122609975935072),(220,1085473625619234912),(257,442408),(261,6368991084355941403851754108723204),(271,13423403111),(303,37783433354947741056729113),(332,1080961228623568941),(343,1080995317913337959),(434,1531274456747122756),(464,16577388670),(487,16846250110),(507,132507191599230),(513,37782916774056632907169843),(516,15973728382),(531,122609573568608),(580,304567405619033304684401311766),(693,16107167869),(697,84),(781,218255339962372),(819,3481929),(842,3383611),(862,217710416576588),(869,3449173),(891,3383655),(916,309521886043754414385807376444),(949,153),(950,24),(1020,132504104607902),(1080,968375087236792479),(1095,117658348617879),(1150,292188911588520834529724375110),(1239,213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2459797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x147c2f982c70415 0x15b4365847306ca 0x100c2ee87290e4e 0xa142df85a5003a) (w 0x1410c8257020e 0x1bdc34a83db0b26 0x2e432981490002 0x51404682c101f2)) (q (w 0x21c412182450ff2 0x1d5400980070036 0x41c2dd800f135e 0x1cec01584a10432) (w 0x1d3400b82330406 0x4400282570372 0x3430d40078002 0xff435e81490cce))) (q (q (w 0x13d427286c70d9a 0x29c1ed800b11fa 0x1cc4d787550b26 0x1d34003875b05d2) (w 0x16942ec80110372 0x86412b8107050a 0x8cc10184a10e76 0x1e0008017000a)) (q (w 0x15ac003839b0ae5 0xc62003c0170e76 0x10241e784270012 0x7dc1fb82c100f2) (w 0x1412b8011002a 0x864121801902be 0x400283a104ae 0x2a414c82c08013)))) (q (q (q (w 0x9140838083111e 0x141d0821904ae 0xc10f80890012 0x1407b80010022) (w 0x75c157400b800e 0x59c00f8409079e 0x122412f400d8002 0x1cec3a9875b0736)) (q (w 0x2c3b2875509da 0x29413a81070006 0x340a28245011a 0x8641d082430012) (w 0x44003800504ae 0x82000c76b0002 0x1d4400087670022 0x76d0066))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h60 h64 h74 h81 h90 h95 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2459797 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1224,(R Z2406 u39 39),(R u64 Z3266 64)⟩,⟨(R u90 (R u74 Z469 74) 90),(R u14 Z1514 14),Z2637,Z3530⟩,⟨(R u14 Z770 14),Z1844,Z2790,Z3792⟩,⟨Z1002,Z2218,(R u121 Z2937 121),Z1002⟩⟩,⟨⟨Z152,(R u121 Z1277 121),Z2463,Z3327⟩,⟨Z526,Z1556,Z2657,Z3613⟩,⟨(R u1 Z823 1),(R u37 Z1915 37),Z2821,Z3873⟩,⟨(R (R Z1072 u69 69) u81 81),Z2251,(R u121 (R u90 Z2982 90) 121),(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u14 Z261 14),(R Z1388 u95 95),(R u57 Z2499 57),Z3386⟩,⟨(R Z572 u10 10),(R (R Z1657 u95 95) u128 128),(R Z2695 u124 124),Z3670⟩,⟨(R u90 Z910 90),Z2054,Z2882,Z4038⟩,⟨Z1128,(R u101 Z2310 101),(R u57 Z3112 57),Z1128⟩⟩,⟨⟨(R u7 Z343 7),(R u90 Z1431 90),Z2568,Z3454⟩,⟨(R u7 Z713 7),(R Z1760 u97 97),Z2758,Z3752⟩,⟨(R (R Z969 u67 67) u81 81),Z2117,(R u57 Z2920 57),(R (R Z4155 u60 60) u124 124)⟩,⟨Z1193,Z2361,Z3204,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1228,Z2412,(R u64 Z3273 64)⟩,⟨(R u90 (R u74 Z486 74) 90),Z1528,Z2641,Z3572⟩,⟨Z777,Z1867,Z2794,Z3820⟩,⟨Z1020,Z2222,(R u121 Z2941 121),Z1020⟩⟩,⟨⟨Z158,(R u90 (R u74 Z1326 74) 90),Z2472,Z3336⟩,⟨Z535,Z1566,Z2666,Z3619⟩,⟨Z868,(R u101 Z1936 101),Z2834,Z3877⟩,⟨Z1088,Z2260,(R u57 Z3012 57),Z1088⟩⟩,⟨⟨Z286,(R Z1392 u95 95),(R u121 Z2525 121),Z3410⟩,⟨Z597,Z1726,(R u37 Z2710 37),Z3708⟩,⟨Z921,(R Z2059 u103 103),Z2901,(R (R Z4047 u60 60) u124 124)⟩,⟨(R u7 Z1139 7),Z2325,(R u121 Z3136 121),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1470,Z2591,Z3479⟩,⟨(R u7 Z722 7),Z1773,Z2765,Z3763⟩,⟨Z979,(R Z2141 u10 10),(R u57 Z2924 57),(R (R Z4166 u60 60) u124 124)⟩,⟨Z1197,Z2372,(R Z3208 u128 128),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1250 57),Z2420,(R u64 Z3280 64)⟩,⟨Z497,Z1535,Z2645,Z3578⟩,⟨Z801,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2799,Z3832⟩,⟨Z1025,Z2227,(R u57 Z2951 57),Z1025⟩⟩,⟨⟨Z181,(R u90 Z1336 90),(R Z2484 u128 128),Z3351⟩,⟨Z546,(R u64 Z1615 64),Z2677,Z3644⟩,⟨Z880,Z2011,Z2841,Z3881⟩,⟨Z1098,(R Z2273 u124 124),(R u121 Z3036 121),Z1098⟩⟩,⟨⟨(R u71 Z320 71),Z1400,Z2559,Z3430⟩,⟨(R u14 Z609 14),(R Z1735 u33 33),(R u101 Z2732 101),Z3715⟩,⟨Z935,(R u57 Z2070 57),(R Z2910 u128 128),(R (R Z4076 u60 60) u124 124)⟩,⟨(R u71 Z1165 71),Z2340,(R u121 Z3143 121),(R u71 Z1165 71)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1497 u95 95),Z2615,Z3505⟩,⟨(R u71 Z742 71),Z1799,Z2771,Z3780⟩,⟨Z992,(R u74 Z2161 74),(R u57 Z2928 57),Z992⟩,⟨Z1212,(R Z2380 u78 78),(R u64 Z3219 64),Z1212⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u121 (R u90 Z1265 90) 121),(R Z2434 u103 103),Z3319⟩,⟨(R Z515 u3 3),(R u90 Z1544 90),Z2650,Z3593⟩,⟨(R Z805 u78 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2806,Z3854⟩,⟨(R Z1046 u5 5),Z2236,(R u121 Z2978 121),(R Z1046 u5 5)⟩⟩,⟨⟨Z187,Z1364,Z2488,Z3375⟩,⟨(R Z568 u10 10),Z1649,Z2685,Z3661⟩,⟨(R u90 Z905 90),Z2048,(R Z2855 u103 103),Z3888⟩,⟨Z1123,(R u37 Z2291 37),(R u121 Z3040 121),Z1123⟩⟩,⟨⟨Z334,(R u90 Z1422 90),Z2564,Z3437⟩,⟨(R u14 (R Z673 u10 10) 14),Z1752,(R u101 Z2742 101),Z3721⟩,⟨Z952,(R u121 Z2096 121),(R u57 Z2916 57),Z4143⟩,⟨Z1182,(R u14 Z2347 14),Z3158,Z1182⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z1504,Z2619,Z3514⟩,⟨Z758,Z1818,Z2781,Z3786⟩,⟨Z996,Z2193,(R u121 Z2932 121),Z996⟩,⟨Z1219,Z2388,(R (R Z3259 u95 95) u128 128),Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1225,(R Z2407 u39 39),(R u64 Z3267 64)⟩,⟨(R u90 (R u74 Z476 74) 90),(R u14 Z1516 14),Z2638,Z3531⟩,⟨(R u14 Z771 14),Z1854,Z2791,Z3795⟩,⟨Z1005,Z2219,(R u121 Z2938 121),Z1005⟩⟩,⟨⟨Z155,(R u121 Z1280 121),Z2465,Z3328⟩,⟨Z529,Z1557,Z2659,Z3614⟩,⟨Z833,(R u101 Z1932 101),Z2824,Z3874⟩,⟨(R (R Z1075 u69 69) u81 81),Z2254,Z2999,(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨(R u14 Z264 14),(R Z1389 u95 95),(R u57 Z2503 57),Z3388⟩,⟨(R u74 Z573 74),(R Z1658 u128 128),(R Z2697 u124 124),Z3689⟩,⟨(R Z913 u81 81),Z2055,Z2886,Z4042⟩,⟨Z1129,(R u101 Z2311 101),(R u57 Z3118 57),Z1129⟩⟩,⟨⟨(R u71 Z362 71),(R u90 Z1432 90),Z2588,Z3456⟩,⟨(R u7 Z716 7),(R Z1761 u97 97),Z2760,Z3754⟩,⟨Z970,Z2138,(R u57 Z2921 57),(R (R Z4159 u60 60) u124 124)⟩,⟨Z1194,Z2366,(R Z3205 u128 128),Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1229,Z2414,(R u64 Z3274 64)⟩,⟨(R (R u74 Z488 74) u78 78),Z1530,Z2642,Z3574⟩,⟨Z790,Z1868,Z2795,Z3823⟩,⟨Z1021,Z2223,(R u121 Z2942 121),Z1021⟩⟩,⟨⟨Z161,(R u90 Z1327 90),Z2474,Z3337⟩,⟨Z538,Z1606,(R Z2668 u60 60),Z3620⟩,⟨Z871,(R u101 Z1937 101),Z2836,Z3878⟩,⟨Z1092,Z2262,(R u57 Z3013 57),Z1092⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z1393 u95 95),(R (R Z2537 u81 81) u97 97),Z3424⟩,⟨Z599,Z1727,(R u37 Z2719 37),Z3710⟩,⟨Z922,(R Z2060 u103 103),(R Z2906 u128 128),Z4057⟩,⟨(R u7 Z1141 7),Z2329,(R u121 Z3137 121),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1494 u95 95),Z2592,Z3486⟩,⟨(R u71 Z733 71),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2766,Z3775⟩,⟨Z980,(R Z2142 u10 10),(R u57 Z2925 57),Z980⟩,⟨Z1200,(R Z2377 u78 78),Z3209,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1251 57),Z2427,(R u64 Z3284 64)⟩,⟨Z499,(R u90 Z1537 90),Z2646,Z3579⟩,⟨Z802,(R u101 Z1891 101),Z2802,Z3833⟩,⟨Z1028,Z2230,(R u57 Z2952 57),Z1028⟩⟩,⟨⟨Z183,Z1341,(R Z2485 u128 128),Z3352⟩,⟨Z554,(R u64 Z1616 64),Z2679,Z3651⟩,⟨Z883,Z2028,Z2843,Z3882⟩,⟨Z1102,(R Z2275 u124 124),(R u121 Z3037 121),Z1102⟩⟩,⟨⟨(R u71 Z321 71),Z1402,Z2560,Z3432⟩,⟨Z644,Z1749,(R u101 Z2734 101),Z3716⟩,⟨(R Z940 u3 3),(R u57 Z2074 57),(R Z2911 u128 128),(R (R Z4111 u60 60) u124 124)⟩,⟨(R u71 Z1167 71),Z2341,(R u121 Z3144 121),(R u71 Z1167 71)⟩⟩,⟨⟨(R Z410 u10 10),(R Z1499 u95 95),Z2616,Z3508⟩,⟨(R u71 Z746 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2772,Z3782⟩,⟨Z993,Z2164,(R u57 Z2929 57),Z993⟩,⟨Z1213,(R Z2381 u78 78),(R u64 Z3220 64),Z1213⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u121 (R u90 Z1268 90) 121),Z2435,Z3321⟩,⟨(R Z519 u3 3),(R Z1550 u78 78),Z2651,Z3594⟩,⟨(R Z806 u78 78),Z1905,Z2810,Z3861⟩,⟨Z1051,Z2238,(R u121 (R u90 Z2979 90) 121),Z1051⟩⟩,⟨⟨(R Z188 u67 67),Z1365,(R u57 Z2490 57),Z3382⟩,⟨(R Z569 u10 10),(R (R Z1654 u95 95) u128 128),Z2686,Z3663⟩,⟨Z906,Z2049,(R Z2856 u103 103),(R (R Z3957 u60 60) u124 124)⟩,⟨Z1124,Z2299,(R u121 Z3041 121),Z1124⟩⟩,⟨⟨(R u7 Z337 7),(R u90 Z1423 90),Z2565,Z3439⟩,⟨(R u14 (R Z675 u10 10) 14),Z1754,Z2748,Z3722⟩,⟨Z961,(R u121 Z2102 121),(R u57 Z2917 57),(R (R Z4144 u60 60) u124 124)⟩,⟨Z1183,(R u14 Z2348 14),(R u64 Z3173 64),Z1183⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R u14 Z1508 14),Z2630,Z3515⟩,⟨(R u14 Z759 14),Z1825,Z2783,Z3787⟩,⟨Z997,Z2194,(R u121 Z2934 121),Z997⟩,⟨Z1221,Z2392,(R (R Z3260 u95 95) u128 128),Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z1226,Z2409,(R u64 Z3268 64)⟩,⟨(R u90 (R u74 Z480 74) 90),(R u14 Z1520 14),Z2639,Z3534⟩,⟨(R u14 Z772 14),Z1865,Z2792,Z3801⟩,⟨Z1017,Z2220,(R u121 Z2939 121),Z1017⟩⟩,⟨⟨Z156,(R u90 Z1315 90),Z2468,Z3330⟩,⟨Z531,Z1560,Z2660,Z3615⟩,⟨Z864,(R u101 Z1933 101),(R Z2829 u39 39),Z3875⟩,⟨Z1076,Z2256,(R u57 Z3010 57),Z1076⟩⟩,⟨⟨(R u14 Z267 14),(R Z1390 u95 95),(R u121 Z2516 121),Z3390⟩,⟨(R u74 Z583 74),Z1712,(R Z2698 u124 124),Z3696⟩,⟨Z917,Z2056,Z2888,Z4045⟩,⟨(R u7 Z1132 7),(R u101 Z2313 101),(R u57 Z3124 57),(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z365 71),Z1437,Z2589,Z3458⟩,⟨(R u7 Z719 7),(R Z1763 u97 97),Z2762,Z3756⟩,⟨Z974,(R Z2139 u10 10),(R u57 Z2922 57),(R (R Z4162 u60 60) u124 124)⟩,⟨Z1195,Z2367,(R Z3206 u128 128),Z1195⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),Z1231,Z2415,(R u64 Z3278 64)⟩,⟨Z493,(R u90 Z1531 90),Z2643,Z3575⟩,⟨Z791,Z1869,Z2796,Z3828⟩,⟨Z1022,Z2224,(R u121 Z2943 121),Z1022⟩⟩,⟨⟨(R Z164 u3 3),(R u90 (R u74 Z1328 74) 90),Z2476,Z3338⟩,⟨(R Z540 u67 67),(R u64 Z1610 64),Z2674,Z3632⟩,⟨Z876,(R u101 Z1939 101),Z2837,Z3879⟩,⟨Z1094,Z2267,(R u57 Z3014 57),Z1094⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1394,Z2541,Z3425⟩,⟨(R u14 Z602 14),Z1729,Z2722,Z3712⟩,⟨Z926,Z2064,(R Z2907 u128 128),(R (R Z4062 u60 60) u124 124)⟩,⟨(R u71 Z1158 71),Z2335,(R u121 Z3138 121),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1495 u95 95),Z2593,Z3500⟩,⟨(R u71 Z736 71),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2768,Z3776⟩,⟨Z985,(R Z2143 u10 10),(R u57 Z2926 57),Z985⟩,⟨Z1206,(R Z2378 u78 78),(R Z3210 u128 128),Z1206⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u57 Z1253 57),(R Z2430 u103 103),(R u64 (R Z3289 u60 60) 64)⟩,⟨Z500,(R u90 Z1539 90),Z2647,Z3589⟩,⟨Z803,(R u101 Z1892 101),Z2803,Z3835⟩,⟨Z1032,Z2232,(R u57 Z2954 57),Z1032⟩⟩,⟨⟨Z185,Z1362,(R Z2486 u128 128),Z3372⟩,⟨Z564,Z1627,Z2680,Z3653⟩,⟨(R u90 Z901 90),(R Z2033 u39 39),Z2847,Z3883⟩,⟨Z1103,Z2276,(R u121 Z3038 121),Z1103⟩⟩,⟨⟨(R u71 Z330 71),Z1411,Z2562,Z3433⟩,⟨(R (R Z646 u69 69) u78 78),Z1750,(R u101 Z2736 101),Z3718⟩,⟨Z948,(R u57 Z2080 57),(R u57 Z2914 57),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u71 Z1171 71),(R u14 Z2342 14),(R u121 Z3149 121),(R u71 Z1171 71)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1500,Z2617,Z3509⟩,⟨(R u71 Z749 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2773,Z3783⟩,⟨Z994,Z2170,(R u121 Z2930 121),Z994⟩,⟨Z1215,Z2382,Z3237,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 (R u90 Z1271 90) 121),Z2457,Z3322⟩,⟨Z522,Z1554,Z2653,Z3595⟩,⟨(R Z807 u78 78),(R u37 Z1910 37),Z2811,Z3866⟩,⟨Z1058,Z2241,(R u121 Z2980 121),Z1058⟩⟩,⟨⟨(R Z189 u67 67),Z1366,(R u57 Z2493 57),Z3384⟩,⟨(R Z570 u10 10),(R (R Z1655 u95 95) u128 128),Z2689,Z3665⟩,⟨(R u90 Z907 90),Z2051,(R Z2858 u103 103),(R (R Z3996 u60 60) u124 124)⟩,⟨Z1125,(R u101 Z2304 101),Z3105,Z1125⟩⟩,⟨⟨(R u7 Z339 7),Z1425,Z2566,Z3451⟩,⟨(R u14 (R Z678 u10 10) 14),Z1755,Z2753,Z3724⟩,⟨(R (R Z964 u67 67) u81 81),(R u121 Z2106 121),(R u57 Z2918 57),Z4145⟩,⟨Z1184,Z2356,Z3183,Z1184⟩⟩,⟨⟨(R u65 Z424 65),Z1509,Z2633,Z3525⟩,⟨(R u14 Z761 14),Z1842,Z2784,Z3789⟩,⟨Z999,Z2203,(R u121 Z2935 121),Z999⟩,⟨Z1222,Z2394,(R (R Z3261 u95 95) u128 128),Z1222⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z1227,Z2411,(R u64 Z3272 64)⟩,⟨(R u90 (R u74 Z482 74) 90),(R u90 Z1527 90),Z2640,Z3550⟩,⟨Z775,Z1866,Z2793,Z3803⟩,⟨Z1018,Z2221,(R u121 Z2940 121),Z1018⟩⟩,⟨⟨Z157,(R u90 Z1325 90),Z2470,Z3332⟩,⟨Z532,Z1564,Z2663,Z3616⟩,⟨Z865,(R u101 Z1934 101),Z2833,Z3876⟩,⟨Z1083,Z2258,(R u57 Z3011 57),Z1083⟩⟩,⟨⟨(R Z270 u5 5),Z1391,(R u121 Z2519 121),Z3401⟩,⟨(R u74 Z587 74),Z1723,Z2700,Z3707⟩,⟨Z919,Z2057,Z2889,Z4046⟩,⟨(R u7 Z1135 7),(R u101 Z2317 101),(R u121 Z3132 121),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1469,Z2590,Z3477⟩,⟨(R u7 Z720 7),Z1765,Z2764,Z3762⟩,⟨Z977,(R Z2140 u10 10),(R u57 Z2923 57),(R (R Z4165 u60 60) u124 124)⟩,⟨Z1196,Z2369,(R Z3207 u128 128),Z1196⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u57 Z1248 57),Z2418,(R u64 Z3279 64)⟩,⟨Z496,(R u90 Z1533 90),Z2644,Z3577⟩,⟨Z794,Z1870,Z2797,Z3830⟩,⟨Z1023,Z2225,(R u121 Z2945 121),Z1023⟩⟩,⟨⟨Z179,(R u90 (R u74 Z1331 74) 90),(R Z2482 u128 128),Z3339⟩,⟨(R Z541 u67 67),(R u64 Z1613 64),Z2676,Z3642⟩,⟨Z877,(R u101 Z1940 101),Z2839,Z3880⟩,⟨Z1095,(R Z2272 u124 124),(R u57 Z3015 57),Z1095⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1399,Z2544,Z3427⟩,⟨(R u14 Z605 14),Z1732,(R u101 Z2729 101),Z3713⟩,⟨Z932,(R u57 Z2067 57),(R Z2909 u128 128),Z4063⟩,⟨(R u71 Z1161 71),(R u14 Z2336 14),(R u121 Z3142 121),(R u71 Z1161 71)⟩⟩,⟨⟨Z386,(R Z1496 u95 95),Z2594,Z3501⟩,⟨(R u71 Z740 71),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2770,Z3778⟩,⟨Z988,(R u74 Z2150 74),(R u57 Z2927 57),Z988⟩,⟨Z1210,(R Z2379 u78 78),Z3211,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1254 57),(R Z2432 u103 103),Z3318⟩,⟨Z503,Z1541,Z2648,Z3591⟩,⟨Z804,(R u101 Z1901 101),Z2804,Z3841⟩,⟨Z1038,Z2234,(R u121 Z2977 121),Z1038⟩⟩,⟨⟨Z186,Z1363,(R Z2487 u128 128),Z3373⟩,⟨(R Z567 u10 10),Z1644,Z2683,Z3656⟩,⟨(R u90 Z904 90),(R Z2035 u39 39),Z2850,Z3886⟩,⟨Z1113,(R u37 Z2278 37),(R u121 Z3039 121),Z1113⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u90 Z1421 90),Z2563,Z3434⟩,⟨(R u14 Z654 14),Z1751,(R u101 Z2740 101),Z3719⟩,⟨Z950,(R u121 Z2093 121),(R u57 Z2915 57),Z4142⟩,⟨(R u71 Z1174 71),(R u14 Z2345 14),(R u121 Z3150 121),(R u71 Z1174 71)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1502,Z2618,Z3510⟩,⟨(R Z754 u95 95),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2780,Z3784⟩,⟨Z995,Z2191,(R u121 Z2931 121),Z995⟩,⟨Z1217,Z2385,(R Z3258 u128 128),Z1217⟩⟩⟩,⟨⟨⟨Z141,(R u121 Z1274 121),Z2462,Z3324⟩,⟨Z525,Z1555,Z2654,Z3596⟩,⟨(R Z810 u78 78),(R u37 Z1912 37),Z2817,Z3868⟩,⟨(R (R Z1070 u69 69) u81 81),Z2250,(R u121 (R u90 Z2981 90) 121),(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R Z191 u67 67),Z1367,(R u57 Z2497 57),Z3385⟩,⟨Z571,(R (R Z1656 u95 95) u128 128),Z2692,Z3666⟩,⟨(R u90 Z908 90),Z2053,Z2859,(R (R Z4014 u60 60) u124 124)⟩,⟨Z1126,(R u101 Z2307 101),(R u57 Z3106 57),Z1126⟩⟩,⟨⟨(R u7 Z340 7),Z1426,Z2567,Z3452⟩,⟨(R u7 Z710 7),Z1758,Z2754,Z3733⟩,⟨(R (R Z966 u67 67) u81 81),(R u121 Z2109 121),(R u57 Z2919 57),(R (R Z4150 u60 60) u124 124)⟩,⟨Z1187,Z2358,Z3193,Z1187⟩⟩,⟨⟨(R u65 Z428 65),(R u14 Z1510 14),Z2636,Z3527⟩,⟨(R u14 Z769 14),Z1843,Z2788,Z3791⟩,⟨Z1000,Z2217,(R u121 Z2936 121),Z1000⟩,⟨Z1223,(R Z2404 u39 39),(R (R Z3262 u95 95) u128 128),Z1223⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
