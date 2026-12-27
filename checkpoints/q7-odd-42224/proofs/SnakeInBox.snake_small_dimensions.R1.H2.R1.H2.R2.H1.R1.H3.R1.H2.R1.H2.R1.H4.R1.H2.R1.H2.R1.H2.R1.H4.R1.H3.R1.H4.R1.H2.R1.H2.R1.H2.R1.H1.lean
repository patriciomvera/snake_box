import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s1723844 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1105987) (lf 286725) (lf 286725)) (lf 11476983971) (lf 7896134315035445444742) (lf 15973843152)) (node (node (lf 9887797121270329483268) (lf 11275108392) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 102815948431523) (lf 12396644407632502292496) (lf 3260675)) (node (node (lf 86321931657349) (lf 123158187999296) (lf 86321931657349) (lf 86321931657349)) (lf 11879686289) (lf 53332555817045) (lf 3473717)) (node (lf 8117414157133615939724) (lf 69823216705591) (lf 59930162520133) (lf 3342687))) (node (node (node (lf 872488965) (lf 17046683655) (lf 872488965) (lf 872488965)) (lf 95119098552483) (lf 936859236700815496) (lf 8523800679)) (node (node (lf 1433759) (lf 12214255668) (lf 1433759) (lf 1433759)) (lf 103915460059301) (lf 48933972369477) (lf 3195149)) (node (node (lf 118208171548823) (lf 15436636262) (lf 118208171548823) (lf 118208171548823)) (lf 1387137825643986964) (lf 123160135155916) (lf 3375425)) (node (lf 10805829783) (lf 140200551866543) (lf 15973802182) (lf 3424615))) (node (node (node (lf 7231862348606289805445) (lf 10201366552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127004935774371) (lf 1679437) (lf 70926889607261)) (node (node (lf 11879456905) (lf 105565330604086) (lf 11879456905) (lf 11879456905)) (lf 4228243499) (lf 103367511432038939215151126) (lf 3424537)) (node (node (lf 10268893333) (lf 15033172047) (lf 10268893333) (lf 10268893333)) (lf 1499289) (lf 123710025162911) (lf 3424585)) (node (lf 53328528777241) (lf 12953575613) (lf 109412288176133265261609002) (lf 3539315))) (node (node (node (lf 40134926016521) (lf 126454307012636) (lf 40134926016521) (lf 40134926016521)) (lf 10920688686960707141640) (lf 15906611405) (lf 115457138711701987074490430)) (node (node (lf 84672462880915) (lf 12482895930) (lf 84672462880915) (lf 84672462880915)) (lf 35737416622121) (lf 53332287332425) (lf 3408169)) (node (node (lf 981871590655615122) (lf 14362116182) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187741) (lf 106390194929471084095537232) (lf 3473749)) (node (lf 106113677893785) (lf 55531042054213) (lf 1957999) (lf 3506559)))) (node (node (node (node (lf 9518817198302440767492) (lf 688135) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969251) (lf 44535120453701) (lf 15839396016)) (node (node (lf 112710479126669) (lf 11543150636) (lf 112710479126669) (lf 112710479126669)) (lf 129205167055019) (lf 123709085556881) (lf 3350935)) (node (node (lf 1237015) (lf 139650862661696) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 53332555767885) (lf 3408183)) (node (lf 2214846491) (lf 96114251527134608856825886) (lf 13134550210374361710628) (lf 3490145))) (node (node (node (lf 4630618117) (lf 94568200896536) (lf 4630618117) (lf 4630618117)) (lf 94569275629700) (lf 630851) (lf 7986798647)) (node (node (lf 1140957193) (lf 1597492) (lf 1140957193) (lf 1140957193)) (lf 130303739076749) (lf 46734814781461) (lf 3211535)) (node (node (lf 7895918115861830975622) (lf 17047249022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307581975) (lf 53332690034719) (lf 3506497)) (node (lf 12819095707) (lf 7084410014100092207262) (lf 57731273498697) (lf 3228009))) (node (node (node (lf 319495) (lf 92369446043676) (lf 319495) (lf 319495)) (lf 8486285992611741450374) (lf 6241755205) (lf 1711438235534573660)) (node (node (lf 14027202705) (lf 12214460470) (lf 14027202705) (lf 14027202705)) (lf 7449600047) (lf 122609976533143) (lf 3244315)) (node (node (lf 10268876937) (lf 15436734566) (lf 10268876937) (lf 10268876937)) (lf 105565331456152) (lf 140202699612319) (lf 3162443)) (node (lf 53328528744465) (lf 12953559201) (lf 130857723322538) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 11274715176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920940892388331913224) (lf 663631) (lf 17114710206)) (node (node (lf 29139004465171) (lf 123157785346106) (lf 29139004465171) (lf 29139004465171)) (lf 35737416572945) (lf 1794139) (lf 3522857)) (node (node (lf 10478164982626875818004) (lf 15033204832) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1564735) (lf 106390194929469984315408416) (lf 3408215)) (node (lf 123708011454621) (lf 55531042021381) (lf 13503584176538449985582) (lf 10470088732)))) (node (node (node (node (lf 1597573) (lf 15033171975) (lf 1597573) (lf 1597573)) (lf 55528357437477) (lf 57729796874249) (lf 974899)) (node (node (lf 918828891648401540) (lf 109962706092076) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417261) (lf 14027399313) (lf 3482023)) (node (node (lf 47830836387863) (lf 1597524) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 68725987057693) (lf 3522871)) (node (lf 2080595991) (lf 106115691405471) (lf 61029808365639) (lf 3375461))) (node (node (node (lf 10000343173) (lf 105563317338136) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 1679555) (lf 8389615707)) (node (node (lf 5435957257) (lf 688180) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488486540) (lf 12544200349672429731908) (lf 3326223)) (node (node (lf 18143619768329) (lf 123158724870216) (lf 18143619768329) (lf 18143619768329)) (lf 11437512780695877238806) (lf 52232909938719) (lf 3195205)) (node (lf 14966841503) (lf 70922862583857) (lf 1621353597059760200) (lf 3309933))) (node (node (node (lf 1368199) (lf 105563585773596) (lf 1368199) (lf 1368199)) (lf 26940786663461) (lf 7315496973) (lf 70927023595583)) (node (node (lf 1812111379) (lf 123157516910646) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 14430027926) (lf 3490077)) (node (node (lf 32437673615379) (lf 17047347326) (lf 32437673615379) (lf 32437673615379)) (lf 11585104749883086422042) (lf 9371950412022486253726) (lf 3293515)) (node (lf 87046200935750735069642768) (lf 581699) (lf 68726792478765) (lf 3441021))) (node (node (node (lf 110512261111941) (lf 11274838056) (lf 110512261111941) (lf 110512261111941)) (lf 11879653513) (lf 1712335) (lf 70927023841345)) (node (node (lf 29138736029701) (lf 139650460008506) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783085) (lf 6376087579) (lf 3440941)) (node (node (lf 103914654638235) (lf 15435874404) (lf 103914654638235) (lf 103914654638235)) (lf 69823350956091) (lf 123709957996704) (lf 3539287)) (node (lf 2617548835) (lf 109964384813188) (lf 17114718439) (lf 425991)))) (node (node (node (node (lf 1597587) (lf 15435874311) (lf 1597587) (lf 1597587)) (lf 29140078338053) (lf 99135754527527676485877768) (lf 811091)) (node (node (lf 1302673) (lf 11543543852) (lf 1302673) (lf 1302673)) (lf 11068532859376786243596) (lf 6107603027) (lf 3178761)) (node (node (lf 84022336846697872777953286) (lf 15033983072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959840803) (lf 105180088500219139439820828) (lf 3522875)) (node (lf 6375596055) (lf 140200686117023) (lf 108203214755541699262988326) (lf 3506533))) (node (node (node (lf 13221601413) (lf 10201194520) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 1925327) (lf 8523833403)) (node (node (lf 9731940489) (lf 15435874356) (lf 9731940489) (lf 9731940489)) (lf 3288719399) (lf 12544200349672429617172) (lf 3277079)) (node (node (lf 10330573015638421454868) (lf 139651399532616) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12282290327) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 53328528793625) (lf 1441222253865320496) (lf 7315742763) (lf 3309935))) (node (node (node (lf 22541666164741) (lf 10469670940) (lf 22541666164741) (lf 22541666164741)) (lf 57727649128487) (lf 14027432077) (lf 115457138711704186634747998)) (node (node (lf 5570256915) (lf 139650191573046) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 48934106603545) (lf 3178789)) (node (node (lf 120407194837147) (lf 15435874388) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844155546) (lf 53332690051105) (lf 3227987)) (node (lf 123705863954589) (lf 1630403) (lf 13429720636300764741676) (lf 3359103))) (node (node (node (lf 7379454317793297612932) (lf 13892911144) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10994736874783114616866) (lf 1712209) (lf 3187075)) (node (node (lf 46732801187861) (lf 12885549120) (lf 46732801187861) (lf 46732801187861)) (lf 97318390276241) (lf 14832853147) (lf 3309873)) (node (node (lf 121506572181645) (lf 139653412798566) (lf 121506572181645) (lf 121506572181645)) (lf 69823350956079) (lf 6778806307) (lf 3211615)) (node (lf 3422871587) (lf 98530627489893313900199942) (lf 140203773452463) (lf 12482723847))))) (node (node (node (node (node (lf 548869) (lf 13422362631) (lf 548869) (lf 548869)) (lf 93469629776035) (lf 8486430125394151096454) (lf 15973843120)) (node (node (lf 9887797121271134814221) (lf 126455112319016) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 129204227498147) (lf 14027432137) (lf 3285391)) (node (node (lf 85772108734610) (lf 12885721152) (lf 85772108734610) (lf 85772108734610)) (lf 12953460905) (lf 68725987057755) (lf 3506485)) (node (lf 8117414155484147122316) (lf 69823216705583) (lf 59930430971973) (lf 3375457))) (node (node (node (lf 1409359877) (lf 17046757502) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 110514207752328) (lf 8523800663)) (node (node (lf 1695903) (lf 12482723892) (lf 1695903) (lf 1695903)) (lf 130303739125925) (lf 48933972369429) (lf 3244301)) (node (node (lf 118209782161559) (lf 1015875) (lf 118209782161559) (lf 118209782161559)) (lf 1387137825643986964) (lf 121510666272924) (lf 3408193)) (node (lf 12819112095) (lf 140200551866527) (lf 15973802150) (lf 3457383))) (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 5436448837) (lf 70926889492573)) (node (node (lf 14026940553) (lf 12214362166) (lf 14026940553) (lf 14026940553)) (lf 7449468971) (lf 103367511405016791359471638) (lf 3490073)) (node (node (lf 10805780631) (lf 819279) (lf 10805780631) (lf 10805780631)) (lf 1581225) (lf 140202833862815) (lf 3457353)) (node (lf 35736342732817) (lf 12953575601) (lf 16040960235) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 10469998620) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331929636) (lf 14832738445) (lf 115457101795695841518534718)) (node (node (lf 1220629) (lf 13893058618) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 53332287332377) (lf 3424553)) (node (node (lf 981886983952621714) (lf 126458199326806) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399599773) (lf 106389051217826615441096736) (lf 3490133)) (node (lf 123705863938201) (lf 46734143692805) (lf 69826438324327) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 1106004) (lf 1106053) (lf 1106053)) (lf 29140078338083) (lf 40136939708425) (lf 1007735)) (node (node (lf 112711552868493) (lf 100067101294636) (lf 112711552868493) (lf 112711552868493)) (lf 129205167022243) (lf 14027432081) (lf 3416479)) (node (node (lf 30238247673875) (lf 13422362691) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 68725987057749) (lf 3424567)) (node (lf 2214846487) (lf 96114251522628260181950494) (lf 13134568224772871192612) (lf 3514795))) (node (node (node (lf 2483200005) (lf 10200973336) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 876635) (lf 7986667575)) (node (node (lf 2214731789) (lf 13422362676) (lf 2214731789) (lf 2214731789)) (lf 6936768500368374268044) (lf 51133264076821) (lf 3244303)) (node (node (lf 1253401) (lf 13422420040) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 69825498701911) (lf 3522881)) (node (lf 14966579355) (lf 9371810785588483047582) (lf 57731273498665) (lf 3359083))) (node (node (node (lf 581639) (lf 10469408796) (lf 581639) (lf 581639)) (lf 8486322024707362447494) (lf 7315497029) (lf 1711436586065690716)) (node (node (lf 7674638256168252833928) (lf 13893025846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 14899929286) (lf 3277083)) (node (node (lf 10805780617) (lf 1015887) (lf 10805780617) (lf 10805780617)) (lf 1531963) (lf 140202699579551) (lf 3195211)) (node (lf 53330676293657) (lf 12953460897) (lf 1941613) (lf 3375485))) (node (node (node (lf 84122371432581) (lf 100066832859176) (lf 84122371432581) (lf 84122371432581)) (lf 11879653543) (lf 647239) (lf 17114579134)) (node (node (lf 46732801122323) (lf 12483067962) (lf 46732801122323) (lf 46732801122323)) (lf 11215841098488869093392) (lf 6376104027) (lf 3195179)) (node (node (lf 10478164982626875768844) (lf 126458870415456) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 35738356244535) (lf 123709958095056) (lf 3424599)) (node (lf 123705863905425) (lf 97926090784102505085681668) (lf 16040943847) (lf 11274616839)))) (node (node (node (node (lf 1204359) (lf 15033491552) (lf 1204359) (lf 1204359)) (lf 29139809902597) (lf 99135754527527676485877828) (lf 1007715)) (node (node (lf 253969) (lf 11543412780) (lf 253969) (lf 253969)) (lf 11068262641749675245580) (lf 15101206673) (lf 3514795)) (node (node (lf 47832447000599) (lf 14362001475) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 68725718556749) (lf 3359035)) (node (lf 4228112411) (lf 140200686117051) (lf 61029808365607) (lf 3391845))) (node (node (node (lf 11074084997) (lf 10201096216) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 1794253) (lf 8389615675)) (node (node (lf 3288604689) (lf 14362001460) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488437388) (lf 12544200349672429731860) (lf 3277077)) (node (node (lf 48930482233367) (lf 13422592072) (lf 48930482233367) (lf 48930482233367)) (lf 11437512784544503480342) (lf 69825364418591) (lf 3227973)) (node (lf 1318945) (lf 70922862583841) (lf 1925227) (lf 3162479))) (node (node (node (lf 1630343) (lf 13087506460) (lf 1630343) (lf 1630343)) (lf 22542605918217) (lf 14027432133) (lf 69827243663455)) (node (node (lf 3422724115) (lf 12214632502) (lf 3422724115) (lf 3422724115)) (lf 12819226795) (lf 122060220711062) (lf 3440927)) (node (node (lf 10404224882845128286226) (lf 14362001492) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911211163) (lf 1843297) (lf 3342667)) (node (lf 87046201075363972919820304) (lf 680003) (lf 68726792429645) (lf 3473789))) (node (node (node (lf 110511187435657) (lf 13087604776) (lf 110511187435657) (lf 110511187435657)) (lf 792726454291169416) (lf 1695943) (lf 70927023611969)) (node (node (lf 46730922074117) (lf 12885450816) (lf 46730922074117) (lf 46730922074117)) (lf 11879702701) (lf 6107586587) (lf 3457325)) (node (node (lf 121506840682651) (lf 1015908) (lf 121506840682651) (lf 121506840682651)) (lf 35738356211759) (lf 123709823778976) (lf 3359067)) (node (lf 2885984291) (lf 112163408068740) (lf 16040911023) (lf 1105972)))) (node (node (node (node (lf 1597603) (lf 15436144742) (lf 1597603) (lf 1597603)) (lf 55528894341157) (lf 99135754527527676485861384) (lf 811059)) (node (node (lf 1433745) (lf 126455380754476) (lf 1433745) (lf 1433745)) (lf 97318390292645) (lf 5704933395) (lf 3227913)) (node (node (lf 84023517438318590189256710) (lf 819267) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840787) (lf 105181121531399715726917660) (lf 3277119)) (node (lf 6375858207) (lf 105015911309487) (lf 108203214782563847118569510) (lf 3539301))) (node (node (node (lf 11074183301) (lf 10201235480) (lf 11074183301) (lf 11074183301)) (lf 88858040197222780681601030) (lf 1794243) (lf 8255266875)) (node (node (lf 10805715085) (lf 1015860) (lf 10805715085) (lf 10805715085)) (lf 4228259887) (lf 1761367) (lf 3326231)) (node (node (lf 10330573011789929414664) (lf 688207) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 104465886920854) (lf 123710025195735) (lf 3342663)) (node (lf 53330676293663) (lf 1441222253865320480) (lf 7449960547) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 117658213859356) (lf 40133852209157) (lf 40133852209157)) (lf 57727112241161) (lf 14832738501) (lf 115457138711704186634747966)) (node (node (lf 10134659219) (lf 105565599039546) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 53332287348809) (lf 3227943)) (node (node (lf 102814874558611) (lf 1015892) (lf 102814874558611) (lf 102814874558611)) (lf 103366643761306) (lf 53332690018337) (lf 3375445)) (node (lf 123705863954585) (lf 1613893) (lf 15906726061) (lf 3383707))) (node (node (node (lf 1155085) (lf 11274977320) (lf 1155085) (lf 1155085)) (lf 10994736881380318601250) (lf 53331750395977) (lf 3195139)) (node (node (lf 46732801122309) (lf 13893107776) (lf 46732801122309) (lf 46732801122309)) (lf 11879686313) (lf 14967070875) (lf 3375413)) (node (node (lf 6936696433977169445004) (lf 17046683772) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956063) (lf 7181492323) (lf 3244383)) (node (lf 6644097059) (lf 98531217785703672605851654) (lf 9372022478413690945710) (lf 12483354682))))) (node (node (node (node (node (lf 286739) (lf 13422878792) (lf 286739) (lf 286739)) (lf 1351717) (lf 8486466157489704943750) (lf 130857723101360)) (node (node (lf 95117487743109) (lf 11275305000) (lf 95117487743109) (lf 95117487743109)) (lf 129205167038635) (lf 114912724066449) (lf 3293443)) (node (node (lf 83572884127876) (lf 126456722931776) (lf 83572884127876) (lf 83572884127876)) (lf 11879653521) (lf 68725718605909) (lf 3522869)) (node (lf 8117414157133615890572) (lf 69823216672815) (lf 13134568226422340206660) (lf 3408225))) (node (node (node (lf 2483101701) (lf 85772107743256) (lf 2483101701) (lf 2483101701)) (lf 94569275629730) (lf 114362699792520) (lf 8523800631)) (node (node (lf 927837191354318982) (lf 12885426228) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304812884139) (lf 51132995625029) (lf 3326221)) (node (node (lf 118209782210711) (lf 1597564) (lf 118209782210711) (lf 118209782210711)) (lf 169328347742228) (lf 1826911) (lf 3440961)) (node (lf 14966595743) (lf 140200551833775) (lf 130857387475110) (lf 3506535))) (node (node (node (lf 73735) (lf 10201563160) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 6241787981) (lf 14020102025499227553884)) (node (node (lf 11879587985) (lf 13087719478) (lf 11879587985) (lf 11879587985)) (lf 4228243495) (lf 103367511432038939215052822) (lf 3522841)) (node (node (lf 10268893321) (lf 1695844) (lf 10268893321) (lf 10268893321)) (lf 1581209) (lf 140202699612375) (lf 3490121)) (node (lf 53330676293661) (lf 12953575585) (lf 15906726059) (lf 3449251))) (node (node (node (lf 79790579942186610048679940) (lf 139648446742556) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10920940888539839889416) (lf 15906480269) (lf 140203773386943)) (node (node (lf 29138736029715) (lf 12482936890) (lf 29138736029715) (lf 29138736029715)) (lf 26941055115281) (lf 48933972287513) (lf 3457321)) (node (node (lf 1286173) (lf 14362312790) (lf 1286173) (lf 1286173)) (lf 106115557073053) (lf 106390194929471084095537184) (lf 3539285)) (node (lf 106113677893777) (lf 55530236715013) (lf 69826438291503) (lf 10200743943)))) (node (node (node (node (lf 1204357) (lf 14362001415) (lf 1204357) (lf 1204357)) (lf 55528894275619) (lf 57729259986953) (lf 974947)) (node (node (lf 95118293049477) (lf 102266124582956) (lf 95118293049477) (lf 95118293049477)) (lf 1053937981860438178) (lf 15101206729) (lf 3449251)) (node (node (lf 47830433718291) (lf 13423370312) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 53332555767837) (lf 3473719)) (node (lf 4228128799) (lf 106115691405495) (lf 13134568226422339960868) (lf 3539297))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (lf 30239321546787) (lf 12175328519692063703106) (lf 8523849851)) (node (node (lf 2214731785) (lf 647220) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486564) (lf 48933972254741) (lf 3260687)) (node (node (lf 18143619768341) (lf 13422461000) (lf 18143619768341) (lf 18143619768341)) (lf 11437512784544503578662) (lf 69825498701855) (lf 3547567)) (node (lf 12819095703) (lf 1581121) (lf 57731273269289) (lf 3506539))) (node (node (node (lf 1122439) (lf 100066027552796) (lf 1122439) (lf 1122439)) (lf 8486322024707295297670) (lf 5167947789) (lf 1711438235534458972)) (node (node (lf 1204243) (lf 12214501430) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 122060220711062) (lf 3326235)) (node (node (lf 720660063086346376) (lf 1695868) (lf 720660063086346376) (lf 720660063086346376)) (lf 11585104751532957909034) (lf 8265145767599913156766) (lf 3244363)) (node (lf 53330676293649) (lf 869299194305052832) (lf 68726792478821) (lf 3391869))) (node (node (node (lf 92918464454789) (lf 102265856147496) (lf 92918464454789) (lf 92918464454789)) (lf 11342766217) (lf 778319) (lf 140203706269886)) (node (node (lf 29139004497941) (lf 126456320278586) (lf 29139004497941) (lf 29139004497941)) (lf 11215908654132681342992) (lf 6241869907) (lf 3244331)) (node (node (lf 88521223397525) (lf 15033401440) (lf 88521223397525) (lf 88521223397525)) (lf 35738356244527) (lf 123709958095008) (lf 3473751)) (node (lf 123708011454609) (lf 97926681079912863791333380) (lf 17114718443) (lf 11275395112)))) (node (node (node (node (lf 1335431) (lf 819207) (lf 1335431) (lf 1335431)) (lf 55528894308389) (lf 99135164195684672269221896) (lf 1007699)) (node (node (lf 9961593105864873607174) (lf 117659287601196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11068532859376786292772) (lf 8265082710607389065360) (lf 3547567)) (node (node (lf 47832446984211) (lf 14362894422) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 68725718556701) (lf 3391803)) (node (lf 6375596059) (lf 140200686117047) (lf 108203214782563847118798918) (lf 3424613))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 1925325) (lf 8523833451)) (node (node (lf 5436088337) (lf 15033172020) (lf 5436088337) (lf 5436088337)) (lf 1433647) (lf 12544182333624451366932) (lf 3211543)) (node (node (lf 48930482233365) (lf 126457259802696) (lf 48930482233365) (lf 48930482233365)) (lf 12819292327) (lf 105784551419033653416149022) (lf 3162439)) (node (lf 35736342749213) (lf 70922862469153) (lf 7449976939) (lf 3211631))) (node (node (node (lf 1122313) (lf 109961632350236) (lf 1122313) (lf 1122313)) (lf 57727112241189) (lf 14832771277) (lf 69826975096895)) (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 53332287348821) (lf 3522847)) (node (node (lf 10404368998033204142098) (lf 15033172052) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466222637226) (lf 53332690051153) (lf 3178833)) (node (lf 88521357631641) (lf 811075) (lf 68726792429613) (lf 3506557))) (node (node (node (lf 110512261177481) (lf 109962437656616) (lf 110512261177481) (lf 110512261177481)) (lf 1400875) (lf 1827023) (lf 70926889394241)) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (lf 11879702697) (lf 104576584825608357357961242) (lf 3178801)) (node (node (lf 86322065875085) (lf 17046683748) (lf 86322065875085) (lf 86322065875085)) (lf 35738356211743) (lf 6913040483) (lf 3244381)) (node (lf 3422855203) (lf 1630279) (lf 17114718383) (lf 12214255623)))) (node (node (node (node (lf 873787397950718084) (lf 1015815) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275589) (lf 114912455614601) (lf 679987)) (node (node (lf 1302663) (lf 11543740460) (lf 1302663) (lf 1302663)) (lf 103915728511147) (lf 102157552558725185994768402) (lf 3326217)) (node (node (lf 84023517546408279781031942) (lf 1597540) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 169328347856932) (lf 123709890977949) (lf 3309887)) (node (lf 86441664369572614550798358) (lf 105015911309471) (lf 108203214782563297027211302) (lf 3359079))) (node (node (node (lf 13221666949) (lf 117657945423896) (lf 13221666949) (lf 13221666949)) (lf 88859811084653856798556166) (lf 1925339) (lf 8255135803)) (node (node (lf 14026940557) (lf 17046683700) (lf 14026940557) (lf 14026940557)) (lf 7449485359) (lf 52232641372183) (lf 3375385)) (node (node (lf 10330573015638421454856) (lf 1695828) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1581239) (lf 140202833862875) (lf 3375433)) (node (lf 18143888220177) (lf 11806492703664705503264) (lf 7449960491) (lf 3359091))) (node (node (node (lf 22541666230281) (lf 123155772080156) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 15906480325) (lf 115457138711704186634616894)) (node (node (lf 10403094675) (lf 12482797626) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 53332287348761) (lf 3309863)) (node (node (lf 120409073885339) (lf 17046683732) (lf 120409073885339) (lf 120409073885339)) (lf 104466155389082) (lf 53332689952801) (lf 3391829)) (node (lf 123708011454623) (lf 46734412161093) (lf 15906480301) (lf 3408255))) (node (node (node (lf 24740957921293) (lf 117659019165736) (lf 24740957921293) (lf 24740957921293)) (lf 102816082665643) (lf 53331750363153) (lf 3227907)) (node (node (lf 83417800140907063963435012) (lf 12885590080) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751766673) (lf 122060556427418) (lf 3391797)) (node (lf 8117288054694580748428) (lf 34638576148527) (lf 6913024035) (lf 3277151)) (node (lf 6644129827) (lf 98531217821735768159698950) (lf 16040960209) (lf 12885426183))))) (node (node (node (node (node (lf 548899) (lf 1105999) (lf 548899) (lf 548899)) (lf 29139809902627) (lf 1646665) (lf 15973613744)) (node (node (lf 95118293082253) (lf 139649252048936) (lf 95118293082253) (lf 95118293082253)) (lf 102816082649251) (lf 15101206733) (lf 3326211)) (node (node (lf 85772108734596) (lf 12885917760) (lf 85772108734596) (lf 85772108734596)) (lf 12953460881) (lf 68725718605853) (lf 3359031)) (node (lf 1302559) (lf 69823216672799) (lf 13134568226422340206628) (lf 3440993))) (node (node (node (lf 4630585349) (lf 92369177608216) (lf 4630585349) (lf 4630585349)) (lf 92370051022980) (lf 114362699776136) (lf 7986798679)) (node (node (lf 1187857) (lf 548916) (lf 1187857) (lf 1187857)) (lf 130304007577741) (lf 51132995624981) (lf 3162383)) (node (node (lf 6715326495144419672198) (lf 17046683715) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 69825498701915) (lf 3473729)) (node (lf 10671579287) (lf 140200551833759) (lf 15503769766) (lf 3539303))) (node (node (node (lf 188423) (lf 139648178307096) (lf 188423) (lf 188423)) (lf 6715398561535624495238) (lf 7315529805) (lf 1711438235534573676)) (node (node (lf 14027071633) (lf 109963377180726) (lf 14027071633) (lf 14027071633)) (lf 7449468967) (lf 103367511432038389123694614) (lf 3195163)) (node (node (lf 10805780629) (lf 15435874383) (lf 10805780629) (lf 10805780629)) (lf 1384601) (lf 122610245099679) (lf 3539273)) (node (lf 35736342700049) (lf 12953559217) (lf 16040943787) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 94569274638376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10920940892388331929608) (lf 8707854109071898083468) (lf 17114710238)) (node (node (lf 46730922074131) (lf 117660227125306) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605713) (lf 53332287234073) (lf 3506473)) (node (node (lf 51129505521677) (lf 139652339056726) (lf 51129505521677) (lf 51129505521677)) (lf 105565801250972) (lf 106390194929471083827036192) (lf 3359063)) (node (lf 123705863938193) (lf 55531042086981) (lf 13503516619794991923246) (lf 10201653272)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (lf 29140078370853) (lf 44535120437257) (lf 974931)) (node (node (lf 112711552966797) (lf 105564659515436) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064422562) (lf 123709085524113) (lf 3457285)) (node (node (lf 30238650343447) (lf 688195) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 68725987057741) (lf 3506487)) (node (lf 6375612447) (lf 106115691405487) (lf 1892455) (lf 3228003))) (node (node (node (lf 78582687194285503361908741) (lf 102264782405656) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56627600613411) (lf 1695949) (lf 8389615723)) (node (node (lf 3288473609) (lf 1695796) (lf 3288473609) (lf 3288473609)) (lf 8707655931444491223180) (lf 51132995510293) (lf 3293455)) (node (node (lf 13745439023113) (lf 117661166649416) (lf 13745439023113) (lf 13745439023113)) (lf 11437512784544503578646) (lf 69825364451415) (lf 3178821)) (node (lf 14966579351) (lf 35738356162593) (lf 57731139051561) (lf 3178861))) (node (node (node (lf 1237127) (lf 102265050841116) (lf 1237127) (lf 1237127)) (lf 1384489) (lf 7315628109) (lf 2089087)) (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 14899929238) (lf 3391773)) (node (node (lf 1269787) (lf 17046683727) (lf 1269787) (lf 1269787)) (lf 11585104751532957909018) (lf 9371954918371161129118) (lf 3260747)) (node (lf 87045020344130017658339344) (lf 565315) (lf 59930565189677) (lf 3416479))) (node (node (node (lf 110510650499205) (lf 105564391079976) (lf 110510650499205) (lf 110510650499205)) (lf 11342749833) (lf 909391) (lf 70927023841377)) (node (node (lf 46731190542357) (lf 12483264570) (lf 46731190542357) (lf 46731190542357)) (lf 97318524526761) (lf 6241869851) (lf 3309867)) (node (node (lf 88521223397517) (lf 139653010145376) (lf 88521223397517) (lf 88521223397517)) (lf 35738356244511) (lf 1013431976714698912) (lf 3490135)) (node (lf 7084274890716363292816) (lf 112713432342661) (lf 16040943791) (lf 11543085063)))) (node (node (node (node (lf 1335443) (lf 1106020) (lf 1335443) (lf 1335443)) (lf 55528088969221) (lf 99135754527523827993837576) (lf 1007667)) (node (node (lf 1187975) (lf 123156845821996) (lf 1187975) (lf 1187975)) (lf 11068532857727317475340) (lf 5839167571) (lf 3383707)) (node (node (lf 47832447049751) (lf 15033172035) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 68725718491165) (lf 3440955)) (node (lf 4228112407) (lf 140200686117039) (lf 108203214782563847118798886) (lf 3457381))) (node (node (node (lf 10000375941) (lf 109961363914776) (lf 10000375941) (lf 10000375941)) (lf 56628540137507) (lf 1794255) (lf 8523833435)) (node (node (lf 5436219409) (lf 819252) (lf 5436219409) (lf 5436219409)) (lf 3288719403) (lf 12544200348022960848916) (lf 3227927)) (node (node (lf 10330320810210796666888) (lf 13422788680) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819292311) (lf 105785658228184424664121374) (lf 3211591)) (node (lf 35736342749209) (lf 1441187619047604256) (lf 7315742819) (lf 3285391))) (node (node (node (lf 22541129293829) (lf 13892812828) (lf 22541129293829) (lf 22541129293829)) (lf 26940786663433) (lf 15906513101) (lf 69826438225983)) (node (node (lf 3422773267) (lf 12214829110) (lf 3422773267) (lf 3422773267)) (lf 12819226791) (lf 48934106603593) (lf 3178785)) (node (node (lf 102815008792731) (lf 819284) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637210) (lf 70925010329693) (lf 3342673)) (node (lf 106113677910173) (lf 1614019) (lf 68726792233005) (lf 3539325))) (node (node (node (lf 6198790635083801870468) (lf 11274936360) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994520702001000833058) (lf 1958095) (lf 3162371)) (node (node (lf 29139004465157) (lf 109964048269376) (lf 29139004465157) (lf 29139004465157)) (lf 12953460911) (lf 14967087323) (lf 3211569)) (node (node (lf 121506840682645) (lf 15436054630) (lf 121506840682645) (lf 121506840682645)) (lf 69823350956087) (lf 7181475939) (lf 3277149)) (node (lf 2886000675) (lf 56630687899719) (lf 140203773485231) (lf 12214919222)))) (node (node (node (node (lf 1089541) (lf 1106044) (lf 1089541) (lf 1089541)) (lf 88255274378863047984037892) (lf 114362699792580) (lf 13651140118577370775602)) (node (node (lf 1433735) (lf 139649520484396) (lf 1433735) (lf 1433735)) (lf 97318390292621) (lf 51133264076883) (lf 3178765)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 169328347856916) (lf 123709890863261) (lf 3350935)) (node (lf 10805829787) (lf 140200551866551) (lf 131407143297191) (lf 3408231))) (node (node (node (lf 13221798021) (lf 123155503644696) (lf 13221798021) (lf 13221798021)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 70926889607277)) (node (node (lf 10805715081) (lf 102266795671606) (lf 10805715081) (lf 10805715081)) (lf 3154468903) (lf 103367511432038939215151174) (lf 3408153)) (node (node (lf 10330573015638421438472) (lf 14362001487) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1499305) (lf 140202833862871) (lf 3408201)) (node (lf 35736342732825) (lf 1441222253865205792) (lf 7181459499) (lf 3391859))) (node (node (node (lf 40133852274697) (lf 10469802012) (lf 40133852274697) (lf 40133852274697)) (lf 57727649128457) (lf 13758931085) (lf 115457138711704186097745982)) (node (node (lf 10403111059) (lf 109963645616186) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 48934106505241) (lf 3375401)) (node (node (lf 102815008776339) (lf 123159664394326) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187757) (lf 53332555735073) (lf 3424597)) (node (lf 88521223381137) (lf 55530505183301) (lf 130307833036972) (lf 3441023))) (node (node (node (lf 9887797112474236461060) (lf 123156577386536) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129204361732267) (lf 12396576851988690042896) (lf 3252619)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (lf 12953460909) (lf 1810525) (lf 3424565)) (node (lf 8117414157133615939732) (lf 34638576148511) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 11476967587) (lf 127008023060679) (lf 16040730801) (lf 12886007872))))))
set_option maxRecDepth 524288 in
private def p1723844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2c4e64b2787ae0f6420f4b25874a0e9c0524b2388ee11c43034b2186c20d5a58fc6490c2a12c258ec3f51637125c2614243848617e42d14b198c16192258bc6110c1e2bd258ac6ff063d299e08484ce8dff1bfc533864896270f6c2134b11821214942674b0f8b8e0a32120c22104820a041014b0d84862c2e2f985a296130c341914b078be2168a582c7d10c892c0e316866f0cb92c0604381df030919de3e3867700111cce3e1873295ff0fd4261469b8f861a6a504c5f10b411dae2b28a090ed52bf618580ed15d92bee4bc862911b12be64b3862b11b12bde3ce86de95eb0c7c579c9d709652bc628886488ea71d4c2164aef8b961822576c31f13be04da575c99f0775277627180f515cd1bf627180f50a1604fc4ee86fc95d308ac19d4ae7827e2b964ef831e95c70c2c1984ae188fa106256fcad70ec71d8c3244add8c2e186c3258adb8d8a161a56cc57b0afa262a56bc50b09652b561b58313076e2b4e4cf8ac095a318542594acf86160c72566c10f02162662565c21515930c2c190475d8eba105c3e7873e937f0f844df46fd8dfa1d74563c321141b187425946e5941a1b92562c64b15871d8c2594ac1822618ac1974a1b87ee16623cbc2fd05e20292362ca1b0f2d1b063e286c08d2b1a5436246a98d52025255fc9df027d1a4634886e4957b11fc04a87550f8e1a9a55dc99b04d11b8e3e286e2953703bc54d499b93361b8a55cc22b07ea169a3a6c74d08592ade4ee875c956b1e4c37049bf8aea16123dec575092e189c25a89bf0eb61f6c3de4ab382461342558c55902712abe1158262955b01541344aab89c6072c09c4aa981f22a9e2868a9e954b162430c84b4953f138454f4aa3890e15ca550c3e1140d2a7e1f084b89537070454d4a9d89ca2a6e031813e953303d425a474f8eee1a0e21686830e9d2a5e04782b286fb08c41be832c8d871e2c3614a9593361b02346c6ff0e021a3434887d10f2e192c309858695270c344e649d383b6274a548c629046a0cb2547c04700920cc2546c5871517184c3234a898b5608d413149e38c2e18444f14a87846a16b4132476781ea0c92114c7db0ecd0896112800f04512a1604a838b0e371ab43db871a9507069406280a49503167c1394a7f8a76132a53ec377077127664ec87128fb31f643ed86fa94f726743e54a798a76133a53bc2f5014929d60a1857094e70c1c17b80a494e312440524a6f892615c23a4c0c5059e029233cc6790e9210b2536c30d063929ae3e4867a94d318b43234a678f8a1f422ddc5b50b761612532c1ab09f6153a531c4970981298620b80b10825198607a84e5063e187425a465f8cc2182c32f4a5f8c720d3252ec6110c2e197252dc6130c2e29662c48a57932a0c7252ac5f505ea181a50fc50b0d260c8c30b861d0c9212dc3b1c7d10ebf1f143af46938dfe1c0c34686930fa21d8c50f4a538c4a0e041974a518c2e1922527c54101490e6e1cd80a5149b055c1ce8356873709f41cd4a4b8932141425b4a498e9610b21cdc39b06a91b4634986d08d171a2c3ae84b4948f0e841d180a4948b14fc33546978d2e1c4c1a74a4385020d6a509c38f14252906295865c947f067c519c35706b6068c5194a3d85260a642dc827a947712342b94a3993d61f2a51bc3970732029251ac9d7096928ce16980a4946327f41df46cf8f9e1b3a517c3bf145b27f41924a2b8ad615cc0d281ee945317c43344a2787fe1342512c62d0baa191a511c9a10b3128863198648943f12dc50ec6150c91282e14c8a0b0c8d286e3dd87d294330e543344a1787ae0f642114a15932a1622509c391014928463cb87bb0ec1283e16681a301492836348870094171f4c379c7bb0de51e4e3e7879288a71094211845307e528263468786940f125c25a4a05891a1822501c5150c9528061ff85a68d8f1f2436346f18dfe1f1437849ff85f60c0c44749fd93021c8a375c7c90dd52446488801c93f7123421249f9901624f405247958f8a1e524f1c9e3077127de0d581608e0f1c1c3ed86bc93eb025421686a90f921d2a4f9c9a9077d27c639487898f161e224f7c5650f9b1f343e7878493c7196c4f187d88f431f143d047118d2a1c424f6c50d038a15924f5c7db0fb1037e0d380df024d27a63ef870b8f8a1c2a4f3c7df13cb1f143b549e38fb61c82382c6950e09278609d89df8dfa27763e786be93b7187c32487bd13b31f6c3e549d7936e1c0a4eac5150c91274e0f580a48d331ef430f4069812a01a435387c70d3127460ab8356939f021c15946b18e761a2604a86890d612736107831c9397021c06549c984360c724e3c1dd03da02924e2c5cb0c95270e1a188749383085418e49bf892e187a4dec1cb077526ee186864b063e26e64c387d0936f1a4c3b149b583d615c24d9c30d063d26c602a80ca935f0acc15881ff051d26ae0e589aa935b26a41dd49ab877619244d4c723134f1f3c3e649a5892615ba4d1c6290aea084411a85870b2e26863c8879d8fb61e724cfc721133b1f6c383499b8f8a1c924ccc009012a19ec3e486a88cff002433ec67f0cf9265e2c389958e02264e3dd879693230c2c18f472b8d2a1caa4c7c7cf0eb9263604c809b0751262e004842d131319f43e1874c930f1a3437f49858c66191a4c1c493060a181a4c0c7cf0df925fe1b18353056125f60f381d90149) (q (ReplayFast.packedGroup 6 0x11ec5d64a418c4629025e0c6850e720fea5dfc629046a16ac5dd4ab18226125c27186fb0e0608a436189b715612ef611a8bbb8aea16625dcc3ff084601542d3822b04c92ede1ff85a709a208ac084832a95631edc55884b2976b17842d14bb38b5e0f845524bb1842a25ca5d7c91106412eb6293852d13e92eae02e81c9027d2ea624d84b2974f006c00c80110f452e961f085af0b192e8e00d801900221ea25d0c9e90cb52e7e391898113992e7607a831e854f021c04784950c0e0a9c3004b83812a1ee42f346ef8b5e2e0a2dec5bd00121bbc13c4b9b85c60ee23b9c01b00321dca5ccc3d909a11f1600d87c4972708c45c94b9795821edc1b48b958a4a19aa5c9c22d15352e1609d870714a52c9e1f184b8964311ac35883fc95b318941964a8390ee21c44cc4a4986c6021c1554929922e25044088998924b124c2b949218926182248ec363139d24663448780922b0c2c3e7831f12232604384490d873e0d7247ac0730922032a462c15d150522a618783110cfd0e760ab839d06b121ce03680ca85e30d7c17882fd1015214e2bb8698906b15e434c480b942602940ab83588fd313e41ad47db9092085442f47cf86160cba3e4c30b06591f1e49e8281050a00443e2c0190f1d1f0e33b867f0db21d342e9821e8f830ac415585db0036004411347bf91f60a1400888fb05020a1400c87a88f770d8c5a6439b86c60e6a051c09d01451ede3158b20803b204c00e47b3903e1eca3d6c7e70f591eae3fb87aa8f531ffc3d447a38fe61e8a3c7c80b12211e2e407878e8eff206c3c547738fd21dfa3b7c8170ee51d66411876e8e3f1fb43ac443f900a1c7a1ecc05307b110162398404880311cc200440388e6100a1fec46b07f90fee23583fa87f311ac1fc43fd87a20ff21fdc3d107f50fe61e883f88037006c21f4011802210fa00cc019087d007648c801c8f67249400e47ad906a00723d5c8c500391ea647a801c8f4722a400e478f922a00723c5c92100391dfe429801c8ee7247400e476f925200723acc87300391c7e486801c887710ec00e43d987b20072218c4310039136e38f84da8d9b1c7c36646bb8e3e1aea352c71f0d491a7638f869c885b1dfc21640958efe0252004c77f00111a063db86808aff1f0c2bf449d8f8612723a8c7c30f511b6e3e186da8d6f1f0c35b47398f861ce23a2c7c9149119ee3e4867a8e631f2439846a18f921a82343c7c70d0d1cd63e387b28e5b1f1c39a419d8e5a0672374c72d0dd11d063e287408d571f3c35547158f9e1c523a1c78b0edd1b563c58744805f1eec01746d38f761e8a357c7bb0e851a9e3ed86a689eb1f6c27a461f8f82187a355c7bf0c3d17063d685c08d4f1eac2e0457f8f1e15fa27ac77309e912763ac849c885b1d44216419d8daa0672347c6d30339025635780948d0f1a9c04a46858d560252017c68f005d002634280088d031a0400444db8d0e0022204c4db08112b365918b269537011c566474b88de1d2a51fc3d515b1285e2708a9a8147028c51f4453942e114a4d1c5ab134501a60228068964313645c24a83871a2c82529c31314a508fe024823e8477012411d4119808e046211ec049047912761e9849c8aff0f542bf45e988de17a223fc46908fd0fb61e783ec8bcf11bc2f3453988da14e229ac46d0a6914de236853687d70f3c1f54067808a019a032c04500c90ff602583fc87f7012c1fd43f980960fe2240c46909010476023811c8237011c08d474988ee1d222a7c475150501de0268076892b11c424a4129809e04a2093c04f024d092e028824a84930144124424780a2091a126c05104990fc623a854e87af0f5c1f8455188ea15422a6c4750a9910161ec840488030f6420045fb88ee17ea201c3d9080501e60268078961f0b545874a6588ea299206fc04f01bd2e4624780a4971f15d42cb4b8d95a219225c5c53f0ad92e261ff85a0970b125c08984c0931300244c48b848d5b1ab404a4a6b801229ac35a4b158a2a2c525c3c311061e084c33f4b858a0a2e1233dc67b00112e16289842c97070f8420b4b81846a09925bfc10909a11c66396871896fb0d3c37d87138fb61c4a507c0c5141d2dee3e8864a96f314fc246856a8d331f6c34c4b7786020bcc0524b7585020d524e5c07313950a0e14182028d9303ec33ec155001219f4364474b885a179c3a587c90f692dce16d80a496e30d4c1554b6f8fa219225b6c4f70cd52836506831e96d7118423182b096d3013c028833a95872b0c3244b6786c60a141aa4b658bda19a25b1c827042a21025b0c45508c218125adc0a713e92d1e1b08b5b168d2d7e299852f13e92d7625484b096b70e4c1b089d114e52d662f886028daf1b5c04a44098ac2102425f41cf812a073c36bc6a70f8e1b5a58ac0f916292d5e23a84710ae11c6e316864887130e2438d80948d5b1edc3564b5585fe07944e54b53842a22625a8c4610a412d3e1858a90969b13e41ab49cb8922272a5a5c08702f52d262ee8604966b18b432e4b27964e2cd21f9c3d707e52d1e1c983cc968b17c43034b438bda176c3024b4186421b9413144a98c3212a42c44b3f823e133a59ec49709652cee2f0860696731f444e24b3787ea2cba37fc62d0dfd2cd6303860908c2170c21f4b3389ee132a598c45b08aa107a597c3db083d2cb61b0884c9657086c10788809653) (ReplayFast.packedGroup 6 0x2fe607a8bf89a4b182430082cf0bf52f8610a8be09a47130430a8a40979717c433486670b4606c467283a88a0314042848bca820f16a42ba81069a430c2c07a8ab11739347e1fb85949a3b14943334d1b93fa0c7a4e0c30b138134664c784b2820f1da43b687930d5e1b4c2c4841704a61662081c103001a041a383c3310e0e04ea68bc4970966345625f8d13931e1da2688c0f515622b2a687c7430e0534364db870e9a1703d448a4d09942212c2683c66911e11e6607a87989a0b185454c4d03837e12cc55b81389a030d1c43688a3042a08d4185832d19ff244418e4cfd8d321bea67dc4b70c32162267cc4c117a204e267bc1c1027133161fb8cc4997b32f43334cf59336099a55dcabb077d33ce45f863311ad33c61ba8cef83760eea676c4e3061603d4675cad719d3275c18f49dd83962772673c3bb13fa306a672c2d705b219a2671c3e10b5e2a7c508858c804f03c4013813f0d7e26044c78321005a2a62669c21d0641009e012802719a533860ad835699bf2b0465087b699bb189407c8cdc94ef0c1453b49bd8ce626f265fccbf0acd33761bb891499b70c2c1bb832e99b314fc2654cd79302263c3304cd597ce165a637c21318dd1e6610a87990c361864669ca35064102060b4816b0326020435086a899a30fe439c874c8f3308543cc46b18b2e165411986b107f1333e2468426999b08d4548859b19971b4c3864b918ada15cc2a18b90991b173c646428b8516080a298c74d0a621a12664c111021a2662663c315062e19ea4e3c5f50a7e271c2b84cc58c5216b4662861b0c322a4465084be998b18a411a85990f4e1e9438887431522187425f4b498602122c5a4476b89c61dac3db4cc393e619322fbc5f70cd13306292822913d61edc473853f11e218b41bb86250cb932fe3608786997b17842ca4cbb85fe32e61b283cc996f2f5c2ea8cb593261f4c3234cb38c4614ac32c4cb193720c725f4c623045227ac25f8be90cb13046270850b0c921f443ca875f0f960f842d78a9f194e328c25885d30b9a1874307849b09521d4c608821709b532be60d89b914412f5e2ea8bd6995b169c2d082d9048d32ae25a8ca9956e04ea653c3e10b5e161430c84b081ab0d3c06a86cd869a0d3c2dc81550d9a1d4a652c0ef037e2a72651c4990a0a32443244ca18e861c3a64bc49709b2142c32287cb0fa21f54114875f0f1212cc64b80f51179327e44b836510b9281e26c8a06993b13941e883d3079e229c3ae8a9899371abc3b04c9989b22cf264bc50b092e188c2958ad7098204b42b24c9589c62b5a4d5c50b1355324e2f0860099231f443af84b098c7250463149cf92620ffc4af42fd85fa273a647c49b096931e66308c78991b15dc5eb4c8b8a4a2cd2644c18b03321592641c36f19060eea643c51110b10c6e18d849b0d55321616382bd04c5320e0c4834e99030af43a54c7f847e09921bec31306f90dfe189810f06fd31f62f6866698f71d342bc867e98f331dc4fa81b706f60eea63bc2e106f20ee263ac6eb0d5131ce3c9898f07d2085c5524c7185d227d2637c6a918db081c33d4c6b823a04f2634c31315211ec604a82ed8df20bb2216c5d9085a1ec2633c49909613196410892713e9318e408891713e9318617481c7077d317e0dc810f0279317603184168e9f1d3c28c4c5b83220d3a62cc46908da158262bc3d3079e12c262aca8f0fe9314e5f98c2513e931464a1891b102a27d2627c229098531361968b93065d312e0e386849893016410b82688c7b185431d863d08921d4a623c08f08cd31165fe826686ff0dfc1974c4381ce12d23d9c94d0036004400c87b29883149432e47c5927a1f1261fc705042a1d9a61ec4870add30ee1b4866898730e1c1c286a8986f22a43a64c35861e0c441098c3495d30da45744c358cfe2f8a619c05d038e04fa28dcc1d0966112428d4c3184c600941334c2f86e22e6a616cc130626230a615c5010ac920d6023804502790c663a9867909b61cbc18c883507d930a6234846d0acd309e22584b88eef1d14224c4b3089212d228dc6830eee146a612c3d3079e12d2611c1b706de0eea610c2e106da0ee260fc1b7033204e260ec49909d612ca60dc0f5136529ae535811c98331a1c354872f0cf6126c25984b508920fb260bc18d031e19720e9c6d703a53056237846d0cb1304e1e983d50d313046104857909521a62607c4b507d219ea605c8791815303607a8bf69817004400d80190e3d302607a821517f5301e24c8501096530161f389f4980727f418e47c580221f12600c3690bc219a23ccc5890f361e6438289b70642187454c4bff936e264c5d94bfd8456042419d4ba391f62e8a5fdc4e517652fe63b389df15392fde4d9837117d52fd64fe83b88ee700443b94b53841e2d4a5f9c047008a04ea5f8c6e504d12fbe27284d9125d2fb654c8029089a01fa518ca3113652fae4fe83ba979f2f3c2684be987ea17842d04be78da61c025f2c20f145d2f8e1bc837b0d092f862ba85ab0b0d2f6623f86790ea9285e077850d17b2285a5efc7930e7d2f763b08bdb932616225ecc6bf131e2a7a5d3c8af174d2f5e108858697ab042409d4bd39196006c00880190f552f4611486bc979f04941f884ca979b169c19c84d0979703ac07d898a979319644f384be978f0f842c44bc58a0214243a94bc388fa))) (q (q (ReplayFast.packedGroup 6 0x103c47247fb8cea0dcc1ba86890d0e1bd43fd85030a1e1d4c175898d8c5e174432347fb8d0e1bd4324864d0c5e18c44fa85d705d5103e41780f5114502c658c88df105e223445f88ef11c2263439087230e5226744c789a70f121fec47481cb0cea2394271850b143a1924528856901e604bc3058615065e02c4258837306ea103c034498d905e23bc47188e791d21fee3fd88e491c7072c33a83be8ff70eb4417888d117e238c3fd88a306162e7437d899d04522e5c4c688e6963320bc44688bf11de238c3fd8b191b3e236c6c38da711ce2394451830b173a261c3928a7d11e2263629f866b0cce133c4c681ad16e529f63388a7c9b0f23bc6cf88db163220bc44688bf11d2072c33a83bf0e4a1b046c388e70226137409e4d8791c22374477888d117e20bc58c8d9f11b623a425d88e5039619d41df87290f121c943608723134e138c2858d8718be15a46618649088e18b431786310d061df429c4d9f91be0d0c4364cc18a162bca58ccda711ce36a447488e5105e228c44688bf06162e744c387d10df6267446f886d11de0d0c46d8dab1982133c0848d9f03660ebc2b6832f09fe2c626d5cda911d2369c47388df10da0d0c46d88ef0ce20ed44788d9f0a7e299a6d4c8e5105e228c44688bf0616237c43689dd0686236a50ec9a7131e142c33a8a1d1929369e472882f111a22fc4518da589b2044c4f0c30b01ea27845ce4da386161894316811315822454384870b01da269c3ef8a690c922cd432d84eb089e16d43a74da18bc627d26cfc82f111a22fc451830b15da03d44724d998ef214da6bcc5030a1e1d12604c231045a2662475c2530275237e44688bf105e237c089862b1b3235e447688e5114623ac26c80f515961bec4ce822906622ae458d48df9af223b4417888d117e093c09588e711ca228c47580f515961c0c38089b71326302446f8d9d87fe289c65684cb002e366e0d781269b33223445f8d978616228a686c1130616351c68683309af335e42d588ea9af3228c44688bf061635e411a86290b1e20bc127812b11de1fec6cb88e7080a044c6c1833111d21c2426e898f1a8e23926cbc88d117e0c2c11a8629105e23ac472857501ea2b2c37d899d0f3a0cc42cc8d958212364e1fa84d09af335e446f4d918c52044c26f83f71b22130c30e86190662332c2cc4d918c521dc43b687110da60cc430d85989b1f06b43354d8d8e561dc26c5cb350a4a132a6c4c1cb1b0f138c28585649b0b331c3544d83891a107c212803500ee02fc0608a3b0ae2360627b8acc9af316b46bc4d7f8b9a08244c54d7d8cb627a41994d7b8c52044c1fb8b1a9af320bc47288a311d613946a84d77827635c607380f30cf535be28289f49ac70dd41b987110dd20994133821704120ba454d86a9198e0cc2427c53f099920be6b888db111a22fc41788f106ee23bc33886250c5a35bc4368d6311be239445188eb109e35d612887d70c9135ce11a83770ce21894316830b0f92094438487d70fc6260432386490cb62cd44e089cd089e178c275842c84a30c2c39587050e2209441dc4d018c4a169c2d0822b0bc22e843e4482f911a22fc6b188df105e18ac31488e711da2f2e1ff8a08905f23ac6b7886d111a22fc6b8882f114627045e586fb11da1e7411a85ab0aea340460085969ae30d144174d6f868e20ba6b1c82f1ac60d1c4364d6d8c6219226b5c6490c8e113c281874c84a30cb4128831c9ac720bc45183451ac535a63cf8d67931e12c26b2c629046a2a1c20585989ac7236c44688bf11de237447288eb0b5e0f8410a89c114b61bec380898713d6264c39287d10b1a16242e985cd0c1a15d44768bcb11e20ddc3388b350cb6192463b84eb0e9535862d7821507c2296c6084d5f87720efc6788373039a27d26aec2e9039a0efa6adc6d30ec1223644688a2997b149465e488d911a23926acc0ed037e2afe55f83249aaf0c9418e8d5581e222a26a9c6a90d0a19ec45480e5063d2bce07a8af30fae1f44382875f14192bce07a8a510c922e7430a8af29aa30f843cc488d91de0cfc19e834110da236c41780f511d608543b387030e0226dc4c98c0911be213c64c88e7111a19d433888e911e234f629f8a45066e133a446c767130e1f4438189b701ea23bc6a88d5305ba28ba427c8ef09fe142c28a88e9109e34f44464d538c9a19242e586150c12325424688e89aa323bc0d981cb11d228ec24684ff0ae2326432488e70c5a14fc4784cb5842a163452d8cb49a9f28d41924d4d86f20dec4fa4d4b864a2e1c18f4d49892e2b7e2858ade9a8f125c07a8ad693df27bc3244d4593d62c0a6a1c2ab0b8a0a3a64dcc9b0835346668c87849a83033c08c4d3f8f12102425847cd8f9a1582683ca6906ee26b2446c4ff091a28ec2b581a50a4a2234427851511c9223647187fb03d225f446d8d3f0c0e29dc5bb8a0f059621b444685a311da16ac6a0862d1a0d35062ba8cb70ce2341a69fc5e10be617d447688f10c5a19c431086590fba269c5344d3d8ff6172c2468a3b0c0218240ec87489a77134426581af01b6049a68dcd1b137934e622d83f29a471c3c38587430fbe348a4f8c9f10acd34de343869f00fd34be31a8d2e9a6b125c25f4d33882616543ce873c9a630f944544d2f8c6e27d2696c11309ba2b0430e84c09a5718642c54d2985822a12693c79d0b29) (ReplayFast.packedGroup 6 0x2fd224ac34706860cfc422890711ae03d418583771a35016e4b9889d043624dc4b68aa710c6149440f894d0b4612542e58547110a0d1c1a1833f04d6211448388d701ea016c3b3454787c216bc6a88b19108a1e6c1a087051382235a24ac6010c06032413582cb014a1254184854f0356116422a83c703010a9e49b896d09c20f8429282a70a8e23bc07a8845068e0d044d7888511ae18042d789c108f21c0c36a8412935f17742ed87b291df13845ff8e1b110a0d1c1a1833f05f62114483805b11ad151e4b68aa710c6138429285e10be217ac2f9897b14ca0fc43d988ef0362069404785dd06ae05ec4d780e305f62ffc44242a7926e25b4553886309c2149440f894d09ee13ec2a2854712f62ddc15385e10be6029404388ef0306060407181e5028e2ffc70d8907108a221402d833f11ad23be4a5881d12460d8c1b288ef120e0c3431c83710ce6197c3f1872b0e0a1c641dd8c830772386c18e80fb01d62662153c93712da2a9c43184e1054e37c40be818101c60d8c1b28bff1c3623bc4838885130e0dc41a38725137a2112552c15d0305104614285db0bd6172202dc30b039613841f0894b12461bec3818701133a1b0c4db878913262aac02d813f096a015402f860f082208141068273153608ac1b9832c882313841f084b50c322a942c584110b96159c30186730be225ea5ffc2151aa221141a088d715961c0c5ff8700954f03e455387650e0a386e4c8832511ae08546fac33f1109340e28680f9092e135457a4c2582ba13f228dcc250a3533460778d02938f11dc4e34cb387a2334255ec05100a61692204c50b0cde18b432487cb13d632cc26a8229092e188c29587d10ebe12c43ea8789081229041648a63032e11bc02385650ac202d42218abc86330f3c18c4c19984a306228dc46d0a3535962d68d649a1b13746864d85808a3612696c3cf1be92f0e2368bc28db716a436d4d078ce2341a604c049181133363158d2c8ff318a43fc49ab8cea26aa664c04719912e463148ccc8a6311b42984b5f88da2d7a5abcb5717212f263118bc8975b11b45d64cd188da33426a4c4d51a91369e1e78da698cb253c632480b86c2202a541c7eb150535ee26b8d7a9b1319d46c448e18bba23826a3c4e31a8d328e3188ca2937f16a44df42fd86ca0bf2590c04b1641028e04c80a2880b014c202440380a6100a70cc363030a05fc046815b0eb1385e1dc83bf06da073434242a192a200441504e15840209226c2c05d00b236125d7c30b01ea2ebc1984e1395823846388861e818704ac229805500ee32ac0618b2e9a0714546814e0f85a60eaa706c27d06a91b96372831c9ab715d424b83f709ae0f842cc8d5b0969382e34c87909c130a141ad4e0786d62452702c7d1144133de08984dd19ed380e1b583ba95d72bac3e44a7b8c660dac53d4e018d8a192a572c23515c937fe4dc864c9b230f9410e858895cb16b46c842a389be2b9409c42a192a2006c00c875882c3138c33a8cc0810b0214006803f00660a8414d82a306ae032c233817302c13346295852719a1100602984009937326c2584dfd8456169a5ddc5a9177537ee2d48575178d11f623e81cd0ad137e6285883a943716a42ba8a1a9bef36b46b54df587be0f944c54df38c5a19bc32c4df18c06181c22b80c70929374e3048dd30c0d37be4d085949bdb0e7c3344d1d8bc234726f0c21b06451b6e28586db137d2c7e4c789a7163d1b6e362864c8d4f171c1ae423b89c60c3407a850b1bc107de2ba86210f3a18b44fa86850b9a178c35386db0b3a07dc11d4deb8c420de42f2865a9bd30fcc6f3c45d0c1134660e2850d1a31379607785151585378e22e83f29bc32e341914ddf8b96377624886089bb702c4319864a9bb30e5c6ebc5f50cd1346668c85649bab2fa43e5447588ee11d43334dd38b8617ea6e7cdcf1ba2255426e89529ba3138c26c895e9b9f20ec41f84d5107926660e683af069a07cc15b89988d9719cc520463b8d5a1b2c4fa81550c760d3a6e6c1cb1b69016e078805b027d372e29e866a94f70c4c5488a7b0c91372628586489b8f00d41f94b8d8e06261c4db87d117192fae5f583249b8b145464c4dc3939e20fc4aa887f1b8325a46a8c4e50b5e35426dfc00d002e089a6dec0f901da20ea6ddc62d15e1215e4c089a7063a185c325477390ae1dca6dcc4ff15e936de186863316fb2df418e4db580c6139c09f420385a60b5c10143d98032006c1ec8cd90f1536ce445820f10d523ae47583309b632b443224daf842a0c4407283209b5b18bc2e686469b5712d430c858498f715dc63d4d6d8a0e35b26d4c21b0baa0c7430b86469b4f19dc39783ea8bf317e41cb86689b3f0dcc3424d97857a0ae42cb40e981d20c7a6c3c31d0c3616225b9c20d0cfd2c6610a858c91bf079446f4a1d8bd62e22473c5eb0b45238617d8a9691bf075c05248dd891a181a446cb45105e29c2436c53f0ccd20be2f88667036219a20acc15909f91fe654882350c36165a097c6130c9502c646f886d105e223445f88ef163202c4312834311b6228c3388377061604bc68588e4825f04bc0988beb063d103e17d8602816323c40588d9f11b502c6473888d117e365c47088dd0ff223bc44688bf11be02c458c80af081e28743fd87d70e0a0c7c4514a1d91de19d441781cb07761c8c50e88e4881f)) (q (ReplayFast.packedGroup 6 0x2ed43c74cbf842a0da4095893d127620244e0832514da23346de88e5150a21640c38b6906c60d5c1cd8ce106aa057414087c70f1e177454b8bb589160212556c62d1b5a29a432485d30a0627d2538c981134e0c9418e8d551bed1b5e10982070cfd074636b81d094cb0da43354a018aea189411a85ab0b321e9c3d087110fbe253652e8a908a8f08d431480631ac6151a19cc00d024d04966a8895a824308542ba830b0c5208d419887090e1a1e4c34886d31aca162202dc05b117625cc4ad8121024a0cfc1a08339110a21146a889371402354449b80f5042a25dc2a7c1a70e020c920d3c5ab0aea0854348899317c216242e583db0c12109c16e8aac824b04844ad89731176016c46b8125068a0d0c422888501ea354456589370e02264c2a781af034e132a2a7c885103e25340938a73002e18242e58be112ee12561ff8cac824b235c090895b12e622ec02d8109120e0494442821513821bec380899d0d22264c553897b092a0b745448977141217c42648666892b182430385cb0be22f844bb4125920e235c0848347108a03d470d86fb0e0626743618aa7155625ec4b68a4510da0da42f88d0b0c5225da090c95b12e622ec02d8109103e2534090834706860cfc422890711ae03d470d86fb0e0626743618aa7155625ec4b6853f14e23362090c95b12e622ec02d8109110a04841a0833d108a241c07a8d51126e386c246870312da1b0c5554121910a25cc45d8125113a086c02d8109103e253446b8121092a0d1448382e313821bec380899d0d222a244bb8aa712f628242648a70892b235c442895b12e6211409380f51aa2003449b849100ee114c0d3c3f507fe23bc4bb412192b625cc45d805b035a06bc090866b099621144bd80f51aa2125449b412580b6207c4a681a705f60bfc5bb812502420d220d3c95b12e622ec02d8109103e253453284cb14e225ec2a781a7035a049409088d7108a189407a8495126e35444428343120e337470388630162296e1b18356892b0fd424683ff12da25dc4778495110923be2d588ee8a9f0fd45da897b0212207c4a68a5b014a221410a8cbf091a0ffc4b689770a9e16ac42280f511de235c19e890715561afc4c08324997f24dc20183e10b5e35442f988450c060d141a085cb120e235c58c862506ee1f3c388879a976b25ec23c81090922124c52d893712da22141f085af1aa213844228413068a0d0439e890711ae2674553c62519b529c63358667035a17c42fa8a710805299645d805b099229942a28d05135e122c30185ed0f6529960d7895b12e6207c4a68a5b110a2ed405280bd0922124c063893712da29941f88d51154e13dc4228863028205f25dac97312b606bc52d8885042a25ec292810901362ed442283450682241c46b830b0c4a0ddc67f87ce97ff260418e4bb5910a11e44ad8973021204ac6a880f5126e12344b68bb5120e0cf4093800d00ee114a5dac4e303962aac3398cbe94b725ec084834706860cfc422890711ae0ddc3128d0a81530d5c707835a80b7016c4b9895b1176133c2688a2707ea25dc2a7884514b616ac4428bff08f21234248848312da02a444e82fb176a341640f894d0a96151405289af0ac717d430140a98686241c0e584e3067e235c18580f50a4a207c4a5881d129a248c10d8321092a2774381870112f61b0c4db87890de6152c2a28aab180e158c53b80a50f66043c28482b50bea16cc30189f50b960b9c054829897ff016c513897712e6296c2d5888512b622ec267881f129a341453b85410a962ffa682c05b12b625cc45d84d107ea289c4bb854f108a03d452d85ab110a0cfc46b830b099e341444e821b0642261c392870113261c0c36186fb0f3a0d0c48386290aea252c49186090c0e172c2e185df0bc2162c230845d0b3a0fa42138237047201544ee896d0a7e28ec4bd81b306ee04dc1db82e71535341617d8609135e14ec2a28bff92da2ed624a897a94b7016c45d895b12e613441fa8a2712ee153c42280f50aea296c102821b042a227444282fb067e235c3148bb50f4e2fd63828990976b0fd42cc859504561784139841d0c0d296e02d88bb12b625cc26883f5144e25dc2a7884501ea15d452d8343067e241c46b862906160c8437d87030e02261c3ce86c313261c942cc85950b0e17842e586010c06123416e896d1556072c19483b694b7016c45d895b12e613441fa8a2712ee153c42280f50aea133c40f894d110a23bc46b833d120e1d9c381870114b61b0c4c986210b1225ec1ed854b0a7e25b427181cb027e01542138491014a2c94672833a94b715d437d87010f3a264c2cc859517c208ac2f085cb0676180430182cd036212445bb830891df15d4314823515962f9c2cc454f8aea0d1c1a0888511ae08542d58629061608d42cc87a70e0a0c7202dc05b09a1151e11a862900c61c443748a9106662a1c1338315042e0ba41708a9a80b724dc1fa840312e6133c292805b0a7e15044bd895b07c222ec40f894d0a8e22141a38343067e2c34422890711ae029427280f519ae18941bb89831c361f742f087030cc626dc682454787c208542d78d5114b621141a28341120e235c18589c10c4a0ddc37d899d13d60cb433182a784562ed202dc95b117625cc49b896d054e227402d85f112f612544428d51108a0d141a0890711ae0b8c33989c106ee) (ReplayFast.packedGroup 6 0x25c46b989028fd303b40df8a2e8e2f0ee44fe89c08dfb018457045c587022b62156c981134e294418f40f781ee22a2143c36302ba290a11dc0f5096508960798c7283c3039c5d4417987260d5203dc38f06b100de45088cb006e07943fb807b142622fc51b88d90c72237c16d81e911a2078441681d714e6180c2e588d70cde191c3eb87051836233203dc03703d2234446587f711be235c0bc803703c207a403d8225040a22fc45088d711a220b411d88cc844b00dc03d88bf03d2234446587f711be2284186822511160d0c4358db311ae33cc18e8701130e264c3e888d30baa2f8432388d50cde17e446c422580f622fc450830d19e6235c01b81e911a2232c3fb81d714e6237c1a1886b11a6085418e89870fa208942e584590c95089615682d50c0505de2858cae80f700dc3fb88cb00f60794519414f8c0e115c301407b806e1fdc46588df03ae29cc03d81e911a2053c46b8dd911b219bc1a1860311b218b42f9880a829f00dc0b7815b02ba05b43fb88cb11be075c539807b03d223440f081b30b8a2f4c22e88d7068622846d98225029e01043d5828706a9053e41680550dfa233203dc27d06b205740b7814f056100de01b8cbb00f600dc17f81770fee232c5098087030225fc0ae814f8bba176c5e9407b82ee00dc17f88bf19e62284186807b02fe053c1e68369069e1c5c4c3831d068621ac10a88d280f7232c01b817711ae22fc67988a1061a038c4d9807b010e1fdc17f83cd146e23644c387d106860d14435882d0fd2234451d8e0e8fd319bc3f484598a16233203dc6fb0e2606040a7834f06d232ea01bc1770fee232c4458037060e01ec0bf814f08b223645a383cd117e0da455688d697f7086c6db4aad868621ac450820f1b6d202e46a8aad11a5116646b803702ee01ec0c280bd0ae6222c4688343068a22844168db308b21f5c3828767119911663378a2511a5024610c88a880f7228403d88d911ae222c071817711a6086c19289870fa2289433788d106860d1451d886b105a231c6a888cc80f7038c01b830702ee1fdc4658b47079a22fc6798369061a26cc37d8713069e053c0c08089017a18242ef85c30c0d00de450880b117e232c3fb8bfb146e236431c83c306d201ec0718177061a26cc37d8713069e053c0c080370122119422c860897f72fec1e64df7868a04125fdc30310d6222c03d880b117e038c0bb8345114220b46d9832511a61c0c38089b7132623345fd88c71476234446b8c978a162c225aac5d511ad202e03d888b11ae234c46587f701c622842ea8a1304360c9438086f3079a0b7417b829504ea202a03dc17702fe053c3fb88cb00f629cc1e68369142622fc46b8343114236cc6db407b82ee06140bf807b02ae06a445f888b079a0b74181886b11ae22846d9830d139a1c0437982990baa234a0bbc17711410b2632e82c90cb11a5e0e4805d02790b4e04a87b885130e3c144835482ef325c46b84ff0fee232c46682d3068a20b407a8df711a2138c0bb888b15e619bc46c8b4716a905de1698df711a2235c64b88cd09fe05dc1a2882d05fe32ec70d88bf195e1a5c33788d89c371fdc4658a13010e05ec4bf84f908c22f4a34bc369192e05dc1a2882d01ea1fdc4658b47146e22fc6798087061a26cc0bd86fb029e1a5a169c8d7086a10f429088cd068621ac27f8345105a03d470d848d11a62b3410a82ff0ece0b4c4454e1b868a20b41a1886b1c1f23344638d5111a536c61a28d828fd31fdc4658a210e361fa445f4d65931e269c6d84c9791ae23340f0882d03d2234427187f71196237c0bc84ff15e505e63378dd911b105de46b817702f2359446587f7168e325c45f4b5596aa22fa169c7030e0226dc4c98c9905a6233a6fbc51d0a3e2f4a6b2c8d9114205e444580e31aca235a6f8c98f158d359627f862d11a6175410d864b1ac71f5c3828324992f228444580e309fe2d564698b098baa086c0ff47e9968e2362169c8d30baa35445f088c7143a23520ffc633161105e60bc80e309fe0bfc3f488bf03fe172c46b8cf305a60aac10288a116132c244dc864a85a7235c2e5817704ea228427f830d0c961f2c65d871306d20d320ffc2d305fe05e415882b303fe2d523f4c2d305fe05dc0bc87f711962d1c3f482b105660a045aac343044d1fa646c85cb08c2176c46b8bd30c5a1fa427b851d0502233446887ab0cde03fc06d882d192e133c46742d385fe05dc0bc87f71196003c080803b0062228441688cd05660aac2ed88d319760b4c1a1828f10d6284c6a88b55118d355613e82aa9a8b05741ab45c58b8a0d52682c6ad0d72047266dc97506ee234a556c57510d6222c2d58cb6927b26f46a2872082d319d4487893b101208540b48a71127a1c8c1bc837b18c21a1455687d70da31c146ab4169842a19d412781cb0256243c49d88090c2e18cc3178631063a239438189870da21c943e888e318c20b7417082e3112605a44fa8cbf8ba62ed6287864c82d30da40c3819302d221641b18b6706aa0d5c0ae87c5176a177454b4bb5850236fc5da878e82d314446de8168976b09f44fc8285176a1f1249ec2150cea0da4487893d12762024538872311c6318416e82e105c6224c65f89870fa236b432386490b96174c288850310b227d40c3836f06ea2394466836316d20d5c1cd8ce106aa057448e82810f8e)))) (q (q (q (ReplayFast.packedGroup 6 0x1545734e5b92a618ac4664125824a25ca508c9bf14223632725c88712ea35444ae4c5193ae3632538c60f0c2225546288a709c7339447258e3894e325546c6896882d321ec49d890f1012255c0b48215077629c43914e598c5224d272bc54509a539564b5862911a1394e38289cc9ca3256431389529c9f25dc31488d69c9b233431489589b1b13946c64e4b9c86354471a4e498c5221aa719c9710c52234a718ce311c65391e47f862712093916480833d11a1390e49a8627125d3906463862b125d38fe469862b12c138f671d88750b52220a71dc5af0b5624d271cc8830c4e21f271bc96b0c4e257a71ac9610c4e25c24f8c1cb13e20eea718c6291c6138ce46a862b12c5366e6cd89649c63189c4674d9b8c4e25da5a9cb2b16a6219a578cd9b099510be305867515e10cce2178332840710bc10148cb885e232a0d4c42f03510f6621783d8911b10bc44648df885e237a53bc42f14ed00462178010803310bc00c4797885e1e5a178c42f05e11f0621787c0803710bc00d4a0f885e283a592c42f1649291e2178a46946f10bc51b4b47885e2d1a5bbc42f16ed29ce2178a7293a710bc4e9439b885e0e6a509c42f1425029621780a492fb10bc4be4e2f832e2a124cbc997063938b646086291209389e0d881ad099d2dae04782ab16d600ec0c243ef80de0fbc24284269b8313947134c799b5a2b7e10687c2949f03d455540c3885e030c31186250c42182c3088c790fee2354467886b119a2b7c1a188c111ae19c458a8b9d109a261c3e8871b09fe2c344be85730ada124c5274adf8c4a31e446680f50c1e182c46884e315be235a01bc8c1006e213263cc0c30c4231e419f888298f30cfc6e0812b0c46030c63c860f0c2221ec714887509ca2204713cc511b19370619f8dc09c1f138c27289309b83030c307860b10f621fc44280f509c62b7e3378ade98f30cfc43e4c298c221bfe37f831c9733147461240c39732188c31080c3120a23fc61488fc98a3275c5ce4c29920e240c07a824f0256183c30882151aa20c8447b87031c5226dc64a89008187189431080c3067a2352061c6250c46183c19e80c298070854307861101ea3544190893712621c0c4db8c94979f24bc4a98d5112c1030e127812b119e233407a8e0f07fe38a45138cad11a2042400784e301852e665e78c03173237044aa4b998c4630a45cc8960985338b45e780631c4e19c430882151aa216bc18e8241127620244878c29130e172c2e685d305ba1c9463c86030c1213a42f584870f892e662178bcf00c6389c338812b0c222a344ab831f09ca1c0c4c38af315ce1b0c39284ff0a2614140d981c7036e04ec63b8c510ada15cc08485b30a76121c00d801100322e62716cbcf0c422564715cd5112e12f3e71386710c4218445e78947123e20644ac8b9d130e1c943e8871b0a2614144b88dad18f12f3e3118bcf12c2300c5e78969049e04ac7148932979f389c3388c030c4618943278611042a0c744c387250fa20cac6d685d31c56257c4088917128223444e78c7909d22f3a715c6710e36188c7158913101a24fc63c850512a538ae338871b049e04ac714892b100624b4485850518f138a61ff8d829c4f188c712c05b12c936d655a85889853184437282689807300c271895b1806138c0958c29130e1c944de8c6b82d2255a614c611063a0c7c10a8a8c9807072c339812b0c22300c10a8c29077e1c8c4c08a8d063d30a660182150256097454681cb0c222b9a601c1cb0ce630a43088c03077d30a661481cb0ce6184418e8703130e1e2439289bd0caa11162b284450acd30a617482e1039619cc31186250c220c7438189870d861e243928835185226f41bd865517c61a1c2b386b70eaa11fc6da806301ca31aa710c371077536361f08a989a4714ac691442187b610825efc1131a152e1e1fb84be964702340c14a23888a27d207bc0f7064911de36b88a901d60c7a238c201048d10be217847108ee18024d7cbdf082d254601a807692932e1c3b3469b841e0c92033c0670d361a124a2c2e3151121e61bd85348b8b0b8c4714475839a1a22239c235050110e618985c4885f10bc4a244379b1a12fa217c439085e177c43c8473086e11dc4d784750b42252223ac5cb08e923ee10a8264915f15d41fb8a23137d11d6457847508e211dc5f087950fa20cac47d82ff0c0d11d623a895090f321e471082fb1645388e17389f495b30c2c1bb8ad89c4310e421785de9c3f1bc414a4e1d85c6083c14a4e1b89fe15aa6dbc21517c226545364a57842a295c5f049a9877226a45124db3832e04e2546c95701ea21021cec9fd13210cce5bb85dd05610cae3388a68850f25c410a88b885030ccc308832a84831c044c389930fa22a32101c363002a0a041ce8b7705020d8c12082870406232a679cd51118d32be3ee865a98e703d428584e30c8a1f5c3e887050ebe2b1a4efc9df02712b8631188b2955b186c306832c948712d44eb8aca948326744f58aa706b72c4432e422189fe0612101c36304062dd20d4c28106c60d541ad81a9040600541438b77044128ce3168a4087572304154c30b1581088611088ca84070a0400a828706c6023c043801b1426291c1ad81a907360eac10182db05521722110c281002a0d8c1108a4906b6080c0d480a491970ac42ee87c0901722dc4a1891b11a6) (ReplayFast.packedGroup 6 0x209c19e826b1082367441d883707c216bc52c426b818609ac538842e84d7030c135461192f6188c4b2426b868a0cf472841238a8a199a028c12301860144135834708b320b4314884284d70144061826b068e20c2135c051024611641a387490c22030c4208837108a20ec13585f9107d1f6e00c87ac8e932f2c308c0c3068e10be416862b107901460918a7500a21d242178e331c7a085452c83e11c9910be72c88c680a329d4028886f11ee240c2d782151cc223f2028ca7508b2048c028842f110a21d42f8888110da21ec135887e885f014421785f110da25544b4893107c216bc10a8a58885f0144217867500b510be028861100b610bc16e82e905c21f6c3eb872b0e0a0c7410a88d31286205448d8cf10d5231b44ab47db8c16191c2e58b58885f184421789f3130e0c745a987db0be2168c334882f19ca091c0d483a893e71c941dc8369145110be0e289f3085d2dbe008801900361dba3ddc7bb18490f6600883d894eb1164091834900a218445b78e2d0e9238cc10a831d130e1f447278e4d1b3e395429f848d14ea133a6cfc60b0cea37225b7c45902462f2c02840c987fe32b4268800f028a114a028c051160e38c2028ce311cce01447188ce5105e091c44680a5001e030406484271bc6090a57dc6d71b3d272e18081df13951d8e30080c90c05048e19f812284d7182c33a850b0ec62bea091c45916de394c135853f0246133a135c5f901861844413884310822d8c18e870119b209ac2014e538186394c1a08e649cd313fc2b94e67880228225b7c0c31bf20d04061860b0c2220fc4228b630cea0c744c3883b0a162dba732c83d0c4e210a636c611063e0c7401580eb18d939861f08a598c1a184452c4e539cc611624ccc1bb133130a603980a497b70fb41fd872d0e5d11665ed845901860d1c7284afb8c1e0f8427084b088b3030c7288af915f6394c22c8c29110e23644ba895d042a27043808993178e24e41ff848d144e05142124c299ca611640618e510c161844312886b11ae19c446988cd042a2c54614831d109a13fc38081e31476264c5e388c695f72bec310862511a9394e48486251181116622c888712de23644bd8975138219d44dc860b0c92142c4ae44598c4a21ac468867311ae234c22c821518512be657c86250c46233a728c8470c4a20b25edc33f17b537e61a0883095d30ee45748260978f18342d78bc697b737e4061860d0c220d0441388471ca2188c41e8e29106e21045b185af063a20ec38083e117b537e60618341107e211c41888450ce62d8c6fc8c289ca3211c31088429c97394c3eb4e498baa1a32723c1b71aa5390e52a80a49c83004c0058015103e05843d44e39932a162a71bc15d1b8138d61cf833a9b87004400c801b0f15370600c80110036007269ec4790c09300e23f856094e317c450c49c78032006c008877e8f830c1c2488acc8bf317c443643c584820c72121c5f10c0105a6084813c818705a41a180c3048617e42018d3d19b20f123a4ce49110517e60b480c3078a17e46438a450a7e28dc333848f138d17e60b48243080a36c21e2c16904860f1419e8e54878b1f040b482430c1e18441e280f509c633aa1e2c33d1c99030e0b48243018625e4314833d11b105a612183c50806183c3088a7102d233647218e511b8238d20b4cc03078a05a412185f9067e38b22fcc2430bf2058419f8e4c878b05a4121860b0c220f146438a7118060cfc7268e2d02c22e744c387d11caa12344368a450a7e15ac2b884ff03461d24577864a980705a4121833f1c9d29c60b48243018625e4314833f11b10f160b48243067e38c20b4c243078a29c42018d3d19b229c43e0816910de23f4601890282d3182c0b485f89a7b090c71c4a7194e20f143e082430256183c1a483271a7a321c5a884911b8621bc47e8903120a39140d380f50ec232526e1c7c10486182c308816912aa25a443f896b173a366e0d38700990f013c02984d096a32c9433586690a962af62fa80a482d3058433a81cb02d129c63e08243025610147238e511b06058471b47c18486016c6cd43c58486030c308897b12f2221c4ba895d12122c5c0b08b9d12de1c04135c48d034d090e135834304d6090c095860f067e0f140d785f100b620bc4368abd0cce19a453b852506d2181c23c85f90f82058433a892d09ce27c23e0c8fd19da23022fcca71126106be1ff8a270b4e132c0d7812704da003422943c584d6090c061860f0c2225ec4ba895d121205845ce896f0e0626dc6c6893907fe12342d3826d084909ae12184bb018604ac305861104d60cf46ce8b170bf238fc50485f1105e014c2d1886d0cce19a453980a508e2091c6e1854507820f141c986070c06053c00b800f02c602f42e58b51020a05fc3e08b53063a261c3e8864b0a16321a71fc885024a24da58bce4b127109ae12180c302560d24731812b12f62574725890902c224e4714896e84872c5c061860f0c220cfc71f8af90486396c5ce8703136e363472085f1160e2af4135888c962f2c5c73285f91cc1399658b812b0692398e2f88e5e96af25f45ab4e61941220bc029840114e6223272fc5a3066a19a272ec66b02ba055c2a64b178186183c308897b12ce221c4ba895d1c9618ac26c821501ea24e446c8321067a1c0c48489b702c22c5c54c896f09fe0f6c51d8ccf0366)) (q (ReplayFast.packedGroup 6 0x1494256897712e6095c49b855d87fe132a12bc52b0a5a11b41bb867309c20f842d785010e461c2439f87850fba2a9c3e4823104ad12b61bb865312e510de1bb86730d65032638c83770ce610dc06488bb0a162cd43ee87e1131e1d0c3c488b309aa125c2ae847b8ac212c47168479166d032638c843706ee19cc1a0812b08f622ec2858b350fc61f743888a8f114e22e445b80fd019222aa07ec4e10b5e03f223dc3770ce622ec45b8b3514021f8c1fa871116fe11ca21bc673167e248c40e894b08f6259426a8497095a25cc2ae84070ace10dc3848981138110de18583770ce62a9c3e48115022e08b421b456781f60fa452144379cfa19ec17481cd0e6e0ef41fd84368abb135420087f8895b13541bb8673198a2d3c4a6870b0e421d6c3c187df0acd11ee3398b3f06ee0c2c340889d129620744918e61016206a41a084bb12e612b44bb847b092a24da23dc4ad06ee19cc27083e10b5e39fc28083f50e461c2439f87850fba2a9c3e482310aba11ea256c21506ee19cc5a785ab095a1c24280865e967f0ddc12887e31669140627085008ca708541858235169e16ac2ba87090e1a26043c986d31596194c25486aa84af095c23d4a7582b6382400c4719868223344268e810a4a0d0429588cf167e14b445088d70a1618b446488c30fea19cc32487d70e561c6463b80b114ea222c0d487ab003e357423bc6730c5a142c32487d70e5631dc382868508ee2b6a740c3411142235c285862d1192230c3fa86730c921f2c3eb89eb0e560b2446982151aba2b6a73bc49b15e9398633986390cba1c643f14b8f846a2e3a6bac2350871322664481ce8df3025437c82ea964703e41cec39d07751d262ba85ab046a12ec5488473062e042408d84cd0d6a0fd4663859913421ae610b8e6084af15642aa83bd05d2095c3a444ad8b562d3c2ba870913021e4c56584ad0b11197e1bb82350b562d3c2ba87090e1a1c3c4ce870b131e1e4c36987890e421f7c5f085890b32165c2b385b507ce32ca2f2c1011645047e07f811e8acf197432f86150c6a18dc2f2856703761ae2650c23514352e7e07c899088eb06ec23a4b5d935a1c6a547c04700920a023fcc3770ce61fe44558c5b11751fe629583770ce60c2c20487f91246252c49b8ca112ee39fc73b47f9808e348c54741cf8aca073c2b0411f823e0382359c62d0a1635d22aec4170826095c2af83bc88f711f46448b21082e104c12b847b077a34bc2ae865c8d032e7c5cd40fd87c2263c5ae8a9f0962082410b849b0d021acc07e46b9839a1a246978bc50ac2110c25846ad8f3a26741bb82351522253423987f9062a0c5c0cc85e502361ad435c86ad0cf532861fb8b4f194238b262dc52b0a16316c5194e7f8b5e140438487dd0f92169432f4e7d865a0cbc08a8c088b4b178411585a49cc30fa42c4494d933a27ac4a64c3186ee0dc445f46ad8d5a0ba46184d799af21aa2585c6331cc109161228b0a98df30846374bd9934e2882505ca6d0df6261c389872517b102ae316867105c628942ea8a0b13521f5c1bd83790e560efc05581d09cc30c3473049978c2e184c4cb4e7b87761c8439189eb1302297418e4e798922109273bc9730812258273ac6731b761f5c074c72b0e0a03a238cc6730e3139ce1078a2d17351c661b887189ce31c14395893b1012243c07441d5814e0e6a07bc15703a903a60da80f7062203a20dacc77036a0eec72683be9cdf14441564e6d8aea16ac5eb4e5380160e6a53ac62d0ce6142c32487d70e56083c72981cd15b51c66186872b0e0a1c6453a83ba9cd7156c1dd4c2b8a4e30aa733c3bb077202cc16f81d09ccb040407f801c9883185462084d28ca7184c32985969a1315d41f08d090b1132be2bd85e30d5632ba570c51515c1398667e8a6c9a9322c445b810787c2041a681c0f91a06185c6a44a0d9302263c5064e5985c60ee4390872313d6260452e89cc9c2b0b4470a41cf816a073a710c3b907760ba40e841d583aa05ea5ecc639061a38846108c8303a20dc405983b88403080472a44c5808e012c2624567877a11142b382e917b130a60268c289697004c0ad8b4b0149080619d820106a9395619d835505a20922729c2e3077d394628680f9167931d663a82789c9f088c3c74e4d85d22f8a0dac1b503861a1207bc6d701ed38ce1bd8cee9c5b14ac69a4bc188d62f026e4c04700962c6c40640f781ee0c726cfc68517c60b841de4a7594da26cc1dc821314e914061f08793131e08542c48b5d176615dc2bc850096bb0f843c9898f16ba2a7a6cec1bb0ac9353e362858c990b08541f08d4e93371d2c63b899b190934fe164874b0cb131b63f187dd0e0a1e4c6c34c5b892e1f743f0898f0e8634fa514c497145130be39583b8984b083c2d78cb70baa186c1e24be585c62f92570c0f90c5a2c5430e8ac294e3083c5384adb8c5a19cc28586490fae1c143e589eb063a0c94069830f01f619ec33f86a917c614b45814a7581d62662538ca6d13fa30ba06acc5b01a919560e586750c16138c28589ab0caa27ba0d2c1ab034a05ea52cc05115c222f2070c15b01c1019620b8a6100c909ae135866a945303e468c47db8022006c3ed49f3842a255a3a4cb21083111662488b44885f152c336426b8a960292061cadb0c8d01460288345018609ac19e845884d70d14061834316c6) (ReplayFast.packedGroup 6 0x97412f86fb0e06261c36189b70f121c9452780050f32159c1f384a5178a34bc429400589c63064002811d0a56281c22283ec83ab05845d8816106ee235c33981cb181a02c40ea816106ee235c1bc837b06d219cc0e58c0d016206a44a5881d1246138c07a8be30d6e1d4423b832113fa16c223bc81d124611dc4b945b18d12093c27180f506421bec381870104521b0c3c48691149e3734084833b0456098c2d885ab0ace2f042848bc51c5a34bc2bb865f023916c608485b10b1e395235dc059027d197e24d869888ef03d430e88a900b20fa409f8ab7153102de064883f108a02dc1bb837b06f220b419f86730a161c6c3eb872b0fca20cc41c88271aba11da05bc6730a161c6c3ea87890fa21d7c3eb872b0f9627ac31687e5106620e459a865b0a5a29ac127865f077210dc05b82bd15b61aa434386f50d760baa535c6730a161c6c3e589eb166a14b43ea87890fae1cac3f288331072209c63b865f016e11da520c981055a0c7c2828c3688ef2b6c1098476945b0b8c1078a2d076d28a624c849b02a902465ce80910ecd156635b85590a1a2902365c1cb09c603d433983bb1a361c8439187250c2e1874185830f062227ac4c0898f0d821b2c32e8a990ece0f4c5148aab0a5a00b45354adf87ce12e2533c7530d72136a521c9811be1290608e81cd8622073251ac6150c6a146a519cc1f0a690f4e1e983cf121e2a64419456789c603d40e586730ace15946cf852b0d6e28cc3b281e1158e047438186c3149d28ce38286951b5e04745274a29808e202452787e48193032445e80c912f625744b7850b121219d41a088d9129e249c410830b14521c8c4c089a7055a2b3c324864d01f603ac317863112ea1fe44e08ade945303244ae896f06822364484897b129e249c4108a350fae1c14567899101d628a45194a3592de2364484867519e2142c4a7892710421924326862f0c6225d42e98d5f0fc228ce1a388868fc30ba43f04a298cea33c46ae8afb04a11fe64e485d51bfd1f861708c648f6303ac674855a8f5f285456742a786ee26744f58ad9054e196a38ccacf139215741958dad0ab6328c56f45938ce218b41858b1506ee32bc2c986fb0e421f2c56789910e320cac38d802b01d6141428987c3147e07c430f871115b1164e1858377133a27ac34c8ad90b26196a3a4c6fb0f962644255871a8e330ddc1dd8e670316305c4f48aa68b4b169432d46fd939226e451246bb8432082c33d465f8ce6197a0b8c17106b91ace32987d08cbf1f2c3eb89eb0e5639ac59a40c9868e0322329c7950ebe34ac25845d98bc20b7430344cd899a254a11ec1f10479164607d83e9146a15722b3c52d1b390ef607d83e90aba275c25c41cd81d639da05bc1cd077a02dc2b4455d81f6334a2adc0eb191d1566339852b09aa28a2177c2ef1aa903260648341116a25544b6862d120219c443f88d106ee245c4a082511ae60c2c3eb87e30d020cac38d865b0b6a113c28286790f5e176464087168953144c64044958dd21ab223ec99d13d60d6c3e7447b850a00420e7c3771481046e4ce89eb065e2c4459a40c98192046c33789068237032445280c911fa241c285862d0682230408d8385070e1ff447c812b06162c5423d88ff0a56135424b81cf0f0608a44f586991c5a37cc2c88be9120911ee064834111820c2c47e89070c5a2c54428811b0702236c437850b08fa06a41488385070e1ff447988f90256047c3d4801f1206085423d8905092a23dc27085af07c2140425486e10e7e14942ac84cb07ea104c37e8bc3181217340758ce28ab3098c13280610f6112a627085010f0a073a23dc30b046a16ac23d87090f3e0cc46ca8bbc88f716ac2ba8215061626043c9847b0d5511f6483888f1c96192223dc4a91595046e06488fd120e19bc285811b11fe14ac26a84971466316c3ee87e111ee263c3a1878908f5046e06488fd06822294483850b0c5a19bc43788c10ffa23cc47c812b0616046c292852708fa240c10a84ad13021e4c4d38acb0c8a03ac07d85d318f61aac25484cb0b5e0ffc47b44ad8e12299c3e7447d920a194c481411b8cde18b41858b150a161ff447c8b350fc61f8438887890f9e2d3c3e48109120a08c451388f709c23222064c341019221ec095888510d2142c316886b06ee19cc32487cb0fae1f444ce89eb0e561c143af8aa715b22cd432d83bb1c662b3c16381cd0ab607c43f588770d0a1adc21b8a83023603ec59e443781d62ea212bc75b096103f630a84d10cba04243f187110f9d032606480fd04ae2024487893b12b639d4458425786ee0714339850d16462d7445d40fd81920d0446488c30fea235c73a88a08193032438c884b10b210dc43140c98e320ddc33980c912b618b407e8b350cb622c4293895b1276243c1bb86731ae609443eb832b0e3616d428785590e8a2bac3da82310bcd03f61bb86730fc6094445840c98e32032429582571166095c25688bb0a4a04ac3f888a7117222dc07e855d115503f6285862d06ee19cc27080fd0e121e1423e85670c8a1f443af8795194d159e295852d0a4e11b42e685d3175a1d4c11886bb065a0a0418b811a895b14b429283770ce604ac45d862d0a161fc445384ad080e22dc2d587490e121c344d386d30c8a2ef42e685d3196512b62c785250806132a12bc52b086e259421b881d1246))) (q (q (ReplayFast.packedGroup 6 0x178c4558671116e22e43a8888904be212c45687f1114e05ac0fc88b30d961ae405846cb8ce213941f08ca30b561b2c03186710e421cf43e58c61184631dc20d871b1b5a288a365c67113d6362a35cca7f0cae0cdc268435386a605ea0fcc8b707c2018c27285ab0aea22b4453862d0ce2125c1fb8d49082e2c6c39e87470e7e1e744f586990e56089450d8deb03f2318466445e3880619c40b5836906e202c445c87f1115a22dc45584e500c61d4444485e3116629fc32b80291095195e3f98b6706c62e9c243851f011e15ac2b9854112fa09f4199402989ca19c401445e3916e0f842d5857507ee352420b86bb0e7a195c69341b5820e130a0c7ca41031e178c45088b7036a05ac24688ad0fe220ac3388553092a212c4de81e30e3612f627f8a3a892b18b4338851513aa11fc3eb82dd185d06d645687f10fe620ac338816b0aa606d442589bd03c629a438d85cb09fe15cc2b684930a4a2cd43f1872b077231dc16e8e210c06061c42941b591560f842d788ad0fe2229c316867113aa1b2c3e587d70fa222cc08d872b0f2a186c18a8317036a1ae433f418f948219c40b585e31172229c3f888ad114222dc2d584bd07720eec0c782dd036622ac51d848d09fe11fa0c7c6710b5612f4316816b0aa60eec63b818f092a275435689fd1c41063e1f0862d0ce2063a4fecb3503161f8c3888472892b1f2c24a87d683a3231c46789fd1099063e1fb83b9077631dc3658a0105d2063c0e84a4186ee28e62f188a093fb0f8436549e7836e312a0a9c72b02a500a60df8515005232924dec7cb0fae27ac39586ad166925364be818092932cfc46446c182b61b8c0bf423f86f20ddc31686490dfe1f5c187872b0dd200241df86dd015a08fc13045e3868220aa29ac06304cd0fb64a48b9c81af00b4454405980b207547398b9d0ece0c3c1098559077631dc6308e4680b318b40b5855306f20dec27a85130a0a016417483af17c6353434487330bc615ec3c0894d01ea18b41928bf90df61c0c4f586c3136e196429a84d9140e194c1f6405989ea1414289837b06f218b406b86c1038e2f8c6a686890af61e0402c894d8426081c36b88a91aa6126c67e405981ea18b40b58553064a1bec3818701130e1c144f586c30d221c9432c8535092e136430f88a900b224f65ea8ae88d8313d4282837b06f203d4316816b0aa60efc51787210e461c94109820713d626043608d530cb22e7461988a909b21dec29a40d789ea144c2f1865701ad13d607a862d0c920ab43eb872302a71c146308b9d186a1d9a06bc37b06f20dc407a889d0c5a24f40e38d4d0d52141424c86c70c921f2c3eb84f50e0a054c06b8b9c927b0efc517872304262902371c51d0a3e29d2356cc770776063c71044bd86ee1c84392899d0f3a25343718473177a12f4356425f837e097a44ec62d01d21f5c4ea48538be602923abc40513f51b2e24b84d70d951d4651285d50fa21e544df468b8a6614bc24b874516be1ad45308d410d161cfa37ac51316bd1b3e51285d50422353a365c5151922275235dc49709ae2e1a339c5050c9110262d48d5a84bb03741ae416b8c9e0eb4002816b116907860e386a882d70eb432780051176193c1d680050c5a032441589ab0c9e0eb4002837711420324415816b067e21a4456837706f20dec27181cb0a1619cc204871b0fae1f4439586950ebe318447181e104ba1aec09e416b8c9e0eb4002816a8d77011c68246b385720af46be447f8c5a181c30485e10b9611fc32d469d93ce2972329c0f30d7505ae329837711420324415833f1176142c316867302d61e1432fc9a70c9105ae43488bb0a1619cc38d87d702d61cac630416b89c6072c339837906f622b445387f102d5194e06488bb0c5a26ac415416b82d622da23fca390c8905ae34487570a1618b4615856902d627d423f85cd089b0f84359864482d7174c0b58b0488872c6c5e8813a82d7110c223865281030b542fd402981de1afc36086cf131e1c940b584b9077e0eec63b8c610052113417180808b630184134400581920014418890111fa138c483866f1981159e19f88c08a4f1a245d687571805111634e8756800b0324002883b12aa256c2228377119a1294635895a894b0cfc43d4477931a388a222c62d0ce624ec4878809137a24f439087230a4e27ac4c089a70cb60cac38d85b5089e1d4c3a68d5708ee082c10c844509b511de05b874d085a083410e87c3088b22a40728d1a816f0854107842c800b02dc002896d08ee0ddc46884a5088a159a252c37711a219c43b389870e4a12946308567867e21fa252c671130e1f4438d85050656113c1bc837b18c636b44b4447781ea11dc43f84a513220cfc46845598c5a19c4390872313d6269c156865b0656141428985e3085a087452044a58c5a19c437d898713d61c943e8865b07760ee4195871b057a071c0db844f0b6a141463144779022245c4a081d50ece111610a896884bf14545ae41d58c5a19c437d898713d61c943e8865b077631dc630832b0e3606dc354844f0b6a14143a24005816e03240b08e410d960ddc46b8df506f60ddc0b0894b103a138c33980f5000a218c2868a0d0e461afc0da8559149d00160b080f50ce6072c5f2889d06f20dec1bb8c0d0162252c40e892309c60d8c0ea82e917c61a2439986b708ee277418f805900c6) (ReplayFast.packedGroup 6 0x1d9c3818701136e069c503891f07fe244a0a9cc15128630fc3f1405980a60fd4338816b00b20ffc1228153102a258444e84d910be2bcc0eac97d0979054e10a81d50ece011c40686fb092e1364627405982d6123402c821503aa1d9c6cd8818815705ac316867102a602ac4008833059e0d043e588c30616304a0a9c83906821ab2055c16b0ce2154c32783ad02a6163c055834907da014c1678221102a336c44e89bc84431f5c382867102d6154c10a89c1063a0c943fa830f062203ec07c89bd0cfe21345f181e305d212f411f40ab891a19c42a9864f068209143f28d8316c6210444e8a0b0156014c1ff8825016220a44be8363147615c4526851d0aa1054e0b5848d0c5a19c42a983ad02a6202c1a483ed00a610141108495059e1f2c4de81cf0fe90b3e2468a690e36172c27f86090c0228ec16789d284430854246862d0ce20ddc46a81a70aea16ac3e98701196e1c6c19284af04410fb6246841f029710940a58dc7166228ea0a9c48d0ce2154c1a087e51b062d8c4208843113a014c0558a0b034e209441480b10e4e1f4c1cd8c770d9629a438d8dad014e0dec2e98d6e823300a408c81531256242c401893303ab19c410a8767130e075439287d106f20dec27a8c611b5a144c6b7415382560eb46a8894307da054c1a443ed9aa2246a0a9c67109ca2bcc27f8ae11aa203d40b583ed102a217c64381531ce6075444c8c1b01620e6c24981e70ae5054e6a8881500c6139407a867106f2054c2ec861d0936084c103854715cd0fb633884e515e614142898d510c5a05ac40a8bcf092e054c0ea8b9d07da1d343678a690b6a196c4f187e305c21cac4f383ba8d9f19c43e587d713d61cac59a8c6118ee14cc34241539aa219c42728ae110be205457984ff06d20dc40a980b10eca1f5c54c8a6907b6172c2ec8b5306c62d9c6a28b6f090e311a2ecc06309ca03d43b38bf90e061c044c383af0d861a44392893c836b24fc24b81b480b303d43388971102a016208cc0290c5a19c40b58553023220dc495890b100624cc44e821510aa02ac5058891016206a42ec8341118e32b41bb89c108021ade23e86fa8bb3242c49589351ae6080e1a088c683a301ac0654119805218b4338816b0aa604642c7820303a21ab42ec88c31236073c37d89c08d5b19c423689488bb312ec316867102d6154c32785d911a6205466d8b3f039e227439086ac8bb318b4338816b0aa608542d783e1196a31b434585d30b9a14144cd8d3f0d06196c3be887883a318b43388401195a12ac46487f51186234c0e8889d042a3094505888b035202c2255c3771a01080e2c7862d0ce205ac2a983410fca20cc41c8b631082227450580ab0b5e0f8441280b1105232d4636868b04060d8c2e985cd0a0a266c32d83691a9a33840538e530f590466014862d0ce205ac1d684030956176440582151c7a0f84612811918da305436786b709951b3e46789131ae6258a2ecc0290956100c55985d88957210c2d684aa8bb300a41a085d910791ade2928b3f166a230c110468b8c5a1bfc324861b0fa21e542c44221842a19c41bb8c3111aa1fd44458575113a1624426879503c6047c1b181a90fa21eac38d808d02020882255c62d0ce2210c5b188410aea0f842c4879b0f2a1c143e8831d064a1c6c30e84ab0d9d06d6235846f08da2f2208cc62d0ce2085471e83e1196a31b42e985cd182a1a2c59a865b0a6604641ea87af118504663168671042a0f846368c15196a17342e984d7092e32140758ca30e9a266c35b83f71ae604640da468b87c2135c24b837706f223543fa88c307ee041c261868b097d1b3e41c88330fca2d8c42085af07c2321465a8ca301f603ac2e985cd18f61d342c488a91c151766193884307ee16b426b8497107220cc3f2862d0ce22d8c4208d0907c2041c2898cb518da1aec26185cd1bd61a2a014c02910d107e61bb862d0ce235ec3b8876913ca1cac4d387df07720eec534871b166a196c6f580b30b6a1bd20c7c4cb09a214940848b3513d2294a014c67102d60eb40c7812b03f200a46c1834907fe091425488b28b77147456644a989b2125c24687f30c5a3794425897d147615c427f85251baa1922014c18f03f204ac1d683490fe222b445580291096018c27288a70b1e18b4338816b0e9622dc2d783e10d9e328c44485d9179a0fd420b873d0e8e1cfc4f5872b0f262c7c32d83b90b7612a23a5c7f1115a22ac014884b09ca229c316867102d610042d088b70bc216bc1f086cf194622243a5865b0fc61f7439589a7163e31841dd8c771b5a144c0db89f48e971fcc1b4837101620d8c5b38d45174e1774243851f011e18242338b7707ae055c0ec803d02fd16963b889e50e221f7c2d282808a8f19fc4f3431b858e1d2a0fcc18f025605ac1d681f91b060fd40298405069222e4316816b116e16ac3388575196e222445687f1114e12342a3884b0bb211fc1cd88a30d961c84391879d0f26269c18d859914d21c6c6d6822f0ba6141453346cb8776195c0d9851d1475195e24683b907760b740d98acd147511fe246830103ce12f423f45d986d20dc405883631a8a195a2a3c1bf13aa1f2c3eb879d0e5616542ec83be83f3100c0c7867103f222e445387f1115a22dc45588a10b56151c1bb8ae50fc6362c45946b98e22042423945e395ca234a0fcc403031e)) (q (ReplayFast.packedGroup 6 0x7e63388a2483ef0d0c6d841d580a21f3a0dac0510f9105ae168847082a7186425b413181d60c4418f411b8a26174c322411989ae26444eb8aa081530d1c415402980520d1c0548841116e03d44b9862d0ce2193c24a88d319b626445ef86fb08fa2582054c16b00520d1c2a980a9108a389424b84d9117603d419f88d706ee0c2c0fb81131582337c7098cdd0e1215dc11040a9805205ac1a386710c5a08fc05480f502620cfc08c8c8707da235408d81af09ca231a08dcae115e613fc46a884d161a25f42b9856d09261504052411982d600a411f833f01ea18b4338824f0232046c0a983771322097c5ef898710b61c9436541538fee2354467849709b22c346f28af303aa213208cc4e50231046e46382cf125d04663168671036a03d408d83e119ae1c8c38487690fba372408c837714fa2a9c1dd865b057a043c0a941198ce22bcc282862d036a03d446188cf0232281a098c23f01ea046c3168671005205ac1a3864f075a163c24a813103f2123418d83ed86ee1adc4c8431b91160bec30486070bba176c2fd8bd30136028429d85710ad614740f741f98b1e100c26584d10a4a04240fc88c706ee342a0fcc0f50c5a19c427283e115e6328c66b85130e121afc3ee8aa702722fcc60a8deb0cb2230c0db81c71b4104c624a858f047e00a40b5824f080a129c5f7862d0ce206d409881f9118e0b3e1bb8bde83f319c4579850501ea18b41f0840915421ef402481190616230a098c67115e6141431681b50aea03d408d892f101a244c2d483e1059d046e3388a250436358a054c23f00520d1c054833f114222e418d81af02d600a419f88ab07c208fc27284bb0fe619c4450837704be212c45c8b0d12fa22b43f888a70c5a093c1f6888905f604c44f5811b0cb62cd418985e10a4a02c40a7856d082214745d341318ce213941f08ca306ee05ac390873d0f960eec38d8dad036e13fc289874503f215cc39b813108f20ff420a43ed86ee19c451285d513521f2c3e88d0705be046c3af81e10c3a0c546b884b4863705ac338837700522c3431688b3063612a4200431b822616842d285e117420fb20fcc3770c5a19c40c787210e4626744f589a7163e0a0432d8dad0a260c6a0c7c3770c5a19c453e83bb0d66054a054c49502d600a4450823f0ce20ddc12f884b0c5a0d1c0fc80a9091a1b2c390872313d6269c32d8a690bc2172c30040a991420ddc2c7867102d6193c1d684031156132c268818f0ea2150406f80b111120d8c05441f98fe2229c2c7816b116610140fc88ab094f123420f89fb054f09c40388de8847f18b43388029068e093c3f28833107220ac11f8843067e20b418582a6847f05ac0148347105620e441987e50c5a19c41278553092a20b41bb8593092e20f423e823e892b0cfc01442a7854e1bec3e58991159e27242ae832b0e3636b4075820d0a0a1f0a0fbc30b06ee07dc66f43ed892e136408982811572130a167c1190cc2156c380898713261f444df8d9118f2162211fc6fb0f962644253871a8443263c28d41f7861603d426c811315823374384898f146907860db81e083330c2c5ce40fd89ae2a82055c57505c608446da8a8880b3270437d899d15b208c41bb87170cba196c1748199170500a60b58029110a01644228e25015603f42468d8307ea25cc10a876709b2125c37d8703045226dc25f823b023b149470d40fd815600a402c8e3f108902ae01488ba80b300a4442816b1176016402d897307da10141a088d706ee123402d8965103e252c491881d13821bec4c3899d13d61c943e487cf045608c408b88e70b4617842f989d3147615c427b85250f662b3433184410a3e0b7431a863713ea218c0e183b680b300a44b98029110a22ec49b834111ae0ddc02d84010b5e0f8410a89c10f5e1bec2ba899d12ee37f43e4402982d619c4316802900b202ac09581f701fa360c029811d048a0ffc43e84d915c22bcc0ea8848823b05ac338862d03ee03f4440812b1b06123407a887710e21fac44184050976047412f88490d961c8c4c089a70ece28942ac411d864e18b4338864f06d20dc41bc837b016204743eb89d514d2289442485cb10ce2d9c692411d81ea21dc43887eb0e561c1434a8b9d0ece0c3c188821d115219ec54189e70d6a0efc08e80af026d07de07a886b06ee2f7c4c8887d039e1bea07ec67110ea139457985050a2603d443b88710fd618b40b5855311020f8466b86bf0fba03f42c78119154219844c387d11b5a1a0c69f877d1465046633887650ebe1c143e88b9d0ece29a45128dad061e0c4410e87c281fb21d444083e119ae1f7439f87690e460c9c33884e515e6141428984ff15c2212407a887710e21fac316816b1106100c71e87511bd6219c07e887d14fe04641dd83b9036e054e0e386f882330da41b880b106c62d9c60585dd090e023c233857307ae0764005803f16ee2a5a07ec3e109ca281c1fb86bb0eb6298429981f681570164014867102d6209c055848d06820fb4435805306ee0b3c24a87d710921cac36540ab910221d443b88710fd618b433883e1015621ac18580fd095610040e786fb0eb61f2c3a4871881fb0ddc0b5887710e21fac33885531106100c2c9849710fa132c29280fc81570d044134059805218b4338816b075a046424680ab025603d46c1834902a601641e7891b042a) (ReplayFast.packedGroup 6 0x226c0d482210efd0cae42c86bb109907e6128805903f21024095862100a200a443d832b1c522562195c0510052255c0288029121e202449d805904a2145c2e5848d034e1824393870105ba31841dc850717c507e638d85530c9e2964014825100b204ac310861112a621ec49d8809121e169433888cd12ae08546c18053080a163c0fc832b06b6224c42c86cb08fe161c1cd80b083f30854338890f101224ec128837103f212b40588893014e0ba41cd87e910b11c6e32783ad14b20014276c64f09d9129e25380ed1ac5195645888b51176195401446118c9e256c30880288c430164128812b0c9e22c401486210c4a296445c88a1067e38a2368c84b06c62222362c49718a2306a34ecd2315821a7466646bb8c4a00a2345c8b100a21a2a35ac96912aa354445a468b8c9e00144584659842a16bc5f8860f842a29b227ec0ed157d134e26980df09f914be28184ea865719c45cd86811cb239cc391830f062214bc07889a709b60cac275c5d70ba21d4a1bdc6950dd2311409d4379811e25320fcc37906f619c40fc821b0fae13ac3958705077e355c4f34353810e0d4c52445e78d0e1d5424045a586ee19c42d245878ce2179c18680510c5a1c8460985868bcf06fc0768bf68b0f0c341b880510c5a19c439087230e2627ac4c089a7069e2cd44d9832b1442065427880e50d75146602880048a0f355c36b80e51a9513b64588a5900510e760df80ed073913ae0fc82e70fae1b4434244c58bba182225fcc130df512b61bc837b0c5a19c40288be3012a355c3dc86fb130e27ac3e8832b1b5a174c2f38b5f0cb10f9641a8bd109890d6e0df80ed17d508264f5899d0c720d6c52941cf85c62aea0c7c22f19910166128864f075a082402880050052154c404893b121e256c4ab86710c5a016443d833f119a0ddc18585a512a603a44c889c9039e1c841dd81b7025a063a074c0510df626044f58c8b09590166028802912ae243c49d880901d223346b9805881d301440148957042a24b42d7825100c6243c49d8809064e12fc4ac850707ca03a435a43e58ce20f7c10a862d184a224c487893b00a2193c1d680050aa609441f285b308221d3c05884ef06e20c345be43e580a2193c1d680050aa624ec4878671042a16bc1ef84ed0c5a309444983e5196a31b42e585cd0e9e13a427587c50e8e19621f2c85909fe243c49d88090aa60f6c1f2855d0a3213a43e245198e9e14642bb86230ee9157624385dd188d141e2d782150ce21bfc345871b061e0c441f287d700121cac37486dd18ee31fa25fc051005224b44ab867107be193c1d68005042a16bc031862d121e24ec40485530b1e15d420185170b9a183c27f84bf09be2f3c28384ed0d89141e10a8671121e24ec4048e710b0e141c07487e30212157225fc0510052202449d890f125a255c30784ff0a2e17342ba867107be193c1d68005042a16bc031862d0aa6356427684bf179e1b163a784eb0d8a355c311870113263642362c93b1012014432783ad000a1b140d989e70ae615b415a84930a8227e2362cabb1c9a39ea311c0511aae22a467e460f8b5e085431686710dfe1a2c38d830f06220f943e587d70cf619fc4f5872b1bd631840f08be3077512fe33882150b5e0f7c0318d5909da145c2e6805107ee183c3a784eb097e1dc44f2872b0e0a1f7c6308d5717c62cd2307c5af042a1a2c02886ff0e360c3c18887cb1a5a08a429784be8a2f0cac3628be08a0f018c10a81bf01da161c30e8aec89db18741e286ff0b9a13b43a743df8b5e0f7c2e98cb48413082445880290c4a0cfc450420984a2193c28b85070c16183430786210c46189471288b10fe2229c45688b7115621a452c88b9114219c41f082170412018c27285af179a0fd420b873f131e1e4c4d384b50962161408d80e70a0a17344c5451784a2193c28386210c4a22c4455886914b222e4450806309ca2f341fa88b707c216bc4d78bc68a0f00a445840e98b5e0de41bd867101d2141c28b87d71b5a31c46b689f500c2070c55d4747890e324a38cc0ad04c116c617485b08e2f0b8c1748c748deb27044888b4e8d6b0854316867100a203a43eb87e3065635b432d85d31b5a266a128c6f50d6a0144014895712b601440148341119a24ec40487170d820166316867106ee01444e082510df61f5c3f1899d1b5a01640ea471780a200a4487893b1ae61b0235ac6b51161161e2d7862d0ce20144074879b0fae187c2c38d911ada36b42e98c368deb20ac028802910751b8e36b831c8d9f15d47088a908d830d1c43d46bb889e1b3235bc04b0092166235ac0290c4a28e2359c5d30b091ab64888aca8cc313fc64c465d93d626740ca819114ba0cba256c625095911de16f8476810b10cc042463780a22c2a299c6270a6512a631484a88c6b1354728452798b2149a2d2c4711b4511f6028847c839f01440e745a18c5639f2042c099010914062d785008b2718ac709455d8c1e3102128c05104a1156e0288aea8ab30f5463d454786c62d2a299c5a9115d146e0d48e1889eb18ac68644bd80a22452257c3630d8112ae18887b0895316ac5c744a78cde36ea24ac62b194111c63158bde881319c402d43fd80a2381a090c5ad02410fb63138408863f01445d7431b80a2342a168c3630dc50b3e31386ba84bf01d473c423f8c4e286a110c36314e9))))) (q (q (q (ReplayFast.packedGroup 6 0x66e0cd83e484830ab43914163831a36ca094c0fd1a260b3a044c40d01ea0f641b4812b1b96291433586690a4a150c2fa85f10bda1014306849709b22bcc28a833f1b0604a4044884910aa321442f41298256004400c801b02521dfc124843f059e38d43b880b10e0a306a044c36907b2103426c8af309fe291433485f1080a04ac19f8d830bea19ac2a18dcb01ea121c1eb8875100a1d244be808902c624cc233847f1c7608542e5824087af0da41ec8b6906d20f6420684d915e613fc52286690be21014095833f1b0617d433585430a4a372c3a4897d0112058c2ae8b530ece1bec11482cf0bb2220a0b1c3d7001a003c01e8129049205f471a81628c1b0cfc52286690be21014095857d9b061f3a206c36902cb372c3f9812b148a19ac3348749116614942f885ed09b222e42028ba70c4e059442580ef0a2a345c1fb88ab07df097c6c14165948a22cc26c87f30e92059428f81e7147622ac16787690eda1e4c35783ef0b9626fc45b43ef8cd217c445c8a4511660fdc3f987491b9617b45d3884b0112147c249879508ce21a41ed85ad18b90f661b483d906d6228418686ab0c1a125c3aa43d987b21aac1ba837306d20fbc30b86150c5e18c420686750c8219ac33488b5102617d407a819915ea1c0c6e889b70a9612dc4b480a507ce15f2206c6310c5e185c33586690bda17d420681610332204c37d899d04522e5c4af85450a96370405284410afb029c631440d8a4a1fcc45687f1114e22d40e584e30a1636243b587851166269c58f854b0c9a02942258b5a87df0f64355837506e60eb409583690c2219d41d9866b0cd222d440985e10bda17d42f8830b033225ac37d899d04522e5c4af85450a963704052848b014e1034272893107de0d2423280751bc6109a206c81112821a2439d81990e061b0c37d879d061603d40288ae702720ca4085840d0c3215f40138928881b16742cb840d07f11aae450816111a118461ec836906e60dd435588b509c61842355c161061606644a08813122e204437d8987133a08a43e8866b0cd22e5c2fa895f0a960294053868b12d1184645a81cb0a161c9a0fdcd71198e07ec35540d781ea1f5c3e887050ebe2e7406b8a0687cb06340cb8cf887b30f9430b860b0c2a18bc31883690cd619a46e585250bda1d5430884410d962e9c1ec83b301ea13643d54755948a19a42f884050bda19ac2928dcb114218345e988d5173a136424386fb0e0608a44db82cf15322cbc463461186d219ac2928a4506e60dd43de87550c211b2e2208513174e0f6426c8af28c231b2c3db87710e0a1c440cc8c55115a1842365c93f0d951d4607a819909b20fb608989de87cb0da43ba8a45025619ac33485250be210141f683e509ca1364306892f0f7a10263f48d8287db0da452286690be210142f6866b0a86372c1d8812b058a0b041b988a10fee18345e988d501ea121c20484651b060fb2232ca770c1110262e585dd1116234c10d8e1f0ecd0f961b48775148a19a42f88e310cd614941d9802907ca228446487f50fee183407a8749092e33e40538e2e87cb0da452286690be238c420285ed0bc219ac2a185251b9604ac1ba87b10e920f946c187cf092e044c3db8cf90eda03d436988b910d212a445b43e58926029c3a88e310f6229dc49085cb0c961414289851508ca125c08987b707ca33e43b480f501ce03cc45688a7117228fc20486a888cb22cc1ec885b01ea0c2c23281e713622b9a3bac3690eea0b141b988a10fee183407a8749092e136456186691bca13fc2f8884d11aa079c51d83ed918e0fb44694775875a04ac1b4877509ca13643068a4514ca19a449785250be21ef420283490fd3097c3a4477586d2291433586690a4a17c4718877506ea06340cb88a10c1a03d424b8cf88eeb0eb4095877506911f3e45987c9979e21f23bac369148a00a433585250eea191c2e587950fee1ef6009800b002a1fcc3c580f50f6e343c4c847b18026002c00a87f30f1603d424b87ab822633e23cac66b0a861d2453b89208eeb0da452286690be238c433585250f9608a46e4874b0ea21fdc5428755814e1d223a8c7d70e0a1f2c11487b7033222ca3a7c97d0a3e26923a5c46b1a6a24fa3a4c66b0cd2150c55e47478d5e1062393cb9513dd161e53b85868e3713ec4fb46cb922620344fa45d78a26175a35dcb0f0cd1183652288ce8baf175c32641fb8c1a07ec198469d912e291444a468b8c4236b44fa85130ba61932341c5250f6d19ce6198a9518c119564d38621131e19243268b1f18ae18bc22586828c4318c43394611914e27d206bc0d70ecd16962ac85888b0f01d40654517892621ca1cec39d0ab216246bf85848a0f0c3467e89b2895b06a43bf447d8cfe22a4105831c8813331c355439d8a0a319a1bbc4610a450dc6009800b0f590cb6196832f047208dc54d432b84222512152c61b0b1509460778d1883f30a941ae40918a2610b202cc3bb077206dc0e382df08ee1a143eb8705012100a6256805906e21884028802912b618b4204825103f20c9c1bb839d06561b2c23e872083f307e4310805100520cfc46644ed82261374295869c895b184438d864f095a2be40148953121e24ec46682510aa6169427644ad867e07e60fc88bb00a200a44ad41f983f20dc223fc21506490dc612883ad0d1600a4028865486b7) (q (ReplayFast.packedGroup 6 0xf9667a83b687b306cc24b862707ee0b3c26184190a4a04b423c8c9909fe15ba0cac62b032907e6271800903f211a423689f087672a446658bbe832b18cc26c84970976044c189832f19be164c384870f08da0f5438a898f0e860d341a78dc903290a2e33a828a804f00241dd83b9036e071c01386f8875f35c46074319935a191a15ac51d1349065627881950b7e07f429b87791ae21dda145c009039626ac1dd861715a507e6004802903f109be28f8c3c83f3072c28589ab0776185c30586310e421c8c394899d0caa1e24197877d1b12043c29c40278bae188423b400980520024013897a805b0c3457a4027804e03d41378369001207e446b828b036606fc0e583af10c625b46e5866b0cd214940164299891e15ca016c02d0bda17c43d989770a3e28ec19f8937110a0b3c2d6806306f61dc2145c02701ea09bc1b48009005a125c0fc88d704eb014433586690a4a17842f88cf912ee042419d833f045622144b9847f0aea16ac66a426f80123892016c4e309b200b20fcc027001238940cc86fb045226741858b96833723a41b588d080fb1264259405f980e314a016c965148a25b2013c8bb001300a40048821129e22f4493805102c203d44b7805f0c660db41b7836b18360c3446c87030d8626dc1288967092e136464c85070892141401683b3004e04e4086855912e900b660d89870fa21c941868633005a191c2db83e480bf017c014800900fa236426c8497117a05844b780f5067e221c0cd83b312ea2c5c23f8215091a1c0c55f89b700aa2c4c54c419b8052002445e80f502c225bc03e88d9067e221c028849709b2066c411894f10422bcc33984ff0a2a2a1443282b512fa28ec58b407d8052002445e805101ea125c26c819b02c2253c4108373061606640898af50df61c0c28282290d861edc09c8537038e246202fc009005222f4478816112de259c02f84e504a201f20b8c9a10b0901f60048029127222f40b0896f06d20eb44b380f5129e208409588d906e60dd40cc86fb0e061c044c3879d0d861bcc4c987250fa212344ba8349035e093c4bc857506320ecc1d8817103f216cc1ec807d113e0bec2ed860880fb175410d82990b160a5403e83db04ea2194667835d04de01c4136815b05161d621ecc30b00a21a1404a87390f720fe42f4859d06522bb402a8069199e007c1f941f99a4a0a842ef853b099e15ac06f81f9169905c624684351a4a172c23085dd08ba28ec44f8ccf04360a5405f8275145605c41aa43198052249c4a788210d16071c1df82dd05ce02bc3048607113e04dc2e185dd021229e4150405f8052002445e816112de017c128c0f5005204ac4ba833f110e2c5c23f848d1b060ffc38081a712f1017e0148009117a05844b780f5075a249c4a78821025623641b98375061606643818701130e1b0c4db89930e4a1f444ba802d07662b9c09c810900be093c1a4405f80aa25d407a8823129e221c267853b0a8229dc04482a10b66017c12884b9077a0f8403442518a0a144c632405f9046029c02f80a5127217bc46e4089890e18242e585dd08ba227c667821b12720f846958d8c805b03d434581c7077e02bc573400980120da4016849709b20944028816101ea2504408819b011218cc1b68c1b061a141c37d870315ea08a44db85050a26281c33586690a4a17c45318d3512d604341fb857b0632318c0e3802681130024128816111d20f6407a8051005a136424b84bb06d219ac33485250be20cfc04483b319f2042471a8e15121a06ac27d854c81130024128816106d20f6401684bb092e1364474833f10fe19ac02880f50336204448b881312820c9c0148af30ce61454542885d05760b04044889707360d8c04c8d450a99022657985150a0a03d4339820f011213ac3b386a50e061c044db86f317da0a4a128c02d09b200241b488b5039619d428582510c661c9a128c3d91146002445a8675005a136424b83690cd619a429285f11b12094445c87830f1a189c114872b14c6042419f886904021714368440d82c2257c40986690be217b43358b51067e25ac2a2887f1b820e2c206869c811303d40148be5011206dc0e38d28805b00241ec802d02c2257c40983690cd217c42f6866b16a225ac2a28dc1067e21fc1c5869d041e1d9c3808993081b39b44b4438b89160c0426242498d6a24c2044c20f1c3a1bc43b3402d91661fcc1ec83690cd619a45a885450bda2e9c24583690cd6149400488b51b121e144d3878d0e56142c33a88e30c9a0b74577400987b20da40448dcb0766103407a80510cd619a4292860d092e136467c810900120ad41b680b11c6a2da42f885ed0a86029419f8e150492243400b801b0e36147c4be838a80130da41ec840d01121834335852500a203d41d984d9092e33e4086812b005a066c1eb8a45064e00a4365874b0ee21da4382898f0ece2e7460d800909691b2e1b483d9081a0224306866b0a4a014407a83b309b2125c67c810d0212066c1eb854300521b2c3198c1b061a141c37d870315ce2bd40138229136e141428985591a6a12d451f840b17b51b2e193836901622a1471a80a716d2184667280a48bb311b43a543e59836261c3e886210e0626dc36180f518a610b40e3847714610e2e2448572805b01441e88d1507a50026187838b005a002438e43d789b212ec6e48bd117e5) (ReplayFast.packedGroup 6 0x10144b8833f1102360c49980630b5a0b3c3b8872b06f602441da8078804f00cc02c8009075a04ac0888165004e125c23887f7026617c441785a30692260c30841338fee03d4028812b080a105c2ba818f01620e8c523813310d6360c679413389261fdc23285cb1422097c463402780b2002446781990df626740da822b160e01644678199130e1c94004831b022205942028417004e1394099892f076e123420f89fb05ba06566f38dc6804f016400486f510fa24fc489880d0332261c3e887250df626740da8239004e08dc38189b70636043c085880f038e0b7453b82fb076e0e8c44a81bf03c202c45fd86c714520eba0b2c0f5025619ac33485250be2101420b816508e204a43fb8409118d059633485f1082e15d46e585ed04ee121c335854300a2233c49f880f1226066418586f50e921bec380887d014e26744c98465065a172c10e83e90b1504464b0847111a500ce45d803302220f72019c059075a04ac3f980330be228244178401091a2d1472f8a77069100ce02c88b302ca0024014812b080a22e415c80ef10960654450833f1b0600ca0cac5530256065405882b51b0621a457288aa856b1fcc52381e709260e841d184651306170c332874f05690ae645c8059080a22dc45984d902560ae44508317067e360c43488ab07ee03f41f080630eb90c5e2d5833f10d10ae645b8059116613640b288a7115a1fcc3f88553001200a415c8195062e212c0588525148e0e8463e874f03ce0ad615a8ba6862f18ac08984d9092e00243db8cdf19f21dc43b48317062a1c444c783af050208e40f042ad814a291c6eb405980b6002423480590cd60ab433a88b501ea133c08484bd066e2342156c0590cd60ab423b84bb00120f9420c8111081a0e7c48b894112d6014407a83bb016215d426981bf036e18cc60d830d031e174c37d849909361c4c3664059855a11dc2a580590cea22d4409896b098a23445a884d30b96175444b8b77067e377415744d381ea0cfc43f8be1132a11fa262c477055a016433a896b0aea22d402888131022250448b854b0012066418586f50df6261c43f899d0fa229dc0e38e0f0892130c05280a70922377403a832d084e007c6f144c38bea19a430183a10b96376a224c641093e1a620e3c1990e02264c37d899d061615d402880090892071c196821d07d20ef4321858a889300240cc86fb133a06d411c822b130e1c9438089930dea0c6c087830b0aea03d40288ae7076e01540578273065a1be410283e90baa162a156c0090be2168c334822b066a0f743558199122206d202cc5450a9611dc25d800907ca106408889411022204c4b5805101ea2d442ba80a7081a0eec1dc8059036e0b7457982ad09ca383c3cf84910c0e0cfc2f0887f0b561ac2206c72313021e4c60d84490819016628a885d0a26141405388111282245c00483bb077201640d981b705ba225c04384c3098a12441c58b431b8113162ba8051102225041578931049e0f8437c8cd70f3e365a261c8130b5216ac498887f0922161a1f2c00907ba1aac1f281610dea066448b894110221bec4c3899d0e4a1f440da8239004d11de4b48161116d11a6095853f0bf221b452285f5099e06b402780a519b2124c2018571141e02fc19b84271242049c22e800d07e511261cf80b088330584088428f851e234220bc47712c50a3e14788b487cb25ac46a81f912ed0f7645088b503f222ea120c24107750f6635f898f074b03bc6e242bd964a1d2215cc49702263342157c9691262354443f428f88e2257a145c50915bd09de5e984711b8509be185830d117d099e0048ce70161087e2928cde83eb151426941a383460ea20c7c6330a0d044600488b5039619d44d583bb0c661ca40588789073e2e546c440d784de31f44e3407980c603d40288009076e2fe454e8a2d15ce0b840fa82130d7a1afc36186170c360c34188867f0452263c50680b10dda176422485050c860e7c13b874d0cd217842e040338aa6002442587f3115a1fc44558869116622e40b284e500c6125c2d683f70c4e0e941cf8b2512fa029c249803300f20edc1f287210e4a08cc114874109860444145407987ee16b403184e50aa600a40db8079131e035c11982670dbe1b9c11486d507b1035e31383f7092e139414586890e7a1e0411482cf098614dc0968c1c80f316b4370873f04ce08cc1454033814e189c45583f7092e139443488a7115a04ac16e82e105c622240438b43019601e4019800f003e0a3c15785cb116e3524299818f0985024626c8af30a26141402880f507ae154c00483bb077206dc0e38091121624ac43a82e113ce27d406b8dad1265024626c805105720244234846b128e176443b85ad0eda018c3a3409180120eec0e381b70772136457985130a0a014407a83d7092e01640488981131e335c0988767173a36341f181f50cee354c36c82e1043d0ae648f88710b5a018c64e40918d7e00241dd81c7036e0ee426c8af30a26141402880f507ae125c01480590122018c170813b13ce27d40868d4b01ae18bc36b87030c8e26dc2db8a9907c6188a048c7690f3e1364579850500a203d41eb88830df20fdc16782bd057214dc2ce877b01ae0242145c41708320f742f340918c42184c2ba857b0c92024432341f98cea0a2c0fc44b38c5e1a6211dc4ff047511de45c847111a9))) (q (q (ReplayFast.packedGroup 6 0x9e01380090949009e09980e30012256c43d890f10120564148812b119a01044a98e5b022608dc6de80f101ca0c2c42c8027016218cc1b582a90e121c3c4c087150e862b3c1a6834f03e601b40db813503f219f2036c36b05521c244c08acf061618cc38a834d03e619fc376867b0dee0d3c56a82b704f20bac21580930cf9009e00481a906c601b40d981cb12aa009c25783a107461e3c0058223012101b6004895b046e0d8c0048953022601b415481290e1219d44c08955159e081401383a10746024404b89f8804f009c335406d86c606a41b48a6519c21e3c046802700da06942a6406d96da2a92013c1a906c633843c78223011a0bbc6e58543004e27e2020c009119a04cc4ad887b121e202449d8159052204ac11b80511b7a0c2c42c80e1008202c41b581fd0366072c0968955065e2e2c38484ff17b10106004812b01c608dc6de8859008201b40e5895481c312ec33a895505f6082c0c18b79091a16ea036c00900da2332013c08d0446009a036c0090256038c11b8dbd10b201044aa867500d9009e17c891d004e292422e87c680db0d8c0d482fb026e04a42ad8109045603843c7800b04460234470827305de0aac03687c7148e27e45b68110826f0d8c0d4836914ca338433485450a961e3c2f685f513f20e2c008404186c606a466c853f148a014c5cc83a1074602440208e4e8267002443d833f0012256c11b88cd038e254c09b81cb09ba04ca09bc159001221ec4ad8237119a071c4a9811307fa02c44c886fb133a0aa41b487030d86255453286690a8606fc099813709be015449685f10ead06fe00481b3037e21641b181a919c21e3c111808d05de27e417c8516838f002411b88cd1322261c3e88725121e202449d81c7039619d447183bb06d21fec053866b0cd2152c2fa89f8838f23340e38954846f0024458421993be26420fec30d0c660eec39087230e2626044d3834d069e26cc5368a210c8e07cc2dc80d109de03c43e141f989e613c42604159801212940ac4161944226e44d941598012256c004889302b207e40048161119907e60048859119a22c407689910df62674185800903fa07e456083690cd217c44ac420b8bf2254a0fec0ed061606fc004858f03f212ec089840515fa0a8c02a892d13f625520fcc95512a6071e29f84cf14ca042425e41838806255466c895282b300240ac887a82ff17544ab4159867e05620b2c74d0c6235aa0acc009119a002444981590012256c0b0c1650cea072c1dd8721133a2a3c3918981001224ec48788b103aa2b3c0bf810f04160b9c16f816082cb002449d8809121e22c40b2817f8cea072c47187231302269c5678991131a082c10c80e50cfe136c6b5863109d6262c2878cc282cb0dd41b982e70ff626e4567820b02c32b3c10c8d5282b3002444988cd12aa00244588051061605844ab89c90df626741978ac1021205620b0c00906d229943348dcb0a8617d42f689f90f8a079c28f8aa282b304344a9413392a60fb44c841298776267c0ea411d843a2dca088c54902b1043629f84ce812302944be82f906a502260c180bb02fd01664e880a48083056c1688ce104420e841bc40338a8a133a013c06d04460102004c027005200244b7802912f6058445e40098012009c014812b117a014407a825112ce13644ba833f110e2c5c23f848d1b061bec38183f5005b08a44db8d35023a3262004c029004e2364004896f03f225ea004c3ad02560d2401380290012236445e847112ce0c6c08484cf0a8214ec4bd84d112ea066437d899d036a08ac4c387d10e4a1c044c98703136e042c18580f500a2249c411894f104229dc0198979080600b42ba8237091a195c22486090c0e172c2e1864b054218543178631088212dc1f4898a8067208c53b8b0d11ce029415084930112182405f84610ae500b601480271046002446c88bd08e2259c18d8109099e150453b853b12f613444ba8199130e1c94493894f104225e420181c70cad009e00480590066009c048897301ea01444b2881f092e1364086896d039609d41cf8b250162099c60d830d0d8a00b437d870313ba24dc2ab8229136e01542488d35140e0fd4210410d903e259409582bd1cc610144bb810d073e02c436283ef126d043626c849701ea09d46e5866b0cd206cc0df85250bda218c09487b30a3e28ec49b40798cd619a429285e100f1024646b847112c9009e019816101ea014402c8009004e3744147895f1282204424b847701220e7c0588c1b061a063c01686fb0b2215d42828513045215644b5810d163a2822048c033004e11dc0b0805912be125c004828f1ba203d4028866b0cd214942f085f112d615d419f887f0b5611fc37d807984521e742608bfd0b2d009e01980f500a20164095802700f2398c2028111092e02441cf80b10d8a063c2ba881b126a0fbc15e409180b2398c202807902560cfc6c18091126a3544441409180b2398c202812b00f20cfc6c1866b0a4a03d4094887508fe1c0c3808987136e264c3928c9917c2190c04841119cc604ac202833f0af901e607a805100b200244b0891b1286205c24b84d9057a01e41cf80b10c66306c186818f005a1bec27f85050a2a144c389822910be0d340f381fd0b7e0a644d2874d12661494167857e80f301644b084d9092e246c40a80f5025619ac33485250be2) (ReplayFast.packedGroup 6 0x164528071120220c447e823709c6240c03c890500820cfc43785ab0f320f6c211800508090106418890111fa08dc03c890700e21ffc4608349028e17b42fa814914ee0294248825f1bba109c2028de308ba00340208010829305245d18483084a10142a58d8f099d05262a4866b06d206b4019847111fd051e07a87ff0cd2199c0d88a770c06181c2e58491055a236c0fe8c1a80f3241c50485f1160e0ffc72f822b11fe13d44604071914a01c411b85f1160e397c136834880e324044528831120a01c4248807510de240c48388fd042a069c28580f509c61c043b08ac680e301c403b833f11822404452805510621ffc47e8237120e03d4271850b00f223fc0a081090276283435f4141899e13442a5841d1c8501e627180f5022632a46a340719202229402888310ffe01c4037886f069223f411b890309c62d44592890711fe19a46a384970be21d6c48285750b5601e2036c06d114904de060809b0922374a036c25111ee04dc418834111820d1c4378149028201b407188fd08a6240c1fa8907159623bc3818905136e289c47f8497028e123448084d515ad051e12888f70292051c036842707e6378c22d82430ae603c209bc25111ee04dc481806d0256041406d8a27120a15d4267810311fa241c02880e30ffe0634246853b0a8208ec05282450c0e182456685ef05aa0b6c16c8de30ae62e8c12e833b199e06cc2ae88db04de0154447818f15ce127c584424585ea0b2c166833b069108ee24681e71476147c56683f30182333a0c6c25111ee04dc036812b020a036c26788fd1206241c07187ff120208dc285854b031a236c64b86331836223c4c38b770fa2130c3258ddf0149063612888f7026e01b4095810501b6289c26782370a9603743ff82ad0922063414288c0831b04dc036812b020a036c26782370a96240447e890701c61ffc1938199069207f42e58464826f04dc11b88ff11fa125c26c812b0206094447b81371212038c3ff88f912060634460833f10de360c10a8405064a0914381897d136e08ec51d418d892e13640958327061636943a8847106921644056818d070a093c034413791fe04ac028806d01c61ff447c88f31206241c47e810509b2125c0668267026e236c186818f15ea16442bb8579131104de12888f7091a01b408280dd01b623fc47e84970206038c3ff813711820d241858a551b722d5a09bc33f1cc604da133c06d0256041406e80db11fa1364483805101c62404133850b1a8e149468b875b0eca0fd4114870514121edc4d988c111b60a1619f813684cf08dc47e890104ce351c48342678eb61d944ce870504ce19ac1b4839f075503f65ee80fc84a3094448142679366236a128c267114a2304128890101c623f4483850b153e2fd43b24279845619a41b481b484ef2c1c2f8822b0c060b745a0425181c623cc4818251068e22944378051042a16bc13388c115961bec381870113d626dc4c98275120a241c0a088fd07c203f45258b190b1223fc2db85d30c26186426785f9096e149448486431a7d09d6565870113261a442d782150aea23bc543840b0b11099e452823911f9094647e8831120622946a8886f00da041406d810309ca038c11188ff0232159a111c3e1080e1ffc267823909a21504460840313222c34381897d014a26dc2498e69097101b648188a5006200f40368901199e23dc47e8223118208e619f886f1aa237e2111c3e100a2241c0368901007a00c401d801f01c61ff447c88f30616088c10d820d042a223c43782fb068e09cc41881031322046466b822b09ca1c0c47f8709066212ac4db81090cfe292c25c84cf09fe144c29d855d0e9a16cc008422381c60c2c19383e1120e0c8c38189b701fa23fc11186191b1a12dc418851502022142111c90701c60c8c3808993006200ec0fc858b0b5e16a42e585d510de2414447834713fe103c5408d3a83f32854191406d920e23f407181f9111e229403689030baa086c19281fd8a161c0c4c389b70fa2192c30a8347192a20c20fdc9870c2a2dea036c90310de154c452823701c607e4447803d0062003c64b88db03f600141a0839f0206397403641fb90de00f401880e311820d2456581010e0621444db81fa83f300c401d80e3114a07e446081fd0aa608dc41888c112060a44285800f069227fc139822b044613d454f88ff11ee06bc12687ff0136028467285f505e60ab4139860311b621bc2e5821503fd08de28c890884472304105c7650e0a06620fec03d120600c4071810110a207ec3b28705173d07ee554863511ee23fc1a3842310de0fd41ff88ef120907e601e8903114a154c01880e3067e21bc10a800511fe125c26a8ad70eca1c1445280e3064900161a0883100a21ffc4818d5111ee109c248800516a22422077c3d901dd072628586250c5a14ac24b84ed02261dac3db8387070a07243b887690d521c444c78c9501e607ea0f9c62f0b9a19120e3c4910c0d06fe1c78e0c836f175422641a5861a27220c1c28505e20ac203dc36311be09f403d4159838a0efa09bc90d1c2a38d209ac4e3198103be0778cf6826700a44ae8009108d04b61c1834d0586196a094c433087a177a002c64f000a2292088c30b162903c60648051114903961b58c6881c30854134409388de0b4c2f4409186e60b7c1dc406d8d762432020c1270065)) (q (ReplayFast.packedGroup 6 0xd7c4bb889b12e2175428888b912e209744418111120a0cf41a288d5108627040768703130e26dc3e8864b12b2138c56840a390c20444482881b01460c1c117803f12f1028e43080a312f208be45c897104ba220c10a81791086129c4bb417982220d1448240a384ba0444482855307260f3440d803f02f20d5c0518dd90cd219ac05d85c709f61c6c2a680171b7e0a3411782b284bb0444128c3431209093651b826a8483237c03d827d02de0ac20e2c30d06a1044608889588263139c03184fc822325c4088867512ed044600488430262218428688b901f207144a3891f10320d1c1a0888312ee235456582150222090451786930c5e18c41ba837305d23012098c8b9049a23b44bb867512b2142c51087d70e0a1cac3e587130c660024421830d128e247c40c8c8302620c7412882539aba31ba126c9590012210c1268251868e220a126c02912b200244218245126a25dc33a88b9128e247c40c8d6112e109164bc881b068e220c0f78363139600fa11ec6750a16158458f87848477226c1b1881b011a021c047835b148e35120e8c30103a108e61b4832e846718b41198a4512f108de27b8522846718cc31688ed072625e2117c5db0bba271c2a2866a84471e5c05280871a860bf210cc34f13b2191a104c02912f107f61b1807b030107c6014802712f107be44d897912e2084445c8977068225642ea88d5159e0c2c380898713261f440f0896b028a0f6c2c586130c9613fc28a8a3b03c621820a2c48d199e107c0a2810d0809078633a850b0ff1074e4bc8883068e009c42141ad8c9214bc323416382360f841ce4139931a175c310874c80d301442658a7f0a8a032201cc03908be0fca012c11301ea0c2c028875b0eca267411487050d2a0aa41988b1b064204ec09c8163058a23ac01280ad00d202541fb86dd035904b60968e6c83930fdc1d9412d8baa3802067c12d00560e04529843914be196c06781f10b7906be137831c82a30b8c0d78009034a1c044c986910df61e744c3821b061a01442ba85ab14ae162435b80e1191a3124131844b079e0174119822f1b4e0fac39787310e661cb439a85e90b2a11ac1fc868703c23324298836f02a21a3a0d7c0630cb106b6129823c81870f144cb861b018506861c0820880db15d411a806c831f26dc25c418d8aea0f842d78db5150d054e2f88dec828f19bc37e41418b5a08fc57b8264823319bc0e440f181e62c9a03cc5ad0a6901b630f8711066100164818907000a22941a3886f0682230407889c1130e1f4438086910df6085403c89090ffe18b408c88db00da0b74544890511fa051c42885150c9617544478b7703b605042b881ab036205261ab829d06b9050616e848d0281051e002834710de22941a088c101e227043808691042a01b416e8a89120a1bec03c89090c5a046446d89870fa2078c0a384ff0a3e14743258ba30baa10444474147800a0d1c43788a50682230407889c10e021a4410a82dd1512241451d8573028323dc2ff85af155e168a036c079121218b400288a5068e21bc1a088c101e227044c387d10e02264c37d814110a2078c036888f0baa192c27f88fd147623dc2d783e11631050603c89090c5a0014452834710de0d0446080f11382261c3e88703136e0c2c47e821501f2145432585cb0c12123447b85af07c2054c0fc411993d6267403c890901e200144528051068e21bc1a088c10ffe0e045298439169e042411589050b4617842f985a70cc6274c0a0406d93d6267403c890901e200144528051068e21bc1a088c100da078c08c88db0702294c21c8b4f021208ac48285a30bc2169c33181418a4a133c2b8848d080104660d48363095e1ea404681850a3e14743df88ca80f300141a3886f0682230403c88a481e300141a3886f0682230445280f100f3240c4e086fb133a1e7403c866906d22d3c0da890504562c1a03cc5e10be212a4482407186c600fc0ef8b010716021c290815d02f500fe52382ad0cd600b60d58356800b20c4002802d120223dc47e89071206229407a850b1aa22a7c4378765067e1c144c888c0805b001447b883111fa241c48188a504720d24016840108062c3411c88c107c2139407a87ff03321c0c4db84b909fe1454428822312fa13242b6402d84722304185805107c220c427280f5120e154c3fe88f90232335c0cc88ff0e121afc38184d1136e042425c831b04320cc409d851502c60b1405681d2800b00144528051091a20c447e80f5007e0cfc4378d8312060fd410a807107fe23fc26c83250df600b43814071842a12342a78904808301442ba85ab1bde2f8201fc005114a23f4028848d10621ffc4608349061600fc26c88ff120e240c0d789050aea01e453b84650c0e172c2e18041099e043429d8909174618b42ee888f04360c7437e86fb130e11245bd4041891a01e41a48127001a378c667841f00ea13242b8856b0b7607ba01fc0050692230445288fd106203d4028848d0ffe010447f81af00e20a9c01f8a7700f3150426781a10ae100fe30386091bc6003c01f827305b20932038c0f5120624142ba8051008223fc483848d0ffe333c20f805500ea09c41fa8bf50c0e1e9c3f185e10b3a27840848329099e050429289090c5a198a020c48d022601041ed8ccf083e01541fa84428083125c25a8cab0eb601541148b1d13f5) (ReplayFast.packedGroup 6 0x44c08786fb0e020fe43ce86910e76365c47d805d0d11037600780171bed002e00580dc8223002c088405980160162126c00b0499090600582408447002c11141fd801607f20c1c00b030500fe005803e80f7002c03d4071801601c2156c00b05590bae005846485b3002c19942b780160ada16ac00b11bd0b4e0058a7685a3002c3cb41f7801610ea0b9c00b05e1054e0058430828f002c507414580162c92086c00b148d035e0058a36814b002c5a3409f80162dda04ec00b14e5025e005839a8117002c509408580160292029c00b06c61154230808d02ae05cc3cb8b6b056625fc13e80850149013e004878e809b2bc426840438a4a198a00ec5f5072e19b2009c51501f2004c1918703130e26dc3e8801595a2192a009c6170c3a2b12005c14500a6013400a800b0026035c04b809f013a27e4009800b002a04343d687a3068a014402780c90e3e014c643878b04e61dbc00a800b0026013c00e808b1002201c02185010f3e1252086c0150026002c04b809f013a27e438f8053009a1e8c3b78d5101af114c21f404f828a00540058013009e014c0fb843f068a051c3d6404f80160054009871f009e10fc246810c809f0054009800b0f5200a43ac804f0f16014c13980d70edd02062c78080826f163c09b405f82a6017a13bc27700bd0b2e72f805e8403163c10042c58b1e38f2161c45900bd090e121805e857b2f2c02f42b98822017a15bc88d00bd0ad65c4805e8563287402f42ab91ce017a153c82f00bd0a8e656805e8533273c02f428f96b2017a144cbb900bd0a1e5db805e850b2d1402f42739412017a136cb0700bd09ae513805e84cf167c02f425d87fe017a128c5f300bd092e2f5805e848b163c125423b8b46017a11bc5a700bd08ce2f8805e8413163c20241e38b1e17ea0b6c58f0805051e00a801300161e3c00487ff0686051c3f6414b872619a20a2c0150016004c1a181450f5200a44114147902e35443f94145802a002c009824f06861ea401383470fcd0436029804d0849035e04584950f4e1c144e087f2809f014c027884e80fb141403e40a380c62e02045c0a301161ffa051c097013e027400a80a306e200244fc40a386821fda045c33d0fed017e02f8905068a051a02fc97112b2051c02f8347126a028c4bb808b11da18cc45c830d128e247c40c88831c7a183c14386fb0e02261c38986910e4a1f446418c210b621a2a02fc05f12d6051c4bb88b90146022c4768633061a256458a886103c600a40b68a6d1476261c27f8e048147022c4768977028e017c4b588b90ce225e41a388830c1e1bec3818701133a26dc4c98959014612341a0814511aa0dac0ea8109021a10140a540a391060a1c45c814700be25ac4a38819126a38f41f085891632186432185d3096e12c407d80eb01f2135c2d2886112c613a40f1853f01ad022e1048147068e193c02f896b028e022c0f188b912ee206c4418971050e091471e80a303de13fc4928a470e9107be2ea868d15ba2732051c05f12d6051c0f1881b113608ec1b180a3035205ec07b84af030a05745bb877f0a3e11ec465408b83de0eb40458367103600a44bc83a3148e017c4b5814703d6206c5bb8493046624945a186650a7a2d844e341ef875a022c1b388611172051c02f896b103607bc46a8029068e25e44418971050e29143a48dcb0cd227044b181eb060217b43818701124a271c4db899308c623d44ac893501f2135c5d941ef8682051a045c8b912b2051c014897912ee218428a808b113608bc1cf88d5173e0d1c4418971050e07bc71d8e48845f19a4335822f161e0d52117c0170e360d5a045c22f0116051c02f896b103600a44bc8a4703d612242b886651691022e0a3805f12d6206c014897916ea0d1c2ee84870e920c040f5808b01960acc0358226846707ac537422f805225e402f896b028e206c01f81eb0926249411b89b483e30bcc2b141d38a2a28320a3c843028e220c0f8825081bb061406e81fc828f08bc19e814704ba08bc0e988b912ee017c4b588d51322261c3e8895903ee28ec20281e9079608cc4308a050a2a271212ec84312b2099c12e893484cf256442188b904ce0a1c3b3426780be25ac4ac84ff045e074c4bb88430e06261c4db87d11932258c119864b12e2172c2ea848d0c120bfc44d425f930e2ce212ece2b117108be4218905001225620e9c843117203d44ac4179971a26420bac50b144105b614381d2820b0dbc1b68d791441040e08e874c81bb040c08880dd02ae05d4082879700762dc41e6411182da01ea051c0ff020212b202cc365142606fc02c405f92ee256445c80a311da0c344b8825d11060854088890500a2251c319850b063a1bec3818987133a1b0c4db87d10c96174c2e6833d11aa0d141be884309c603d41bf8bab00bd028e0888905068a097444180a3028f24d44b888b9108635444ac40a382222414051836102f20a2408889051036028c1178a1306c205e417b83cd11720cf446a830b028e1824301848305aa271c0ae8358828f25dc0518111120a206c0a385df138e057403d41478222241417b89711172053c2ee85f51136051c4bc417982222414051881b04ba05e41178a1311be32ec44d8b4712f2210c45c8971110608544bb89590cde18b42ea8c72845f206c04d830703ca12445a38dd28147044448288610146)))) (q (q (q (ReplayFast.packedGroup 6 0x64e2ee85db0f89034618b866a816f00ac10380b70b7207141a6819301a219f2235cacf0e02261c4c987d11516162a1f5c9571382233419e88fc87b30d4c12e828907d60e0c2128b311b8d0a260f681dd07b10596144816481930a240644277851209da0b1c28902c5019e144806680bb0a2402e41ad851206b2082c2890209094e144825282330a2408c40258512009209cc28902710e76144839c88d30a2427544658512262a231c2890d150b8614482e0816f0a2405b445f8512156222dc2890b411166144847488ab0a246c244538512385a226c2891331112e144863a88930a24604443f851234da21dc2891abd035614480d487130a241c4443185123042216c2890c7910ae1448c4c88470a2460c4421851230e220ec28918a510661448678882f0a243a2441185121d4a207c2890d11103614486a8812b0a2404a440b85122e4a204c2890e991016144868488070a2454243c987920e0a1ffc84d01f22332005c00b19760ff6043808a87f320a4004888e87e3077404243ef86b20fb60f6801287d7097420f43e5862e31f21eec3530c110a2614488ac87b3021404e82510c0d0f3e1448d6080bb16ac02e406d8c5201b21e5c6290d9d07be10781ee843318cc10c42e185c21c5a051c5ad01450f1631584ec876b189432e433b87260cea1d9c627170d0ebe2a985208757154c1f843a58aa61532009c57100250e6e2b78012872f15b4009438f8ad6004a1c1c573002507ae0f5801283db07b400941d983b2004a0edc1db002507760ee801286f714ec00943798a3a004a1b8c49300250d66247801286a71234009434b8a82004a19fc54300250cd629e8012862f14fc00942f1890e004a14dc51f0025079e0f3801283d307a400940a5814a376416a429984ba08da144c2f110720a6c14c887705e220e419e8289125624ec6a88942851323241788839053221dc144846d08d6014449d80f5031e24fc26c8d350ee21c14565894285e30d041a288c911f2250c014894f053221dc14489c1055f1bec4ce82788533093c1a38343107223e40148027129d0a2614c8289068e21da151c9c117ce12a2144c2890b56250a144c29900a2250c1a08575042a23241448be7159d0a6e47c800912750a6641c893b1286002447c8299068621da14cc00911f203d423588ef067a2322144c46b08de16520e7cded1185066e099800482e708542d580c28207083c0e740c9820610b2057c3f5046d01c614d81728027004c42e80af0532066c47481a91cca22d4028834500e2032213bc9c10e021a4437d899d042a15d40e985ab05e21eba0e9c575042a16b41f087ae833722d41a2890106a621fc1a581d3068223440cd86f512d1074e1a288b500a2074c0648249846608ec33482a7066a0ea20e9c251068a08ec06482d7066502be009885d12aa0d4c41f8009120202bc0e988b5067a06cc16a82af11a209443a882b512bd058e3298a9d01ce058a0e9c0af05320a440098955107e00244808c9f05fe0d4c43f833d116a0f3446880f506d225a43568248815f0a64148801312aa20fc0048901193e0bfc42e835310fe22d419e80f511a2074c4748359079a0da45a78709130202bc4b441d3916a0c2c1a9887f046a014414c82ff13661bec4ce8b4f08720cc41b4896f022632ec4af833f05a9004e45a895506a621fc13b883f0026383c6e78317064e25a40c785ab03a5063e12e80178546005c0264013831e004c4aa8277107e074e4aa835310fe250440889690d6a085402e8316831f004c4aa80f912da074c3708277107e0d4c43f8969055e08543cc832507b61c0c14489b7074a257a009c95501f225b428a835310fe25a410a832500261c0c2c1818e84ef25b41a088d1173e03e4028851504ee0d1406442778df626741a9887f12d209dc2d58279846609e4136427786a621fc38189b712d2085438089930d221bec4ce896d0d1a172c67d835310fe0854185812b128220441f083e900ce09da1adcdd904990d6614c8365048201ec2ee85db1c6d0d4e1a98358819f0c3431980511442058437f87cb133a1c4c4f580ce85330a6445a433b9bb20cec117429986b60a641a088d086b70a6441f8317862e391219dc2d501490a6644b829906750cae22d8455084d0a661b8835b10fe2ca4380869105320da4028890101920ccc195896886e30d1414c436d8aea09ca1adc34705310cb61158236853325a4185883f12da2724380899306d21754196887f1cda261c3e886fb04520c9c4aa86b500122404199896f070218b437e88e91406194442e87b706c2257c14c8ce100990cb619683598686240219fc5f5024617dc2fa814f1b810cee19f81b504560c2c19d802912de0d4c43f8a9104d90d4e1968347107d0cee4808343067509261858249107d0cee44b833f12d20c2c19d8701132625b443f8e6d06a60d1441f435390fe0c2c124c2a912be0a1c124433f8616225c3848981067727244b44333846619a214fc17305a20a7c0ab81fc865b00a44b78323849e009a18bc00912a90c0611986668497092c30142f98cd2199c301876303620434166814507510bde32887b685eb022c1ab42f187d2019a177c0d70cd5065e1c08470815f24041a18e45116a2b2c43f4067846a0c2c0288331169e065c54488fb057602bc033405d846a15d4185805101ea0c7c56488ef1682) (ReplayFast.packedGroup 6 0x8ea069c06309ca16bc1f08407114e1fc44598401092e044c11b8cab045603cc07382810e12263c3c984b10a260e72053c32706d2018c27285af049e0f8400b83f50dde034c0538e270109034e39e873f133a263c3c98225055210ac25a861b01a60992029c34310d20b1c425834510560cf445088bb116222dc2038dd905aa08441e080d707320f0c0298273046609b420081230c0e053c12383af017a03740c24053814a21a441580631142101c0b6805315ca09140c681a3116608141c581f504460a0c5d34211866632ec02981a2836f19bc31684e10a1608440db42df8cde18b43ad875f13d61f443c3865b0c8a15a42f085cb1a790b1e45b88b1068a285c41540658902111403240938aea1adc5dd8595058e2eb42f480930f6a14a420b41e78bda0b7c63e41d9854e08cc301809d05f106e60ec81e6833b06e41c3819c822306f41cb8383067e0442173c375065d067608783b50a5a067216fc66903620e9216cc31708010ace317863108110aa630c849b04cb1acc1ce402b804600ac132429f822611ba13ec421085508062898c26807300e421341fd873e08020edc11d0811068e0d1812b11260fe40fe81da8497138c12541fd834604ac44983f9067a222c12788890fde22645a98d5100ba07f4448424b804a351a110c0251b1907f6028888b10ce068c095818f112622645a98895092e136407a811315960c7c37d822b04522bfc11b41db8686219a083c107059e149433385e11a6616542aa8d688347224c414834710ce222444c83411116068c1a2888f00522704157889e834720a444c8341111622243f78276833f086c0fc41838b9a174c06441818e061c044db89931b5505be20b8d9882cb178411d415b83d6076c04240c38186114a088c359010903fe333866b028a043416d81a281b707ac1ac801281870b9c16f8404816b0d8c07f8ce1021a0e841d181df0a8d023e115810908dd021e2b280b50ac101ee03082e901c100ee1cb838306f60d2c178809f007501c606185cd13021e4c4d3831d1b0e34c40b24053842239b455a80a28077092c150403186be06a40188435087a08843ac808d0bb6060a018c35f00a60a7c038811100620a840ae81fd010e0bd2018c1a9011e06040ad81570eb200ec5b58031056609f422b80cb010901c6029835f0a3601ec0cf82d502de057413e82d90541014e1af805300f601c423082a109ee036c3dd83fd02f5036e038846105420de4029807b12ba13fc0d480e307da22f442384e3118a23641858051124e25d41de83431976221c1b4808b042a029c5218709085501c61af807105fa022c17f847680e3014c03d81a906be0814038836901160e441c6808711b205ec071803b117a1d6407f80db108e2b2437d899d0552259c23d82a105360eac267447b89ee133a029c15d00a60a82038c35f00e209041e640538352056c029875888ef06a4159808d19c21d6223ac4ff1932259a237c05115c5112e1a9838287e30d4c566413988fa04e21f6c10101fe1d62072c0e5122229b20facb3303e90fae45888cd12ba0a8c1e2cc010de90dbe18b84ca86cb17b463e833f03d9079e0f3808486ab11a45da42b981160d5214bc301054e0e920ebc1d707220f320eec1dd0696004a00ec353062e0fbc00e83f1002508fe1318af7047d09ee1b78cee83df0bec30441ed813e18120dec1dd03da02120c9c3710025002e4588051068a0cf41a1883b119a21ec185800b046a064c37d899d0f3a0cc4084811312a6255c6c98bbe832722c41a1887b067a23344e0895682cf0d4c09bc41f084a04dc4a8400b91620cf4466830b068621ec1a2883b00a2064c4ae83ad0016059c37d83ea82cf0e0431c899d13d610e45608a530456254c074c23b0bc2010a005c16711ca22c419e88cd06160d0c43d83451076064c4ae895b12ae19bc10a86fd094e224c42c82ff06ca0ae402c81e5010e0e2c00583cd0f8a0da427c83c502f6254c07180e91595059e47288b1067a2334185834310f60d1441d819312ae0854016892d00c616bc0b386e511f5059e0c988e5005a24b44ad822b047608dc2f08166805b0d0c19e8345031e0d4c1448013070613dc3e08acd0aa2022c1e3802c82cf0d0c43d833d119a22c44ab82150616101c2008cff11620d0c43d8957042a0cf4466830b068a20ec0c9895d17fe16bc0318231045a085431688e500a2202437087dd01c20b7402181d507da0da41c38577035e21644e08afd0e0206cc0de86f3079a10341af86eb112609ec2ea81ef02ce0a5a021c1090652010c26743ed8b5e018c0ea8369035e21644e08afd0e0206cc4c983cd17ae0d7c44941af86c207a41e6419391620d0c43d83ed072a23340c985e1057e08ca0c9c3ed01ae0c1c053834310f60d1441d81930c06172c4ab895b042a06ba1f6c33d119a0d0c43d83330cd2178415fc2a312ad06be0288809121e0da41c9839511ca233413781af0c661bec4c3899d0e261f441bf832f036a0d34325810b057e1444281850f08950e6e115826c8327376423783ed066a064c1cd889287db3764237866b0cce035c2fe83ec88df11d433580d7060e11ba23ac33f013a0214237c3710c110e6e6ec82910b9604a41cd833f013a02141b8833d0c0e23342f082330686255c4d1887a873719ac63e866701ae1f142fe81ed08c20e6a236c6331375)) (q (ReplayFast.packedGroup 6 0x1bcc3758001000e22a418e89870fa200a400141058cea357417183bf0376011410783b90e022b3c53680290805000e33a83b9077e06ec022840d0dd6000422c8159131a000c2018007035a18c41aa843a800f10343758007085210fc51e40038cea01445368633061a12fc0824001808a19d40018001004600841928701130e1bcc3e88a3d131a0412069c83d0012254a047c25d04d6023c11b40b381ea10dc0858ca88153049445d4079804e209a02cc15303ee0eba026c15b002500ce0198053117a00a4452804d116202a441584e5116e22ec45387f106860cf443488a100c604644ce822902c605ac23c80590d7e1b8439f86ef07ea005c45987b715ca14941448012802f018c272801709a208d4084807901a602cc09e40598b5e13941f0898f0f26089402c416b80c616bc27283e11936106c39f898f0f260894154416380c616bc27283e1114e1fc427f85130a2a212c0f4838308f2106c39f898f0f2608941548c430739046603185af09ca0f8445387f10e7a046420d84ff0a2a11e442581e9070503a6312899d13d635d45298439045603a208cc5af09ca0f843ad879101e2016615484b0809b22c4054882b09ca014c45e88bb0c5a22dc01488a5114e1fc433783430a1621a419e82c70b5e06dc450884b03461894026811919760bfc45981b303ca0164451838103420b7c35e87910f96058a09bc629133a1e742cd85990bc230ec55641078c4e0fdc114879d197a0b3a029c0a9105600cc08388b100a6002445241079056041c434802706862292083c033080e043c41588b10012041c452411b85fe068a087c23304e60b643334107867a22840198407105605b4572836f1165036624b83e10b5e15d41fb8627020d02be1af81a281530d0445b88a101520d1445240a9806622c445d8407075a00a445e80a901b2228c319831306d6039c0b6836f1166125c1e580ae81cf0ccc12482d704d903660548033005222f445883e1116200cc20380d90a4a0c5c19f88b308020ab424b84d704e60dc40f583b307061da427f8d6681b319ac1d0810d02b6064a054c033005222f445883e11176101c28584e101b202a429283010cce16a40b685750c52178426588b307ee125c6b4859481b322ec4588675114e1fc44518633086202be1a38868815322ec4588029117a02bc23c84e10a1619d41f0812b163e1c8c3c289ed0aca212c0d980d90346175436d833301520da45cd886881b306a41b180b50f4600fc04681d0815f13841f0823c8157036424e406d8bb60d92019c033114a22c4004882b117600a445e8347068221a4450806d0a1619d4055809b0142339413682ad14f6228a055c033114a22ec03686751162142c004882b06822284455834710d200a445e80ab11460dac53d81750fae1cac1dc82dd056d02ae01988a5116200244158341114222ac1a38869116e00a445e80ab0cce19ac53285e1021a01cc2488233084a12a410484cf0d721e9a055c033114a22ec03686751162142c004882b068222ac1a388b7005222f407380af00e602ac332809909221d8c213860708ba027c2ef40ab8cea228433485e101560d7427d810f174e1754079c38b034502ae2f080990cea2284434816b01e60d5c27d8ba7074a121414c84270b560f6c1c580ab034503ce08785cb0baa068c24880f2821f21a432687cb0f3a12a419940af8a4a142c4508869021a0214334854b035615242f088b306ba0d5c5d3862b09aa05ac087864d0f9608a43ce8d35095202ba087c5cb0baa068c24180f3853a1822073c033114a00a445e80e7021a021433481ab0d4d039e21e806d0066229401488bd01320e9407385cb0bda1d8a073c8ab006622944588009105601cc1a088a1068e21a445b8491056216ac212842707ea09741ed8bbf0aea05c2036c033114a00a445e88ab06a601b406ec5f50c0e0b34334406d91560d4c01988a5116200244158341068e00a445e815b00260e0c18b833f066a30a41958425084e2e9c1048d390556003c1234033915600cc03688bd1bb2029c088833f066a1f04042406d86a622dc45d833d11420d0c43483450c9e01b409b83f5177e1e9c3ce87111aea02c406687911cda068a066c35305fe0f7430385c303c6021e1af81be80db193c1a988b1067a22841a2882b0686063c01682891166228c00983130702087a019c8ab116e22c445d833d11420d0c43483451056229c3f884e30a1601b4459818f0c5200cc45e862d0cde0334084810f099e134429283f5177e1e7c3d287a1134e1e243ef81f30236021c1648526819b19bc31684e3114e1fc40668385070e039c07986bf01b903ce285865e81cf19bc316850b09c61c2438789a70d861e240f9811b0d2e149a066c66f0c5a18a428584730e121c3438589a70da61f7c0f9811b177e32cc58140339bb2093418384910c12181c2e585c30bc2268c25481a30f4e0e2c3888ba70a8a00cc3358109019901b645387f10226125c08c80ef117a212c6ec80a5114618cc189806d06660f0c15b40dd8d2e034e11a8629066211cc18a8385070e108422a8d76819b0da423940a787de0bba026c3691056018c45884e5116e16bc1f084071176229c3f883270c4a029c2ba816d15ca06344598217009a1344066810908e61c244c7879304c9029e1b4882b116e22c445d88a70fe2034c05382db05ae) (ReplayFast.packedGroup 6 0xd1400583e10686101c06483c3013a046c1e3854b03e219b405882330aea0b1405280f50091052e1a1814b067a21aa0a5c87d02960d144134083810637ea0a5c7eb0016048e26f8497044103261a281ff00a603243f28827024620dc15e85ab1bb2093401584911675048e064882700a607fc00585af07c20294119828f043e052c09185cb0fb602c458c8185132a2a4a052c4070149032602981ff001603d40c08d5103f215d42d480c900b507e6119828f043e052c0918c0b01620f940c28c971109060600580f5003a2b2c02582ae803b03d41858875003a2214271850b1bb2093457a84911322185412f8608809703d4477804b00bb085402e40c981ea0c2c6a884e507c21fac43884ab132207e43818181165626dc2e685d300fa0322052c82716c620dc13a8dfb01f21e6c4128705014a29b405841ff80a607fc4b9421791a62a34185884101461b844c0832083ff07fc19e88d283ff0d141a188810016210402881ff16ca085c5b7821f046a088c2418acd029e18242f085f50b96060c22e81111656107c285885719da0fd43cf86190b39088e1a1888103fe2d941a288410016085c5b7821f046a0c2c5468051126605b4572806309ca25845bf8706843f08cc0a742178cd6205419a8545049625820ffc1ff068622020ffc3930162035c1a2824f042e08cc108828f029e181c091800b0b960dc45b7818512e6142c0298a8d165607fa10bc39511a60e4c058831306d22a44384898100a62a344d9421184e60b0c20041f592c2348442041e7887a079a0d3c005067a00141a188d311b2001400581a7068a20b20d3c86b042a04ac6a88767118e1c0c38089b71a8e233c0c781a709220d6a00cc01b003107ce609875b18ad024e3138092809f230446680091059000e001895680330064008804f0f59068e24b857507c2041c12b41058b5a0412001c003120503f61f080fc80cf019c0d140cd819a068a018c031034507b60f681a2816b02d40d1406d80da068a0f7c1ef034500ee01d81a283e30a4419d41498292068a0f2c1f10345078612081a283b70a4411741d194b6068a043c087034504a61488128838717940d141a98352068a0dfccbb034506ee17e81a2813f027c0d141b79602068a04bc097034506b613f81a283430bcc0d1419f8522177a046c08d0345064e1488308831b0a4414641858bb6068a0c1c5dd034505c617d81a282d70d8c0d1416385220d9a0acc6fb133a11ba0a9c57507c21384285830b039a1b6c65187af03c2060a049c3f709aa125c28583e10b5212c43ad87610ebe08a43ce86af13261f441678a61082626fc0f98447012504fe07586c8827b1e6c3b280f9176504961e883d50b31019e1688cb8805708d425482150f4e1c1438886e9159600ac0334095812a0bb208cc6190942126c24c81db03f1041626b83f7198a34745c840918aea0242078c353079102a61a98288812326fc041c1070f21013633a817480930c340cf402f892201cc213402186a60132003c033020a02440548007012204ac12d8255046a08c4193824f15921c0c36186d5136e00bc48d89570042138c4b0813f0276317c5d5818f02162c8422480f1126500be12a8ac90e02264c38189b70d860414048812b04b608c4024800b09c6301c09f813b05160f4c62f8bab0382042c20e840d089215dc35083e90b1600bc2e78082800f041404882550152001c56440a981ea002a003c7030d861bec4f5824f064e08d40928051012204ac12d822b000e255c0108961031e24cc054823b09ca18b42f080430275008608984d90275001e082800b0b5e261c3e886fb13d626741278235024a0144048802104b608ac11d85e1046e0fd4003813d023224dc128862d037a010c07481d501620da40a985ff035e0f3442a835f0a2a01140d1415380260e0c0ee837b013a06bc1bb8608827b27ac0958327031e25941a9802d0c5a0a2400980b10a4a0e043314125820a02440108255046a257407a8ac90df608a409289750b5e24e41a983d90512004c3418966824b1c0c4db86d50d8600844ae8927012204ac12d823504620c9c12784e31562317c5d5813f0276259c590840b031e24e4078c0f107c6157c20a4119925e16bc4b04105812204ac010819a814f25d40148902812308d4010825904aa08ac1558091000a00a4493884700660144185897b159e1bec3818987133a08a44db87250fa208ec4ba82510b5e08dc4ae893907ea0a644b38497014e0d4c0ad80130706149427b855109fe131c150818706520a6c1db8865038603e422d83e9096d029e11880490cea3574678846281230d14422803300a200841158235068a211c12a8327049e18b411d88410bc2094411b800b0b5e0fd441b818f107a02441a981bd005a004c0588525070229b43ec86628123125c316866f0a5613545e4407f9b02004a022c62d0baa192a011c335014d008611a839a800f044c07a84d90885000e0048840800319d46ae820f05c6001c08280010de629b453889b90005001e02282e30cea238c6ae83b902b2083c04882c1000e1f4c380898d0d360c740118311061e2944281850f0a16243c2324007808a083c3798293052a008422885d100fe1a8c34f86a5023222a465880068233230c1a08832800f106431881ac800301141718675077e06ec6ae83b902b2083c082840d080a))) (q (q (ReplayFast.packedGroup 6 0x34002802b0006006433a863309d2261406e87cb0fae02143898c130e0a061c2a48a6d1366183c335820d1b7a009c0118369107604fc1a7402f8c12027c0c386010bc20b740f7824300a6003c006801d000a00bc1a0803d016209bc030804710f60afc466406192e6221415188d6808f014433a804d0c661f2c3eb899d185a1cac62a83b900720dac435403d813e043401f81490cd605ac01e402f830e0b74029800500560d2403c8145005e1f94419883b007202c40a480970cd600f60af871a8073142c33a804d02c21f5c075872b0e0a094c536402f8cea072c00488e31012243c39087230e2626044d3802f10b2025c0588633061a26145188a6d1442143c28180b6805f03b4737402b908a00244ad4013908a013441d400f8132026c006801d000a014c00780130cd600ac6148075018200f400183490c120e7c2e58db7016100ae009866b06d2003404c800f00a6007400284250412133c02d8109066e19d401582dd013e0ee43908723133a26044d381d51b52234a015c4270132182401c8de302860ce2009c02b017e031400984270c0e18242a28de308ba17b4008402b801a0264007805301360074002802b0c0e18242f085cb005e0fd401c8c29007a010400140398072032a01ec099013630a403a8078805f109420f806f1bc500ae0068099001e014c203801d000a0b74182809f01822cac2128427041213241ed805b0cea00bc2f0803d02560d040a680e3143e202443d88cd12ae16ac015403d800601e42ea8172805f19d433482f906d2378c1dc803d0e4605344c089a71b52000a007c233056a0a1412182970252027a006c01d008e0d4c06e800f005e003418b833500260e0c566830501820d24212820904660b2a009c0bf018a10941048284801b0074023835301ba00bc04c800f060219ac0098147017e0f7421284271bc60824267800d066e049a017c085067e03fc009400f808e0d4c06e800f005e021419f8020805f01cc06d8425062e0822007c04706820d1c1a9801d046608ec1998285054e3394123814707520ab4614800f070600bc19583f2808f00740308003003a0014029804700c2043c034824f06920cdc1d3839f016205141b8860f0e02264c37d879d1b6e172c10a857502da014432780651bf620ec0a881ed0bc21994266806d8b5a347a034c06900c200740014069808e014c0288575042a16ac06886690bc201a403680b10c1e1bec380879d132616546fd83f712a501b600e800500c22d94335833500320074029804700c20344334866b067e01a42fa808506e217842d5821501220e0c03681b90106060a048c01d0cd217d4335833f010a0a6c079808382c6076a036c57500a20e0c0dc80bb08ce0f6c2c487910f361e743828595064a0fdc41e80ed10b501a600e8061000a019641b80091259018602380530682043c032806100d22d9406886690cd617842fa8335067e056c0428371070601b41518bd280db08542ba85ad05360a8c04188ce80d30184023810f00ca16b41a0805300a2234c11a80d10cd219ac4b085e10a4a0fdc2cd87a50e860b3c4ab406186d2011c087806502da0d04029801d00d2024403086f500da025430b826f021a07ac1b8838309fe04b446b409596aa295a036c04700a600741a0810f00ca05b403480910bda061417c406198fa0cfc1f285ed0b5a258446983f7061608d409b86fb139a01b40c2837100c21722034c36900d20cd433385f502b6004c1b8810d016209bc04a896111a604144ab40958b5a193c2ba860f0dea1bec1f58107119d02461b4810f0682011c029809105e22f4c37a8b6e812301940878341008e014c048815b028e0b6c303409186d20e0c0098525062e02444b088d3198a135c4ab40918b5a15d410a86f5119e2f4c14d8083919a0ffc07e4065821e0d04095804700a6200c46389330b560f140154047803a0014013804710ea0d1c41b4047821e00740028027008e1b0441d4061835a0212023c01d000a009c0b6804700c20d1c1b7887c80c30dbc41e4047803a00140298047000601761a38880808f15d42d48083004e08742d483e10aea135c1fb81a3020e0244227873d14c2019420940238fca0d1c3f5401d80a6002c1a2805d003a0c1c06b809d0cd60cfc1ad83030466178402380a5004621f46908826804702540fa401d808e01844e1800b00a63764011834500c2011c19e834310d61fac413801d10fa092c442406180ba37640308345067a002c01180c900a50296029833d075a193c05240c98466178402383ad0c9e07fc04a80a5834e235a011c11100460fc204ac5ab00961f940154061849e011c19e88c7019201741198047067a231c11a85e1125e018438686d3095207fa030c345106e0a7c029405d8cd2035c1cc809d038e011c4e18047143219a406b8399013a071c463824f00ba0324108405d8cd20e6404e80531432011c4638345106e200c0ff805d0015011e0238052809325842f18840808f011c0ff8343068a0cf402384070786027408d804911022cac10b404984e608cc2178400808f101c0248401029609cc2d78215075a193c1a28181061608d40908047014a20f424a81c9047e050408b87a7057601843828389034a0252052c049014a052a0c0c345067a01240a5882d014b3544005404986860cf41a2800b009221ac6a8882c8093) (ReplayFast.packedGroup 6 0x1fd4013401b89c219d428583e1163e1e7c02882c50056006c092402b89c219d428583e1163e1e7c2ba80510d6e054c013c3cf10d5008e1a380028027000c1a3800f097610041398019001a1354000800302560b14009850b0346200c43a82770405004e26a893701b22212004c00f002612ec2008273003a001400680190026125c000800f097610041b680230012235c40e8003025609dc1a3888480470c3402886750c66142c4ed4013803a00140008019001a389402687d70e0a004c307800306820d1c43540138032003400e8005009a1f2c4ce850b0c6619d4186800100a2058400984a304f215d44ed4013864e0c3402886330a1601340f987cb0046267462a40018006017400180010616009a000c0130056003c49980190006003400e800512e619d458a800110be02d40b581a90ede0404046803501ee06dc156401380320034007893309c2185c30a801319d625ca009c6170056003c49980190006003400e800501c603e442f802f12c2047c0098973006b00040b581a900b2023407b82ad013e077c035817b0196057424583ae802700ac001800f1266003400e800512e6004c0ab82ad000205ac0db40018cea000434085ad06d20cca009c6750026152c15681df011205f40b580b9000205342d684c904e5004e3358a65021a1a04009402f803203e442f80eb0c2e0074002802b001e24cc001800d0976079c4b98035086600bc01c8001033e16b40ec403982ba02d40b581a9038607da01ac4bb03ce184c30b891b102a0a5c5b785ad0882041c15986fb0dc500be5b684f706d20e7c180810511a500ae00e800501620064006800f1266138448d8815000625cc01180278682234a011c50b009a1f443af84370fae1c1439587cb0e2618cc33a830d06d62b3c0bc83b9077603ec226401b90e208d4461401980060d1c458887b0c9e255c10a8009119a2b3c37d899d07d609e2004c3410007003c006801d000a193c032802b0cea008c00c8009107622c4404890f10f6072c27380630b5a040c013813110b2006c058816b00060f7c1f5807103fa1afc0b4401b803629b2013c01d001222c400c887b042a000a004c01d000a00ac00c8009104e20cc3f2800f001a19d40328053079e000a00cc00f004605b400e8005001a00ac33a80650646014c3f288331076138428581cd007a00bc63e80350cd60da41d1810d073e0b4c027817901c636f407d88250032009c30440198616014424580c7017a00640ae8e5702f604240b5832f0e1226044d38138806b014c00e8005064620ec0078065001a1384015850b039a20cc3f280230cea02c4319830d009a05843e587d70faa03ec389872b0e0a1e2413d8a6d006a05c4013860908f215a42268453023a000a01ac67504f600d2017c01d000a0c8c01e802b001a20ec285800f00ca138433a85250a9600bc16980b1009a1f543c4856108f200e4304403d907620cc011801d000a00340158675001e01940698093000500be01785ed0072007400285450a960064156848b05d500e600e8005064620ec011800d005619d4007802700c900be00e800500560034191883b001e0194011867505f2009e2e586db0005008e00e8005001a00ac33a800f00ca08cc17c82a70602172c292802306460b4c41d860709c2142c23c87cd0c99008e011805f003a0d22011c01d01cd006e3198675061a014437d89870e261e7439287d104f630846ae8a21130a1014207850f0a0610442da857b0b7201b434c80ab06a1000610782e3063a1c044c386910e4a0004134401382d60222008c8c7126624bc089823502b22702007c0130022003c2418491003a0014058810d0035004e029830d00220074002802b0c66003433a800f0906124400d8369028a0d241278323004620cc41d80130a161f2c3eb81610e261cac38280fb01d60ee41dd844d14d9006e5b286690cd600642fa85490109004600784830922003400e8005068e0d040298011003602c41378027010a17d467281e50cd208ec2e58369007a19d4319898504320c643eb81890e0a00e453689f310f5009e3278187054e009c0d886670bc2018401c887b07d6255a013c2a7030e2d94334866b0bc2152403080390f89006e08682ad007e2d9419986690cd605ac2f085490a961dcc0308dc30f8a19d4681401180a60d041a3800f0906124400880b1021a0ab45b2866b014206ac2a4835d00360632008cb2b001a00740028a6d0df6261c4ce87d10022221446b80e504f1004633a817502fe2612007c00d003a00140078011004e02c401783470682014c5958a6d01ba261c04281930fa20a9c30386090bc2172c0308675130900d623e80c2805f0074002800d005619d400880270162000c2ea89850fae1c140d28052804f003c0868333055a19ac2a58209004e00740028b650a920064212841f006a117403b82710c11009e007810d06660ab4335854b04120374008801d068e064c2128195083d0046007802f030a060c013810d055a0ccc33585490a9600441048de3083d009e01785cb00a6003c006801d000a02c40138347068203740428187054e00f401c887b1b6e255a01ec9731b6e221201cc30d00a219d43198047009a142c3e587d702c226743898c130e561c1407d80eb18aa29b401c844d1c0621aa013c0b100a60c3400e802f030606142e58051001e)) (q (ReplayFast.packedGroup 6 0x240058007001e24cc2728063000a00cc19e88d3061600044ba80f500a2000c00b810901be2e1409d80b10d7a02bc4ce823906ad005e00980050012046c26884cf02da0d2c1bd801704ce180c0a7818516dd005e002823b055609445b780f30109003e0098007000a00cc004800b01ea046c19e80510002354410a8939118e2b2437d800f133a27ac31680e9016202bc04381bd079a0da404581b503aa0dc459d80428027001c0198009001603d419e8051002210043e483d7002e004c6a88215118e012c089823704560c7a00bc88110d6048c43a4013800e00cc004833d0016014407a80110f92136420088d312660c2c572811300c60cb43834009800600040cd4005800600040cd800500220024009800d00b60822009c00900660cf40038013002e24cc463804b0015005e19e800511ae004c004801100662cac00380a30dc22604019830b000e002c07a832080270044002888480130014019800b0012003e008800712e622146a889368013002c019833d000a004400380030002063c01688d7016225ec0cb8964800b004400380030002003c0198b2b0266001419e800b01ea1d9c38189b7002625d40048939031e11d400c4013801e00cc0038011165600040018133000a002c3b389870fa21bec114833d0c5a005c2ea8009008a280c27f8019002621d4463885501d207a4058839707060d2c1b8809d011606ba00cc001000604cc00280a90895005e0078033000e00445958001000604cc002800b0ece1c0c4db80f5067a005c499818f06a602a44b086610705005e0008003001e04cc002833d11a60044440862d0066001c595800b0ece261c3e887010d221c0c4db86c30df627ac4ce80f500a2018c2728bf91b4a04ec03e818b12c2042407484cf016214941a5809d002e06d4331822b02c9005e48d88150c5a0da41c28329035e098442f82e51406103c23440138012289449788c705ee11c2007c011001e00ca008c00300020d0c0cd400f80060004007833d0335003e00183491656001c0008011001603d43b386fb0e061c044c3899d0d861a444c987d100260d4c0ee809d07ba181c2e581290b862b340cf81e30102112c078845d01360ae40d981e9084e02c413780550c6611b455f8a03093e219442f8849001e2132009c01302da39b44ba8933102a246c00b88d28023000c1a48007041200340058b2b0ece1c044c98011002721d46fd8880802300447368048801b000c0008166800f000c41d800310820004001884700520014006811b108a00cc1a18827067a20b410a89c10df61c044c3899d0e26264c3e8801d002620940f481bf06d21bd40da81d50456001c15580190d1a2c6427f83e1089620da00cc3690002000c4238029000a00cc19e882d0616211431688330b9618241b882f101161f6c05884e901a9004e00188450002211c014800500660cf44168343104e27044c387d1042a1c044c9801d0e0626dc382800d02360c2c31688330fca145407c8a030b9617341ee883707c216bc09e8119096d003600188450002211c014800500660d0c413833d105a18b459489870fa221042ea800d140607a4412400d80062114000884700520014019833d105a0d0c4138b29130e1f443808993041e175402284ff08962e9441b40098baa0f8407a821b0012363430e86191c723782004c21b0baa1d943b0870513260a946f04003868e000c000800d068a001405380291042221c019830b042a25ec00989c101621bec380836b0c6603944ce87130d2206d40ea834f069a08ac003822d03220a1c155823b12ba259c1288009092e056c01083530c6e0e0c27b857705420b84195805501c1004e1a28005005200cc10a830b00a2000441084070256270437d87030e02261c4ce89b713261f444ae8277011e259c24b80130cea0d4c00d801d003215dc259401d8ba60f9c289812f0b15006e1a28005005200044ae803300a21414318864b0d32172c2ea858107ba292c04f81a101f2008443281b10356074200cc67500a20c2c01489c10df626744b3801d0e02264c3488229042a249c4108407082e1f840b7873707f6131c08a801906e60ca4206826100ae015422f84270d320f6c31f858a803327044c387250e021a4437d899d036a0edc003823101c202b4206401380a20c2c4e086fb133a007424b89870fa21c943808691045208546d686210036004c00c401d822e0b9a00dc5d307ce11aa00cc9271042105c3f0816f0e6e0ee41df83fb06e6131c20683290e31004e6d68927104233c465f87e1087500361a2800c801f0e0431c83ca801b00340008005014e00a44438001000a00a449c895d000a0004014897b0cea00cc4bd892710420f3a006c00300020d1400280a7005220844938939110e16bc0198215001a25ec4e0895d0df61c0c380898707c226744db869113261f443d7858d00f618642bb85790b9617542e9800f04560aac11d823704a210040ad803b09fe12dc07580fb01f2119443284e905360a82007caad04c60dd41b983b108c500360028001005224e419381d307d5002602689b90c1d000e0008345000a0d0401488d88003014c0008019000604ac00780230012200c43a8341042a231c5678277055d00260118019001a000c0098e250a1600740028675001202c4000800f09c20f8458f87090682006c1198279039e) (ReplayFast.packedGroup 5 0x4800d00660d0c19e800500060004005800f0026001c412885f1aa234440258855031e216a003c0030066002c002801709c603d4000833d001a003c0098015003600745648703136e0f4c3618bab0df6267400880510686007c0108019000e17544ba4021800a0004001833d00660034005800f0026005c07a8015003600745648ab11c49007e1b0811b0352075c0f0806706d2022c21581bb003e089a00ec361040a083c0dd811b011607841e6401b8016001400b80330002000c19e800d001e004c2e58019003634444b9401b8b96389400cc00b000a005c271803301ea00540008003067a0034007801300220144285801b00620064316866f00c6354463981f31aca02cc40a820704261c2435f867b175609f200dcb2903f62bd200cc0050016142c00b84e3006603d400a800100060cf4006800f0026004402880310c5a19bc63981f30c8a359410a820704261f2c3eb87d10e121afc40a819d0ebe2eac21583850845005e00280010006211c422866f0016142c19e8033001e00441a18b630dfd00560008003000a0cf4019800d0016003c00980110162005442387e510662114285866f019e083c37f4015816200040018005067a00cc006800b001e004c008805101ea138c0cc86fb0e06267438986c3136e31541be837f1756301c1e9840d081e1b1c21680150702294c1a7810b02a9005600284e301ea066438189b7180e014437d899d06fe261c3e88713000225ec2858ced002a28a410081c50b723192009c3ad105a236401b884d06c202c446b866f02ed00461d6830b04de2cb401b400f801600cc19e800500060004007801306160004002833d0066002c001800f0022004e46c800711ad0046002800100060cf4019800b001e07042718dbd001a0d0c00880ef000e2b9c4b380631272063c02589748023002c002800100060cf4019800f09c6207402d8965004a18d2007c847105a2114185862d0cde2c52006c00b068622141a18003104e00cc0028001110e001e3378134800b00040038011000a00cc004811b001e0d4c1ee85cb030a060c00c800d002e08244428c0b06f6002c066838f01ea004c0584019801e0d4c0028009023602a403f8018802f0014004811b001e0f7401983530c0e17840c181850b9600440018001001a0fd4104804100b62dbc54680cd06f602c41c7801389fe11b2007c00500120cf40198011000e00040058013001e221c440886b10ea0f84272805b0c5a005c42481e9037e0da40288cd706361c243ee8109036a010c268822b0bc205b411d401781ea145410584b8801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723844 : (runProg 6 (evenMask 217) (s1723844,get4 s1723844 0) p1723844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h30 h92 h120 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u122 (R u92 Z3091 92) 122) 124)
  have u116 := (R u124 (R u122 (R u92 Z3093 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3094 92) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1723844 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3913,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z849 65),Z1813,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R Z270 u5 5),(R Z3993 u114 114),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1054,(R Z2035 u56 56),Z3323⟩,⟨⟨Z477,Z4072,Z477,Z477⟩,(R u120 Z1224 120),Z2330,Z3568⟩,⟨Z702,Z1566,Z2547,Z3757⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3937,(R u1 Z36 1),(R u1 Z36 1)⟩,Z891,(R Z1867 u116 116),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z330 71),(R Z4017 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1107,Z2119,Z3373⟩,⟨⟨Z526,Z4094,Z526,Z526⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2376 u106 106) u126 126),Z3614⟩,⟨(R u71 Z736 71),Z1594,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3787⟩⟩,⟨⟨⟨Z87,(R Z3954 u114 114),Z87,Z87⟩,Z947,Z1905,Z3161⟩,⟨⟨(R u71 Z366 71),Z4035,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1143 7),Z2193,Z3434⟩,⟨⟨(R u92 Z575 92),Z4118,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u124 (R u92 Z1430 92) 124),Z2415,Z3654⟩,⟨Z771,(R u92 Z1633 92),Z2722,Z3841⟩⟩,⟨⟨⟨Z160,Z3975,Z160,Z160⟩,(R Z991 u28 28),(R u101 Z1939 101),Z3236⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4054,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1187,Z2234,Z3509⟩,⟨⟨(R Z647 u69 69),(R Z4141 u114 114),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1529,Z2456,Z3712⟩,⟨Z796,Z1726,Z2806,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3921 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z868,Z1819,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z288,(R Z3999 u90 90),Z288,Z288⟩,Z1064,Z2052,Z3328⟩,⟨⟨Z493,Z4078,Z493,Z493⟩,Z1229,Z2340,Z3574⟩,⟨(R u7 Z707 7),Z1577,(R Z2565 u58 58),Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3941,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z916 u90 90) u114 114),(R u37 Z1874 37),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z335 7),(R Z4021 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1121,Z2126,Z3384⟩,⟨⟨Z541,Z4102,Z541,Z541⟩,Z1358,Z2386,Z3618⟩,⟨(R u71 Z745 71),Z1600,Z2650,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3960,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z966,(R u37 Z1910 37),(R (R Z3181 u30 30) u58 58)⟩,⟨⟨(R u71 Z370 71),Z4039,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1149 7),Z2214,Z3445⟩,⟨⟨(R u92 Z586 92),Z4123,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u92 (R Z1441 u90 90) 92),Z2424,Z3661⟩,⟨Z776,(R u92 Z1644 92),(R (R Z2748 u113 113) u125 125),Z3868⟩⟩,⟨⟨⟨Z164,(R Z3981 u90 90),Z164,Z164⟩,(R Z996 u28 28),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z446,Z4058,Z446,Z446⟩,Z1199,Z2276,Z3515⟩,⟨⟨(R Z675 u30 30),(R Z4147 u114 114),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1553,Z2461,Z3718⟩,⟨Z800,Z1732,(R Z2830 u56 56),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3925,(R u65 Z23 65),(R u65 Z23 65)⟩,Z877,Z1837,(R u57 Z2922 57)⟩,⟨⟨(R Z296 u69 69),Z4005,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1076,(R u120 Z2056 120),Z3335⟩,⟨⟨Z500,(R Z4086 u106 106),Z500,Z500⟩,(R u57 Z1245 57),Z2345,Z3579⟩,⟨(R u7 Z716 7),Z1582,Z2606,Z3775⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3945,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,(R u101 Z1890 101),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4025 u90 90) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1126,(R Z2138 u58 58),Z3390⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,(R Z1365 u28 28),Z2395,Z3633⟩,⟨(R u71 Z751 71),Z1615,(R (R Z2668 u56 56) u60 60),Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3965,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z971,(R u37 Z1915 37),Z3221⟩,⟨⟨(R u1 Z392 1),Z4043,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1167 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3456⟩,⟨⟨Z611,Z4131,Z611,Z611⟩,(R Z1472 u30 30),Z2434,Z3668⟩,⟨Z780,(R u37 (R u1 Z1672 1) 37),Z2762,Z3876⟩⟩,⟨⟨⟨Z183,Z3985,Z183,Z183⟩,(R u92 Z1013 92),(R u101 (R u71 Z1988 71) 101),Z3268⟩,⟨⟨Z454,Z4064,Z454,Z454⟩,Z1210,(R u37 Z2291 37),Z3530⟩,⟨⟨Z681,(R Z4153 u114 114),Z681,Z681⟩,Z1557,(R (R Z2486 u108 108) u128 128),Z3724⟩,⟨(R u1 Z814 1),(R (R Z1762 u106 106) u114 114),(R u120 Z2837 120),(R Z3903 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3929,(R u65 Z32 65),(R u65 Z32 65)⟩,Z881,Z1843,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z320 71),(R Z4011 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1102 u30 30),(R u57 Z2070 57),Z3351⟩,⟨⟨Z514,Z4090,Z514,Z514⟩,(R u57 Z1253 57),Z2351,Z3596⟩,⟨(R u7 Z723 7),Z1589,Z2618,Z3782⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3949,(R u65 Z68 65),(R u65 Z68 65)⟩,Z935,(R u101 Z1896 101),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z361 71),(R Z4029 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1135 7),(R Z2143 u58 58),Z3427⟩,⟨⟨(R Z569 u28 28),Z4113,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u92 Z1375 92),Z2408,Z3645⟩,⟨Z765,(R (R Z1628 u28 28) u30 30),(R u37 Z2710 37),Z3824⟩⟩,⟨⟨⟨Z155,(R Z3971 u106 106),Z155,Z155⟩,Z977,(R u101 Z1935 101),Z3232⟩,⟨⟨(R u1 Z405 1),Z4049,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1174 71),Z2227,Z3488⟩,⟨⟨Z629,(R Z4135 u106 106),Z629,Z629⟩,(R Z1497 u125 125),Z2439,Z3701⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),(R Z2776 u56 56),Z3880⟩⟩,⟨⟨⟨Z191,Z3989,Z191,Z191⟩,(R Z1046 u5 5),Z2011,Z3318⟩,⟨⟨Z459,Z4068,Z459,Z459⟩,Z1220,(R u101 Z2311 101),Z3550⟩,⟨⟨Z696,Z4161,Z696,Z696⟩,Z1562,(R u57 Z2497 57),Z3752⟩,⟨(R u1 Z825 1),Z1787,Z2850,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3915,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z859 u89 89) u113 113),Z1814,(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R Z271 u5 5),Z3994,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1056,(R u120 Z2049 120),Z3324⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4073 u114 114),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,(R u120 Z1226 120),Z2332,Z3569⟩,⟨Z703,Z1568,Z2553,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3938,(R u1 Z37 1),(R u1 Z37 1)⟩,Z902,(R (R Z1868 u108 108) u116 116),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z331 71),(R Z4018 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1109,Z2121,Z3375⟩,⟨⟨Z529,(R Z4099 u126 126),Z529,Z529⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2380 u106 106) u126 126),Z3615⟩,⟨(R u71 Z739 71),Z1595,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3789⟩⟩,⟨⟨⟨Z88,Z3955,Z88,Z88⟩,Z950,(R u37 Z1906 37),Z3172⟩,⟨⟨(R u71 Z367 71),Z4036,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1145 7),Z2194,Z3437⟩,⟨⟨(R u92 Z578 92),(R Z4120 u114 114),(R u92 Z578 92),(R u92 Z578 92)⟩,(R u124 (R u92 Z1438 92) 124),Z2418,Z3656⟩,⟨Z772,(R u92 Z1637 92),(R u101 Z2729 101),Z3854⟩⟩,⟨⟨⟨Z161,(R Z3978 u126 126),Z161,Z161⟩,(R Z992 u28 28),(R u101 Z1940 101),Z3237⟩,⟨⟨Z440,Z4055,Z440,Z440⟩,Z1193,Z2236,Z3510⟩,⟨⟨(R Z651 u69 69),Z4142,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1534,Z2457,Z3713⟩,⟨Z797,Z1727,Z2817,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3922 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,Z869,Z1822,(R u57 Z2919 57)⟩,⟨⟨Z289,Z4000,Z289,Z289⟩,Z1067,(R u120 Z2053 120),Z3331⟩,⟨⟨Z496,Z4079,Z496,Z496⟩,(R u57 Z1239 57),Z2341,Z3575⟩,⟨(R u7 Z710 7),Z1579,(R Z2566 u58 58),Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3942 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,(R u37 Z1885 37),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z336 7),(R Z4022 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1123,Z2130,Z3385⟩,⟨⟨Z546,Z4103,Z546,Z546⟩,(R Z1362 u28 28),Z2388,Z3619⟩,⟨(R u71 Z746 71),Z1604,Z2651,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3962 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z968,(R u37 Z1911 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z386,Z4040,Z386,Z386⟩,(R u71 Z1161 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3446⟩,⟨⟨(R u92 Z589 92),(R Z4128 u126 126),(R u92 Z589 92),(R u92 Z589 92)⟩,Z1447,Z2427,Z3663⟩,⟨Z777,(R u92 Z1649 92),Z2753,Z3873⟩⟩,⟨⟨⟨Z178,Z3982,Z178,Z178⟩,(R u92 Z1001 92),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z450,(R Z4059 u114 114),Z450,Z450⟩,(R Z1205 u56 56),(R u37 Z2278 37),Z3519⟩,⟨⟨(R Z678 u30 30),Z4148,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1554,(R (R Z2482 u108 108) u128 128),Z3719⟩,⟨Z802,Z1734,(R u120 Z2833 120),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,Z878,Z1839,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z304 7),(R Z4008 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1097 u30 30),(R u120 Z2057 120),Z3337⟩,⟨⟨Z503,Z4087,Z503,Z503⟩,(R u57 Z1248 57),Z2346,Z3589⟩,⟨(R u7 Z719 7),Z1583,Z2607,Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3946,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,(R u101 Z1891 101),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z342 7),(R Z4026 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1128,(R Z2140 u58 58),Z3417⟩,⟨⟨Z553,(R Z4108 u114 114),Z553,Z553⟩,(R Z1366 u28 28),Z2401,Z3635⟩,⟨Z758,Z1616,Z2700,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3967,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z973,(R u101 Z1932 101),Z3225⟩,⟨⟨(R u1 Z395 1),(R Z4044 u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1169 71),(R (R Z2222 u105 105) u123 123),Z3463⟩,⟨⟨(R Z620 u5 5),(R Z4132 u106 106),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1487,Z2435,Z3670⟩,⟨Z782,(R u37 (R u1 Z1677 1) 37),Z2770,Z3877⟩⟩,⟨⟨⟨Z185,Z3986,Z185,Z185⟩,(R Z1019 u116 116),(R u101 (R u71 Z1997 71) 101),Z3274⟩,⟨⟨Z455,Z4065,Z455,Z455⟩,(R u120 Z1212 120),(R u37 Z2294 37),Z3531⟩,⟨⟨Z682,(R (R Z4156 u114 114) u126 126),Z682,Z682⟩,Z1558,(R (R Z2487 u108 108) u128 128),Z3733⟩,⟨(R u1 Z817 1),(R (R Z1763 u106 106) u114 114),(R u120 Z2839 120),(R Z3904 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3930,(R u65 Z33 65),(R u65 Z33 65)⟩,Z882,Z1844,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z321 71),Z4012,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1103,(R u57 Z2074 57),Z3353⟩,⟨⟨Z515,(R Z4091 u114 114),Z515,Z515⟩,(R u57 Z1254 57),Z2353,Z3610⟩,⟨(R u7 Z725 7),Z1590,Z2619,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3951 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z938,(R u101 Z1898 101),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z4032 u90 90) u126 126),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1137 7),Z2170,Z3430⟩,⟨⟨(R Z570 u28 28),(R Z4114 u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1393 u89 89) u123 123),Z2409,Z3651⟩,⟨Z768,(R (R Z1629 u28 28) u30 30),(R u37 Z2712 37),Z3830⟩⟩,⟨⟨⟨Z156,Z3972,Z156,Z156⟩,Z980,(R u101 Z1936 101),Z3233⟩,⟨⟨(R u65 Z415 65),Z4050,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),Z2228,Z3501⟩,⟨⟨Z631,(R (R Z4138 u106 106) u126 126),Z631,Z631⟩,(R (R Z1498 u89 89) u125 125),Z2442,Z3707⟩,⟨Z791,Z1712,(R u120 Z2783 120),Z3881⟩⟩,⟨⟨⟨Z247,(R Z3990 u106 106),Z247,Z247⟩,(R Z1049 u5 5),Z2022,Z3319⟩,⟨⟨Z460,Z4069,Z460,Z460⟩,(R u120 Z1221 120),(R u101 Z2317 101),Z3563⟩,⟨⟨Z699,(R Z4167 u126 126),Z699,Z699⟩,Z1563,(R u57 Z2499 57),Z3753⟩,⟨(R u1 Z827 1),Z1788,Z2858,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3916,(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,Z1817,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z285,(R Z3997 u126 126),Z285,Z285⟩,Z1058,Z2050,Z3325⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4074,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u120 Z1227 120),Z2335,Z3570⟩,⟨Z704,Z1571,(R Z2562 u58 58),Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3939,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z912 u90 90) u114 114),(R (R Z1869 u108 108) u116 116),(R u57 Z3012 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4019 u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1111,Z2122,Z3380⟩,⟨⟨Z538,(R Z4100 u126 126),Z538,Z538⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2382,Z3616⟩,⟨(R u71 Z740 71),Z1597,(R (R Z2643 u113 113) u116 116),Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3958 u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,(R u37 Z1907 37),(R Z3179 u58 58)⟩,⟨⟨(R u71 Z368 71),Z4037,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1146 7),Z2195,Z3439⟩,⟨⟨(R u92 Z580 92),(R Z4121 u114 114),(R u92 Z580 92),(R u92 Z580 92)⟩,(R u124 (R u92 Z1439 92) 124),Z2420,Z3658⟩,⟨Z774,(R u92 Z1638 92),(R u101 Z2736 101),Z3861⟩⟩,⟨⟨⟨Z162,Z3979,Z162,Z162⟩,(R Z994 u28 28),(R u101 Z1941 101),Z3257⟩,⟨⟨Z443,(R Z4056 u106 106),Z443,Z443⟩,Z1194,Z2238,Z3512⟩,⟨⟨Z652,(R Z4145 u126 126),Z652,Z652⟩,Z1540,Z2458,Z3715⟩,⟨Z798,Z1728,Z2824,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,Z873,Z1828,(R u57 Z2920 57)⟩,⟨⟨Z290,Z4001,Z290,Z290⟩,(R Z1072 u69 69),(R u120 Z2054 120),Z3333⟩,⟨⟨Z497,Z4080,Z497,Z497⟩,(R u57 Z1242 57),Z2342,Z3577⟩,⟨(R u7 Z713 7),Z1580,(R Z2567 u58 58),Z3764⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3943,(R u1 Z45 1),(R u1 Z45 1)⟩,Z919,(R u37 (R Z1888 u5 5) 37),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z339 7),(R Z4023 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1124,Z2132,Z3386⟩,⟨⟨Z547,(R Z4105 u106 106),Z547,Z547⟩,(R Z1363 u28 28),Z2392,Z3620⟩,⟨(R u71 Z748 71),Z1606,Z2657,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3963,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z969,(R u37 Z1912 37),(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z387,(R Z4041 u106 106),Z387,Z387⟩,(R u71 Z1163 71),(R (R Z2218 u105 105) u108 108),Z3449⟩,⟨⟨(R Z594 u108 108),(R Z4129 u126 126),(R Z594 u108 108),(R Z594 u108 108)⟩,(R Z1469 u30 30),Z2430,Z3665⟩,⟨Z778,(R Z1656 u128 128),Z2758,Z3874⟩⟩,⟨⟨⟨Z179,Z3983,Z179,Z179⟩,(R u92 Z1004 92),(R u37 (R u7 Z1973 7) 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z452,Z4060,Z452,Z452⟩,(R Z1206 u56 56),(R u37 Z2281 37),Z3521⟩,⟨⟨Z679,(R Z4151 u126 126),Z679,Z679⟩,Z1555,(R (R Z2484 u108 108) u128 128),Z3721⟩,⟨Z804,Z1735,(R u120 Z2834 120),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3927 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z879,Z1840,(R u57 Z2924 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4009,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1098 u30 30),Z2059,Z3339⟩,⟨⟨Z509,Z4088,Z509,Z509⟩,(R u57 Z1250 57),Z2348,Z3591⟩,⟨(R u7 Z720 7),Z1586,Z2615,Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3947,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,(R u101 Z1892 101),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z343 7),(R Z4027 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1129,(R Z2141 u58 58),Z3424⟩,⟨⟨Z559,Z4109,Z559,Z559⟩,(R u92 Z1372 92),Z2404,Z3642⟩,⟨Z761,Z1626,(R u37 Z2703 37),Z3820⟩⟩,⟨⟨⟨Z141,Z3968,Z141,Z141⟩,Z974,(R u101 Z1933 101),Z3230⟩,⟨⟨(R u1 Z398 1),Z4045,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1171 71),Z2224,Z3467⟩,⟨⟨(R Z621 u5 5),(R Z4133 u106 106),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1495 u89 89) u125 125),Z2437,Z3689⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),Z2771,Z3878⟩⟩,⟨⟨⟨Z186,Z3987,Z186,Z186⟩,Z1023,(R u101 (R u71 Z1999 71) 101),Z3280⟩,⟨⟨Z456,Z4066,Z456,Z456⟩,(R u120 Z1215 120),Z2299,Z3545⟩,⟨⟨Z683,(R Z4157 u114 114),Z683,Z683⟩,Z1559,(R u57 Z2490 57),Z3745⟩,⟨(R u1 Z819 1),Z1765,(R u120 Z2841 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3935 u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z884,Z1851,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z327 71),(R Z4015 u126 126),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1104,Z2086,Z3359⟩,⟨⟨Z519,(R Z4092 u114 114),Z519,Z519⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2359,Z3611⟩,⟨Z728,Z1591,Z2620,Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3952,(R u65 Z70 65),(R u65 Z70 65)⟩,Z940,(R u101 Z1901 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z364 71),(R Z4033 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1139 7),Z2188,Z3432⟩,⟨⟨(R Z571 u28 28),(R Z4115 u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u124 (R u92 Z1427 92) 124),Z2411,Z3652⟩,⟨Z769,(R Z1631 u28 28),(R u37 Z2716 37),Z3833⟩⟩,⟨⟨⟨Z158,Z3973,Z158,Z158⟩,Z982,(R u101 Z1937 101),Z3234⟩,⟨⟨(R u65 Z418 65),Z4051,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1182,Z2230,Z3505⟩,⟨⟨Z635,(R Z4139 u106 106),Z635,Z635⟩,(R (R Z1499 u89 89) u125 125),Z2444,Z3708⟩,⟨Z794,Z1723,(R u120 Z2795 120),Z3882⟩⟩,⟨⟨⟨Z261,Z3991,Z261,Z261⟩,Z1051,Z2029,Z3321⟩,⟨⟨Z461,(R Z4070 u106 106),Z461,Z461⟩,Z1222,(R (R Z2325 u105 105) u125 125),Z3564⟩,⟨Z700,Z1564,(R u57 Z2503 57),Z3754⟩,⟨(R u1 Z830 1),Z1791,(R u120 Z2888 120),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3919,(R u1 Z17 1),(R u1 Z17 1)⟩,Z866,Z1818,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z287,Z3998,Z287,Z287⟩,Z1060,(R u120 Z2051 120),Z3327⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4077 u126 126),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R u120 Z1228 120),Z2339,Z3572⟩,⟨Z705,Z1572,(R Z2563 u58 58),Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3940,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z914 u90 90) u114 114),(R (R Z1870 u108 108) u116 116),(R u57 Z3013 57)⟩,⟨⟨Z334,(R Z4020 u90 90),Z334,Z334⟩,Z1118,Z2124,Z3382⟩,⟨⟨Z540,Z4101,Z540,Z540⟩,Z1341,Z2385,Z3617⟩,⟨(R u71 Z742 71),Z1598,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3959,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z964,(R u37 Z1908 37),(R (R Z3180 u30 30) u58 58)⟩,⟨⟨(R u71 Z369 71),Z4038,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1148 7),Z2196,Z3443⟩,⟨⟨(R u92 Z584 92),Z4122,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u124 (R u92 Z1440 92) 124),Z2421,Z3660⟩,⟨Z775,(R u92 Z1643 92),(R u101 Z2742 101),Z3866⟩⟩,⟨⟨⟨Z163,Z3980,Z163,Z163⟩,(R Z995 u28 28),Z1957,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z444,Z4057,Z444,Z444⟩,Z1196,Z2241,Z3514⟩,⟨⟨Z667,Z4146,Z667,Z667⟩,(R (R Z1552 u90 90) u126 126),Z2460,Z3716⟩,⟨Z799,Z1729,(R Z2829 u56 56),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,Z875,Z1831,(R u57 Z2921 57)⟩,⟨⟨Z293,Z4002,Z293,Z293⟩,(R Z1075 u69 69),Z2055,Z3334⟩,⟨⟨Z499,(R Z4085 u106 106),Z499,Z499⟩,(R u57 Z1244 57),Z2343,Z3578⟩,⟨(R u7 Z714 7),Z1581,Z2594,Z3769⟩⟩,⟨⟨⟨Z61,Z3944,Z61,Z61⟩,Z921,(R u101 Z1889 101),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z340 7),(R Z4024 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1125,Z2135,Z3388⟩,⟨⟨Z548,Z4106,Z548,Z548⟩,(R Z1364 u28 28),Z2394,Z3632⟩,⟨(R u71 Z749 71),Z1614,Z2663,Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3964,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z970,(R u37 Z1913 37),Z3211⟩,⟨⟨(R u1 Z389 1),Z4042,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1165 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3452⟩,⟨⟨Z599,Z4130,Z599,Z599⟩,(R Z1470 u30 30),Z2432,Z3666⟩,⟨Z779,(R u37 (R u1 Z1666 1) 37),Z2760,Z3875⟩⟩,⟨⟨⟨Z180,Z3984,Z180,Z180⟩,(R u92 Z1010 92),(R u37 (R u7 Z1974 7) 37),Z3267⟩,⟨⟨Z453,(R Z4063 u126 126),Z453,Z453⟩,Z1209,(R u37 Z2285 37),Z3524⟩,⟨⟨Z680,Z4152,Z680,Z680⟩,Z1556,(R Z2485 u128 128),Z3722⟩,⟨Z805,Z1751,(R u120 Z2836 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3928 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z880,Z1842,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z319 71),Z4010,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1101 u30 30),(R u57 Z2067 57),Z3341⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,(R u57 Z1251 57),Z2349,Z3593⟩,⟨(R u7 Z722 7),Z1588,Z2616,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3948,(R u65 Z66 65),(R u65 Z66 65)⟩,Z932,(R u101 Z1895 101),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z4028 u90 90) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1132 7),(R Z2142 u58 58),Z3425⟩,⟨⟨(R Z567 u28 28),(R Z4112 u126 126),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 Z1373 92),Z2406,Z3644⟩,⟨Z764,(R (R Z1627 u28 28) u30 30),(R u37 Z2706 37),Z3823⟩⟩,⟨⟨⟨Z153,Z3970,Z153,Z153⟩,Z976,(R u101 Z1934 101),Z3231⟩,⟨⟨(R u1 Z404 1),(R Z4048 u126 126),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u71 Z1172 71),Z2225,Z3469⟩,⟨⟨Z628,(R (R Z4134 u106 106) u114 114),Z628,Z628⟩,(R (R Z1496 u89 89) u125 125),Z2438,Z3696⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z2773,Z3879⟩⟩,⟨⟨⟨Z188,Z3988,Z188,Z188⟩,(R Z1044 u5 5),(R u101 (R u71 Z2000 71) 101),Z3317⟩,⟨⟨Z457,Z4067,Z457,Z457⟩,(R u120 Z1217 120),(R u101 Z2304 101),Z3546⟩,⟨⟨Z691,(R Z4160 u126 126),Z691,Z691⟩,Z1560,(R u57 Z2493 57),Z3746⟩,⟨(R u1 Z823 1),Z1773,Z2847,Z3906⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3936 u126 126),Z35,Z35⟩,Z887,(R (R Z1865 u108 108) u116 116),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z328 71),Z4016,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1105,Z2118,Z3372⟩,⟨⟨Z523,Z4093,Z523,Z523⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2370,Z3613⟩,⟨(R u71 Z733 71),Z1592,Z2639,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3953,(R u65 Z71 65),(R u65 Z71 65)⟩,Z943,(R u101 (R Z1904 u69 69) 101),Z3160⟩,⟨⟨(R u71 Z365 71),Z4034,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1141 7),Z2191,Z3433⟩,⟨⟨(R Z572 u28 28),Z4116,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u124 (R u92 Z1429 92) 124),Z2414,Z3653⟩,⟨Z770,(R (R Z1632 u28 28) u30 30),(R u37 Z2719 37),Z3835⟩⟩,⟨⟨⟨Z159,(R Z3974 u114 114),Z159,Z159⟩,Z989,(R u101 Z1938 101),Z3235⟩,⟨⟨(R u65 Z424 65),Z4053,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1184,Z2232,Z3508⟩,⟨⟨Z637,Z4140,Z637,Z637⟩,Z1528,Z2450,Z3710⟩,⟨Z795,Z1724,(R (R Z2804 u114 114) u126 126),Z3883⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3992,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1053,(R Z2034 u56 56),Z3322⟩,⟨⟨Z467,Z4071,Z467,Z467⟩,(R u120 Z1223 120),Z2329,Z3566⟩,⟨Z701,Z1565,Z2511,Z3756⟩,⟨(R u65 Z843 65),Z1799,(R u120 Z2895 120),Z3910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723844 ok1723844)
