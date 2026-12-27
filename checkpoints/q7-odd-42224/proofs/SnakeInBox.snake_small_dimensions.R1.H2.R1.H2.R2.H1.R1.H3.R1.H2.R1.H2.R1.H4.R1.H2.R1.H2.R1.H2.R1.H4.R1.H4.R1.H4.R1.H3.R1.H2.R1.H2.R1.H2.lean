import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2459842 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1695808) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707655931444491223180) (lf 66526426865689) (lf 70926084087873)) (node (node (lf 2214731785) (lf 138552693194836) (lf 2214731785) (lf 2214731785)) (lf 9224227824150620029082) (lf 15369789603) (lf 3473729)) (node (lf 120409073901723) (lf 55530236715013) (lf 62129722466349) (lf 3219847)) (node (lf 8338730055520019054755) (lf 1712335) (lf 2056371) (lf 13087506460))) (node (node (node (lf 4630618117) (lf 14362894422) (lf 4630618117) (lf 4630618117)) (lf 12819226795) (lf 6376087579) (lf 3547567)) (node (node (lf 1234000593027235859) (lf 131956697071716) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 16980091067) (lf 61029942616103) (lf 3178833)) (node (lf 846764701413228684) (lf 127008023060679) (lf 139104127393965) (lf 10469212167)) (node (lf 15369347237) (lf 8265082710607389065360) (lf 17114833147) (lf 11543273516))) (node (node (node (lf 13745036271621) (lf 117661166649416) (lf 13745036271621) (lf 13745036271621)) (lf 11879686289) (lf 69825498701911) (lf 3473689)) (node (lf 10537312389) (lf 69823350956079) (lf 66528037642343) (lf 3342687)) (node (lf 12819095703) (lf 8560226109437932765320) (lf 140203907735783) (lf 15435874311)) (node (lf 1908901) (lf 118761551708308) (lf 140754468946108) (lf 548918))) (node (node (node (lf 918820095555379332) (lf 15435874383) (lf 918820095555379332) (lf 918820095555379332)) (lf 12684927125) (lf 53332690051161) (lf 3457327)) (node (lf 10330320810210796666888) (lf 70922862583841) (lf 16175145161) (lf 3309935)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 141303419363565) (lf 647192)) (node (lf 1053937981860438178) (lf 9076770979996205891734) (lf 9408965512754617893054) (lf 109963645616186)))) (node (node (node (node (lf 1597573) (lf 15301640256) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 66526426767385) (lf 141304358904033)) (node (node (lf 5436219409) (lf 126458199326806) (lf 5436219409) (lf 5436219409)) (lf 1548349) (lf 8634112179769926238370) (lf 3162439)) (node (lf 981886983952621714) (lf 117111478853765) (lf 139104127639781) (lf 3506557)) (node (lf 1351843) (lf 1712209) (lf 1126035161941164210) (lf 116558702215196))) (node (node (node (lf 13221666949) (lf 15435874371) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 1126021967331868826) (lf 3326217)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 12684992669) (lf 1612349146718330918) (lf 3391829)) (node (lf 2214846487) (lf 1646665) (lf 62129856929895) (lf 12483354682)) (node (lf 30239724199971) (lf 14698586323) (lf 17114816747) (lf 13892943916))) (node (node (node (lf 9731907717) (lf 131954818023496) (lf 9731907717) (lf 9731907717)) (lf 1532083) (lf 105784551419033653416149022) (lf 3277083)) (node (lf 954848892909928580) (lf 69823216705583) (lf 62129454227529) (lf 3490145)) (node (lf 18144022470681) (lf 745551) (lf 8855513644349823500462) (lf 1106040)) (node (lf 1400875) (lf 1761367) (lf 1720445434923434078) (lf 1695798))) (node (node (node (lf 647215) (lf 983119) (lf 647215) (lf 647215)) (lf 170428463505430) (lf 106390194929471083827036192) (lf 3408183)) (node (lf 10330573015638421438472) (lf 96718788228421268288176160) (lf 16040960235) (lf 3457393)) (node (lf 123705863938193) (lf 7315529805) (lf 141303419347121) (lf 15033171992)) (node (lf 26941055131661) (lf 53332287348821) (lf 70927023808609) (lf 117660227125306)))) (node (node (node (node (lf 1597587) (lf 16912449600) (lf 1597587) (lf 1597587)) (lf 7449468971) (lf 123709622493385) (lf 141304157569248)) (node (node (lf 11879456909) (lf 139652339056726) (lf 11879456909) (lf 11879456909)) (lf 33539064438813) (lf 130307766132933) (lf 3375433)) (node (lf 85837127663781805736280084) (lf 125908377182341) (lf 132507057823949) (lf 3408255)) (node (lf 15369281699) (lf 62128917192777) (lf 1024101) (lf 126454307012636))) (node (node (node (lf 188423) (lf 983107) (lf 188423) (lf 188423)) (lf 62126769446959) (lf 53332555767885) (lf 3244303)) (node (node (lf 1220629) (lf 16107110512) (lf 1220629) (lf 1220629)) (lf 1135011022429847708) (lf 8781695141208057757862) (lf 3473751)) (node (lf 86441664369572614550798358) (lf 99135754527523827993837576) (lf 62129856897071) (lf 13422878792)) (node (lf 11745419427) (lf 14698569875) (lf 16846119099) (lf 125355869110316))) (node (node (node (lf 24740957921293) (lf 14227767375) (lf 24740957921293) (lf 24740957921293)) (lf 12550824083) (lf 123710025195679) (lf 3178785)) (node (lf 30238650343447) (lf 140200551866527) (lf 132506789404901) (lf 3359079)) (node (lf 18143888220177) (lf 1679555) (lf 70926084202577) (lf 10469212184)) (node (lf 58827831877675) (lf 12617996333166656798742) (lf 141304358953151) (lf 15435874358))) (node (node (node (lf 1433745) (lf 17046683727) (lf 1433745) (lf 1433745)) (lf 11584834534455803985946) (lf 1153045214564909264) (lf 3359035)) (node (lf 50031738724379) (lf 581699) (lf 16040943787) (lf 3375481)) (node (lf 2617548835) (lf 15906480325) (lf 9445818464106941382832) (lf 983064)) (node (lf 90673421238059478307651620) (lf 66526426882121) (lf 70927023611969) (lf 131953878499386)))) (node (node (node (node (lf 872488965) (lf 1597519) (lf 872488965) (lf 872488965)) (lf 11879702699) (lf 123159866671304) (lf 3285391)) (node (node (lf 14027071633) (lf 15033368672) (lf 14027071633) (lf 14027071633)) (lf 68723839311901) (lf 1044961022799544484) (lf 3539273)) (node (lf 103914654638235) (lf 56630687899719) (lf 132507057627309) (lf 3539327)) (node (lf 1351813) (lf 101553901283135817486237712) (lf 17114783959) (lf 139648446742556))) (node (node (node (lf 1237127) (lf 17047249022) (lf 1237127) (lf 1237127)) (lf 62126769446929) (lf 68725987057693) (lf 3358995)) (node (node (lf 46731190542357) (lf 17046683768) (lf 46731190542357) (lf 46731190542357)) (lf 69823350956091) (lf 1908841) (lf 3244383)) (node (lf 14966595743) (lf 119310502125765) (lf 69826438291503) (lf 14362402902)) (node (lf 1368229) (lf 119311307530437) (lf 141304224768189) (lf 138550008840236))) (node (node (node (lf 112710479126669) (lf 15033172047) (lf 112710479126669) (lf 112710479126669)) (lf 12685041813) (lf 8265145767599913156766) (lf 3309863)) (node (lf 86871553228934) (lf 139650795946142) (lf 15638257865) (lf 3178857)) (node (lf 53328528777233) (lf 1925327) (lf 111225898279995991999184944) (lf 524312)) (node (lf 129204227498147) (lf 122609976631495) (lf 9445881521099734106302) (lf 17046683702))) (node (node (node (lf 1695903) (lf 125358553464916) (lf 1695903) (lf 1695903)) (lf 105016045559963) (lf 9445746397715736690848) (lf 3350935)) (node (lf 102814874558611) (lf 1859779) (lf 62129722712109) (lf 3473785)) (node (lf 11476983971) (lf 663631) (lf 2023635) (lf 10469425180)) (node (lf 103915728511117) (lf 66526963769429) (lf 70926889394241) (lf 548928))))) (node (node (node (node (node (lf 1106053) (lf 14227767360) (lf 1106053) (lf 1106053)) (lf 8707709976289488486540) (lf 66526963769417) (lf 116061638510497148659695712)) (node (node (lf 3288473609) (lf 139652204838996) (lf 3288473609) (lf 3288473609)) (lf 9224227824150619963546) (lf 15772475619) (lf 3506497)) (node (lf 120409073868947) (lf 117111747322053) (lf 68726792233005) (lf 3375485)) (node (lf 1351717) (lf 1695943) (lf 1859795) (lf 109961632350236))) (node (node (node (lf 10000343173) (lf 15033983072) (lf 10000343173) (lf 10000343173)) (lf 16040452267) (lf 14967070875) (lf 3383707)) (node (node (lf 10134659219) (lf 15301804132) (lf 10134659219) (lf 10134659219)) (lf 103916399599773) (lf 57731273252903) (lf 3211601)) (node (lf 846763051944411276) (lf 7896134315035445444742) (lf 8855504637150434525356) (lf 10470088732)) (node (lf 125905692565637) (lf 8855378520966094717072) (lf 16980599019) (lf 13087637548))) (node (node (node (lf 40133852209157) (lf 123158724870216) (lf 40133852209157) (lf 40133852209157)) (lf 16174686381) (lf 53332690001951) (lf 3490073)) (node (lf 117108525670533) (lf 69823350956063) (lf 62129454243913) (lf 3375457)) (node (lf 14966579351) (lf 8560262138234951729288) (lf 140203907735727) (lf 15436144742)) (node (lf 1450121) (lf 972894631594852500) (lf 139105000063164) (lf 1597494))) (node (node (node (lf 918828891648401540) (lf 15436734566) (lf 918828891648401540) (lf 918828891648401540)) (lf 103366039732372) (lf 53332555800657) (lf 3178801)) (node (lf 10330573015638421454868) (lf 11806208975238779502624) (lf 7315742763) (lf 3342703)) (node (lf 53330676293649) (lf 1679437) (lf 132507192107217) (lf 1695768)) (node (lf 1053944579064430763) (lf 9076798002144061472918) (lf 2105473) (lf 12482895930)))) (node (node (node (node (lf 1204359) (lf 15435874368) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 123709622509781) (lf 141304224686305)) (node (node (lf 82209907429036952849055752) (lf 131955757547606) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35738222026797) (lf 1876069) (lf 3211591)) (node (lf 1286173) (lf 125907571875973) (lf 130307900350637) (lf 3539325)) (node (lf 15369281699) (lf 53331750395977) (lf 1024121) (lf 117658213859356))) (node (node (node (lf 13221798021) (lf 15436636262) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 53332555817045) (lf 3178765)) (node (node (lf 12013756563) (lf 15436021862) (lf 12013756563) (lf 12013756563)) (lf 16980091053) (lf 1612345848116068390) (lf 3424597)) (node (lf 4228128799) (lf 57729796874311) (lf 69826572574827) (lf 524295)) (node (lf 56628540137507) (lf 14295916691) (lf 17114816731) (lf 116559775957036))) (node (node (node (lf 13490004101) (lf 13422755912) (lf 13490004101) (lf 13490004101)) (lf 1466531) (lf 105785658223678075989245982) (lf 3391773)) (node (lf 1237015) (lf 69823216705567) (lf 66527500738633) (lf 3514795)) (node (lf 35736342749213) (lf 876623) (lf 9372026984762365821102) (lf 16912449543)) (node (lf 32438747504683) (lf 1540282755513507910) (lf 1720445434923434046) (lf 14227767350))) (node (node (node (lf 9961593105864873607174) (lf 1695864) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 170427993604118) (lf 106390194929469984315408416) (lf 3424567)) (node (lf 1269787) (lf 11806492703664705503264) (lf 15906726115) (lf 3482023)) (node (lf 88521290514576) (lf 5167947789) (lf 9445818464107210014928) (lf 15301640216)) (node (lf 59926672416811) (lf 48934106603545) (lf 70927023808577) (lf 123157785346106)))) (node (node (node (node (lf 1597603) (lf 17046683712) (lf 1597603) (lf 1597603)) (lf 7449468967) (lf 123159866687700) (lf 3195139)) (node (node (lf 10805715081) (lf 125359358771296) (lf 10805715081) (lf 10805715081)) (lf 68723570860077) (lf 130307497435301) (lf 3424585)) (node (lf 85837127663781805736280076) (lf 7822338331541218279556) (lf 132507057823917) (lf 3441023)) (node (lf 1417381) (lf 53331750363153) (lf 1024085) (lf 131951865233436))) (node (node (node (lf 319495) (lf 1597560) (lf 319495) (lf 319495)) (lf 35737416605713) (lf 53332555767837) (lf 3293455)) (node (node (lf 15944596496403) (lf 138554572243056) (lf 15944596496403) (lf 15944596496403)) (lf 1564735) (lf 9076843046387410583718) (lf 3490135)) (node (lf 10805829787) (lf 99135754527527676485877768) (lf 69826572574767) (lf 1105999)) (node (lf 15503515811) (lf 8043744303020015894674) (lf 2072701) (lf 126455380754476))) (node (node (node (lf 24740957888517) (lf 14228774996) (lf 24740957888517) (lf 24740957888517)) (lf 1548467) (lf 140202833862871) (lf 3211559)) (node (lf 47830836387863) (lf 105015844126878) (lf 128108608659657) (lf 3424615)) (node (lf 35736342732825) (lf 1794253) (lf 62129856716849) (lf 11543085080)) (node (lf 10994736874783114616866) (lf 119311441748167) (lf 141304358887615) (lf 16107044918))) (node (node (node (lf 1302663) (lf 17047347326) (lf 1302663) (lf 1302663)) (lf 1414164371881812010) (lf 1013431976446263456) (lf 3391803)) (node (lf 10404368998033204142098) (lf 1614019) (lf 15772442795) (lf 3408249)) (node (lf 2886000675) (lf 13758931085) (lf 9445818463007429755056) (lf 16912449560)) (node (lf 90673421238059478307651596) (lf 48934106505241) (lf 70926889590849) (lf 12483231802)))) (node (node (node (node (lf 1409359877) (lf 1695939) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 1794139) (lf 3293443)) (node (node (lf 14027202705) (lf 138553498501216) (lf 14027202705) (lf 14027202705)) (lf 68723570745373) (lf 1062975421309026468) (lf 3195211)) (node (lf 103914654638229) (lf 98530627489893313900199942) (lf 139104127590605) (lf 3244417)) (node (lf 1876133) (lf 132506252353741) (lf 16577781975) (lf 11543167020))) (node (node (node (lf 1368199) (lf 13422420040) (lf 1368199) (lf 1368199)) (lf 11216124826914795126800) (lf 1826911) (lf 3375385)) (node (node (lf 46730922074117) (lf 139654889193596) (lf 46730922074117) (lf 46730922074117)) (lf 35738356211759) (lf 62129454243941) (lf 3277151)) (node (lf 10671579287) (lf 128107668906183) (lf 110620845065368920025317422) (lf 15033491552)) (node (lf 11208532105) (lf 117112149942421) (lf 141304224653501) (lf 139649520484396))) (node (node (node (lf 95118293049477) (lf 15034081376) (lf 95118293049477) (lf 95118293049477)) (lf 1548453) (lf 9371954918371161129118) (lf 3326247)) (node (lf 117658348609670) (lf 35738356260913) (lf 132506789388489) (lf 3457387)) (node (lf 53330676293661) (lf 1794243) (lf 111225898279995991998988336) (lf 548888)) (node (lf 129205167038635) (lf 9076798002144061571270) (lf 9445881521099733975230) (lf 12482773050))) (node (node (node (lf 1695919) (lf 126458065109076) (lf 1695919) (lf 1695919)) (lf 105015911211163) (lf 1153045214162190496) (lf 3375425)) (node (lf 120407060603027) (lf 1613893) (lf 68726792478765) (lf 3506553)) (node (lf 12013854883) (lf 647239) (lf 2023603) (lf 102265050841116)) (node (lf 130303739076749) (lf 53332287332377) (lf 70926621089889) (lf 1597504))))) (node (node (node (node (node (lf 1204357) (lf 14362001472) (lf 1204357) (lf 1204357)) (lf 8707709974640019669132) (lf 53332287234073) (lf 141304359002353)) (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 9224218816401005428890) (lf 15504007331) (lf 3522881)) (node (lf 837756402579759250) (lf 125907840344261) (lf 132507057873125) (lf 3391869)) (node (lf 55528357404707) (lf 1827023) (lf 1859763) (lf 10469629980))) (node (node (node (lf 10000375941) (lf 15301640259) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 14698569883) (lf 3178761)) (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 139100906021037) (lf 61029808136231) (lf 3244369)) (node (lf 846764701413179532) (lf 8486430125394151096454) (lf 9298240007368015970476) (lf 11543830572)) (node (lf 15369281669) (lf 8855446076609906966672) (lf 16980599003) (lf 109962706092076))) (node (node (node (lf 40133852274697) (lf 125357748158536) (lf 40133852274697) (lf 40133852274697)) (lf 16174686353) (lf 69825498701855) (lf 3522841)) (node (lf 14295474325) (lf 34638576148511) (lf 66527500755017) (lf 3408225)) (node (lf 14966841503) (lf 647245) (lf 140203773485287) (lf 16107233392)) (node (lf 1908913) (lf 117112082825364) (lf 140754468831420) (lf 13422362678))) (node (node (node (lf 647185) (lf 16107044943) (lf 647185) (lf 647185)) (lf 34638307581975) (lf 106390194929471084095537232) (lf 3309873)) (node (lf 10330573011789929414664) (lf 11806492703664705601584) (lf 7449960491) (lf 3375473)) (node (lf 87046200935750735069642768) (lf 5436448837) (lf 132507192074417) (lf 14227767320)) (node (lf 1053944579064422562) (lf 9076798001593970114710) (lf 70927023841345) (lf 13893058618)))) (node (node (node (node (lf 1335431) (lf 16107044928) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 119311441764553) (lf 141304291885280)) (node (node (lf 9731940489) (lf 14362280022) (lf 9731940489) (lf 9731940489)) (lf 35738222026781) (lf 13134568226422339960868) (lf 3227975)) (node (lf 51129237020685) (lf 125908377247941) (lf 139104127639725) (lf 3359103)) (node (lf 11611185315) (lf 62127843418185) (lf 991333) (lf 123155772080156))) (node (node (node (lf 7231862348606289805445) (lf 16107044931) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416622125) (lf 68725987057755) (lf 3162383)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 16980091037) (lf 9076870068535266394310) (lf 3359063)) (node (lf 6375596059) (lf 44535120437257) (lf 62129856929839) (lf 1105984)) (node (lf 56628540203047) (lf 14698602707) (lf 17114816699) (lf 117659287601196))) (node (node (node (lf 1155085) (lf 138551887888456) (lf 1155085) (lf 1155085)) (lf 1466515) (lf 123710025195735) (lf 3440925)) (node (lf 30238247673875) (lf 69823216672815) (lf 66528037642313) (lf 3539297)) (node (lf 35736342749209) (lf 12175328519692063703106) (lf 9372022478413690945710) (lf 16912539772)) (node (lf 32438613270563) (lf 1540282755513507862) (lf 1720445434923302974) (lf 15033172022))) (node (node (node (lf 1187975) (lf 16912449615) (lf 1187975) (lf 1187975)) (lf 1396149973036613654) (lf 123709622460577) (lf 3506487)) (node (lf 32437673631771) (lf 11806492703664571285536) (lf 16846266603) (lf 3506545)) (node (lf 123156108132496) (lf 7315628109) (lf 9445818464107210014896) (lf 15435874328)) (node (lf 33538393350181) (lf 66526963769431) (lf 70927023743073) (lf 125356808634426)))) (node (node (node (node (lf 873787397950718084) (lf 13422362691) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 119311374647496) (lf 3227907)) (node (node (lf 14026940553) (lf 126458870415456) (lf 14026940553) (lf 14026940553)) (lf 35738221912093) (lf 1062977070778040516) (lf 3457353)) (node (lf 85837127663781805736230924) (lf 8412634141899923931268) (lf 139104396091597) (lf 3473791)) (node (lf 11611185285) (lf 62127843385361) (lf 827477) (lf 10469965852))) (node (node (node (lf 581639) (lf 16912449603) (lf 581639) (lf 581639)) (lf 62126769446957) (lf 68725987057741) (lf 3326223)) (node (node (lf 46730922074131) (lf 139654083887216) (lf 46730922074131) (lf 46730922074131)) (lf 35738356244535) (lf 9076870068535266164902) (lf 3539287)) (node (lf 10805829783) (lf 99135754527527676485861384) (lf 69826438324327) (lf 1695879)) (node (lf 15503581351) (lf 1744981) (lf 14020102025498287898684) (lf 131952938975276))) (node (node (node (lf 9887797112474236461060) (lf 14362001487) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1466533) (lf 140202833862815) (lf 3227943)) (node (lf 47832447000599) (lf 139650796044462) (lf 15638257893) (lf 3457383)) (node (lf 53328528777241) (lf 1925325) (lf 62129722695761) (lf 442392)) (node (lf 102816082665643) (lf 122610110881991) (lf 141304358756543) (lf 983094))) (node (node (node (lf 1433735) (lf 117661971955796) (lf 1433735) (lf 1433735)) (lf 1414164371881811994) (lf 1153045214564909216) (lf 3440955)) (node (lf 102815008792731) (lf 1630403) (lf 9224444023324234498218) (lf 3424633)) (node (lf 11476967587) (lf 15906480269) (lf 2056439) (lf 17046683672)) (node (lf 90673421238059478307602444) (lf 66526426882073) (lf 70926889525345) (lf 138550948364346)))) (node (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 6376104027) (lf 3350935)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 12685107373) (lf 1062977070777794724) (lf 3244363)) (node (lf 6936696433977169445004) (lf 98531217785703672605851654) (lf 139104127590573) (lf 196615)) (node (lf 15369281669) (lf 132506252353737) (lf 139654554501334) (lf 102266124582956))) (node (node (node (lf 1630343) (lf 13893173320) (lf 1630343) (lf 1630343)) (lf 11879702701) (lf 53332690034775) (lf 3408153)) (node (lf 10537312403) (lf 35738356211743) (lf 66527500755045) (lf 3293535)) (node (lf 12819095707) (lf 119310502125705) (lf 132507192090855) (lf 15301640199)) (node (lf 1450151) (lf 119311307415701) (lf 140754468946156) (lf 12482723894))) (node (node (node (lf 112711552966797) (lf 15301640271) (lf 112711552966797) (lf 112711552966797)) (lf 1548437) (lf 9371950412022486253726) (lf 3309867)) (node (lf 18143619768329) (lf 35738356260897) (lf 16175145189) (lf 3211631)) (node (lf 35736342700049) (lf 1925315) (lf 111225898279995991730552880) (lf 1597464)) (node (lf 102816082649251) (lf 8191327264458147414166) (lf 9445881521099197104318) (lf 12482797626))) (node (node (node (lf 927837191354318982) (lf 131955623329876) (lf 927837191354318982) (lf 927837191354318982)) (lf 7010609527555859234970) (lf 15504023779) (lf 3408193)) (node (lf 120409073885339) (lf 55530505183301) (lf 62129722662957) (lf 3539321)) (node (lf 15235080355) (lf 778319) (lf 2056419) (lf 10469507100)) (node (lf 6936768500368374268044) (lf 66526426865737) (lf 70926621089857) (lf 13422362688))))) (node (node (node (node (node (lf 1335429) (lf 15033172032) (lf 1335429) (lf 1335429)) (lf 8707709976289488437388) (lf 66526963769369) (lf 141304359002337)) (node (node (lf 3288604689) (lf 125358687682646) (lf 3288604689) (lf 3288604689)) (lf 9224227823600260169882) (lf 15772442787) (lf 3547567)) (node (lf 981871590655615122) (lf 125908377215173) (lf 139104396091627) (lf 3416479)) (node (lf 11611185315) (lf 1958095) (lf 1728691) (lf 13892812828))) (node (node (node (lf 13221601413) (lf 15302418532) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 16846119067) (lf 3227913)) (node (node (lf 12013707411) (lf 139653278580836) (lf 12013707411) (lf 12013707411)) (lf 139100906021021) (lf 1612349146718330950) (lf 3342673)) (node (lf 2214846491) (lf 8486466157489704943750) (lf 1957999) (lf 1105974)) (node (lf 1368103) (lf 14430150867) (lf 16980598971) (lf 11543371820))) (node (node (node (lf 9740205138888510980100) (lf 126457259802696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1080961229026328720) (lf 69825364418591) (lf 3244315)) (node (lf 14295408773) (lf 69823216705591) (lf 66528037642341) (lf 3440993)) (node (lf 1318945) (lf 745549) (lf 140203773452463) (lf 983047)) (node (lf 1044931881714614408) (lf 118761551593620) (lf 2089087) (lf 647222))) (node (node (node (lf 647199) (lf 16107823216) (lf 647199) (lf 647199)) (lf 170428463505446) (lf 106390194929471084095537184) (lf 3359031)) (node (lf 10330573015638421454856) (lf 11806492703664705601568) (lf 1630363545496281130) (lf 3441009)) (node (lf 123705863954589) (lf 6241787981) (lf 141303419347177) (lf 14362001432)) (node (lf 1417261) (lf 1777753) (lf 70927023808625) (lf 116560715481146)))) (node (node (node (node (lf 1335443) (lf 983104) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 123709622509769) (lf 141304291786976)) (node (node (lf 10805715085) (lf 138552827412566) (lf 10805715085) (lf 10805715085)) (lf 68723839311931) (lf 130307497681093) (lf 3342663)) (node (lf 85835946946058649289785356) (lf 117111747289221) (lf 139104396091621) (lf 3383707)) (node (lf 125905692565667) (lf 62128917192781) (lf 991317) (lf 125354795368476))) (node (node (node (lf 73735) (lf 16107724912) (lf 73735) (lf 73735)) (lf 62125695688749) (lf 53332555816989) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 139653412798566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 139100905906333) (lf 9076870068535266394278) (lf 3424599)) (node (lf 6375596055) (lf 99135754527527676485877828) (lf 69826572574823) (lf 1597575)) (node (lf 10847144907794593103878) (lf 14430134419) (lf 16846250171) (lf 123156845821996))) (node (node (node (lf 24740152582149) (lf 139651399532616) (lf 24740152582149) (lf 24740152582149)) (lf 12550824099) (lf 140202833862875) (lf 3490079)) (node (lf 47830433718291) (lf 140200551866543) (lf 13282160193960349040712) (lf 3391845)) (node (lf 53330676293663) (lf 1695949) (lf 1974385) (lf 17046757502)) (node (lf 58826892337187) (lf 1540279456911376406) (lf 14093889002892771967038) (lf 15301640246))) (node (node (node (lf 1302673) (lf 16913129596) (lf 1302673) (lf 1302673)) (lf 1531963) (lf 141302345441441) (lf 3522871)) (node (lf 32437539397651) (lf 565315) (lf 15906726059) (lf 3252619)) (node (lf 1335331) (lf 15906513101) (lf 9445818464107209818288) (lf 16107044888)) (node (lf 59927477755949) (lf 53332287348761) (lf 70927023743041) (lf 126456320278586)))) (node (node (node (node (lf 1089541) (lf 13423370312) (lf 1089541) (lf 1089541)) (lf 91277957943850287122169894) (lf 123159866687688) (lf 3252619)) (node (node (lf 11879587985) (lf 131956428636256) (lf 11879587985) (lf 11879587985)) (lf 68723839311917) (lf 1062977070778040484) (lf 3490121)) (node (lf 88521223397525) (lf 1630279) (lf 139104396091565) (lf 3506559)) (node (lf 15369347237) (lf 62128917192721) (lf 17114783975) (lf 138548935098396))) (node (node (node (lf 1122439) (lf 16913031292) (lf 1122439) (lf 1122439)) (lf 62125695672337) (lf 53332555702301) (lf 3457297)) (node (node (lf 15944596496389) (lf 16912449656) (lf 15944596496389) (lf 15944596496389)) (lf 35738356244511) (lf 9076870067985174806694) (lf 3211615)) (node (lf 12819112095) (lf 114912455614661) (lf 69826438324271) (lf 14228185172)) (node (lf 1035923583015338118) (lf 12544200349672429617172) (lf 141304224768237) (lf 11543707692))) (node (node (node (lf 95118293082253) (lf 14362992726) (lf 95118293082253) (lf 95118293082253)) (lf 1466517) (lf 140202699612375) (lf 3260711)) (node (lf 47832447049751) (lf 139650796044446) (lf 16175145191) (lf 3506535)) (node (lf 35736342732817) (lf 1794255) (lf 111225898279995991999184976) (lf 12482723864)) (node (lf 102815948431523) (lf 135804653084887) (lf 9445881521099734106334) (lf 16912449590))) (node (node (node (lf 1433759) (lf 123159530176596) (lf 1433759) (lf 1433759)) (lf 1414164371814563866) (lf 1153045214564843680) (lf 3522875)) (node (lf 120407194837147) (lf 1728707) (lf 1941613) (lf 3449251)) (node (lf 15235063971) (lf 1062963875027648652) (lf 2023651) (lf 94568469331996)) (node (lf 130303739125901) (lf 53332287332425) (lf 70926889525313) (lf 139650460008506)))) (node (node (node (node (lf 4630585349) (lf 14362001475) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 6241869851) (lf 3449251)) (node (node (lf 1812111379) (lf 126459138850916) (lf 1812111379) (lf 1812111379)) (lf 12685107357) (lf 1892455) (lf 3260747)) (node (lf 846764701413228692) (lf 98531217821735768159698950) (lf 130307497500845) (lf 1105944)) (node (lf 11611185285) (lf 132506252353681) (lf 1693423836756508760) (lf 11543248940))) (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (lf 16174686383) (lf 69825498701915) (lf 3424537)) (node (lf 14295408787) (lf 69823350956087) (lf 57731273498697) (lf 3318163)) (node (lf 14966579355) (lf 8560262142083443769540) (lf 140203907735787) (lf 15301927012)) (node (lf 1908903) (lf 118761551708356) (lf 1153060609606910140) (lf 524342))) (node (node (node (lf 774704907479523460) (lf 15302516836) (lf 774704907479523460) (lf 774704907479523460)) (lf 1351829) (lf 1843297) (lf 3391789)) (node (lf 48930482233367) (lf 70922862583869) (lf 15638241481) (lf 3285391)) (node (lf 53328528744465) (lf 1925339) (lf 111225898279994892218925104) (lf 13422362648)) (node (lf 129205167022243) (lf 9076798002144061571222) (lf 9445881518900173848766) (lf 13087752250))) (node (node (node (lf 1140957193) (lf 14228062292) (lf 1140957193) (lf 1140957193)) (lf 9224227824150620029098) (lf 15772459235) (lf 3440961)) (node (lf 120407194820755) (lf 55531042054213) (lf 68727060930605) (lf 3187075)) (node (lf 15235113123) (lf 909391) (lf 2056403) (lf 10469531676)) (node (lf 8707709976289488486564) (lf 48933972287513) (lf 70926620958785) (lf 647232))))))
set_option maxRecDepth 524288 in
private def p2459842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c186898702761e441838783098a16f42f1859f13c310243a849118b1e1e242c6878f0f021c8c4f0849b0b06120448883c493c304ec3c8858f0f1216343c7858b0f2e1e1c3c0850f0a12146c3c9836109820ea41df83e713bb27742cf413b8b1e1e242c6878f0b161e5c3c3878108fa04ec18881a5018e126c284851b06c2277e1d483c4827704ec4ecc58d03361e3a09dc58d0f1e11f42c5879713b204ec2cf89e1092e143c4ef49e18b1a1e3c26889df8f2627762fe877c93b711f418384d3093127662c787890b1a1e3c2c587970972126424b83070a1e1e0c266879282771c8c3c0813b0b1e1e242c6878f0b161e5c3c383e713b21e2c1fa875093b311f42cd83a70b120efc2d185a5061a0d824ebc19d062212624eac44d075a0f6a4e9c2bf05c927461d483be847f08fc03e49cf8a0a273623f849493970c0c1df49c984720e5c2af49c78502108c2f049c5827a04124e1c4e90a9608a4111827e927317142e085070a2a24e24e0c32112de160c25940818106020417549bf8662021419749bd90fa182c43b46ab8dee1aaa4ddc2c704d126e61838494936f14bc2ab49b58afa170a4d9c32107c926c62408496935f1a6c1a649ad856a09d24d5c19b04c526a614e8280934f0a2c3fa49a5859e0b4403e49a39012143c40649a18c0e267e22985990bb5267616388129337075c142499985660afc4ca8280932f0e9c1e049958b4e16b445d4993888217324c8c13313070a0414281371305263e11e807c931b17e445b498b8b060f024c4c58b1101261e2d189398b4a0d82368c9390da126160eb81fe9307088403e4981855625fe0c6826292fb068428e84968c971c1c325497b83360c1c287849c92f30aac28b85c492ef143c24b4975860e259a4b9c3710b7925c62d085bc92df0c842cd83e092db163c43c496b8b2a228a4b4c577092d259e2c6876a92cb162c3b94963860e12624b0c1fd03fe0dd4030495f843604dc03e495d8b1e1eda367c7070d9d256e0e4828492b3163c45149578a2e16fa4aac3a90781187e30f86c692a7114c4a8c59907bd253e33e865f8e0e197a496c0bf127d1aa6235892d0d51253628e85be88a31144214494b8b1e1dc24a4c5810b85251e0c987b0903b207400a4945833612724a1c73710a601f24a0c39d08f524fe1d580ae8fbf1f7c39480148dbf181c40346578dbe195a47fc8ff05c924f648d86c2927704fc083466f8cde0f3431086b492731c3c3724937858e173249ac0e30ccf199c387863a8a5314c4294893380d60d3431787010d350ee62c183b9093124c617388ed04d124be34186c98d961b22382c705125b1c1c362466b8cd621342c5884a92570e9c1f0492992361b9247fc5cb0e1b23fc38649278c4219ba492c43302b6119a48dc70f0e191b4e36986f70e2524562d385888cd719ac422858d109519ae2f1883d102e19ac425858f107e245448d85770af2066c3af84970ffa12e426e88490b1e20fc2e1828905560ab412e87a50f060f0411a815307ce248e17688e591ca167a490c6f70de9246e40b883d1096163c41f89150cd61f142f1875f1236212430586051086213c3fe840702c20afc26e819b092e11f42e18847123f0a24173891d8cf619fc311861f0cce1c3437a82670b9612842cf491b8ebe205c41e884b0b1e20fc48a866b0f8a178c3fe891b0336181c421840702c2170c14482ab05421e943f08235056a0b8c33f861f0dea167c25c84c1092e11f4423491b909e1d7c40b883d1096163c41f89150cd61f142f187fd057e170c14482ab055a1e943c1823502a60b8c33d86230cce1c3413385cb034e149c297884711d311f426a84ae8cd719ac474883e8cd7205c41e851b0a120d842db851d0f4a143c424891b0ebe0ea43e28731107a205c0cd866b109e166422b842901520f94192847d09aa12642c48311027709341258014815304ec05480d88cd721243fe82350752178c398883d102e171c33580cb0c1e102c22683df07ba166c192491b8ebe1f1442080d50752178c42583f50ffa08d4335884f0c0e210c20b8161078202c406280e30f0618fc14a861f0cfe0bb2335c2bf04d2199c33586230c3e19ec38982eb05ca17340a9828b08761e0c3f080fd0851246631186ad0799245e2978558922b15f42bf85a30b4a16dc1b0830d0936097c1e249138322069400a4911817e031c00a490f874e0f7a486c51d0b85242e15f80d50b9a09a4484c713120f1bdc3354905879a240e38989018dee1aba47fc70f0cf523f61fa884091f70e9c1ed462580d6011c31686ff0c4923e606282628c6b1a3c30ec06b0c3a18d247bc1a7038d23d628981a1092d080e103820302ea0792479c7070e0923c647586f091df1c3c36848ed8cf623ae387866691d3163c425417782ee1222473c2e711cb1bd4471c6f70cfd2386000806b0c261c0431746178002185630b86148d0b188434248df819609a246ec7070d51236e037807105a52366000834d0c2a1bbc34e48d7873e09142b848d58b1a211204ac095038d234e33382688cc701ac11d862d0dfe198a468c58b1099233e0b4816700f90d761ae8014919b03541f783ce919706b429884a89193035c22183cc918f0e3c21b846a918b0fb4203876691870c1c1df48c19182227c26088a09183131c25e88a8917f1fcc3db88b1117b0a2c15a823505c9) (ReplayFast.packedGroup 6 0x14840044a6b8022004c35e4a698b060f6a533c5c10b8a168c2d2852114b9299600980110dfd298e2e085c50b4616942908a61802600443ef4a5f8026004436a473580261cd235dc6bb0891297600980110ded18d6336864f079d0c7e1bd8635063d296e11a855e94af295c3bb828b0ef5296624c849706e20c4a52bc28d052a1e724d7c5970a8a12b24c8c43902b6044247ec2a300ae07f241cc57f07810e7e1cf86090ae51b0630e86c0906f075c34d80129047208c42d48338dfe0fd4374482f8e0e101c37f482b918a22141fa8768904f16c4214482387da215a410c7750812213a40ec81d11fa1d7a40ec3f108121d9a40dc8190ed210244214819880e100c3af481785060f7c2cd83248ff711fc2c447c384a2093c1ad47a386e20f123c0c5b10e6e0a02228c3a90b620404228475d849e0a1225ac587078912c6258857709691cde081835a8e6b0044391473385e60f12397c073132100563a280148e0f1cec38347018e9a1c0237fc71f0dfd1bde3a486f68ddf1c9c37746eb8e5a1baa391c73710391ba639c86e88db71d0c36d46d58e461b52365c73f0d951afe3a786be8d7b1c9435e46b38e621aca387c5a514ad0d8639a83608cf31ccc33c42f5807a0bd2193c383064d0c8e1c18322864b0e0c19246978e6a1a5a18fc37b063d0c761bd831c86370dec18d431f85e20c7a18ec2f106390c6e178831a86c31cbc1b0401380260d82004c00906c100460088360802b20bc00a470790460052380c83700291bfe3ae80148def20cc00a46ef8f860052375c7fb00291ba641080148db720ac00a46d58f020052365c82700291afe41c80148d7b1e8c00a46b3902e005234bc81b002919e640c801486b70d6c00a42f585ea005217bc2f700290d461a8801485e70bcc00a42f985f2005232dc6790cb518a633c862880d71afc03540018d7e000234ac6bf0d79195637786548d1b1bbc34646938e0226ba309c7010c2518b637f862c8d131bfc34446738dee1a4a330c7070ce504c636581308c9f1b2c35946398d961a5a273c6eb09cd085e375821681171bac04546378dd61ba2319c6eb0da918c6375869481431c3c05044e78db6139a10bc661042d04c63278130814318e4050408b8c6e022a035c63300d518b6316806a8c3718c403540018c360002508c03114210d361bf834c94170a54505493985e624e24e1c3871385271e2d889c6932301e44c84625805e1892528c3eb14a1272630089c89383166c4e041b58b2e06d252bc3a90851081628682049303092c4c041af806606ba1ccc379073114ee1bf853a88970df4225444986fa1122023c02f008d0c7e01a831e863b00d418e431b806a0c6a189c2f306250e8e1c083a287430e041d043a587020e9206cc03901b1036e01c80da8a930e1c2a441b7807606da22dc38508b50ece17b83b2862b0bcc18a454b870e152a0bbc2f902ed122617c848888bb0e1422e4459870a1162193c2f5064d0c8e17a83228a9b0e1c2a6432585ea0c9251cc2231471261e2d08986815300e40544a558fde13143f04a538b360c842564a5181aa0f32309c61300011a1e17f83308cef1a1c33b46718e1e19c24afc09712bd263e120898e949f12040c04a4d88a60e7420784708dbb075c13f469b8b5e09fa323c1d903011856120807c85af03cc00086150c8d0b5616b807705a90d361a6853b0d361c0436e4a4b804a07f251dc7e514752926289849c8ca3194403548e98b321782328c62d0dfe19421f1c59b11d10f76289819709390a0e1ee857907c509f6141858104f9291e1fc84010ed129162a08570948707441394a4189ba127251fc4c1099a211a2efc5270b9517761e789dd0de1151e2ef85750bb906d60da8547095d28f606583de945f11f45174a3b8e5201f251cc4f103c128de0ce8496946b061c0eb81fc9467075c0c04a3181f2047a37ac6f50dee1b9a313c6ef0c4d28be2cb854109591abe2cb84850b11187e30f86ae945b15d4515c5150b791ab638786ad079d28a61e283c7074e105a513ca0d11da0b9a512c249053a098a511c0e711c60bb2510c4f70b85287e1d3840d078128762c588ba867b0f7c19e83e49437161c1314a1985ce0ad43fb4a178c8a229a50ac2b505c6284e4768a0c9423034406688e0941f054c3cc4a0d81aa09a24c3c987117118fe37b863e930f16dc502491381aa27a22dbca090b6e1684439883913fa220c4c3874f0afe15f4186849b078a02fc48946458b1a22e2310c6210c89280e11a8a029413168450488b88c5f18bc0354a0b880e08d45004a098b4228142d08873107227f444189870afe15f428d830d0b8a0f14130849a940f0c642534a058b1a229a469c13f0211188e31180d511a5280e2fe8922843308640f14a018bfe056c49149ff8342098a4fec5a113f7163c45c49f989a2125a497c92f08d527de1c8846a93eb0a344f9469d8d3a0d324f9c15305cd27c61fd816101c527be21983f705fe0eda4f6c4d5092d1a7e186849a8c330d3430c869e93d7017410349e98b3e038c37d86438d96190a4f3c57d0b792796185849891c7238c31f4205854a076c10249e38812167a4f0c2bf0bde0b924eec70f0d59244618683be827716343c7819b02761e442c787890b1a1e3c2c5879712220c1c3c184c513c6143c3c989e113b9278e3c087870b161e5c2c787890b1a)) (q (ReplayFast.packedGroup 6 0x2de643585090a3629725bbc86b0a2a141c52e4acb8b4e16c45654b75844208940c04adb8b56166456d4291852209d25b9c3610022004c17b82f50dd2114c2cc80d907c92dc61d880a508512506208894096df0aa447c4b6d885e10fc2334b6b8afe0f125b4c6550c352d9e229859907b52bce2688af296cb14f424184ae93d7090c4f541bb83760d02517c4d1145d2d8e22986090bad2d860b085f905d9274e2f289d296bf199c5064b5d81aa0fcc18c8b0096b7092c12687de927b173449e846696b30f841e04b57818a0f0254aca950b952d5605986169437031450d83c096a70b941768b210576058c4994b5186320f3a299c9dd079514ae299852b126526de1c884c3136d07960ca805b040e07f427781e4969f0e9c461461f8c3e0f2a5a6c4bb0a5e129a503c52f140d159e2e085670b852d2e2e1857d092d2d262408499092e146c1894b47872211a21f0c3e107b6050c05180d8968b29fc175462b923629e22a9c5530b950156316862b00a92d0e19784a711de1a425a0c2c104620baa59fc3a7077d240e18c8902967b120c2c441d3872e074a59dc5730ad608742a6491987de2c6c48c867a8da31b442ae4b3989fa156259bc5a50b81197632e879c8da31b4425346d78dae193c1e549b78bda26da543ca5715b129561e68a8701c51ca639487f30b1616342c787f50fda1f9c0cd80c5017e031c3bd87570fbe120459287f10fb6054c2fe8b3712fa12643ce8a57060e08d43f08a550812248a59bc7f30b1a1fb40cd858b0fea1ca42c787e7017e031c3ef8481164a1fc43ed85fd0eae03143bd815302de02c43ee87e30972137c26a87e10fde10244f4859f0de21bf4477862101d2011402187bd166b232c5084b3382aa038a394c7290fce163c3f94b319236264a596c64f0dad1ca639487f2963b2c7417648e1857a2382594c58307892c8e065843b102d1ca63f2858b0b1a1fd43f68b23055a2a4c39481a503221f7c1d58b28964716343f6858b0fea1dec3ed8b2305120aac3ce8b2d05561e74144819b0eae054c1e283c70b060f9c59284990fe212e45014b2d860e1f840cd8a5503362cb411a87f1164a15f43ab87bd158e10242f1860b0c0a167c3f587f70dfa0afc3428b1a94ab1f842668a550fe211f45924b2f8b0e0f02596c75702a610244918a030bc617ac3f88b2b94122b1a500c40314012c8e0cd87298fca1ca41318b23049a092c284851b0fbe298418889de96532c9c1e285a5061a2982593c3c50926170a592c4dd12ed2c8e1318585049a092c24d831105e52c8615e814f05cd2c7e174855f163b18dc340421f844a089c2ec4179843e05e236ec24f0db92bfe12880f9050129465068aff14a105e60bc81e0847f091411f4b1b8be22b2258cc04311c12c5e09a80d8962b0efc589c3c1162300a418a4b0f83be0602586c0d507ea19bc1364b0b860e2c1c24c4b0988a623ea583c58307852c162e489299252155a581c4410b9123d624088f4960318d41354aff8c9e19b257ec1a50d792bee15480bd04c52be6126824b0ded14a62af8559072e0e3c2944af79212283257ac3b1049a1622579c47d11e90ade094812f08cd049e15b812705cd2bc606080bd0e45049e0938274858b03441624aef8a7e16a42eb4aed8e421dfc4994add88a62b72575c05b02492ba616385ca95cf0b1c13b4ae584c60934125801495c714dc2e54ae1881220fa56fc24d0ddd1cf642e88250e7a24ca56ec40f08e92b6e1d6858895b3054c50149b38b3626ca56bc15d0c352b5624082f895a7120424d4ad18516280a567c15513d10b161628268959b02d446c4acb90de004c00480110e012b260b082e68e6b214c39a4a658b4a168c3b1800914c92b1e28785bc94e32b0c5384ac5873611da561c50f0a36219c009800900220052538c8a110be1454009800914e12abe28b8aae95831ed428787b0957f05844914a658ec6168c2d28a64957b0a340ad82e6957706344f58012957310ac2334ab7806200bc07346df8dbe204a55acab5116a182c44e4ab58c0e181444b4ab386f20dfc2ae436586ce0d941db4ab185560ab43bb4aaf8a3a2282556c9210b3d2aae17b82f90b112aa61bc837d08d1216642c860b10c92a9e409860510192a960a6812f01c50b2e22282ca936b0b2429985ca8caf26d424d46498a4e12ba079c2b505ce19ec4758671123626ec133827304ea2a842e685cb019a03441098173084203cc0d786570c912a8e15c85cc95430ae453c46ed82aa10cc1c886ec953f14bc2e442cb8596173254ec86b0b8a170428385150b4a297254dc30509a6125254cc0eb087610a254bc52f14f22a5649485589527168c28485c28e6b002439a4a91857227d2547c2ad0b8129be4008a6e94bf002452f4a8d8572264a545c4e90a912a260b081530f192a1e4ee863a8ddb1bb42ae4a85895a12cc113854a9207240c1e54a838a4e1562540c2b905ca29fe3868a7887170e4c1c58a728ddb1bb4364846a94fb11f431886370abe157427b8527092a12b417d8a7b862e0cba53cc52f0b9529de30d868d063929860048a6094eb04f40a2842894bb002452e4a6790d629b45334a73887e111449940a1819a0282535c00914d529c600886ca94df004c00880090dd5298e06080bd0ded19763f28a6d14c5074e1c789328003000432e81d294db17042e285a30b4a) (q (ReplayFast.packedGroup 6 0x17ec3b181bb06b220f20ddc86b03760e0e2f68bc083771d8c435885310b617ec03c81bb10ae103441e84cd13c506ee1f3886b10a6216c2fd80790792105c0dd859e870321ac4298381070a11c42088763107a0d642fe880086b321ac42984cd00f2278a1abc6b5124e28320fbc4410cdd01e603c886a821303545d2407b86320fcc06a86ac80f31bf43428853100217f43e481f70fca0ad41a787a900f208ac03d878713ea1d8a03dc19311fa21bc155807b15e2079434b824b177a28ca03cc8530dfa1a1440087c903ee1f941a787a9032623f443782ab056a17f41ab807917b60bac14681470f0e2bc4084811f018a28ca1a7c5fd117907de3e488fd10de0d5c03d8079069e2b2c12482a10b8617041ac8193121a289442f80b107060b6413f82810dba07dc0528107022e1a7a1c1c76310021bf431088fd10de181c1fc885b02c2038c06580d510ae0e0c5ce4387803e18921acc76309ee23f443782a104920d3c56588010f92214c2fe86f90c6e1bf431086850a9e0d643d48523046a066c13180b110c621cc30383f910b6058417580e3056603541c3885690c7214c40087a9046a23f41a78acb0bfa01ec03c83590b8e0b6413f817917aa218c260891697b70ad417241bb90a6130426388630376217a474c16114050e0e429854f07060e1414183a708160f942cc860e870f0e141c388e897b3058c11c82ec96eb00ac18a45ed87060e0426f8b74837713542f6838307020c1c0dd89da97af0c641e54bd589aa17b2411c17104d50306060805b02450fe6411859907f12f4e0c881a5131f0eac17b48678972245a429c86b0b1a217c4c7886707020e1c42984dd0ad5214e4c7886b0b1a217c4338bd317aa27e4431834f06ae0d642c5886f055a297c15087e51002163c42985e30c0a182c439885b05722af433f892109ba12744b4830707f220f4262859e97ab21ac2c6819b10bd2f4e435858b10de263c2e1886b0b1a217c2c5886f10ce15f45e8c19b16490fe642d8383070a0f9c41183f911f6214a5e7c57703012f360c98a2497970ad455e4bc9834228925e3c2b305c92f160ca8207804a081a5e1c1ab0c252f062c6885e97771a4c11682330c5d2dd6183833e946b054c50a499b8b8e0b624c7c35706b2263c4cd8a709467163c429499b8b1a21aa4c7c86f11fb162c4354837819a09aa34fc121024a03e4060869685471984334427d819627a210ec21d0a9501760d98a3280af075c006800713360a8c02b883704fa017407a800d131e28d230ac5a70b81061e0c7851f0d3d015e0068057030e257c10d88fd027a185247ec2a302411d762858bba80af075c006800713360a8c127805d00ae004c4d284870eba16bc09e82d916ea08a40fd84f4830f075c006800713360a8c1278187146a23f402e8013090e1d745ba813d00f92efe290850d00252ef60c68b6e9777147c00949499292098a5dcc8b9113218244584bb7823e048c0478062976b0b1c1334bb3855e14742d285c293370a8c07e85b10f86266a5d8c9fd0b812ebe18884b48ae315c41b7856c975b08840fe4a4583be1d72268c4d114892eae07e812095bf092c56f475d8b5e1d72282c505092d2ea62d880fd05011a6e277869a8ca303141e241658ca20592333c66704d12e0615982b50bb616b43944a33849e12140c38a328c93069c3244a8781fa209a382c1e7150d02d62fc8704814302d405041038016040a5b1c3a717012bee2438afa969300ec01e84b08bdb0e0c1c384b08aa717b42a94aed8bda29e2294cab30a5103ce2f780f29233110448c4a8782162a1a376c3ff0dd90bf617782fc87170df41c5452b86fe14aa0e9c37903a52aee1548aba94e70df453946a987fe1aa2382c2990e09281e0038b4883cb001c0f247858f0a2bb241bc24f106d27ae25d8a068a3314644f54b418bde2d024c8c2991321040e2d881028097137c0254b0f8b322d8a4fcc47d13f12bee1278b0e95e3093457d4a9b88fa2a6a546c5f115192a862f78aa0863f00d418f472f80de1cba561c0c515e12b062848ac2955f2abc56049af890626ba535c7a914d529863f28a6094bb21ac52e4acb8b5e2b2a5adc24916b50c9e01e8326864b00f41924ba796be038a5c3c5f50b692cce06a83ef1665238e1c8832e8f03238c071435f90fe0e9c446410382060944007800506be1e045c38284974b0c6435649299252173a19dc3e506760f7a4f7c4df0929273618384df13990c8e01e83228d53055421986a9017227ba5d1c485036612ba5d0c2490e510e4e17d849886030e4c23442fd85fa0c0446c4b9f88820f2a5cec59510a52e6e11a84fd163f18040b08391163d2e5e20283910bea2e5a5ccc18903320bda382c43902b61c12185c31106152e5e0aa84390e0b11ac38285b4965b2cb41e7430b93ae030c594404b80960c2c1a04539858214e42e543a586de0e925cac18903321afa5c9ca390bc12e462d3824905420a024bbc19b12ed2e3e40182350f552e3640582350f652e2e1638a7897130f041df80bf05e52e1e11081e0970b13bc0f0417b82f62e0e12686ea87d30fa45c1887707de21d25c1c3fb07d622121f4c7650ed20fa43b347f385421fcc15c880e9273143c49c85bf0afa126a5c0c40b07812dfe22785ab0bb52df62c88796935309244d44a5f8f0e297a5bdc3a708162c52540c5ef1501) (ReplayFast.packedGroup 6 0xe5c49782ea847717c4314408187f611ac55c867b0cfa19fc48d88dd0c7e0fec55b8c4d01d20edc1b282ef0101015600c8054803f007c0a7c2bf0113163c3ea401f8d46163c3ca8433129602e43a3883110d205841fd85f1003e0a54625867b0cfa19fc341891b0c96237431f86c9022a0edc0748ab9029e11ac1b5805101030cb4634862c803f1a8c2c787950866252c05c886902c20fec2f8801f1162020438c87110e2e1a1431088dd0d922d0407483b7029e0224042c3f7070d02062c7801f1162183c3db86a30f2a10cc4a580b90e8e20c40b083fb0be2020433f86830c7e1b240748ab9029e11ac63585cb010a14aa040c7950be22a4439485a7129a30a200fc6a30b1e1e54219894b017205841fd85f10a9e020438c87110e2e188446e86c901d2007c1db40818a9e1a8c2c787950866252c05c8747106221a40b083fb0be2020433e867f0d06237431f86c9076e03a455c814f08d602141b28acc8103153c2c786a30f2a10cc4a580b90e8e21a40b083fb0be20bac11d86cd0c4203a4040893d0b961114106866284771e541fd8161086617c40a7874710d208ea566c32d0c591a8e4a58acd0c1e163c43488310e8e22c453387b7046a05841fd85f105d619ec33e867f0d06246c32f863f0d922ae4635866f0b8a1ca427b8c6905161a8a566c58f18e630a2351c1f503e2013c03f81d1039a2b3407445198326301c28c8382815f092405786a1980a098a316c3990d461a843498ae30c5931de2c787468c53111449e401f803e18a263ac0a9162131ce287819b09ba2d2a353c51b0b8518a61fd83b708d603a40428365065a0e6402386290d4d31a62e58c690b9931c633d867f11d618fc13380e9034e00fc0e34c6f81aa07da636c50d03b607fa635c431071e11aa634c4450a55319e23f849698cb14842e14c6391d6246c13385cb0a6a06ba11dc23b0b952eee21f85cc948f101c523876496a72c845dd8b52987315fc2d885af18712f4e18389db17a60f0a472c34f099a2392630c6f112362a825eec47f17b9317e2c7889898bb162c4084c5b854a301a62cc4d50931315e28682a503b608140ff824100c1239e3ca88e7027531562c687ce92ef135c4bb4b1396262cfa61bc7b7186e1ca2629c58b0f2931462c98c4f8b1e22da52dc4c909fa0e4452d497788fa25da0a7c445029d08ee175846b041a08ea044c16305d602242354c4d86fe0df42e74c4b82b60a54173410784fe041c1424c4982b60a641734a8d8be22a32623c8eb123609a4591cb230b9929fe46f896e8ccb1ee4147879c83ef07dc13445538be229fc55e43f787ee21aa083c13d020d08ee044806b0aa6199411d4985831a261251ec57b147931160c881a50ded28f62c38a3d04d1310e0c881a50db53106042846a987f134c61ec47d12f900c6018803304d930ee6058a930afe169461cca33078930de2d38c06986b009c18a4c338492245260ec087183930c615589fe985f0afc15c87bc815f0ebc0574c2d80b62be2318c6310df130ae2c68878985325ac43f4c2792da1654612c58d10fd308e2c688b092db25b44514c21839206021d9c4250765307e2c7887a867f0c1c26d833e983b02242344ab9887e2ae260dc19b183316344494c17831206643754c158b2622da609c58d113d30462c58c0f8b1a2292399c2f70e6530362c5879697d3169c5f44b9f85e22e7c40f4c0b8b861704287860e860305641804c09854a243253bc37b14ed301e2e085c30a2e183a0a7c14f08cd2a3655e870d151930160c481990ded265e0628996980702fc0638aaa815f03e4057405980b204925f7c00900262fba600c5f30bfe226a5ffc5a90b56004a5fec5f30bfa22ca5fdc50b09352fe62d584570bc12fde2d68afe83470c440d1849a97eb16ac22b85d697e70acc1734bf18a3e142c52e4bef80221bfa5f6c2bb04620b925f5c0090022004c3654be9854a16fa41ec0091079026e2b5809b0ad92f9e2d58a3293a3126c28f850b13a229725f2c7fb14652f8e2d086070bad2b862008ae097c317dc4584a69881e13641908a6909652f7e2868a5c97bb142424d4bd58a2229725e0c5a90ff52efe1e0833907892e9630285c0973b2dcc45084cb10912dce26684c710892d3e2d58a3309312c4608f8123026a023c0b64abb875e1622543c40b14662cfa23cc40f08f129b6008800900261c1a519c311061a27de1b0801100260bca4d2c0110026002436d49838a3625c24b9c4810b11257e186851f093924e62a08b0e922f103c5a746b380261aca47ec2af1219233e3028ac6917b0ea452e48738a8601f2437ca090b8121ae30089f690c711f40cb849890bf08d442dc1610c020bb242bc541095d0e161d3838480f301e45df475d80f21d7202bc07900ad214e03c8938907b01e45b9423f80f208fa400c0791575002603c8008802301e400847e580f229b2009c07900251f2603c895e8f5301e44d2478780f2260a03ec07900f91d8e03c88ce8d5f16b412786ae8d5b11f418685890b5e16c452e469f94ce1eda34bc3ad16f119be15386148bdb0efc01483c087f30efc1e0897316210e1620688c28707168c2d28a5c87030eb45434359860e0f1a0ddc7ab121a21e203cc86b146621ac0dd8079107a10441c1407990d6214c266807908121d8a03cc1bb0702178c43580790b3d06ee435885310b6)))) (q (q (ReplayFast.packedGroup 6 0x111201ac0c3024900be01a802f06651a1e48d88eb164626ea32dc5ed1711192615f80d51231005606380bf0029141623f85048c4f169c60445af8c162b1a279c3a916ed12de3568324895300ac17944498afe16bc2d8840f94660efa1ecc9550c162ddc41c85bc87a70aac16b826285e301e42e142cb8b22228a10ec0c7017e1bfa102c4c5097a211208bc199059500ce01a8033095503ce475867112362ed413985cb04261394102853b0cb61b8a06ec58f01b9037e279817f0911037662883b505e2037411a83d881bb171c2a7894b18a21f540a7835705e211243ca81170e52166c15f85ef01e61c6438b8685124e18e445f82eb13762ed417780dd0196037c0d388a3043a14342908a5d089a0eb453483e510960c5c2648686843b064c15685c312920f4c2d185a514c6087440040f38b8e153c4a58c510faa053c1ab82f10892045c394849f0bde0ed44da80f307b32aac3db43d383260ab42e189490b461694531840f174503ce39482bf10d21d1c2f7854f03ce0a2c45f80f30cf6192447586710caa081208bc795055a1d2412485a70c5a170c0f389c307a605a43c380a9022e02ba1e9c2ad07a6301412f8a3087a70ab42d385c3095209242cd826314c612140d98c33096e2bec1ec83d30a460dbc239444985e2127c1ab83c90faa053c22f82bf129617bc313872913ea0a3433d88eb0ce2246c1628275136a173407884490409189e178835718a225ac254c59b08fa13540cd8c330d2e125a023c6b90c4e011a178cc5109521e543ea88ab057e252c43488310bde153c1da82f10e522a8438c8685124e1e0445f89bb176a064c57881ab035a284400b86f71852064c1568a930a3a2ecc5a5840f838a2002178cc510faa053c2548795055a22ac2978357057e17bc2e383b50b4e170c27b862d046a29e438c87150d0a18dc17585590ab6051c17884bb0712212c451840f125e2de2316c7b70c5a2f32254c8ab0faa0afc4a585ef09521ca4550870d13e912a64a5815311560d5c1e487d5057e21a43a38c510bde169c15084a907fe1b4c38c87150d0a249c319878105d62d0411a87b704d2034430e868f15ad1b4e48187d48953252c05c8153115614bc0a788690e8e31442e383b50da608e411882350f6e240c38c87150c4218cc48480e901a20334317861d0d1e12a456bc31b169a243445144a9915620c43a382f100862f0c2544903857e17bc53c46678cce2422369c94b02a60afc2f78b4486af1f5415f894b18a217bc2a783b5111a0354369890306ae1ca44dd88eb0cf622fc555c2ef18510d5e3ca82ad0a9e171c12485a70b86270c1ab8263032630140c480f915fe0a141108b8486af1e5444680d507d6298c0d98aab09b212c418b8357079d2aae19184b109aa25aa481c94b01aa0fac15f8b5f12111b4e44687d5129617bc15f86d311550ece53c88aa815b02b41d945378012004c55542058a6e2ed203fc205004a01fa177c4d51879058e0b182ee80ab00bc02a432d87e2240a177c60105dd057e0af832c80ff0d5462b405580fe0152566c60b15390abe1578a66957317e46244a8d85722a32534c59b14d12ade3008bd8946b0a3451a4a77855e3192153c2a717550a961528c6c94d711f462c4a47806a29da4c2c29d130928de2d08ba490c7135443140c1855203020c3c481030d27ae22f8a4693cf16645fc49b18b322fd249ec24b17790dce1b98c34925f1134239490982a602e4071478182ba08e4175471185321edc394862d17911b4e57b8a788d6714ac06882688d4729e436989ea8d2b146c5354663802200243594653833e2892324c14d15ad14de139851982e606ba218c15d008a288a148caff180907b60cd81ec825b2a5433d86810ce2246c31b82910b9a157c078812d072a0e34295442b84ea0dae075842883db182c0f64313846a2ce2178c8ab065212e425f84c3114622c4305850f05e2279c51b831306aa0e6c59d42f18c16137428789e709290b5e0cf818d0ded0b2e0c4870082af0a540ab823305d108ee17884a683db143c4f38b2482e3064c0c481990d79053e00e8c5e810323ac48d8bb50c92172a00fc191136100762c9814f1296313c34a858f003e060c00e85c70b26053c4a58c4f04c609242c085f102c231dc1fd883115f21f54394801706d60b2c60387b703da0a2c33d868311d619c4364826904ce09d455c8171019a0b5a00ec593029e252c627858f003a198c156872906d60d9200ec23b0162171c00f8593029e252c62785f102c231dc1fd883110d21e54531816f0faa14643db81ed0cf619fc040891b0c7e10ac21880e301d2033400e86130c2e194c34e85cb0a6e318a040c3fb02c217c404041ed82c217c458d81ed05d5146653385190c1d08ee2c7894b029e171c2c9836b047630dc627469585560ab42c787b704760d92331c2a1053a0a7c3dc823b0f2d196653187948c5b1edc3168794803f171c1da801e85970b1448482ca8c7b144c2b9462d80ae298a00fc01f18a118a6325863c8893112434a8658888b1e04175401f803e317a1c3c199031200521b5c43301720ae40b083fb0be202044fa401f803e252c15682a106ca0aac4ae8c2f047710cc05c816107f617c411d43658b1e1e5211dcc4b01030cb434186c902c20fec2f8823b010109de0e48276865b19fc341863f0d92310407442ef8472) (q (ReplayFast.packedGroup 6 0x7420885e50bde22c412e83d88bcb00740a784110faa0d5c1508729055a1e5414482bf0ee20ed43a48a910cf623ac338891b13762ed450682730b9a032c0d3888d06be072421d8b630cb628f41ef8261179d129620884a511860ea45bc89ee8aa703ac21d870e8a6b14d46034539882214d62bf89cb070512de2d382a10b85053e43f814f06ae30a4351887e8727199c06a888c86af00743b888b706ae0e4c44c8903096e1f54324838511190e4e1ab801d0822240c18384a507261edc0d089d087271f5400e835712060c9c45888b7096e10442f2823513a61a0431b8392864f10441ce8327067d1296208858311850c9e1c288c3064e0eac62289da872713fc4618583075631144ed896310ce22aa1c5c30709be066c24c8b0b0aee15f42408c0285af1d2432d85790afe0eac60182d714490d5e60a887e83ef03541f781f6866b216c4a781f0862715fc2d185a505fb17b41df830313ed08ce2c184850cb504b6297831281e7188c4474041959a22c200ec01d0e920e4c3b885c7025a22642f8823306ae0e9c3ea82bf0082228c252819b01e61ca41468a910cf619c448d868704ea1734075843b0e1e2de44a483bd0cad03ce2d38c0a808308cc1ab87d5025a22641c9884b10d21d1c41887710b8e14d439485390f6e064c020879511f216046034041857e10142f88161051a2a4433d867f0d0623ac338891b0ce61b244dd8bb504e617342e58b6d019a05cc10784e501e60bf41c58001118e13243598041066914e629a872906ae1f5415f801d074e04b444c85f1109621a43a388310ee20a2c4da867b0cfe1a0448d86730c6e173452d843f01e514d61ab8233025a0e4c00e85c70b4e14e429a8c070f6d14e63ca80c518ea02ba29ac1e70faa0afc425812d113217c462586810c6e296c45882490726169c11987d5057e1dc4425812d113210140b08a9d0b86159c5bb85690206301413180b118e1129633a8794846704b444c85f10726007415087f305560ab439487b70f2a08cc1ab83a7189619ec475891b0faa2ed44dd85cd0b96069c065843b0a4e0f8c45583250aa60f94458857717a10d5e096814f10fd08ce1c982ad0f2a0aac3db82a10e521fcc1448771109604b444c84050be2058443487471062228c625867b0cfe1a0434186730c6e1b245b68a5b0faa03ce48d85f10b961734475840501e62ed44dd84bf0a72129429a81ab019a29a2096c393003a0f243a4812d159a22c406e887f06be102c1df8233152628cc226870f0152205a119c01d07920e4c0968acd116203741af887f08162d5c3ca83bf16f60dc42e185a70e520ae42f7877113ea08cc33d412d872604b42f788b103da04b42f18393003a30a42058a42825b0e4c156879505421ca43f9801d07921d243b889f50cf60d5c43f835f081604b21abc35707261a8e06e86ac86af007461483a708160e4c156879505421ca43f9877113ea19ec00e82338e9204b634387d4803b08cc394812d0b8e22341c9835711320074546887f0f2a0ab433ac0c518750d5e1c9812d0d462b34458835710fe19d43db851d034224344a48657077a103a33ac3930d462b3445885ef04661ca415c888d0ee20a2c11a867505c91a8e1c9812d0d4617bc356c1ed11611a8e3b88393055a1e540a9828904661ca415c888d05ce19d633d86230fa908ce09685c70726169c1198c0b05420e4a119c3930b4e04b43b882a1159a22c41ab85ef10fe189c2e187b716f208d40818c4510021e540a98a12825b212c3b8888d07e604b444c87710d5a1f52096c39310961dc444683f310d21d1c41886a30e520ae4096860b159a25e414482ad0f6e1e540a987d501aa2854506822d0466241c33686750c8609cc13a80e701c60734076809f163104b61c98c290d461ca415c888d0ee222c42f7812d0faa2834475867b13ea22fc3ca819314ce031450d88f908de2be425a8027024904b615c884b114613242f783930e8e20c43b8828905560ab43db8795046a13f40a9812d05d11a8e1c988a310961dc444685a705422b3445883570bde21fc2e187d5057e1a8c4558a870f6e08d4509814702a61e54555c0c51002047c07c8c04950f0a84124874903260174286852104c6297406380bf06b5284e44687710faa0afc50982ea94d30e2c17e832e8d4717bc3514a43874e2d8c5bd83bf04ba0dc42e2440f8afe168c2d2840e9217142439a43939206212c3ea890b0792305443f835f057e22dc25b85e50e921d1c418819b136a19ec33f88eb123619cc2e685cb0876149c1348c4704ce032c1f3840b034e084c44c83e311560c9429a8a79094a12841f2838b11620cbc2bb84dd072527561f280a9085126d63b88b1b05ce22640a98795125f102c5ab490b8faa0afc3b888b7120612dc2f2884b111a066c60a887f12161edc311867b05ce051c0a98795123303145b782a915d62be2485c87f0ee221a415f84b701aa066c1f985e50e8e242c50684470cd219b447589070cc2193c33d8713079e0b9c17285cb0632054c0ae8235045a1e5403588010dc21ca4521853a900309244004711818e02fc37b44b7851e0a5c388444588160e9c59f84b70889240e16588b690030a7c47c470d86e60f12371c3190da7035431a8268888b112422246ad857e31ba24ac51109291a5e06380bf0e0d11161d389d50ff62a1a199c0d502a6) (ReplayFast.packedGroup 6 0x11dc2b1836e87470eb422b89d486df0dbc1d140a18c120284544878d00521e542ff88e68143163c05044c3958229c428388a081431824320889901ea0ed4614802918a2053c4fe864d1162178c0b082e70d061b2463586810c6e19ec47587d50e8e20c44348749055a066c261884b09be170c5bc851d0f6e196433a888d0b32028233aca0d0fa9028620d8671075a02bc214872901d602a407d80a104e20f944a881d1039a0ce446c8499002e2b5232cc457141a2232261c19b02c20ab40a789fd00520ed41948391168e10ec2e1890d09ee1edc11a8b1f0ab612e42618527140e22ac32c859708fa29ac13185e114b206d40138249024a192609b82d28c8331440a786488c13053c62886070c920d922c9c58d0f1d13c63048a4c88f318241ce845308f111ae2f98be085bb114c3a482dc85bf17cc2fb87490f2a2234458845305bb2c3c29f822905a61d8c09e8ac514ba0eb4214426d841e09b207ac40107f6226202ac055111e17cc4464055933e01544c68898805300a40a789fa81132d1c02284f080ab178c4cf8c008053015401482490112164a025c7eb056a1f32014cc510052015407a82b305be0b74320858f0cea053c4fe82890f2a0a3414a87290f6e2e442f88795086602e41f583b50faa2ccc0c9863b0c7e098c4ee86c7014a032446683f708d60c5c614866b0712012a33ac58f0ccb0a243ca8899052a181c34f4641829e27f42c786298f2a22c414686050cc90106020889881eb163c07a843d8e520ad43ea42db83f603ec09140f5829e0acc02a828918a227f42f288b10e8e20c41f4889900520fac1e482dd05b60b7c1da8b9117ee2ea405680f50b2e1f5445582bd01aa1a840588a5513e2170c510843d0c822de431b88a3097614a22f2c605153900a602a8089005209242c9c5930e5100a604480550052164e14682b50ef100a6044814f0566164c02a8c510bca0b6c16f858f0047053c4fe8289076a1ca45c8827f0be202a4302888d11321e544588599052a1edc0ed81d5032619d413180a501920a4401480230bc2149c2a486ed109626cc19084d90c5119d625c85991162064c13180a501920a4401480230bc2152443188a30992212c4d983210c5310941a0838106de170a044c0890e52015462882890b1e0acc0a789fd04922ea41da85ef8b862de461445e593fa181c4d086490cea1e2c14687e889e31b042254085856a1f5a02ac08500aa3142041c0830c4901562c7805487a702c45e641f389e2088c2a440558bde053c4fe83eb0566179435185e30c0e1f5444c82b505760af4394824917220a8413f80eb03920f4c3ca8bf7175201540ef86590d4101563ca816110d2297425b836314ee13dc3db885f046a19f4511865f00aa07ca07ac2a1049209fc619817f01e90f4e0b080b9121218a408840f58542092413f8b9117ee2ea407a8a6308b20f4c5c946a3829e27f43ea82b50ccb17c4394438186c20e022f7c7d511620ad42f787288c9b0ab451b4649855a2ec22f2c0d50fa90fa63038bb0810b0214044c2b501110e060088536810b164c15983b50bca021420083fb0e5222dc1c0867507d10e064d08898815f115c1c040858e5202142c7888c810b1994042816118bd02163248c510b261794332858f05662e4405480eb11321f5443482bb057a02bc05c843302221934325863f0d5619f436280e9076e2adc04240af90d20924150827f03921e543168ba9015e217c11a80b10cb219f433f81df0026288432f863f06c607cc02a80e88ccb164c2f286650ceb223c30385f08ccb164c2f282b3133e181c627411188660442324c6490caf163c45846498e5216542c986490bde2292324c19b18a2181415088528be30a842e045ef854228da2f2c5a10b5a1fd22b4c8310e8e21a452e8363126514e630485db0bb211544394291884624ea02cc249053e0a0407a827f1752042c44c8749052207740ef80130ec6016403e453583262bc2252c19304c50a4612485390a6a129414887948a730a7c3ca45358b5a22e2252c65904c5081e14e89a9014a03240b8820688c3182c30a41b1836206021d9c18904c50e0e3328297134d0d5e00580030dfd0c0e0a7887905af163400e414f8b1e0072096cc11003b053c00e812d11460c1c1ab8385111a0b5c252889885af1f5415f81f70ee10986029826704d206b40d58a10825b0d5c0a78261003a1dc43ea82bf025a22642f881f7111a103459f83030706170c2e085c70c1e15a42b38b770a6a1edc1da835f078202c40b08997017e1e5414a8c4b180a19f4325867b12361734638843b08c21c3c0758110825b0d5c0a78261003a14e42e184110b8e04b41d98795052a0a343db87290a1a14841248a5d05ae1144003818d03ae1b741ecc2d900e208f44b043b394362d5c1d58c04825b0d5c130814f003a14e42e085e3159a22c42e184110faa0afc3b883b5025a1edc286852114ba0ea45ab879502a60b9c33d88eb1236188c1ec83b2825b0d5c130814f003a14e42e085e3159a22c420887d5057e1dc41da823513c219ec34088eb0c6e04b4455862307b322341af8a7e825b12ec09642618faa0d5c150872905120afc3b8814f076a1d2400e83d9113217c43248b1b111a0d7c33d840d0782196c47586711236098412c89bb176a09cc2e680cb034e072421d81810aee0f7a1ecc357029e))) (q (ReplayFast.packedGroup 6 0x1f423b8093038e069c58040b9803221fc19380bb1156066c26e85050192016415980b8817728bc49c83228173212c00c87d5014a21fc24f8325022222341f986230c7619ec07382e3007e08ac0e3821f036d0166125801f0902144445e858880ab105c1fc404f863218d2010c04f0b42006443f87b700aa0164144828b0e52031412480bb0d421cbc010816c81171684467405980aa22640b0801910fe1f542d08a8f018a0ab42f186050b8622c427b885f046a19f4340865f0c6e02e4394843d142a22341af8997078a10344258b1f14b612e4451830b16f2123c57c8ada80ab16843038a8e809f01543db87d5116e006443f845f00b21ca416582b5052e17e40b082e70cf623ac506888d0b3219c413a80eb04e6072c0e681d100320d7c33e88f30d0221fc41888690e8e053445884ff046a2e1c21a842d058a09a41c281d30d3a24cc066884b0c2e0114027808a829b066c062874909ba1414185819515f2162424082f911be24fa02cc0c5053e09244008c0501f22c4449f405580b21edc44c81c3116e058c00c887f02160314165801910fe22dc39487d50bc6051c235894110960b84052829702ba053426e819b0a0a065402a83c9141a0fcc19186690cda28bc330864f115609cc13a831903a2072c07583d1084207520b1c01902c621fa0e1c0190faa226405288b70f6e0a5c43f805902ba05340e18729056a09a433488eb0cc223cc33d827304ea0b9445f81d1039607ac07585b5083e164445180c503ab066c26e8505032a15a41d4844f0851070e00c887f00b2058e0a380ba8223102c58440bb853e2aaa02cc0bb0f6e016445b846b1132058c14b8111120501562f182df00a9044600c887f018a1ca43ea82b5014a11ac0cd83270a0a065408885770af212641348a330cd2113c330842a832b15f42bf85ab092e1e8c52e4111909600643ea8729056a029423585e30216032416e82df064628341f98a2f0cda22ac07ac64f16a103263a485d916fe14e429f824517aa0e7a05dc0590e520e0c00c87d511320ad4052893081730a7c1248801030630140f880f912b5029643f80cb01aa22341af840b12a5016600c887f0b8e1d242d6829f018a200402c8c050f52008607c80228033163c00c802080ff071400f404980fe01242ec40a18eba126a03fc05b175a0792024c05b03ca088c0fe402987ca1ce200cc58f0031008e091808f023d006602480a1003200a405c87950cca0fec3ea839300321e541468729052a1edc0c982890492098c03f814f13fa1d241da80230f520904052852114ba0eb422b8b71104e032413d8a4a814b16640c9824904c601fc2df8bc5130a175406483af014630cc4a8833b13660f9419c849d0911008e2cc83c900321994144814f13fa1e5414a87b7056e22c4300828d0e52092422f83b5172209fc01180a50522075411585e10a92081c19085210746297205cc0a100920ca4434814f00320a2401483e90bca226407a88b10faa058430080b9111a03545068a510cda23ac22186430cf627c407382eb0f0202ec08840b981420064144810b0092053c4fe859901721edc3168193055e29dc0ca85d50b86143452e83ad085202a409e833d06760b4c11281c2832b29dc0c985990bca065452e85c3075a115c1d189e708520c840548a8b067a0cec11381c3847a071a0cac50d0b8502e60a780a100320a244fe83b505161ca405785ee8093053c05089fd00320a2405c872905161edc486896a805b064c57c825700b6012401681c303ca01dc0b681248173028442583ff029e27f400c8289076a1f540ca87950cca054c05c82950866117c3db8419056e22c41c8860107ee1aa436688a30c420bbc484832501960a64599888c853300641448795052a1edc0a789fd0cca0adc458860107221aa4451894d0532175414142b78c0a255a14cc599079200643ca82950f6e064c124828904c601fc332845f04de053c4fe83b50b822e4431485e3015202941c8802302be0324354822b14ba2f1428d88a2832b0924050884b029e27f400c828900520ed408583e90c9a18b444c88b1046a05841c8860105d61a0431b8a5b1146066c51082630abe298c25c8a0682bf0eb422b83de8143028445b411184621892050c0470031012602481950059011e14c8297051e18b439440198b1e0062010c14f117100660a788b90b1e006405085e30172054c014814f0faa0b9c33e867f0d06192c46e863f0d920adc4588c510c0e03d444c890901d224942198b3302be0444097811510d60edc210844b0042011a15bc6051829058e26e82ca8033163c0508479113210cc07a80b902a600a40a783eb07921964458860102c60b9c33e867f0d06192c31f86c90222045448480e910d6119c15b80190842011c2254659814230541f5814f13fa042c07fc5990b8225c45bb89b1075a115c2a184290bb609e44e280ff05a519261f2833b064911e605084790b1e0fae01483eb0fa911e60a78c5113fa0dbc0a789fd0be10dbe1b7897082832684229859917c608a457789391456196432482d308f2050419283e50b0e0eb41c04659945616642298aef13420f24168883d075a10a413c85c087d722341f580d50ccd190619283a28ae30e6c2a084d70ae2151c3e4847686df16644d0845306de04dc5f1860984520b4a1b7c5991342114c56e88db17c6) (q (ReplayFast.packedGroup 6 0x9d4075809f0b8602de2908bde814b0aac06380bf05e21bda04fc4570e1d00b62cc82ab032618144588607113221fc2d08795132e29dc5b7890d0b860f9c206802d1146143442582fb14ba13241c8832f062e0e8a02cc7d50556064c2d081e7179a20043168249018e02fc59986f7111a01740eb8599050a041c026c0a902be0e8c2068324800322dc00c887f00420134000819300b20b2a026c01910fe051c0a98795008f064c48c4001807e008405c87d5116e178c00c887f0326011c173867b0cfa19fc47586710c9623cc31f80a5113218441218001009a223406a83ef01c501362cc83a70099000600c887f10621d1c0f380b1144a1ca413a8273013e07240708795087202dc2da826709c605cc1078000809b064c066872904e607240708795087204542da804d09ee0802070c2a916de30b40fe40cd83261d240f3862d019203ac4c840a58bc6006402382e70cf623ac3ea80a504d21f52064c29d049228942c4828502fe300a05cc7d5003221fc0108193013901561f78898807f008401f85a100930aac2e0403f804200fc02488b708d61f54446801910fe064c02380550af615d45b7879502a6289c04ec2b3056a1ca414e8a250dba1c4202ac01910fe22dc023819308d61f5444680d50e9201540a9893105660ad439485ad053a092451286dd1805015645b80550595020e0c985ad0492289402e8c0280a713840cb83071491012601088b70596006443f80470326090c28984dd00a601644b480b902a6012201fc03f004101662be85ab0b522fc4519849a807f22dc3ea8019007e22c423582cb003221fc02381930b321d2402a815300b22264041884b081a0e2c04ac4df0b0a258a041c43902a6006443f80470e922e5c20284f710d61b343428b61157208ac15a87290b5a09245128985180501662cc8019014a114c5c0893080ab064c43f879500922dbc57c81c5061500fe43f803f0596014e121819315e6144c26e849d0ada257c00f8573060e150c0db8095074101260c981e70f2a18b41548b6f0b02012457c40419466125201fc3c900b213c404e8324804300fc01087b70f2a010414a80551132217c34086370cfe18fc33e865f0cf627744758601046a054c3ea88690b42014c44680d507de2ccc50a88c9144602c405b87290542092413181830336228c27e8a5b066a07d40e4805104fe1894159826c80a71f5402a8899052a217c34086370cfa1b3c33d88ef11d6180400c887f106221a43a383a70b32033445184fd14b6212c20680e1115612ec46589c900a602c405b80b307860bec2468185166a0322029c8690106014a070c40d0b320e9c1908b5880a70a5442f86810c6e180452d84fd0cfe18fc33e864b0cf623bc47582350976157c46589c900a5020e00c887f052a217c34086370c02296c425840d09fa0e9c33e864b0cf623bc475823502a620c4434874701960344495896f062e22ac25d8529095627242178082819b006443f85a1070a166400c887f074e0f2414a889910be1a0c364867f0c7e1a0430081530faa20c443487470b8e212c202886b118e10bc06680b114520c341888af90b121fec23e864114b903363008405168e08d407480e3154a022402180cd08960aec35c86b70c2e1a4c0d481cf0a5a085a064c8e104d1014e0a9829501c2038c231811500a6189405ac2bd04d1020e13282610229015611a85a10c0e170415086070faa1684394836f146a2232020c5a1003221fc45886050b821e54020845f0faa21a415080b501161ca4446805506520fbc06a8153146a0ad411682690cda190c59980e7016e020c22180ed0261015630285a10b7a13cc02a40b58c0a168407f40419162181400c887f0faa20c43a385a10b66171c44c8041014a16f40a08b77111a0ea4227842901d602d405dc2a10e5102d60a98295146a0ad4134866911d6192c330867b04e20b9c0e681e90c06043c38d80b716a900fe45b803f059502762a085970e92114c4d88aef0ae2297202cc87f111a0d7c2058b66807f008400c887f0f6e1e5414a8153116e1f5441888690e921d1c0cd803f09ee13fc27d85031162032426e850513f217e424e801f092e22ac1888a330dee161420d809d017e044434e8b5304c619ec33f82b111d618fc39b893f0196038c13580b70356185a01fc7b7052a054c3ea801910fe20c443487490e8e00fc2fb823505da19ec33e88eb11e616d421c8899014a09a415d82bd056a1ca41248059109602d41f9888d0b32111205ac153052a0bb433f863f0cfa197c33d88eb1446038c2188043016604343178613104607d202cc411071500fe0cd87b7052a054c3ea801910fe21a445884dd019217e421c85b50e061c2c38486850c421b2455c82ed16420acc15d82b504561ca41248111016a119c21d810900b216642cb888d1156035459980e7016e00fc0e381a716ba020a02cc2490a0a02ec3a480590bc228e42b08287093a0c4439b8a3282130e2400c887f09a22e0445585770b32258c4468109109504463a483e7080a0e2c42540c9803221fc0cd88b109ba141405d85c711322ee405c40bb8afa2d3a05cc01910fe0c9c425819b09ba14143ea80a50e9202ec45580b90aee15e42cc89690932223451983f30632113c21480eb01921ca415a827505462832064c44f08a2032446b87a90a8d032611f85430ac6) (ReplayFast.packedGroup 6 0xa4c4568017096e00b415086150bc6009c2d387d11156202c12480c7017e1b6c02d827f05660b9c33d88eb0b1a099c44f8189034e293a02dc8ab0eda031c05f86db052622b400b84b703ae05fc0ba805b0a1e304a02dc7b3052622b400b84b71156202c4548523141612e44b18a3e805b0a4c45688ab0a12304a013c02d002e0a4c456880b0e8612dc0648791044e009c0a4819900b505263d183ab1731016e00b8293115a0a8401680c90f2212dc2d3805b1016089c0138bb701f20a42064c293115a005c40588ab052a1ecc3138c12805b00b4405405980b2005c14988ad0b4e0a84124880b0eda129400c887b018e02fc12f8615096e189c36d86070a4209c436e81d7027a0f6202cc017052622b42d382a1101622ac124866f08c2181c45488af01ba21ec064859d00b2304a00bc017115503be3028970802f1fbc00b8895183e202c2c588ad0b1a227c077876d04c205242cf82998532104451f81ed11510a663a1840f0b5e22a451f88c30b0e0e2a0a4c6fd0d0a1bc4475880b0fa20ad450689f5111203243c840ef8bc617ac2fe8b2b1151005e00b84070ed9005e40585ff0fa21fbc2c588ad056a2184414874102920a3455e858f0cf619fc43d88eb0ce2248413482670b3e032c0d3858d097209cc13a889f039205cc07580ef01e20a6c14c8c4305560a8c3d981d1149e1b6c00b8311018e23645ee89df06c6269214cc29b05320a8c13180c7149e1b6a151c5850496126418886da85370934496429984be310c12a893e82931fbc60f858b0f22009c45682ad029222bc51b82990ed9016e4568791004e0ab42868a7704aa016c4d242999152202c0b0819303361ecc4608ad08293202c2c588ad055a089c22f85c71876304a02dc0c511f20b6c02d40d181a2052407140a187520eec05042938b1622aa148c1890db5049e14785f30dfa021e15a8685124e19dc5ed82e704ce09cc093820b010e2da428c405b8552016c1314227818a00b643d80190ed9009e3b688ad055a202c3a1801910f623e440080c504a215ec2c08587049a196c54784b50db60c240138325024600b4092822708de0f9420b405b833e063436d403580b600d2143c6f10b3d09ee1308c1284e3092c56582a1096e0a142e08a4503ae182c291426d95260c444ef800884cb1d7456940a18b060eac05082f684c3101c1fa8409112a222448b884684a3092c0c488f881b3165c06c40b984a203e405c424588fa27b2113c42311a5075621c85f503a9073e0e7876c8147028c58b42258b1a1ec2111c2350bfa167c37a855e843f163440442178b06121c17e421186c2004c004801105e60bdc1df420792aa0f04100c579070107d600088b883e30b1c34341eb87aa0c8a0f4c24b12fd079612586ea83ab13fc14d85b4839f00740d483e70e3e162c2c687730ed611f420781d3039e20720e9c59b074e1624125865a839f2f4c4ed81910439073623e89db1186275c0c5898e803f06a400e825b04ba007c4b341c38b1600720dbc5a718b506a60a7876482c719dc493826704e6069c610401f803e058a0cac15b030b0a5417641638e3e058c37f824d075630c4131875305421d643ab83c50cb60c1c1f3875f030a123c287876f0ee217f42668194830b058c37f83ab049a098c6188753078a0c3453283070ebe1c7c32d83e705421d5c15687510eb216f42f18771030a11f43b684c50b3e1bf43428755056a0d3c55e876f0b5e1da20c2c1630dfe093438f83ab04c630c43a9865b078a0c3453285bd0ee2178c1f382a10eae125c25c8194803f06440c283a9003e2b4c5ee851b17dd007e0c283a9074e15fc125819104c60a843ab89810ea612041838a330a12007c2de84b90bc61dc440e81958b3e1bf434287710eb21d541a78b250edd0616125819104c60a843ab875913021d4c24083c507820c1c1f3875f0ee21d54592876f0bfa23920b1c1a506222f744ef8bef0a36057e594849a829b0b2413982110b95050626b859710ad01e62e285c10b4a01e2098c809023b1634407411588162cfa088c0bf182d043e1e683cb01ae291a086c4dd0c7904262c5870081db06940764059855a23e406286a71526016459340ff878a2f045f3858881db064417b40e1870620443cf82930fb50156415888d00aa1dc206cc5a9167903362d5842881930e9c49740b980461e1a052c3190bb902762c5800081130ad45064083800200644c4402181aa008202cc3a90701011e2858c66807f0c141c0402d8152036409a811c80430ad44984001807e000430288b10c0e226400c887f0b42178c010819305561f5404e802d01622f3425287290af6161c57c8047157a19ec33f88eb0ce6283444685a1121a170c1e083c5114602dc1f3840d05f60e8c42583170992238a023c87f0f2a011c060813302da0136038824103c900b6010801910fe00043ea85a10326027401f860711320584016888d01aa0fbc5d3402d80b2008400c887f00021f542d08193013a0aac01f86071132058430288b10bc621a43a385c707920134394828d0f2a00b44cb85c30d3219cc1f3840d016e1a1431086c701c603a4425841b05d603441188088809b0e9c2cc81930b421d245e680830192013405240598042006443f80010faa16840c9809d055600fc303889902c2178c173867b0cfe23ac338863f00b21ca4506888d0b42))))) (q (q (q (ReplayFast.packedGroup 6 0x1da400c88771136225c025858d1126066c5e8850f09ba0fa42c1849d060e105c1df404b912e226c025857d05a5012e3e6889b03de0a843f588070096096c14481830f1a1da400c8877074e225c0a285eb0b1a2a44449867b0a1e137428286711236127413a8937153228ca0a2c89b028a225a12ac40d04e107be3b481ef100e006443b83eb0d2e306c13141ef912e0dbc44d4183900e1da400c887707d61a5c1d387cd112e226c1568259143e28dc1e28c731086227417d83731126132c4f182bf0246049437886fd0de604cc0a3816d11d61a14367823f01260b9c17581830b020954133856711ed060e44d82ad100e1da400c887711f212940c187af03de12321f5c89b112e163444983e989022f420a2c14518310dbe2c282d397a2306201dc5a30076091c27a421b8a1227320a8c0e901ca054450841458116227204dc03d02fe17642eb856d013605141b7821b05a504be09785cc83bb03544dd41b1849e07740d84107801e075c02b810687c70e9c0d0858887b3163445043d5916602862c588b08007000c05040b9800602e200bc003002d03b600180ec83a7000c0e941f1800607c21e8c00309510e2e001838a8467000c11943bf8006196a1dbc0030e650ebe0018c02874b000c5cc439f80062e2211fc003047d0e4e00187368713000c3e142f380060bca17cc00305f10d6e001835a86bb000c1ae42f780060bda1a8c00306a10e0e00188168703000c3e4436f80061ea21b0c0030f0d01f6001807c86bf162c45943578366027a12cc5e30bd621ba0f9c40d07b506de37581158dfe0426001835106b60d740db870114ba07cc08a810906c106de2c5801d00021afa08ac1f30d7e04540db826f04b106de0f9835f06ae1c1a08ac6fd0c42042400180190e461afc17b82f904b21ccc1378c3301620d7c56185990dde1c1c36a8b330dd104262f5810906de000c00c87230b8e1bf4310868506a20bcc1ad835d0e6602c456186d502a62a4414a80e314c21af40db81150dd20354377436f8dfa000c00c87230bd61a143998ac30daa054c17382bf0ddd0d5e2ff835686c317ac1ab435f80061afc1a8835b06ba298452e858b0e02181c1a1c2a10c29096600187df0b420bdc1a8835b06ba1bac00c872317121ccc1f380b115861b540a98a5d068614dc56f8259056a17042f189f50cfe24841abc3410b3d0d0e2cc86ef0dd2022406a89348683000c25c82f305f21634365833d833612620f9c0030dfe0bcc17b83e708020efc39140df893e037a0e6c49f03e5005e0e68016848b091400b41d383a6005a06cc0d9002d05060a080168677127c5454339893e192219ac3e3002d02060408016846708cc00b43279746005a177c2ef002d0c965358016864325dc00b430b987e005a171c863002d0b86357801680bb017400b42df95e6005a16ec49f16750b6e529801685932a1400b42bd96ca005a157c9f9002d0a8e54d8016853326bc00b429394fa005a0dac1b5002d0a464ed801684f7270400b427192de005a0d9c1b3002d0986190801684bf151400b42478a7a005a113c485002d07b62cb80168343166c00b417f89ae005a0bbc4d5002d052626c80168193134c00b409f8962005a03ac4af002d01ce259801680db12b400b4059893e230201ec541002d00ee2418016807311f400b4037893e1532016c49f064900ae24f859c80071d24001802a8053141c2de4003800600a43a785eb0e5900a600180290e8a17f43964029811600b2006c5990745002e0d0847f17f5000e01c80290016000c2cf400b80da01d4039858f1286162c3a6858d0e7e00f401b84b900160c1c1a08343082200341d2819b1695003625c850f1289002e2c5874d0b1a1cfc39884cd098a1d144bb8742800700341ab806d00ea01cc2c789430b1a1cfc001800b105e20cc20489170e6100a601c806d00ea01cc2c789430b161d342c6873f007600dc1558029048e01640cd81c704ba12e426f8b6300b720742cf40598b161d340368075055600a412380390b1a1cfc01d8037001a000c005819b038e12e4417859e80531c9c006800b0006162c3a686eb05421f7c15a82ad0daa0aac3928073020a01b403a858f1286163439f850f00b21c1c625867b03362f444bb84dd0aee15f42c18585002e1274014825d17ca0c1c35f8955013e105a02cc58d0e7e162c0f6874c8073162c3a6858d0e7e1c9c006800300161bf434286eb00720a8415582ad0fbe1c9436a82b5069e2af43a281ed0e7500e6006800b0006163439f858b0e9a01b403a807300721bac2db86bf0dfa1a143938a37121a2a4c2e185c10e8a1c940f0851b0c0e0d3c11a83610e0e28ec5ad8195050a03f436a40398e5a1bc448d8727057e172c293858d0e7e00a43a184d5169100a648d87270b9a10ec475858b0e9a163439f803d001a00e453c819b0e8a2c941ab85770b062834014402d8b1a1cfa015c58b0e99009e5498bb3121a28cc5b540179156307c0138017052622b4150880b11561f4430a85e30056225402c86070c1622bc45482bf171a0b9416b867f113e248414c876d04f6167a015c80b005605843b6402b802e0a4c45684b7115600ac28d8c1280570a4c4568017096e00b440589a50056089c02d879080570ea425b82a10c2a169c1248263040e277c593802b094a148c0bb83150c0a2454206859c80b7) (ReplayFast.packedGroup 6 0x8cc0e9437b8c2e0cb21bcc52700d9054603880370add00060008150810f000404341278002049a0b2c00102c90d2e00089328693000430c434580021a4a19ec0010c390cee000862e80d70004035432d8002186a182c00114210bfe1cd844c829f066c2db814f05070074407414f850616dc2c0857d05a6146c24d8497060a12e417f894918620a241568b25065a053c0d487ab0f1221f45708ad8865b163c40142ff8b1e0b4c28d857d093609742e285e3092e12e418282830b6e169c3f3883f164a09143b2887d100631844f142d38b4a168c0db42878022004c00481148507168c2d28a330afa0cf42d185a5146615f40e0849b0a3606de0088013001206da117c425084e1622114c4dd11e907ce0cd894681b314c4117855c813300e40cd8177092d01a61d380d900720b4a033c19b0a0901961d38b1280030004436858b10d100a606480391371005e13081f2800321a414387ff002e019421a887108561ffc143801700ca10d443885eb089608a442c8865065a00041d38b3f05f61d84014883b098a019a014c2fd062600a2033c37b06f2278c204840e80cb0a1c114885910ca0cb400b800108a2113c04c839d005a0a0c09a8065132e05aa032c2870452219442c832d089e0e7441d80010ffe0d2c1a4834500d2019c032885107fa0bfc39e842b16550cb63ff8287002e102c200422980021ffc143801706fe0dec1bc854f0bfa130419688710b42166421884350bb6175c114833b0b7e0aac3d382350da10cb600084c10ffe17f4143801706960d241a2806900ce01941be837f06f20374428840b132e1e143b087c707f60afc38c89290d0a13dc4fa84b70fc50a1e3ff88690bfe0a1c37d86c907fe1d82143c2870002005c1a58349068a01a403380650b3e163c2c684c510a21cf41c2883a850f101c3b0401790d200041a58349068a01a403380650b1e214400b84b9098a130425e883b10ca25ec39e4017802e1ffc2ff885507da0a1a00bc855002e1ffc434846700020dfc1bc8405084611440a3842d065a0a2415583f70f4e21c4504897109ee0fe443284c1046a2c742ab43f987f2113a216c44f0bd617f44388a0910ca25c41fcc39d0a1e158c1fc85790bad108e202800106960d241a2806900ce01941f384111076131414385eb0bfa21c4432858d12e2143c39e4405880a000200bc855000221a400b84058bc621642608423050f11ac143401790d2005c43888550ffe17ac1fb832d08cd0fde2f5834b06920d14034806700ca0df41bf82ad05421e143f182b90b9e1c643428a910ec10cb6000837d08c6170441d832d0859005e4348439087a10c4000885506fa0dec00b883b07ee108c202446b86fa0dec299442387ea1d821fbc0010972130425e8865098608fc1ce8572802f000426280170d6218cc1fb4017800221541f8837d17ad00063b0834b00ca01a403383450692005c41d846b055a1e143ff82ab0f4e0a240a980010812108c43284cd1405108e00b87ff00322144237887103da1684302803d0642026c2eb85150a0e108c1d484570872105c1fc40018ffe11bc000446b90d211bc43885a10b8211c42358017107611bc438860510ca133421884030ffe11b45598aad0dcd11c623788710b42178c2e0446f90d216341a58349068a01a403380650e7a005c41d819b0642091443284f710d20df41bf83790bce1334582446d846a0bbc3d3441f844e06cc20f4017802e21442c78868802f1ffc434846d06960d241a2806900ce01942c6801688db0df41bd83e7081a10443b088550c3e0ffa235c58d10b9119e2c7885088c70c4c2e04017802e1cf2020c35300810bf620882fc802f05dc00b431388220c4a1eec4dd07b9117e22f860c8833117c20c441388be104a0b6c45f02d9105e22f841688c3117c307445b88be18421d0c45f0741116622f845a88ab117c22c404b88e6012a229c4770095114623a804a889f11c4025444d88f6012a0b3c1670095112e226804a8817102c025444588de012a221c46d00950e761ce804a887b11540254439889e012a21ac45300950e6e1cd804a82d305a402544338c16012a218c60700951046208804a885b0df41bf85a10b9221c2151c51b054510ae0a788508847004c00880090cf1107e0d0826100e510062008760881f18c41974001800221c217fc37f06f60de425f82ff1685101636b83f68803006442843ff880e05842ff8aa887f717ac15f8c4c87ef0dec1bf84a687df2e3c43e41f5803a07d2040c2c701010fae0638652848307b42ed423d848208f403e43e1834209841f0436f898a27a20a0c22703660502025c36f00950ee626f89e486df162c44c42d395b628ca15dc30716160ee41e242af80721622138c3ab01da0ee2118c2ad10dd012e025889883df143c1574055807a175a025cc190096153c4038769003221dc44d819b00aa0e14421881b099a07bc3d78231018a0ab447c8a2904a20934188870684631e34544818283df0aac28e85c5121a16843074183852a280a0a2c23105760baa02ac19b100e012c2fe8769110a01540a284b902ee137c2cf88430de20c644ee87cd01aa0f3a0a2c769003221dc0a280550bfa226c24c896312fa125c1868843082e1ebc2848a6d099a08d44aa80c50f1a2a2414a8922828b15dc2be85830b0a12041d783bf078a0c1c20b404b900e)) (q (ReplayFast.packedGroup 6 0x162c2c687730b8e00c405d842f02760ab415340bb80620d1c2f481f704421bc41f6858b13261c644938267034e167c22087170c9e0f2c18b84a30ee612e404f86770d86171c232832b021e0c74104820f0d1a1a941cc854f0a96168c274820b051209cc05d420b88c216fa018c5e907da088437889930e32249c13381a70b3e12e422087170c9e0f2c2518317013e149c1e48b9f0e2a1634361803108ca0cac087831d041e1a2c34486d9099e15541c784e7068900c62f481f704421bc41f6858b0b1a264c38c892704ce167c22087170c9e0f2c251877304d2035c1e48b9f0dca171c1058031054f1dac043c14f04f611842e04031924e00c42f482890cee0aac1508729010e09cc3cf81d103960d2a105c3ed0b3e0f2c2518317034e12e42c6858b086e0db41b3813b0416133414782ad0ee50a5e15688b2851f1dbc4b3803900e615d43b9827b8a1e170a105c1a70972128c18b809f0a4e043c18e820b0d12156c118c6d9099d08862f48b30840f17a42208c1c83c702fc063835083c30d2435d4185849a2aea0a3c03900e9003e26f8962800b001400780bf077e02be1e284110629009e013858b1171009e05785e30fb21dd445d881303c6224401382ad141e0782013c8bb015e088455a89fb1106078c44888b90eea204c2f187d9030a051c0a98799040e1fdc04488ed004d081e062880100b62e520c2c8bb015e088455a89fb110622e43ba88130bc61f6410380270fee265432288a70336243440087bb0f3208d40c24027856a0d3c4fa87bb0f3203142c68027114d088645d88130eea05843ec80af0bc622e40f1889103c211846398a04840f1dd43ec80af0bc622ec40988b903c622440f080d507ea19ec33f88eb0c7e0224071858d0fee02c445382491355078615081e10fee19ec475808883c722ec45c877513f6220c40980af0bc61f6450b819b029e078c0b08461164a0fa426e81ef0a1e15dc2c2849d075e0c1c131884f03c2131433f892113c5078e0a783a70eea2ad420583850782074c4cb882104ba13043cc890d02a6060c3dd41e185120a8450c41df83360c1c01c8498815f22e44fd87d9102602bc3fb8343143902be3ba88b911060ad42c588bb046228242de85c10f32097412980af03be17fc55e867b0cfe16344758921114e02242cf80230a36142444888b5040e1034266884e83bf28240ef85fd116a2b1c50241df856a27d433d858d11d6229c044851b0a1222442058206815f0f9c1fa83c1074e224202dc29f1461015e02b80af00b613dc049887d0f5613fc440814f0b79016e43f898903c20a24049814f055a0a843c4876500ae02bc1f7880310fa016c3f38a81110621fc2fe84c10f56077c382815307ea0bb443a8681086a166431b8a830bad078643f8989012606d60a785c08123282c3b2406382d201f202dc87f0126016c4c4814f151d016e031887f00ae21f405787ab0f12024441f84cd00b6220c3b28409011e22040da8705100506d615083fa80b721fc4c48093029e015c43e887f0bce024441f84cd0f1200e405787ab02ee1f2c40183ef0b820afc14a82a105ca1f9c33d867f010224840d0805a81231e24049803910fe015c05787ab019208843b28091110626240a7880307de0a540a985c105da0a8433d87e712360ae42e5852705b61f2c51a88748123024c0cd82450072032424c83710eca0ee4048878900c621fc02b80af036a078443a81e30106200a0f1c3f503da066c122803910fa1eac0a785090b12200c1fd873502a60a841d8818303c60d040d98a4e844321fc02b887d0bfa200a0f0c26115b60a6439a406390fe024c02b887d015e018c0f084cd107e1d940bb85fb0f561f2c40183ef0b1622040a78a8f0f12065433d88eb0b820a843f382b50112099c1348875034e032c13d41e18336091401c817709320dc443e87ab03c220fc048876513d6200c1f7858b0242282c0ef88810fce1e241448007121507860cd824509ee0e4420182231005018e031841304c21062031c4130126066c122803902ee12641b88057034201b427482c90e6a2b6c048841880af1d9440180571106024c04e80231101015e401806300ad077e4f585ff157d05d614a89f282430a2c47440fd886a0f6a057c87f13120aac05785bf029e30aa057c08f11021474049cc2510f102462c2824d04960ee4391408f8b1621fa031c1c31005015e44083030047053c563400781fa2ea42d8800700460d841534023800e0a2402b87ab052e0484440828500de01c41c08169012617fc1ff81e102f205d425b8023016202bc39a851b1855001e02b87ab05161f9c12482971102169c1448007011e0d82003c28900ae1eac14587e7052e22042d38249050a001c0ef8ac3023d001e14480570f560a2c3f382971102169c1248285044207840bc800702ea047c25b8a8f01620dd42f180630e6a01bc048808d015f1d942d387cb05b2071c1fb80af097227ac0b0840480af0a3c02b824915860a24252428f85121f9c1478881080202c456180790bc61d940f387cb05aa168415b83f70baa06ec178887d13d6058421483ad098e10164f480d510e910060f4853501821c8a1ffc8810b4e170c43f850918550fee2d083f7886217021bfc3a9118501560f6805486fb053c54986a70021005e0d083a7002d08ce2608a0a83b3076428681fe83a7) (q (ReplayFast.packedGroup 6 0x16e414480bb04ba178c052880d154e10cc3df8031100a287c1d387fd078a1d64188815f02c7092c12683b682bf0e9c5e8857700722f9426289e30de219c448d81f6814b178c0cd815f0f7e067412287fd005a058c40986df014a0f0420b83c50b320e8c5f28a33049609341ae40a5880613041d388050eb2167c06a80a482c713042f182c714f21c64389892105b20f04597898b0756058c17b42d987ce167a14dc2ad0535062e0c583468537200c098826d829e170c54986a7018a082c1368bb71466124c07d88f904960eda112c3c5044a0f1a137c0a907c909b61368a9313be0f141be801305ed093e2d3814f0fd908961d3841683ef0b1c13a8a99126d013e027879e83e70c2406383c2827f04fc22a404f8f6e013c16d40ed874e102c1e040a788220dfa027c7b70b1e013a04ac8ef1195013e3d5804f0f3a169c18082a10b862a4c16c851b014e040c10587a506920d1c35e408b8b1a2aba027c7b70b161ee4137808b14ae163c02787aa811702543cd87b7011616343d8858b0f720ad433d88eb04d2032c33880ed0f6e16343d8809506cd03b63db85090b1e09d43d580eb0536029c1a482910f4902563db858b0f7202542f185fd0bd628243db858d155e16f204ac79b056a1edc045867b11d6162c3dc8269019619fc49086710b1a163c13a87b10f5603ac0f9829b01da13042cf83e706ea1e9404a838a81db1ec43da8aaf06ae0fa418886bc81171edc16d879b0f6e022c07687770656013e15680c506022a4c02787a503360672045c08b0afe07dc2d185a50f56029c17e87a48117022c3da843300460c02045c08b0f761edc06e87ab044a093c2e187a5082216343d8837f05b1022e04584310b421704112c7b70bfa1e6c15a8ab113ea1d4a045c7b70f6a022c112424f814e2a4c18041738afe0c4c0a7870c81db17fc5e540ab8086011418240a78f6e013c1124069878a1e8c5ba8262809f1e6c3a9804f01561e7407687bb058e01a43d683a7042a0f143db85e9068a029c37e8685018a1ddc548879e81db1e6c055879d009e1edc3a9834501161ed43cf85fd056a029c37886fd11d61a1450689f50f5a1ddc1d386508157013c3db81730f7602ac2c183ab075203b424d82d905b5084e218898281570f1410987ad0f361d4c05f80c70d7a0b84055807b0de1084e1e285ad0b32083c12483ae841f1204127858882e7013c0b9834105421ee20b9c7b705b61edc3cf85eb0b8e1d4c3cd814f04f606d405384610de2056410a87ac81ff0ea4205844b070602a4413404f8f6e28cc16d80ff0aea15ec02787bb0ea60ca40b980a70df218dc109879d054209ec2e181030f6a13dc4e1836d03420c8c107436d87520ca401589b70816112c387833181520e0a109c75302e6029c378891b0dfa15d43cd82c700d21eb40d0821314f20a2413d87b482e705cc3db42138ea61e6c16380690f5a06841d487b7065219dc13a80eb01561c3c37883d7089617a40f840ff809e1eec1d4831105f61d4c1ba821306821ee40a78589091e170c15080ff0f39084e3db858107121e7416d80ff8f6e03fc0b9c5e30bce008c3da40ff8f360b1c03487ad0f42029c37886fb11d619c448d863904d22ed42e585cd0196051c109843b08520f94075831715ce26fc198817300860c12053c7b713c6133426283210f6901a63cd87b7141a23ac378858b0f720e043da84cd0bce278a027c3a906221d4c1ba85ab009e0ef403480ff0b12029c1c740ff875212041df40698f3607b42cc87ad01aa0c642ee80aa809f0c443a9895500d2013c0f680ab06da1bc2055c7b7098a278c2c585e30f72008c3da85fd0f3d013e3cd875312aa102c3d680d50b560ea421c842906ea0e6435e839301561e7407f8397009e00e21ccc481049603fa1cbc79b01121e7a034c5ab07520c44194841708ae166421483a3005a01a4055838f84961af21bcc4f70922123c1bc855687031e6c3db8023011610cc01887ba86eb1edc204875286db1e6c20587ad00f61d4a1b3c1f304890d5e0f98a40842b102c59f420d842a08341724351882208c61df8231078d0d260c88afc8293052420f43478902003a1a2c7b90683162c3db432b92ba1eaa18ec3c107560e92180c2250f6d0b6e2c587b885b3142434a42d58816074a164cab10f2d0ade451858b114903f620583a70b3203f20cec4df0575057e0ce831102bd0a3e1d582f683ef0ed44fe814f0605046e08d816a807f12e40a78ac103ee125c24e8969098a161423f803f109109ae2f588b517fa178c50481ed048218242eb42418bc617ac5048241116908c61d5830905ed051e0d384b90a4e12840d081468443114c228839d0829082622e8452840f1df43a8813b0de2056615f86228063056401882bf18b9056601882c7057e171c0ac858d0e52081c2a78208841f00e40bb89d706ae0d6a105c0c704d9082623080bb0c29081e4068321101107de01c849682b3056406a844107da17a41e686b513ba240449386f10e2609ac2cf84a11605056601882bf0eb1043e1d2826281770a843ed403188820fb42f481f704421b0c37286f10b16167c2c684b913261c6438b89270c9e099c1e581a7062e128c3b98031040e043c09d82ad0175043e0ac830108d20c741cb8689046102ee2c68773013e149c3b5814f0b860a3c27b83970ab500c60fb82210de2) (ReplayFast.packedGroup 6 0x79c29241fb83f6013a101c50d009d07fe0f3852283af075c027405f83ce017a0e6c203009d067e28f804e83271484027418d83fe013a0acc1e7056104fe28b804e81ff147402740df853a013a060c18d009d02e60cf804e813b090c027404d8326013a01fc2a9009d00d62d3827e802b22c41af880d007e169c3b78015006a1e4c458801902a621f412482a10fa6013404e85c3156a0b5415f888b015e02c413180a107560e1a057c0d507ea2e9a050c26307821e8c0cd8199015d027602688b10ede00fc1508249003221f400a846107b2091c0cd83250776098a00ac76f116200541af408b930a013a00ac03f0b4e022c45a880d003221f4150804d0142174405c8015013a122c10783a9044502e601f88b1049202e2050c03f014212da05cc26303360f62050c8b1011600fc40688b505420fec20385ff0fa6092400c887d006a1e4c0a9869b014215e42cc888b01aa030402c80b907a627a2060c8b1011600fc40687d3116a166444580d50aee0a841fd84070bfe092400c887d006a1e4c0a9819b04c6003c058836f109102e602c852313d202c43d140a18b4e09fc0e6813f138e0e9c56080df1229022e01f85a7006a1e4c458880d0542170c05082950115028601f85a71162203415085c7003221f401a879302a617ac3e982bf009a11842e182e707b219ec5608159014e03fc445404d868600fe45883d90142203402687f101721dbc01a87930fa622c42ff8bcb0cfe248433d8671056a066c0ad828d080e162c010859f1166222c01f827508ae03ac38740b9901a01343f888b50fa60ae445885ff006a1e4c0188bcb111619ec33f88eb1236248413385cb028e167c203876e809b22c440680350f261fc4146876f0fa600640a9887d009a0f52050c65710f9016e2438646809b013445a8ab500b6027661188a080b725c43f887d3056a2b0421c80a70e1e0ea442480a90812016c44580210dc6090409e826a80b7102c4a8404d856a22c401a879302a60a342c685eb114227d4010867b11160e140b1403591621f4c1af880d013a1dbc00c887d018a00d42d38801070e02e402d40358ede203400c887d014222c404e803504da0f6201ac80d0ede006443e80c503262b9401a80c1009a04cc0b640a191621dbc00c887d013a094406280ed11160284459825906a2212414b87f1011223ac37889e3173a1314177826c852f09440628249179a200425b826d03320a3c034409d8ede0a5c04e81c3116907f60fe804e806b00d4062893d15e20eda140c75101aa1e2a137c2b513390996132804e8447053c26185c2827f0a0413f81cd138e04fc2f041cf803e1d620a5c2ab009d01263aa814b0eb20a843ab82b5039e1dbc024804f0396052c3ac82350ee217f41508757051203c4504877505ca19ec338894b0eca16f42c682750ed603ac28d850917de10e41d480cc82971dc40e5814a8093072c0788a090091072e21881ca839f06a40e5c77501e303c43ac41a98ee210cc2d08ac712cd055e0d280c913c9007e0ab81c3003e1dca0abc1c30ee603c400e85c70b1a0a9a0a5c1b512cd04be2838515036d03c600e8965003a03c40a7896681e306a416b876b057a1dbc0e7801d0bd61c743ad80f109ee142428e851b009e06dc11a841b014e1d7c2668755057e167c1118a950de20e341ca88eb123614ac097826881e30b5c3b582bd0ede00742f5871d0eb6170c25b828905560ab43ab804f0ea20ae411a826f0e321c540cd86850cee18dc12282e902ae09d4139852f0982052c07881d10396157454a836906950af62198ac6839f0f9c00e81a9039e23142018b3f12ea1d7a0e7c2bd039e1dbc00e84330046259a17cc979009d002e005804e839f073c15ec9650039073e00e81cf0bd60af43ab82b914f21c6434282d70ed6053c3aa834f009e0aac48642f5921a013a15ec01d12ce169c00e81cf098217ac313804f046a0a845108755057e2a5a137c01d0bd6172c0a7826f0b7a10cc3b7852f013109be00e85eb0b9a10ec0d489930ece0e9c0cd824514f21dbc5e884dd0aee11fc24e8a33060e1c3c016826e855f144c02741bf83ae06fc527424783da1684157418f816217ac062876b040e0fd41994013857a091c0d08323013d00460c7804e8013004c004801105e90bde11382f885c31d9c00c8874832f065c02742db858e09ca16ccb3f0b3210d421888fb066e113a069c3f5088e034c48285cc81eb035407a42d397d2013a0fbcbed012a19ea0b1c3a702c5079616985bc833b102c47d417b857e009a0b3c43f0b91026e30281ed0b42026a0b1c40b03e1057e0a788fc80c7059c031407b80f6053c088c0a50b7901ee24583b50a3a142428d89a3053629bc3be83a9022201ec18383850522029c4ef8805118a13042fd875901620354567407b84ba142428d8a6f0752122c4d1814f078a25541888491091e01ec0b1815f03420f8c0c281e482bf2014191803102be07b440941638ffa133420583230eb2102c40280d50176057c0f688130bce26ec47882d882bf16240bd807280f725541f383a9078a0bec3fe84cd02be102c402875901aa0c6403d86910de20cbc16c8551165a129a0afc4cd0bf60e444aa83e707520f1417d82890176058c2c4859f0de21bec338891b0c7207dc19788130632057a088c11109260f120afc599100902962c688090b76)))) (q (q (ReplayFast.packedGroup 6 0x28e09a80a301da036a08cc17f0ae503be0068027050610cc0b240cd862616f203bc00d019a06dc28a84330232015c1cd82dd0b8a0ab40e2856f006e01c403b8131081603ba098c00d086605ac1044119801a009c082c58f050503be1cd8515001a10cc17f844f027208fc0a8816a819b10cc1aa850703c9026e013858d050501be181880880c7153c28a8a710996198a02ac5810b7900360778055001a16842198b7708720fe40d1887e80ab163428a850f001a05ec2d0843317d610e41fc81a310f100360bd85a10866003421c8ac701de145452e858d17d5003621985a1158e04c42d0843300aa018c1ce802d073605ec143800d00c60e6c0bd82870866168456384430442026c38783a90ac6151c09e85c1151e0412031c17b0b4210cc08c85db0a8e15e42a1813700c601f40378133145a10a4143406f8866114a031c43308a601bc2d081190866176c2a381370a8615e40bd8063158e28b451b81a9050e00640668057020b0a8400281048233046409bc80f030e087a08cc1190032012208cc0ef02321684219817b0a2a0a1c46d80570b8209e4387411982f6168421981a300ae170404d835708a6145409b816b0232079c3878286834716842198ac70b2a25620c3c5a1057905ee219850712e105962c78056817308f405c81fc81bb1efc3e580dd0fa50316062804e80230c1c05380108283053c17a413b82a6013a094c773024f2834447410783920b6a07ec2fb0df218dc37d863914f60de206bc24b12e5025607e840b05b200b2027c795009e164a03fc3a9020d016e0ec81bd00b501e62bf8332809f1e5403c804f01fe3032027c09500f21df41b28789009e1dec10e807f0115013e02787950efa1de409d86f111d6025403c82b504d2065c1b28789018e08741408003049612040c38bff0b321622027c7950efa1de409d86f1012a01e409383650f121e6406b82070f16065c10e83a70936125c125804f060e0ef40f8877a809f065c02740d7812a1df41b287890902087204ac07906ca1e243ca858b0f2e0b2412082a501fe033c36a8585034501e63a880790ef21df43ca813b0dfa1a140cd858b0f2e05ec131858504922f443bd834f0f2501e63bc87950efa04ec37e86210de2035c03c83650f121dfc058821d0ea205bc0c88161080e162c1a380e901c61e5c3c183e9098a010c0228793012a0c1206bc1650efa049c03c8795029e0af43c984c1046a035c3cc852f02761bc437c891b0c6e2a842ac877b0542288206bc79500f2053c1b282bd0f2613043be81270f12026c109843107ee142452f85f10512029c3bd8783005a03f43c583f10ef20ad40fb86e301ad049e3ca85e30be617f42f5879716561e4a04dc4310b7901e63be879502761bc448d8079013605fc0a087790f3204a415f85eb0bbe0c9a04dc779025201e40938165027e2ac41b287890efa08743ca813b0de201740bf82b10ef60be404d85850bc602043cc41278efa01e41b28789043a1e543a88779024e30340bdc2890f2a04ec37e86850de223ac1b2878905421dec15a80890f1603b42ff8ac8824f1de43a883650f1208743ca813b0dfa1a1437888eb0e4205ec124877b048e049c15a80890f2e1e2c51b80ed16361e620bdc7790ea20d943c4821d04c606640cd828f0f1e2df41b2878904c6066c3ca813b0dfa1a1451b83c10f3205ec103878b143e102c0348b1b096e091a03cc79506ca1e243be879300f209543bd8c530f2e0a840ef8249043a276413141df8efa1e4c03c82550ef6314c3cb82a104960ecc3cb877d0f2601e412a877b0ea21e540ef878b07ea02c409d86fd0c42095c0b080e305021de212bc5a70f1609743ca83f70f32081c3bc42558f2a04ec37e8685069e1de20efc24b044e0d943c483e3029e261c16b878e80f31df43ca87930bfa04ec37d86390dfa1a1437888eb06ca1e2439081df0ea21de4094805d0ef6049c15a8089058a1e5c164878104d21e2c06583a704aa1e0c204826504ae02fc063821d05ee162403c85a1130e11840b1426581da0e440b08145063e0cbc17d834080bb0c2c02e821d817e031c084821c84730e9c12a41df86ca1e243ca84b9098e13343c781df0f050596629879682531e540f681a10f32081c3c540d78f2a17f409d86fd0d0a1bc44758721056a2f6c13488e7047204a40b2401180220992067c24d017e09aa059c0cf0166038a05ac0d701690d763b9801911010d5e2d0813f0b790d2626e8504868b165402b4341896a0a6c1e2433387520ba2083c57f01be0bf4083828e853707a414d826286571f140108840853702e414741bf81820f42027c1bf009d079e0f3829a82bf057c027430b979a013a180cc65009d07660ec804e8347068c02742fd87d6013a114c229009d041e083804e85e3079c1f7423d847a013a171c2e3009d000e001804e80bb017402742df85be013a177c30b009d0ba6178804e80b7016c027410d821a013a070c1e701c107a60f4804e80f301e402742b1894a013a05bc0b7009d011e023804e85570f74027405380a6013a154c627009d0a9e177804e854b30c4027429d854a013a14bc95f009d09b65e4804e84d727fc02742598dba013a0c3c187009d040e0f3810282f3079c0bc42518fca013a123c1e714ad090e0f38a388433079c10c42419302013a0fcc1f9009d076e0ed804e8447) (q (ReplayFast.packedGroup 6 0x8145ce80cd033206e408a80130206018c25b40e987ce0c7206dc2490542169c5c8827f04b2076c1c981b6815f0afc62a801c811703a41854017825a00742c68017015e007418187cf0062221c20683a703e604043e782bf06060074044801f080e058406d80dd02862c6c175824f0fda2d6c1158295009a0c04158829d043a06dc0458181166d04060628a1e81bb0afc00e80891239036e15f801d0112247a00bc0af0606007416b87cf0062005c44340cd84960eca057c01d001a0b5c06680590606104418981d3110e0614044801d0f9e0afc00f8153015e02c40c18289054200843f640cd86060b5c00680150626104400e8089019a0a24150814b0fda08d415c8a8105ca074c33f88871242167c1fa8048819b0c0c0c282d7001a00541898411011200740c180b1043a007c0c481530f9e036c03c82e90292033444383f5122503363e782bf003e0c0c00e844b019a10a433d80a9012603743f6857704b206c4080899a82930afc181801d03a602bc44340db857e0c0c10e801d01120a5411a82e501b619ec443891b14f205220c1c41103050616208815f018a060e1a88b2f0765060609f815682870ae40a1808e820f19c408340e984b20872055c0b1043a03a4071816f015505fe0418262823f03e408f417b982222da003c019000d05e604b80f1033905ae57083fd0ebd05a65f9813a82b3163c04341478b4a16f200bc40d002d050e00c8007011227d458d80c505120a2c0f44123874e102c078809701ba0e0a00bc3a70472005c1f0814312aa051a085c10b02b101860858060809f048c027411f823e013a01fc03f009d05960b4804e8187030c027415f855a013a05ec0bd009d03de07b804e81f703ec02740f981f2013a0abc5c708c105462e3845e8057171c01541478b8e116201bc5c7006d009e2f08026827b175c013413b8bb6009a09cc25f004d04de1678026826b0b44013413188ae009a097c5d1004d04962ea8026807b00f401341218c0a009a08dc1ed004d04662d58026821b16a401340f18b32009a077c5ad004d0376206890e81b70afc0c740cd8bce18aa02dc0c100b503262038120815b054c0c14099811223fa002c3ab0009024e0448a9080cf13740334091813a0432047c28f073d01fe124807e8077141c01d405588120152044c5eb0039021e003880280eb078c3d140578be617f42ff88a5001a2282012c431004d001e43f898901ba024c43f8075000e1f9c043876513d6015c2458025004e16843028015098204840dd408790fe037403a8057004a009c04788810c0a0ab40a58015009e1304048400790fe262402b8025004e21fc06e85ff00ea181400a84c1000e19fc49089eb0b3d001e04982a910fe009401380570c0a005415082490b5a03742ff8093046a065402786a7010e001c39a408785422a4a041c29f009d01d601280270126021c06d8057011201d4041876480eb00e40f682490b12032417782a3054203bc0568b91050a174c03a81790a120262044c0db010e024c01280270fce033400a808f11020bbc15180ef10ea03c433d88eb0eca02243e540f18516009401380570862217c3b240ef8072055c06481ed04c2061414c87230e6a0eb406b40db81b6037643f8025004e2624218805681b721fc41f84030bfe009401381ed012605dc0668015072213342cf86f9052608d40cb82e301fa0912066c87f0126162c1908880810f21fc049814f131100960e1801d1102021c0068015004a1f9c2d385eb0b8e0a8412480cd003e0b5c43c84b713861f2c06d867b11d6246c53c8a0d04ce21d40d3833481b7220401287e705420b5c43c8087152612dc28d81b7003e0334124800d01ba0bc400e85eb05d6036c09d40dd910200943f382a9184d036e01287e7110200742f58007800e2f1c5d440878b8e00943f388810542021c61340cd857e1f2a012c02505160a34027888102be309a012c01d057217ac012801f1636101c33d867f11d6246c49085cb1326167c1708c27028e099c3e54025910200940e58056804b2204613801d00ae26f415c85eb004a1c643428a9105ca013c11a815e804b00740068057137a0ae42f58aa1054e05dc01c823501ba0b9433d88eb010226ec0d080248083029c2088307073a136c19f89cf001201042c189108137083429d4097886a009a04ac6230de101de2c3829a80e70494027406f890206444b14065801a213202ac05511a1017e2258331085101563e2840715c220741f3805500ca017c027814f001a212416a8095004e179c3fe8153057e18ac33d82e7051219ac0da405f95c220741f3899680ab207457083a707ce244446a402590ea03543e5400d801a10cc0118027004a0d140374025809210cc01285a50b822a3c0278343001a008c14480270506026c40487ed0bd60ae4548867b0ce2246c13a8553154500962198077025e03bc0f285bd0b8a0e6c2be857f0b4e036c03980970146033415680970b8a0d5402a816b026600941e2893f061e0bcc04e8219031206cc0c04025877a0ddc0fc802500bd033622788390272046a039c0db001a009c097843301de16f42d3857d03ca28b41cd80cd00ee1134229840b087607ac07885c5051201cc0bf856a80e708ac01382830a4e159403981a7023217ac61788fe82331f6c40287bf04de2c3206dc433025e07941cd80770231) (ReplayFast.packedGroup 6 0x1264036830d007a04e41114097818a00fc047c005007205dc4eb819b009e005c131408d800a00e4205844907c501de1b080f902110196032884880030344000804500ed022e03c87d6810b1efc02e87da80fb087437540798fea23ac1638163025101de19d832d0c2619540d7883680d31f6c25b82490176098c05083ab182d017647581dd02c62012025c119009501460288112806b092c1794005800a047401a81f50ee1016e25a80770789016600c808304c6266407c811680af277c25a82010789013e0668b8304c5012e0868a5c80770fcc06a803b061602c45d340358b1a0012013c119021a0a1a00fc0490ee500760af85c0800b20244518c2700ae013c02c82950ed6054c00e888700b6013c02c829500ae1dac0a9805d046a0bb433f863f0cf623ac025801d110e304400280ad0982046c00f8017068600943e782a1130e283459982b30162009c01a80cd0485007e21d801f00bb304400e888700b21dac0a9800500ae013c14a88a102420d0c02dc7ed00421f3a00fc01d110e012c02c876b02a6015c0278295046a0bb433d89dd079a03543e7401d80961dac00b800500b2013c1d380f1003a04c42c588a5130e162400f805b16e602b202dc9871142130c09085bc803b0014078804b00b21dac0a98057009e0a5402d8a1f0b1622944c3801d0b3e280c37e88a10d0a04840b4401d930e081400e8b9c80b7001407883a7009601643b58153002e015c02780b1043a016c206858b114a261c2c48227005a081413e83e480b703c41d3815300ae0a541ef80cb01c618fc33f82ed05ce08d415988a10b1622944c381210275012e3b5800507ce01541fa8407110e048c0bc8097042a0cdc051804a803b048400e405980b6022c02c826302be0ada02cc96d0ed6016c045804f03320624147825b03720704451858b114a00144c385c30b820f141b88069014204840ff8bbf114213a427784eb013e162402c812f019209fc3f6405b802e1daa01dc2b3057e00ea027c8a30b1625b4047804f114a00140a589871146015c180821d0ed6092c03c815300b61f3c5f58b37004a01743f6828d1796008433d88870ce226b4098836a80bb228c047876b114a00140a589870602087412580851142013c03c805b17d62cdc01284070f9e054c06080b100ae01740eb8259050a130409a8137024a04bc054822f13d208f403e817d01aa07f4443808d0672071a047c8a502961dac00b82b0809f2294002814b130e022c02785c2811703144b6404f914a064c1018beb02961dac4b6801713be098c0df81fb01f6013a042c12105f101ce426835d00e61634452818b09be087415d40738336303a030c019007703bc06f808a803f0e9c20681f3042e023a00ec03d0279006604287f4802f092c12681150032021c10e82490b0e17b425a8baf07ce0bec1848373002e178c00f801d0e52240c01281210faa228c4258417007622c415a806105162e6a030c8b10722092439487d5056a0074125824d022a161c2c0857b0296170c05b8131085203ac05483e5062e0cbc34886990ce21a145e580f704ee02e200fc019010e092c1268115043a2ebc6088ba1002e178c00c80870496093408a821d096a0c3c18482fb0b0e17b41f38baf0b0215ec00280250242105c5ce859f0df618e400f814b0b86080c00a81b7026210a405483e5062e16344718844803f2e740648014802f005c126824b0032021c10e8115175e007c0bd403b973a005445184c91095007e2c582ca802f160412985c080271304266884d098e22942c7888103360a42002c12d003a005c057800500760c0c062815f0026092425b807700d1004e1818013018a057c03080730b82007c03fc58700ef0eac087401f878a0f041b9801e80e716042bf806880c3170c2e2883902e6007e222807280270c0c062815f0e52007c00981ce803f0c0c00e80890cf619fc48d89211326167c2c684b9040a221c0d083a70f9e02042be858500d2170a009c161060603140af808916360bac145822b068201dc1b98073009e04cc0b6807100261e8c09f831502ae0942009c5c30b460732002c0af002e04b40028089003a004c031867f1242007c0068b9d0076167a00fc0890026018c33f89210cf6246c338801d003e00ee02a81ce803f00740448bbb052a0c0c2cf858d0e522dcc1028b9d0b96173413a882504e6053421d80eb039213941a6870f00760d8c0db4013803a02240a58013001a04fc2c687ed009a027455e828d0f9e0634083867a8027052c00e8089173a004c0ab865d157a19fc490858d0b3e100c4224013802a00745ce814b060602240098061036e0c042c0801f00aa054c2cf86fd0d0a18840498b410fc21f743de80ab056101862d182030b85004e181801d173a02241a983a9162a0f9c205859f003e1bc437e88eb0d0a024c3f48a0d0f7900160578017025a0c0c00e80890b4e0a8400982fd00fe0c0418a80db01d22e7408081570b8608540028203003e207408a8171036e054c2cf81d714ea1bf434282eb045607f40308071133504062d3830105a62cdc10181b681d304b400b80af002604fc25b40138492169c181801d0112018c33d867f1236248400980c7017e007c02a859f040a2e742c682f7001a264c1f1888680c70a5462582e5001a08d400a4013803a0c0c150824904c603a4044859f0972))) (q (ReplayFast.packedGroup 6 0xa0c00b8007006e005426080bd00d6167c1f380cb00a901ae000806b000e03fc41a82830de21bf448d86850c422a845a087f506161f5c04f801100aa02ac426406b8002001c07f8835050613040448407010e167c04f86fd021e1a14310884d16820242029c283009303fc62e404782be042406282630b8601fc04983c4807f000401f8037039e0a0c00a803d008e001c00b8235018a012c131828902be162c54087f4808f0a0c0ac803d018a02f4408815f04c6049c027403f80a60a0c014c029007e162c0364037806e014a020c0c5002e012c06880830092028c054816500ed00de000806b01120a0c0e7803700820154006854f007a02f403284c50b3e1bc437e8685008e02240e780170fae022c15f8175009703140bf4047800201ac0448283039e00dc02080550a9e02f403284c50b3e1bc400681010116027c1854037839e02f403580010506005c20385e90a9e00f40258067006e025c023807101ee01e404f80350182098c0a382a1185e312c335867f098a2ab204bc0010506058420385e9106a021c04f80c500de0a5442684c50b3e280437e822d0c42024605587d6810f000401e8283002e101c13187d705120afc06e8b1a806f03fc0a8803680d702f4141806b102101c6084815f020d01ae0848107014a008a029c105010d00de000854f009601ac04880cf009a02740298097024a15b41d08071006d02f62c58282809309240628049019a01fc13183d1078902ee447800d111502de000802d103a05e402a816b0ec900be000852f02ce0e444db802f0aba036428084f9046e2bb41a58a7302562d1a02dc035018a016a057c1090b8602ec04d8bee812b040c1e2400f807a003a046c411018a036a031cb8b00010076084801c80bb042404d85bc809302f408f4001809200043b88007101d012600081588073026c018c0af036d00a655881168027023c0618224800304640008835009200043ad88310f82046441a81090026003401482d5105a205402a881f0ff2179c26682bf012a167a009c0010eb620c43e08119106a042401c8031103e0f8c00b87f88003000400980498236042401c80e9016e00f407080d3015e03041d48af5017d010e090802280030a0c01e8013011a01240148055001a047400087c50fa61efc26680ea8003004c046811d0052037c024802900aa003401c80e9002a02dc2f38063099a278c37886fd11d6188407588050e56017403480d50c4602c4062807d059a03940b78043000103ae00b80ad018a057c1314063821221043fe82bf0c4619ec031866b003900a601480a7082203cc057821081bf0124084803907c6085402f8017018202bc08880ba80bf0ea4205805e811b00f4074812d0bd2004c01c80df01d6034c0468015025e1d543af8031099a0e4407e8766825f004c075801501be04b42f4811d0212055c2e0801d06860a240aa812f00f701ec3df412f80721c1400b84cd07c60cac39440fd8b3e068407e40ff81fe04240a585c2823304642c58830823316cc009404b8096005207dc28f023225541ad841701f604c4214412d87ce231440c83a707c2287a094c5b1022502fe06b82f2813f031c03e4081818206dc04f808080fb02fc03e400592220012020c0410009049e5d7800480df01bc00240fd81fa0012092c34900090046008800481af035c00241238436001207fc0ff0009047615380048017002c00241178282001208ac1b50009044e1078004821f062c00240298052001203dc07b0009043610580048213053c002410784f60012053c0a70009003e007800480cf019c002410384e20012080c229000903e615d800481ef0fa400240f385460012075c1ef000903a60bb800481c30914002403980720012001c0030009037e148800481b70d6400240d3864a0012068cc39000902460488004819f0aac002405380a60012065c38b00090306519800481772a4c00240238046001205cc7fb000902de4eb8004815f142400240a9834a0012051c1910009028626d8004813f067c002409b8a36001204bc30d0009024e2498004811f0c44002408d892e0012040c49b000901e624e800480d70abc002404b89ba0012023c50f000900f60cd8004806b0c1c002402189be0012009c013039e1d6401e8005007205dc4eb819b004212641268034807b073c02340138096204400b809300260086002803902ee066c01e849905220c8c186802707c5004e04988b7000a1f5c40882bf0112005c01c81770336091424c8291061a015401088b30446004c276859f07c603cc3784021800a1f5c040819b0522204415f8089002e00840a9829505ce19ec4758079011a049a010c00503361f5c040854f0522204415f80890e96031404780ed0512020c44781290fea022c3348907004219ec330871301a6057416d8ae9029a01ac0e886e101350206002819b007205dc24c830d10220afc04480170062223c0d083e3159603843fa8b1b010219ea049c005102222dc3eb82df032e025c5fe88b30522054c0098055109a167c37e86850c420514055826d0fea024c023406d800a033c06281e904d62ebc380404b8b160a0c407801700da001401c8177033600f424c829106460c3402583e280db0a0c023c005032e046c01c817713ae0b8c14b8047036e04641d48af501ae0bca01ec005023600e40bb819b048a) (q (ReplayFast.packedGroup 5 0x16009800701e20e9c0bc80050012009c05c40018002004c00c800b0036162c0a980170006001c008802d02f2005403280bb001a0c643a588350fae03545ae83cf035606b435a8621124e02cc07380e3016a0114007401b80021304056400f80360dea005c00101fe000c005858b109a001c0168179111e0c6405b80130032054c3eb803b001d00660008013002e000c00380c5011a010402380ed016e162c426888f0632003e3eb80190da5000e00080030b161dcc009802300420a54003800f0ebe1314500823500861dba007c03d0212004c01a800f021e00740918583043a01d402b4021800603fc4b240038046004c00380030052005402180010026008c2038003005200542c5806700420a540ad85ff106a213426289e314021bf411686210122004c01e801704c6042c00380ef044a023c06083a912aa105c078813101ae0e4c214402984660002010c013007a043c010821d01f1000e00080230026162c203801702b617fc003804d01fe20d4014884d098a278c37e86850c4200ac144828d05621fd4058821d018e000c3eb80ef022602ac599810101e20514445402b8002004c2ff80ff0046162c014884d098a278c37e868502b6001c17382b300c100a607f858b065201cc0094023800e0314011858b0ee6057c02380af024e016c06680fa8047000401480c5002617fc00b8161008e162c017884d004622cc26080c90fea00f4015402f8002004c00b84c513c61bf4342802f051200f4131402f80260b9c02c87d68047031401a80a100de0254118401d806a008403c4013901e0564009880f003a3172008c4110195002e0268035014e1044008800b013e2c1c040401d800e1b7c407807b0229004e40781590eb2008c00380130002203c20384c10bf6167c37988f3003a07544088001101e014c3fe803d0212101c26085fb0b3e1bec3df807b01ea170c402809b01e20e9c08680d700fa013a00ec049101d004e4078013003a3172009c0c5007a008c2a7880f08b602940298013009d008e407800718ba2034553802280570924025400780020a0c0e78037007e001c015808902a60a5400a852f098208d45018a0b05da10241fa80990cf619f434082c1058623bc48d864b0c6e08ec01984a7153e15742ac831b06d213e434781e1067a1074210805080570a0c0ac8001050600dc40684c10bce073c05e881100a601542cf8001000e00dc40680bd10220a0c2f386fb0d9218e4378891b0df218dc3fc84c1039e014c02a87fd005e04243df807b010a018c2e180690072027c1d4812900be00aa029c03d021e003c04f858500f6098a003c001007e073c02981530112) (ReplayFast.packedGroup 1 0x43b881f5002500060ac80030002162c00f40018006004c00380170b1600041f3805507ea029c002888f0212009402e80310b79))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459842 : (runProg 6 (evenMask 217) (s2459842,get4 s2459842 0) p2459842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h84 h90 h92 h110
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459842 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4069 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1125,Z2239,Z3284⟩,⟨⟨(R u7 Z339 7),Z4138,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1496,(R u121 Z2523 121),Z3617⟩,⟨Z641,Z1728,Z2769,Z3868⟩,⟨Z859,(R u101 (R u71 Z1988 71) 101),(R u121 Z2941 121),Z3967⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1169 71),(R u37 Z2291 37),Z3339⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4154,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u90 Z1533 90),Z2601,Z3689⟩,⟨(R Z702 u110 110),Z1799,Z2799,Z3897⟩,⟨(R u90 Z908 90),Z2059,(R u121 Z3132 121),Z4003⟩⟩,⟨⟨⟨Z152,Z4106,Z152,Z152⟩,(R u84 Z1220 84),Z2388,Z3436⟩,⟨(R u90 Z483 90),Z1562,Z2652,Z3757⟩,⟨(R u71 Z748 71),Z1867,Z2837,Z3929⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z2166 u110 110) u122 122),(R (R Z3207 u110 110) u122 122),(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4122,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u90 Z1331 90),Z2436,Z3540⟩,⟨(R Z567 u28 28),Z1616,(R u84 Z2692 84),Z3824⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),Z2887,(R Z3949 u76 76)⟩,⟨(R Z1072 u69 69),Z2220,Z3263,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4073 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,Z2243,Z3298⟩,⟨⟨(R u7 Z344 7),Z4142,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1500,Z2537,Z3642⟩,⟨(R Z651 u69 69),Z1753,Z2784,Z3878⟩,⟨(R u90 (R u84 Z892 84) 90),Z2011,(R (R u121 Z2945 121) u122 122),Z3971⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4093,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1175 71),(R Z2325 u110 110),Z3359⟩,⟨⟨(R u65 Z424 65),Z4158,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u90 Z1543 90),(R (R Z2616 u49 49) u59 59),Z3708⟩,⟨(R u7 Z710 7),Z1818,Z2807,Z3908⟩,⟨Z928,(R u121 Z2096 121),(R u121 Z3142 121),Z4007⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4110,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u121 (R u90 Z1268 90) 121),Z2404,Z3446⟩,⟨(R Z488 u76 76),Z1568,Z2659,Z3762⟩,⟨Z759,(R u37 Z1879 37),Z2855,(R Z3934 u124 124)⟩,⟨Z1023,Z2170,(R (R Z3232 u59 59) u61 61),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4126 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2460,Z3574⟩,⟨(R Z572 u28 28),Z1630,(R u101 Z2729 101),Z3829⟩,⟨Z799,(R u37 Z1908 37),Z2900,(R Z3953 u76 76)⟩,⟨Z1079,Z2224,Z3270,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4077 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1145 7),Z2260,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u71 Z363 71),Z4146,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1508,Z2579,Z3652⟩,⟨Z675,Z1758,Z2791,Z3882⟩,⟨(R u90 Z899 90),Z2028,(R u58 (R u57 Z2951 57) 58),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4097 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1191,Z2340,Z3385⟩,⟨⟨Z440,(R Z4162 u124 124),Z440,Z440⟩,(R Z1550 u96 96),Z2643,Z3721⟩,⟨Z728,Z1842,Z2813,Z3916⟩,⟨(R u84 Z944 84),(R u121 Z2109 121),(R u121 Z3150 121),Z4011⟩⟩,⟨⟨⟨Z261,Z4114,Z261,Z261⟩,(R u121 Z1280 121),Z2412,Z3469⟩,⟨Z499,Z1595,Z2674,Z3784⟩,⟨Z769,(R u101 Z1890 101),Z2867,(R Z3939 u76 76)⟩,⟨Z1032,(R Z2195 u59 59),Z3244,(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4130,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1468 u25 25),(R Z2482 u110 110),Z3589⟩,⟨Z609,(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3858⟩,⟨(R u1 Z814 1),(R u101 Z1937 101),Z2910,(R (R Z3957 u76 76) u124 124)⟩,⟨Z1098,Z2231,Z3274,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4083,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1158 71),(R (R Z2275 u76 76) u124 124),Z3324⟩,⟨⟨(R u71 Z369 71),(R Z4150 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1516,(R Z2591 u122 122),Z3660⟩,⟨Z681,Z1773,Z2795,Z3886⟩,⟨(R u90 (R u84 Z904 84) 90),Z2034,(R u121 Z3037 121),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4102,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1202,Z2345,Z3401⟩,⟨⟨Z453,(R Z4166 u124 124),Z453,Z453⟩,Z1557,Z2647,Z3753⟩,⟨(R u71 Z740 71),Z1846,Z2824,Z3924⟩,⟨(R u92 (R u84 Z998 84) 92),Z2145,Z3188,Z4015⟩⟩,⟨⟨⟨Z288,Z4118,Z288,Z288⟩,(R u90 Z1320 90),Z2430,Z3505⟩,⟨(R (R Z540 u76 76) u91 91),(R (R Z1604 u91 91) u96 96),(R u84 Z2683 84),Z3793⟩,⟨Z773,(R u101 Z1896 101),Z2881,(R (R Z3945 u76 76) u96 96)⟩,⟨Z1056,Z2207,Z3259,(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4134,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1476,Z2486,Z3613⟩,⟨Z631,(R u101 (R u65 Z1704 65) 101),Z2757,Z3862⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1962 7) 37),(R u121 Z2937 121),(R Z3963 u91 91)⟩,⟨Z1116,Z2235,Z3280,(R Z4065 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4070 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1126,Z2240,Z3285⟩,⟨⟨(R u7 Z340 7),Z4139,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1497,(R u121 Z2525 121),Z3618⟩,⟨Z644,Z1749,Z2773,Z3873⟩,⟨Z864,(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121),Z3968⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1171 71),(R u101 Z2317 101),Z3341⟩,⟨⟨(R u65 Z415 65),(R Z4155 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1534,Z2604,Z3690⟩,⟨(R Z703 u110 110),Z1813,Z2802,Z3898⟩,⟨Z909,Z2060,(R u121 Z3136 121),Z4004⟩⟩,⟨⟨⟨Z156,Z4107,Z156,Z156⟩,(R u84 Z1221 84),Z2389,Z3437⟩,⟨Z484,Z1563,Z2653,Z3758⟩,⟨(R u71 Z749 71),Z1868,Z2841,Z3930⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z2167 u122 122),(R (R Z3209 u110 110) u122 122),(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4123,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u90 Z1339 90) u122 122),Z2446,Z3545⟩,⟨(R Z569 u28 28),(R Z1627 u28 28),(R u37 Z2710 37),Z3825⟩,⟨Z778,Z1905,Z2888,(R Z3950 u76 76)⟩,⟨(R Z1073 u69 69),Z2221,Z3264,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4074 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1135 7),Z2250,Z3304⟩,⟨⟨Z360,Z4143,Z360,Z360⟩,Z1502,Z2541,Z3644⟩,⟨Z652,Z1754,Z2786,Z3879⟩,⟨(R u84 Z894 84),Z2022,(R u58 (R u57 Z2947 57) 58),Z3972⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4094,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2330,Z3372⟩,⟨⟨(R u65 Z430 65),(R Z4159 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u90 Z1544 90),(R (R Z2618 u49 49) u59 59),Z3710⟩,⟨(R u7 Z713 7),Z1824,Z2808,(R Z3909 u96 96)⟩,⟨Z932,(R u121 Z2100 121),(R u121 Z3143 121),Z4008⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4111 u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u121 (R u90 Z1270 90) 121),Z2408,Z3452⟩,⟨Z493,Z1569,Z2661,Z3763⟩,⟨Z761,(R u37 Z1880 37),Z2856,Z3935⟩,⟨Z1025,(R (R Z2191 u41 41) u59 59),(R (R Z3233 u59 59) u61 61),(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4127 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2461,Z3575⟩,⟨Z599,(R Z1631 u28 28),(R u101 Z2732 101),Z3830⟩,⟨(R (R Z805 u76 76) u96 96),(R u37 Z1912 37),Z2906,(R Z3954 u76 76)⟩,⟨Z1080,Z2227,Z3271,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4078 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1148 7),(R (R Z2272 u76 76) u124 124),Z3319⟩,⟨⟨(R u71 Z365 71),Z4147,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1509,Z2586,Z3654⟩,⟨Z676,Z1760,Z2792,Z3883⟩,⟨(R u90 (R u84 Z901 84) 90),Z2029,(R u58 (R u57 Z2952 57) 58),Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4098 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1196,Z2342,Z3388⟩,⟨⟨Z441,Z4163,Z441,Z441⟩,Z1553,Z2644,Z3722⟩,⟨(R u71 Z733 71),Z1843,Z2815,Z3919⟩,⟨(R u84 Z947 84),Z2112,Z3158,Z4012⟩⟩,⟨⟨⟨Z264,Z4115,Z264,Z264⟩,(R u92 (R u90 Z1315 90) 92),Z2414,Z3500⟩,⟨Z500,(R (R Z1600 u91 91) u96 96),Z2676,Z3787⟩,⟨Z770,(R u101 Z1891 101),Z2869,(R Z3941 u76 76)⟩,⟨(R Z1046 u5 5),Z2198,Z3246,(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4131,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1469 u25 25) u61 61),(R Z2483 u110 110),Z3591⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1692 65) 101),(R u101 Z2745 101),Z3859⟩,⟨(R u1 Z823 1),(R u101 Z1938 101),Z2911,(R Z3958 u76 76)⟩,⟨Z1100,Z2232,Z3277,(R Z4062 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4084,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1163 71),Z2276,Z3325⟩,⟨⟨(R u71 Z370 71),Z4151,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1520,(R Z2592 u122 122),Z3663⟩,⟨Z690,Z1787,Z2796,Z3889⟩,⟨(R u90 (R u84 Z905 84) 90),Z2051,(R u121 Z3039 121),(R Z4000 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4103,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1205 u20 20),Z2382,Z3432⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,Z1558,Z2648,Z3754⟩,⟨(R u71 Z742 71),Z1852,Z2829,Z3926⟩,⟨(R u84 Z999 84),Z2152,Z3199,Z4016⟩⟩,⟨⟨⟨Z290,Z4119,Z290,Z290⟩,(R u92 (R u90 Z1325 90) 92),Z2432,Z3506⟩,⟨(R (R Z544 u76 76) u91 91),Z1608,Z2685,Z3806⟩,⟨Z774,(R u101 Z1898 101),Z2883,(R Z3946 u76 76)⟩,⟨Z1058,Z2217,Z3260,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4135,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1487,(R Z2487 u110 110),Z3614⟩,⟨Z632,Z1712,Z2762,Z3863⟩,⟨(R u65 Z851 65),(R u37 (R u7 Z1971 7) 37),(R u121 Z2938 121),Z3964⟩,⟨Z1121,Z2236,Z3281,(R Z4066 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4071 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1127,Z2241,Z3292⟩,⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1498,(R u121 Z2529 121),Z3619⟩,⟨(R Z646 u69 69),Z1750,Z2780,Z3874⟩,⟨Z871,(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121),Z3969⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4091,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1172 71),(R u101 Z2320 101),Z3351⟩,⟨⟨(R u65 Z418 65),Z4156,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1535,Z2613,Z3691⟩,⟨(R Z704 u110 110),Z1814,Z2803,Z3902⟩,⟨(R u90 Z910 90),Z2061,(R u121 Z3137 121),Z4005⟩⟩,⟨⟨⟨Z159,Z4108,Z159,Z159⟩,(R u84 Z1227 84),Z2392,Z3439⟩,⟨(R u90 Z485 90),Z1565,Z2655,Z3759⟩,⟨(R u71 Z751 71),(R u37 Z1873 37),Z2843,Z3932⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z2168 u110 110) u122 122),(R (R Z3210 u110 110) u122 122),(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4124,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1358,Z2456,Z3550⟩,⟨(R Z570 u28 28),(R Z1628 u28 28),(R u37 Z2716 37),Z3826⟩,⟨Z780,(R u37 Z1906 37),Z2892,(R Z3951 u76 76)⟩,⟨(R Z1075 u69 69),Z2222,Z3268,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4075 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1139 7),Z2251,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u71 Z361 71),(R Z4144 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1503,(R Z2564 u49 49),Z3645⟩,⟨Z670,Z1755,Z2788,Z3880⟩,⟨(R u90 Z895 90),Z2023,(R u58 (R u57 Z2948 57) 58),Z3973⟩⟩,⟨⟨⟨Z87,Z4095,Z87,Z87⟩,Z1184,Z2332,Z3382⟩,⟨⟨(R u65 Z431 65),Z4160,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u90 Z1545 90),Z2641,Z3716⟩,⟨(R u7 Z720 7),Z1831,Z2810,(R Z3910 u96 96)⟩,⟨Z935,(R u121 Z2102 121),(R u121 Z3144 121),Z4009⟩⟩,⟨⟨⟨Z247,Z4112,Z247,Z247⟩,(R u121 (R u90 Z1271 90) 121),Z2409,Z3454⟩,⟨Z496,Z1571,Z2664,Z3764⟩,⟨Z764,(R u37 (R Z1888 u5 5) 37),Z2858,Z3936⟩,⟨Z1028,(R (R Z2193 u41 41) u59 59),(R (R Z3234 u59 59) u61 61),(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4128,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1366 u28 28) u59 59),Z2479,Z3578⟩,⟨Z602,(R Z1632 u28 28),(R u101 Z2734 101),Z3831⟩,⟨(R (R Z809 u76 76) u96 96),(R u37 Z1913 37),Z2907,(R Z3955 u76 76)⟩,⟨Z1087,Z2229,Z3272,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4079,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1149 7),(R (R Z2273 u76 76) u124 124),Z3321⟩,⟨⟨(R u71 Z367 71),Z4148,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1514,(R Z2588 u122 122),Z3656⟩,⟨Z678,Z1761,Z2793,Z3884⟩,⟨(R u84 Z902 84),Z2030,(R u58 (R u57 Z2954 57) 58),(R Z3977 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4099,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1197,Z2343,Z3390⟩,⟨⟨Z444,Z4164,Z444,Z444⟩,Z1554,Z2645,Z3724⟩,⟨(R u71 Z736 71),Z1844,Z2817,Z3920⟩,⟨(R u84 Z950 84),Z2117,(R Z3182 u61 61),Z4013⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4116,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u92 (R u90 Z1316 90) 92),Z2418,Z3501⟩,⟨Z503,(R (R Z1601 u91 91) u96 96),(R u84 Z2677 84),Z3789⟩,⟨Z771,(R u101 Z1892 101),Z2871,(R (R Z3943 u76 76) u91 91)⟩,⟨Z1051,Z2201,Z3247,(R (R Z4047 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4132,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1470 u25 25) u61 61),(R Z2484 u110 110),Z3593⟩,⟨Z628,(R u101 (R u65 Z1698 65) 101),Z2748,Z3860⟩,⟨(R u65 Z843 65),(R u101 Z1941 101),(R u121 Z2935 121),(R Z3959 u76 76)⟩,⟨Z1102,Z2233,Z3278,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4086,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1165 71),(R u37 Z2278 37),Z3328⟩,⟨⟨Z387,Z4152,Z387,Z387⟩,(R u90 Z1531 90),(R Z2593 u122 122),Z3665⟩,⟨Z699,Z1788,Z2797,(R Z3895 u76 76)⟩,⟨(R u84 Z906 84),Z2054,(R (R Z3050 u91 91) u124 124),Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4104,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1209 84),Z2383,Z3433⟩,⟨(R u90 Z472 90),Z1559,Z2649,Z3755⟩,⟨(R u71 Z745 71),Z1853,Z2833,Z3927⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2158,(R (R Z3205 u110 110) u122 122),(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z293,Z4120,Z293,Z293⟩,(R u92 (R u90 Z1326 90) 92),Z2434,Z3524⟩,⟨Z551,Z1609,(R u84 Z2686 84),Z3820⟩,⟨Z775,(R u101 Z1899 101),Z2884,(R Z3947 u76 76)⟩,⟨Z1060,Z2218,Z3261,Z4051⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4136,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1494,(R u121 Z2516 121),Z3615⟩,⟨Z635,Z1724,Z2766,Z3864⟩,⟨(R u65 Z853 65),(R u37 (R u7 Z1973 7) 37),(R u121 Z2939 121),(R Z3965 u96 96)⟩,⟨Z1123,Z2237,Z3282,(R Z4067 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4072 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1128,Z2242,Z3293⟩,⟨⟨(R u7 Z342 7),Z4141,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1499,(R u121 Z2532 121),Z3620⟩,⟨(R Z647 u69 69),Z1752,Z2781,Z3875⟩,⟨(R u84 Z891 84),(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121),Z3970⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4092,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1174 71),(R u101 Z2322 101),Z3353⟩,⟨⟨(R u65 Z421 65),Z4157,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1536,(R (R Z2615 u49 49) u59 59),Z3696⟩,⟨(R u7 Z707 7),Z1817,Z2806,(R Z3906 u91 91)⟩,⟨Z917,(R u121 Z2093 121),(R u121 Z3138 121),Z4006⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4109,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1232 u96 96),Z2401,Z3445⟩,⟨(R u90 Z486 90),Z1566,Z2658,Z3760⟩,⟨Z758,(R u37 Z1875 37),Z2850,(R Z3933 u124 124)⟩,⟨(R u84 Z1019 84),(R (R Z2169 u110 110) u122 122),Z3211,(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4125,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2458,Z3572⟩,⟨(R Z571 u28 28),(R Z1629 u28 28),(R (R Z2722 u49 49) u61 61),Z3828⟩,⟨Z788,(R u37 Z1907 37),Z2896,(R Z3952 u76 76)⟩,⟨Z1076,Z2223,Z3269,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4076 u96 96) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1141 7),Z2254,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u71 Z362 71),Z4145,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1504,Z2573,Z3651⟩,⟨Z673,Z1756,Z2790,Z3881⟩,⟨Z897,Z2025,(R u58 (R u57 Z2949 57) 58),Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4096,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1186,Z2333,Z3384⟩,⟨⟨Z436,Z4161,Z436,Z436⟩,Z1546,Z2642,Z3719⟩,⟨(R u7 Z723 7),Z1839,Z2811,Z3914⟩,⟨(R Z940 u20 20),(R u121 Z2106 121),(R u121 Z3149 121),Z4010⟩⟩,⟨⟨⟨Z259,Z4113,Z259,Z259⟩,(R u121 Z1279 121),Z2411,Z3465⟩,⟨Z497,Z1594,(R Z2670 u20 20),Z3776⟩,⟨Z768,(R u101 Z1889 101),Z2859,Z3938⟩,⟨Z1030,(R (R Z2194 u41 41) u59 59),(R Z3236 u59 59),(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4129,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1447,Z2480,Z3579⟩,⟨Z605,(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),Z3854⟩,⟨Z811,(R u101 Z1934 101),Z2909,(R Z3956 u76 76)⟩,⟨Z1091,Z2230,Z3273,Z4060⟩⟩⟩,⟨⟨⟨⟨Z35,Z4080,Z35,Z35⟩,Z1151,(R (R Z2274 u76 76) u124 124),Z3322⟩,⟨⟨(R u71 Z368 71),Z4149,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1515,(R Z2589 u122 122),Z3658⟩,⟨Z679,Z1765,Z2794,Z3885⟩,⟨(R u84 Z903 84),Z2031,(R u121 Z3036 121),Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1198,Z2344,Z3395⟩,⟨⟨Z451,(R Z4165 u124 124),Z451,Z451⟩,Z1556,Z2646,Z3752⟩,⟨(R u71 Z739 71),Z1845,Z2821,Z3922⟩,⟨(R Z969 u91 91),(R Z2139 u41 41),Z3186,(R Z4014 u124 124)⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,(R u92 (R u90 Z1317 90) 92),Z2420,Z3503⟩,⟨Z512,(R (R Z1602 u91 91) u96 96),(R u84 Z2680 84),Z3791⟩,⟨Z772,(R u101 Z1895 101),Z2880,(R Z3944 u76 76)⟩,⟨Z1054,Z2202,Z3258,(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4133,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1473 u25 25) u61 61),(R Z2485 u110 110),Z3596⟩,⟨Z629,(R u101 (R u65 Z1703 65) 101),Z2753,Z3861⟩,⟨(R u65 Z847 65),(R Z1957 u110 110),(R u121 Z2936 121),Z3961⟩,⟨Z1112,Z2234,Z3279,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4087,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),(R u37 Z2285 37),Z3333⟩,⟨⟨(R u1 Z392 1),Z4153,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u90 Z1532 90),Z2594,Z3666⟩,⟨(R Z701 u110 110),Z1791,Z2798,(R Z3896 u76 76)⟩,⟨(R u90 Z907 90),Z2057,(R (R Z3077 u28 28) u59 59),(R Z4002 u96 96)⟩⟩,⟨⟨⟨Z141,Z4105,Z141,Z141⟩,(R u84 Z1215 84),Z2385,Z3434⟩,⟨(R u90 Z476 90),Z1560,Z2650,Z3756⟩,⟨(R u71 Z746 71),Z1865,Z2834,Z3928⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z2164 u110 110) u122 122),(R Z3206 u122 122),(R (R Z4035 u91 91) u96 96)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4121,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u92 (R u90 Z1328 90) 92),Z2435,Z3528⟩,⟨Z553,Z1610,(R u84 Z2689 84),Z3823⟩,⟨Z776,(R u101 Z1901 101),Z2885,(R Z3948 u76 76)⟩,⟨Z1067,Z2219,Z3262,Z4052⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4137 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1495,(R u121 Z2519 121),Z3616⟩,⟨Z638,Z1726,Z2768,Z3866⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1974 7) 37),(R u121 Z2940 121),Z3966⟩,⟨Z1124,Z2238,Z3283,(R Z4068 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459842 ok2459842)
