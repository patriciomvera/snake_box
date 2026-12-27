import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2369363 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751766673) (lf 9298167940976408625308) (lf 105563317338136)) (node (lf 14027202705) (lf 16980123829) (lf 15906726059) (lf 1695926)) (node (lf 10478164982626875768844) (lf 44535120437257) (lf 17114816699) (lf 125359358771296)) (node (lf 8412490009117514285188) (lf 186923151433748) (lf 3522881) (lf 8412490009117514285188))) (node (node (lf 13221798021) (lf 12550824099) (lf 123709890961617) (lf 10469531676)) (node (lf 117108257235091) (lf 140200686117051) (lf 132507057823949) (lf 13087801408)) (node (lf 1318945) (lf 12175328519692063703106) (lf 1024097) (lf 1318945)) (node (lf 1333091880732508168) (lf 118761350283414) (lf 3359067) (lf 1333091880732508168))) (node (node (lf 110512261111941) (lf 105015642841239) (lf 1603340847750348836) (lf 138549740404776)) (node (lf 1252017190627065862) (lf 12953575601) (lf 140203907735787) (lf 1884227)) (node (lf 123708011454617) (lf 14832738501) (lf 3211529) (lf 123708011454617)) (node (lf 837765199746654370) (lf 14832853147) (lf 3219847) (lf 837765199746654370))) (node (node (lf 1187975) (lf 106115288604825) (lf 1044962122311188646) (lf 105565196386356)) (node (lf 101715631349909) (lf 112713432342661) (lf 1085498367919390896) (lf 15034081376)) (node (lf 55528894308389) (lf 132505178579089) (lf 3178785) (lf 55528894308389)) (node (lf 1450033) (lf 139103053766869) (lf 1105999) (lf 1450033)))) (node (node (node (lf 1204359) (lf 132504104607913) (lf 17114603743) (lf 13892780056)) (node (lf 10403094675) (lf 12148121757) (lf 9224444023324234498218) (lf 1884342)) (node (lf 14832345229) (lf 1477224663142137864) (lf 16980599005) (lf 17047486560)) (node (lf 127004935774371) (lf 990910679573217428) (lf 3408201) (lf 127004935774371))) (node (node (lf 1122439) (lf 169328347742228) (lf 1013431976714698912) (lf 131951865233436)) (node (lf 99516339658901) (lf 140200686117039) (lf 132507057627309) (lf 116561118134336)) (node (lf 53330676293657) (lf 1925325) (lf 8389402689) (lf 53330676293657)) (node (lf 128104447385737) (lf 14564368585) (lf 3375461) (lf 128104447385737))) (node (node (lf 110512261243017) (lf 855785096552530070) (lf 1062977070778040516) (lf 105564659515436)) (node (lf 10671562903) (lf 581699) (lf 140203773485287) (lf 2080835)) (node (lf 1335331) (lf 647239) (lf 3260687) (lf 1335331)) (node (lf 1417261) (lf 9224371956933029675162) (lf 3473789) (lf 1417261))) (node (node (lf 1433735) (lf 172627486793754) (lf 128108608659657) (lf 116560312827956)) (node (lf 7969822190145161576584) (lf 125908377247941) (lf 2056403) (lf 1884367)) (node (lf 125905424130211) (lf 132506252353681) (lf 3522857) (lf 125905424130211)) (node (lf 62125695672361) (lf 123709890928797) (lf 15033491552) (lf 62125695672361)))) (node (node (node (lf 1597603) (lf 8855234388183685070992) (lf 17114587295) (lf 15436283928)) (node (lf 7748434236364146507923) (lf 864793395117523100) (lf 68727060930605) (lf 105565599039546)) (node (lf 12819112095) (lf 7969930299079227113608) (lf 140204578693311) (lf 17047519332)) (node (lf 127005875298467) (lf 14564352199) (lf 3195211) (lf 127005875298467))) (node (node (lf 1122313) (lf 169328347742228) (lf 15772459235) (lf 12215189544)) (node (lf 117110136316053) (lf 140200551866527) (lf 139104127393965) (lf 131954281152576)) (node (lf 123705863954585) (lf 1925315) (lf 7584096321) (lf 123705863954585)) (node (lf 8560118005452542083208) (lf 14564270233) (lf 3539301) (lf 8560118005452542083208))) (node (node (lf 24740957921293) (lf 106115288719541) (lf 1062977070777794724) (lf 116559775957036)) (node (lf 12282224791) (lf 1859779) (lf 9372022478413690945710) (lf 123158724870216)) (node (lf 11476983971) (lf 1958095) (lf 3375385) (lf 11476983971)) (node (lf 12819243183) (lf 53332555767837) (lf 10469212167) (lf 12819243183))) (node (node (lf 1140957193) (lf 9224227823600260169882) (lf 128108608430249) (lf 131953475846196)) (node (lf 50031738724379) (lf 7822338331541218279556) (lf 1728691) (lf 16913129596)) (node (lf 95119098552453) (lf 14698586323) (lf 3391797) (lf 95119098552453)) (node (lf 106114751783085) (lf 139103053717709) (lf 16107233392) (lf 106114751783085)))) (node (node (node (lf 11074084997) (lf 12148170899) (lf 12986944728738600452128) (lf 94568469331996)) (node (lf 46732801155093) (lf 1564735) (lf 132507057873069) (lf 131953878499386)) (node (lf 14966579355) (lf 8560262142083443753096) (lf 140204511576254) (lf 138554572243056)) (node (lf 1384489) (lf 14967005383) (lf 3424597) (lf 1384489))) (node (node (lf 84122371432581) (lf 12148056213) (lf 15772442787) (lf 123156577386536)) (node (lf 6641530511650192507012) (lf 9371810785588751483038) (lf 9298226494919463764140) (lf 1695939)) (node (lf 123705863938193) (lf 7315497029) (lf 3449251) (lf 123705863938193)) (node (lf 32438747504683) (lf 1794139) (lf 3482023) (lf 32438747504683))) (node (node (lf 647185) (lf 106115288719513) (lf 127008828350631) (lf 131952938975276)) (node (lf 1261021641035644936) (lf 55531042021381) (lf 132507192107217) (lf 17047289928)) (node (lf 8338730055520019054755) (lf 132505178579145) (lf 3490073) (lf 8338730055520019054755)) (node (lf 12819226791) (lf 68725718556701) (lf 12483354682) (lf 12819226791))) (node (node (lf 11879456905) (lf 16980074669) (lf 132506789159081) (lf 12886392896)) (node (lf 981871590655615122) (lf 1468216364241534982) (lf 16980599003) (lf 15436775508)) (node (lf 125905424130181) (lf 14698569875) (lf 3522869) (lf 125905424130181)) (node (lf 132504104607919) (lf 8265136760400524181660) (lf 85772107743256) (lf 132504104607919))))) (node (node (node (node (lf 1106053) (lf 132504104607917) (lf 1826911) (lf 13087473688)) (node (lf 7674638256168252833928) (lf 12953428125) (lf 16040943843) (lf 14228570196)) (node (lf 10537361557) (lf 1477224663142154308) (lf 2072701) (lf 15436873824)) (node (lf 8412526040113556504708) (lf 186922681532436) (lf 3547567) (lf 8412526040113556504708))) (node (node (lf 73735) (lf 12550824083) (lf 123709890896033) (lf 10469629980)) (node (lf 117108525670547) (lf 106115691372719) (lf 132507057823917) (lf 109964048269376)) (node (lf 35736342732825) (lf 1695949) (lf 1024065) (lf 35736342732825)) (node (lf 1333091880732491784) (lf 122060287819926) (lf 3318163) (lf 1333091880732491784))) (node (node (lf 92919001391241) (lf 100617327796375) (lf 195719848296484) (lf 17047027752)) (node (lf 100615582834835) (lf 12953575585) (lf 140203907735783) (lf 1884355)) (node (lf 123708011454609) (lf 15906480325) (lf 3162383) (lf 123708011454609)) (node (lf 1053937981860438178) (lf 14967070875) (lf 3391869) (lf 1053937981860438178))) (node (node (lf 1302673) (lf 864792845361676440) (lf 1071984270166769830) (lf 13087703092)) (node (lf 6789122479188201341064) (lf 125908377215173) (lf 1085498367650955440) (lf 15301640271)) (node (lf 55528894341157) (lf 132506252353737) (lf 3408169) (lf 55528894341157)) (node (lf 26941189365801) (lf 121510733455517) (lf 1695879) (lf 26941189365801)))) (node (node (node (lf 1335431) (lf 132503030800529) (lf 15101321375) (lf 116558433779736)) (node (lf 12013707411) (lf 16980025517) (lf 1941613) (lf 16107618416)) (node (lf 2214846487) (lf 114912455614661) (lf 16980484317) (lf 15436906596)) (node (lf 100617059377319) (lf 972894631594852500) (lf 3457353) (lf 100617059377319))) (node (node (lf 1237127) (lf 20669964324) (lf 1013431976446263456) (lf 138548935098396)) (node (lf 117108525703317) (lf 140200686117023) (lf 139104127590605) (lf 123158187999296)) (node (lf 87046201075363972919820304) (lf 1794255) (lf 925793) (lf 87046201075363972919820304)) (node (lf 6789194545579406164104) (lf 14564368537) (lf 3391845) (lf 6789194545579406164104))) (node (node (lf 6198790635083801870468) (lf 828762948696850582) (lf 1062977070778040484) (lf 13087637548)) (node (lf 12282175639) (lf 1614019) (lf 140203773452463) (lf 2080963)) (node (lf 11208532131) (lf 1712335) (lf 3293455) (lf 11208532131)) (node (lf 11068532859376786292772) (lf 1810525) (lf 3539325) (lf 11068532859376786292772))) (node (node (lf 1433759) (lf 12819325107) (lf 128108608659625) (lf 123157382692916)) (node (lf 7969822190145161560200) (lf 117111747289221) (lf 2056371) (lf 16107044943)) (node (lf 125905692565667) (lf 8265082710607389065360) (lf 3522861) (lf 125905692565667)) (node (lf 62126769446953) (lf 139103322218701) (lf 15301927012) (lf 62126769446953)))) (node (node (node (lf 873787397950718084) (lf 12282405043) (lf 9371954918371161129118) (lf 131951596797976)) (node (lf 1220629) (lf 1135012671697354908) (lf 68726792429613) (lf 13893058618)) (node (lf 14966595743) (lf 8560226109437932765320) (lf 140203773386943) (lf 16108011632)) (node (lf 127005875364007) (lf 14967054535) (lf 3244363) (lf 127005875364007))) (node (node (lf 22541666230281) (lf 12148170917) (lf 15369789603) (lf 105564391079976)) (node (lf 117108525670533) (lf 140200551833775) (lf 9298240007368016167084) (lf 138551351017536)) (node (lf 123708011454623) (lf 1925339) (lf 3195139) (lf 123708011454623)) (node (lf 8560118009301034123400) (lf 123709622493385) (lf 3285391) (lf 8560118009301034123400))) (node (node (lf 24740957888517) (lf 101717107974313) (lf 131407277777095) (lf 123156845821996)) (node (lf 6715326495144419672198) (lf 1613893) (lf 1974385) (lf 15436677192)) (node (lf 12013854883) (lf 1712209) (lf 3408153) (lf 12013854883)) (node (lf 16040468655) (lf 68725987057693) (lf 11543830572) (lf 16040468655))) (node (node (lf 3288473609) (lf 12953542837) (lf 132506789388489) (lf 138550545711156)) (node (lf 120407194837147) (lf 8412634141899923931268) (lf 137454121795762) (lf 2080847)) (node (lf 125905692598437) (lf 14295916691) (lf 3424565) (lf 125905692598437)) (node (lf 132503030849709) (lf 121510330736797) (lf 16912539772) (lf 132503030849709)))) (node (node (node (lf 13221568645) (lf 12550856883) (lf 123710025212121) (lf 98966515908636)) (node (lf 46732801187861) (lf 35738356244527) (lf 139104127639781) (lf 138550948364346)) (node (lf 12819095703) (lf 647245) (lf 140203706269886) (lf 17047617648)) (node (lf 10920688686960707141640) (lf 14966907031) (lf 3473749) (lf 10920688686960707141640))) (node (node (lf 92918464454789) (lf 828761849185206420) (lf 1876069) (lf 125355600674856)) (node (lf 7822122132367603810436) (lf 1581121) (lf 9298240007367613317292) (lf 14228676692)) (node (lf 123708011454621) (lf 14027432133) (lf 3482023) (lf 123708011454621)) (node (lf 32438613270563) (lf 6376104027) (lf 3252619) (lf 32438613270563))) (node (node (lf 647199) (lf 101717107875993) (lf 131407143297191) (lf 138550008840236)) (node (lf 1261025489527685128) (lf 97926090784102505085681668) (lf 132507057856721) (lf 14227767375)) (node (lf 1351717) (lf 114912724066449) (lf 3522841) (lf 1351717)) (node (lf 16040452263) (lf 123709890978005) (lf 12885426183) (lf 16040452263))) (node (node (lf 14026940553) (lf 16980074653) (lf 1925227) (lf 1597622)) (node (lf 981886983952629915) (lf 15503794375) (lf 16980598971) (lf 131955623329876)) (node (lf 125906229502117) (lf 1744981) (lf 3359035) (lf 125906229502117)) (node (lf 106114751766697) (lf 9298167940976811344028) (lf 92369177608216) (lf 106114751766697))))) (node (node (node (node (lf 1335429) (lf 132503030833297) (lf 15101321435) (lf 109961363914776)) (node (lf 1812127763) (lf 16980123821) (lf 16846282987) (lf 15033876576)) (node (lf 10805813397) (lf 1477220814650114056) (lf 208915598770268) (lf 131956428636256)) (node (lf 1368103) (lf 1531274456545656852) (lf 3195205) (lf 1368103))) (node (node (lf 188423) (lf 6863008549520194945170) (lf 1013431976714764496) (lf 123155772080156)) (node (lf 117110136283283) (lf 106115691372703) (lf 139104396091597) (lf 12885549120)) (node (lf 53328528777241) (lf 1679555) (lf 8389533793) (lf 53328528777241)) (node (lf 128104447402149) (lf 122059885166742) (lf 3490145) (lf 128104447402149))) (node (node (lf 110511187435657) (lf 105015642742935) (lf 1603340847750348836) (lf 98967589650476)) (node (lf 10268893331) (lf 869299194036617376) (lf 132507192058031) (lf 16107724912)) (node (lf 7084274890716363292816) (lf 15906611405) (lf 3211535) (lf 7084274890716363292816)) (node (lf 1053944579064430763) (lf 14698569883) (lf 3416479) (lf 1053944579064430763))) (node (node (lf 1433745) (lf 1531963) (lf 1071983720075411622) (lf 12080242740)) (node (lf 7969822190145161576596) (lf 117111478853765) (lf 1085497268139327664) (lf 15302516836)) (node (lf 95119098552483) (lf 123709085524113) (lf 3424553) (lf 95119098552483)) (node (lf 35737416605737) (lf 123709890928845) (lf 14228185172) (lf 35737416605737)))) (node (node (node (lf 1335443) (lf 132504104607889) (lf 140202833862815) (lf 123155503644696)) (node (lf 12013723795) (lf 16980025501) (lf 68727060930661) (lf 16912924796)) (node (lf 2080595991) (lf 110514274869385) (lf 139105000063196) (lf 131956697071716)) (node (lf 127005338443943) (lf 990909030104334484) (lf 3490121) (lf 127005338443943))) (node (node (lf 1368199) (lf 20669964308) (lf 1013430876934635680) (lf 17046929436)) (node (lf 99516071190661) (lf 140200551866551) (lf 139104127590573) (lf 125357211287616)) (node (lf 123705863954589) (lf 1925327) (lf 925761) (lf 123705863954589)) (node (lf 8560118009301034123428) (lf 15101272265) (lf 3457381) (lf 8560118009301034123428))) (node (node (lf 7379382255801213173892) (lf 855785096552431766) (lf 1044961022799544484) (lf 11543371820)) (node (lf 100615985488019) (lf 1630403) (lf 8855513644349823500462) (lf 13422420040)) (node (lf 12013838499) (lf 1695943) (lf 3227927) (lf 12013838499)) (node (lf 11068532859376786243596) (lf 51133398294557) (lf 3383707) (lf 11068532859376786243596))) (node (node (lf 927837191354318982) (lf 12819325099) (lf 132506789404873) (lf 125356405981236)) (node (lf 32437673631771) (lf 125908377182341) (lf 1859795) (lf 16107823216)) (node (lf 125906229436579) (lf 8855378520966094717072) (lf 3309873) (lf 125906229436579)) (node (lf 91882494649641645491191824) (lf 123709890863261) (lf 1884167) (lf 91882494649641645491191824)))) (node (node (node (lf 1089541) (lf 12550840499) (lf 1843297) (lf 138548666662936)) (node (lf 29139004497941) (lf 1135012671697289372) (lf 132507057873125) (lf 123157785346106)) (node (lf 10671579287) (lf 8560262138234951729288) (lf 140204511707358) (lf 16913318012)) (node (lf 6715398561535624495238) (lf 14967054487) (lf 3244369) (lf 6715398561535624495238))) (node (node (lf 40134926082057) (lf 99517816152213) (lf 15772475619) (lf 11274936360)) (node (lf 117110136348821) (lf 140200551833759) (lf 8855504637150434525356) (lf 17047224384)) (node (lf 106113677893785) (lf 1053962173398220994) (lf 3227907) (lf 106113677893785)) (node (lf 8560118009301034107016) (lf 123709622493337) (lf 3408241) (lf 8560118009301034107016))) (node (node (lf 42334217805837) (lf 101717107974297) (lf 131407277777063) (lf 125355869110316)) (node (lf 1253401) (lf 55531042054213) (lf 7584194641) (lf 131954818023496)) (node (lf 15235080355) (lf 101553901350691461298487312) (lf 3424537) (lf 15235080355)) (node (lf 12819226795) (lf 68725718556749) (lf 12080701492) (lf 12819226795))) (node (node (lf 3288604689) (lf 12953542813) (lf 132506789388457) (lf 17047126068)) (node (lf 120407060603027) (lf 8412670172895966150788) (lf 17114833147) (lf 2080975)) (node (lf 99517145063557) (lf 1794259) (lf 3473717) (lf 99517145063557)) (node (lf 106114751783081) (lf 139103053717661) (lf 2080775) (lf 106114751783081)))) (node (node (node (lf 11074183301) (lf 12282388643) (lf 123710025212113) (lf 12215091228)) (node (lf 86321931657363) (lf 35738356244511) (lf 139104127639725) (lf 17047175226)) (node (lf 14966579351) (lf 745551) (lf 1148555359906676926) (lf 17047715964)) (node (lf 1333091880732508196) (lf 122060287918278) (lf 3490133) (lf 1333091880732508196))) (node (node (lf 110510650499205) (lf 101717107957927) (lf 195720318328900) (lf 15436415016)) (node (lf 7822230220957683957892) (lf 1441187619047604256) (lf 1957999) (lf 15033983072)) (node (lf 106113677861009) (lf 14832771277) (lf 3514795) (lf 106113677861009)) (node (lf 58827831877675) (lf 1558297154291458074) (lf 3449251) (lf 58827831877675))) (node (node (lf 647215) (lf 106115288703145) (lf 1071984270166999238) (lf 17047060524)) (node (lf 1261025489527668744) (lf 117111747322053) (lf 1085498367919587536) (lf 14228774996)) (node (lf 29140078370853) (lf 132506252353741) (lf 3391773) (lf 29140078370853)) (node (lf 16040583343) (lf 139103322218715) (lf 12886007872) (lf 16040583343))) (node (node (lf 11879587985) (lf 12953493677) (lf 16040960235) (lf 13423263816)) (node (lf 1286173) (lf 8486430125394151096454) (lf 17114816747) (lf 138552693194836)) (node (lf 125906229436549) (lf 186923151433796) (lf 3408193) (lf 125906229436549)) (node (lf 97318390276241) (lf 9298167940976811278492) (lf 94568200896536) (lf 97318390276241))))) (node (node (node (node (lf 1597573) (lf 106114751733905) (lf 140202833862875) (lf 10201194520)) (node (lf 10134659219) (lf 16980123805) (lf 16040943787) (lf 15302312036)) (node (lf 14832345237) (lf 1477224663142154248) (lf 16980599021) (lf 138553498501216)) (node (lf 100616656707747) (lf 990910679573217476) (lf 3227975) (lf 100616656707747))) (node (node (lf 581639) (lf 1482805) (lf 1013431976714764448) (lf 15436316700)) (node (lf 86321931657349) (lf 140200686117047) (lf 139104396091565) (lf 13893107776)) (node (lf 53330676293661) (lf 1794253) (lf 8389533761) (lf 53330676293661)) (node (lf 97318121824393) (lf 15101272277) (lf 3514795) (lf 97318121824393))) (node (node (lf 110512261177481) (lf 855785096552530086) (lf 130307497435301) (lf 12215222316)) (node (lf 100615985504407) (lf 565315) (lf 140203907735727) (lf 16913031292)) (node (lf 8264866511433774596240) (lf 663631) (lf 3244303) (lf 8264866511433774596240)) (node (lf 1053944578930204834) (lf 16846119067) (lf 3441021) (lf 1053944578930204834))) (node (node (lf 1302663) (lf 172627486793770) (lf 132506789404901) (lf 13893009460)) (node (lf 7969822186296669536392) (lf 125907571875973) (lf 2056419) (lf 1884239)) (node (lf 99517145063587) (lf 132505178546321) (lf 3457321) (lf 99517145063587)) (node (lf 26941055115281) (lf 139103322218709) (lf 15033171975) (lf 26941055115281)))) (node (node (node (lf 1597587) (lf 7084346957107568115856) (lf 17114587355) (lf 125354526933016)) (node (lf 12013756563) (lf 16979959965) (lf 62129722662957) (lf 2080950)) (node (lf 10805829783) (lf 8560262142083443769540) (lf 140204578824415) (lf 138553766936676)) (node (lf 127005875314855) (lf 990910679573102740) (lf 3539273) (lf 127005875314855))) (node (node (lf 1630343) (lf 169328347742228) (lf 15504023779) (lf 98967321215016)) (node (lf 117108257235077) (lf 140200551866543) (lf 130307497500845) (lf 15436611648)) (node (lf 106113677910169) (lf 1794243) (lf 794689) (lf 106113677910169)) (node (lf 8560081976655523119240) (lf 15101272217) (lf 3506533) (lf 8560081976655523119240))) (node (node (lf 7379454313395251101828) (lf 855784546461073558) (lf 1062975421309026468) (lf 13892943916)) (node (lf 12282159251) (lf 1728707) (lf 9372026984762365821102) (lf 116561655005256)) (node (lf 15235063971) (lf 1827023) (lf 3277079) (lf 15235063971)) (node (lf 3288719399) (lf 68725987057749) (lf 10201653272) (lf 3288719399))) (node (node (lf 1187857) (lf 12819325083) (lf 132506789404841) (lf 15436513332)) (node (lf 32437539397651) (lf 8412670172896167502018) (lf 1859763) (lf 16912449615)) (node (lf 99517413531813) (lf 1745107) (lf 3375413) (lf 99517413531813)) (node (lf 97318524526761) (lf 139103322218653) (lf 1884295) (lf 97318524526761)))) (node (node (node (lf 10000343173) (lf 12148170915) (lf 6510321745) (lf 17046896664)) (node (lf 46731190542357) (lf 1135009372759752860) (lf 139104396091627) (lf 15436562490)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 140204511707326) (lf 2080998)) (node (lf 8486285992611741450374) (lf 14564253847) (lf 3391829) (lf 8486285992611741450374))) (node (node (lf 79791760605864921497911300) (lf 12416622757) (lf 15504007331) (lf 116559507521576)) (node (lf 117110136283269) (lf 7084410014100092207262) (lf 9298240007368015970476) (lf 1597519)) (node (lf 123705863938201) (lf 6241755205) (lf 3416479) (lf 123705863938201)) (node (lf 1400875) (lf 123709622395033) (lf 3457393) (lf 1400875))) (node (node (lf 918828892453707908) (lf 106115288719529) (lf 131407143526599) (lf 15436447788)) (node (lf 1261025489527685140) (lf 55531042086981) (lf 13577312605488510795824) (lf 138551887888456)) (node (lf 12013887651) (lf 123709085556937) (lf 3473689) (lf 12013887651)) (node (lf 16040452267) (lf 51132995575837) (lf 1491079) (lf 16040452267))) (node (node (lf 10805715081) (lf 16980074677) (lf 128108474212521) (lf 12483739706)) (node (lf 837756402579759250) (lf 1630279) (lf 16980599019) (lf 123159530176596)) (node (lf 125906229469349) (lf 1728659) (lf 3506485) (lf 125906229469349)) (node (lf 132503030849705) (lf 139103053652125) (lf 2080903) (lf 132503030849705)))) (node (node (node (lf 13221666949) (lf 12282388627) (lf 123710025212065) (lf 105563585773596)) (node (lf 99516071190675) (lf 106115691405495) (lf 139104396091621) (lf 12885450816)) (node (lf 14966841503) (lf 876623) (lf 1024113) (lf 14966841503)) (node (lf 1333088032240467976) (lf 122060287918230) (lf 3539285) (lf 1333088032240467976))) (node (node (lf 92919001325701) (lf 105015642841255) (lf 195720318328868) (lf 131952670539816)) (node (lf 1237015) (lf 12953575609) (lf 132507192090855) (lf 15302418532)) (node (lf 123705863905425) (lf 15906513101) (lf 3547567) (lf 123705863905425)) (node (lf 58827831894059) (lf 14967087323) (lf 3187075) (lf 58827831894059))) (node (node (lf 9961593105864873607174) (lf 101716973658265) (lf 1071984270166999206) (lf 12215287860)) (node (lf 88520954929301) (lf 125907840344261) (lf 1085498367919587504) (lf 15033172047)) (node (lf 55528357437477) (lf 123709085556881) (lf 3522845) (lf 55528357437477)) (node (lf 8781505959783715651750) (lf 123709890977949) (lf 1597575) (lf 8781505959783715651750))) (node (node (lf 14027071633) (lf 12953493661) (lf 15906726115) (lf 1491023)) (node (lf 10478164982626875818004) (lf 1646665) (lf 17114816731) (lf 17047388244)) (node (lf 6641602578041397330052) (lf 1531274456545656852) (lf 3440961) (lf 6641602578041397330052)) (node (lf 132503030833321) (lf 9298154428528259072156) (lf 12215058456) (lf 132503030833321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a38fc2e3070d 0x63c0d943318662 0x5d4009472188de 0x4b4036472382ce) (w 0x13fc19a47258272 0x17142b8472789fa 0xda410584e28e53 0x1cb629c85728e57)) (q (w 0x1432397c33307fd 0x16ec2c9473187ce 0x14d600083210a6a 0x1cce0318065056d) (w 0x1cd61ee83eb0669 0xa4239bc5c50b2d 0xcd239cc2a7055a 0x160239dc3e107e2))) (q (q (w 0x16e42d645818a7e 0x10fc39fc5750e7b 0x14cc2e085448e83 0x3bc076800100be) (w 0x608080ff00a6 0x170a029c3690851 0x14f42ce40ed8b8a 0x170e0f084e48a67)) (q (w 0x128e251817b0895 0x1d0e099814300d9 0x1b23a2c15d0455 0xdcc1c44747827e) (w 0x14cc2bb47498142 0x1d362e285528e97 0x1d4606c874f8ae2 0x15e23a9c36f0739)))) (q (q (q (w 0xf7c19a45798a7e 0x11ac22f475587da 0xdbc1d04757885e 0x16962d385a48eb3) (w 0xe223adc3e70711 0x17042c8475d87d2 0x1d7e02f83210a8a 0x13ca08cc11901f1)) (q (w 0x50407447618872 0x1b740364763876e 0x1aec00947658bca 0xe161e883848d77) (w 0x16aa3b3c2fb08c1 0x7d403647698b8a 0x157e29f855e8ed7 0x6ca3b6c53b0ae9))) (q (q (w 0x1b23b7c1f50316 0x1dce0e887718222 0x62c3bac2a30499 0x16b42dc859a8eef) (w 0x8bc39f84428ef3 0x1df615385168ef7 0x1dfe0c3821d0495 0xe822e4c5b90b91)) (q (w 0x1404138478185f6 0x1e1626185168f07 0x14323c3c4f50a19 0x9223c4c3430682) (w 0x44c0a2478b856a 0x13923c6c425085a 0x112a3c7c1ff094e 0x17142ae4791893e))))) (q (q (q (q (w 0x1e4e21784488abb 0x6d214fc29f0491 0x1b23cac1b30296 0x1c123cbc2a90556) (w 0xcd23ccc52f0a5a 0x10b23cdc4f709f2 0xab4124479d86ae 0x191c14f86488f3f)) (q (w 0x1e8e274839e8f43 0x14623d2c1650355 0x127c35847a78812 0xac403647a98d5a) (w 0x13d428c42af855e 0x1eb60bb823a8f57 0x11222c8c5910641 0x4ec16247af85c6))) (q (q (w 0x7ee0fd87a48f63 0x16662e385bd0b31 0x110c3d2c73f0455 0x1ed604c822c8f67) (w 0xbec3c084ed08c1 0x1ee608b80f68f6f 0x1eaa3ddc0cb0f01 0x147c30f862b054e)) (q (w 0x18b430e84090a5a 0x1ef61b3806c8f57 0x1efe10681f900d9 0x187a3e0c2dd070d) (w 0x13d4153862b0a46 0x18a426185150a36 0x189c31687ab0812 0x13d43c247ab8c3a)))) (q (q (q (w 0x18a43e1c2a70f0b 0x1484295861f0c56 0x18743d586250a5e 0x1df23d5c62d0c4e) (w 0x1cec3e047c58986 0x1f1e27385168f83 0x1f2617d818f08c1 0x1f2e24a84310891)) (q (w 0x10b20fbc1f700d9 0x31c03647cd8282 0xe1c20e830e8f9f 0x1f461b7875305c6) (w 0x10143e9c3750739 0xa840b981c08fab 0x12242258189031a 0x132424d845f0a2e))) (q (q (w 0x146a0b9c4f5085e 0x138c3df82ab081a 0x3241cf418d8986 0x14523ecc40b0faf) (w 0x130c39387db8812 0x5e4176844c8fbb 0x13e417483348fbf 0x11323f0c38709ee)) (q (w 0x1f8e21782e308d2 0x1f823f2c3710719 0x1f403647e189d2 0x5e40d847e78226) (w 0x81c13082c48fd3 0xf0407c47eb827a 0xf843f240f98112 0xbec23484608783)))))) (q (q (q (q (q (w 0x32c12547e5885e 0x1d1a3f7c2130fdb 0x6c17847478262 0x6c4225844d0686) (w 0x10b23f8c7df02f2 0x1c7439a8747075e 0x1b2c29785230e12 0x1c223f9c6f50bee)) (q (w 0x14123fac3af0a42 0x1fde2b985390b8e 0x6b40e8807900d9 0x11320e8c7230362) (w 0x1cd4286472385ce 0x156239ac4e70862 0xea41c345598b4e 0x113a3fcc4e905ba))) (q (q (w 0x61c12347fb85d2 0x1c5c3dd868e8ffb 0x13dc27487c08fff 0x13d436586f50f36) (w 0x1e743f384248f83 0xd041c28709075a 0xe1637a85f705a6 0xc4384812501b9)) (q (w 0xe141878313075a 0x133c252835909ca 0x139c230845d03b6 0x1b2c37a879b09ee) (w 0x19721c2c2fb09ea 0x10fc2478801850a 0x190c29681610d6a 0x11b423887110e36)))) (q (q (q (w 0x14dc2a9838508d2 0x15d429d85ad0ae2 0x8b42bb853d0b3a 0x1ffa1c2c4f50136) (w 0x200e30b87ff8762 0xe1627a84e9070a 0x185c06582590495 0x6740d18185006a)) (q (w 0x1ad4142865d03d2 0x11ac38d86430a5a 0x113c224815b08ce 0xb4c16a87110956) (w 0xe1436c83830d1e 0x14f42b1859d0e2e 0x8b42b885770a6e 0x13ac273862d0136))) (q (q (w 0x19d436586f50f36 0x1e9421e438589ea 0x1c4432e82d502c6 0x1e6c24584ab0962) (w 0x1e9627a86cb0dea 0x185c26e84c50fe5 0xe0c29680990e36 0x8ac2bb853d0b3a)) (q (w 0x11240ad82d30676 0x1e6c27b84e70896 0x14f627a86cb0dea 0x1ecc0b1828f0cb9) (w 0x14f42cec71105aa 0xe0a29ec4f50f4a 0x14b438d47a58132 0x14f42ce84670fe7))))) (q (q (q (q (w 0x13d436c82870d6a 0x16760ad822e8a7b 0x13d41c2853d0ce9 0x112a29ec4f50e2e) (w 0x58c321871108ee 0x8b404c8802900b 0x2012401c4f509d2 0x56c147865d02ba)) (q (w 0x1a3a402c4f509ce 0x1f2627387170f92 0x201e3e484710e2d 0x1c6c17d846d08c1) (w 0x67429681850e2e 0x190c32e81e509ce 0x158c4028807051e 0x19d440185710a6e))) (q (q (w 0x14f629e84f5070a 0x14f4401c4a50fe5 0x13d436586f50f36 0x201614386b48a7b) (w 0xe1627a83850a7a 0x49429ec03501b9 0x20260658248900f 0x35a405c2d506fd)) (q (w 0xb54222480d8252 0x203e06583a0888b 0x165a408c7690ac5 0x16e42ab45978e9a) (w 0x16ac22148138ace 0x14ec2d684428b57 0x110a40ac3830b36 0x205e145865d02be)))) (q (q (q (w 0x16b429d859b0705 0x205e1c284f5102e 0x206604984f50c86 0x206e38b846f0fe5) (w 0xe1427a82810d6a 0x94c34748199032 0xc8240fc643103b 0x207c11d43218b26)) (q (w 0x16ac2c9c15b02be 0xe14145865d09d6 0x13ac2c9481f89ea 0x185c04b88168b27) (w 0x1a3c23782550c86 0x8ec29687170e36 0x18b414086b509d6 0x13d440c8385051a))) (q (q (w 0x1fb430b482185aa 0x67401a81850d1e 0x208e27581e50346 0x8dc411881b0c85) (w 0x14dc2b185931042 0xa2c35a865d103e 0xe1427a88190502 0xa0435a459385aa)) (q (w 0x33c06881d09033 0x1a3c0c7824b048e 0x1bd42fb84eb0e2e 0x164c1c284f50d96) (w 0x7461c284f5103a 0x18b22c9c0cf0495 0x9541468617012e 0x13d427580930476))))))) (q (q (q (q (q (q (w 0x190c16a8817070a 0x205e27a868f03a2 0x16ac29b85631045 0xa2c11b86b50cba) (w 0xe1440b815b0502 0x13d40e8864305aa 0x16ae04b880683a3 0x14b438d84670e2d)) (q (w 0x8de27382370896 0x48c21683af0c2d 0x11ac38b48178242 0x206e27381770896) (w 0xaf414c88090d1d 0x112a40ec4f509d6 0x1c5c0ad881f88ce 0x15fc29c85651046))) (q (q (w 0x139c296871b103a 0x8dc40d864303ca 0x1e6c0e887110956 0xa0435a86cb0dea) (w 0x13d41c2828b0cba 0x56c40f871a903b 0x1594411852d0e2e 0xd7440b482189ce)) (q (w 0x49c384852d0e36 0x1424146862d103a 0x1ad436586f50f36 0x205e27a83850502) (w 0x14ec0c285670341 0xa643478557048e 0x48c01a82bd01ba 0x15fc40b8617012e)))) (q (q (q (w 0x190c0f288210a72 0x18b432e82371036 0xa04146828b0d6a 0x1c44255838509d6) (w 0x1b2c37a879b03a2 0x16f42b241d189ea 0x14e6245843e846f 0xe022b2c46d0e2d)) (q (w 0xa041c2481787a2 0x207629686b49037 0x91a410c4f51036 0x11e43e44823831e) (w 0x74436c88210e36 0x14ec2b347c989ea 0x20961d6842c9043 0x13940e9820f00fa))) (q (q (w 0x1c241ab87f309ba 0x1b2c37a879b0a5e 0x206c35a81d10db2 0x1c6a107c4f50f92) (w 0x206c35a852d0aca 0x14241c2828b041e 0x13d40e886d90a0e 0x83e297870883a3)) (q (w 0xe16216833b070d 0xe12284c4e9076a 0x15961d3838589d2 0x1c223e4c2870c59) (w 0x2014316481b874e 0x1592402c1250252 0x1cec40287090242 0x1bd43cd81d10dfe))))) (q (q (q (q (w 0x159627a84f70d96 0x2ac402c3ab0711 0x1cec2b2861709d2 0x1bd40e886ff09ee) (w 0x2012413c4f50d96 0x1b2c37a873b09d2 0x1bfc2b2861709ee 0x110a414c4f503a2)) (q (w 0x1cfc118482b85a6 0x1c4239fc1631056 0xa1432e873f0fc2 0x1ad427483ab070e) (w 0x24c413862d024e 0x185c28487091052 0x13dc39d81210aca 0x1bd43cd81d10dfe))) (q (q (w 0x19d239fc4f50d96 0x1ad439f88298502 0x1c24413862d024e 0x4842b286170a12) (w 0x74437f873b0f36 0x13d437a84f70d96 0x1cec0588804824f 0x13a437a84f70d96)) (q (w 0x159627a81d10dfe 0xe1c39fc2d30f65 0xe842298716904f 0xa440f984e509c2) (w 0xe2408280df0e8e 0x1c241ae83b50a12 0x14b429785070e36 0x1e6c27d85f709d2)))) (q (q (q (w 0x1b2c0e886ff0e76 0x159415d86f509ee 0xeac1c343b589ea 0x16b422182d308a7) (w 0x13a411585750a76 0x114e27484528a0f 0x159433a81630a0d 0xa1432e84f70e76)) (q (w 0x74437f83b50d6a 0xed627a86cb0dea 0xed438882e908a5 0x74437f873b0f36) (w 0x13d437a84f70d96 0x95c1048720876b 0x18b436c88070c86 0x1c5c34782870ff2))) (q (q (w 0x14ac297871b0d6a 0xc40e886ff0e76 0x15c429b855301ba 0x1b2c37a879b045a) (w 0x13d41da861709ee 0x14bc35a4453824e 0x25431682870a0f 0x13d41da861708a6)) (q (w 0x1426140850688a7 0x114e27a84530cea 0x8a6114874f01b9 0x1ca42c4456582c2) (w 0x15162a2805e9057 0x20b627a82811039 0x206a29fc53f0ab5 0x13d40e886ff08a6)))))) (q (q (q (q (q (w 0x56422a84d08ab7 0x4c0e284e509c2 0x29411c806500fa 0xe241c2878d05d6) (w 0xa34145855b070e 0x1c6c252835d0502 0x13ac27484e7105a 0x1cec3cd85f709f6)) (q (w 0x13dc36581d10dfe 0x114c38483b50dea 0x11bc3c741c589ea 0x13540b1871b0cba) (w 0xd4321843d0886 0x16242d680dd0606 0x15d429b853b0aa6 0x185c093822d0ae2))) (q (q (w 0xbdc16986d90cea 0x21c19d83a105fa 0x7141c382eb0172 0x114c3848385020a) (w 0xed43cd84f70e76 0x1f0437a86cb09d2 0x74437f80930ab6 0xe22093c4f50bee)) (q (w 0x1cec2748127074e 0x13dc36581d10dfe 0x13d422987090dea 0x1c441d387e0824f) (w 0x1cec2298709024e 0x13dc36581d10dfe 0x1552093c4f50dea 0x17242d641c58b7a)))) (q (q (q (w 0x1b21dac43d05d7 0x1c42229c20103e2 0x16641c044d582c2 0x1db42b344fb8a0a) (w 0x14ee2b8822e8a6f 0x1b622aac1850495 0xf3c1c0455b85aa 0x166602483148acf)) (q (w 0x1dc22d6c15b0355 0x1726125824903b2 0x8b239dc3e10791 0x14ea3b6c0dd0e9e) (w 0x2543b6453b8e9a 0xfd41b7838c8e9b 0x1e363a583808ee3 0xdd4209478f845a))) (q (q (w 0x1dda3cdc3a10746 0x10dc279477784ae 0x1f86261845c8f83 0x206e10580470365) (w 0x1e32243c4870385 0x1e3611683cb0132 0x1764036482d8132 0x20be21787e08bb3)) (q (w 0x9323f4c0410fd1 0x63c12648318196 0xa5c08380e29067 0x924162821b034e) (w 0x62c03680c7025e 0x98415387eb1062 0x100419383fa834f 0x89c0d3868487f7))))) (q (q (q (q (w 0x140c37085e90392 0x10061538684834f 0x66a41ac4730891 0x31c0c280e30062) (w 0x1c143df86851062 0x15c42e285630a3e 0xb140f081070e8a 0xfec09a86e10bd2)) (q (w 0x10040ae850306f6 0x1a120d3c1a70c72 0x1aac30681a704b2 0x5e400941a7905a) (w 0x38c0da8795018a 0x1c32200c2070086 0x922248c4930922 0x14840d34571819e))) (q (q (w 0xd441a584e2834f 0xaa4200806c8b8b 0x171413082c50556 0x38a200c20908ea) (w 0x1004370c02b0052 0x1cba200c261020e 0x41c370472f8652 0xaa4155829700da)) (q (w 0x1b8613082c50542 0xd2c1b484230bfe 0x1e561048503044e 0x140439383ed052d) (w 0x20de02180829063 0x1ae427084010971 0x20dc3708351065a 0xa8414b83ed0212)))) (q (q (q (w 0x17fc0a08261058a 0x89c33c82090f2a 0x69c41681c90a06 0x20dc34086e0865b) (w 0xb1415082970212 0x140c113814104c2 0xac01480e88213 0x10ac1a7840d00da)) (q (w 0xa5c28085188803 0x1e5633d83348d73 0x146241bc51b0992 0xf7c41b84cd090a) (w 0x1e5c28d86b907da 0x1a040e48503044e 0x7d4200841b0bae 0x5041308109040e))) (q (q (w 0xcb40d381c90cf2 0x1b2084c82d0bfe 0x1243b1802b0192 0xd2c370836d03ea) (w 0x1ae6130833d0846 0x3ac1508107052d 0x98435c80430fd6 0x140c11384210846)) (q (w 0x4242ff86790392 0x42619681a7105a 0x1b2196c3650855 0x92a210c2b3056a) (w 0x63c211c39f09e2 0x1abc1d784090196 0x63c26646b984b6 0xd442758485048e)))))))) (q (q (q (q (q (q (q (w 0x1002242c51b0a32 0x7d4242841d0836 0xa9c3f582c50412 0x121612d86b90282) (w 0xb1435cc2070ed5 0x1462370c41f081a 0x95c370876b9062 0x18042e78609054e)) (q (w 0x89c08484850c06 0x69c41681c90a06 0xa9c204876a8213 0x89c30186010c12) (w 0x69c41681c90a06 0x9c400281c2890b 0x1cbc07c80bd0436 0x3a40838087052e))) (q (q (w 0x74c200807901d6 0x145c20e841b081a 0x9640a082c50a32 0x13ac40440f9854e) (w 0x89c12c82a701f2 0x3e60e4837b0a06 0x11240e1c4670d5d 0x147c24986b10d5a)) (q (w 0x15cc2de85c70a0a 0x1c9c1a083450e8a 0x1a9c35083cb09ce 0x3e43d381090c66) (w 0x1aba0e9c1a7090a 0x70c26e42718986 0x1ac4356836904e2 0x141428f848b0926)))) (q (q (q (w 0x1d142b985bd0b8e 0x1a9c1e581d30842 0x121407c86330bba 0x19e407cc109034e) (w 0xb2c166830e8387 0x1006274851483a7 0xd340c6835d0fb9 0x117c3f0802d059a)) (q (w 0x6362618467085e 0x106e016802f08c5 0x10760b1815d0c75 0x1a1c24987f70455) (w 0xf2c344818d083a 0x69c0e1810901f2 0x69e28f868a8213 0x1b207cc0f90212))) (q (q (w 0xc3a084c2a50546 0x1c6a0e1c341067a 0x5041fd42a38a3e 0x11f419a4135826a) (w 0x107627184e5068a 0x392242c18b048d 0x24c3fa82590196 0x1c240a0878f0d1e)) (q (w 0x1ad41e586170a42 0xe7a07cc82d01f2 0x14dc0ce40c5818a 0xbec1ce4609845e) (w 0xeb43d185188c77 0x126427046e18812 0x130c271476b8982 0xb2c17a47a388da))))) (q (q (q (q (w 0x74e0e9841c85eb 0x195220ec4a909c1 0x1f1c3f047dd82c2 0x16cc2a447c78986) (w 0xc8c19583fe8a93 0xcae17d83a28647 0xffe01580290ec5 0x15822d9c4c90a2d)) (q (w 0x150e02f85430b7e 0x1daa2b0c4c309bd 0xf2c3c745bf86d2 0xa0c30e809b0ec7) (w 0x11f428b476b8cf2 0x3e43b586468feb 0x20b629086aa8ed7 0x138241bc1610e19))) (q (q (w 0x183a41cc33d068a 0x20b241dc5fb02c2 0x16fc210483d8506 0x1a843aa85dd0d6a) (w 0x147c35845bf8d4e 0x20f43b585bf107f 0x210626085168b7f 0x102428e84c90d5d)) (q (w 0x1d541f686b50e4e 0x16fc393c6a70d42 0x108435a45bf907a 0x210e2ee86a70ed6) (w 0x210e4218205107d 0x16fe41e87270b7e 0x4222ecc6930bb1 0x1a4e15385f70dea)))) (q (q (q (w 0x13822dfc2830b7d 0xda4282848b04e2 0x1ad42de84210b8e 0x8b428f85730d62) (w 0xc8c1fd876b0796 0x26c2ee850306f6 0x9c642185bf0c3e 0xa4a2b9c09b0f19)) (q (w 0xfec11387a70a02 0x16fc138850306f6 0x2f407142718d6a 0x2401580030052) (w 0x16f604d878e8527 0xb141e582a70c5a 0x140c1bd813504b2 0x1e3604c878e8e4f))) (q (q (w 0x93a41ec4eb048d 0x17e2421c02b005a 0x1c9c1e5878d0b7a 0x1e2c27585188b7b) (w 0x1b406382a3081a 0x1a4c19182590526 0x7c409a82030402 0xdec28183fb0b7a)) (q (w 0x3441244135844e 0x147c3c6861283e3 0x9c42de8203026a 0x4d63b583cb0b7e) (w 0x1d52100c2a70cb9 0x194c41886591082 0x89c290865d0a3e 0x804327864b0a06)))))) (q (q (q (q (q (w 0x96406587a08407 0x89c14b821b0c92 0x4d432482030a06 0x1862138c0f90ed6) (w 0x4d432482030ae6 0x17f2101c0f90ed6 0x3e409a820304e2 0x8140f9806c81f3)) (q (w 0xd8c1d68424826b 0x10a2101c40903e7 0x139c22f42718812 0x1f603e87728527) (w 0x7ea191c5cd0af5 0x10cc27941fb8086 0x10ce16a830487f7 0x17a01dc03b0355))) (q (q (w 0xbec2cc45498a92 0x15ee17d845c8ae7 0xb122ccc409084d 0x75c24345bd854e) (w 0xbf616682fc83af 0x133a243c35109a1 0xb2c17944cf86a2 0xbbe16582ee85e7)) (q (w 0x652209c34f0825 0xd442664195805a 0x65e0168196899b 0xdaa069c02b01a5) (w 0xd2c1b6436b8696 0x136014804c8697 0x13a025c0290095 0xb2c178404f8052)))) (q (q (q (w 0xdb61a787e685e3 0xd52060c0250181 0x9c17c4355868e 0xde0118036804f) (w 0x1dba16dc2c705b5 0xdc439d42f984ae 0x16fe23c881a89a3 0xe122fcc2d10e69)) (q (w 0x9840fd438587ca 0x18661d687d083f7 0x74a393c0070fe1 0x151c02f41d38b8a) (w 0x17e2a5805e8a8f 0xef62e685a10779 0x16da2a5c5b90b15 0x169c2c6458b8b72))) (q (q (w 0x15ae2c1856a8b1b 0x16122b4c5830ad1 0x17042c845838b82 0x161e2dd85868b0b) (w 0x17a2a6c5bb0a99 0xb44009405f8b46 0xb2e165801285a3 0x4a192c3250025)) (q (w 0xb3400942cf859e 0xcbe1978012859b 0x4a2c8c6b70025 0x1b2c00945a18c96) (w 0x169e35f80128b47 0x4a2dbc6c30025 0x1a8400945b98cc6 0x170633d80128b77))))) (q (q (q (q (w 0x4a2e2c6030025 0x1af400945cd8d8e 0x4e36280128c07 0xcd2007c00f0669) (w 0x4419a4007800e 0xcd62ef83348023 0x9e1a482c9004d 0xb32164c34d05f9)) (q (w 0x17842c842cd805e 0xcd62f1833485fb 0x1682268c4f909a1 0x17dc2d145918ba6) (w 0x168e2f585a68b43 0x1aea2d3c5ef0b6d 0x17542dc45b78bca 0x16ee2ee85ba8b73))) (q (q (w 0x17122e0c5d70b81 0x17cc2e645c58b9e 0x174e2f486028b9b 0x5ca009c5f10025) (w 0x3c2db417388d6 0x1786274838a8bbf 0x178e38b81910b41 0x17961a283430719)) (q (w 0x17ae1118221065d 0x180e10d82ad0f05 0x1222325c43109e5 0xe22331c4c9086a) (w 0x132422e467b89d2 0x1ade0af81a28d43 0x1134225834305e1 0x177e00885de8d77)))) (q (q (q (w 0x117435ec4ed0739 0x442c846bf85f6 0x4416746c3801e 0xe7c017837506ee) (w 0x152c2ab46c58746 0x1b2e24784448d8f 0x4400780070b75 0x3c00385b88e6b)) (q (w 0x3c2d1473b8022 0x1b0e00386c28b47 0x1d560f380510399 0x13ca3b5c0350345) (w 0xb54221414f829e 0x11840ed84ce8edf 0x25c40b477388ba 0x344209839c8f07))) (q (q (w 0x1e3639b87828f17 0x18923cac6810f29 0x362094c1290246 0x92c04987a1817e) (w 0x6840ad81850476 0x10fa3e8c2130346 0x199c39d47e782be 0x1cee255849b0ccf)) (q (w 0x1f462b4853f0fa1 0x1fc62a987371015 0x110c405c7690b11 0x16aa40dc305102f) (w 0x1fc604b83d10fe2 0xe82418c74b0f05 0x8c06c478b8f16 0x5743ee4023804a))))))) (q (q (q (q (q (q (w 0x1a9e35387348fbb 0x133a2efc0070bbd 0xb7c41a44cf83ba 0x4ae2a1812a8e6b) (w 0x6721ddc3bb0701 0xb1c1c1454383c2 0xf341dd83bc858f 0xcdc1c143bb81e2)) (q (w 0xb4427943378702 0x12b438643bd859e 0xa04146861e906b 0x211601a819e9083) (w 0x7ae0f481eb0c91 0x19523c6c78d0af9 0x20d232ac659093e 0x1c2d14835894e))) (q (q (w 0x1c3437284a50022 0x1c00780128b47 0x12ac372c6ed0022 0x2fc2aa46ed893e) (w 0xd742144555833e 0x1a9c25286b0908f 0x212e0f381a29093 0x14322d1c6ed0b45)) (q (w 0x16c421f484d893e 0x177e36e85de909f 0x44003800f0b99 0xa9c12446dd8de2) (w 0x94415382468de3 0x123c3f348518426 0x14c210851a90a7 0x130c38a48558812)))) (q (q (q (w 0x21661ba84f290af 0x145242dc3ad084d 0xa9c3d3485d881e 0x17d4364875e90bf) (w 0x17c2b681ec90c3 0x10dc0c8845e80bf 0x15b6204885a83db 0x17462e886210ebd)) (q (w 0x188626084fd0a29 0x1d7e10c82170b81 0x216e36a87e50e25 0x1b42251c42f0945) (w 0xd8c412486385f6 0x3a412c7090db2 0x12fc00d82cb05be 0x117418b87d5061e))) (q (q (w 0xeb43f282fb0322 0x1bd436c842f06c6 0xb7e38b868f0bee 0x1e022a5c54b0b35) (w 0x14f22cdc0cf06ee 0x146a432c0970246 0x124c3f348678726 0x20bc261886690d3)) (q (w 0x21ae274839c90cf 0x1d4a436c4ed0715 0xd8420e486f8812 0x87c1654205840a) (w 0x954125441d843a 0x64c3e748718426 0x96408482470492 0x21ce04a822c8f9f))))) (q (q (q (q (w 0x21d61ed8407084d 0x10b20a9c1530329 0xbca43bc3e506ba 0xe1c1c48879803e) (w 0x1f6627887d890f7 0x1dea43ec10f01a5 0x86c14f477b82c2 0x7de10581f6853f)) (q (w 0x21fe0ec81db0a2d 0x213223ac4750f21 0x10bc2304791824e 0x204e40980da9103) (w 0x1132441c57f0579 0x2643bd4885803a 0x16c42b4876a8ef7 0x10f43bc837c910f))) (q (q (w 0xe2c00d80e68ef3 0xdbc1c34889815e 0x13c408f81f09117 0x1e6e1d183a10f36) (w 0x93a446c2d50f49 0x203a447c21d0322 0x152c184489189da 0x5c00e81b08a97)) (q (w 0x22562bc822a9127 0x8a244bc2d50ef5 0xc0a44cc0950246 0x1d72405c43d1016) (w 0x46c28c489b816a 0xe8c274837701a6 0x113244ec409073a 0x5c026489f82b6)))) (q (q (q (w 0x47c28b48a18476 0x20ba451c4c30a2a 0x228c3de482f88ce 0x10d422f47a38f46) (w 0x9740d647bd897e 0x10d42bd48a58412 0x130c3ed48a7897e 0x1a7409386951153)) (q (w 0x119c25146958a5e 0x22ae23387928947 0x148c34d86950d2d 0x1a5429686988d2b) (w 0x10fc19c82da8d2b 0xbec43742db8886 0x132c15485168673 0x32c1d587588d33))) (q (q (w 0x1b4063824c8d37 0x98410381f50212 0xcd411283bc818f 0x2e2456c00f000e) (w 0xf22457c00f000e 0x22b2044c3790112 0xebc06948ad8022 0xb3420483a5073a)) (q (w 0xcd40078011059e 0xd4420083a49163 0x2162200c34d069e 0xbec23148b389fe) (w 0x14ac38448b588e2 0x22e63b1884c916f 0x5e40b482cd08c1 0x87c2c94169885e)))))) (q (q (q (q (q (w 0x6b403c81b08b27 0x22f644b87009177 0x218c30686f70c72 0x230610e82cc917f) (w 0x3a217ac01b05e9 0x92a00bc0e5002e 0x1462461c21d0322 0x1d6a462c40709fe)) (q (w 0x6fc2a3475b874e 0x11c0da41bf8642 0x33606682488643 0x1e5c16281130a31) (w 0xd3c28a411380da 0x334036454786a2 0x145a066c21f0212 0x6ca463c2a9098e))) (q (q (w 0xb2a014c029005a 0x23261c48387014a 0x1682465c2fb0629 0x422466c16702ea) (w 0xa412381b3008e 0x233e0c7824a8053 0x23461b980870719 0x13ca3fec21d0ff9)) (q (w 0x640d944838906 0xacc12348d3835a 0xb412548d58316 0xd0417948d78056) (w 0xb3a46cc38b0712 0x8ea46dc16702ea 0x236e1b988db09e2 0x91a1dac3b50a09)))) (q (q (q (w 0x6c246ec24b0236 0x33c1d248a19142 0x22ec45048df86ee 0x152e2a5837c9143) (w 0xe2400f808705a1 0x1340d848e1870e 0x7c403641b19176 0x13417c48bb8212)) (q (w 0x640d648e380ca 0xbe40c581f511c6 0xbe627788ba8033 0x1dc2440c46b1101) (w 0x11c401447718166 0x1fa2014c4ef031e 0xa43b3447788ee 0xbe2014c18f08e2))) (q (q (w 0xa4230820703ea 0xa6238818f05f6 0x91a01dc1710075 0x4e439741718436) (w 0xb241b2842b084a 0x3c2d04139899a 0x420fac6f50022 0x141217cc3db07ca)) (q (w 0x1ec02542eb85d6 0xc1c36380da8097 0x1b1e0ba823a81b7 0x14dc115472f815a) (w 0x1bd400381f48a6f 0xb2601782c883eb 0x1a82327c64f0d85 0x13f433146a1886a))))) (q (q (q (q (w 0x195641a86548cc7 0x1f62361c49b0dd9 0x127c45546ed875e 0x1f6623688a68ecf) (w 0x1cd22f1c5e30d1d 0x10bc40f47358942 0xee0fe803a8fd3 0x5a200cc2570031)) (q (w 0xec43dd416988d6 0x11de23b87268f77 0x17422e4c8d70b91 0x1bcc43045d18c46) (w 0x1c9e23388668c47 0x2382066c0090199 0x95c014481f89da 0x44e2a381128053))) (q (q (w 0x12ea09cc02f0271 0x1d6a259c4b30652 0x19409c44bb86de 0x98402180e28273) (w 0x49c1f0850c8eb7 0x21864368448906b 0x126625484990db9 0x109a254c2371105)) (q (w 0x922433c409075e 0x125436e486d84b2 0x1a640ca48838942 0x117427384370efa) (w 0x75415c48a788c6 0x22ae46e824702b2 0x15262a4854f0181 0x148c34587910d19)))) (q (q (q (w 0xddc062454f8a5a 0x125c3ca40c58812 0x8c63fb823091c3 0x1c5a471c4950895) (w 0x1224472c4bf0982 0x124c16a83b48913 0x239e16483a4876b 0x23a6271833f09bd)) (q (w 0x1e52475c0990701 0xa42476c3e107e2 0xe2a477c50d095a 0x1fea478c2e50166) (w 0x19c20b5c16b095e 0x1c2a3fdc63f106e 0x13ca41bc66f02c2 0x1d3c06b48f386de))) (q (q (w 0x23d627683a48e9f 0x119247bc2a70a35 0x151c20084e7048a 0x1bd437486810a36) (w 0xd361a6834f06a2 0xd3e10982550475 0x227a1a8c1250e99 0x10063d2822f05a6)) (q (w 0x1e2c01583bf103d 0xbec1d487810ea6 0x1b722a3c43709da 0x1bf431583f307c6) (w 0xe2400f841c87c7 0x14de29b81a287e7 0xc3a340c8970df5 0x1d32374c46d06c6))))))))) (q (q (q (q (q (q (q (q (w 0x7840cd46f58246 0x114426f818502b6 0x119c24a84bf0f7a 0x114617387928337) (w 0x1a0638686810da9 0x1d3638588970da5 0x1b442bb85330acd 0x26444b822f0dae)) (q (w 0x155406c456782c2 0x15dc2ba85591042 0x1d2c3da4555845e 0x15e439b8400913f) (w 0x1c3a200c58f0b12 0x1d0411745798ace 0x1002246c161091a 0x7a429b44018132))) (q (q (w 0x20ac115458f82ba 0x112c169815b0612 0xea438f47418892 0x2fc17b87589057) (w 0x201a182c0d9060a 0x1d402f453b8a76 0x17e06c80dd0216 0x10bc0b484770361)) (q (w 0xe243c4887880eb 0x7c1c441b1870e 0x1d2c4464807870e 0x1d623580748e97) (w 0x1ed2406c0991019 0xd6c18c474b8e96 0x123201ec03d05c2 0x1a2c34386830132)))) (q (q (q (w 0xb8446543198c62 0xd3439242e18082 0x1b61a6806c86b7 0x1d1a392c34d0e85) (w 0xd342fc4743869a 0x1d1e1a687be8bf3 0x4d22e4c34d0b91 0xd343cb4135869a)) (q (w 0xabe1a682ae8f2f 0x1f2210c34d0841 0xd34084407d869a 0x461a680108213) (w 0x114a362c34d0d89 0xd340074453869a 0x1e1a68006801f 0x7da3dfc34d10a9))) (q (q (w 0xd343e741f7869a 0x1e6e1a6879a8f9f 0x22ea3d1c34d0f45 0xd340664855869a) (w 0x21e61a688ac819b 0x22ba456c34d1161 0xd3406348af869a 0xbe61a682f8818f)) (q (w 0xa235cc34d0d71 0xa143294029869a 0x1a9a458c707069b 0x13f436e48bb87e2) (w 0x145409c842091f3 0x4e601784090f4e 0x23ee0ae81e50a6d 0x1c020cac14b0329))))) (q (q (q (q (w 0x1bdc44f86f7111a 0x1c4444b86fe913f 0xb412648fd8c86 0x2641e7878e91ff) (w 0x23fe01588fe9203 0x240e38e89010dfd 0x240635989010d51 0x241638788970df9)) (q (w 0x1b5a47ec8fd0db1 0x1bda482c641120a 0x1d2c36b48bd917a 0x1b2483c70f0dfa) (w 0x145c2088909898e 0xe82485c4210a32 0x209a1d0c02b005e 0x243638f871102c2))) (q (q (w 0x2162487c8b90e35 0x1cd417381f5083a 0x1f642fb8767085e 0x216610786b48e6b) (w 0xdbc1d683e71219 0x1ba416e81f4921b 0x24461d682fb0fb2 0x2434489c5230e39)) (q (w 0x1dec388490d8d6a 0x1c6c374873505a6 0xbec34781d10a5a 0x1bfc48983ad0e2e) (w 0x13523bdc6b5121a 0x10742798555085e 0x222c4038093024e 0x1a3c2fb83e70976)))) (q (q (q (w 0x244c1d3836f0e2e 0x1dec36c80350d6a 0x14b448744d590b2 0x23f4489809903a2) (w 0x21643bd84d50dfe 0x89c13186b50c86 0x1a8445744d581aa 0x11a41c583f107ea)) (q (w 0xea41b782e31056 0x914231477b85f6 0x119412184f2921b 0xfc435384c9086a) (w 0x1ab433c8161104e 0x156406b424389ea 0x1d3e3a7822e921f 0xfd40948625012a))) (q (q (w 0x14bc3808161104e 0x2fc207877b0486 0x89c17d87810ea6 0x13541d4836f01aa) (w 0x245629787028487 0x90e12189178d5e 0x2466252835909b9 0x246e319852f0c71)) (q (w 0x14ac35842438486 0xbb448fc767123b 0x13cc10e821f0b76 0x13d4297867906de) (w 0x1dc43124921885e 0x87c2e982ed0dea 0xd41b784f3043a 0x248435586d10d0a)))))) (q (q (q (q (q (w 0x21223b8c4f5085e 0x187a424c6b1092e 0x21243c383f506a2 0x1ac42618515081e) (w 0x14bc35180350a56 0xfd626a824309ea 0x189414788fb0ca5 0x1b440b080351132)) (q (w 0x1dc41fa87010d56 0x246c48b824309aa 0xc3c478804a8487 0x11a41d482fb062a) (w 0x1aca025c36f05c6 0xfd629783158a42 0x187e38385230d55 0x90e12183f587ea))) (q (q (w 0x1f823b8c3e3104d 0x148c38348f188da 0x1902490c52f122f 0xbec41749238a46) (w 0x1e94169891e924b 0x1abc3da85770a66 0xf2c245850c924f 0x14cc39e88eb087e)) (q (w 0x58411785770aea 0x26427a89270d5a 0x14bc35486331202 0x1e62475c24309aa) (w 0x14cc3d282d30ece 0x249e38187b50aee 0xacc3d181850a85 0x1e14410841b08c6)))) (q (q (q (w 0x1e642ba84c308da 0x22fc0b086d1045e 0x13d44938701117a 0x1a14381863901aa) (w 0x1aac48b86f70132 0x90e26a824311d6 0x137417b8353060d 0xc1e2618467105e)) (q (w 0x109c04381050171 0xf9c25d839f100e 0x416204836f074e 0x41437c84c30df5) (w 0x150e20484f50a2a 0xe7c28d824508bd 0xe9c21784670986 0x1a3438a871906de))) (q (q (w 0x22f620485430dfa 0x1bf438a83b30671 0x89c2a143398a86 0x13f43b8454381aa) (w 0xd40b087db1132 0x1c3c1b783a70986 0x1bf438a87190dae 0x89c45e83390a86)) (q (w 0x14b412184d501aa 0x91419543398a46 0xbfc389868b10b6 0x102427a87a71172) (w 0x249438c4543875a 0xc422a1c5430e2a 0x1b42aa83650062 0x2054015824105a6))))) (q (q (q (q (w 0x1fec17d832b056a 0x264389868b0e1a 0x89c13183390a5a 0xeb426a840901aa) (w 0x1d8c21243118486 0x14540ee831106c6 0xce404c84f50f4e 0x90c1d684d50812)) (q (w 0x130c48687c68623 0x1c6423682fb0656 0x150c188868d0e2a 0x14b404c8409075a) (w 0xc4626a82430672 0x23ec1e586550a19 0x1b5427a80350f1e 0x150e21d80990e32))) (q (q (w 0xc1a2aac7630f21 0x13fc200c4011106 0x10bc26180350fb6 0x155438a86d708ce) (w 0x1d322a1c0990a86 0x1a0427a85150986 0xc442048543120a 0xce4296837b09aa)) (q (w 0xeb431d43118486 0xc4629183108673 0x1a9c1af83e50849 0x146c27e84ff0842) (w 0x147c35884c30fb6 0xe9c1d081050d66 0x1abc06a822706de 0x10922a1c4090cf2)))) (q (q (q (w 0x1f5435383eb06ae 0x135a31dc2fb075a 0x122c256835303d6 0x4842c5850d0852) (w 0x1e3c3b685750796 0xd444b86ad0f6a 0x1324358863b0d46 0x13d428a84bd0986)) (q (w 0x1aa404c84090d5e 0xd9421044ad8a86 0x13a401584250a32 0xbec1d6839d0746) (w 0x3e420486790d5e 0x150c35484ad0d66 0x18ee10d879e8b17 0xbc3df81210ed9))) (q (q (w 0x147c358882f0986 0x1a8c01a88970d5a 0x12b435980f90b16 0x19e42a186a90132) (w 0x90c26a83110d5e 0x130c296863e8623 0x18cc32084f50a2a 0x90c26a84090c7a)) (q (w 0xc4431985230622 0x130c23688a68487 0x1df40a9431185f6 0x130c23384f308be) (w 0x16820a9c8c7085e 0x1e2c10e83e1100e 0xea417d84f30b36 0x1f22256c36f0a8e))))))) (q (q (q (q (q (q (w 0x1b6401a84d586a2 0x1c2438b868f095a 0x150e290871c895b 0x12b63848243095a) (w 0x1bfc25681270a85 0x14ac38c44ad8e12 0x1c541b781530a8f 0x1956143858b8e0e)) (q (w 0xdbc41583e10ef5 0xf84415474d8e06 0x11a43d786c306de 0x22bc4304771885e) (w 0xea4260883507e2 0x1df424f884d08e6 0x14ac3b886890e26 0x35411382e30e9a))) (q (q (w 0x1d36264877c88e7 0xfc43b8c4ab0f0d 0x1e2e01a83508ef7 0x90c0a986d50c52) (w 0x1b4c3c5862682a7 0x54e295836f02a6 0x87420780070ba5 0x13cc28c84c9043e)) (q (w 0x10bc1b782a70efa 0x1e2e3bd87030d0a 0x90c3c5847302a5 0x12b412186550b16) (w 0x254092874e82a7 0x2fc29587fb0c52 0xdbc1d483110f02 0x11ce1218287044e)))) (q (q (q (w 0x3c00880070b4d 0x14ac38984c10b17 0x1464413840f07e2 0xa9c3be836f0752) (w 0x11cc344870b106e 0x1872239c243044e 0x14ea32ac6290f86 0x25411386d50ff6)) (q (w 0x19f401a85648a77 0x14ec261877d0d0e 0x90c32a8095024a 0x25409282288a77) (w 0x1b4c41b8627006a 0x89c239852b0a76 0x22c2114c243050e 0x1c142ba873d10a6))) (q (q (w 0x2540b08785045e 0x1a143128701054e 0x90c14382290e06 0x11ce3e285468453) (w 0x8a4383868d0e2a 0x54e256824302a6 0x4416542298a42 0xba42b2c335001e)) (q (w 0x147c382474f85da 0x1c0c34287c50f03 0x12b412182290f17 0x14843c5415382a6) (w 0x1e2e29087028453 0x1a0c3e2852b0df5 0x90c0a986f70df2 0x1d443a24153895a))))) (q (q (q (q (w 0x5ac447865b017e 0x2cc05180350b9a 0x12c1c686d70126 0x1a3436e83e3054e) (w 0x12e3a780fd01aa 0x8c2051c00702fd 0x56c24580930796 0x113422485e11116)) (q (w 0x147c38284670e4e 0x12c2908685054e 0x13d427484e70486 0x54c27e84ff0e9e) (w 0x1e2c38a404b895a 0x54c27a804b0167 0x1d1432d404b895a 0x67c2b182830e52))) (q (q (w 0x146c1c98465030a 0x1b5c41384c3006a 0xa9c3fc81610e32 0x1b741f1870f0a56) (w 0x139c12187070d1a 0x13fc27e84f509d2 0x12c07e84ad02a6 0x21a4141865282d7)) (q (w 0x58411585750e7a 0x90c0b585210e02 0x54c27a80b30096 0xea4465404b895a) (w 0xc401a86d708d2 0x5ae383862b06a2 0xea417d81c307f9 0x67a0bfc4691056)))) (q (q (q (w 0x119c0c2844d02b6 0x147c05f8705049e 0x5fc368803501b2 0x15dc2ba85591042) (w 0x1894153809510e6 0x90c0b585210d0a 0x13d427484eb09ce 0x13f427f874f0096)) (q (w 0x1c620b5c4ad02a6 0xd429586d70622 0x90c383862b06a2 0x54c27a804b0166) (w 0x73c02f417f895a 0x73e29b805f833e 0x208439e803510d2 0x15dc2ba86d10ab2))) (q (q (w 0x1c1411681610622 0x25436f85e70e02 0x5fc28f87ab0a42 0xaec02580b302d6) (w 0x12b40a984f50486 0x1bdc29086fc8097 0x12b40a984f50096 0x90c143871c8097)) (q (w 0x5ae239868c82a7 0xa1c38a417f850e 0x54c121817f06a3 0xe36143870682ff) (w 0x151a0bfc24302fe 0x11ce38383e38622 0x14ac38c84670801 0x1c5423986d7006a)))))) (q (q (q (q (q (w 0x139c27a84ff0e0e 0x54c025824302fe 0xe361c682428803 0x5fc27a83e30af1) (w 0x54c2008351071a 0x1c220a9c04b0486 0x5fe281837b1206 0x1e021a8c52102a5)) (q (w 0x5fc1a887030622 0xd46121804b02a6 0x1132114c22902fd 0xb4c0f684a10146) (w 0x130c2338283060e 0x163429987050f4a 0xd411685770a3e 0x148438186850da2))) (q (q (w 0x8a427384fd09fe 0x5fc04c822706a2 0x28e121804b02a6 0xd442b385210e01) (w 0x12c0a985030146 0x54e1e8878e8147 0x264384817f8c5a 0x1eaa114c0a30096)) (q (w 0x28c025809902a6 0x1e0c2cb85aa860f 0x13d40a9862a86a3 0x1c00885d282a7) (w 0x1d8c3c3438d801e 0x1324207838d0956 0xa9c27a877d0a32 0xc1c38186850e0e)))) (q (q (q (w 0x8a402580990486 0xf8e418822e860f 0xc4429587fb0caa 0x12c04c8243044e) (w 0x5ac18382290146 0x189a0b5c2290486 0x264113883707c6 0x2414295853a87c7)) (q (w 0xf8c114837b02d6 0x54c02580a3060e 0x8a4051804b0132 0x1cf4429834c82a7) (w 0x1e1411787050aea 0x1c1c38082a702c2 0xc1c0a987030d0a 0x12c04c82430452))) (q (q (w 0x5ae1ec878e82a7 0x28c0a985210c4a 0x222a025c04b0132 0xdbc1d384f307e6) (w 0x126c22840a387ce 0xbec2cd87730bc6 0xeb439a84690fca 0x49c38b842f0d1e)) (q (w 0x1e440f4871a82a7 0x19741e5815d0a6e 0x1b6401a82850f1e 0x28c37f809902a6) (w 0x1c5c38e842f024e 0x1a0a0a9c5f70d1e 0x8a608287a7054e 0x8a4183c85f0d19))))) (q (q (q (q (w 0xe9c1f283868453 0x13fc37e86dd0e9e 0x8a427484f509fa 0xd361f587708453) (w 0xf241f1c08f01ed 0x1e541ee83751166 0xa84344842f0992 0x1e9c28a82a70556)) (q (w 0xfce143834d0812 0x11541274307860e 0xcec036879301a2 0x9c2200c35f067e) (w 0x132c39284010ec6 0x1b7415384090a36 0x13fc34687150be6 0xc1c27584f509fa))) (q (q (w 0x89c0a982290132 0xe9c413415381aa 0x2002114c3e706de 0x1ba439e871b10a6) (w 0xeb411782d30aea 0x23f404c881505f6 0x1c440b082290dfe 0x12c0a987170e3a)) (q (w 0xbec44e43078486 0x11ce1d6842a88a3 0x1c94036867d06ca 0x1a1c34185d7112e) (w 0x1e9c15382ab0552 0x89c27a8409020a 0xe9c1c244ad81aa 0xe1419c8904870b)))) (q (q (q (w 0x13f426586dd0e4a 0x1e9c462851b09d2 0x1c542f982a70812 0x54c18384ad0d1a) (w 0xe2a0a9c04b0486 0x119c2d082ed110a 0x13cc151821f043a 0x10bc347836f074e)) (q (w 0x64c03643078e2e 0x1d0219cc7e506ca 0xd41518467092a 0x10140fa83390db2) (w 0x10b421383530816 0x1c5c217868f0bee 0x1e94169819a895b 0x15d415185331042))) (q (q (w 0xd438b87b50aee 0x8f426c81de8a77 0x71c3d8874100da 0x1d1c233828300a6) (w 0x3cc1a982a3043a 0xdd41e4842909e6 0x14ec0fa840504ea 0x12b41d686d9006a)) (q (w 0x1c5c217868f0bee 0x54c18386ff01f2 0x90c025813b0576 0x1e94169879281e7) (w 0xa8c29984670942 0x1c5c07987b50aee 0x12c0a983070dfe 0x12fc25081f481e7)))))))) (q (q (q (q (q (q (q (w 0x14c27184e5080a 0xa8c233820d06d2 0x1b620e3c5f70212 0x101419c81f50a76) (w 0x17dc21684270816 0x3ca0efc7170d1e 0x5ac316813b038e 0xc1c37f809901f2)) (q (w 0x54c02582430576 0x12b2079c7170d1e 0xe9c09d83e9070a 0x11a417d8618838f) (w 0x66c1ed81f4847b 0xb4c09088771116 0x2084182876d0546 0x15dc2ba85590b1a))) (q (q (w 0xd41d38095045a 0x66e38b823d0db2 0x66e0cd81c70c59 0x71e1d6879d03bd) (w 0x79c06c810b0255 0x15dc29b855903c6 0x19743da876d02ba 0x71c36c80350506)) (q (w 0x3e40b5862d0276 0x3cc0cd86ff0132 0x90c15d85f50de6 0x3ce0a9804b082a) (w 0x42e1f283b30f39 0x21d432583e510f1 0x34c392808d0b32 0xa9c15582a10552)))) (q (q (q (w 0x10241cf83a10f4e 0xd5c164408d874e 0xe92095c39d084a 0x2320cdc0350f42) (w 0x1e9c153868306de 0x12c3d380f2838f 0x1b402981a683bf 0xaa42eb84090e4a)) (q (w 0x54c0ef82a70556 0x77e121804b01e6 0x89c0ef80f9038d 0x3cc0a982bb01aa) (w 0x222a0e3c2430096 0x10a20efc3a70e9e 0x132c42184010e4a 0x146c37c86830bbe))) (q (q (w 0x1b920f3c1df0812 0x1c94138851f0802 0x102428d84cb0986 0x1b4c2ac819a847b) (w 0x8b42b685770592 0x66e20486270276 0x130c0d388430479 0x79c04c816b0336)) (q (w 0x13f427484eb02a6 0x102428d81c709fe 0x79e121804b01e6 0xe9c3a788af0715) (w 0x1bea11ec3e507d2 0x9d626182718a3e 0x8f437c84090a36 0x35411381e701f2))))) (q (q (q (q (w 0x54c02582430576 0x71c27f84fd09d2 0x3e421441e781e6 0x1c941c2835f0d06) (w 0xaa42eb879500da 0x79c28882a70556 0x3cc0e384fd09fe 0x54c02582430576)) (q (w 0x24c39f838e81e7 0xd402f81a2838f 0x208439e86d910d2 0x15dc2ba87d90ab2) (w 0x71c246822f0e36 0x58438b86f30bea 0x48429e86d880bf 0x15dc43b89110ab2))) (q (q (w 0x1c5c246822f0e36 0x10b20d1c3a702c2 0xe3c316833b0276 0x7d40d18093012a) (w 0xd4c06d41a3874e 0xd421384250242 0xbdc17d80bf0db2 0x68c20287d5073e)) (q (w 0xaec1b783a700be 0xb4c374405f8e2e 0xbec24688150e36 0x1bfc47e8099075a) (w 0x58438b81530096 0x73a06dc0f30e22 0x208424986d9006a 0x15d43fb89110ab2)))) (q (q (q (w 0x1234117871b0aee 0xf6c1e5862d012a 0x58406d805f07d2 0x17d437987170e22) (w 0x54c02582430576 0x13f43a6405f81e6 0x4ac265872481b7 0x13a420483a7070a)) (q (w 0xe8433d813b115e 0xe9c28d84fd0b32 0x89c20487a706de 0x1c32095c8c501aa) (w 0x1c2c26181a38a3e 0x210c392856c838f 0x132c26183190d02 0x1e9c27584090a36))) (q (q (w 0x17c0a980f30256 0x66a0e7c04b0486 0x12340e786f902d6 0x146c3d381c709d2) (w 0x3cc02f812b0812 0x66e121804b02a6 0x26437c851f039d 0x17c0a9812b0336)) (q (w 0xc62095c2430096 0x1e5c2138053074e 0xaa42eb84090e4a 0x3cc0a9812b054e) (w 0x3ce121804b00be 0x1c00782cd0ea5 0x4ae1f283a705f2 0x13f409582750df1)))))) (q (q (q (q (q (w 0x231420487a70a36 0x14520cdc2bb01f2 0x71e09584fd0992 0x1a24341840907b6) (w 0x3cc07c819b054e 0xaec025815300be 0x14ac31f404b8486 0xa9c31e86410f0a)) (q (w 0x18e432182430c62 0x12c31c85210096 0x190428f863e80bf 0x1e9c28d84f50986) (w 0x18c4153805f0812 0x90c02586430c7a 0x17e10f88c08097 0x6ba079c37709e5))) (q (q (w 0x154c02087290b3a 0x2fc067880d077a 0x18b2020c0990096 0x22dc38d415384f6) (w 0x6cc01884d48337 0x1c240cd846f0412 0x12c42c8257031e 0x1c242a187170d1e)) (q (w 0x73e3a7844c8367 0x79e0c7805f1101 0x90e156821b049d 0x13ca13ac3f10719) (w 0x60c0d7427b80be 0x23a403d84a7000e 0x82c20784e309be 0x1c1a0d7c90b0a2a)))) (q (q (q (w 0x139c21781af0a5e 0x63c0f687bd08be 0x11bc261841b044e 0x1a12141c04b0366) (w 0x245414182f98a5e 0x79c27942838f32 0xc16235842f0fbe 0xc1e141852b0d55)) (q (w 0x1ef420d81ed035d 0xc1c358846f0986 0xdbc0c784f5060a 0xa0c35786790d66) (w 0x6be0d9804b044e 0x10dc1de82e1000d 0x1a84207850f09de 0x22d41d0839d08c2))) (q (q (w 0xea42cd82fb08e2 0x6ba141c18f06de 0x6be0d7882d0a46 0xb8628c811707c5) (w 0xa9c12b81e7048d 0x17ac1704307831e 0x13cc3ca840f09a2 0x13d414381730ef6)) (q (w 0x1f7c183868d0bae 0x5ce1b7846b085e 0x63c23088d300bd 0x1c0c142e189de) (w 0x1dc0d881ab07e2 0xb140a3840f072a 0xa1c14280db0a32 0x13ac3fe828306de))))) (q (q (q (q (w 0xac06886b9048e 0x95c0c782a7049a 0x13ac3e2854701b7 0x63c1538257048e) (w 0x6bc0b980d5044e 0x21e20a3c04b0366 0x125c28a82a1081e 0x130c3c2856111d2)) (q (w 0x14ac345820908de 0x89c0a3868d09ea 0x14840d781b30096 0x1f143c08706828f) (w 0x91c03a84eb01b6 0xa9c14182570b26 0x89c0a38685031e 0x6bc0d9804b01aa))) (q (q (w 0x1c24d844e81b7 0x87c2d382ed02f2 0x35c05f824909de 0x49411685770ab2) (w 0x1464313840f012a 0x1ff427a82870ef6 0x2cc0258257054e 0x1c0c0d786890366)) (q (w 0x160c16d414781b6 0xdec17f80370a82 0xf2c3c34015802a 0x10fc180848b0832) (w 0x1bc00a86d30886 0x87c35c81130b4e 0x1ddc1268249005a 0x169439e80d7017e)))) (q (q (q (w 0x1db42bb85750ab2 0x2540928163045a 0x189c32b84030822 0x13d414382850a32) (w 0x95c15387fd0332 0x1c2c059804b0d12 0x6bc06d8703028e 0x10448e40158366)) (q (w 0x10629786a8806f 0x14bc48e406f802a 0x19e2059c1b30f0a 0xdc1d240db8a5e) (w 0x13b427784370102 0x118418984c30a26 0x11c417d88b5008e 0xb4c27a804b031e))) (q (q (w 0x1ed42bb85330f4a 0x2cc0d9842100de 0x247c356403781b6 0x11e3d282d3111a) (w 0x1184289802b11e9 0x11c417d88b5006e 0x15dc29980470d46 0x2cc03787b50a5e)) (q (w 0x12c06d818f0366 0xdc2978900806f 0x14bc3574037802a 0x227a01bc037008f) (w 0x22d422f86d1085e 0x63c3cc846f0986 0xdc35587030d0a 0xde00a81b30096))))))) (q (q (q (q (q (w 0x1eac2bb8095121d 0x1dc0d5815b0456 0x1ae403682c50242 0x1a6428c811d050e) (w 0x13ac126802b017e 0xdc1538257048e 0x1be025818f0366 0x151a059c2710df9)) (q (w 0x2cc04c878f079e 0x91c27587c500de 0x12c0c782a704ae 0x1be01b80150366) (w 0xf4434682870c39 0x1a0c04c878f079e 0x1be01b801500de 0xa43688075113d))) (q (q (w 0x95c12685930056 0x1bc342818f054e 0x540d9804b01aa 0xc2d3406f806e) (w 0xa1c31340b38012 0x1e3c1e783d10e2a 0x1bc37c87030132 0x207a00ac015006e)) (q (w 0xe9c1b784f3086e 0x48c0a9403787ce 0x1ed42bb855901ae 0x2fc01b86ff0132) (w 0x63c00a821b049e 0x93a037c5f70096 0xde05184ef006e 0x1f5423e835703e9)))) (q (q (q (w 0x11c417d88b5061e 0x3d44774113875a 0x5a420283750792 0x12ac24d844d03ea) (w 0x2234388846b085e 0xb4c28681130db2 0x15dc1e585330f4a 0x1bfc04c87b50f1e)) (q (w 0x54113806f006e 0x1ad42fb804b031e 0xb2c2cd81b0806f 0x222c4038305086e) (w 0xf9c1d3836f0146 0x1be2fb80150096 0x1e4424d84cf08bd 0x2234388846b085e))) (q (q (w 0xb4c28681130db2 0x15dc1e585330f4a 0x1bfc04c87b50f1e 0x63c00a803700de) (w 0x119201bc1270096 0x10a207ac4c9086a 0xa3c1ad84b5067e 0x5427a87a68227)) (q (w 0x3541138104828f 0x1af42304153802a 0x5ce1d6847105f6 0x60e354852d0df5) (w 0x304375854d037d 0x99c134810d010a 0x35c15e80730a5a 0x48c37a83cd0d2a))))) (w 0xc8c3c7828f0f56 0x8c396857f0ade 0x14cc16383370ab2 0x8e04c87b50aee)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25942680003081725013854013281011702741382419578886),(3,128657491853445),(7,128657491853459),(8,128657491853475),(9,1080952980809744496),(10,15032819737),(11,7969822190145161576581),(12,70125077104573321095487640),(17,5132043897164163168162072899264537),(19,2670663),(20,8523301091694068703366),(27,76776124638467328947167257),(29,6789181034780523896965),(30,8560262140434175893637),(32,116561118240852),(35,15436611681),(37,11274723353),(38,900803498022609028),(39,900812294115631236),(41,8892344075504718184593),(47,109413689352324),(54,95668115996806),(55,628950013739476290423023378457),(58,571997516532545009258778001554),(62,105015240040582),(68,9224371956933029175443),(70,5172633488170123815396870494519448),(81,76473782480599375215517830),(89,15436365959),(98,1148541614534369427),(99,58337423101966889293914246),(102,7121271975400315183248),(105,819742003801809042),(109,12886392929),(118,3416445),(121,137454121533587),(122,1148547113099509926),(124,995364242830393397),(130,9408979012006949847192),(132,869299743725060230),(133,1013427027905683616),(137,344405636971373773422027418164016675266694),(140,1004422574141300882),(147,2072827),(148,1008892082800304153),(149,8634089658472852046037),(154,1085464828586475654),(156,42374254151906877348138402537841156279),(163,1148557005951508505),(167,1126015367510270115),(169,1148557007495012377),(180,8523427179288354660498),(181,562996686222499860),(184,855786745887121574),(185,8523409194029252157606),(191,9371648604318340653076),(193,131955623985236),(198,9408924972111030395073),(202,819750800968704165),(203,1035923583082487970),(205,17047617760),(209,131956697178212),(211,16107618429),(225,8560284664479895593158),(226,3449113),(227,77077544409626640482255061),(231,70730720768154582065520804),(232,16980598869),(233,596757224787533725053115506864),(235,131403183644834),(239,8634107674520561860821),(243,8523427186985808502916),(245,864785694038827049),(246,1071984270166646947),(248,855785096552530079),(249,1085491220154384585),(250,139653681987788),(251,1085464828318040198),(253,58337054131054968615149713),(256,869299743725289516),(257,1148550411231920329),(258,1085498365838729361),(263,17047486529),(276,9335065928317958266916),(280,4612172457768235859988),(283,3449129),(286,4746650891802715379474862148321432),(289,1148520721598955670),(314,76473192175779618567659616),(317,9224389965832638619780),(329,1130534363924848806),(335,869297544769233046),(337,17047617661),(343,1148522920890466438),(356,15436677319),(357,887298196832829572),(358,109412279795844),(359,950348591616016516),(360,1022406185653944452),(367,9372031484513367105608),(368,70126220762173494709846185),(373,196271215050844),(375,1026937276964864197),(376,954875284611965060),(377,1026932878649892996),(378,1026937276964839561),(380,15033876545),(382,89070240825423),(392,9408924972109151084712),(394,138551350796352),(400,70125113957525223174865041),(401,3383611),(402,923326993851793540),(405,1040453574210429078),(406,8302034751047320469649),(407,986377388634980484),(408,1058434982672908420),(410,128657491853447),(421,1080978823225868432),(422,1148557008570163405),(423,824258248618221716),(424,3579051196402905620505),(426,12396716473473078755344),(429,1013405584475791494),(437,1008921229187940496),(438,1004400035360940166),(454,1053965472738410592),(464,14497235079),(474,4612140932572992053293),(477,124834135071054884078067732),(478,9224173766658688598148),(480,1139531116543770772),(505,9408979025751919304897),(506,16913268928),(509,1126025815018324131),(511,8301940162809621061767),(521,1144037465621479582),(526,887309743919513732),(528,1148522920622030982),(529,8191327247413904982166),(537,12101519022649973981192),(546,13134568224771998818340),(552,77077544409623340604899480),(553,869292046472691846),(569,1013431975909335200),(570,9335137994716478775460),(571,70126147164348933305843845),(577,1126031314254446770),(578,7010591510958326538409),(579,1144045712696983726),(580,9224457534123116609706),(584,1080989263283986477),(588,9298244510966569345148),(593,1085494519158710445),(596,1337604827618082848),(601,1135039063399366828),(605,139103322153108),(614,1080995317913796782),(616,1139532766214004890),(637,563009333223923732),(643,17047224417),(644,139654956752993),(665,3514709),(666,2150158270771006118228631549427716),(668,195728975372324),(670,10330505466592283009044),(671,3547417),(674,14462598659850004201478),(676,23575750718060684598444038),(677,3394583759516248604680),(679,125908846821441),(682,9335137994707015475220),(684,3514649),(685,1144024263293575237),(686,3416349),(687,3547421),(688,9408924974860010840240),(690,1053962173263945860),(692,3547433),(693,3547437),(696,855785096552530067),(697,70126220906298579531145369),(701,1071984270166999241),(704,3547457),(706,14499618272979467206722),(707,3252551),(709,128658297274572),(710,3514697),(711,508935897971236872),(712,774708206148550700),(713,101167352037523),(716,1148541614803320992),(717,1040450274668765331),(720,139648849559684),(721,9335119983066211024996),(723,126454710026372),(726,6789194545579405934629),(729,1148555359705424062),(731,954852191243370580),(732,810737003167514676),(733,864780198695960640),(734,9408708773487305949344),(735,8892235968219517862033),(736,100066430959748),(737,1085497268139327537),(738,729666712316706840),(740,6789226075724264423568),(742,1134996176338190460),(744,386269332112014665571836854288),(745,1008895386771816544),(748,837765198806908986),(751,1053962173800874068),(752,1130522268021588116),(753,139649185104004),(754,1067470223769706644),(764,1139540463466602721),(769,1148520721598988442),(772,1955571067137865056276),(783,138553499058272),(784,140203907703006),(785,76770700660638330011238416),(797,1148520721666203798),(807,1053962173263740972),(817,1148547663124029610),(819,1053962173263806516),(841,106115691372688),(844,1148555359436677295),(845,117111277412505),(848,1148547113166889158),(851,1053962173263904832),(859,10920927381589718278152),(860,869292046204256390),(861,70126147164364328548991108),(863,8781695141207789469897),(865,1139541013222342768),(866,8634076144374293643396),(867,6789217068525546537093),(869,107598567364772951415431204),(878,1135035763589218428),(880,1148541613528039574),(882,1080992568060772464),(884,72846304040972138493558980),(886,123707071914137),(888,9408708773487305965718),(911,8449599696438547857609),(912,72846303856306410151551112),(913,8560320698774203957381),(914,1013416030708703366),(916,3416373),(917,8892402627797767757969),(918,3449141),(919,6789217068525546578053),(920,1139548160517742805),(921,864796144299327633),(923,3416405),(924,9408699765738094035100),(925,9335119980317432512564),(926,3481957),(929,1013405584475758726),(931,1085473624947933318),(932,990910679572750483),(933,454910296507981849),(935,1053968221517553861),(937,122060287942854),(938,90673421170501635002310673),(939,1071983720276500646),(940,118761551610006),(941,58336906516562834594365585),(942,8302007727800892760212),(943,100067706298500),(944,1126029113553207459),(946,954858789118541908),(947,1139543212379906244),(948,3416421),(949,10920801280799883427865),(951,1603336998385950756),(954,7121271975400382447766),(955,869295345141883030),(956,486444291267928132),(958,1148555359906439351),(959,828762948092846230),(960,131956428742752),(962,1148557009375518910),(963,140204713017564),(964,139104999809221),(965,15436873853),(966,1445708812404367385),(967,50583239565332),(968,139104396026076),(969,1062977070912282820),(970,128657491853494),(971,1148524020670529670),(972,16107962433),(973,76775054659760357985673366),(977,631424986791640940076630130822),(978,1531270607113986073),(979,140204511600830),(980,9335119959969353203776),(981,1277980),(982,8449437547608159887508),(983,8707908163813708046537),(985,55529901039652),(986,169330495365145),(987,8560329700475900575894),(988,860289793879400594),(989,1040446976133882009),(990,1085496718383702182),(992,1126026914529951907),(994,9408965510005368823991),(995,9408924972660920205502),(997,1085496718383685828),(998,8302025743848535761049),(999,69822587350213885338714246),(1000,1072111691361165099905958748168),(1001,122060489294022),(1002,123709756735686),(1003,999917878626214041),(1004,132506923622601),(1005,140204511707361),(1006,1026915276597567525),(1008,9408924972660920434886),(1009,1040457422299799716),(1010,127008962584742),(1011,1603340847750160425),(1012,1085497268072390820),(1013,869299193029795985),(1014,828762948696850585),(1015,828762948898177177),(1016,30528955996465789566951449),(1017,17047617601),(1018,1148555359839674558),(1022,855785096552456355),(1023,139652071235737),(1025,1144053409479499841),(1026,990909030103982228),(1027,990910679573217413),(1028,855785096552530073),(1029,3984951627468992200772),(1031,972892981521997977),(1032,2924841),(1033,1337586683192983560),(1034,454910296172298260),(1035,180876441321508),(1036,139654956752960),(1037,3726571104149598142472),(1038,17047224433),(1039,68614657803417266240544902),(1040,3481897),(1041,8523251547150365376681),(1042,9372031477911665770568),(1043,66498890031626623264399396),(1044,139654956851252),(1047,1148550411634647238),(1049,8523251547150365302934),(1050,139104060399829),(1052,1085498366912733360),(1053,8412471985915394564120),(1054,1130507972424163494),(1055,131954281259072),(1056,139100368142364),(1058,10920801276951391404057),(1059,8892344075504718553248),(1060,9335119974268373172288),(1061,10920675176161690656776),(1062,1139548160853319900),(1063,237501760184356),(1064,1148524020133961894),(1066,58337460022481582816362630),(1067,1148556459619770492),(1068,17047486656),(1070,140204511707355),(1071,1148555359034024119),(1073,1040454672580345928),(1074,84627943648315082530856985),(1075,1148541614802862233),(1076,1603350193598996521),(1077,138003609223366),(1078,7121298996998347890838),(1079,1148541614534860998),(1080,824258248752439446),(1082,9408852907919050186912),(1083,8892344072205713907872),(1084,75566497784037700925833396),(1085,68916889258320926755881160),(1086,819743653069250706),(1087,140204511191207),(1089,9298244510967307911292),(1091,13171304057792448725017),(1092,65289853518022462789566597),(1093,120960776315076),(1094,12544240880419003080729),(1095,1040435979809480854),(1096,1022435875957956761),(1097,8560118005452541960325),(1098,29058572324),(1101,8302007727800892956829),(1104,4706014259680167915827000388124824),(1105,1148555360108077215),(1106,72846340790325854235574436),(1108,1148555360108077281),(1109,42207573166166701167635867785179201699),(1110,631420150498008126055739801732),(1113,140202900938930),(1117,76473192162267170082390080),(1121,1040432681274597526),(1122,140202833830078),(1124,544758907139085341769740632196),(1126,1144013822497169554),(1127,8523224525002509721750),(1128,990909029164441747),(1129,8560118009301034123397),(1130,9408668240540568248489),(1131,101167352135815),(1132,68916741670855888258367620),(1133,64383085249239957564981382),(1134,828762948696850591),(1135,122059079737491),(1136,9335137999113988702390),(1137,8892389116999154548900),(1138,16175194347),(1139,1035949974180397206),(1140,1085498367650930864),(1142,1139539363417989302),(1144,9408924972110828871878),(1145,137454121820338),(1147,1148548761762930871),(1148,9408974522701309378684),(1151,104465954168967),(1155,76170739305892330049282073),(1156,9408924976504311513222),(1157,9408965510002147197062),(1161,17047715905),(1162,15436873793),(1164,9335137999664684048585),(1165,123158188589096),(1166,131954281029696),(1168,16913268801),(1169,138549739921448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369363,get4 s2369363 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369363 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e40b481e701e5 0x63c235842f089a 0x2c296801280e7 0x1cc08980090006) (w 0x89c28680230e72 0x132415982ad0532 0x102427a85150986 0x1e3c1e5804b002a)) (q (w 0x14cc3d282d30132 0x1ab2011c7b50aee 0x8c351888d00e6 0x15dc29987a505a6) (w 0x130c0b981830f6a 0x51c0a984090a2a 0x63c00a803709ea 0x8f40ef40238096))) (q (q (w 0x8c48986b4806f 0x30614987da80e7 0x10d440f83db0255 0xdbc1d0845f03da) (w 0x1d743154113874e 0xdbc1d38093012a 0x18ac1f484268257 0x156406b81210246)) (q (w 0x2fc095822d0aee 0x10241d3836f073e 0x20fa095c523002a 0x44e0c7811308de) (w 0x44c0a3c4c3107d 0x10241d3836f073e 0x54025812b0d66 0x302089c0730046)))) (q (q (q (w 0x148c48340c188de 0x5420481730eae 0x14b438c412b8096 0x130c0b4c52302a7) (w 0x4ae025818f0256 0x223435681470ead 0x15dc0b985330d46 0x1aa435987b50812)) (q (w 0x8c03981130256 0x8e00a804b031e 0x1a32039c4c30181 0x19e408280c18a46) (w 0x1a3c11380d5002a 0x13d428a41138046 0xf2c2a786788257 0x44c34180990f1e))) (q (q (w 0xd5c3ca41478046 0xbec3ea86a1061e 0x223433e83ad08e2 0x1e9416981470d0e) (w 0x1a0c3da85770a66 0x12c011868f0226 0x126c2864023802a 0x1e3c2aa83cb099a)) (q (w 0x1e9c37c82b30132 0x89c27a81050256 0x5438b840901aa 0x1c52089c0230d12) (w 0x1abc08981478a46 0x149c38941138046 0x35408287150d5e 0x8c00a8717044e))))) (q (q (q (q (w 0x10941ed81d282e7 0x5cc23c836303ee 0xe841cf82c901a2 0x12c1d3836f0ea6) (w 0x1a2400a87170812 0x14b438941738046 0xeb4204842506c6 0xf2c299888d0da6)) (q (w 0x2643da878f0aee 0x44c38581730df2 0x5401187170d5e 0x13f427f80368047) (w 0x20f428c4037811a 0x2360c782a704ae 0x1664043813301a5 0x141416983cb071e))) (q (q (w 0x1cb439e85c7087a 0xe9c1b7839f0aea 0xfa42cc40998812 0x1142089c3a70276) (w 0x81c2de413b875a 0x5ce46a88550e4a 0x63c2c9802900e9 0x1d2c36c417984ae)) (q (w 0x17dc01481790e22 0x8c347871701aa 0x49c03741798096 0x5e437f868f0e2e) (w 0x13403d842a80df 0x34435c872111a6 0x1c9412b818f073e 0x136014846f0032)))) (q (q (q (w 0x13443b840503e9 0x11bc3de80190e4a 0x1bc38e851f0e36 0x5e437f83a706de) (w 0x1a3c38b818f0052 0x5402580d50bee 0x1d2c343404d8046 0x13d408283f30d06)) (q (w 0x23409d867d044e 0x54011804d0812 0x1582037c0d50096 0x264104846f0916) (w 0x25428f822d0d16 0x44c01b861d0d0e 0x1bc346822706de 0x5406a8409011a))) (q (q (w 0xde0258023009a 0x2234343818d034d 0x1a0c3da85770a66 0x19f4037868d006e) (w 0x354204808d0276 0x8c00a804d0096 0x13ac0598172806f 0xa9c12b85190ffa)) (q (w 0x13401b86890812 0x5602580150046 0x222c27b84f90e9d 0x6aa011c3e70146) (w 0x39c03e8037803a 0x11da025c03f002e 0x1f4071404d88d6 0x93412582e11126)))))) (q (q (q (q (q (w 0x1be01f825b031e 0x1b204ac2d506f9 0xb543d94099808a 0x1182059c1610147) (w 0x20426f41138322 0xcb20b9c4dd0277 0x4fc21541798e86 0x13a409c890b06c6)) (q (w 0xe8c164839f06de 0x4e606583af0812 0xe7a0c6c1f70e41 0x13ac27482490a22) (w 0x6c6408876e835f 0x21e20d9c0071159 0x4ac1ee83eb0992 0x1b20dfc4f50812))) (q (q (w 0x39407580c90086 0x1e24040836a81d7 0x1d9c2bd84dd09be 0x2172040c42f08ce) (w 0x32c14f41d389fe 0x4f4097806c83bf 0xc404980e2825f 0x163429983090706)) (q (w 0x1140ed806c840f 0x10bc23487e50af6 0x86e208806c808b 0x8b6162851900f2) (w 0x31a11ec4fd0b65 0x96c41940c7831e 0x92c10e85a084e3 0x107407942838b26)))) (q (q (q (w 0x49c3f480210b42 0x10bc2fb849f0ece 0x1e2400282f08527 0x8c3b381270526) (w 0x244c011c42f0bee 0x141c38482df05fe 0x1c6c35a868f08ce 0x1c2f1429f903a)) (q (w 0x1f643db83eb07ba 0x1b64412846d0b36 0x1bfc05184150d1e 0x185c34780cb0452) (w 0x207438d8859002a 0x244c14f871102c2 0x1bc14140a38d6a 0x17dc12d818f08de))) (q (q (w 0xe4423042298196 0xa4c10e819109e6 0x83a141c42f08ce 0x190c0518293875e) (w 0x1ad440e871b0452 0x28e00a86170d1e 0x28404e817f0dfd 0x1e6c02f824b0bc6)) (q (w 0x1a3c06582590e12 0x27604980150c2e 0x28402f85e30495 0x5fe34780cb0d36) (w 0x96415286ed03e1 0xa14151871c853f 0xc4269858f0cba 0x1a3c12c80cb01d2))))) (q (q (q (q (w 0x1c72163c0150c2e 0x1c6c01187cd01f2 0x114027807b058e 0x1bfc07482bb0bee) (w 0x27414f819902fe 0x32c12c801701ca 0x1a3c00a86170146 0x1b643ba8098808b)) (q (w 0x1cf40cf876f030a 0x58411785751042 0x27414f80450e22 0x24c07480310bee) (w 0x5c072817f0dfe 0x1a3c05182590196 0x422018c0150c2e 0xc432182710086))) (q (q (w 0x96406585f701d2 0x1a3c00a86170146 0x66c0e882828063 0xebc38485210e3a) (w 0x1a3c01883ab0dfe 0x252022c0150c2e 0x16bc2998207082e 0x1c440b082d50ede)) (q (w 0x28c12c80cb008a 0x1b641d586ff0d1e 0xc41d787090762 0x1682018c0150c2e) (w 0x874021875b006e 0x9c42c9824b0212 0xc4321818f018e 0x32c2fb80a304b2)))) (q (q (q (w 0xc600a86170d1e 0xde07080af02fd 0xe2440380e102fd 0x32c1b7839f083e) (w 0x8c38d40458d1e 0x26c0b5871d0a5a 0x1ad43f280450dfe 0x1a3c2fb87430326)) (q (w 0xc442c81370c5a 0xe3a011c0150c2e 0xdbc1cf841f006e 0x93a01bc68f0196) (w 0x13b4278846503ba 0xb5436c87ff05f6 0x1ecc16980370dfe 0x64c011871102c2))) (q (q (w 0x32c2fb88590e86 0xc400a86170d1e 0x4bc0c987748047 0xa4c011403784b2) (w 0x32c01880370d6a 0x1a3c00a86170bee 0x190c11487f28047 0xc401b86b50046)) (q (w 0x1a3c30b85f70196 0x14bc3064023802a 0x1852022c0150063 0x256082804f8a46) (w 0x117c28d8245035d 0x184c26184670fb6 0x10bc02284090a5a 0x89c13186010046))))))) (q (q (q (q (q (q (w 0x11600a85ff0332 0xc600a80310c01 0x1ba404cc52d0c25 0x18043b7860505f6) (w 0x22542d8844305a6 0x11430781991076 0x182a022c0150062 0x18040188045012a)) (q (w 0xc60118015044e 0x130c022c49f0101 0x13d4297852d0e0a 0xf400340958046) (w 0x64420882cf00da 0x1a841ba802d0326 0x166c23487e50656 0xf606582fb0f76))) (q (q (w 0x20204ec0951241 0x14ac35887a90986 0x1aac011843b09ea 0x2743558315013a) (w 0x2bc21a827a8103 0x103c1f8838b071a 0x1ecc1cf882705a6 0x1bdc0b0836f0d36)) (q (w 0x13d4065852f0e02 0x20401882f90046 0x23c43cc409d9242 0xb5436888631122) (w 0x14bc38081610f66 0x20401882f90046 0x22443f0409d813a 0x17c3e040a388da)))) (q (q (q (w 0xe2c05780a1059a 0x28627a836f0d36 0x14ac17d80a30d61 0x28435482d50d46) (w 0xc401187b305a6 0x1ab40b086ab0cf2 0x1aac18a8081013a 0x1c3624081813a)) (q (w 0xbc3a1886707d6 0x10241cf83a306ea 0xf741f58794813b 0xac065874310ce) (w 0x145426484cb013a 0xc401184f50812 0xacc28e40a18102 0x22a40b440a38996))) (q (q (w 0x1024065839f09d2 0x13fc008416b8046 0x5ac060417f89fa 0x28601880a10102) (w 0x102409584c90139 0x5ae28f86b2813b 0x22a405186b1013a 0x1024065839f09d2)) (q (w 0xc404080a10cf2 0x130c30940318046 0x1bdc05986d08103 0x183438083ab0762) (w 0xc404a852f002a 0x2cc35640959242 0x130c28a8393105e 0x8c27a852b0d62))))) (q (q (q (q (w 0x1a8c1d586a90d56 0xc400a86010762 0x2543558315012a 0x13d44548098812b) (w 0x2541d78601009e 0xc601180150062 0x18343e2852b0c25 0x7c226404f8bfe)) (q (w 0x182405e815b0fba 0x61422a80930756 0x38c07484ef043e 0x1e4065886d049a) (w 0x4bc16281e10422 0x1df447f8285050e 0x89c15382590f8a 0xc427a86990332))) (q (q (w 0x6dc33140958046 0xc8c4768267092e 0x15bc1d5836f104e 0x584059822b0d06) (w 0x19f433b80450d0e 0x1e1418882990542 0x1a14295868b0986 0x5427a804f012a)) (q (w 0x11601881990046 0x25630685210c29 0xa5c0ae80a70b21 0x104404984530c12) (w 0x8b428c81e101c6 0x87c0c28193058a 0x223c126803709d6 0x23fc06581df10da)))) (q (q (q (w 0x8c11382a704b2 0x11400a80950062 0x286290868c8133 0x11404c80a78d0a) (w 0x8c27a885e808b 0x1e5204cc031008a 0x109c264833d07ba 0xebc0a0812b0856)) (q (w 0x5404c85ff0812 0x2660188023008a 0x32c3d383af035d 0x21d40e340b384b2) (w 0x5042cc80f90d06 0x17fc3468409075e 0x8c02282bb002a 0x146a05ec0990062))) (q (q (w 0x1854204851f0102 0x26405e82a70166 0x8c00a8031008a 0xf61d8803c8063) (w 0x13bc0c7804d03cd 0x1a6c44482cc808b 0x194a026c0cb0756 0x10843d9803b02c6)) (q (w 0x174c380800305aa 0x63c01186f70da2 0x13c29786008077 0x11bc037404f8c1a) (w 0x14ac2dd86b10006 0x1eec026803b0a5e 0x164c278821d008a 0x96c0c782710496)))))) (q (q (q (q (q (w 0xee01880cb1236 0x9c431f852b0c71 0xec15387c50196 0x13d40188015009e) (w 0x103c3e940458046 0x1a8418b833b0f2a 0xbec02484710ae6 0x238426f404d8762)) (q (w 0x228c0fb88e903a6 0x175c27a84c308de 0x1fac10d8518809f 0x13c295868a8103) (w 0x8c02286310d0a 0x148431c40458062 0x32c15382710c82 0x8c00a80950076))) (q (q (w 0x29a01dc0450062 0x190201dc03b008a 0x28c31f809d0a3e 0xebc1cf84e91152) (w 0x542fd80cb0812 0x11601d80310046 0x54027c52d0c01 0x63c03980150c26)) (q (w 0xec0228409011a 0xebc211408d8046 0x102404680cb04b6 0xec0118045031e) (w 0x1142968678808b 0x7643eb806c811b 0x1cc395851b09d2 0x1024261846f1152)))) (q (q (q (w 0x6240fd4073875e 0xf9c05782970b82 0x6fc3464095820e 0xa8404a868301f2) (w 0xd2c03287eb01d6 0x5042cc842b067a 0x1a2c04682bb04c2 0xebc02680c500e6)) (q (w 0x17fc31885d70812 0x8c018803b008a 0x11c011c015044e 0x93443f81968063) (w 0x21b412c821d09d6 0x32c0188717054e 0x8c34480150c22 0xec3bb80808077))) (q (q (w 0x96443688ff09d6 0x32c38b8031054e 0x8c34480150c22 0x7740bc84208063) (w 0xe8c017812b0f4e 0x32c1d7839f09d2 0xb2409c803b8812 0x10241d783a3005e)) (q (w 0x1a2406580310e06 0x5401187170c22 0xef2011c675002b 0x44a018c0a5016e) (w 0x59c4554045886e 0x94c0c78213086e 0x8ec0ba88d8809b 0xbc401087e880e7))))) (q (q (q (q (w 0xdf2040c767093e 0xe92046c2d50e6e 0x104c1d24095859a 0x2061a080808133) (w 0x27604f80ad0b75 0x16ea051c0ad0475 0x174a053c16702ea 0x1b2057c16702ea)) (q (w 0x5940d581ef03fa 0x13c402f880e8167 0x39403b85c8817b 0x22ea062c0cb01ce) (w 0xf8413a40e587c2 0x3ae1f0874e81cf 0x1ce11d817700e5 0x3e610c809f0475))) (q (q (w 0x20642680810ecd 0x41e0ba81670025 0x44e1bb80cf073d 0x1902012c0250a91) (w 0x11d2097c68d04a6 0x4a09cc49f0bf2 0xdf20aec16d02fa 0x14320b0c3d705ae)) (q (w 0x5dc09c416587d6 0x7dc190806c8273 0x62c0d6417988f2 0x5e623c81f702f2) (w 0x138c2728497090d 0x67e24584dc8337 0x6be091809701ad 0x6de01580d100d9)))) (q (q (q (w 0x220a0dfc2130ebd 0x129c24c41c7893e 0x39e1f380e683b3 0x1cba0efc25903bd) (w 0x2c05941e784be 0x1be001806e8167 0x197a025c0030095 0x441de41ef84ee)) (q (w 0xeb419541fb800e 0x81e12988ce83fb 0x92108c2531045 0x8ea012c10d010a) (w 0xb2a042c0ad02fa 0x10c4471410d8042 0x2dc05280128437 0x8a640388c8844f))) (q (q (w 0x8ae05b80a50ba5 0x1ada116c4a10891 0x8be01a81e50952 0x93627684370451) (w 0x201c1c382dd0ac9 0x84c12a880884b3 0x2400185c484c3 0x5e6129817884c7)) (q (w 0x242208cc3c30231 0x9d628c8517081a 0x102427486e111cd 0xd6c1f6805284f7) (w 0x10a4263835a8507 0xa161ae83ed0a36 0xa14261802b04f5 0x197a142c4090a36)))))))) (q (q (q (q (q (q (q (w 0x14bc3354293802a 0x102442b851a852f 0x148c14c87191242 0x3c0fd429f8a5a) (w 0x14bc3c287028543 0xa640e887a70f32 0xcd4150429f853e 0x12941fb87868543)) (q (w 0x1e242558792858f 0xfac258878685af 0xb7e14f868e85b7 0x3fc08080710049) (w 0x48c29f855f035e 0x1443114025812e 0x1cdc08083bb00aa 0x1462a885530aba))) (q (q (w 0x374012859f0701 0x19740fa847b00a2 0xa2c1e583eb07ba 0xa7414d86f30a1a) (w 0x74413b869d0246 0x1c74146862d012e 0x156a012c29f0a46 0x57c202881503e6)) (q (w 0x127c24b871103ea 0x844321852d0e36 0xa2c32e88030e2e 0xb7c10980250a16) (w 0xa3431680970532 0x83c14f85230e3a 0x9614f8023053e 0x14605f81c5035d)))) (q (q (q (w 0x130415083ed108d 0xd1421440718a2a 0x231414288f881bb 0x13f403840ff8f4e) (w 0xa0c02983df0dba 0x3fc159842106b6 0x24842f9840902d2 0x30410985230c56)) (q (w 0x1c600a866e80a7 0x3fe1b1840908e5 0x148c080c0150ce5 0xa343d5405380a6) (w 0xada107c05303e7 0x125c38641118222 0x1c12141c6c30b46 0x10a2142c38d092e))) (q (q (w 0x4ac26384d906b6 0xb1c24b8667080e 0xa7e1f787870baa 0x14c14f852d0ce1) (w 0x83c14b820f0c36 0x1f406e4053802a 0x11bc474851b09ba 0x59206ec35d0986)) (q (w 0x9bc1e44165894a 0xac40d983dd06ea 0x59420486210f4e 0x13c41ba82a08367) (w 0x3fc08d82c9074a 0x5940d98111056e 0x4ac0ee86211152 0x74434587a70812))))) (q (q (q (q (w 0x3fe29682bb0182 0xf2416488df01ed 0xdd445484090406 0x22a438a412b87ba) (w 0x108413a41b38a46 0x148c0d987188407 0x146c26381b68367 0x83e204842104f6)) (q (w 0x219405f81fd0dad 0xaf42bf81c5035e 0x1084102865b03ca 0x130c06e851b0c82) (w 0x48c0128409028e 0x13fc27e86dd0be6 0x3fc38c81b30a46 0x4aa06ec0530a46))) (q (q (w 0x4ae3d382ad056a 0x1c27882410129 0x4ac150800f0022 0x59420487a70c42) (w 0x74407f805301fa 0x94c2d6409581ba 0xb5431f8815031e 0x1f403b86d5045e)) (q (w 0x10a439c8659075a 0xb6c1af870d084a 0x1024012834d07d6 0x7443d385f10842) (w 0x237c22b88b28257 0xdd41e480f7043e 0x132409586e507ba 0x145415a82ad0e26)))) (q (q (q (w 0x48c07e84090f4e 0x2540e88053012e 0x25629680ff01ba 0x144c1df883907f1) (w 0x12940e9828481bb 0x130c28a80dd0f0e 0x78429789150f0a 0x3f4012837b057a)) (q (w 0x1e6449081d10246 0x1a1206ec053012a 0x25402980dd0f1a 0x127c3f3870081ff) (w 0x4d426e86530916 0x1b443d1846d06ce 0x84c103863910ca 0xacc21087b50cd6))) (q (q (w 0x24543c284c31146 0x17a40d780bf01fe 0x1e343948769038a 0x1e6406e857d0afe) (w 0x14c04a892103a2 0x25634780538a5a 0xc5c022801b0595 0xeb417d859b0dd2)) (q (w 0x81a00dc46d06c6 0x11638b857f00a2 0x56c0c7846f1141 0x1b6416a88150e2e) (w 0x2092028c2530426 0x354032806b028a 0x63c46e82b880d7 0x142c035819b0422)))))) (q (q (q (q (q (w 0x94c109828d09ca 0x11415e406b84ee 0xd8c23c806b03c2 0x254109805105fe) (w 0x1c443168123012e 0x1c2438d8139051a 0xaec06a852f0a5a 0x14c291871d004a)) (q (w 0x1a3c00d8716808b 0x15fc0e288650db2 0x48c32e81e5057a 0x1c6c146862d0516) (w 0x190c297852d0e12 0x1c742fb8025008a 0x14c01180530a46 0x9600a86448037))) (q (q (w 0x512022c3a710dd 0x1d3c116405180fe 0x1ae1d3859880a7 0x15c204ac40f09a1) (w 0x43c02840d5843e 0xdbc1cf806b084a 0x226a028c3a70812 0x164a035c36f074e)) (q (w 0x94412340dd831e 0x53412340ff8426 0x13ac46a410f8296 0x16f40a187250406) (w 0x13fc1e4412b8412 0x52e0bf814e8273 0x53e10982530d8d 0x1ae035827f07e9)))) (q (q (q (w 0x1aa0adc16d059d 0x5f40ad406b851a 0x2ce0c380b282b7 0x40dc81e30395) (w 0x172c2af856b0eaa 0x4941e984930a0a 0xc9c19984b48003 0x66e00a866082ff)) (q (w 0x6be13681d50381 0x6ce10982530f59 0xdbc27982170451 0x7161b384e28373) (w 0x10920f1c0790625 0xecc1f38363080a 0xb2c167838683fb 0xcd40088007001e))) (q (q (w 0x59424b81fd0407 0xf9c1d981270e62 0x2e409880f683fb 0x101c43a84d10112) (w 0xa2c13c828f0046 0x7f40938731096a 0x1c7c4038333064e 0x2261f383b306e2)) (q (w 0xe1c16e87610405 0x2241b78217024e 0xf9c05280b70b42 0x12040ac40b98766) (w 0x10e412c41598872 0xa0402841fd89da 0xf9c05880b50172 0x2e600a85d480a3))))) (q (q (q (q (w 0xf9c16d849d0405 0xffc3cb8516840b 0x5041f3842d06ca 0xafc28b422d8766) (w 0x42c101847d045a 0xf9c1d987310282 0x1fd42eb82ae8217 0xd9408c86030283)) (q (w 0x466240842d084e 0x4fc06f863b0281 0x222a070c11901c2 0xa4407082030f12) (w 0x41405587490216 0xf9c1d98731040a 0x49c04480510046 0x21c43e40518976))) (q (q (w 0x120c28b408781be 0x294039408989fa 0x124c17540ab8432 0xa9c13040df90d2) (w 0x11bc170882281c3 0x13fc27e858a820b 0x1c5429186ae8217 0x14416480448233)) (q (w 0x51c38b80470e06 0xec16441418d5e 0x32c1d784090746 0x1c5c02387030232) (w 0x50437c801b0c22 0x38438b403b8d5e 0x2c406240478076 0xc3404141198756)))) (q (q (q (w 0xb0416182c90616 0x20e12487590212 0x33c086814b0e2d 0x841a080570106) (w 0x8ec1c5838904fa 0x9fc12882130bde 0x13ca02bc36f0076 0xa9c08580ff02aa)) (q (w 0xdbc01d82130e2e 0x15c05b80a50b4e 0x1c5c022878a8107 0x1c5404182dd0592) (w 0x2041c03b0502 0x113c381870b02be 0x13cc085834507ca 0x3fc3fe81550c7a))) (q (q (w 0x1b9c36085ed054e 0x11c30882510426 0xec13f862706de 0x2942d381490126) (w 0x20c4458717016e 0x8e434b87150cae 0xec139828104fa 0xa9c38b400180ae)) (q (w 0x20e05b814e80af 0x600083a70f15 0xec00082810e29 0x1413f80ba8003) (w 0x11c000803b001a 0x1c0c09587128003 0x17bc290851f0e2e 0x1c4a002c03b04a2))))))) (q (q (q (q (q (q (w 0x147c28b8703041e 0x76c023c5ef0a42 0xa9c07f819700ca 0xa0438a80050e2e) (w 0x1c5a000c03b0002 0x65c03281db008e 0x35408785a702ea 0x84c128823b01fe)) (q (w 0xec00082810e2a 0x12e2000c03b00ae 0x434440058bca 0xee1b788048003) (w 0x38a000c00100e1 0x90c2fb404780f2 0x184016802b0bb2 0x15e2eb806900ce))) (q (q (w 0x1d9402285290ba5 0x9442dd82b90036 0x21c412788d704c6 0xc0158009037e) (w 0x184017802d0016 0x9942eb806900ce 0xbe2f980b900ae 0xc0df825111ad)) (q (w 0x1774022c0b90bae 0x4e408187b880c3 0xf0420388c506e2 0x59424b82f3066a) (w 0x1442f887870f22 0x16ec29685a1024e 0xc00483e7008a 0xbc02b82650016)))) (q (q (q (w 0x15e3e2800080a3 0x17742f885a1024e 0x1442e9852f0a56 0x175c00580030012) (w 0x14b40304051805e 0x23140b2833480c3 0x16843be82a70982 0x19e00580030012)) (q (w 0x2034c4c30001 0x21c405c407181ea 0x19c2dd801b0b9e 0xb401580610be2) (w 0x1442db802f0bae 0x49c00580090006 0x14bc2dd402b805e 0x2401585d3008a))) (q (q (w 0x2001c00b0006 0x10bc000400988ce 0xae21a80008017 0x2016c4590001) (w 0x117c000402f88ba 0x1462318000808b 0x2030c4650001 0x11a4000406788da)) (q (w 0x24e235800080f3 0x205cc46f0001 0x10dc00040bb831e 0x3d62648000819f) (w 0x2081c4cb0001 0x1314000410988aa 0x43e17d80008217 0x2095c1910001))))) (q (q (q (q (w 0x116c00041398312 0x51e0c980008283 0x20a4c7e50001 0x1f04000414b8fc6) (w 0x596331800082ab 0x20c4c1ed0001 0x1f3c000418f8b36 0x64e41780008323)) (q (w 0x20cbc7670001 0x1f6400041ed8f0a 0x83e3c98000840b 0x2116c7c70001) (w 0x128c000422f8af6 0xa601480008483 0x203ac0750001 0xc44000406f80de))) (q (q (w 0x8f611e80008487 0x201bc0370001 0x634000424f84e2 0x9661708000831b) (w 0x201ec03d0001 0x13400040c7818e 0x98e4618000809b 0x2040c0810001)) (q (w 0x84400042659046 0x81e10380008423 0x2136c6bf0001 0xb5c000424d849a) (w 0x37606e800084df 0x8c2000c1050001 0x26204dc3d90136 0x26640780cb075e)))) (q (q (q (w 0x7ea082c0150b71 0xcbc1988105037e 0x6fe00184f5064a 0x7ee29185cd0b42) (w 0x5433882130d15 0x9c600a86708463 0xdb2036c00300d9 0xc3a342738006)) (q (w 0x4d6001813484eb 0xaba13cc0030f2d 0xc210427b8006 0x1f6001807c8523) (w 0xb3a14bc0030649 0xc198429f8006 0xac6001832e855f 0xef215cc00305a1))) (q (q (w 0xc0fb42bf8006 0x646001819083ef 0x2322163c00310a9 0xc35c42c98006) (w 0xa600180288597 0xda018c0030061 0xc0c640378006 0x31e00180c6831b)) (q (w 0x8a2167c00311b5 0xc12642298006 0x5e60018178849b 0x6e2086c0030219) (w 0xc0ad41b98006 0x88411180128007 0x56e0e484b28027 0x99201dc0b10075)))))) (q (q (q (q (q (w 0x874279422184b6 0xac2444223819e 0xb8c0cb42d189ee 0xb6e3dc851885af) (w 0x5433582810e0d 0x53c06e85d285bb 0x183400d86f70456 0x5433582dd0d56)) (q (w 0x103c16d42df8d0a 0x14342528285012a 0xdbc279843901ce 0x19ac10b800d0e0a) (w 0x1bdc38384f5002a 0xb74355860d0036 0x19ac16f828d04ee 0x363848707002a))) (q (q (w 0x19ac00682530d09 0x2e4028400d802a 0xb7429686aa80a3 0xa34335400d801a) (w 0x194a04ac707002a 0x84c34242858516 0x1dfa16dc0150cd6 0x79c2e986850196)) (q (w 0x3412f80f905b6 0x81a0f3c0150cd6 0x3411980af0186 0x1a1400a866b03ce) (w 0x79e0348514801b 0x39e383820501cd 0x1b4407385390f0d 0x15fc3b482370ed6)))) (q (q (q (w 0x18e40af87070afa 0xa640f640e7801a 0x1bdc3cc80e7057a 0x18e40f2801b0252) (w 0x1c2404a8707001a 0x39e1d580c4812b 0x183412a82130231 0x1a1400a866b012a)) (q (w 0x1b440d8819c8233 0x31412583b1030a 0x18e40af81e50196 0x183412a8213001a) (w 0x1a1400a866b012a 0x98a006c1190dee 0x27c2e981198196 0x183412a800d015a))) (q (q (w 0x543358685012a 0xc05181be801b 0x13cc065837704c6 0x84c38384f50016) (w 0x25600a866b04aa 0x21612a82130109 0x183400680950e01 0x25634286f70036)) (q (w 0x23ca094c00b09e5 0x13d400687010016 0x19ac10980950e0e 0xa143848685002a) (w 0x3600a866b0e0e 0x1c1c00682810d55 0x1112006c0150cd6 0x57c3654095910e))))) (q (q (q (q (w 0x6c61ec83b4833b 0x2086c10d0715 0x95c10485bf0d26 0x140c49040018176) (w 0x8ac11d41ed801a 0x8de3c0800c8467 0xa9c125c39b0a35 0x1a410982510de2)) (q (w 0x19ac38481930d0a 0x17820c9c237002a 0x1a402b851b072a 0x8ac11b81810042) (w 0x94411982a70de2 0x8600a866b0426 0x22403f800509c9 0x2bc0d285bd019a))) (q (q (w 0x8410488d5059e 0x9441538233048e 0x8dc00685030426 0x1a1400a866b0456) (w 0x2142002c1930e12 0x19ac00286850256 0x2e44524005802a 0x1c22010c1670272)) (q (w 0xed43684005800a 0x3400480670e02 0x8ea02bc2370ca6 0x8b2044c21304a2) (w 0x1bc403480570496 0x1a141098251054e 0x9fc31283d90e12 0x1437b8237001a)))) (q (q (q (w 0x1412002c0150cd6 0x187a02bc0ed07b2 0x160068503000a 0x3610982530475) (w 0x2be10980cb040d 0x1400a827d0cd5 0x39a002c1ed0d56 0xbf2066c21304aa)) (q (w 0x39e008800f000e 0x12076c3e70009 0xfa40024137826e 0x59e1ab80048273) (w 0x120c0c3eb0009 0xf94002419387da 0x7b61ae8004834b 0x12115c4090009))) (q (q (w 0x102c0024233881a 0x8ee1b18004846f 0x12125c3650009 0xedc002428586d2) (w 0xb6e1d68004859f 0x1216ec3af0009 0xf6c00242df874e 0xbae1ee800485c3)) (q (w 0x12176c3df0009 0x4cc00242f3880a 0x4c609880048267 0x12096c12d0009) (w 0x4fc00241438286 0xbe62168004827f 0x1217dc4250009 0x10a400242ff884e))))))))) (q (q (q (q (q (q (q (q (w 0x1621580048603 0xdaa182c4150825 0x10541fc4307882a 0xc4620a83fc861b) (w 0x138a029c32700a5 0xc4e03682750216 0xc66352801b0c0d 0x84c190c0bb0fd9)) (q (w 0xa0429686a4864b 0x8aa193c0150cca 0x145414086a50a5e 0xc9c37584f500d2) (w 0xc9e00a86650de6 0x1fe17f807f05f5 0xcae193851f0ddd 0x2c3d7432d8dd6))) (q (q (w 0x69417d432f80f2 0xdbc43d433183da 0x1a40e980e68667 0xb7c19886f30c42) (w 0x1884073432d865a 0x5b60b682fc866b 0xcb417ec22b0de5 0xc9c29086ee865b)) (q (w 0x19fa196c32d066f 0x1baa01ec6f3007a 0x1bbc12183398a3e 0x1b6c00d86a5064e) (w 0xf43038199065a 0xa433f42438de6 0xf4303801b0d4a 0x90c31a832d0db6)))) (q (q (q (w 0x2ec16081ac8053 0x84c04981770422 0x5b60be816c807b 0x7c04280890631) (w 0xcb436d844d0d76 0x1bca00fc0150cca 0xcec121c4dd00d2 0x5f4196844705e2)) (q (w 0xcac3758009003e 0x54332800b0cfe 0x13fc37942c18052 0x1284073837909e6) (w 0x5b416087cb0892 0xcac3758009003e 0x54332867f0426 0xc0a00fc00b0052))) (q (q (w 0xd241a382d5102e 0xc3a014c32d0db6 0x23a20b6c10f05b6 0x39c148835903c6) (w 0x43c10281d3045a 0x19c379867f00d2 0x78e1a1824281cf 0xbd416d810f062d)) (q (w 0x7c19681e305de 0x17441ec837c83c7 0x162432687370512 0xa4181866502be) (w 0x2e43668635002a 0xb4c19b81e300ce 0x16c02c8349068e 0xc7c18e831b00ba))))) (q (q (q (q (w 0xc9c377832d0db6 0x146a014c01f0dc6 0x1a418084e100fa 0xdf4379848b0796) (w 0x162439b82fd1016 0x1b3416a8303066e 0x1b6c1a4834700ce 0x16600f86e3065a)) (q (w 0x1a416a819f1015 0xd1c07386f30d9a 0x1b8c19686db0692 0x7e02c8029003e) (w 0x1a411581d30669 0x1bcc00f833703da 0x7e19386ef0672 0xa612581430009))) (q (q (w 0x1662fe801b0c91 0x16e1e283c709e5 0x151202ec22b03cd 0x7c2c240e7803e) (w 0x7e00f8534833f 0x13ca0dcc24d0371 0x5441441e38426 0x8b600d81e78d6a)) (q (w 0x90e00a828d0ce9 0x137c0b981f9058d 0x94438884950012 0xa8c06f88e50426) (w 0x86c0e740df8d1e 0x63c17385e282e7 0x1a3c16d814902da 0x4cc189418f80f2)))) (q (q (q (w 0x8ec0c741cf8286 0x122c2e187d0831f 0x25c1c084fb0b3e 0x94413f862d07b2) (w 0x3fa0fcc01b0d6a 0x1a4c163821b828e 0x84c12881f9050a 0xd400a868f0cea)) (q (w 0x6c35a818f0db2 0x148415180090dfe 0xc5c0e182f4831f 0x43c0e7816d05f2) (w 0x5b611d806705b6 0x20540af827d0cb9 0xb5413f862d012e 0x148433a816d0db2))) (q (q (w 0x1ad40c78711002a 0x5b615186ff0036 0x63e34786930435 0x4cc03680150cea) (w 0x37c0fa41c38286 0xbe417983cb034a 0x9f432e82df000a 0x1ad40e180150cea)) (q (w 0xb1a06fc16d0a46 0x94406f8285031e 0x5434786750426 0x148415185230d6a) (w 0x5c04f85e281bf 0x9543f680cb018a 0xc120b6c68f0426 0x9fc07d418f8786)))))) (q (q (q (q (q (w 0x63c46f802d00b6 0x178c1bb809f0122 0x202415281df0fda 0x1a3c065821304aa) (w 0x38a016c0150cea 0xdc01680ad0072 0x32c29786b50322 0x1a3c33a821304aa)) (q (w 0xb606f8617002a 0x5433a82dd02d9 0x95406585c8806f 0xdc33a813f0426) (w 0xb43478037802a 0x1462016c0df0c2e 0x9e437f40398456 0x4cc0a1806c8123))) (q (q (w 0x4ce09a84e081f7 0x6b209ac5230d51 0x94c05d80b903fe 0x3c400f416d82de) (w 0x84c108401f81de 0xa0428f86fc81df 0x1432078c6fb0306 0xcf400241838302)) (q (w 0x17437f418f85fe 0x6b637e80f1024e 0x6b437e82810081 0x20e40a183008083) (w 0x146c2ef809106c2 0x148411581d30c42 0x1484119409180d2 0x24413a82ab0a36)))) (q (q (q (w 0x1bfc02080f100d2 0x1372020c041026a 0x1432048c4490676 0xc9434740f181da) (w 0x23740c6413584be 0x1a3a0c6c2130176 0x233445240018002 0x94c05d80b90b26)) (q (w 0x6b6292871b0d1e 0xbe40d281590971 0x16843fe81870586 0x2ac03988cd016e) (w 0x6c437f836f05be 0x140c10982530e22 0xf434786d90cba 0xf6000868f04a6))) (q (q (w 0xa1426d8019058d 0x84c1298135007a 0xb1a000c0010d1e 0x139200cc693090a) (w 0x400c82850172 0x147c38d820904fa 0x6b4347821304a6 0x206438e86b50c5a)) (q (w 0x148c000c6b504fe 0xf612980dc8033 0x94c0a7859303f5 0xc2039c0010d1e) (w 0x13405d8073024e 0x1c7413b82bb0426 0x6c37f868f0032 0x609a86170002))))) (q (q (q (q (w 0xa5a00cc21901e5 0x18fa018c0a5016e 0x112a026c0930012 0x8ec26e40738016) (w 0x60417586e48157 0x9ec0ee811081e7 0x145403f82ff0522 0xa7a09ac2dd0072)) (q (w 0x4c4036414f86e6 0x8c41904131827e 0x32c127415984b6 0x2620d6c693030f) (w 0xa9c00e805f0562 0x874065824f01c6 0x18c12d84f1043e 0x8a02fc1ad027a))) (q (q (w 0x1fbc02f8221054e 0x64202fc0bb04b6 0x17c02181a904b2 0x41202fc0c704b6) (w 0x644109821f043a 0x17c0d5803f0086 0xfe12d80bb018e 0x10e02482cf01d1)) (q (w 0x66a024c213040d 0x172201fc03f015e 0x5c025813f047e 0xb740c380cb04b6) (w 0x5c05e8320802f 0xc8200bc25b05ba 0x1fb2025c25b09e2 0x144c05d806109de)))) (q (q (q (w 0x61c12d80490cea 0x54065804b074a 0x5429886708097 0x1bc05c803f002e) (w 0x96c3bf8593059a 0x32c02580bb10e2 0xde2978036802f 0x95410982dd0189)) (q (w 0x12e0938128807f 0xf2202fc52f007d 0x4541e4405b80b6 0x18e07d82c480c3) (w 0x5540a8839900e1 0x59428a81af02ae 0x142c27b823d01ea 0x88c114802480df))) (q (q (w 0xac0f1802480e3 0x1c41f883e10c9e 0x3e408c8590804b 0x16412a82130146) (w 0x1c411c805e80e3 0x16632280590c92 0xdbc012852f05bd 0x9602c86510c92)) (q (w 0x9601284f50cb9 0x192401285230cb5 0x16616f888a804b 0xc02012c0150049) (w 0x8741fd405f81f6 0x266100802480e3 0x94140851f0cb5 0x9d2051c0150c8a))))))) (q (q (q (q (q (q (w 0x84c051865903e2 0x9400a864504a2 0x51c03140a38132 0x28c04c82510a42) (w 0x5432282810cb6 0x35408640a3804a 0x28c07f40af86de 0x9400a86450132)) (q (w 0xb7c1c440258c8e 0x2dc1c5409986de 0xa413c40a385ca 0xa616d822b0072) (w 0x1d4a01cc13b060d 0xb542a540bd85be 0x2ec03a40c7806a 0x49c040407581ba))) (q (q (w 0x37618582fa8103 0xb32067c0cf0571 0x38e0088007001e 0x202074c28f0049) (w 0x2060cb879101d6 0x172045c08b0449 0x8ac09a40eb89ea 0x19cc075867081f3)) (q (w 0x148c297852d0cea 0x4361458024820b 0x1c8a08ac52b0455 0x9203cc17d00f2) (w 0x147c30a41198512 0x4a630b851909ea 0x13a09ac27d0049 0x13e30b8129054e)))) (q (q (q (w 0x13a094c17b0049 0x8aa027c617022a 0x180208ac6170a42 0x1a408a88f70a46) (w 0x45630b804f0c26 0x17209dc067045d 0x180430b84f50a5e 0x45430a84f50efa)) (q (w 0x185c027861300d2 0x1762508090809f 0x13c2ff40918012 0x1060208668822b) (w 0x1a2a09ec49f01e1 0x1ac37d413f82b2 0x1ae09f86130036 0x19c20a8c27f04e1))) (q (q (w 0x544358801500d6 0x6c13f86b080d7 0x6cc038822682a3 0xd0c02c407186de) (w 0x13cc23f8071096a 0x1c6c27a878706de 0x54338821301da 0x1ae345806b052a)) (q (w 0x19c4035828b02d1 0x184a035c6b1002a 0x1bec358801b027e 0x41a035c06b00e3) (w 0x54338800d007a 0x2dc05280ce807b 0x13d41b784f3007a 0x1c6c00a86710426))))) (q (q (q (q (w 0x1c434585290e32 0x99201ec6b100d6 0x1a2c12b871b054e 0x1201ec03d0462) (w 0xab4132406b8696 0x85434582530e36 0xf601e80150ce2 0xb6c087886b0051)) (q (w 0x42428d40298456 0xa9c1158851041e 0xa8c245849105a6 0xf6402b837f0a42) (w 0x6c35881510c52 0x49401440578e6e 0xd436a827f0c52 0x15c2a980d901ae))) (q (q (w 0x18fc06f86f1017e 0x6c3588251007a 0x9fc31440298426 0x6c3588029012e) (w 0x6c358868b026a 0xa0435840298df6 0xcc42540578036 0x1c6402b86fa8067)) (q (w 0x142c07c40298052 0x3ca02bc28103a2 0xa2c02b878700de 0xa430986fb0e36) (w 0xa0429786b080af 0x38438d406f80ae 0x1ac2038c6130d16 0xa4037807102d2)))) (q (q (q (w 0x1be0b780248053 0xa52038c4a70049 0x12bc01240cf8392 0x3860e481c081af) (w 0x12e2079c1c90969 0x72425b40f98392 0x4260e481d6820f 0x9209fc1c903d5)) (q (w 0x2cc012415183b2 0x55612080248167 0x920abc16d0049 0x7240bf40258266) (w 0xd0c1a283868267 0x3c00381fa82b3 0xf431f40078022 0x181400d86ce8023))) (q (q (w 0x185400d86fc82cb 0x26e249809a82db 0x8b40b7c0df0e39 0x5433a80010c86) (w 0x2d404c417b8dfe 0x5433a817b0272 0x4d429186b482fb 0x1c720bfc0150cea)) (q (w 0x5433a817f021a 0x1540de819e82ff 0x72c14e829b01ce 0x15ac15e8755039a) (w 0xee442781e50b02 0x125c35a815f03ea 0xa04388848b094a 0x9dc09e80f10d3a)))))) (q (q (q (q (q (w 0x190c36485f5024e 0x5433a817b0002 0x1560bf817d0c5a 0x37e00080df0c85) (w 0x15438e80150cea 0x37c284871c80ab 0x15600a867500aa 0x90c316812303cd)) (q (w 0x4321816f00aa 0x4c202ac0150cea 0x7b401240df83ba 0x29405b81fa804b) (w 0x2de16f8112814b 0x1c72073c4790389 0xdc347402d805a 0x185c02a87f2806f))) (q (q (w 0x190c0168819006e 0x4643d540018002 0xde09c87aa805b 0x1eaa000c0010045) (w 0x58c04d4023826e 0x26e29782dc80ab 0x18c106851f0021 0x214428d81db058e)) (q (w 0x8ac1288213054e 0x190429080010c62 0x248c031c6330502 0x2b404f81be8233) (w 0x26c3f680c50256 0x4318821304aa 0x18c08c801b0bf6 0x2b609381b88137)))) (q (q (q (w 0x14bc04d82df0c6d 0x14bc49180ed015a 0x23ca04dc09b0c6e 0x18a056c0010a02) (w 0x2d43d540638136 0x79409f86b08137 0x4660b286a2816b 0x48e17581810d4d)) (q (w 0x4c6319801b0c6d 0x26209bc0150c5d 0x3ac0004087810e 0x4e60b686b281d7) (w 0xbec0b382030bbd 0x4fe1158000827b 0x78a0b1c02904e1 0x1c620b2c37109f2))) (q (q (w 0x1eaa0b3c283038e 0xe426e416d84fe 0x148c07586fc8073 0x14b40b1416f8a5e) (w 0x3a43d5416f82de 0x41600a810481d3 0x1c32029c32900a5 0x14b4297870f01d6)) (q (w 0x8dc1cf417b8a46 0x15c33840d181a2 0x55c33c417d81d6 0x5bc35441578d62) (w 0x61e24b82d082ff 0xb220b3c43b02cd 0x2c03c414f829e 0x15e075805680f3))))) (q (q (q (q (w 0x632073c20b01cd 0x2c048418d84a6 0x1d600b80748123 0x20c8c5010001) (w 0x13fc000419789fa 0x6a61568000833f 0x2034c0690001 0x40c00041ad854e)) (q (w 0x6be20880008207 0x20d9c40f0001 0xacc00041b9856a 0x7061548000837f) (w 0x20e1c2ab0001 0x146c00040f581ea 0x72628b8000838f 0x20e5c5190001))) (q (q (w 0x2a43d540018a2a 0x73614387aa8153 0x1eaa0e7c2ed0f55 0x4b43d541938326) (w 0x3de07e80f6825b 0xc420a2c0fd0289 0x3f418641d181fa 0x33e07e80ce83a7)) (q (w 0x1b207ec0b909c5 0x4b617f807f025a 0x3d40ebc13f0001 0xdbc0ac833283b3) (w 0x76e0d481c882b3 0x1a4055c0670155 0xe7a0efc51f0d62 0x7961b782df027e)))) (q (q (q (w 0xe20e2c0670389 0x127c004826f11ca 0x20607581270102 0xa4a030c11d00c1) (w 0x79e140811d835a 0x7ae252836109c1 0x1a4093811d0391 0x38c017411d8502)) (q (w 0x7d6273819f032e 0x78a0fcc1ad0395 0x70403641fb8016 0x1e00386a68383) (w 0x13a0e0c1c30381 0x4fc05e404f8036 0x7fe16a8778817b 0x80636b870f0dfa))) (q (q (w 0x10600a81ff0081 0x46c00381ad01a5 0xe741d282dd038e 0x3e00780e3027e) (w 0x3a069c1bf0391 0x75c274819f032e 0x5ba071c069068a 0x65c0ec416f8036)) (q (w 0x69417086dd03ff 0x1dac30a420381d6 0x1432082dd02be 0x78403e85630172) (w 0xcf441c808d09ba 0x13a40cf8197001e 0x1b5c09f81d7038e 0x1bf407183cb0156)))))))) (q (q (q (q (q (q (q (w 0x2ae03480eb0406 0x722101c1ad04c1 0x7fc083420780d2 0x148c339407380e6) (w 0x7fe2968270820f 0x1a2a105c1b3000d 0x14bc060820f81d6 0x30608282130a5a)) (q (w 0x38408481d50391 0x38610b821509d6 0x56a084c13f0395 0x7f40a7415b81c6) (w 0x28e1b783a90146 0x81a0a7c0170d19 0x75603481c103ea 0x7220fec52f0cc1))) (q (q (w 0x4740fe4211835a 0x7d40e441d183a2 0x85e0df824683fb 0x13ca10cc1a90491) (w 0x68a10dc36f0056 0x6b409f81c700d2 0x1a1c290817b0d5a 0x23a414281d48347)) (q (w 0x138210ec06909c6 0x1c3a10fc30101c6 0x5ec35681a30502 0x68e17981f882f7) (w 0x5ee0bd80150cd9 0x88610480b90439 0x8dc0e584eb04c9 0x792111c2c50596)))) (q (q (q (w 0x6a40b842258196 0x20f409f81f882e3 0x6b412b80fb0316 0x71447481d48453) (w 0xfc33c41c580ce 0x8ae00a86610152 0xa4a0edc19103b5 0x148c115422d844a)) (q (w 0x8be01686728457 0x8c600a822b01d2 0x54e11581530d65 0x14b4119c1f30335) (w 0x5fa11bc37b02c6 0x54c0f98237045a 0xb7409f82fe82a7 0x8c0bd81530156))) (q (q (w 0x1982011c2310456 0xb62918015005a 0x3a40168015045d 0x161c2ca8354805b) (w 0x163401380330612 0x16bc40d83d50ad2 0xb5422080410b62 0x9e249815f006a)) (q (w 0x19c16d813f04d9 0x5fc03480270d46 0x26c04c402789a6 0xdc00a86610067) (w 0x180441f802702a7 0x9e011817b005a 0x9e01382330d65 0x5fc01b803303fd))))) (q (q (q (q (w 0x9c01181150036 0x3ac0198672805b 0x6c0bf8037005a 0x9c2918115002a) (w 0xdc01940278046 0x54098862f005b 0x8e01180270bf6 0x49c013c1d90245)) (q (w 0xbfc06f81ca8067 0x37e093813f03ae 0x1fb4062812b0139 0x19e41098255018b) (w 0x14f20ecc19b05ba 0xd4c2a980050242 0x1a8a063c0c7011a 0x75a063c0c703be))) (q (q (w 0xbdc03483a509d2 0x162406c8433017e 0x4fc01a808d0aa6 0xbec07180c6811b) (w 0x234351823b05b6 0x25c28f86b1027e 0x23940eb408d87b2 0x1fc0a240c7832e)) (q (w 0xb84030807f85fe 0xcc40638007033e 0x4fc0f2836f05be 0x2340bf883f00c3) (w 0x5ec01181d90c02 0x37c07a8122811b 0x38e09382dd03ae 0xe8c091811b00fd)))) (q (q (q (w 0x43c16d81cb01ea 0x254351813f03ae 0x57c09380e3022a 0x1ac4086848f016a) (w 0x3740ac407f81d6 0x4fc05e82df00b2 0x1fc0bf80f101da 0x66c04686b3024e)) (q (w 0x31202cc17b0046 0x199a03fc21305ba 0x75c0c082eb01ea 0x54339812701be) (w 0x23602c82dd0a46 0x75a04ac52300b1 0x3160c880b580d2 0x54400780c90049))) (q (q (w 0x75c274819f073e 0x33c06382dd027e 0x15c0b180c500d2 0x16401180950a5a) (w 0x5fc00d8115011a 0x894346400f80b2 0x94076803a804b 0x960078095011a)) (q (w 0x254296820f0d19 0x18438c403b80b2 0x414086852d00c3 0x25402c800f0046) (w 0x28c0f1408d804a 0x4cc1b782df02b2 0x49c07580ed01e2 0xec046852d00c2)))))) (q (q (q (q (q (w 0x3c0128105012a 0x4da007c02300b2 0x3e007802380c6 0x1984007851f02ad) (w 0x62c10b4025802a 0x166086819a8077 0x10a012c0250d66 0x77408882b70236)) (q (w 0x10e09f81d70396 0x774088873300d5 0x37c0eb81cb0302 0x3ac093813f05ba) (w 0x1a9c47284dc80c3 0x940e7819302b6 0x23623e813c80d7 0x1441cb81bf0259))) (q (q (w 0x12407780690796 0x5402086610176 0xbea020c13f0926 0x11e411d82db00d6) (w 0x5ec09f80410d46 0x1acc33c8025001e 0x7c2020c16b0d62 0x8cc02040498372)) (q (w 0x44c053404182a6 0x6c435182db02f2 0x147c358813f0092 0x154330821304a6) (w 0x12401986b28093 0x5ec012804102fe 0x6aa019c679001e 0xc04053807700fa)))) (q (q (q (w 0x3cc05d833f0b26 0x94c019850d08fa 0x6e403680150cc2 0x4fc0eb81cb03ba) (w 0x124359812701d6 0x94007817b02fe 0x1ff2019c0410cf2 0x94c2dd80cf0352)) (q (w 0x4fc05b819b0106 0x10433c8025001e 0x2340ac40418066 0x4cc09f82df03ae) (w 0x49c07580ed01e2 0x94019837b0082 0x94291814e804b 0x5fc00d8115001e))) (q (q (w 0x1a407e4033804a 0x12629180248083 0x197c030825f0085 0x454093801503de) (w 0xcc012817f0036 0x6c08a8017001e 0x5e007802502fe 0xce06781a901dd)) (q (w 0x2cc03d80770009 0xb7c06881b7014a 0x1bc006813f03ca 0xcc060803b06de) (w 0x19cc346812f005a 0x3c0cc80150092 0xf2006c017004a 0x9400680eb0a5a))))) (q (q (q (q (w 0x21c17f400d801e 0x3e16f813f03ca 0x72200bc2df015d 0x87a012c19701ea) (w 0x1a2c142806904ea 0x70c0e08143027e 0x69a019c51f035a 0xcc09f81c700d2)) (q (w 0x50405e403b801a 0x54338802901fe 0x1a401981c70a3e 0xcc01d813f038e) (w 0xf2c1004033801a 0x1418082db05be 0x402002c4d706a6 0xee019800d026a))) (q (q (w 0x1b5c37e87690339 0x1416d82df0b6a 0x63c0bd848f03d2 0x12f4320810301f6) (w 0x65c36e81ad038e 0xec34681f9033e 0x160068033027e 0x2ac08581ed00bd)) (q (w 0x65c36e80050e32 0x6b40fc81c7033e 0xcc01d813f0d1a 0xf2002c00d02f6) (w 0x1411080050a3e 0x88a019c68d001a 0xcc0d682570452 0x32002c00d000a)))) (q (q (q (w 0x49c084800503ce 0x3618a8005800a 0x34019c52f0009 0x3201dc233001b) (w 0xb6400f404380b2 0xdf40b081bb037a 0xc8c299826704d2 0xa643f385a90b5e)) (q (w 0x1a40ed81c90d22 0x176c093852b0d62 0x7e33c83d10d3e 0x7ac04e8273008d) (w 0x1b406581d304c6 0x72400081b9077e 0x954093806901a6 0x122c24786b10a1a))) (q (q (w 0x49c1bd8679003e 0x180401d80430336 0x7e006817b000a 0x61c01580e111e5) (w 0x33433c403b824e 0x66c00f817f0162 0x1a409d401f8c02 0x7e019801e8087)) (q (w 0x2462023c3f103a1 0x12024c06900ce 0x11c07440518a56 0x9c403888350a1a) (w 0x6c0bf810d024e 0x140288059002a 0x200dc01f001a 0x1a410280490416))))))) (q (q (w 0x198442087f10d46 0x11e3588127002a 0x212403481b30001 0x392024c6b1024e) (w 0x1984024850d0076 0x1ac4023817f002a 0x6c295852f024e 0x34002817b003e)) (w 0xd8046 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16779165918),(1,1031440325292630162),(2,1867872),(3,128657491853504),(4,16175145189),(5,1876195),(6,15302394024),(7,120960574734432),(8,16107044904),(9,1080966726919684208),(10,53),(11,527419887501229760570331398240),(12,137454121558163),(16,1085473625216458915),(18,1925310),(19,9335178522712796299328),(20,131955623895152),(21,1925347),(22,117110135848988),(23,130857454813382),(24,959379432719794325),(25,1867841),(27,121510329843740),(28,72846562344937562622722145),(30,16107511920),(31,824258247879983200),(32,132505111232681),(33,16175087817),(34,130857454813350),(37,139103590564018),(38,128108473483304),(39,100615515185217),(41,8892375604550803562701),(43,1139527266104901728),(45,75566202654155718390333618),(46,8892402627798036660429),(49,12148080680),(52,1974511),(54,11678236816),(57,623994323909329222976733446189),(58,1031434278180151465),(60,125907571744901),(63,58035228567579573380448320),(64,139104396026056),(66,1031424932129742981),(68,869295345544495252),(69,6863008549520194945173),(72,132507124932813),(73,15638241449),(76,120960574455904),(77,117110136283164),(80,16912924769),(84,99516071190556),(86,124259109658802),(90,16779190368),(92,16175145129),(93,12282306727),(96,1466433),(103,1135012671696248861),(106,104465954168979),(107,130307497500716),(109,12886392929),(115,1085498365570261137),(118,139103053717600),(120,1139548160517644384),(122,1958123),(123,837756402512576541),(124,9298226494919463764013),(125,106114550341728),(127,869299193969549478),(128,16912908412),(131,138550545227828),(132,16778772576),(135,1646791),(138,1245208),(140,954873085051469896),(142,16980517057),(147,2072827),(148,125906229436460),(149,12282290339),(152,954868685393428505),(154,12953493548),(156,1135023667216056444),(159,1826912),(163,12282355879),(164,15369576614),(165,125908377215140),(170,132506520559660),(174,8855468579212129091696),(178,9335070435223637778613),(179,1067479020398936176),(180,16913399873),(182,12953493532),(183,14227611673),(184,102816686727334),(185,72846340952480183121256612),(189,1867876),(190,1139527261474258996),(191,14228652116),(193,1139548160517578848),(196,130857454461091),(198,1085468127658320008),(202,819750800968704165),(203,2056427),(207,2056411),(209,1126020316319375456),(210,121510330736736),(214,12953575607),(215,1826975),(217,1827035),(223,12819292335),(225,12953575583),(226,1085498365570457776),(227,15973728446),(229,16779034814),(230,16980123676),(234,1085495067236901008),(249,16980025372),(250,138004683096268),(251,132503030800542),(253,1126025815018365109),(254,130857454633150),(257,106115154485401),(259,16779190462),(264,137454926962871),(268,842274297670418582),(269,137454725800114),(270,1085495066498564192),(275,8855396521617889861744),(314,132504104607902),(329,1491124),(336,1126028564334477490),(343,129203489095812),(351,1125997774250328196),(358,109412279795844),(363,1139543212245557449),(365,14564270176),(368,121510733455456),(377,14967070816),(387,941364485729419361),(394,138551350796352),(407,129757741752521),(423,824258248618221716),(424,3579051196402905620505),(480,1139531116543770772),(616,1139532766214004890),(742,1134996176338190460),(819,1053962173263806516),(878,1135035763589218428),(882,1080992568060772464),(925,9335119980317432512564),(935,1053968221517553861),(1014,828762948696850585),(1033,1337586683192983560),(1040,3481897),(1058,10920801276951391404057),(1128,990909029164441747),(1140,1085498367650930864),(1145,137454121820338),(1166,131954281029696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369363 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x19e200dc5210009 0x408f806d037e 0x1a4093820701ce 0x340028315007a) (w 0x7e002852b0066 0x1940c68277056d 0x104474830700f6 0x81c000811f03ee)) (q (w 0xf403480b9024e 0x3400a8661062a 0x14ac0028033003e 0x1484339400d800a) (w 0x8e2958670803f 0x34002801f023a 0xa04006401f802a 0x641574033803e))) (q (q (w 0x1ec01581b502ea 0x138c07c81d503ea 0x2e410484df11d2 0x3412e802100d2) (w 0x14ac0084021803e 0x18c01980050042 0x80c3464021803e 0xae006811d003e)) (q (w 0x9d40e181af038d 0x211201dc069038a 0x9240c280bf1026 0x6b4109825101fe) (w 0xd40b681250d1a 0x57c00f803b0dae 0xac30a800502f6 0x86010800d023a)))) (q (q (q (w 0x3401082810e31 0x14ac0028521003e 0xcc0804005800a 0x6c002800d026a) (w 0x3612a807e800b 0x75410685210439 0x44005804d00a6 0xba40394011800a)) (q (w 0x2c0498177089a 0x197c09a8631000a 0x4600884d30a4a 0x1940ca81b302e5) (w 0x7540fa80450002 0x2c004805300d2 0x854056401b800a 0x26200fc0050016))) (q (q (w 0x6c3454021806e 0x46008851f0332 0x6e04d85210041 0x1a2a010c5291239) (w 0x140aa86790a5a 0x7e00f80ce8057 0x4432f801b0056 0xb841b8805a8023)) (q (w 0x23ca00dc19f05e6 0x24034805303ea 0x1a32015c0050016 0x6b40fe40118022) (w 0x2c004805300d2 0x67c0d14033800a 0xee28f8670806f 0xce33980110066))))) (q (q (q (q (w 0xce01981070cc1 0x1201ec2e30009 0x12ac0024041889e 0x11e06b8004808b) (w 0x12024c49b0009 0x1d3c002404d8e76 0xe001800480a3 0x12004c0090009)) (q (w 0x52c00240538292 0x1660aa800480ab 0x1202dc15d0009 0x214002400b8016) (w 0x17602e800480bf 0x12030c32f0009 0x1e4002404b8096 0x19603a800480c7))) (q (q (w 0x12033c0910009 0xb5c002406b8252 0x1be0b3800480db 0x12038c1fb0009) (w 0x234402d40058102 0x89c3728089034a 0xdc012851f00a2 0x84c124802b0a42)) (q (w 0x6b407f812b04a2 0x22202dc0110066 0xdc36e8031002e 0xac38c852b004a) (w 0x9440d680ff0256 0x44019805b0426 0x1c0238040802f 0x65c10d402580a2)))) (q (q (q (w 0x1ac010801b004a 0x86109802b0016 0x84290801f0059 0x861298064803f) (w 0x1acc109802b02d1 0x440198017003e 0x5e2818011802a 0xe400081b300dd)) (q (w 0x1a4004806703ea 0x5c34640018e32 0x8d4009808a803f 0xf04025801d029a) (w 0x1b402a806f06e2 0x19c2009c03d00c2 0x1a2a00ec11d0502 0x14ac00b8013000a))) (q (q (w 0x198407b81cc8027 0x3041358117011e 0xbcc00d81cb09a2 0x5e09380f1009a) (w 0x7c00980ed001d 0x49c1b78070801f 0x12c06086608027 0x1e003837102ca)) (q (w 0x8a00dc52b0039 0x440308013000a 0x1240034005801e 0x2c00d8005008a) (w 0xa82002c00f0022 0x594003c0450092 0x2c00b80f10426 0x3c0088005024e)))))) (q (q (q (q (q (w 0x49c0034005802a 0xa4c14080a0800f 0x2c0218028801f 0x3c06d4011800a) (w 0x4e1ba804a801f 0x2c034805d03e9 0x6e0048017816a 0x6c00ec51f0051)) (q (w 0x14149800f003f 0x1140c140258d1a 0x14b4330402b824e 0x142968056805b) (w 0xa4c14086790063 0xea007c00f004a 0x40400a85210036 0x9609885fa8037))) (q (q (w 0x8605d80530041 0x140bf804f0629 0xce007801b02da 0x5b4019801f0271) (w 0xfa019c0050036 0x3c01980a90a42 0x14bc00b40338036 0x1acc29680290012)) (q (w 0x6c002816d0066 0x14290801e802f 0x3542e6401f8036 0x944123812b00c6) (w 0x3ea014c213035a 0x7840f482c50002 0x3642ab88210342 0x2fc01486d7006a)))) (q (q (q (w 0x91c1248185028e 0x94409a81ad012e 0x1bf409c86150c82 0x84c0028021003e) (w 0x600b800f0036 0x84c0618219019d 0xb34017401f84aa 0x16400e40298312)) (q (w 0x24014402f800a 0x7c00e800b00d2 0x14101805f005e 0x4ac0b880ce8013) (w 0x17c12a801f0b9a 0x7402c8168803b 0x410180090d66 0x6007801b002e))) (q (q (w 0x199a004c0150045 0x49c10880f5006e 0x5408e80090056 0x5f2004c00f0002) (w 0x14330852f005a 0x260008009002a 0x46004852b0021 0x4fc16d82450745)) (q (w 0x49c029810f0212 0x4600780010022 0x45401283510231 0x64001401582fe) (w 0x7cc00a800b069e 0x49c03880210022 0x3c00080090502 0x4ac3f64003800a))))) (q (q (w 0x17c001809f057e 0x49c109801504aa 0x7cc01080050502 0x3c00080090022) (w 0x143400980068007 0x2400781270426 0x4540b780270002 0xc00281270502)) (w 0x32002c0090002 0xc00280310502 0x780010012 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h59 h60 h64 h94 h107 h122
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R u64 (R u60 (R u59 Z3057 59) 60) 64)
  have u44 := (R u64 (R u60 (R u59 Z3058 59) 60) 64)
  have u28 := (R u64 (R u60 (R u59 Z3059 59) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2369363 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1222,Z2381,Z3945⟩,⟨(R u71 Z370 71),(R u94 Z1539 94),(R u101 Z2736 101),(R Z4040 u27 27)⟩,⟨(R Z678 u30 30),Z1831,(R u121 Z3144 121),Z4147⟩,⟨Z913,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3619,Z913⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1279 121),Z2472,Z3966⟩,⟨Z470,Z1583,Z2791,Z4066⟩,⟨Z758,(R u37 (R Z1888 u5 5) 37),(R u64 (R u60 Z3276 60) 64),Z758⟩,⟨(R (R Z995 u28 28) u52 52),(R (R u107 Z2220 107) u123 123),Z3733,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z183,Z1379,(R (R Z2564 u49 49) u52 52),Z3997⟩,⟨(R (R Z519 u27 27) u43 43),(R u94 Z1634 94),Z2834,(R Z4093 u51 51)⟩,⟨Z803,(R u101 Z1936 101),Z3352,Z803⟩,⟨(R Z1070 u69 69),(R u101 Z2311 101),Z3868,(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z319 71),Z1437,(R Z2644 u123 123),Z4019⟩,⟨Z584,Z1751,(R Z2909 u128 128),Z4119⟩,⟨Z879,Z2053,Z3469,Z879⟩,⟨Z1182,Z2361,Z3919,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1226,(R u107 Z2414 107),Z3950⟩,⟨(R u65 Z418 65),(R u94 Z1543 94),Z2748,(R (R Z4045 u27 27) u51 51)⟩,⟨(R u94 Z698 94),(R (R Z1844 u44 44) u52 52),(R u94 Z3194 94),(R Z4152 u63 63)⟩,⟨Z947,(R Z2166 u122 122),Z3653,Z947⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1309 u25 25) u28 28) u30 30),(R Z2485 u128 128),Z3976⟩,⟨Z478,Z1588,Z2795,Z4070⟩,⟨Z777,(R u101 Z1892 101),(R u64 Z3280 64),Z777⟩,⟨Z1012,(R u107 Z2251 107),Z3775,Z1012⟩⟩,⟨⟨Z187,(R Z1390 u123 123),(R Z2588 u122 122),Z4002⟩,⟨(R u107 Z526 107),(R u37 (R u1 Z1672 1) 37),Z2843,(R Z4101 u63 63)⟩,⟨Z811,(R u37 (R u7 Z1971 7) 37),Z3386,Z811⟩,⟨Z1076,Z2325,Z3877,Z1076⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z1470 u25 25) u30 30) u61 61),Z2676,Z4025⟩,⟨Z597,Z1755,(R u121 Z2940 121),(R Z4123 u51 51)⟩,⟨Z894,Z2057,Z3515,Z894⟩,⟨Z1195,Z2368,Z3926,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1231,(R u107 Z2427 107),(R Z3955 u51 51)⟩,⟨Z436,(R u94 Z1547 94),Z2768,Z4050⟩,⟨(R u71 Z739 71),Z1866,Z3253,(R Z4157 u63 63)⟩,⟨Z958,(R u107 Z2198 107),Z3663,Z958⟩⟩,⟨⟨Z141,(R (R (R Z1313 u25 25) u30 30) u58 58),(R u121 Z2519 121),(R Z3982 u27 27)⟩,⟨Z482,Z1595,Z2799,Z4075⟩,⟨Z791,(R u101 Z1899 101),(R u64 Z3284 64),Z791⟩,⟨Z1020,(R u107 Z2258 107),Z3783,Z1020⟩⟩,⟨⟨Z261,Z1421,(R Z2593 u122 122),Z4008⟩,⟨(R u107 Z538 107),(R u101 (R u65 Z1704 65) 101),Z2858,Z4107⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z2000 71) 101),Z3432,(R u65 Z849 65)⟩,⟨(R u71 Z1163 71),Z2342,Z3897,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z335 7),Z1499,Z2683,Z4030⟩,⟨Z609,Z1760,(R u121 Z2944 121),Z4129⟩,⟨Z902,(R u121 Z2096 121),Z3564,Z902⟩,⟨Z1210,Z2372,Z3932,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1271 121),(R Z2457 u44 44),Z3961⟩,⟨Z456,Z1553,Z2783,Z4061⟩,⟨(R u71 Z746 71),Z1870,(R (R Z3260 u123 123) u128 128),Z4163⟩,⟨Z970,(R u107 Z2207 107),Z3710,Z970⟩⟩,⟨⟨Z178,(R u94 Z1331 94),(R u121 Z2532 121),Z3992⟩,⟨Z487,Z1603,Z2804,Z4084⟩,⟨Z799,(R u37 Z1911 37),Z3333,Z799⟩,⟨Z1025,Z2276,Z3830,Z1025⟩⟩,⟨⟨(R u7 Z306 7),Z1426,Z2636,Z4013⟩,⟨(R (R Z570 u28 28) u44 44),Z1732,Z2888,(R Z4113 u63 63)⟩,⟨Z859,Z2049,Z3437,Z859⟩,⟨(R u71 Z1172 71),Z2348,Z3908,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u94 Z1535 94),Z2692,(R Z4035 u27 27)⟩,⟨(R Z647 u69 69),(R (R Z1791 u43 43) u51 51),(R u121 Z3137 121),(R Z4135 u51 51)⟩,⟨Z906,(R u121 Z2109 121),Z3570,Z906⟩,⟨Z1217,Z2377,Z3939,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1223,Z2382,Z3947⟩,⟨Z386,(R u94 Z1540 94),(R u101 Z2738 101),(R Z4041 u27 27)⟩,⟨(R u94 Z684 94),(R (R Z1839 u44 44) u52 52),Z3158,(R Z4148 u51 51)⟩,⟨Z915,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3620,Z915⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1280 121),Z2476,Z3969⟩,⟨Z473,Z1584,Z2792,Z4067⟩,⟨Z770,(R u101 Z1889 101),(R u64 (R u60 Z3277 60) 64),Z770⟩,⟨(R (R Z996 u28 28) u52 52),(R (R u107 Z2221 107) u123 123),Z3756,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨Z184,Z1381,(R (R (R Z2565 u49 49) u52 52) u58 58),(R Z3998 u63 63)⟩,⟨Z522,(R u94 Z1635 94),Z2837,(R Z4094 u51 51)⟩,⟨Z804,(R u101 Z1937 101),Z3382,Z804⟩,⟨(R Z1072 u69 69),(R u101 Z2317 101),Z3874,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1446 u124 124),(R Z2645 u123 123),Z4021⟩,⟨Z593,Z1752,(R Z2910 u128 128),Z4120⟩,⟨Z882,Z2054,Z3509,Z882⟩,⟨Z1183,Z2362,Z3920,Z1183⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1227,(R u107 Z2415 107),Z3951⟩,⟨(R u65 Z421 65),(R u94 Z1544 94),Z2753,(R Z4046 u27 27)⟩,⟨(R u7 Z710 7),Z1845,(R u94 Z3204 94),(R Z4153 u51 51)⟩,⟨Z948,(R Z2167 u122 122),Z3656,Z948⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z2486 u128 128),Z3978⟩,⟨Z479,Z1589,Z2796,Z4072⟩,⟨Z782,(R u101 Z1895 101),(R u64 (R u60 Z3281 60) 64),Z782⟩,⟨Z1017,(R u107 Z2253 107),Z3776,Z1017⟩⟩,⟨⟨Z188,(R Z1391 u123 123),(R Z2589 u122 122),Z4004⟩,⟨(R u107 Z529 107),(R u101 (R u65 Z1692 65) 101),Z2850,(R Z4102 u63 63)⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1988 71) 101),Z3388,(R u65 Z840 65)⟩,⟨(R Z1098 u30 30),Z2329,Z3879,(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1474 94),Z2677,Z4027⟩,⟨Z598,Z1756,(R u121 Z2941 121),Z4124⟩,⟨Z897,Z2059,Z3534,Z897⟩,⟨Z1200,Z2369,Z3928,Z1200⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1265 121),Z2432,Z3956⟩,⟨Z440,(R u94 Z1549 94),Z2771,Z4055⟩,⟨(R u71 Z740 71),Z1867,Z3257,(R Z4158 u51 51)⟩,⟨Z961,(R u107 Z2201 107),Z3665,Z961⟩⟩,⟨⟨Z158,(R u94 Z1319 94),(R u121 Z2523 121),Z3984⟩,⟨Z484,Z1597,Z2801,Z4077⟩,⟨Z794,(R u101 Z1901 101),Z3319,Z794⟩,⟨Z1021,Z2260,Z3823,Z1021⟩⟩,⟨⟨Z264,Z1422,Z2626,Z4010⟩,⟨Z540,Z1712,Z2859,(R Z4109 u51 51)⟩,⟨(R u65 Z851 65),Z2011,Z3433,(R u65 Z851 65)⟩,⟨(R u71 Z1165 71),Z2345,Z3902,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1527 94),Z2685,Z4032⟩,⟨Z629,Z1761,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4130 u63 63)⟩,⟨Z903,(R u121 Z2100 121),Z3566,Z903⟩,⟨Z1212,Z2373,Z3936,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1274 121),Z2462,Z3962⟩,⟨Z459,Z1555,Z2784,Z4063⟩,⟨(R u71 Z748 71),(R u37 Z1873 37),(R (R Z3262 u123 123) u128 128),(R Z4164 u63 63)⟩,⟨(R Z991 u28 28),(R u107 Z2214 107),Z3712,(R Z991 u28 28)⟩⟩,⟨⟨Z179,(R Z1338 u122 122),Z2541,Z3993⟩,⟨Z488,Z1606,Z2805,Z4086⟩,⟨Z800,(R u101 Z1932 101),Z3335,Z800⟩,⟨Z1028,(R u37 Z2278 37),Z3854,Z1028⟩⟩,⟨⟨(R u7 Z315 7),Z1428,Z2639,Z4015⟩,⟨(R (R Z571 u28 28) u44 44),Z1734,Z2897,Z4114⟩,⟨Z864,Z2050,Z3439,Z864⟩,⟨(R u71 Z1174 71),Z2356,Z3909,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1536 94),Z2700,(R Z4037 u27 27)⟩,⟨(R Z649 u69 69),(R u107 Z1799 107),(R u121 Z3138 121),Z4136⟩,⟨Z908,Z2117,Z3589,Z908⟩,⟨Z1219,Z2378,Z3940,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1224,(R u107 Z2409 107),Z3948⟩,⟨(R u1 Z398 1),(R u94 Z1541 94),(R u101 Z2740 101),(R Z4043 u27 27)⟩,⟨(R u94 Z690 94),(R (R Z1842 u44 44) u52 52),(R (R (R Z3183 u30 30) u58 58) u61 61),Z4149⟩,⟨Z917,(R (R Z2143 u44 44) u58 58),Z3633,Z917⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1282,(R Z2482 u128 128),Z3973⟩,⟨Z476,Z1585,Z2793,Z4068⟩,⟨Z771,(R u101 Z1890 101),(R u64 Z3278 64),Z771⟩,⟨Z1000,(R (R u107 Z2222 107) u123 123),Z3762,Z1000⟩⟩,⟨⟨Z185,Z1384,(R (R Z2567 u52 52) u58 58),Z3999⟩,⟨(R u107 Z523 107),(R Z1657 u128 128),Z2839,Z4096⟩,⟨Z805,(R u101 Z1939 101),Z3384,Z805⟩,⟨(R Z1073 u69 69),(R u101 Z2320 101),Z3875,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),Z1447,(R Z2646 u123 123),Z4023⟩,⟨Z595,Z1753,(R Z2911 u128 128),Z4121⟩,⟨Z891,Z2055,Z3510,Z891⟩,⟨Z1193,Z2366,Z3922,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1228,Z2418,Z3953⟩,⟨(R u65 Z427 65),(R u94 Z1545 94),Z2764,(R Z4048 u27 27)⟩,⟨(R u7 Z716 7),Z1848,(R (R Z3205 u122 122) u128 128),Z4154⟩,⟨Z950,(R Z2168 u122 122),Z3658,Z950⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z2487 u128 128),(R Z3979 u63 63)⟩,⟨Z480,Z1592,Z2797,Z4073⟩,⟨Z788,(R u101 Z1896 101),(R u64 (R u60 Z3282 60) 64),Z788⟩,⟨Z1018,(R u107 Z2254 107),Z3780,Z1018⟩⟩,⟨⟨Z189,(R Z1392 u123 123),(R Z2591 u122 122),Z4006⟩,⟨Z531,(R u101 (R u65 Z1698 65) 101),Z2855,Z4103⟩,⟨(R u65 Z845 65),(R u101 (R u71 Z1997 71) 101),Z3425,(R u65 Z845 65)⟩,⟨(R Z1102 u30 30),Z2336,Z3881,(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u94 Z1475 94),Z2679,Z4028⟩,⟨Z602,Z1758,(R u121 Z2942 121),Z4125⟩,⟨Z899,Z2060,Z3550,Z899⟩,⟨Z1206,Z2370,(R Z3929 u51 51),Z1206⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1268 121),Z2435,Z3958⟩,⟨Z452,(R u94 Z1550 94),Z2780,Z4058⟩,⟨(R u71 Z742 71),Z1868,(R (R Z3258 u123 123) u128 128),(R Z4160 u51 51)⟩,⟨Z964,(R u107 Z2203 107),Z3691,Z964⟩⟩,⟨⟨Z161,Z1322,(R u121 Z2525 121),Z3988⟩,⟨Z485,Z1598,Z2802,(R Z4078 u63 63)⟩,⟨Z796,(R u101 (R Z1904 u69 69) 101),Z3321,Z796⟩,⟨Z1022,Z2262,Z3827,Z1022⟩⟩,⟨⟨Z267,Z1423,Z2627,Z4011⟩,⟨Z546,Z1726,(R u64 Z2873 64),Z4110⟩,⟨(R u65 Z853 65),Z2035,Z3434,(R u65 Z853 65)⟩,⟨(R u71 Z1169 71),Z2346,Z3904,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1529 94),Z2686,(R Z4033 u63 63)⟩,⟨Z632,Z1763,(R u121 Z3132 121),(R Z4131 u63 63)⟩,⟨Z904,(R u121 (R u107 Z2102 107) 121),Z3568,Z904⟩,⟨Z1213,Z2374,(R Z3937 u63 63),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z1276 121),Z2463,(R Z3963 u27 27)⟩,⟨Z467,Z1556,Z2788,(R Z4064 u63 63)⟩,⟨(R u71 Z749 71),(R u37 Z1879 37),(R Z3263 u123 123),(R Z4167 u63 63)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R u107 Z2217 107) u123 123),Z3713,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z180,Z1369,(R (R (R Z2562 u49 49) u52 52) u58 58),(R Z3994 u51 51)⟩,⟨Z491,(R (R Z1627 u28 28) u30 30),Z2806,Z4090⟩,⟨Z801,(R u101 Z1933 101),Z3337,Z801⟩,⟨Z1032,(R (R Z2299 u41 41) u61 61),Z3861,Z1032⟩⟩,⟨⟨(R u7 Z316 7),Z1431,(R Z2641 u123 123),(R Z4016 u63 63)⟩,⟨(R (R Z572 u28 28) u44 44),Z1749,(R Z2906 u128 128),Z4115⟩,⟨Z875,Z2051,Z3452,Z875⟩,⟨(R u71 Z1175 71),Z2358,Z3910,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1537 94),(R u101 Z2729 101),(R Z4038 u27 27)⟩,⟨Z652,Z1814,(R u121 Z3142 121),Z4138⟩,⟨Z910,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3615,Z910⟩,⟨Z1220,Z2379,Z3941,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1225,Z2411,Z3949⟩,⟨(R u65 Z415 65),(R u94 Z1542 94),(R u101 Z2742 101),(R Z4044 u27 27)⟩,⟨(R u94 Z697 94),(R (R Z1843 u44 44) u52 52),(R u94 Z3193 94),Z4151⟩,⟨Z945,(R Z2164 u122 122),Z3645,Z945⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1288,(R Z2484 u128 128),(R Z3975 u51 51)⟩,⟨Z477,Z1586,Z2794,Z4069⟩,⟨Z774,(R u101 Z1891 101),(R u64 Z3279 64),Z774⟩,⟨Z1002,(R u107 Z2250 107),Z3763,Z1002⟩⟩,⟨⟨Z186,(R Z1389 u123 123),Z2586,(R Z4000 u27 27)⟩,⟨Z525,(R u37 (R u1 Z1666 1) 37),Z2841,Z4100⟩,⟨Z806,(R u37 (R u7 Z1962 7) 37),Z3385,Z806⟩,⟨(R Z1074 u69 69),(R u101 Z2322 101),Z3876,(R Z1074 u69 69)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z1469 u25 25) u30 30) u61 61),Z2674,Z4024⟩,⟨Z596,Z1754,(R u121 Z2939 121),(R Z4122 u51 51)⟩,⟨Z892,Z2056,Z3512,Z892⟩,⟨Z1194,Z2367,Z3925,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1229,(R u107 Z2420 107),Z3954⟩,⟨(R u65 Z430 65),(R u94 Z1546 94),Z2766,(R (R Z4049 u27 27) u63 63)⟩,⟨(R u71 Z736 71),Z1865,Z3251,Z4156⟩,⟨Z952,(R Z2169 u122 122),Z3660,Z952⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2516 121),Z3981⟩,⟨Z481,Z1594,Z2798,(R Z4074 u51 51)⟩,⟨Z790,(R u101 Z1898 101),(R u64 (R u60 Z3283 60) 64),Z790⟩,⟨Z1019,(R u107 Z2256 107),Z3782,Z1019⟩⟩,⟨⟨Z190,(R Z1393 u123 123),(R Z2592 u122 122),Z4007⟩,⟨(R u107 Z535 107),(R u101 (R u65 Z1703 65) 101),Z2856,Z4105⟩,⟨(R u65 Z847 65),(R u101 (R u71 Z1999 71) 101),Z3427,(R u65 Z847 65)⟩,⟨(R u7 Z1135 7),Z2341,Z3896,(R u7 Z1135 7)⟩⟩,⟨⟨Z334,(R u94 Z1476 94),Z2680,(R Z4029 u51 51)⟩,⟨Z605,Z1759,(R u121 Z2943 121),Z4128⟩,⟨Z901,(R u121 (R u107 Z2093 107) 121),Z3563,Z901⟩,⟨Z1209,Z2371,(R Z3930 u51 51),Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1270 121),(R u64 Z2449 64),(R Z3959 u63 63)⟩,⟨Z453,(R u94 Z1551 94),Z2781,(R Z4060 u51 51)⟩,⟨(R u71 Z745 71),Z1869,(R (R Z3259 u123 123) u128 128),(R (R Z4161 u51 51) u63 63)⟩,⟨Z966,(R u107 Z2205 107),Z3708,Z966⟩⟩,⟨⟨Z164,(R u94 Z1325 94),(R u121 Z2529 121),Z3990⟩,⟨Z486,Z1600,Z2803,Z4083⟩,⟨Z797,(R u37 Z1910 37),Z3331,Z797⟩,⟨Z1023,Z2267,Z3829,Z1023⟩⟩,⟨⟨(R Z298 u69 69),Z1425,Z2632,(R Z4012 u51 51)⟩,⟨(R (R Z569 u28 28) u44 44),Z1729,(R Z2882 u52 52),Z4112⟩,⟨(R u65 Z854 65),Z2048,Z3436,(R u65 Z854 65)⟩,⟨(R u71 Z1171 71),Z2347,(R Z3906 u27 27),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z365 71),(R u94 Z1533 94),Z2689,(R Z4034 u27 27)⟩,⟨(R Z646 u69 69),Z1765,(R u121 Z3136 121),Z4133⟩,⟨Z905,(R u121 (R u107 Z2106 107) 121),Z3569,Z905⟩,⟨Z1215,Z2375,(R Z3938 u63 63),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z1277 121),Z2465,Z3965⟩,⟨Z469,Z1580,Z2790,Z4065⟩,⟨(R u71 Z751 71),(R u37 Z1880 37),(R u64 (R u60 Z3275 60) 64),(R u71 Z751 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R u107 Z2219 107) u123 123),Z3715,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨Z181,Z1378,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3995⟩,⟨Z493,(R u94 Z1633 94),Z2833,Z4092⟩,⟨Z802,(R u101 Z1934 101),Z3339,Z802⟩,⟨Z1038,(R u101 Z2304 101),Z3866,Z1038⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1434,(R Z2642 u123 123),(R Z4017 u27 27)⟩,⟨Z573,Z1750,(R Z2907 u128 128),Z4118⟩,⟨Z877,Z2052,Z3458,Z877⟩,⟨Z1177,Z2359,Z3914,Z1177⟩⟩,⟨⟨(R u71 Z369 71),(R u94 Z1538 94),(R u101 Z2732 101),(R Z4039 u27 27)⟩,⟨(R Z675 u30 30),Z1818,(R u121 Z3143 121),(R Z4139 u63 63)⟩,⟨Z911,(R (R Z2139 u41 41) u44 44),Z3616,Z911⟩,⟨Z1221,Z2380,(R Z3943 u27 27),Z1221⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
