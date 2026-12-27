import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (lf 286725) (lf 9371806279240076607646) (lf 679987) (lf 1597540)) (node (lf 47830433718291) (lf 778319) (lf 3408153) (lf 47830433718291)) (node (lf 18144022470681) (lf 14967070875) (lf 3457393) (lf 18144022470681)) (node (lf 132504104607919) (lf 66528037642343) (lf 102265050841116) (lf 132504104607919))) (node (node (lf 1122313) (lf 811075) (lf 8255135803) (lf 13422788680)) (node (lf 1253401) (lf 5704933395) (lf 3522871) (lf 1253401)) (node (lf 106113677861009) (lf 1826911) (lf 3219847) (lf 106113677861009)) (node (lf 105015642742935) (lf 16040943787) (lf 14362001452) (lf 105015642742935))) (node (node (lf 647215) (lf 1646665) (lf 8523817057) (lf 15435874388)) (node (lf 1269787) (lf 122060220711062) (lf 3440973) (lf 1269787)) (node (lf 1450151) (lf 123710025212113) (lf 13422878792) (lf 1450151)) (node (lf 12550750362) (lf 1957999) (lf 139650191573046) (lf 12550750362))) (node (node (lf 14027071633) (lf 1925327) (lf 3416479) (lf 139653010145376)) (node (lf 87971467575436) (lf 66526963769369) (lf 3490145) (lf 87971467575436)) (node (lf 1433647) (lf 1603340847750594628) (lf 10200907800) (lf 1433647)) (node (lf 106115691405495) (lf 132507192074417) (lf 12885549120) (lf 106115691405495)))) (node (node (node (lf 13020315782) (lf 4362592289) (lf 8121147479) (lf 1597560)) (node (lf 87421443301523) (lf 1827023) (lf 3522845) (lf 87421443301523)) (node (lf 35736342700049) (lf 51133398294557) (lf 3424627) (lf 35736342700049)) (node (lf 132504104607889) (lf 66527500738633) (lf 131951865233436) (lf 132504104607889))) (node (node (lf 9740205138888510980100) (lf 55531042054213) (lf 115457101795695841518534718) (lf 14362001487)) (node (lf 84628054144109948558278664) (lf 12544200349672429731908) (lf 3440961) (lf 84628054144109948558278664)) (node (lf 2886000675) (lf 140202833862871) (lf 3441021) (lf 2886000675)) (node (lf 12282282134) (lf 68726792478765) (lf 983084) (lf 12282282134))) (node (node (lf 1433745) (lf 99135754527523827993837576) (lf 8389599297) (lf 17046683732)) (node (lf 87421711769747) (lf 48934106603545) (lf 3424597) (lf 87421711769747)) (node (lf 1450121) (lf 123709890896033) (lf 14362402902) (lf 1450121)) (node (lf 33539064438813) (lf 140203907735783) (lf 13893058618) (lf 33539064438813))) (node (node (lf 82814444134824463330082835) (lf 1053962173398220994) (lf 3547567) (lf 1015908)) (node (lf 120956816408716) (lf 119311441666201) (lf 3424613) (lf 120956816408716)) (node (lf 12819243183) (lf 108203214782563847118798886) (lf 13087473688) (lf 12819243183)) (node (lf 106115691372719) (lf 1085498367919587504) (lf 123158187999296) (lf 106115691372719)))) (node (node (node (lf 73735) (lf 12953567408) (lf 7986798647) (lf 13422420040)) (node (lf 118208171548823) (lf 132506252353741) (lf 3309863) (lf 118208171548823)) (node (lf 123705863954585) (lf 68725987057693) (lf 3375481) (lf 123705863954585)) (node (lf 3959840803) (lf 15638257865) (lf 12214255660) (lf 3959840803))) (node (node (lf 24740957921293) (lf 13691822274) (lf 17114579134) (lf 983119)) (node (lf 84628054252200188107194376) (lf 1761367) (lf 3227975) (lf 84628054252200188107194376)) (node (lf 56628003266595) (lf 140202699612319) (lf 3383707) (lf 56628003266595)) (node (lf 66524816023607) (lf 68726792429645) (lf 105565330604086) (lf 66524816023607))) (node (node (lf 1695903) (lf 8560262142083443753096) (lf 8121098337) (lf 14362280022)) (node (lf 981871590655615122) (lf 66526426882073) (lf 3359063) (lf 981871590655615122)) (node (lf 32438747504683) (lf 1013431976446263456) (lf 15436144742) (lf 32438747504683)) (node (lf 68723839311917) (lf 140203773452463) (lf 12483067962) (lf 68723839311917))) (node (node (lf 46730922074131) (lf 14832771277) (lf 3244301) (lf 15436054630)) (node (lf 10805829783) (lf 6376104027) (lf 3359079) (lf 10805829783)) (node (lf 16040452267) (lf 130857454854342) (lf 123155503644696) (lf 16040452267)) (node (lf 140200686117023) (lf 974947) (lf 12885884992) (lf 140200686117023)))) (node (node (node (lf 1122439) (lf 12953452704) (lf 8389615707) (lf 13422592072)) (node (lf 118209782210711) (lf 132506252353681) (lf 3359031) (lf 118209782210711)) (node (lf 123705863938201) (lf 123709890977949) (lf 3473785) (lf 123705863938201)) (node (lf 93694038668630720082395158) (lf 7181459499) (lf 1597484) (lf 93694038668630720082395158))) (node (node (lf 112710479126669) (lf 127008023060679) (lf 8523849841) (lf 17046683727)) (node (lf 118757994471574) (lf 103367511432038939215052822) (lf 3195211) (lf 118757994471574)) (node (lf 12282355879) (lf 1843297) (lf 12214919222) (lf 12282355879)) (node (lf 94905178124558541550665754) (lf 110016382146554406048989228) (lf 126456051843126) (lf 94905178124558541550665754))) (node (node (lf 10805715085) (lf 12175328519692063703106) (lf 3195139) (lf 126458870415456)) (node (lf 18143888236557) (lf 66526426865737) (lf 3539287) (lf 18143888236557)) (node (lf 11068316686594672508940) (lf 6778806307) (lf 1015815) (lf 11068316686594672508940)) (node (lf 35738356244535) (lf 111225344864161882050265136) (lf 12483264570) (lf 35738356244535))) (node (node (lf 46730922074117) (lf 15906611405) (lf 3326223) (lf 139654083887216)) (node (lf 12819095703) (lf 6107586587) (lf 3309933) (lf 12819095703)) (node (lf 35737416622125) (lf 130857387475110) (lf 10201530392) (lf 35737416622125)) (node (lf 140200551866527) (lf 1007699) (lf 1597524) (lf 140200551866527))))) (node (node (node (node (lf 9518817198302440767492) (lf 1581121) (lf 13651140118577370775602) (lf 15436636262)) (node (lf 30238650343447) (lf 909391) (lf 3473689) (lf 30238650343447)) (node (lf 35736342749209) (lf 122060556427418) (lf 3482023) (lf 35736342749209)) (node (lf 12953460881) (lf 66527500755017) (lf 105563585773596) (lf 12953460881))) (node (node (lf 40133852209157) (lf 1614019) (lf 8389501021) (lf 139651399532616)) (node (lf 18143619768341) (lf 5839151123) (lf 3359035) (lf 18143619768341)) (node (lf 123705863905425) (lf 105785658228184424664121374) (lf 3375485) (lf 123705863905425)) (node (lf 104465886920854) (lf 1941613) (lf 15033172012) (lf 104465886920854))) (node (node (lf 9961593105864873607174) (lf 57729259986953) (lf 8523817025) (lf 16107044948)) (node (lf 32437673631771) (lf 1777753) (lf 3227987) (lf 32437673631771)) (node (lf 1368201) (lf 123710025212065) (lf 1695879) (lf 1368201)) (node (lf 104466155389082) (lf 110621361578709332567638062) (lf 105565599039546) (lf 104466155389082))) (node (node (lf 14027202705) (lf 1794243) (lf 3490053) (lf 15435874404)) (node (lf 990879889489084556) (lf 66526426767385) (lf 3514795) (lf 990879889489084556)) (node (lf 3288719399) (lf 1603340847951945796) (lf 100065759117336) (lf 3288719399)) (node (lf 106115691405487) (lf 132507191877809) (lf 13893107776) (lf 106115691405487)))) (node (node (node (lf 872488965) (lf 4362575929) (lf 8121147447) (lf 1015875)) (node (lf 100615582834835) (lf 1958095) (lf 3522851) (lf 100615582834835)) (node (lf 106113677910173) (lf 53332555767885) (lf 3506547) (lf 106113677910173)) (node (lf 3959873587) (lf 66528037642313) (lf 10469965852) (lf 3959873587))) (node (node (lf 10268844169) (lf 55530236715013) (lf 140203773386943) (lf 819279)) (node (lf 84628054252200188107210772) (lf 12544200349672429731860) (lf 3522881) (lf 84628054252200188107210772)) (node (lf 6644129827) (lf 123710025162911) (lf 3506557) (lf 6644129827)) (node (lf 104465886920854) (lf 68727060930661) (lf 1015852) (lf 104465886920854))) (node (node (lf 1302663) (lf 8560262142083443769540) (lf 8389533793) (lf 14362116182)) (node (lf 102815008792731) (lf 66526963769431) (lf 3473749) (lf 102815008792731)) (node (lf 1908913) (lf 1013431976714764496) (lf 15033491552) (lf 1908913)) (node (lf 68723570860077) (lf 132507192058031) (lf 12482936890) (lf 68723570860077))) (node (node (lf 10403111059) (lf 6241755205) (lf 3178761) (lf 17046683748)) (node (lf 120957017759884) (lf 123709622395033) (lf 3457381) (lf 120957017759884)) (node (lf 16040468655) (lf 108203214755541699262988326) (lf 109961363914776) (lf 16040468655)) (node (lf 106115691372703) (lf 1085498367919390896) (lf 12885721152) (lf 106115691372703)))) (node (node (node (lf 188423) (lf 12953567392) (lf 7986667575) (lf 13422461000)) (node (lf 118209782161559) (lf 132506252353737) (lf 3522861) (lf 118209782161559)) (node (lf 123708011454623) (lf 68725718556749) (lf 3408249) (lf 123708011454623)) (node (lf 3959840787) (lf 16175145161) (lf 12482723884) (lf 3959840787))) (node (node (lf 24740957888517) (lf 1630279) (lf 140203706269886) (lf 1695864)) (node (lf 88520954929289) (lf 103367511432038939215151174) (lf 3375433) (lf 88520954929289)) (node (lf 56628540137507) (lf 140202699579551) (lf 10201653272) (lf 56628540137507)) (node (lf 66524279136281) (lf 68726792429613) (lf 12214501430) (lf 66524279136281))) (node (node (lf 927837191354318982) (lf 647245) (lf 8121098305) (lf 14362312790)) (node (lf 981886983952629915) (lf 53332287332425) (lf 3408215) (lf 981886983952629915)) (node (lf 32438613270563) (lf 1013430876934635680) (lf 16107233392) (lf 32438613270563)) (node (lf 68723839311901) (lf 8855513644349823500462) (lf 126456320278586) (lf 68723839311901))) (node (node (lf 46731190509587) (lf 15906513101) (lf 3162383) (lf 139653412798566)) (node (lf 12819112095) (lf 6241869907) (lf 3408231) (lf 12819112095)) (node (lf 12819226791) (lf 130857454854310) (lf 10201366552) (lf 12819226791)) (node (lf 105015911309471) (lf 974931) (lf 12885917760) (lf 105015911309471)))) (node (node (node (lf 1237127) (lf 565315) (lf 8389615675) (lf 126457259802696)) (node (lf 6715326495144419672198) (lf 8855378520966094717072) (lf 3408183) (lf 6715326495144419672198)) (node (lf 106113677893777) (lf 123709890863261) (lf 3506553) (lf 106113677893777)) (node (lf 93696104730989123407855654) (lf 109412288176133265261609002) (lf 13422362668) (lf 93696104730989123407855654))) (node (node (lf 13691388045) (lf 7896134315035445444742) (lf 8523849825) (lf 14362001492)) (node (lf 118757524684936) (lf 122060287959238) (lf 3244363) (lf 118757524684936)) (node (lf 15503581351) (lf 53332690051105) (lf 12483354682) (lf 15503581351)) (node (lf 94905178115550791936065562) (lf 16108069098) (lf 131953610063926) (lf 94905178115550791936065562))) (node (node (lf 10805715081) (lf 1695949) (lf 3227907) (lf 131956428636256)) (node (lf 15944730714125) (lf 48933972287513) (lf 3359067) (lf 15944730714125)) (node (lf 11068532865974057410602) (lf 13134568226422340206660) (lf 1106044) (lf 11068532865974057410602)) (node (lf 34638576148527) (lf 132507192107241) (lf 139650460008506) (lf 34638576148527))) (node (node (lf 46731190509573) (lf 15906480269) (lf 3358995) (lf 1015928)) (node (lf 14966579351) (lf 104576584825608357357961242) (lf 3162479) (lf 14966579351)) (node (lf 11216124826914795126800) (lf 1908841) (lf 10201563160) (lf 11216124826914795126800)) (node (lf 140200551833775) (lf 1007667) (lf 14362894422) (lf 140200551833775))))) (node (node (node (node (lf 1204359) (lf 4362592317) (lf 8523817079) (lf 16107724912)) (node (lf 47830836387863) (lf 1712335) (lf 3522841) (lf 47830836387863)) (node (lf 35736342732825) (lf 1810525) (lf 3359091) (lf 35736342732825)) (node (lf 16174817457) (lf 66528037642341) (lf 13087506460) (lf 16174817457))) (node (node (lf 40133852274697) (lf 1630403) (lf 14020088513050138345532) (lf 688207)) (node (lf 31337759285257) (lf 102157552558725185994768402) (lf 3391803) (lf 31337759285257)) (node (lf 123708011454617) (lf 105785658223678075989245982) (lf 3391869) (lf 123708011454617)) (node (lf 12752183462) (lf 68726792478821) (lf 819244) (lf 12752183462))) (node (node (lf 1187975) (lf 57729259970569) (lf 8389599345) (lf 983124)) (node (lf 32437539397651) (lf 48934106603593) (lf 3375445) (lf 32437539397651)) (node (lf 1908903) (lf 123710025179345) (lf 1106004) (lf 1908903)) (node (lf 35738222026797) (lf 132507192090855) (lf 13087752250) (lf 35738222026797))) (node (node (lf 7674638256168252833928) (lf 1925315) (lf 3514795) (lf 16107044964)) (node (lf 120957017759898) (lf 123709622509769) (lf 3375461) (lf 120957017759898)) (node (lf 7449485359) (lf 1892455) (lf 102264782405656) (lf 7449485359)) (node (lf 106115691405471) (lf 132507057660081) (lf 12885590080) (lf 106115691405471)))) (node (node (node (lf 4630585349) (lf 4362543153) (lf 8523800679) (lf 1597564)) (node (lf 118207768879251) (lf 1712209) (lf 3211559) (lf 118207768879251)) (node (lf 123705863954589) (lf 68725987057749) (lf 3539315) (lf 123705863954589)) (node (lf 3691405347) (lf 132506789404873) (lf 10469998620) (lf 3691405347))) (node (node (lf 13490069641) (lf 55531042086981) (lf 17114710238) (lf 16107044943)) (node (lf 84628054252196339615170568) (lf 12544182333624451366932) (lf 3547567) (lf 84628054252196339615170568)) (node (lf 10699552943005631823907) (lf 140202833862815) (lf 3539325) (lf 10699552943005631823907)) (node (lf 104465886920854) (lf 62129722662957) (lf 17046683692) (lf 104465886920854))) (node (node (lf 1433735) (lf 8560226109437932765320) (lf 8389533761) (lf 126458199326806)) (node (lf 102814874558611) (lf 53332287348761) (lf 3490133) (lf 102814874558611)) (node (lf 1908873) (lf 1013431976714764448) (lf 819207) (lf 1908873)) (node (lf 68723570860061) (lf 140203907735727) (lf 117660227125306) (lf 68723570860061))) (node (node (lf 10335994003) (lf 100344827939109294114897932) (lf 3211529) (lf 131956831289446)) (node (lf 6375596059) (lf 123159866687688) (lf 3506533) (lf 6375596059)) (node (lf 11745452199) (lf 108203214782563297027211302) (lf 10201235480) (lf 11745452199)) (node (lf 140200686117047) (lf 1085498367650955440) (lf 126456722931776) (lf 140200686117047)))) (node (node (node (lf 319495) (lf 106115624206496) (lf 13872496543862660726840) (lf 117661166649416)) (node (lf 100615985488019) (lf 123709085524113) (lf 3178801) (lf 100615985488019)) (node (lf 88521223381137) (lf 51132995575837) (lf 3424633) (lf 88521223381137)) (node (lf 31339772698647) (lf 1925227) (lf 12885426220) (lf 31339772698647))) (node (node (lf 42334217805837) (lf 56630687899719) (lf 140203706269886) (lf 1015887)) (node (lf 119307817394327) (lf 103367511432038939215151126) (lf 3408201) (lf 119307817394327)) (node (lf 56628540203047) (lf 8265145767599913156766) (lf 10470088732) (lf 56628540203047)) (node (lf 66524816023577) (lf 59930162339885) (lf 117659958689846) (lf 66524816023577))) (node (node (lf 1187857) (lf 745551) (lf 8120967233) (lf 139652339056726)) (node (lf 981886983952621714) (lf 66526963769429) (lf 3473751) (lf 981886983952621714)) (node (lf 58827831877675) (lf 6913040483) (lf 983047) (lf 58827831877675)) (node (lf 68723570745373) (lf 9372022478413690945710) (lf 131953878499386) (lf 68723570745373))) (node (node (lf 15944596496389) (lf 14832738501) (lf 3211535) (lf 16107110512)) (node (lf 10671579287) (lf 6241869851) (lf 3457383) (lf 10671579287)) (node (lf 16040583343) (lf 1071984270166769830) (lf 126454038577176) (lf 16040583343)) (node (lf 140200551866551) (lf 974899) (lf 139650862661696) (lf 140200551866551)))) (node (node (node (lf 1368199) (lf 581699) (lf 8523833403) (lf 131954818023496)) (node (lf 7895918115861830975622) (lf 5839167571) (lf 3424567) (lf 7895918115861830975622)) (node (lf 123705863938193) (lf 123160135155916) (lf 3539321) (lf 123705863938193)) (node (lf 93696104730989123407855638) (lf 16040960235) (lf 1695788) (lf 93696104730989123407855638))) (node (node (lf 647185) (lf 8486430125394151096454) (lf 8523849793) (lf 15033172052)) (node (lf 972865490711134344) (lf 122060287959190) (lf 3293515) (lf 972865490711134344)) (node (lf 15503646887) (lf 106389051217826615441096736) (lf 12886007872) (lf 15503646887)) (node (lf 12752216234) (lf 15906717900) (lf 12214796342) (lf 12752216234))) (node (node (lf 14026940553) (lf 1794253) (lf 3252619) (lf 15033368672)) (node (lf 85837127663781805736280084) (lf 66526426865689) (lf 3211615) (lf 85837127663781805736280084)) (node (lf 11068532865973856059404) (lf 1603340847951945826) (lf 17046683655) (lf 11068532865973856059404)) (node (lf 34638576148511) (lf 132507192107217) (lf 13087801408) (lf 34638576148511))) (node (node (lf 1237015) (lf 663631) (lf 3522835) (lf 17046683768)) (node (lf 14966841503) (lf 14967087323) (lf 3244399) (lf 14966841503)) (node (lf 12953460911) (lf 66527500755045) (lf 139648178307096) (lf 12953460911)) (node (lf 140200551833759) (lf 811091) (lf 15033983072) (lf 140200551833759))))) (node (node (node (node (lf 1597587) (lf 4362592313) (lf 8121147495) (lf 983107)) (node (lf 47832447000599) (lf 1695943) (lf 3440925) (lf 47832447000599)) (node (lf 53328528777241) (lf 68725718605909) (lf 3391859) (lf 53328528777241)) (node (lf 16174686353) (lf 62129454227529) (lf 126454307012636) (lf 16174686353))) (node (node (lf 9739988966106397196292) (lf 1613893) (lf 2089087) (lf 1695828)) (node (lf 48930482233353) (lf 46734814781461) (lf 3440955) (lf 48930482233353)) (node (lf 123708011454609) (lf 140202833862875) (lf 3416479) (lf 123708011454609)) (node (lf 12752183446) (lf 59930565189677) (lf 16107044908) (lf 12752183446))) (node (node (lf 1302673) (lf 99135754527527676485877828) (lf 8389599329) (lf 1015892)) (node (lf 50031738724379) (lf 66526426882133) (lf 3391829) (lf 50031738724379)) (node (lf 11879637129) (lf 123709890961617) (lf 14362001415) (lf 11879637129)) (node (lf 68723839311931) (lf 140203907735787) (lf 109963645616186) (lf 68723839311931))) (node (node (lf 5570224147) (lf 1925339) (lf 3522821) (lf 983140)) (node (lf 990879889489084556) (lf 123709622509721) (lf 3391845) (lf 990879889489084556)) (node (lf 7449468967) (lf 108203214782563847118798918) (lf 105563317338136) (lf 7449468967)) (node (lf 140200686117051) (lf 1085498367919587536) (lf 117660629778496) (lf 140200686117051)))) (node (node (node (lf 9592613174099549683717) (lf 96716463925156082222497824) (lf 7986798679) (lf 17047249022)) (node (lf 100615985504407) (lf 53331750395977) (lf 3227943) (lf 100615985504407)) (node (lf 106113677910169) (lf 53332555767837) (lf 3252619) (lf 106113677910169)) (node (lf 3691405331) (lf 16175145191) (lf 139648446742556) (lf 3691405331))) (node (node (lf 13490135177) (lf 55531042021381) (lf 17114710206) (lf 16107823216)) (node (lf 84628054252200188107210760) (lf 12544200349672429617172) (lf 3211591) (lf 84628054252200188107210760)) (node (lf 1368103) (lf 140202699612375) (lf 3359103) (lf 1368103)) (node (lf 35737953558553) (lf 68727060930605) (lf 102266795671606) (lf 35737953558553))) (node (node (lf 1433759) (lf 8560262142083443769480) (lf 8389402689) (lf 131955757547606)) (node (lf 120409073885339) (lf 66526426882121) (lf 3539285) (lf 120409073885339)) (node (lf 127555161342088) (lf 1013431976714698912) (lf 1106020) (lf 127555161342088)) (node (lf 35738221912093) (lf 140203773485287) (lf 123157785346106) (lf 35738221912093))) (node (node (lf 15944596496403) (lf 14027432133) (lf 3293449) (lf 15436021862)) (node (lf 10805829787) (lf 119311374549144) (lf 3539301) (lf 10805829787)) (node (lf 12819226795) (lf 131407143297191) (lf 117657945423896) (lf 12819226795)) (node (lf 140200686117039) (lf 1085497268139327664) (lf 131954281152576) (lf 140200686117039)))) (node (node (node (lf 581639) (lf 106115624206496) (lf 8523849851) (lf 123158724870216)) (node (lf 118209782145171) (lf 132505178546321) (lf 3211569) (lf 118209782145171)) (node (lf 106113677893785) (lf 68725718556701) (lf 3449251) (lf 106113677893785)) (node (lf 30239992635415) (lf 7315742763) (lf 548908) (lf 30239992635415))) (node (node (lf 9887797121270329483268) (lf 98530627489893313900199942) (lf 8523849849) (lf 1695868)) (node (lf 87971199107208) (lf 103367511405016791359471638) (lf 3490121) (lf 87971199107208)) (node (lf 10846928735012479320070) (lf 9371954918371161129118) (lf 1105964) (lf 10846928735012479320070)) (node (lf 94905178124558541550665770) (lf 68726792233005) (lf 123157516910646) (lf 94905178124558541550665770))) (node (node (lf 5435957257) (lf 876623) (lf 7584096321) (lf 15033204832)) (node (lf 1286173) (lf 53332287332377) (lf 3490135) (lf 1286173)) (node (lf 15704899755) (lf 7181475939) (lf 1106040) (lf 15704899755)) (node (lf 1564735) (lf 1974385) (lf 12483231802) (lf 1564735))) (node (node (lf 46731190542357) (lf 15906480325) (lf 3244303) (lf 16107143280)) (node (lf 12819095707) (lf 6376087579) (lf 3359083) (lf 12819095707)) (node (lf 1450033) (lf 127558852591782) (lf 131951596797976) (lf 1450033)) (node (lf 140200551866543) (lf 1007715) (lf 13423370312) (lf 140200551866543)))) (node (node (node (lf 1630343) (lf 680003) (lf 8255266875) (lf 13422755912)) (node (lf 7896026205551422750854) (lf 6107603027) (lf 3506487) (lf 7896026205551422750854)) (node (lf 123708011454621) (lf 121510666272924) (lf 3187075) (lf 123708011454621)) (node (lf 93696104730989123407757334) (lf 15906726059) (lf 688172) (lf 93696104730989123407757334))) (node (node (lf 647199) (lf 8486466157489704943750) (lf 8523817073) (lf 819284)) (node (lf 118757994471560) (lf 118761685827734) (lf 3342667) (lf 118757994471560)) (node (lf 1035927981531652230) (lf 123710025212121) (lf 1597575) (lf 1035927981531652230)) (node (lf 12752216218) (lf 16108069068) (lf 12214829110) (lf 12752216218))) (node (node (lf 11879587985) (lf 1925325) (lf 3350935) (lf 15033401440)) (node (lf 85837127663781805736230924) (lf 66526963769417) (lf 3318163) (lf 85837127663781805736230924)) (node (lf 11068532865974057410572) (lf 1603338648727339076) (lf 17046757502) (lf 11068532865974057410572)) (node (lf 69823216705591) (lf 132507192107185) (lf 109964048269376) (lf 69823216705591))) (node (node (lf 30238247673875) (lf 647239) (lf 3375385) (lf 17046683772)) (node (lf 1318945) (lf 14832853147) (lf 3408241) (lf 1318945)) (node (lf 16174686383) (lf 57731273498697) (lf 10469343260) (lf 16174686383)) (node (lf 7084410014100092207262) (lf 811059) (lf 819267) (lf 7084410014100092207262))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x130a11fc54304d1089600f8224847b0a1c11f423b850e08ea11bc2870479087613f821d046d09a629f8268800f001c13440098c0a002227dc5fd001113de306800889eb182400444e38bba002226fc5fb0011136e301800889af180400444c38b320022131c2630011089611280088447088c004425989be0962237c4df08dd0a9628782a4891f143c24744b18a1e12c225cc5210971000e2908002895b147c27d412d895a04b2034c4ad00d1003e256800e892712b4249447b8a2e11ea23bc52708ed129629384a488c7138c23144c189c6135a25bc4e3096d12f628185008917140c27a439b8a620e6a17dc53105f5119e29884668807142c201447d8a1a100a23dc509080511de2838402873713dc1cd42fb89b60bea152c4c3054909b6260826c84b312f412c412d891604b2034c47d00d1119e23d8068808711dc021400f88ce003a231c463001d11c60e484708b8b1cb42e2470980261c5a077c2c70e11014602880ee88b30b2422c472387261c8a36ac1250da916062e485808d170df43454137802a04da152c21f05490f0e14183c2864b0a04192432385020c8a014c0110051009e0088026846f005c11b43d3871e1c9202fc28b00bd0a6e142829a813b006c04e409f8036027a04dc01b01350cde14583d2827f007409f428985120cda19ac289066908fe112823e8477089411d43d585160f5211ec225047905c60b887268e970d541b4474983da085a22cc29d010e0ad2001c45900051d1e28c869106c5128e29884a287c70f8c219469d8a621a723a2c2c705ba15ba3a1c099034d1d060d281390d351cfe22284370cf11cd601780be8e670e2420a472f87920fa22e6c53b0e5e1732273c40509cd1a8e16a82dd0ae116d6204840b0b69171639987348463088c11845818b8a1a8c2c0473d871a0f241f6431f81ae0c7a397c2e50e5d0a9e1fe82a706bd1cee04682bc8e730a7415546cf834e069404786ce8e6f022c05b473587da0fbc13c839d04d11bfe20286fe84eb09d4138824a83d307ac0f480528e5f0ca41a882950e5d1cce111822504951bbe36986ee8d7f060c35f473183f607f4029472f8da610c2343c25f0d0d1cb6145828507d91cae14e82b6875f0ecc1d78664863b099c18e472982760f441b947278742055a392c13b07960dca391c1870e4300b40a7471f87920e341b946c580fa0ada357c6af055112fe25f825882e706a40d381730d891c760a181a28e370a741628229055a13ac1ad471987f20aaa38bc08300fe117238ac12f03511c4e0e885ac8d5b08a4356460f88020aaa264c42509920aaa2afc55f0c1e0022388c08708260672242c23506d511a6234848488eb11d4021470f86aa0d9a386c51108291c2e09e81a48e13102414e84c7882a1abc1554461898e1184289841507e20fcc1af84eb05591c1e04b81a889cf102c2e044bb89760962263c4c709ce1c0a240c481098d1ab61aa835a8a0b0d5414e840f055a1ab426285310a090cee19d80aa870f08a41c3836285a70c3c169470386be0ff415642d385a61c0a382c32106791ade11486b68e0708a415747018126069a37fc4070ce51bf620382d90df70e0c20a46f9830a0fba37bc42507ee0d7234fc1110d3d1bd604981a889a314c426841e183c206fa068c2ff01a11bce0908183042d1bc61e483ed030207c4377c32d08651b2e08981270d9516161e283708a6b161429a800882ff05fc02946ed827a0dda2c1c4490b051bae1c983ee830306240c080528dd30a5c029405f80be05ac02946e7853a0ad2372c24900ae091a371c41d036d1b861e6817f07d9132629481f38a2e1322065c0cb03e606fa36fc173029d12e625c8258838b07142ec46dd88aa197a36dc1d10afd07960fb81f900a5078e194843082df078c0f240ef81de06fc0e080f302dd1b660fa81a68ad314cc2b480088daf113c33d46d585260bac1a946d383de07c402946d183c2069a367c13900a505be0b780528d9b07f40d346cb879a014a364c69506d5121e2648517090d1b1e1aa837d06bd07960f2805289d713ac28184ca8d8704e436146c581e6014a361c1e903451b060be8139029d12262348488892b125427346bf82fa014a35ec52709cd1aee0f381be8d730b1c35bc29d05591ad614983ee8d670c3c16a82ae8d6316540c285a68d5f1a3c28945f98bf20022356c29d0805189e2a2862700a513a628b84e88d57171429d80088d53049405e46a7830a0fb224cc4990a6211fa352c04304b211d429084b88bef15042fb800889c3138c27044a188d21282297c5310a5d145628b8514893b145c24e46a386360c6413446a183a2177a240c52709011a7e09180528d0b07b4342469d8a0a100a23cc69d042d117e021845f08f11a76087812100a51a6e089812700a51a160f8818500a600ac34244cd830e00ac0a7446588ca1332292c5270a491a6614c834e8d2f1a4c288469589ca13c629884f08d2714c424c447181be037401980c501861176001804308b2148423a403781be037401b80c508e2116e001845d08b51a4628184ea895711a4255468f8a4e131a346c37d0c311a2e1aa835c8d13000c12c845b0a1e12ea343c267063d1a1609f814e8d070a640c383ec892b149c2894473808605ec239851f09291a0608e810d00a50996132800887031a0433183810cc91a061c2837d0cd9) (ReplayFast.packedGroup 6 0x1a6e0a5873083cb052c0f2468182961b4a31bc14b0d9d05ce0a581728303052c0c042ff82961a7a0b7c14b0d3503ae0a5816e80a7052c02940e182961a02031c0e101d60bfc06a405d80ba018c0a740cf8632033a319c0ff015518be16d861e851706cc388414b829618da0a6c14d017d052e319844502950a1611a82b284b7022c0d4414b85160a1412d862f02960f9a3d0c52909d20d720a5c25b0c5e0a14145814b07d51d1e0c283ea8d9308a436343f585b208a43a3841484c30d5411a86c90b39096e130825b0779067e28986bd0d1506660cf83f503311e7e14e8087056d0ffe1ff83f103351e7611d8378863b097c18e427387da09cc1f445158a2a10523cdc22905b20ee23ccc18504291e5e18682ae8f2b0f1c21947938432084c0c486d28f230ecc3bcc2290ef11e3e0c2821889330ca4173834c860712640ce40cf819e0c0a3b0c02b016d1ce603b873880ff01c403f43bf803a007c1ba43bb8776097c1df475b881e1e3a22ec01308b9087e210821e82e71dd40b94759858a1d82356c1fd0eb101fe0c7807e8b3b0dfc3564051808e014228fc59d0a3d143e319850e847b007c11e4237803e08da23ec711094211f239cc3170e710ab61aa829d046a0b14114836b0eb60ab23c7c2c5046a0a741aa837f04520d7c27284ed09a212dc15b824900fa008405d4727874e0f0a0bcc1790d490b3604382cd0e4d0d761aa837f06b91e3611482ac82fb05f43a881e88477007c11d478b83d21d0c029417d8422084c0be85d08f1301dc169446786fe119a3c3c097058112161bf835509091e16114835e8f070dfc1aa85308f031304201477f843208440f785d08efb0a7418b807709911dee26084ec8ef3109429481f309d2180a3bbc31906051dd600d801d03511dce09c81fb03491dc609e81a881eb01ac07a476f84ee0fba21ac17108691db61d585a48ed709343b4c27704611d9e1ce83d48ecb0b242f346f18462092a07ac0f501391bbe19384308dd30c5c2ff438789d60e1a365c5db039a163a307c1c90371089613184d7044a006c160409b800e089426b832905820aec173809a8c1b07b410843b9855a0ff41ad435786ae0ee20d5c08f0355173e39e83c9052e173a2e9c22905b211820b2c0bf01e202ea0b1c16502c60da22e8c11b0ba10f161e283728ba3042c02945cf8da610ba2e5c29307d9172639e85810dd1171e08b82188b5f0ca42164581879210b407e842e87c31d941f085ca8acb04e40d2453b87260fb2280c68b08f3125420a43e18bae11242e184450baa06141f085d7086e176c22485c3088a175422385cf0a0211e228bc02d0499140619685c90a7614041f683cd08561a6c10b45018b9214ec14c86d300a613ee1e6842e88f30f842eb84370bb611242e184450baa111c2e785c90a7613ec23c82990da6183223cc5d7086e176c22485c3088a175422385cf0b9214ec37883ed0ba608dc1e383cd0d360d3c1a883050b0211e40eb81ed0b5e14042eb84070b8e0b642b282ef00ee06cc16086fd00fa144428986930d1e183c0ce447988f2078c17744fb87c2175c21b85db0892170c22285d5088e173c2e4853b05260fb41e383cd0d360bec1a8830509f6160416182eb053a159403b85ff099213141fd869309a218342eb81ed0b5e06cc28b43e18bae10dc2ed84490b8611142ea84470b9e172429d83e10ba20e4c2e343e1831206041f086ee8ba3175c22385cf0892170c2e88565024a08622e8c5d7086e176c22485c3088a175422385d10b9d183610b86cb086517461bd85d70b9214ec0c2838f0ba2174c35686bd0a261bf40d985af03da18323b2c59307661742241c69109051d8e19482ba8ec3104404382350e551d7e0388079000514c61ad8531048d1d7634782a88eb7122c265475981e2069a3abc29d05651d56123836709e212ca3a9c4f106cd1d4608d874f830608623a6c68f09a51d061ad84eb89d60aa239cc10505561204055472d856a0cdc0554727820e02aa392c47b0a511c5e2e181cb0b2905b60b681568d0b03340df46018e22180422c417f830e05fa306c741042d073e0e785aa8c130a4c128445d810a020422e4605831a063c001460386b60ff415446018982127a2ffc2c90e710406061810101b917f629481f3055d11de33086230caa0a4c172835286b306441ac847683bb062c04181dc89f30f1c21643b989760d6422d42598772096427c45fb853e0aa22fcc2e30c25178e0f681a68a9b18ac2ff854d0d49150e10c85430425010e084804283bb07740ce45dd83da06922e6c637000e13d22ccc291069d0bee149834e85e301f40d3426b89720aac13582ac843f0a7c063830905e20bea10dc21f04360ab2178c29f05e20aaa2a2c2ad045e000a2a1c1eb030106b6097807d0359149e2f185268023004c00880ac8a7f09241af85318d7a12d223fc4ef06bd0cde268847e82d705ac19b446786aa0daa03fc2a100fe119a293c00709bd14861d683868a3f001c13445178e2211640eb83210861143e00384e28a1b054422e450b879e0dc204fc0f500d6027a284c29906a5141e14c83ee8a0715a416884d68a0307bc34244fb8b921732028c04b00a1116620984588013154c00444f78a9613ea27ac55b09ed138e2ab84f489bf14f427144db8a8a17e226bc54909bd130e2a884da850f153c26b42698a6e)) (q (ReplayFast.packedGroup 6 0x5fc02e83ec862b0a5c375422786fa14020bcc4810155016e03b82dd0892194c14c8039020a102402383a1079e0ffc14e830506120c5402d842b02f20fb4107837b0a2a12a202dc2990ca6102416e80a1085a0bec1a583db00b60bbc12682270d721a3c289854682f30154204860b0c6a1564193826b0b9a02141ca81790b550ffe1d182770cd20d541be871b0c420e4c28b43cf8532112432980770142141c1f5837b085603bc182848706950e862ad817e87331a6c1d04303857a06860d0872284871da4304407580ea0b0201bc00b006d065e278846906d2065c05540238c1618d4205832905ba01dc0828039060601f4011862105ca0af2011c40b05ba1bf4288851d0d2611a4011407580ea0af2079c6510b7a175c0c583170cea181c3188077020a00e410187c70b5e1e2c1e6866f073207fc20882ab01e6131426780cf0d2611a430f8023804602c2019c0330ca2020e14e80870e7100ce18b86750c0e18c42ab855500ee041401c82b103c616bc3c581e5078219bc02a841107321ce41558083098a133c34984f1095611a4244820f0162037c0198473001604d438483ff048618142574033862e01dc15584c50d26104402a86070c621ddc26483fb00661c221ccc66f08220ca401c840107320c0c11b807d097e0af21ccc03908020b0403e830280cb155c17d8327065a014c0bf82990a120bbc398839300ca0f1c283827b0a1d0c2e18587ae866303cc0ff4323866210c2067c29306521e4a04dc449079d009619482b1019e078c2d781f90135008e01280230e11088602a802881db104c20d82c9053a0ac4043818b033a180423e849b093e0a0411084a50d1e13040db81b9002603b217bc75f0a8909ae190842b056a1344288841502570dec34140ed85ee03b41cc812b064613743af826a8f3710943bbc3b30ccd1cc61c9868285f70bec177834c8ddf078c194855b085a05d41e381ff01c203dc17887770b99166616e82d70cb90f861f085d8892b16fc22485bc85e30c6c2cc420781c21a6418c87bd01370f1c04d41bf8892162a01cc7bb037e00e433f42058712105424a879a839f078c36e4039840e00e20b6c16d034905c60e7858c80731cc43e88453037e05c420482c9053a075c01c858d020a01dc218832105e21cb201cc1bf03ae028436e86770ab60ac41d08047023a0a6421786ef078e173418d8039040a1422386c409059210c421783210792116433884d106fa1c320b8c1bf02e216fa3e8c1bf0cf505c60df81d90bb2075c0b847cf88a619423e6c29f0555151e2a384148f97163418d865e8e63075c0df8731037e197c3a6c4550cf51cc60f18652866f0a04398401185920ac4009833700210db623f874d0509090e1b68369048608723e4c0870e591ef6070831b0d3106fe22481be8e6309fc3ab8628890f0e4c17743a1886210bc1968730837f1eec33e81bf0bae07640eb844f089a081c2de865d0cea078c37782098f8e10c4217829d05920cb41e683c701c7143c0d3855700a6028403e80f50e72162c070831b0072038a102c2ef00cb05fc03241bf88921eec33e8209040a113c22481d7074206fc060858b0cba01dc18b87c701ba121c2ff43a183ae1ef20b8c42f02e206f20b6c3a102d906be0da81af0b791f1e0f186508f8b1ef42c547c38322054c3714065805a01922c9c1d104d107162c981d1038917ee18385fa8f8301f43b84569800a15a23a9c7530a211c260cd819d026a04cc38447bf87260f9a25fc2c305ca0c0c0438650876f113c32e43a9876e0ea425f47b58632143a181c1af060602aa03ac2e5046d003e03a800e802f0dfc00b43f587120fd2130c40f04c111f6209847c801f08ac00742b9881e0ae21abc22106ad09861bf8260855b103c1564285881e0a12242c40f09091d8609087608d470ce435146c58c0a0672055c10500ee02aa35bc29d0d6e1314233c23509a21b14233410382061ed223fc2c50d6d010e0818042801f00cc011800f08fd032604a80c900d91ef634284e28f77110c21ec43d0cf51c560d885be88cf13c438a84668f730c5411682a8850b0a7416282848a43144c35e8520855b0dfc15647b7853a0b1c15547b5821211d23d9c57b036a19ea04bc09705791ec604b84e28f5f08b415747ad88da00a2351c2e10d4615b2387c3b30b591a361be870e8807119420145938b56071c2c94007800e17da05dc08b01750ae637382b9046a184a0b9c093017602e402d8172891b000c24681368a8f0df433444eb87061a3208ac02b022a02da00bc355045213ac1af40138026005c39585468dcb07442d44377827a0e3c1bb402784921b9401346dd88921b72366c44908a619da047c08f0d991eae139850e821f04840878052865f0cbc21647a9817202fc048802b00a51e9e18c85cc8c6f1dd434d86368bf30b742fc47a5871e0f241ba43cf889a19d21bcc3cf06f11bfe37f867c8f47139c33e464d8f46101c204864c8f471944207866e87170e2c33283890c390e2e1c583850c311e4e17283508f170f242d7477f8036007c15f43338d3610c421783330e630f34029437387920dca35fc671082216fa0a5c14b0d7d1b4e0a5877e8d9f052c3c9409b8296026a2e7c14b0b9d1a7e0a5878a82fb052c0be45c9829617222e8c14b0ba105fe0a5817e8a87052c2a140078296001a0f4c14b03d1) (q (ReplayFast.packedGroup 6 0x11c2dc81b3081604ac0eb81630212105428885130d261a3c15582af080208a40cd861b025e1c8c222866c82c715441bd83810712061430d84470cb2172c10c817502dd055e09585750ce219bc0ab84470cb1055e337812502ae0862084c5510d0204220abc55103060614340873e825719bc2a882130422052c0898659030a11443364047808e19c2082c219042607ac0a54047820a19bc21b8447088a19cc32c80470cd9042621b8672820b17b4320800d0aea042408286590aa21dcc31b82ff00561cdc26141098ce61eec2f641058cde11542f641038d7a149437b40f3871217c2076c08d057d03a610c8211024203aa071c41d03721b8c06180c50a190386242869506b9033e18982a88197106c34e40af88361e42056c725084902ae14b83ec814b0694391869a814701dc166409d85c2105204dc2e30e65021621b85f280eb0974032c2670779017604480b6808f1dd4023405b838a1c5c2f9405989860df41434047830a1d2409383988073004400680378892191a019c13d0f490046322800d801a1eec33f87bb001a1c4c008400d8022028400681b5035e00cc0e987b2806700cc2eb81c70f6500ce0fa87c4801b004400681710022074c36d400d802200340e24025882a1a5c145400d801a00e2009c31b063208fa006c0a1001a1b640fa80cb0d0a02741948036801b0044019801308921b340068025039d00e600880330072033434281c103ee0794023831d02ad011e074805901c900e62c984f4806f10d40de4033800a164c2ad402583ca07dc19487bd0049004e00886e50cf5004600987bb0022008e224867e80271eec33e8011802206d433d809b002206d433d83b7035e06d433387750732011c14c8013004619bc09e805c80470b2414e82b106ca103c11e80230c3e08d41bf82290d6e119c05284b30491008e0c3802d062a0e4c3b540138ca20ca43c587b100e9004601986cd00661b74019806500220b7422480130ce20f24216842f08120a742ad83990f8209aa009c0ab00ca016c03c8077002200cc204829d05ba0df41aa84150a2200dc0fa81fb0046134400983370a3a12ac2788513089200e4050860b0ab617642c6839900aa02b413580a3010a058c10740ad8ab6038427c82fb0f7a1e9a042c6bd08120a74042845d08ea0d6420f8421097208b4363405b80ca02ac019840905ba0df420a85130d1e1edc182847f00220a741aa8511006e07ec0118365047a1124050855b0c420e6402d858d01c20bec2158730815700cc041c4490cd1019601980230892194a008c0330dba00cc01180650d9a00363348653053a16d416e80390ab616fc043870d001a01e4008867107921604216832104d61804055818b0bb10046043855b0c1618d42ac82dd00720df420a85110a3a1a4c26884690e2206643628759031604d423685d90206079411080ae801b021c16e80a1001a0c8421683c90ce20df40778415060a147417d84690c6500360088087053a0b7401c82b50e5a180426c84d309a204240c7818d08d21a3c28880ad0d72086c20a800d000609143d64065889200ca01bc431085e0c841e084d109e20ad40d68368806719ec04d83b700660e3c04185bd00660f242ab8683073100ce2ab80830b7a0e64024803700ee162c03284f90065019601b80770b16008c2ab80830b7a0e6432882c90cce02841938209085607d42eb841b0256047402485a900ca1cc43bb83050ef2187a01bc6670cde0d54011864d0aae020c2de83990092015432882c9053a181c2aa80cf09f210c401981f50b16175c0828317072a106c26484c5099e0ecc1d8869d08d212240c880b1006e037a067c0230aae020c2de8399008e012432882c9053a0c9c06783c70856038a067c0230ca2199c337832106da187c2ab80830b7a1cc41cc408380461944164833900721eec04180ed010e162c2eb80f30642116426c84a1033204bc067866f07921c7c3ce40cf8aaa008c32880390592020c2c587bb067203b42eb80f3064218040c68667053a1164269868f0c0e063c17b8497010e136425081990a4a12ac2ab832d01560474024805507f618c41eb80a1019e01e422d81350086019410783050f3605ea079c55709f210b421883cd00660792067c413010e0b2414e803908b2180439684d909a6063c0c684a10d1e0bdc0cc8135020502ae02981e509f5008e067867b0d9a033c33d866900461b7416e855b06521e2c2d7839909f219c41e083cd0532101c1aa837d082a144428e84f108d20d9c11982c100fa02ac2c6811d0f7a1e9c1a740cf8136033c36e83b7019f112401181e30652155c3338333019e0b0c16d82bd0342187a067c32909f216bc1e68557066600cc2c583170f16078c06782e50605033e03b82370c3e0b04114807d02f20aba019c55701c21ef43da86988047008c01986cd0cf500ce04d8023840e06fc3c585af019e0f04019867b0b7e1afc334867105ba0d541be84150a2214740cb8022806716bc1e6878b019e078c19483d7056211242ab803305860b6c15e861f01f20a4c1c9817f00a60fbc0168242806711242de803301e5081e227874c837f1b7432e40cf84060ca42d781e3079a033c2c686ef0ab600943de81e4819f0f3410382e5019e1dfc07081be840f0f3419482b1046e0b0400d80f900a6081c0df439580ee1ba202ec3c9071e) (ReplayFast.packedGroup 6 0xd8c153842305510d0e15a8630868318c42238634844f0df4113414787da051c01d433f88921782113c355044d0cee222863486730ad431c4337859a13e2141c2d90506153219ac29307dd0cce22a82cc865b014c0c080d107d9038e0e480e28657103c2334015802a1232104c40f0411068620681a085db0ce4176428986720a22194c339066906661a88198864f0d3c0cc4323869a066218ec34b03310c6e1a981988247048c0cc4127824e0662086c10d0331044608881988227044c0cc431986320662092c12503310b9e173819885cb0b940cc42eb85d60662189c34503310c1e1a4819886070d1c0cc42998532066214ac29503310a4e149819885ff0d0c0cc42fb8682066217bc32b03310bc6196819885c70c9c0cc42cd86520662148c29103310b2e18d8198823304640cc411d823a066215ec33f0331047e08f819885070a0c13f827d06aa0dfc1148754856b10dc31a42ab85c61bea113c27f05060d9a0ccc1990569073e292868f03aa0c5c0e741998596061432e81990b6e197c30682aa83330b2c0c28227057a15c432e81b30816197c2d18657076618f41fa8617086e06643304227857a15c432e81b30816197c2d18657076618f42cc82268597197432f84450cb50af632e82bd05960ad2065c18b01950b2e32f84450cb60afe0c28120856b0ad432e4121847e0844090821a81d3061407442bd8cbe0aac32e42b58dba17a2155c4370cc10a2e3618761021e07a438e80b6850f018c39181e9037d09ee18b879084d7016401d426984360c8c02940e38f86038a132c10f0179098e1bd837d031109760f48216849308d4207872b0ef61672082c3af0ced00160028104816b001405a4157800a055a052c005014903a600280e8821f00140874245800a1ea20a5c0050295090e00286d2847f00143674199800a066211ec0050d3d05f6002817c832f00140cb4239800a17420bfc00502fd08de0028542844700141114225800a098a110c00504c907a600281e884370014340405f800a017a0c0c005030103ae00280ea80a700140294209859e1bea071c1c901c5081e16e841483cb0e4c14b851683c70c8421441d3879a07bc21941cf8e321092002c0050aad058e1b2816282570d94095416b86ca05aa023c373008d00ce0198046838f161402341c58ee2011a0dfc70b008d06f61bb8046835b0d9432641a186ca1bfa0ccc5cf008d065e2e48046831b0f1402341898e5e011a0bdc50b008d05c61e9804682df1ca4023413f8e7a011a09ec6ed008d04ee09d804681cf0dbc02340d58472011a068c3cb008d03061e8804680c704f40234059871e011a026c391008d012e1c68046808b0d9409f403b86ea011a00fc371008d00761b2838080370f24023401986ca08f2009c365046d00160b780050816156c2248437088e111429e855f0a96154c031803b060a004c00d823f04e209e426d8045003203bc2a4818d065203040c484c68037007c01d855b088a154c223854b000a10dc2af83c7009a0fac1a084f880270074023804b0026001401d80d1060a018c2ad84370abe112429e853505fa136c1128189058e1aec355841b039a006407784c90746039a00cc55b0892111c2a5853d000a004c29a8019003601dc02c401f8ab611142a98449030a14f200ec55b088a154c00284370abe007c00e87a48077018c002826901aa156c2228553000a10dc2af801f003a1e9401d40d58ab611142a984470a96001421b855f089214f406086d5024a150424c80d4807700ec02340e78ab611142a984470a96112429e837b070615040c286b48077156c2228553000a10dc2af816f0816153c01d83b30a01035616785488183156c223854b000a10dc2af801f05861d8c28140638ab6111c2a584490a7a05bc00c801b00c50136002855b074611142a984470a9610dc2af84490a7a05bc00f801d0032006c1bc83c7008e16bc2a7803b0d160134031c1b300b314cc09280b6809b15242ad84490a7a05bc20580050d7a144c0b884148077001401d404586f61be2009c005002613dc223855a80770dec02c83c9077d004e0b7840b003e0074002804d0026156c26d8449086e14f42af817b06f215a40d982dd0076016420a403b809a0c6c02280130ab6112429e8005086e157c222855309b605ec2b4803b078e16bc2a4811f02de012c28884d108b20c8403181e70f290136026804b008a00140cb80c101aa0664073825f007503062ad84450aa6001421b855f089214f429b81970d56072c20d804d008a0974193803b069e089407380c10342075c1f18214834305bc0c581b9094e1274145817b0a6506662ad84450aa6001421b855f089214f40cb804d009608fc06a829105e2039c13d819908561d1a0ccc04d0ab6112429e84450f32154a0cbc55b009a00142248437088a14f42af855303ce1e62026c04d009601140028119023e15a426f800d0c4d063e18387cc831b006400d82e70d51062600f801b053a0b042a4417b822e006400d80b682f31164043833a82e3140c00c801b05860b2c05e81250a9505be3ba853882c705d41ea40b5821e02d43614157842608640c480ea82570a5c024839307da1d9c18a410987660fd2023c66f008e17b4224867080ff031403f40478cc619bc3388641008e161c0958551086e19cc3a88680808f055c03b831705ba)))) (q (q (ReplayFast.packedGroup 6 0x69c09c817305d2004c26f806d82e60b9c04980c900da1e1c07b830105121b64069410f8346043c12d8222821f068c11181a3021e18dc015823104de09dc05985e7028a05041f781ab0176193c22b82ea8347068c0d5c10f0c6e00ac26b808b017602dc17681228347068c32780b30f9e179a0d1c10f0c6e02940f2801900c5043e05985e70f76195205ac0b30bbe02d401586370886188a05ac5f7011602cc2ef87bb0c4618dc22a8123016d02ce05a8149034602cc015825c816b043c37a810f0356052c05a82650116089405a8125017d02d605a8004821f04e40878004835707ac0d54225844a0454220855f03da10c410b8329024909963618264822b04542714269846a1cac3bd823986aa0dfc3c241a3828600ac0f481a2841300bc17580bc833f067c33e81e1887219ea0cfc43f04d105f6091811100a505c609182950331058e193832305d60a6a067c32706460a4c177407985d61cd2038c29307cd01ae09282168047008c2be806b001a1922035c5f500e205f42fa867f00f201c40f086d100d6157a03cc5f50cfa163c2ed86cb0412106c222867900f2033c31185ad0cd60e2413d8648819f06140388393050e0a4c19a83ed073a058c1084079804615f416e864880e31924011857d00e20b7433e40718cd6008c2be867f0cfa01c4289844700f101c603882290cfa19fc31184450cf2033c34780230afa00342fa81710b1e0e5432a8447049505c60c2821902e208e2067c6bd0cfe19f4387868a80e319fc10480710a26008c2be867d00f300342fa85c10366139c20a809b0e7e0dec1be8623030a0a4c071821880e3008c2be868f051601c40cf858e80e31af434780230afa00342fa855d0cfa19fc2fd82a700f201c42d683b306c20ff4067833a854f1a3c15786b9060a0c3408f82a708ee19e2153c6bd0d1e0e141d583b88517008c2be85c10cfa1e8c0d9828a833f01dc0cf82ae851719fc08485ac84d31cfc33f423787260a4c1284209888e19f20cfc3170cfd008e33e80230bea19fc39f8447032f06140c6c1250431008e011867c82f7132c34886c882df0164031818c82d71a3c35e82a9054e0aba09fc68f0d7a180a095c35b00f601cc19d411581160a2a064c08b022a032402940e18706082411a8752813b05ac1a2814a81330474029403985ca00e204ac1eb012a068a01bc647006e17942248644806f191c01b8645069601640c284370c92006c0c48273077a13e40bd816f032e08ec22382cc807f044c17b819880730a4c16682b503a600fc0cc4037806e15b4322812b007208dc2f28099036616cc3a487730d5a014c3238447024d026604c86130c8a0d2c04e8293088e191a04ec2370bca00e4095834b0132184c1c980370ada191431f837d080e0fbc07083a3033e027420a82c305a218ec166813f056a09a42e24237806e0afa01cc0370ada0d2c0c280390bc904ae322834b0c9204ac0c2835682571914324844106960264309864907260a4c11b833507da17941ce8163069d03b60c3812a806f0d4401b40e187261b8201bc0e1006e1792070c34b0132184c1758293024a0c6c0cc82fd072606142e240998c8a0d2c070863b01da17940c280990c8e0d441738125042e0d940cc829904360d621b2c2cd06b310dc32443518c8e111c3224099813216cc32284070c7e167c2b681b301360d6428940ed81da0afe01c856c81db038431d86450482004c22a82e701da136a04cc0990bca038431d82410026191415f864906661e1c26d42bf81320d4211bc4430c890266070863b0696026411b86488133178c04c81810c19038631f859f057e08dc32480370bca07b40d2812f0c8e0ecc0704037806e19121abc4430bc908de1ab8644844f08dc113834e857f191415f864906af10dc32342bf8c8a0afc10485130d7a0d5a115c22b06bd0d5e31f83570b3d0afe2d98645069606c40d985e5057e15b21acc6bd06af191c1d9835c86970d2c32243518f761792028c211042601440a5434d83ce0d3a1a5c34b069a0d3c1a8835383e2086c0a5812704310d46321843f0c910d3e10882130226052a1a6c64308a617921a5c4510c850d260f8814a85770b3415d413f85861a8c09f43478226049c029424f8526093a19ac39306690d0e1668430865b05fc1f6428986020a22125c29300960b9406a80e304960c6c13a823081c7049c089832c81bb031403780dc807b00f40714341807a0ea219fc03d0d11010e01e8042867700f41ab4339807a1a9212cc03d04b10a0e01e84b8850300f422f427f807a11d212bc03d0975095601e847084a706cc0774227824e07a2023c561001a1652020c185042100f61a0803c807f044c029403d8c62011c203827f050218941418629058e1d5c12b803d0082094c12a803f044e1352141c63105060b3419c4283808e095c01e804104a6095401f86250c62101c19d82830c210cee3188635067e0b9431882b50676086c19c42278916089c2a6433b868610c431c409185ca00bc09280bd042e02440a5423d847a07a42b242b5852a049c0cc427d8a22081a09fc2cd0639011e09f80470c5904fe19d8630808f18ac13e86110c6218d402384470525011e318862b04fa184402582b50c7204fc0a08046868b0bc4219424b81aa0b94125427d8c6218d4312827f04fa0b641c48229048e12d434786bd0e06) (q (ReplayFast.packedGroup 6 0x1ba071c355037902b608c809a813f027c0e040ab823e026a04ec3930155011e023812e813716342c585830b1a162c21b858d0b16163c22380e280df0a041a0406b84520ecc3c1404781d6049c0ab403383aa00ca022c57b001a191a013c045029d009620581b30049007631f80f70bd5002633b80090cea1124223873f069a17ba005c5fd0849002633a8027008e15dc0d980090b12190c035801d0016102c2ea866500de187433b841b086e19e401c80330c9e035417282ba80df00242c480770cea0b7404d82290a261a3c15783170ced011e035801d008e175433b841b0cee04943218079007219d430e82d900121624332838b04f501ae0358674803b01bc2ea400b801619d400e806b888e19da00ec675003a190c00485890cee0c5c2ea841b039a011c013818b0cea02b41a1864f018a15dc092806b0de6052c04e82f104be1a1c0b140c580ee094a056c0390c8600242c48675043602b432781290c3a0b6413d8664815b00242c483170cea102c14e8665020a0d5405640278cea011c2dd800b0cee111c0f68773004e10c2037c0090b12072401c404780de17ba005c1590ce9002633a8159008e00242bb8643001a002c2f740478cea19dc02385ef088e047a023c0090aee0034321400980de17bc08b8009008e171a037c677089219d2034c193018a01bc151806909b20ada0afc32304e20a6a0adc0130b61056639f8676827b1eec2b341378f020aca071c353069d0296149804b01c50136052804c82630944172801882530b9416682b48247101c34640678526019a076c31901d904560ef842881ef00342b940ef8ade003431d40ed8f961732033c17d0331009e17881148017084c1a48218800308d41678355080e0e24013800101de048c29f806709ca13bc00581b109e2124c07b848506ce114c24781670886082c27e815902be0e5c1e14027846a0b3c1aa84070712048c1af806709ca13bc27681b1036a13c424984b701da009c242836708a604a423581310886082c0ad84ad0e4d048e1678407041a019a090c3a7076a0a0a077c389045503b607b802708de1242064c29f06120aa204cc22905b205ec1574095821a026202ec0050b7900e604a85950b3e16ac06485a900720b742b0812500ba01e42cd40c98b520b5401c408f882a05ac289406786fa11e4363405d8b520b6401cc5a901de080c01c85a9086e11142d685a70d62019c03b805d0ac1019e121857e80bb04842d640398b52111c2d4803901d9011e0a5814900b900e601c808f0b5900e62d480670b22102c01c85a1053a011c06480ff068e04940e98561064206cc3e440c98f1e011e07785a8807316a40778337059a019c2c885a9030a00e40e98347008e06cc10b856104360b9c06440478b3606142d480670b22102c02384150dfa0dec00d832f04e6147a023c59b008e16a403385910816144c34782050b49011e3b68047011f10dc2d440478b52111c2d485ad0b4e011c047856081df11242ca408f88921654092823e808f0e8c2d480670b22102c00681b3011e011c0c7868f0a26081c21b8447088a0dec2d685a70246166c1498136808f16a421b85ad008e1db42d34047827a165c12b80a1008e0e8c1eb818504b203bc02c818881df16a40338591081606cc0508047030a098c20a85130d7a03bc1c986c90b3503be1aa85a900ce164420581b3082a144c35e851d08d2144427884d10142011c0c284b107d20fbc1e083670d92019c2c885a90366166c10e829302f203ba09ec3b10b4904de35883ee82470dec2d380670b2216a40d9840b05561ac40c4408f874a1692033c08f00ce04da076c4450b4d019e2d480ed00ce16b40f685ab0896169c0c28122826f03b42d4812f0b4e11142d5412f8426084408981808247111c3b980d2811f03b40f685ad0b5210dc2d5404d80c6013404741158296034a087c12f0e96018a07bc36706d6059c09b40ed8b2a02562d484490b55019e22085a880831e242658691047100ae03380870549004600881b905ea0be40564011894e128c23d852305e61092002c011005604e402083470009010633d8041087619f2020c01103da010433a801103da19ec04a802b0272112c069c347042d029607681e8805700ac322403385920ecc3be402b805615e400884e30e0e19441648667006617740d0867d034a06a40f4807d04d2187c39181e10ce90256008814b0282025427140118be200ac0088578806700ac0198579002217c2047c1eb03d2052c390403380660f5c0df81ed033d00ce33a806309c61c1c04785f1087a19f401980a50475023e02c8287047604f2015c02b0cea023c031805901ed023e015867501a6187c1c980f70272004c1588019022a17c421e867d011e05fc029829703ca1da41f740d38056034c00982b10cce090432282ed0eb5034e33a80130562006433381ad022a17c421e867d0126187c0698637035201f406482c304d2191207bc1150be210f433e84cd0c6d024e1c9809281a704bc3338013090a13cc35e82390c8900ae08a85f1087a19f431b802b09c6022c05b845702450326091802b017d024e01782eb049d01b606380c30671004e087809301ee0ba40368013038901b608780d301921c1c09c806c8193138c064810f0f76024c1608333004503de0b9810e81a71c0408740c9821e024c05981c50352) (ReplayFast.packedGroup 6 0x3cc00d814f0bbd019609c8064822317c4204840b02b5018e03181f4820b02b403c4103853a0b1407540fb83ca064c0b681c281d70ecc114879107ee1d02033c19b0039013e027806681af05d40df8052819707040f640c7834215941a3401180220c72033c1c500cd020e0418668817b061404240b7822e084c10c81b50301027e00d83ed05320112041c667088e020c2f5834f0cce020c2f5808f03f601aa047c1270e9d020e04186668117064c0d34065835a0692022c06b0089012e204840b002616fa011c01b0045001e00383ba808b006c0e640438342085a00bc007002e0bac07b8044802f010c12f8267063e0a4c00b80070726022c00c80f70be601143dd80ad02c60662021c293002e19ec1be8407000e0c14063804300961054288851309e21a3c03283c1024608cc04783930115023e17582e50af60414329408b84ea1bc2032c00705261efa025c2930cf60b74163857b0ca6058c033819f07d605a40e54043800e1eec07b85f2802f19ec00383050c8e005c00d84050f7617cc01580f70c41005e323867b000e0c1400b840500961884015c38905b208a404740178c8e19ec0038305009618841c482d9045200ac00e8652800f004400380650f7617ca008c011086e001e01d8007052607c40e28022800f00ec003863f0c32010c00882d9002e00743258409082a1444268808b050a0c840114043802213ac04540078022001c275801b0115001e01c8011002e027c003803b003a185420484150a260c141d1804302060194350400784f2184c00882c7017a185400e83db073a0f7c1ee819f000d027e008809f05b200da04fc011002e0e8c182809f082a144c05b8229006d02de35e81f8813f0fc41f9803704521d02021c6210cd2191c1c482d9045204fc289841507e20fcc3a0402b88120a743578414803b058c011401184f20074287839d073e035c032801103ca008c17f82bd02c6191405b809f017100462eb80eb05260e8c182867b003a199c2d480650be2074420d84250a5a12ac291869301ae09e4287839d0aaa005c0028393011607c42de83ed06aa013c0e28411031607640b381770196019c008819d026a083c2bc80b70056010a075c3a3060a19ec00e86670b5201942f881d10836109429484e901ae09e4287839d0c3e0d7404540d780ca030a00ec267003902f605e862f0af102f62fc82d90ad5019613c8185010a019418f400782fa0b0c16c819905fa171400340b78af200342f8403b873a007200bc279002e0e741de4017803a005c13c8267007602340c2831f010b02ac10c403b84f2099c01d831f015900ee01d8197029a0af40428022815f022422483e10bd602bc2ef40898e2a17ca035c1b5035e014a01dc197002e035c01d8089051a0bec18182210e7600dc05b867b00d6194205bc03701d606c424a408981120fb40bf80bd057a02140e580f9029202da05ec19901f6052405e40d7872602d4046808900f102d61c982930d4d02360bc85670ac606c42bc408982220c1c196403b803a016400b808b016a0f94183829906060a4c10c8179027a088405c8089011a014c11d813b007502d602c83ed030a021604280c28117016401181cd05f603f4196401d84f20ef200bc227002e001413c83a3006e0ef400e816f073a1a2c27284d1010a008c19082fb02c6071404581f10e8a06a403e82b901ad022e0a2814107d9005e13c8017077a01d4110831f011602b405c4017800a004c15880b304f20c1416182bd05d600dc11d829d037a02d401b8017077a04641ce8022810b1eec04241fd8342074a0c4c67b0ca215e420b818883f710dc33440e781a2039c391805283f30e8c1b141f7888a17c20fac01b04d501c62f88445086e17bc00d804b809601c20f2c1930399035606a8765046603543cf85e6826304c419381eb0a4d04c608e81e7064d00b61c9829300a605fc0f2802d02d604c20f2c17f072605ac0f241f182fe14ea0f7c17f0b8907b60cf81cc81c30f0400d835501c103960cf80528137039404d410d821a026a08ec11d013507ae165809a83cf0c6404d410b8216026a08dc11b0135045e08b809a819b033404d41e1884e0802011c42d0045074e2188022839b10bc01141cb8866008a0e2c2f1004507060fb8022837f07e401141b583e2008a0d7c1ef004506b60fd8022835707f401140c18182008a0d1c1e7004506860f68022833f0f34011419b878e008a00dc01b0045064e0fa802280db0724036406f839601ba008c419002102060ea827a804b0b440124069810201a2070c40f01c1051e02c814683130b243be40df861e037a0b3c18b02cd019e1758066809b07b40264187858a092204ec187013905c6175817082f7061c18a4179835e16c40d985f081d717cc2f385f10bd6177c14e84eb058e08a411a80eb048e12d4211875c80d7199c30f8235058a01ac01c4095812a026a0b9c2e3004505ae148876e81bf01dc08380de82cf07640cd4163859a008a0acc229058a1412063c0c70135011602285f282af199c328861f046a03aa0a7c29307d904a60a98155067d047e0d9846082331eec2f5410580ee17fa07bc185066903be03b821e80db06dc307815100d903b61be84070a0103ae1aa837f045214c206bc0ef0bcd031e06b80ec818710f42f8406f8836129c29481b7037210940a880c70186))) (q (ReplayFast.packedGroup 6 0x16fc00680270bb100760c28447034206940d38065042e03c40298061003a05ec1d1802a803b0074310402b880e0df40f883c10d161a54087400d803200a4223860b0c8e06cc20382e106fa1054288869303ba146c27085130d1e1474234800d01d900a6223857a800700040018022803300640c1814b00d6042c1094003800a000c2eb802783460142001c67b000200140c28019000e15e402e808306aa19140ea8311020e0ecc20d84250a5a122406e852b09c214a40f985230aaa181c16b80770016063c3cb80df0616040430f822f0062009c094800307820e6c0ed8338804f06141c9809d07da01ac1468705039500661088219023601aa006c107061e1e2405180770d6603bc058822f02420032003c0190002001c009c4510011001e00280b30106001c00080b701d2009c22385590c1616fc2ec8013006d009e22386208033020c0008005000e0064011c0230011006605b80e90c3e19ec0ea83110bae0ecc20d87a10849004e0c581c905be101c1be8355061e08a400c8013076a0e9c04c807300f60cfc0948239026604b427740078002001c0048451000e00240118000800f001401780b3030a0e4c00382108047112c33d401d808200da00cc29f01921084201401384520c3c1aa859d0e82139427784ed09d20fe414f82a10946124c23282d300f600640948012803300d4147826c8027057406d81ba801b11b426e8029064a015c19e40078dbe009a002c001000a11540028001088e17ca002c0010dae17c2000c001000a031c021814b038a07f2002c083000200342df801300720074002857b000e194c0b181d2800f19ec0d9840b05a2021c00381cb00320d1c060819f00120eb407640198cf6102c0d98087000e072c1e082d1042e05dc0c28009070a0eb420a8519097a0f641468327060a031432340078cf60b4419081c50296001c20a851109a21b9c3234005803a19ec092821702ee06140a58009038a0064329807903960f041d683850ab218841678647053a001411484ff07b20a341938305070d007e2bd864700ee020c2e98620800f0e140038008801b004c000800d025e0022006c44500020034009801f0395002e03b831705b608a4005401f84260844089805e803b02ac1094019824a085c0c286f305ce00fc048815e80070ecc0c5841b00ee0c5c037842503e6148c296852b094601fc24481b7037204040a9815502a20954036827f01b208b400182af014e118a006c0830002003400981630072006420d8651003a00cc322401d800207140a580ab0429006602885d680270004047806a801b00040e2857902960632003c37b06fa027a002c2c504520a7434786bd08fe03243dc812a8003001c0008037001a15ec224800d0af1000601c80370002058c173873b000a004c27a4005806e00e400082e702c61cec27140018106001c00280190ca60074000862105d600bc05d84f480030904114823b000206f4366401d8096022400e862105d600bc03c816502fa114c0048293033e07c200ec653048208a411d8001003a00240708059003d007616383890a42105200cc005002711240034005800a19ec003808303a2007400485bd00260c5c01180190c3d008e3288241020600b411d837b06fe07140b9801b038e05fc3d540138ca20a7404183b3015a01e430f823b058a00ac009802d060a0c9c1468157004500b6081837f0045004e2098321038a0c4c15e817f0026175c0c5841b005a0d5411a8136805b006c02c83ec805702fc05c807d030e006c0a1826a803b113400340138136033427140118526004419a4007800e00740098595010600dc2f985670be20b7422285ef005a058c015817f01e6016c03185de805b159c2f380330836170c07d80f50115001e00e804f0bde001c0b1806700ca02540158053053204c2015c1ab0e85001e0098037009e17bc04185950be60ecc00e85e700560e4c149800700e205fc0f883350336067c00d802d077901c608681c5019d018e172809709bd013e0fb85f2803b020c2ca80130ace02342f885b1081600dc00e85df05ba17cc1d9804f00ee073c22284d30a2617bc103839305260df403880d5003601d40e38147049a09dc293404f810616540098567011a17c42d8840b006e00742ef85f3009e179c0fb85ef07260a4c0318007019e043408e80e503e1001e0f381eb000e149c0cd83e680c717c42058321038a11640bf84d101e609f2027c5f102c60b9422285ef07260a4c0cc831d021a079c0f7401d8be204242f940138be6020c2ca83b3006e00740098105005717c4163829d0562020c2ef823b071207dc11485ef01c60d6c272832b00c500762f8802b003a11142f780198526024c00c804f01ce07c200ec16302e203e40b1801d01ae074a015c0370b2a17c404185df07120b64015805b862e075404083f901d500ae01b85df03ee17bc01585b1010616541d9805b0bce08ec05780590036007a057c187032a098202dc02b0be202b401b85df03ee17bc16c8083071216540b182e7048a0c8c065830500b602ba082c2eb005e02ec26f402b806e00ac2f940f982c600740e98175066207fc07c8208805704442ca85f10106041418b802b0bbe1114175802f0bde0e4c149804f046e07c40bf816b03360ef419a4105822e04142ef411781060ecc08883f50be103ce2f8837b06fa) (q (ReplayFast.packedGroup 4 0x14001843f00010016001867b08720002001c009000a000421b86450006187c0068001000a105c04183b3001e07540054003800a000421b864500060a4c003800d01420004002841701060ecc00781d5062e0624212824b05ca00fc291840d030214bc02e8011016a0c8402383c1022a175a007c003017a001a006c005000210dc00385790006065a003c001018610dc002c0090c8e000c00087bb0be6061404280050cf6001c006800f044e16fa007c0830c4208a41c4807705ba047a006c047030a0a4c05280b501ee0a1c10b803b01a20c9c07e81e0800f000c00087bb0be60614042800500ee19ec16e80470bb210743058559080a020c1aa837d000e16fc0068621001e004c11e81e90ca6034c11a8159055a058403481910029004e041822900aa012406981d70026000404184e509da128c232803d08021e32009c6c7010500360c2808500ee0b7407b8393009a0e8c06982170d861b0407f807d004202a4241868a800f020c1be8001083a028420281b30316077c10380250a22194c297801f052602d400b82e50782078c18e40058002000c3dd85f3032e15ea001c001088219ec21d800180720014000800300250016000802300070014001801b00b206141f6804500c20862001c0010006020c0028007002600640148447003a) (ReplayFast.packedGroup 0 0x72)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 5 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h64 h82 h84 h90 h92 h122
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u94 := (R u122 (R u90 (R u82 Z1332 82) 90) 122)
  have u74 := (R u122 (R u90 (R u82 Z1334 82) 90) 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1605,(R u57 Z2928 57),(R Z4092 u114 114)⟩,⟨Z497,(R u37 (R u7 Z1973 7) 37),Z3433,Z497⟩,⟨Z759,(R u101 Z2317 101),Z3829,Z759⟩,⟨Z1217,Z2652,Z3964,Z1217⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1678 1) 37),(R u57 Z3124 57),(R Z4112 u126 126)⟩,⟨Z546,(R u57 Z2074 57),Z3579,Z546⟩,⟨Z801,Z2382,Z3868,Z801⟩,⟨Z1384,(R u101 Z2742 101),(R Z4009 u86 86),Z1384⟩⟩,⟨⟨(R u7 Z316 7),Z1818,(R u64 Z3270 64),(R Z4135 u106 106)⟩,⟨Z599,(R (R Z2222 u105 105) u123 123),Z3674,Z599⟩,⟨(R u84 (R u82 Z997 82) 84),Z2463,Z3916,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z2806,Z4049,(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1896 101),Z3331,Z4152⟩,⟨(R (R Z699 u74 74) u94 94),Z2242,Z3762,(R (R Z699 u74 74) u94 94)⟩,⟨Z1129,(R (R Z2566 u18 18) u58 58),(R Z3941 u86 86),Z1129⟩,⟨Z1580,Z2892,Z4068,Z1580⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R u64 Z1616 64),(R u57 Z3002 57),(R Z4098 u124 124)⟩,⟨Z520,(R u101 (R u71 Z1999 71) 101),Z3458,Z520⟩,⟨Z775,Z2336,Z3837,Z775⟩,⟨Z1228,Z2661,Z3976,Z1228⟩⟩,⟨⟨(R Z164 u20 20),Z1726,Z3237,Z4116⟩,⟨Z568,(R Z2138 u58 58),Z3616,Z568⟩,⟨(R u1 Z823 1),Z2414,Z3876,(R u1 Z823 1)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z2762,(R (R Z4014 u86 86) u124 124),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),Z1842,(R u64 Z3277 64),(R Z4139 u106 106)⟩,⟨Z626,Z2227,Z3710,Z626⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2476,Z3924,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1508,Z2837,Z4055,Z1508⟩⟩,⟨⟨Z410,(R u101 (R Z1904 u69 69) 101),Z3339,(R (R Z4156 u114 114) u126 126)⟩,⟨(R (R Z703 u74 74) u94 94),Z2258,Z3778,(R (R Z703 u74 74) u94 94)⟩,⟨(R u71 Z1163 71),Z2616,Z3947,(R u71 Z1163 71)⟩,⟨Z1584,(R Z2907 u128 128),Z4072,Z1584⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u57 Z3014 57),Z4103⟩,⟨Z526,Z2051,Z3505,Z526⟩,⟨Z791,Z2345,Z3858,Z791⟩,⟨(R u57 Z1253 57),(R u84 Z2683 84),(R Z4000 u86 86),(R u57 Z1253 57)⟩⟩,⟨⟨Z261,(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4126 u124 124)⟩,⟨Z572,Z2170,Z3645,Z572⟩,⟨Z930,Z2424,Z3881,Z930⟩,⟨Z1401,Z2770,Z4035,Z1401⟩⟩,⟨⟨(R u71 Z331 71),Z1870,(R u64 Z3281 64),(R Z4144 u124 124)⟩,⟨(R Z647 u69 69),Z2233,Z3716,(R Z647 u69 69)⟩,⟨Z1025,(R Z2486 u128 128),Z3930,Z1025⟩,⟨Z1515,Z2850,(R Z4059 u114 114),Z1515⟩⟩,⟨⟨Z444,(R u101 Z1933 101),Z3375,(R Z4160 u126 126)⟩,⟨(R u71 Z736 71),(R u37 Z2278 37),Z3784,(R u71 Z736 71)⟩,⟨(R u71 Z1171 71),(R (R Z2641 u113 113) u123 123),Z3953,(R u71 Z1171 71)⟩,⟨Z1589,(R u57 Z2920 57),(R Z4076 u124 124),Z1589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u57 Z3111 57),(R Z4108 u114 114)⟩,⟨Z538,Z2057,Z3572,Z538⟩,⟨Z797,Z2359,Z3862,Z797⟩,⟨Z1362,(R u37 Z2719 37),(R Z4004 u86 86),Z1362⟩⟩,⟨⟨Z288,Z1799,(R u64 Z3266 64),Z4130⟩,⟨(R (R Z595 u74 74) u92 92),Z2195,Z3663,(R (R Z595 u74 74) u92 92)⟩,⟨(R u84 Z948 84),Z2435,Z3906,(R u84 Z948 84)⟩,⟨Z1470,Z2776,Z4045,Z1470⟩⟩,⟨⟨(R u71 Z362 71),(R u37 (R Z1888 u5 5) 37),Z3319,Z4148⟩,⟨Z654,Z2237,Z3724,Z654⟩,⟨(R Z1097 u18 18),(R u57 Z2497 57),(R Z3935 u126 126),(R Z1097 u18 18)⟩,⟨Z1554,Z2882,(R Z4063 u126 126),Z1554⟩⟩,⟨⟨Z455,(R u101 Z1939 101),Z3390,Z4164⟩,⟨(R u71 Z748 71),(R u37 Z2294 37),Z3816,(R u71 Z748 71)⟩,⟨Z1184,(R (R Z2646 u113 113) u123 123),(R Z3957 u124 124),Z1184⟩,⟨Z1595,(R u57 Z2924 57),(R Z4086 u106 106),Z1595⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1606,(R (R u57 Z2929 57) u58 58),Z4094⟩,⟨Z499,(R u37 (R u7 Z1974 7) 37),Z3436,Z499⟩,⟨Z764,(R (R Z2325 u105 105) u125 125),Z3830,Z764⟩,⟨(R u84 Z1225 84),Z2655,Z3965,(R u84 Z1225 84)⟩⟩,⟨⟨Z156,(R u101 (R u65 Z1692 65) 101),(R u64 Z3172 64),Z4113⟩,⟨Z547,(R u57 Z2080 57),Z3589,Z547⟩,⟨Z802,Z2406,Z3873,Z802⟩,⟨(R (R Z1388 u89 89) u92 92),Z2753,(R Z4010 u86 86),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1828,(R u64 Z3271 64),(R Z4136 u106 106)⟩,⟨Z602,Z2223,Z3701,Z602⟩,⟨(R u84 (R u82 Z999 82) 84),Z2465,Z3920,(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1499 u89 89) u125 125),Z2830,Z4050,(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1898 101),Z3336,(R Z4153 u114 114)⟩,⟨(R Z700 u74 74),Z2243,Z3763,(R Z700 u74 74)⟩,⟨(R u7 Z1135 7),(R (R Z2567 u18 18) u58 58),Z3943,(R u7 Z1135 7)⟩,⟨Z1581,Z2895,Z4069,Z1581⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z1619 64),(R u57 Z3003 57),(R Z4099 u126 126)⟩,⟨Z522,(R u101 (R u71 Z2000 71) 101),Z3486,Z522⟩,⟨Z787,Z2340,Z3840,Z787⟩,⟨(R u57 Z1248 57),Z2664,(R Z3977 u124 124),(R u57 Z1248 57)⟩⟩,⟨⟨(R u84 Z184 84),Z1728,Z3257,(R Z4120 u114 114)⟩,⟨Z569,(R Z2140 u58 58),Z3619,Z569⟩,⟨(R u1 Z830 1),Z2415,Z3878,(R u1 Z830 1)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2764,(R (R Z4015 u86 86) u126 126),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z327 71),Z1865,(R u64 Z3278 64),(R Z4141 u114 114)⟩,⟨Z628,Z2229,Z3712,Z628⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z2482 u128 128),Z3926,(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1509,Z2839,(R Z4056 u106 106),Z1509⟩⟩,⟨⟨(R u65 Z424 65),(R u37 Z1910 37),Z3351,(R Z4157 u114 114)⟩,⟨(R (R Z704 u74 74) u94 94),Z2267,Z3780,(R (R Z704 u74 74) u94 94)⟩,⟨(R u71 Z1165 71),Z2618,Z3948,(R u71 Z1165 71)⟩,⟨Z1585,(R Z2909 u128 128),(R Z4073 u114 114),Z1585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1655 u92 92) u94 94) u128 128),(R u57 Z3015 57),(R Z4105 u106 106)⟩,⟨Z529,Z2054,Z3534,Z529⟩,⟨Z794,Z2346,Z3859,Z794⟩,⟨(R u57 Z1254 57),(R u84 Z2692 84),(R Z4001 u86 86),(R u57 Z1254 57)⟩⟩,⟨⟨Z264,Z1765,(R (R Z3262 u123 123) u128 128),(R Z4127 u124 124)⟩,⟨Z577,Z2191,Z3652,Z577⟩,⟨Z932,Z2427,Z3896,Z932⟩,⟨Z1404,Z2771,(R Z4041 u106 106),Z1404⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 Z1873 37),(R u64 Z3282 64),(R Z4145 u126 126)⟩,⟨(R Z649 u69 69),Z2234,Z3718,(R Z649 u69 69)⟩,⟨Z1028,(R Z2487 u128 128),Z3932,Z1028⟩,⟨Z1516,Z2855,Z4060,Z1516⟩⟩,⟨⟨Z447,(R u101 Z1934 101),Z3382,Z4161⟩,⟨(R u71 Z739 71),(R u37 Z2281 37),Z3786,(R u71 Z739 71)⟩,⟨(R u71 Z1172 71),(R (R Z2642 u113 113) u123 123),(R Z3954 u114 114),(R u71 Z1172 71)⟩,⟨Z1591,(R u57 Z2921 57),(R Z4077 u126 126),Z1591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u1 Z1666 1) 37),(R u57 Z3112 57),Z4109⟩,⟨Z540,Z2060,Z3574,Z540⟩,⟨Z798,Z2370,Z3863,Z798⟩,⟨Z1363,Z2722,(R Z4005 u86 86),Z1363⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z1813,(R u64 Z3267 64),(R Z4132 u106 106)⟩,⟨(R (R Z596 u74 74) u92 92),(R (R Z2217 u105 105) u123 123),Z3665,(R (R Z596 u74 74) u92 92)⟩,⟨(R u84 Z950 84),Z2439,Z3908,(R u84 Z950 84)⟩,⟨Z1472,(R (R (R Z2801 u86 86) u114 114) u126 126),Z4046,Z1472⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1889 101),Z3321,Z4149⟩,⟨Z657,Z2238,Z3733,Z657⟩,⟨(R Z1098 u18 18),(R Z2562 u58 58),(R Z3936 u126 126),(R Z1098 u18 18)⟩,⟨Z1564,Z2886,Z4064,Z1564⟩⟩,⟨⟨Z458,(R u101 Z1941 101),Z3401,(R (R Z4165 u124 124) u126 126)⟩,⟨(R u71 Z749 71),Z2299,Z3818,(R u71 Z749 71)⟩,⟨(R Z1205 u20 20),Z2647,(R Z3958 u126 126),(R Z1205 u20 20)⟩,⟨Z1597,(R u57 Z2925 57),Z4088,Z1597⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z1610 64),(R u57 Z3000 57),Z4096⟩,⟨Z500,(R u101 (R u71 Z1988 71) 101),Z3439,Z500⟩,⟨Z770,Z2329,Z3833,Z770⟩,⟨(R u84 Z1226 84),Z2658,Z3967,(R u84 Z1226 84)⟩⟩,⟨⟨Z159,(R u101 (R u65 Z1698 65) 101),(R Z3183 u58 58),(R Z4114 u106 106)⟩,⟨Z560,Z2086,Z3591,Z560⟩,⟨Z803,Z2408,Z3874,Z803⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z2758,(R (R Z4011 u86 86) u114 114),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z319 71),Z1834,(R u64 Z3275 64),(R (R Z4137 u106 106) u124 124)⟩,⟨Z605,Z2225,Z3707,Z605⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2466,(R Z3922 u106 106),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1502,Z2833,Z4052,Z1502⟩⟩,⟨⟨Z386,(R u101 Z1899 101),Z3337,(R Z4154 u114 114)⟩,⟨(R (R Z701 u74 74) u94 94),Z2254,Z3775,(R (R Z701 u74 74) u94 94)⟩,⟨(R u7 Z1139 7),Z2594,Z3944,(R u7 Z1139 7)⟩,⟨Z1582,Z2901,(R Z4070 u106 106),Z1582⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z1624 64),(R u57 Z3010 57),(R Z4100 u126 126)⟩,⟨Z523,Z2011,Z3500,Z523⟩,⟨Z788,Z2341,Z3841,Z788⟩,⟨(R u57 Z1250 57),Z2679,(R Z3978 u126 126),(R u57 Z1250 57)⟩⟩,⟨⟨(R u84 Z186 84),Z1729,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4124⟩,⟨Z570,(R Z2141 u58 58),Z3620,Z570⟩,⟨(R Z833 u18 18),Z2418,Z3879,(R Z833 u18 18)⟩,⟨(R (R Z1393 u89 89) u123 123),Z2766,(R Z4016 u86 86),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z328 71),Z1867,(R u64 Z3279 64),Z4142⟩,⟨Z631,Z2230,Z3713,Z631⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z2484 u128 128),(R Z3927 u114 114),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1510,Z2841,Z4057,Z1510⟩⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1931,Z3352,Z4158⟩,⟨(R u7 Z720 7),(R (R Z2270 u106 106) u124 124),Z3782,(R u7 Z720 7)⟩,⟨(R u71 Z1167 71),Z2620,(R Z3951 u106 106),(R u71 Z1167 71)⟩,⟨Z1586,(R Z2910 u128 128),Z4074,Z1586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1656 u94 94) u128 128),(R Z3076 u58 58),Z4106⟩,⟨Z531,Z2055,Z3545,Z531⟩,⟨Z795,Z2347,Z3860,Z795⟩,⟨Z1349,Z2700,(R Z4002 u86 86),Z1349⟩⟩,⟨⟨Z267,Z1773,(R (R Z3263 u123 123) u125 125),(R Z4128 u126 126)⟩,⟨Z579,Z2193,Z3653,Z579⟩,⟨Z935,Z2430,Z3898,Z935⟩,⟨Z1413,Z2772,Z4042,Z1413⟩⟩,⟨⟨Z334,(R u37 Z1879 37),(R u64 Z3283 64),Z4146⟩,⟨(R Z651 u69 69),Z2235,Z3721,(R Z651 u69 69)⟩,⟨Z1032,(R u57 Z2490 57),(R Z3933 u124 124),Z1032⟩,⟨Z1520,Z2858,Z4061,Z1520⟩⟩,⟨⟨Z451,(R u101 Z1936 101),Z3384,(R Z4162 u124 124)⟩,⟨(R u71 Z742 71),(R u37 Z2285 37),Z3789,(R u71 Z742 71)⟩,⟨(R u71 Z1175 71),(R Z2643 u113 113),Z3955,(R u71 Z1175 71)⟩,⟨Z1592,(R u57 Z2922 57),Z4078,Z1592⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 (R u1 Z1672 1) 37),(R u57 Z3118 57),Z4110⟩,⟨Z541,(R u57 Z2067 57),Z3575,Z541⟩,⟨Z799,(R (R Z2376 u106 106) u126 126),Z3864,Z799⟩,⟨Z1364,(R u101 Z2729 101),(R Z4007 u86 86),Z1364⟩⟩,⟨⟨(R u7 Z306 7),Z1814,(R u64 Z3268 64),(R Z4133 u106 106)⟩,⟨(R Z597 u92 92),(R (R Z2219 u105 105) u123 123),Z3668,(R Z597 u92 92)⟩,⟨(R u84 Z952 84),Z2457,Z3910,(R u84 Z952 84)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z2804 u86 86) u114 114) u126 126),(R Z4047 u124 124),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1891 101),Z3322,(R Z4150 u124 124)⟩,⟨Z675,Z2239,Z3752,Z675⟩,⟨(R Z1101 u18 18),(R (R Z2563 u18 18) u58 58),Z3937,(R Z1101 u18 18)⟩,⟨Z1565,Z2888,Z4066,Z1565⟩⟩,⟨⟨Z493,(R u37 (R u7 Z1962 7) 37),Z3410,(R Z4166 u124 124)⟩,⟨(R u71 Z751 71),(R u101 Z2304 101),Z3821,(R u71 Z751 71)⟩,⟨(R u84 Z1213 84),Z2649,Z3959,(R u84 Z1213 84)⟩,⟨Z1598,(R u57 Z2926 57),Z4090,Z1598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z1613 64),(R u57 Z3001 57),(R Z4097 u124 124)⟩,⟨Z503,(R u101 (R u71 Z1997 71) 101),Z3454,Z503⟩,⟨Z771,Z2335,Z3835,Z771⟩,⟨(R u84 Z1227 84),Z2659,Z3975,(R u84 Z1227 84)⟩⟩,⟨⟨(R Z162 u20 20),Z1712,Z3211,(R Z4115 u106 106)⟩,⟨Z564,Z2126,Z3593,Z564⟩,⟨Z804,Z2411,Z3875,Z804⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2760,(R Z4013 u86 86),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),Z1839,(R u64 Z3276 64),(R (R Z4138 u106 106) u126 126)⟩,⟨Z609,Z2226,Z3708,Z609⟩,⟨(R u84 Z1002 84),Z2472,Z3923,(R u84 Z1002 84)⟩,⟨Z1504,Z2834,Z4053,Z1504⟩⟩,⟨⟨(R u1 Z402 1),(R u101 Z1901 101),Z3338,(R (R Z4155 u114 114) u124 124)⟩,⟨(R Z702 u94 94),Z2256,Z3776,(R Z702 u94 94)⟩,⟨(R u7 Z1148 7),Z2615,Z3945,(R u7 Z1148 7)⟩,⟨Z1583,(R Z2906 u128 128),Z4071,Z1583⟩⟩⟩,⟨⟨⟨(R Z61 u18 18),Z1627,(R u57 Z3013 57),Z4102⟩,⟨Z525,Z2022,Z3501,Z525⟩,⟨Z790,Z2342,Z3854,Z790⟩,⟨(R u57 Z1251 57),(R u84 Z2680 84),Z3979,(R u57 Z1251 57)⟩⟩,⟨⟨(R u84 Z187 84),Z1732,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4125⟩,⟨Z571,(R Z2143 u58 58),Z3644,Z571⟩,⟨Z917,Z2420,Z3880,Z917⟩,⟨Z1400,Z2768,Z4034,Z1400⟩⟩,⟨⟨(R u71 Z330 71),Z1869,(R u64 Z3280 64),Z4143⟩,⟨Z635,Z2231,Z3715,Z635⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2485 u128 128),(R Z3928 u114 114),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1514,Z2843,Z4058,Z1514⟩⟩,⟨⟨Z441,(R u101 Z1932 101),Z3357,(R Z4159 u124 124)⟩,⟨(R u71 Z733 71),(R (R Z2273 u106 106) u124 124),Z3783,(R u71 Z733 71)⟩,⟨(R u71 Z1169 71),Z2639,Z3952,(R u71 Z1169 71)⟩,⟨Z1588,(R Z2911 u128 128),Z4075,Z1588⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1657 u92 92) u128 128),(R u57 Z3106 57),Z4107⟩,⟨Z535,Z2056,Z3546,Z535⟩,⟨Z796,Z2348,Z3861,Z796⟩,⟨Z1355,(R u37 Z2710 37),(R Z4003 u86 86),Z1355⟩⟩,⟨⟨(R Z270 u5 5),Z1787,(R u64 Z3265 64),(R Z4129 u126 126)⟩,⟨(R (R Z593 u74 74) u92 92),Z2194,Z3658,(R (R Z593 u74 74) u92 92)⟩,⟨(R Z938 u20 20),Z2432,(R Z3902 u86 86),(R Z938 u20 20)⟩,⟨Z1469,Z2773,Z4043,Z1469⟩⟩,⟨⟨(R u7 Z341 7),(R u37 Z1880 37),(R u64 Z3284 64),(R Z4147 u114 114)⟩,⟨Z652,Z2236,Z3722,Z652⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u57 Z2493 57),(R Z3934 u124 124),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨Z1553,Z2859,(R Z4062 u124 124),Z1553⟩⟩,⟨⟨Z453,(R u101 Z1937 101),Z3385,(R Z4163 u126 126)⟩,⟨(R u71 Z745 71),(R u37 Z2291 37),Z3801,(R u71 Z745 71)⟩,⟨Z1182,(R (R Z2644 u113 113) u123 123),Z3956,Z1182⟩,⟨Z1594,(R u57 Z2923 57),Z4080,Z1594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u1 Z1677 1) 37),(R u57 Z3123 57),(R Z4111 u124 124)⟩,⟨Z545,(R u57 Z2070 57),Z3578,Z545⟩,⟨Z800,(R (R Z2380 u106 106) u126 126),Z3866,Z800⟩,⟨Z1366,(R u101 Z2736 101),(R (R Z4008 u86 86) u106 106),Z1366⟩⟩,⟨⟨(R u7 Z315 7),Z1817,(R u64 Z3269 64),(R (R Z4134 u106 106) u114 114)⟩,⟨(R (R Z598 u74 74) u92 92),(R (R Z2220 u105 105) u123 123),Z3670,(R (R Z598 u74 74) u92 92)⟩,⟨(R Z969 u81 81),Z2462,Z3914,(R Z969 u81 81)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z2805 u86 86) u114 114) u126 126),(R Z4048 u126 126),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1892 101),Z3328,(R Z4151 u126 126)⟩,⟨Z678,Z2240,Z3756,Z678⟩,⟨(R Z1102 u18 18),(R (R Z2565 u18 18) u58 58),Z3938,(R Z1102 u18 18)⟩,⟨Z1566,Z2889,Z4067,Z1566⟩⟩,⟨⟨Z496,(R u37 (R u7 Z1971 7) 37),Z3432,(R Z4167 u126 126)⟩,⟨Z758,(R u101 Z2311 101),Z3827,Z758⟩,⟨(R u84 Z1215 84),Z2650,(R Z3961 u86 86),(R u84 Z1215 84)⟩,⟨Z1600,(R u57 Z2927 57),(R Z4091 u114 114),Z1600⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2226918 ok2226918)
