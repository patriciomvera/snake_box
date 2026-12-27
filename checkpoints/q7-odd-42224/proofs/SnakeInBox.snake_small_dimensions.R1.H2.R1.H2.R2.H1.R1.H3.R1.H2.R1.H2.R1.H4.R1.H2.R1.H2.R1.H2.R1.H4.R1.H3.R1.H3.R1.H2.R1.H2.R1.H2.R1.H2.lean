import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2486093 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 92369177608216) (lf 286725) (lf 286725)) (lf 3959840787) (lf 14832853147) (lf 8389615675)) (node (node (lf 10403111059) (lf 138550008840236) (lf 10403111059) (lf 10403111059)) (lf 105015911309487) (lf 106390194929471083827036192) (lf 3260675)) (node (node (lf 14966579351) (lf 17047249022) (lf 14966579351) (lf 14966579351)) (lf 1695949) (lf 132506789388457) (lf 3547567)) (node (node (lf 58827831877675) (lf 139654889193596) (lf 58827831877675) (lf 58827831877675)) (lf 12544308438262711230546) (lf 9372022478413690945710) (lf 3441003))) (node (node (node (lf 1237127) (lf 138548666662936) (lf 1237127) (lf 1237127)) (lf 4362526745) (lf 68725718556749) (lf 70927023726687)) (node (node (lf 118209782161559) (lf 138550679928886) (lf 118209782161559) (lf 118209782161559)) (lf 1153027620231053472) (lf 6778806307) (lf 3211535)) (node (node (lf 123708011454623) (lf 15033172047) (lf 123708011454623) (lf 123708011454623)) (lf 100344827939109294114897932) (lf 16040943787) (lf 3342667)) (node (lf 3288719399) (lf 12617969311018801217558) (lf 132507192107185) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 139648446742556) (lf 24740957921293) (lf 24740957921293)) (lf 16980123835) (lf 9298154428528259072156) (lf 70927023841377)) (node (node (lf 32437539397651) (lf 139650460008506) (lf 32437539397651) (lf 32437539397651)) (lf 97926090784102505085681668) (lf 61029942616135) (lf 3211553)) (node (node (lf 1400995) (lf 126458065109076) (lf 1400995) (lf 1400995)) (lf 1958095) (lf 59930162339885) (lf 3424599)) (node (lf 8781505959783715651750) (lf 123709622509781) (lf 958563) (lf 3506559))) (node (node (node (lf 3288604689) (lf 16644374568) (lf 3288604689) (lf 3288604689)) (lf 34638576148511) (lf 123710025162911) (lf 141304358772929)) (node (node (lf 4228128799) (lf 1695939) (lf 4228128799) (lf 4228128799)) (lf 1646665) (lf 57731273269289) (lf 3178801)) (node (node (lf 100616656707747) (lf 138553498501216) (lf 100616656707747) (lf 100616656707747)) (lf 123709085524113) (lf 9298226494919463764140) (lf 3490145)) (node (lf 106114751766697) (lf 123709622395033) (lf 2089209) (lf 14228185172)))) (node (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (lf 4228309031) (lf 53332555817045) (lf 8255266875)) (node (node (lf 14295474329) (lf 12214362166) (lf 14295474329) (lf 14295474329)) (lf 140200551866527) (lf 123709890961617) (lf 3449251)) (node (node (lf 53328528793629) (lf 117661166649416) (lf 53328528793629) (lf 53328528793629)) (lf 1925327) (lf 136905372803273) (lf 3227975)) (node (lf 1053937981860438178) (lf 121510599237829) (lf 62129856946225) (lf 3375473))) (node (node (node (lf 40133852209157) (lf 102265050841116) (lf 40133852209157) (lf 40133852209157)) (lf 335897) (lf 139103322218715) (lf 69826438225983)) (node (node (lf 7896026205551422750854) (lf 13087752250) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 811075) (lf 1876069) (lf 3326223)) (node (node (lf 106113677893777) (lf 15436734566) (lf 106113677893777) (lf 106113677893777)) (lf 14832738501) (lf 68727060930667) (lf 3244369)) (node (lf 4228243495) (lf 1777753) (lf 141303419347153) (lf 3375485))) (node (node (node (lf 112161730035853) (lf 105564391079976) (lf 112161730035853) (lf 112161730035853)) (lf 16980123821) (lf 69825498701915) (lf 70927023611969)) (node (node (lf 981871590655615122) (lf 12885549120) (lf 981871590655615122) (lf 981871590655615122)) (lf 125908377215173) (lf 13208337187768711561254) (lf 3211559)) (node (node (lf 15369347235) (lf 139652204838996) (lf 15369347235) (lf 15369347235)) (lf 62128917192781) (lf 132507057873069) (lf 3342681)) (node (lf 62126769446959) (lf 136904298930391) (lf 1007699) (lf 11274616839))) (node (node (node (lf 11879456905) (lf 102266124582956) (lf 11879456905) (lf 11879456905)) (lf 69823216672815) (lf 9371950412022486253726) (lf 141304224686305)) (node (node (lf 4228112407) (lf 14362894422) (lf 4228112407) (lf 4228112407)) (lf 99135754527523827993837576) (lf 62129453998121) (lf 3473717)) (node (node (lf 127005875314855) (lf 16644866148) (lf 127005875314855) (lf 127005875314855)) (lf 8265082710607389065360) (lf 69826572574823) (lf 3375461)) (node (lf 132503030833297) (lf 9150593986187843240088) (lf 2089191) (lf 15033491552)))) (node (node (node (node (lf 4630585349) (lf 13892780056) (lf 4630585349) (lf 4630585349)) (lf 105015642742935) (lf 51133398294557) (lf 14020102025499227619436)) (node (node (lf 1237015) (lf 13893025846) (lf 1237015) (lf 1237015)) (lf 9371806279240076607646) (lf 9445746397716005191888) (lf 3514795)) (node (node (lf 53328528744465) (lf 131954818023496) (lf 53328528744465) (lf 53328528744465)) (lf 1679437) (lf 9150666052579048063176) (lf 3408201)) (node (lf 59926403964941) (lf 120960776315076) (lf 111225898279995991999184976) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 116558702215196) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11585104751532957909034) (lf 139103322218709) (lf 14093889002892771967038)) (node (node (lf 10268893321) (lf 116560715481146) (lf 10268893321) (lf 10268893321)) (lf 46734412161093) (lf 13134604257418382426180) (lf 3211543)) (node (node (lf 123708011454617) (lf 2031823) (lf 123708011454617) (lf 123708011454617)) (lf 14832738445) (lf 68727060930661) (lf 3375445)) (node (lf 12819243183) (lf 53332287348809) (lf 141303419117745) (lf 3473789))) (node (node (node (lf 1433745) (lf 11274936360) (lf 1433745) (lf 1433745)) (lf 138550948757660) (lf 69825364451415) (lf 141304359002353)) (node (node (lf 1279072873855819788) (lf 123158187999296) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 1026937276964839618) (lf 131407143297191) (lf 3309867)) (node (node (lf 15302230184) (lf 131955757547606) (lf 15302230184) (lf 15302230184)) (lf 62127843385361) (lf 132507057823949) (lf 3539291)) (node (lf 62125695672337) (lf 136903762043033) (lf 679987) (lf 12482723847))) (node (node (node (lf 14027202705) (lf 13892943916) (lf 14027202705) (lf 14027202705)) (lf 106115691405487) (lf 53332690018385) (lf 141303956250817)) (node (node (lf 10805829787) (lf 15435874371) (lf 10805829787) (lf 10805829787)) (lf 114912455598217) (lf 136905372803303) (lf 3359035)) (node (node (lf 11879653543) (lf 16644882534) (lf 11879653543) (lf 11879653543)) (lf 6107603027) (lf 69826438291503) (lf 3506533)) (node (lf 132504104607889) (lf 6376104027) (lf 1892535) (lf 16107044871)))) (node (node (node (node (lf 188423) (lf 125354526933016) (lf 188423) (lf 188423)) (lf 532535) (lf 53332555767837) (lf 14020102025498824900700)) (node (node (lf 47832447049751) (lf 125356540198966) (lf 47832447049751) (lf 47832447049751)) (lf 11806492703664705503264) (lf 9445746397715736690848) (lf 3211529)) (node (node (lf 87046201075363972919787536) (lf 14227767375) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 6241755205) (lf 7449976939) (lf 3195211)) (node (lf 1417357) (lf 52232641470535) (lf 111225898279994892218925104) (lf 3391859))) (node (node (node (lf 110512261243017) (lf 126454307012636) (lf 110512261243017) (lf 110512261243017)) (lf 12819325083) (lf 139103053717709) (lf 140203773386943)) (node (node (lf 119307817394313) (lf 126456320278586) (lf 119307817394313) (lf 119307817394313)) (lf 46734143692805) (lf 15906676933) (lf 3490077)) (node (node (lf 1335331) (lf 17047347326) (lf 1335331) (lf 1335331)) (lf 909391) (lf 68727060930605) (lf 3490133)) (node (lf 16040452267) (lf 53332287332377) (lf 9445818464107209818288) (lf 3383707))) (node (node (node (lf 927837191354318982) (lf 123156577386536) (lf 927837191354318982) (lf 927837191354318982)) (lf 69823350956087) (lf 123710025195735) (lf 141304358969569)) (node (node (lf 1286285) (lf 16644571200) (lf 1286285) (lf 1286285)) (lf 127008023060679) (lf 57731273498697) (lf 3506477)) (node (node (lf 56628540153895) (lf 125359358771296) (lf 56628540153895) (lf 56628540153895)) (lf 101553901350691461298487312) (lf 132507057627309) (lf 3375457)) (node (lf 132503030849709) (lf 136903762026697) (lf 1024117) (lf 1597575))) (node (node (node (lf 5570256915) (lf 125355869110316) (lf 5570256915) (lf 5570256915)) (lf 106115691372703) (lf 106390194929471084095537232) (lf 9482770506746634698944)) (node (node (lf 10671579287) (lf 2031683) (lf 10671579287) (lf 10671579287)) (lf 8560262138234951729288) (lf 136904835915945) (lf 3211583)) (node (node (lf 128104984289417) (lf 138554572243056) (lf 128104984289417) (lf 128104984289417)) (lf 102157552558725185994768402) (lf 140203907735783) (lf 3424615)) (node (lf 417827) (lf 6376087579) (lf 140754200363224) (lf 16912449543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 94568200896536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 20670480434) (lf 14967070875) (lf 8523833451)) (node (node (lf 10537345171) (lf 139649520484396) (lf 10537345171) (lf 10537345171)) (lf 105015911309471) (lf 106390194929469984315408416) (lf 3285391)) (node (node (lf 14966841503) (lf 13422420040) (lf 14966841503) (lf 14966841503)) (lf 1794253) (lf 136904835899593) (lf 3227973)) (node (lf 58827831894059) (lf 12544308436063486623812) (lf 1974385) (lf 3211631))) (node (node (node (lf 1368199) (lf 139648178307096) (lf 1368199) (lf 1368199)) (lf 3691323417) (lf 51132995575837) (lf 70927023726655)) (node (node (lf 100615985488019) (lf 139650191573046) (lf 100615985488019) (lf 100615985488019)) (lf 565315) (lf 7181492323) (lf 3244303)) (node (node (lf 88521223381137) (lf 15034081376) (lf 88521223381137) (lf 88521223381137)) (lf 14027432133) (lf 130857723322538) (lf 3440973)) (node (lf 4228259887) (lf 12617996333166656798742) (lf 141303419347177) (lf 3449251))) (node (node (node (lf 24740957888517) (lf 94569274638376) (lf 24740957888517) (lf 24740957888517)) (lf 16980074669) (lf 9298167940976408625308) (lf 70927023841345)) (node (node (lf 50031738724379) (lf 12885450816) (lf 50031738724379) (lf 50031738724379)) (lf 97926681115943859833552900) (lf 61029808365639) (lf 3277089)) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (lf 1712209) (lf 68726792233005) (lf 3473751)) (node (lf 1450033) (lf 119311441764553) (lf 958547) (lf 3539327))) (node (node (node (lf 5436088337) (lf 138549740404776) (lf 5436088337) (lf 5436088337)) (lf 69823216705591) (lf 140202833862815) (lf 141304224751857)) (node (node (lf 6375612447) (lf 14227767363) (lf 6375612447) (lf 6375612447)) (lf 44535120453701) (lf 62129454227529) (lf 3375413)) (node (node (lf 127004935774371) (lf 139653010145376) (lf 127004935774371) (lf 127004935774371)) (lf 132505178546321) (lf 1957999) (lf 3514795)) (node (lf 132503030833321) (lf 136904298930329) (lf 2040039) (lf 14362001415)))) (node (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (lf 4228309015) (lf 68725987057755) (lf 8255135803)) (node (node (lf 10470228114) (lf 13087719478) (lf 10470228114) (lf 10470228114)) (lf 140200551833775) (lf 141302345474257) (lf 3457285)) (node (node (lf 53328528777241) (lf 123158724870216) (lf 53328528777241) (lf 53328528777241)) (lf 1925315) (lf 136905372803241) (lf 3293511)) (node (lf 1053944578930204834) (lf 14832836821) (lf 70926084202545) (lf 3408241))) (node (node (node (lf 40134925950981) (lf 105563585773596) (lf 40134925950981) (lf 40134925950981)) (lf 4362412057) (lf 123709890977949) (lf 14093889002893577404510)) (node (node (lf 1253401) (lf 109963645616186) (lf 1253401) (lf 1253401)) (lf 1614019) (lf 107598678076773038304280644) (lf 3490065)) (node (node (lf 123708011454621) (lf 16107044943) (lf 123708011454621) (lf 123708011454621)) (lf 15906480325) (lf 62129722712109) (lf 3293521)) (node (lf 7449600047) (lf 53332287348821) (lf 141303419347121) (lf 3391869))) (node (node (node (lf 9961593105864873607174) (lf 11274838056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16980123805) (lf 69825498701911) (lf 70926889525345)) (node (node (lf 1286173) (lf 13893107776) (lf 1286173) (lf 1286173)) (lf 125908377247941) (lf 13208364209916567142438) (lf 3260711)) (node (node (lf 15369347241) (lf 123159664394326) (lf 15369347241) (lf 15369347241)) (lf 53331750395921) (lf 139104127639781) (lf 3359067)) (node (lf 26941055115281) (lf 123709622509721) (lf 1007667) (lf 11275395112))) (node (node (node (lf 14026940553) (lf 105564659515436) (lf 14026940553) (lf 14026940553)) (lf 69823216672799) (lf 1843297) (lf 141304224686273)) (node (node (lf 6375596055) (lf 15033172035) (lf 6375596055) (lf 6375596055)) (lf 99135754527527676485877768) (lf 132506789404901) (lf 3506485)) (node (node (lf 8486285992611741450374) (lf 138553766936676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8855378520966094717072) (lf 62129856897071) (lf 3391845)) (node (lf 106114751733905) (lf 9150562459341049888920) (lf 2089175) (lf 15301927012)))) (node (node (node (node (lf 4630618117) (lf 116558433779736) (lf 4630618117) (lf 4630618117)) (lf 12819292327) (lf 68725718605853) (lf 14020102025499227619420)) (node (node (lf 47830433718291) (lf 116560447045686) (lf 47830433718291) (lf 47830433718291)) (lf 1581121) (lf 8302034753247350751392) (lf 3522821)) (node (node (lf 53330676293649) (lf 16644636744) (lf 53330676293649) (lf 53330676293649)) (lf 5436448837) (lf 8855486620552901755048) (lf 3424585)) (node (lf 1351139265060642858) (lf 1761367) (lf 111225898279995991999184944) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 117658213859356) (lf 92919001391241) (lf 92919001391241)) (lf 11585104751532957909018) (lf 123709890928797) (lf 14093884496544365527102)) (node (node (lf 119307817394327) (lf 117660227125306) (lf 119307817394327) (lf 119307817394327)) (lf 55530505183301) (lf 13134604257418583777348) (lf 3277079)) (node (node (lf 123708011454609) (lf 16912449615) (lf 123708011454609) (lf 123708011454609)) (lf 663631) (lf 62129722662989) (lf 3391829)) (node (lf 16040468655) (lf 53332287348761) (lf 9445818464107210014928) (lf 3506557))) (node (node (node (lf 1695889) (lf 13892911144) (lf 1695889) (lf 1695889)) (lf 138551351410844) (lf 69825364418591) (lf 141304359002337)) (node (node (lf 10805813403) (lf 125357211287616) (lf 10805813403) (lf 10805813403)) (lf 56630687899719) (lf 1071984270166769830) (lf 3326251)) (node (node (lf 1368103) (lf 16644751446) (lf 1368103) (lf 1368103)) (lf 62128917192721) (lf 132507057823917) (lf 3211615)) (node (lf 62125695639569) (lf 123709622493385) (lf 13651140117477859147826) (lf 12483354682))) (node (node (node (lf 7674638256168252833928) (lf 116559775957036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115691405471) (lf 70925010329681) (lf 141303956119745)) (node (node (lf 10805829783) (lf 15436636262) (lf 10805829783) (lf 10805829783)) (lf 128107132035209) (lf 132506789404873) (lf 3440955)) (node (node (lf 11342766217) (lf 138553901154406) (lf 11342766217) (lf 11342766217)) (lf 5704933395) (lf 110620845065368920025317422) (lf 3539301)) (node (lf 8855234388183685070992) (lf 6241869907) (lf 1761463) (lf 16107233392)))) (node (node (node (node (lf 319495) (lf 126454038577176) (lf 319495) (lf 319495)) (lf 450601) (lf 68725987057741) (lf 16980484317)) (node (node (lf 84022336846697872777953286) (lf 126456051843126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12953575585) (lf 9445746396616225063072) (lf 3227913)) (node (node (lf 106113677910173) (lf 14228774996) (lf 106113677910173) (lf 106113677910173)) (lf 7315497029) (lf 109412288176133265261609002) (lf 3244363)) (node (lf 1941677) (lf 52232641470487) (lf 132507192107241) (lf 3424627))) (node (node (node (lf 756688309946753158) (lf 131951865233436) (lf 756688309946753158) (lf 756688309946753158)) (lf 104466155389082) (lf 121510330736797) (lf 1153061708313116862)) (node (node (lf 972865490711134344) (lf 131953878499386) (lf 972865490711134344) (lf 972865490711134344)) (lf 55530236715013) (lf 129757943210180) (lf 3522845)) (node (node (lf 2886000675) (lf 117661971955796) (lf 2886000675) (lf 2886000675)) (lf 1712335) (lf 62129722466349) (lf 3539285)) (node (lf 12819226791) (lf 48933972287513) (lf 9445818464106941382832) (lf 3408255))) (node (node (node (lf 1187857) (lf 125355600674856) (lf 1187857) (lf 1187857)) (lf 69823350956079) (lf 140202833862875) (lf 141304358969537)) (node (node (lf 14832345229) (lf 138551351017536) (lf 14832345229) (lf 14832345229)) (lf 7896134315035445444742) (lf 57731273498665) (lf 3522861)) (node (node (lf 56628540137507) (lf 126458870415456) (lf 56628540137507) (lf 56628540137507)) (lf 132505178579145) (lf 139104127590605) (lf 3408225)) (node (lf 106114751783081) (lf 119311307448473) (lf 7852564565) (lf 13422878792))) (node (node (node (lf 10109185075051814371347) (lf 126455380754476) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 140200686117047) (lf 106389051217826615441096736) (lf 3195139)) (node (node (lf 12819095707) (lf 2031811) (lf 12819095707) (lf 12819095707)) (lf 8560262142083443769480) (lf 128108608430249) (lf 3277119)) (node (node (lf 1044931881915957384) (lf 139654083887216) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1744981) (lf 132507192058031) (lf 3457383)) (node (lf 417811) (lf 6107586587) (lf 8523849851) (lf 16912539772))))) (node (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 1499191) (lf 122060556427418) (lf 8523833435)) (node (node (lf 14295441555) (lf 102266795671606) (lf 14295441555) (lf 14295441555)) (lf 140200551866551) (lf 123710025212121) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 13893173320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1925325) (lf 136904835899561) (lf 3342661)) (node (lf 10994736881380318601250) (lf 12544308438262509879364) (lf 70926084202605) (lf 3285391))) (node (node (node (lf 1630343) (lf 92369446043676) (lf 1630343) (lf 1630343)) (lf 532521) (lf 68725718556701) (lf 70927023595583)) (node (node (lf 6715326495144419672198) (lf 105565599039546) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 581699) (lf 6913024035) (lf 3260687)) (node (node (lf 106113677893785) (lf 15301640271) (lf 106113677893785) (lf 106113677893785)) (lf 14832771277) (lf 1941613) (lf 3457357)) (node (lf 7449485359) (lf 12617996332616565440534) (lf 132507057856721) (lf 3187075))) (node (node (node (lf 42334217805837) (lf 100066832859176) (lf 42334217805837) (lf 42334217805837)) (lf 16980074653) (lf 1826911) (lf 70927023743073)) (node (node (lf 50029859659795) (lf 13087801408) (lf 50029859659795) (lf 50029859659795)) (lf 117111747322053) (lf 13208364209916567371846) (lf 3359011)) (node (node (lf 11611218083) (lf 16644735060) (lf 11611218083) (lf 11611218083)) (lf 53331750395977) (lf 132507057873125) (lf 3490135)) (node (lf 62125695688749) (lf 119311441764505) (lf 958515) (lf 10200743943))) (node (node (node (lf 5436219409) (lf 139649252048936) (lf 5436219409) (lf 5436219409)) (lf 69823216705583) (lf 8265145767599913156766) (lf 141304224751841)) (node (node (lf 2080595991) (lf 14228676692) (lf 2080595991) (lf 2080595991)) (lf 48933703852103) (lf 62129454227497) (lf 3391797)) (node (node (lf 100617059377319) (lf 126459138850916) (lf 100617059377319) (lf 100617059377319)) (lf 132506252353681) (lf 62129856929895) (lf 3228003)) (node (lf 106114751766673) (lf 136903761928345) (lf 2040023) (lf 14362402902)))) (node (node (node (node (lf 1597603) (lf 109961363914776) (lf 1597603) (lf 1597603)) (lf 3691307031) (lf 53332555816989) (lf 2072701)) (node (node (lf 14228357266) (lf 109963377180726) (lf 14228357266) (lf 14228357266)) (lf 140200551833759) (lf 123709622460577) (lf 3482023)) (node (node (lf 53328528777233) (lf 125357748158536) (lf 53328528777233) (lf 53328528777233)) (lf 1925339) (lf 132506789159081) (lf 3342663)) (node (lf 1417261) (lf 14564368581) (lf 62129856716849) (lf 3441009))) (node (node (node (lf 22541666230281) (lf 109961632350236) (lf 22541666230281) (lf 22541666230281)) (lf 1531963) (lf 139103053766869) (lf 14093889002893577404478)) (node (node (lf 2214797335) (lf 12482895930) (lf 2214797335) (lf 2214797335)) (lf 1630403) (lf 13134604257418583777378) (lf 3391763)) (node (node (lf 106113677861009) (lf 16107823216) (lf 106113677861009) (lf 106113677861009)) (lf 13758931085) (lf 68726792478821) (lf 3227987)) (node (lf 91277957943850287122169894) (lf 48934106603593) (lf 132507057660081) (lf 3416479))) (node (node (node (lf 1187975) (lf 13087604776) (lf 1187975) (lf 1187975)) (lf 16979959965) (lf 53332690001951) (lf 70926889525313)) (node (node (lf 1279039888305635340) (lf 116561118134336) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 954875284611965122) (lf 13208364209366475784230) (lf 3162411)) (node (node (lf 11544101026) (lf 125358687682646) (lf 11544101026) (lf 11544101026)) (lf 62128917192777) (lf 139104127639725) (lf 3391835)) (node (lf 62125695672361) (lf 136903762043081) (lf 811091) (lf 12214255623))) (node (node (node (lf 11879587985) (lf 109962706092076) (lf 11879587985) (lf 11879587985)) (lf 96111964126363120197550110) (lf 53332690051153) (lf 141304224555201)) (node (node (lf 6375858207) (lf 15033983072) (lf 6375858207) (lf 6375858207)) (lf 114912455614601) (lf 136904835916005) (lf 3522869)) (node (node (lf 8486322024707295297670) (lf 139653278580836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8855446076609906966672) (lf 69826572574767) (lf 3424613)) (node (lf 132504104607913) (lf 9150593986187843141784) (lf 2089143) (lf 15435874311)))) (node (node (node (node (lf 1170973287317045253) (lf 117657945423896) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 12819292311) (lf 53332555767885) (lf 14020102025499227553884)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (lf 4362592305) (lf 9445746397716005191840) (lf 3547567)) (node (node (lf 87045020344130017658339344) (lf 138551887888456) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 6241787981) (lf 9150634525732254580904) (lf 3457353)) (node (lf 1351139265060642828) (lf 48934106587159) (lf 111225344864161882050265136) (lf 3539313))) (node (node (node (lf 110511187435657) (lf 123155772080156) (lf 110511187435657) (lf 110511187435657)) (lf 11585104749883086422042) (lf 139103322218701) (lf 17114718399)) (node (node (lf 119307280507017) (lf 123157785346106) (lf 119307280507017) (lf 119307280507017)) (lf 42336097181701) (lf 130307766132933) (lf 3326231)) (node (node (lf 7084274890716363292816) (lf 16913129596) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 647239) (lf 62129722662957) (lf 3424597)) (node (lf 11745452199) (lf 48934106505241) (lf 9445818464107210014896) (lf 3539325))) (node (node (node (lf 1302663) (lf 116559507521576) (lf 1302663) (lf 1302663)) (lf 1564735) (lf 105784551419033653416149022) (lf 141304359002305)) (node (node (lf 1286299) (lf 126456722931776) (lf 1286299) (lf 1286299)) (lf 98530627489893313900199942) (lf 1908841) (lf 3440941)) (node (node (lf 56627600613411) (lf 138552827412566) (lf 56627600613411) (lf 56627600613411)) (lf 101553310987325458780586000) (lf 139104396091597) (lf 3277151)) (node (lf 62126769446929) (lf 136904298930389) (lf 8389566565) (lf 12885426183))) (node (node (node (lf 1204243) (lf 117659287601196) (lf 1204243) (lf 1204243)) (lf 140200686117051) (lf 53332689952801) (lf 141303419248833)) (node (node (lf 12819112095) (lf 16107044931) (lf 12819112095) (lf 12819112095)) (lf 8560262142083443769540) (lf 132506789404841) (lf 3506491)) (node (node (lf 15637749927) (lf 139653412798566) (lf 15637749927) (lf 15637749927)) (lf 6107619411) (lf 132507192090855) (lf 3359079)) (node (lf 450611) (lf 6241869851) (lf 17249018089) (lf 2031623)))) (node (node (node (node (lf 581639) (lf 131951596797976) (lf 581639) (lf 581639)) (lf 450585) (lf 53332555702301) (lf 140754468831452)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (lf 17248559295) (lf 6913040483) (lf 3178765)) (node (node (lf 106113677910169) (lf 14362001487) (lf 106113677910169) (lf 106113677910169)) (lf 5167947789) (lf 16040960235) (lf 3260747)) (node (lf 15906218125) (lf 12617996333166656897094) (lf 141303419363565) (lf 3473779))) (node (node (node (lf 900803498022609030) (lf 16644276252) (lf 900803498022609030) (lf 900803498022609030)) (lf 12953542829) (lf 139103053652125) (lf 2105473)) (node (node (lf 1269787) (lf 16644522042) (lf 1269787) (lf 1269787)) (lf 55531042086981) (lf 1892455) (lf 3440927)) (node (node (lf 10699552943005631823907) (lf 123159530176596) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 1695943) (lf 68726792429645) (lf 3359063)) (node (lf 16040452263) (lf 53332287234073) (lf 9445818463007429755056) (lf 3441023))) (node (node (node (lf 5435957261) (lf 126455112319016) (lf 5435957261) (lf 5435957261)) (lf 69823350956063) (lf 123710025195679) (lf 141304358904033)) (node (node (lf 1810589) (lf 139650862661696) (lf 1810589) (lf 1810589)) (lf 8486430125394151096454) (lf 62129454243913) (lf 3359023)) (node (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (lf 132506252353741) (lf 139104127393965) (lf 3440993)) (node (lf 132503030849705) (lf 136903762026649) (lf 958565) (lf 1695879))) (node (node (node (lf 1237139) (lf 131952938975276) (lf 1237139) (lf 1237139)) (lf 140200686117039) (lf 106390194929471084095537184) (lf 3227907)) (node (node (lf 14966579355) (lf 16912449603) (lf 14966579355) (lf 14966579355)) (lf 8560262142083443753096) (lf 136905372803301) (lf 3350935)) (node (node (lf 32438747504683) (lf 16913465468) (lf 32438747504683) (lf 32438747504683)) (lf 102762974726248130400632900) (lf 140203907735727) (lf 3506535)) (node (lf 3959873587) (lf 104576584825608357357961242) (lf 8389615723) (lf 17046757502))))) (node (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (lf 3691405335) (lf 1810525) (lf 8523833403)) (node (node (lf 14295474323) (lf 105565330604086) (lf 14295474323) (lf 14295474323)) (lf 140200551866543) (lf 123710025212113) (lf 3416479)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 1794255) (lf 128108474212521) (lf 3211591)) (node (lf 837765199746654370) (lf 12544308438262711230532) (lf 62129856946257) (lf 3342703))) (node (node (node (lf 40133315338245) (lf 100066027552796) (lf 40133315338245) (lf 40133315338245)) (lf 532505) (lf 123709890978005) (lf 69827243663455)) (node (node (lf 7895918115861830975622) (lf 12482797626) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 680003) (lf 106993846205060452603936802) (lf 3293455)) (node (node (lf 123705863938201) (lf 15302516836) (lf 123705863938201) (lf 123705863938201)) (lf 15906513101) (lf 62129722712165) (lf 3178833)) (node (lf 7449468971) (lf 999917878962077846) (lf 132507057856689) (lf 3219847))) (node (node (node (lf 9887797112474236461060) (lf 102265856147496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12953428125) (lf 53332690034775) (lf 70927023743041)) (node (node (lf 837756402579759250) (lf 109964048269376) (lf 837756402579759250) (lf 837756402579759250)) (lf 125907840344261) (lf 13208364209916567371814) (lf 3391779)) (node (node (lf 15369314467) (lf 138552693194836) (lf 15369314467) (lf 15369314467)) (lf 62127843418185) (lf 139104396091627) (lf 3539287)) (node (lf 62125695688745) (lf 123709622509769) (lf 1007715) (lf 10201653272))) (node (node (node (lf 82209907429036952849055752) (lf 100067101294636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 69823216705567) (lf 9371954918370892693662) (lf 141304224751809)) (node (node (lf 6375596059) (lf 14362001475) (lf 6375596059) (lf 6375596059)) (lf 99135754527527676485877828) (lf 57731139051561) (lf 3424565)) (node (node (lf 127005338443943) (lf 131956697071716) (lf 127005338443943) (lf 127005338443943)) (lf 8855446076609906966728) (lf 69826572574827) (lf 3309923)) (node (lf 132504104607917) (lf 9150593986187843240136) (lf 2039991) (lf 15033171975)))) (node (node (node (node (lf 106663500726406) (lf 10201194520) (lf 106663500726406) (lf 106663500726406)) (lf 11437260579116744491030) (lf 68725718605909) (lf 114852675792889672658419804)) (node (node (lf 14228357272) (lf 12214460470) (lf 14228357272) (lf 14228357272)) (lf 7084410014100092207262) (lf 141302345375905) (lf 3490053)) (node (node (lf 53330676293661) (lf 126457259802696) (lf 53330676293661) (lf 53330676293661)) (lf 1053962173398220994) (lf 136904835670185) (lf 3375433)) (node (lf 59926672416811) (lf 14832804037) (lf 62129722499121) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 10469629980) (lf 40134926016521) (lf 40134926016521)) (lf 34638576050203) (lf 123709890928845) (lf 14093889002893577273406)) (node (node (lf 10805780631) (lf 13893058618) (lf 10805780631) (lf 10805780631)) (lf 1613893) (lf 13134604255219359170628) (lf 3522835)) (node (node (lf 123705863905425) (lf 2031695) (lf 123705863905425) (lf 123705863905425)) (lf 15906611405) (lf 59930565189677) (lf 3277139)) (node (lf 11879702699) (lf 48934106603545) (lf 132506789224625) (lf 3441021))) (node (node (node (lf 1302673) (lf 109962437656616) (lf 1302673) (lf 1302673)) (lf 105565599924380) (lf 69825498701855) (lf 141304359002361)) (node (node (lf 1279072873855819802) (lf 117660629778496) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 1026932878649893058) (lf 16040911047) (lf 3244331)) (node (node (lf 15302230178) (lf 126458199326806) (lf 15302230178) (lf 15302230178)) (lf 53331750363153) (lf 139104396091621) (lf 3490139)) (node (lf 62126769446957) (lf 119311441666201) (lf 811059) (lf 12214919222))) (node (node (node (lf 14027071633) (lf 11543371820) (lf 14027071633) (lf 14027071633)) (lf 106115691405495) (lf 70925010329693) (lf 141303956250849)) (node (node (lf 86441664369572614550798358) (lf 15302418532) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 128107132035269) (lf 128108608659625) (lf 3473719)) (node (node (lf 1384489) (lf 131956831289446) (lf 1384489) (lf 1384489)) (lf 5839167571) (lf 69826438324327) (lf 3457381)) (node (lf 132503030800529) (lf 1794139) (lf 1892567) (lf 15436144742)))) (node (node (node (node (lf 73735) (lf 123155503644696) (lf 73735) (lf 73735)) (lf 104465886920854) (lf 68725987057749) (lf 14020088513050675347548)) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (lf 8657575985) (lf 9445746397716005126304) (lf 3178761)) (node (node (lf 87046200935750735069642768) (lf 139651399532616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 7315529805) (lf 1925227) (lf 3490121)) (node (lf 11879686315) (lf 52232775721031) (lf 111225898279995991730552880) (lf 3359091))) (node (node (node (lf 110512261177481) (lf 125354795368476) (lf 110512261177481) (lf 110512261177481)) (lf 12819325099) (lf 139103322218653) (lf 17114587327)) (node (node (lf 14563877001) (lf 125356808634426) (lf 14563877001) (lf 14563877001)) (lf 55531042054213) (lf 15906709733) (lf 3440925)) (node (node (lf 8265006124671624773776) (lf 17046683727) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 778319) (lf 68727060930637) (lf 3473749)) (node (lf 12819226795) (lf 53332287332425) (lf 8892402629997261095088) (lf 3359103))) (node (node (node (lf 1433759) (lf 117659019165736) (lf 1433759) (lf 1433759)) (lf 69823350956091) (lf 105785658228184424664121374) (lf 141304358969585)) (node (node (lf 14832345243) (lf 131954281152576) (lf 14832345243) (lf 14832345243)) (lf 98531217785703672605851654) (lf 62129454243941) (lf 3457325)) (node (node (lf 56628003282983) (lf 139652339056726) (lf 56628003282983) (lf 56628003282983)) (lf 101553901283135817486237712) (lf 139104396091565) (lf 3318163)) (node (lf 91880723694654925561987088) (lf 123709622493337) (lf 8389566549) (lf 12886007872))) (node (node (node (lf 1812127763) (lf 123156845821996) (lf 1812127763) (lf 1812127763)) (lf 106115691372719) (lf 70925010313305) (lf 9482770506747171700960)) (node (node (lf 14966595743) (lf 16107724912) (lf 14966595743) (lf 14966595743)) (lf 8560226109437932765320) (lf 136904835915977) (lf 3522875)) (node (node (lf 11879653513) (lf 16644964464) (lf 11879653513) (lf 11879653513)) (lf 5839151123) (lf 140203907735787) (lf 3408231)) (node (lf 483379) (lf 8255168603) (lf 17249018073) (lf 2031751)))) (node (node (node (node (lf 1122439) (lf 16644243480) (lf 1122439) (lf 1122439)) (lf 4362526761) (lf 68725987057693) (lf 2089087)) (node (node (lf 100615985504407) (lf 16644489270) (lf 100615985504407) (lf 100615985504407)) (lf 17248559265) (lf 7181475939) (lf 3162383)) (node (node (lf 123705863954585) (lf 14362992726) (lf 123705863954585) (lf 123705863954585)) (lf 7315628109) (lf 15906726059) (lf 3293515)) (node (lf 1433647) (lf 12617996333166656897046) (lf 132507192107217) (lf 3506547))) (node (node (node (lf 900812294115631238) (lf 138548935098396) (lf 900812294115631238) (lf 900812294115631238)) (lf 12953542813) (lf 9298167940976811344028) (lf 70927023841393)) (node (node (lf 32437673631771) (lf 138550948364346) (lf 32437673631771) (lf 32437673631771)) (lf 55531042021381) (lf 61029942616163) (lf 3178785)) (node (node (lf 1368227) (lf 125358553464916) (lf 1368227) (lf 1368227)) (lf 1827023) (lf 68726792429613) (lf 3408215)) (node (lf 16040583343) (lf 12691792317210438467608) (lf 1007733) (lf 3473791))) (node (node (node (lf 5435957257) (lf 131952670539816) (lf 5435957257) (lf 5435957257)) (lf 34638576148527) (lf 140202833862871) (lf 141304358904001)) (node (node (lf 1302559) (lf 13423370312) (lf 1302559) (lf 1302559)) (lf 8486466157489704943750) (lf 62129454243881) (lf 3522863)) (node (node (lf 88858040197222780681601030) (lf 16644833376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 132506252353737) (lf 8855504637150434525356) (lf 3473761)) (node (lf 132504104607919) (lf 136904298930377) (lf 958549) (lf 14227767303))) (node (node (node (lf 1269907) (lf 16644407340) (lf 1269907) (lf 1269907)) (lf 140200686117023) (lf 106390194929471084095471648) (lf 3252619)) (node (node (lf 12819095703) (lf 16913031292) (lf 12819095703) (lf 12819095703)) (lf 12175328519692063703106) (lf 132506789388489) (lf 3375425)) (node (node (lf 32438613270563) (lf 17047683198) (lf 32438613270563) (lf 32438613270563)) (lf 12544200349672429731908) (lf 9372026984762366017742) (lf 3539303)) (node (lf 3959840803) (lf 14967087323) (lf 8389615707) (lf 85772107743256))))))
set_option maxRecDepth 524288 in
private def p2486093 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x117c24a4a7f86de02541cf46a58d4a012a37bca7f04d919ee33d80028de31c0437b41b18f721bc2036c06d036126ce3da86ed8e021bb43c1c5d9051107a63dc89b283b307a40ec80588e330bfc2b987190f4e1e0a584c57d0b712c1e3da8b058e021bb41444b03864a0cbc2dc46bf88a611444e942e388f20b8c1ce41158096045434f87a50d7d2c06028804f05212bfe19f833b09312bf60ac856909952bee131897a94ff29fc02546a58f0a1a9257cc8b51182112c4594af7809e04cc11e81e495eb17ec31742d185560b42579c0cb08812bc62a485b895df17ec3094aed8bb2080a575ca750c252ba656c833100912b9e550861295cb0dbc1c04ae38be62422570c03901752b7e194832505e92b7613c827700b1282615782f4851b07ac504428b85160a3402c4adb814202ea56cc03300e52646182899095af0d0419d85ba94db17645364ab586de0e82221c689156910fe2218303087d2ad655a820295ab07b415045218a420622569c1ef15a300dc0bd4acf86ea111c1ce4acd8bf6190431747038f421c0a39ac7a30e6a2a9a536c60114d92b2e4d38202959300e40bd469b8f421a6a500c3e50a1e00e417e474194021d02563c5550c392b164cf87a89587142c33185f89583180455fc41f0c251c8639082fe957b0dbc5534a578b8a295a55dc42d08092ae61a782ea956f2a9c52d8612956b17542e585cf1567185c558c76f09592abe1b783ad056e0e0c50a84aa955b0f942878aab80720be20adc4dd05722aa426484c502b615944ca4aa9894612944ca4aa78bae105c1c04aa58a120f7c2fc49f5856e27d2551c5d70c2e2a8652d8380953f184454ec9cd0b311b8616984c883af075c370804a943f12ac3b7ca1f0edd2a6e2ea85310c211a86350804a95330b4c54bc49d09892a5612a82a0952719944b14a91895e28541c1471b8e360bfa4fac49d09551e5e24e836f070627d43cb8730951f2104546c419146e0e023cbc7b90f2d2a2e15b84e309651c7620c83b70e392a2615b89fe8e3b0adc1bf46e78296220a346c50d0b791a0e17f86830e391a2637386e90d121a343d7876f0c2e171c25649b5823e26d2543c4d50965079602881e505220a82542c5d70bf6112c20b862f148e184a512c5d514492a0e2b4844b0b2e0e743c4873d8f721cf2540c12d03d60a8253fc6a50f0a1bea53ec5470b6529ee33a813109351ede3db87b90dc507760ee805894f3151425d4a7783e2077c02c4a758b920e02539c569089618c2538c3530b3129be2fd861094db07dc10189a70c2129ae1b7839e94d30ba402f82e694cf17441c14a6582a605a44b88a63893a131a530c6070461297e2e5862e94bb06f40d9817a94b71ebc52cc7a30e69295e2e5861294ab06ec0bd4a53859212ea399c5690b211ae638c82fe8d231a4435c46878d0e1ccc1c1428983ee080a143c28705120162528c1f7146d1ad64de82028d0b234c2a788d684e71ad417f86850e4109c61388272949f112c3174a4d81aa08ea525c1650502085a524c50f1475291e4e387a8948b09f413f8058948704fc0bd49d98c96105c241477593b21dd2520c1dd02f528fe2ef85d9128d28f6044883c94770f942fc4a3987c2049c05d4a379372080a51ac5df128928ce0128a2093ef27dc4214a318a4a101c30e4a2f86560ca430e4a2d87c627c2515ca0d05f20bec163836c945317742ef893e944f00240a74a258bf614fc3084a238c02184a510c5e30bca0b7a505c1951416184250fc7910f61287609883e30175286e2578a0f941e1dba50cc00f142f0aac15682f884e709cc02c4a158ede1e4439b4a1182ca2842509c161042d06c60d880f500b1284613b8216941f080c34686e8941b0cec19e82fa8d770f944f746958d2a1aea505c7b10daf1e4436b4a0983b60162503c78b0ed71eb43b54a0582f604fc0a74a0385f60be419182d094031a243ae49ff86de0e0a4fec2fb05f20c8c1b649fb884a185a4fcc6e70f461b524e7c9cf0e6527de124886291cb239400749f586de176c2e949f386be0bea4f8c6650bf127be33385f893db0f941ed89448edb1e8c3b648a991521f4c00749eb91a604c44ac49e98cda126a4f3c1ed0b6927960f6817a93c724f44a48659128927861f283cf12a5277e0f685ba8d971e1436549dd8c56276e4e3875881fb03f406449d98f721e224ebc2630c5d27562b5856513a7012c17f86a10f4e1c623b0c7630ec1274623e87ab8f56273e3d6875a939b26943c549cb8b2618ac4e4c9c70f111de63d18778938f1ee43db49c58ef21e8c3de40a581f2020405249c3889611f24e0c7bd137f1e8c3a049bd8d2a1bb24ddc5d30c261e5c3dc87a893731ce437549b7884a184a4dac12f00b126ce3cb85d2936307b408e82a0935f1c34354c04b0d0a1aa24d6c41f08f926ae0a1816c93530f4448449a7931e1eba39cc6910e7126963d687aa934712740ac84ad098e26863b4899f8f721dd233fc003009619ec3d386a08cfb000c33f867c933b1e443b7499b8f5a1cca4ccc04f00a20a3a4cbc49d0959265600182ff0cfa1e8438d4993886218724c8c30d0881263e34486e6931b1804308498b86ca07bc2dd49898bc2244a372c7ad0dc91b8634f87a50dc10e1e45588b711620adc1be430b8616003a1bfc37f0b860e1a4c3c15d0ad6131a4c2c349083a120a4c1c2c90721) (q (ReplayFast.packedGroup 6 0x161c1734b91944212aa5c7c2d50e021c6a5c3c50b170d2e362f388a0935f131c2628157135e0b525c5c5e512a92e2610e88a0970f08a443146ef8e461bba5c2c42f06ba126a5c1c42708b61252593c52f164d2e061ba83771329272631589c90b212dfe53789cd0b252df65ba853f16f726743d8861096f3112c3154b778c2227342c84b25876e0dfc59282b113a52dd629f84ac96d32da43094b738a72073454f49dd93ba11e25b8c36f075e175c20b8aa10c1d27fe1d789fe96df0ebc57249d58b32164c1a9834913a92db61dc8aa684bf098412f868e96d7030c2044b698f5e29641be4b678c0226da5b2c1a50e312d8e24f84aa96a3173426444a18e36128433e4b418d722d445a089d296c31c6c38089d308a60b525afc2630c592d7621085370c1d2d6e25084ac96b31cf41d04b57926a0034005876696ab153c30e4b53925a0034005800e96a309ac13486a0969f043424148ed8b3223b41a986a0969b0ccc19c859696970ccc19b8480882b0d2420a847886330e0418c838296930dc4061841102220ff222ac11108a90fc615382a3070504461b883f1070100b6088802c88130dc4204844907f92d1e07080e30c5d2d1619c83370c55019e15382a903d100b601681d306a6019a590c607089e2c82476c5990b260d244764b438c0e09945a0c56d0c592cfe5978b3d10c12cce4298b32967b179c59dc845043a200259cc7bf0e46131259bc6df0f792cd6113880096670034005872e96631ad43e14b2f963a2cb6114881e96571114594c5690c552c9e24f84ac964b0dc420483809647159c29385929643099c31749cb89be15a44e54b1f9392164a58ec21b045223ea58dc5e710cd2c662f3888c962f17842f388a28d0f1a1c3884b15893a136c2564b1385d212bc588c76b0e212abe3b984ae9553181c12b8a4e94672244006800b0ead2886503859293830ee420c83809357181c52749018c0e23a247fca4f112923ee2f3880491ef18ac479c9c1073923be12587fe8e43102420a872091db159c35c48e98ad218b2472c68f0e020b5a470c7130f19237e24e84c881f703ec0818404918b092c41e488b849221fa426c449089e274a09ec17f094a04f2405c1cb008206523fdc37307011fa629a8a8a8fc30d244e947dd938e18b23ecc00d001622a23dcc00d00161d8a3d6c6670cca234233fc17d0cfd1e9e29a89a28f4b07342cc47a3843e088440047a18bc61e7e2f2894e83e7013c0f9479d80820d3c03343a7839214a44e942dd874e17bc16e479b850a08ea3ccc03506c601ca3c8c33d1465003e3f9800e8ef71fa43bd47678ff61d9a3b2c7c70ec91d8e3fb87628eaf1f3c3ab47518fae1d423c7c7e111c91d3e3f2874e8e9b1fbc3a6474b8fd61d2a3a2c7fd0e891cbe3e5872e8e571f6c395430f8fba0c3a156c02505591e1619e8a208f03008c4d542df867a0b7a16dc33d05b50b7619e82dc8dfb1f7437e42d7866a0b5a16ac33505a90b5e15282d685ab0a9416a430f8fb20c3a006c00d061d002e005830e801f23dc007477b91da003a3b3c8ff001d1d96405800e8ec723ec00747579116003a3a8c8c5001d1d3e474800e8e9b23cc007474b91de003a3a2c901001d1cbe426800e8e57237c00746fd91c2003a156c2ad001d0aae155800e8da71bf436942ff8eae0bfa025c75700951c2e3ab872a8e131d5c38540038f0a000a363c7a10d8d0de63d083788e031e8438446b98f4e1ae233dc7a70cf51a4e3d286928d9b1e9436641ad8e0206b203dc70100f5005638080148db71c0436d46df8f461b7a389c7a30e251b763d686dc8d5f1eb435746a38f5a1a8a34fc7ad0d3d1af63b186bc80cf1d8c03346818ec61a02396c7630e891c5e3b187168d571e44355468b8f221a2a392c7910f1d1c8e3c8877a8e2b1e4438a43fd8f720ff2353c7b90d4d04f63dc813c8ba71e742e9471f8f3e174a36fc79b0ba51b763cc85d28a371e0428d44a78ece129a363c765094d0ff63a583fc8d8b1d441fe46bd8e9e0ff2357c74d07f90de639683788d5b1cbc1bc43218e460c82355c72506410bfe38f82fe835b1b7c0d646a78dba06b209ec6c502791a8e363813c81df1af4077407b8d5e01ea34fc6ad00f5019e355806680971a9c02546938d3e012a347c6a30095005634980148d171a2c00a46818d1e0052001c6810005056e158815a85c70ec41714a838c8a2a0a3cbc5db0f2d079602781e48e330ce438c4a8785522aa253fc5db155d1a262ea8688942f17745434a03942e280a4d1c4db1345299e1d78a7e8b8b17145334a8b8bb62a2a539c64514e52a163208a8494670ab45194ad38a1a2b4a587c5d91445057e00d815e8137006404d4379854e0de2253c2a9094d0d5e19983568ae70ce42b94455866e115222bc33708ad0b0e15182c285830a8c1604031802e00c216bc01d05ad0b5600e82d486ab0ccc1aa435986660d62552c66f154928861568a20859b0aac166403f803e00fa01dc01f007500f600f803c86d70cec1b5436986760da21b6c33b06d90d9e19d8366814f008405340a9804202a24d5c1b5135505ae011816a82db008c0b642cf85560b3a2bfc3410afd11a619f846888cb0cfc2324467867e119a16fc2ad05bd0b6e15682da8b030d042c042dd855a0b72290c1b90a41029601080a4961b09ec32f82a094c715a45314b0b8cc2) (ReplayFast.packedGroup 6 0x22bc6008731041a1cf455a4c1188d6179c4428221117e08ac6094b9f916e179c442846b044222fc1158b9f117630144598c111162304e1ee85f90bc218f43388ba511822be445285fb04b2184c5238acc982322dc26c82e10456105c4fa8a15115d30162f3888507a217e43388c06973f2e7c2f288b2973f0d3426c849d05a62e7c6024be98a1622ec2f288b317d230162f088c0962312ac58882e697e717fc5678c050c25287e30c85cd143d2f5e28586710bf11f4e46087d3044222fc2fd8bf30c5630442fc850b0a0a2f5c45d4c118ce6179457c4bf3982217e433888bb0ad21f625eec50b117623045ee87d30bca2fcc45947d3844222fc31e863f0fa617e25eec8c1044222fc1d483d107c60f7445a8bdd1161304627c850b117215a445d4c0f91822f763208bdc981b1ddc4cd837c9817183c4e687329813105c5d288b0980f08644524a8785720ac45434be38ad22f8a602c9a50e7d1d063a084789807113422389d2980312a424e88af09922ffe3918736953b073454e49978a62265a54eca9d0c312ff629c861897f71db43d78a6e97f30adc1c14bf78c7e29ba5fac4d7132d2fce26a8221117e08ac27c850511722f8445b4bf186ea11442b482d311ed2fbe12e89d2874f14a45f741c983920e9c4e98bef8bfa18425f6c56d0ace274a55bc36f082e2ada4e8c9d10c252fae3d5861297d3088445f853109aa13e428788b9115612741a682d3173d2f9e1a684dd0e6526b608589ac97cb054c2654ba197421d6a470c02f06a22f7c470859697c723a44e284ca97c314c454c8ac514dd1cd61b7873497bf137416982ea97bb22cc1b788b5082e08ac4608af90bf6184c3d487af0f661cf452c8bdb8ec20b8c1be4bd98c1e1eac23c47418e820e725d2c41f17492a5e26b8569152d298e26b8a62953315a454c4bd78a6222da5eacb9d07452f4e1a6848097a30ca41684bc591d2171c262422184422f144524bcf939e11f25e6c2cd09752f2e349869d008d2f2605d8bc780fa02a25e2c5e7043222125e1c9cf06f92eee3018bba97830dbc1ce4bbf85ce13144cf870e977b15a447486310c0621325ddc60513a52ee61ce8bb78b9a13125dac6050c551f861a987e0976717342584bb18ed212744cf84c4975f13f425d8323036716f42d981b30b012eb62848a3a9507136424e8a8297570b4c26247758eea165a5d4c34d09d2165a5d3c5350b252e9604488289743266c1c04b9f8ad21ccc3bac77509892d662b489dc95071cfc3b584ae915b13143be87790e5a1ef41ce85c916f108862f188b9044217942f08af91182179c44288b30f4e22d44568a7f8436211a456c4d50a0a142c28788b7117622ac24e856905a60ec4262877d0ef21cb43de83a3041629ca399c6450e651e9e3ec85e7110a1e9c45585e7110a088445a85e113de17944598af905a6092c41483a90456087440383dd1162229e20c87d186de0e041c3839c8f4f1aec5d0438793361cfa110c221173e22dc3d389ef07be178c455838709b222e23d3c4d5044209244348b9f116e08ac2f388850bc2178c46088b9070e143c5528847117615a43d343878bc622e42f088c1173e22dc5ac88b10cca1794459836f044208ac3e888a7115a22ac1d68a7f056e149430e8249080e21a41c3854115052e7e5cf8505108e2e8e2f3821b11092e7e11085e713de22141f18ba096b308842f38885174210c41ea86650262126c4f7861d07220c9c25a843785de0b3a110c8a5086e0f8c40385e70442221253fc4d914fd10de21b89f0915328541be4437886e1f662f188b8886f10dc5ac88b10bca22cc26a8525114a22a44558a7f116e14143ec4a7f893a29fa5acc437114a0f542188391096a0cac45482ce886f199421b899311612a0e39b899d0e2a1cc44cf873d093a0b4c255839d098a29a428c85710d7d1f4e28588ba8beb07a437144378cca18741bd8437116e229420385e511660dbc2fa87d3115222be1b7837b045622ac1d683869153143c3ecc8470bce087c44247d38bc622e43e985e711091f4e39b899d09aa08ac24e84af056e22ac287821f108d17d62f288b3045627c42f385e307520f8c1ef88851172201c4558387012a0b4c5ac8730886f19942fa88470296093c21b861c8beb0894452430b945e0b32115c22b174e201a115c22b0bbe22c404288a8845722f45d2822b0bea2ea2115cba3115e22ec5d484d500122e7c42385c30fa6177445b84ed0a0622e4455822b0c3a10c43ec88b5061621a40e685e515060ec4459422b9752177445b8009173e211c30d84b507220f74403808b0456092c45248af975213f44574ba9974e201c5d48ba30112177445b8149049d2ea65d38807174622f41ee89ef17492e9e45e8b9f108e179c1118884974b176445f4b9f917a2e7c28288ae973f2e7c457c5dd116d1f66457842d0fb12e7e5cf8ba38bbe22c25cfcb9f0bce22142fc83dd174308744034b9f8bb2177c45f88b10cce22940a388a9010a089c4034b9d8e5a1df2541c34d0bc2179446088b305a62a0a5cdcb1f16f10c2e0a4830a8fb310e43ec43f987f2033a5ccc6df0f5d2a862eb842515422d9a5cbc70705a92e561128b32831306d40a1818883bb07bc0ee4b8789aa2e1c4bc822910c6143c27c8505122a25cc4b58b8b17270adc2ed849d07760b4c53f89ff0e621cdc4cf8715098a))) (q (ReplayFast.packedGroup 6 0x235a637c66f0ce6235a636c96f0ce22352627c5d115d7177c5758202957b0ee42258abd139f0e1c53548ab957a273c455422b919e19c44a84207840e08aa2c6c5d10405081e103858d188e196c63086711886199c31e8147028a0874450889910ce28943d7876d0f4e30c62f1889a8457081c2c68c470cb631843388c430ce6199c113863d0a1e087461888a104560f641e68c4f1899318610e88a28457081c2c68c470ce2310c3398c670cb618f46308c6907720874451822b185d3186103858d188e19c4621867318ce143c0e18c610bca31341d98c6b0bb21624203841f07220aac043821d104d31ae10e8b169867143c1648a5313060be417a832f006e30ca632c8cd0cce251a631c7510ce2003a4e0c7ad12c1163628782070bf20ea41ec83df0b1a27042f38c630442319c6328c69843a224a633c21d112d31962f084170bae0874451864115d61e0a631c23f188d318600f802302f5317e29f8a6c9383179c62f88270a1e17e41ef88970b1a0f6444985d7040e0f3444a836f138229643d7873b137a105c1018a570c822c5a2c6c58d18bf0874103458d8b1a081c28785f907b20f7c1e685e71712224c44a8897104e0dbc62382410442177c546c1f7146e27022c6c2070bce2e241258c46840f081c14bc5e11045081e28782070bce20142c688210bf60a5c40983d90bc6179440d8815151a1eec62f881714fe317262fc63d149e2de414a8569101219c440e4a8d852e204c2f1881b07b2143c3e38785040e179c402858d10421dac10c88090ce220743d388190592294c17a82f9064e01ac61947a78baa14c45fa4297840e179c4028297103a19c462e42978a1e081c2ef85e7100a163441082970bf618f410c88090ce6205c20b8a8d1006052c40c85310c1e1ea44e387a6951b081c2f388050b1a208410c88090ce6205c20b85df0bf618f429c860f150b1ed44de89c583ea080a3d3c61f0bc6179440d89c5041223a22c6c66718b90a5e1d483df079a205c40a84170b1220743388809052a2a12103c50f0bf20f6440985df0bce143c2fc83a907b2204c1ef8817079a2054402858d10420dbc10382971012090411081fd04962a343ff42078a1e20142fc83a907b2204c1ef8817079a20542c688210f4e081c30382210482317610c880897432e8423e4c5b82f63166521816c840f112c2c786e3149e1f043968a6b040e080a3d3c29504c6202412087a68b1f112c2c7458d8896070c2eb84170bf619042c4881d0b1a163e39e89c714d6082c527458d8eb21ea423c860f068614942de45898c9617ec225858f16f216342c48bd88b1f1eec3e089a50ec2183c2c78478956f175c55b4b718a6217ec5b84c57844e235a62ac65b0ce225ea629c8d10ce22572628c8cd0ce2250a5b3c5d716cd313e10e88930456225a626c21d11292b16562860e96e330e4307422b8bf62af45b887310b1208aa625c21d1121312611388ca988f089c622cc35110d310e10e889c988316f42dd81bd187f14742c04c3d934a289261cc5690f52267c61c4c3b8bc61e841d9895a938b17e431e88091046205440d881914fe19c44f78817103a20842b485fb16f2271461cc49d09ae131a61bcc37187224f41d9893a98730ee41d7894a986f204c40b83ab102930d610e8808986729fc338836c98630ea4402888714fe225c1d98c2f8bca2252616c2a705460e12615c649149d30a62f685f312fe112c4a940f981f2029a0c1c71b03061a3a238c7b10e4a1ea44e384d70ad21ccc238862a984f00fc05d4c258bb229ba611c5d915951f762fd856914de2dfc3d482950fb92cd66118b351091308e112822910113086610884904322112610c225183f086c4434c1d85a20bd2575c6eb131e1ce43d78aea983710945b74c1992c6258431f895c95cb10645724c17883e274255fc5fb157d2f0e5e18478915b0b4c1d8844b115a171c2e688f6982b19ac4ef4c139262152c2ad87b8982324c42aa85470f71303e03f840498130e0c2e684aa980f1034224847c980b028416e4c01869a11e2250c66b0c39127e24f84a097d3173c1014bdd94be080a558cab114492e96206844908f12e8e04f80ba973f068c241847d00ca03b43474b9180720bea094c4eb0975046e094811b00b12db600882c296b322f4110c5e7110a08741104b1f83c616d257cc107054129fe33985f88ea71d4c22b48c18722126c19182ce9177079c2a984bb0b7a0c8c16648b785720e0a459c99b16d91bbe37784c891570ee420b847c908f1eec3b584aa8fb314c45c847d391d215a458f42218bce22141108a7e8457271c5bc42218fb222ac4038a490bce221411088c10cb6301a110c7d3108e1f644558807149218f411088bf045617ec30787b5137a179c44281f50456080a3e9c8470fb222ac4038a490c7a088445f822b0bc223042fd87d30c2522be07f82908fa7201c3ec88ab07ca17842f388850f52271c3e98c06908f211c45a88070442302445f48478fb222ac403850f07ca22ba3ecc8071746211c3ec88b507c622bc2f08bdc915f179c44285f90ce6301a3ecc7d90bca22bc282846b044222fc45983b1116e22c41ee8c110bf222ec2f0863d069a2e944608af90bf62d6245bc8b3076211ac11088bf0bc2303a457c5e7110a0b8411088bf116e13645f48b9f0a6222ec60288b307620b4c60888b1082e) (q (ReplayFast.packedGroup 6 0x1e142f18975162e177c10c88dd18b632d448b83ad154e14144b68bfd856e3182553c5e10bc625d42f2895702f225241d6836f0bf229fc4f7863d12c6260420b8bfd154d32d62ef836f0a1e2ab452486bb18f60abc31e898112c6105c1d58bfd06f93186630873107053186169873d133e0e8410688de98b725ec63887a78a1617e2373c50305920bd417c806b007505e62f081790bce02246304179996a2c5c2f081f5108205e44b185e312ea179c62d821918d6237441183dd010a1d143d389ef1302176437382028f4f14144b685dd04061ba44ce8ca719891b9e4c787af0dd226742f085e312ea107c3d38cc30dce25b2662c1451105316e65b897b18aa07b462d4cc38c96081a62dc50b0bf20f641ee8c5a99730d3426e82e699671dbc30b4cb18a1619bc2fc417982f2178458b83d5196632c42fc4cb38bc22c5c3398cb699631414460c21b10c905e60bc8b170bc232dc2f08c7b196505e665c80090116178400483d5162e17942f38cb110ca086446e867314fe04c428588c1084e10bc660836b093211a40808103143a05e41504cc1809e00cc05480ba997f109c217800c997b177415d84ae997317842f38745010a31866308822996f086446e4cb58bc232ce4328cb184362c5a655c5e7195302ac30a46e78a721b9a626c32306d5309624e84d909592ede1d889ad8be6254a45ec4dd05a619de39e899f176e0e82261cc4d0be631346548c25117a089c46c822910c226b44b487f708d6160c30f8953196a112c2f8897105be15a426187bb192209044be44c38a0e254c13780ab133632dc33b8cb119560fa426182f49963051c3b1850704de294c2618cb88cef07ac01b82f700de0a841208676984b32a4626822910c226b44b487f70c8a11ac2c180ab0c0e32c46598953076632d428385f112e20b7c59487bb0f82266c4d28761028e1d8c65b8c25006e0be417b83e9068612040858cbb810e20f2612c1470ec61fdc11388d90be20b7c283893108d62b746558c2506da32e617b817300fa085a65bc2af0592251451a89fe984b14942ad8c2512f932d64a98913193a32ba659c5f3189932c66548c29189932be2f88970935b089c46c8c290c8a17c44b88569195e1d643b48ca710fe17cc4a983b3048e092441e89ad12f932be4e3862b1922181c4be8241117902062f98080995b222c4be4b8f889611245c74cab8a0e12ea654c5e71899281e29a8ca7140e1cca16dc02505b5329e2ee853517e931360558ca1194a02b46268c78994b087444f4ca38296219a650c21d0452211264fc85b190b086c44c4c4d8bc617946428c4d193b13742b486451159291e5238900987b30f43dd48df89b2237a64dc73d07390d3e1a784808dc3136424e86e0993308342644c9785660aec4ca4c95856e176c2574c2b889630ac2e4839c989331244084c939926311e2f38615988e1852649c50b0bc202b433881ed0bf2178c2f3898b18b7324c2da85bb064e0da40288c5a992732542de8c930b020c141b48c5b80d6316a5c4cb891041325628e85811927014401e8a5c992317ec320862a991f16d42dd832700de0da2620c36f1545262e0f68c4102f600f4028898b06ca160428e85bc988307b4620848d06ca0a840dd816d007a290a646c19b0ac1322e10484c8990b087444d4c79843a2232351c6a30eed31761d08c4f8e5a1c7a28dc5650302146a619c36f084a2a8a5bdc5dd05111bbe3968770841f1bbc1074b518bba07dc30cc5350c312a36419824710e927d62ed89f48c33283c5fa461598ba20122c7c53116f61e9a14bcb510741081e30c85bf0c2902b62f380ad052e178463040ad852e08742f380ad0c0e08842fd8297188e090445040ad852e081c2c785e7188e0874617821d186631a41b780ad0bbe2284120824b04422a344134c338f9e143c1ec87850bf227bc2f1863d0ce22284619889b188622642988b9a815b0ecc32080ac986b313c57340f9877230d2040c08101f130d60fb841715d5163e2f3858e91df089c46a458f852e143c6338c79188d0a5e2878297102e0f7c53f83cd9012086447d42978bce201410c8c3503ea0f3440e88ef103217742f08823052e081c2f288150b1e199c41085fb0a622e6c2f1881a9737135c2b48b9a8b1f179440a850f0bf2178c1ec881b102612742b4836f190a1b743dd8b78879b178441182970a1e179c4028219186a19c42fc83d9079a204c40a8c850b1d322612d85710c59321e371820291df179440a85e110460a5c3e3850f0bce1e144028219186a32142c7881307b230cc2fc458f86de0eac2c78731154e208463f841911dd32162fd86071042320e1208220990309141104c7f8bbe0e02261c32706d90a5e14b850f0c7a17e41e6881507b2204c1b785df075219242258641101220842f385e3100a206c12081f50442181c131824b0ffe10641c087d10e62271c0f484c30c652e860878419174131f61ef89f08b0f0eac20b85d7089617ec3d7875d0f7a183c23c858716f131ee2878c78815b112c0564c7987be29fa63bc26313552fee2ea853116fd273e2ea8bfa9157109457340ad86de22ac05689cf154d22ae1d988aa95cf175c57342078bce081a5fdc53117f61e9a63ac14b12b12ff62ec873714b226743d787a712da052c5fe888298e731cc338866712f131ce46b866311b531c662a88dd0cae) (ReplayFast.packedGroup 6 0x28f651e894499c70f442fc4ce180161d9232bc6570cb2257266fc0710b6933760448944940700e45014cdb99b60eac1db890899b724ec1d88906806b00d402c4cd98112209a66bc0830ec5335620b8945083e28f2662c22511a932fe03e87629977192c5364cb9829621fa625c43918293126005800d0e9d3056005800d0ef50b2e1658c0d861e002c00682aa9817101c58748c5918a25f25cac64b156d2d3e0108023042d2b7656e8cc495ff052c43d4add8ce6196c4b14ad781222a4e0a98255042d29de53b8a93130129de327865912c129161148854936b10c44294935926a213c26c885c926b139c26d890e851b12d430e403d807a0a32498c03d197d046e01e811a83bb00f40ee400b807a002a006c03d001924a601e8adc80db00f4036428b807a0a2a143c03d050d249e01e8a4483b300f40ec4923807a29da48fc03d136909c601e827080b300f402c4315862a20f248dc9bd15d92416121887e912310b421c87b890a70e4451782ce9023267425544b980d601c40bd433f99761d8a19ec24710790cee27284ac862b091c43f42e392fa25841e4895483c711f418a848080a725c4285896e807b24c448f81e31246204442989350cca05e425c803d06760cfc1f18053145a178c24889050a0a24a4203843105a6249c48d8a97056e0eb41b785db1819078e0f1833d12520b8c448433d923e05e425c803d193a241405680538972143c1f2805283c7247c42989350cce12e42f1892902f200f44088a4903c60cf2465c76b194d0cf619e89229123224410c88ca94b70b4c65c4a0d86a62d3a429c853126128064d28aee92730d3426e84170bae17ec3258c0a90a705e42f1892910a6204640885e71895214e66d88cb10a6248c33981e290a7214c48fc5e5123d214e25c803d03aa327448d890507ba143c02944b98972214a496c1cf0a722d22438c2d307391bf6300858e85c712e4429816909f20b8a2dbc537040d16ae29c8610897312e449840818102085a258c23f16b10d0629b8c96867b327448243098bae0adc298837d14b6183a183c24116b1078e1f185aa807b24b44988341067600f40f188cb0ce216cc28584b910a50c0604883a283c724c4496830706120c040f1850b1729078e149833d124e24c401e892d060e0c2419d8301068216dc2d9863d0cc6195c49a89390baa31245ca821903c6224443886fd0a7e289449487af093a1db42588c25055e2804482433d925a24c41a0833b007a13f419e85b28dfb05a466c403d807a24c22d5c13115fd00f601e84b98bce086c448403d925a214c01e893103c6142c56b833d8ce2335a01ec853007a24c2029c039141900f601e892d0a16014c49a866302e22b5a029c309060218342b08cd70ce2335201ec92d06120c0460a89350ac233742d58501067a014c19d893102f2179433785f7123e248c0bd81d5028e12e448d86fd05ea021401e4cdd9262335466bc8cb0bce335a60ac92d19ba0cec1a08c150a1624c266ec8cb19b7335c2f3893099b313d41714cd78432224266ac50103da2b5a669c1cf144314d465384d71441334610c88a095172a2c271876d0f1a0d342c84c6b98d62fd2663c4e50baa0afc6634ccf8436227a664ccc912f618343258c18999b25a44bb853112f9293e2fd8a4e9997234446b88c711ba327446a48ff89661da44e3821b11fe225a664c641183113a666484e509d22432664c96709ce2442663c5310965331646e865911a132d64bf895f0cba25da55cc02f157132c621684391465325e0e981c7109931ae2b48a20864f16ec19385b498c3175429f8a0a98a718bc0d5862a985b0f8c2fc49a78c0217643c189a70c2d30a6212836f075a2b9a604c5510a8a2d5a5dec5c109912ebe1f18cb08c9b147c11d41c98c9a07225b0c2a516c123860e988e0973f15445d74b8f854a2e3a5b8c63f16e1265e2ec899686af177458a42e3867a0d0426941d5882e175c32085fb0c261ea44e38b7907561cf41b7844b073a1ebc52c837d0f661d841718a4f035629ac0748339003211f423c80630d1e1c0416b83130d261c9c2b48356839307540e44b41968a2d02592cc2d164923b632288ec931719d44c54b4d8c8a2ef24eacb4d13a9056e151815a96c30cdc5b047dd8c7e1f72238c64508e12d2e5a58b9e91c313a44704c038546325a5cdc64517352fee2ed8c0897db0ce45f647e186661f825bfc33718051afe19b86be96fb17545be4b498c7e2dfa305c60b1691213619b884c93fb28344fe4b8f866e2e3a5f8c63f17f5163e2ea858e96e317545b84ab787562ada4cbc4df132d2e063028bf0854f0a9c5c04b9389ba2e4a3cec10d0f39273e31f89ce9533135c54c4b758baa2dd25aec5d716b92dae3058b6a827b07fc09e49f589b227d2204c60508112aa63248aa897ff179c6144bfd98de314a58bc22910c104a62a781288f7324c43dc42df804a0b7a548c1b7037e148a0a1c14302d505e66358178951f01f405d4917893a176c1b782d3075a0adc26488c197fe0e0a3c2c3ad06de176c24e84d9056e2a420bcc5e110461e141d483e50bc2178c4ba85e512ae245c1f1896302f2252458b821b118221944b681470e8a17840bc89490bbe2c5c0fa85e512ae0dbc0418a8e9183177c1b78bfc8f0b17844118b170f0a2302553c1e90ed11e162f085e512ae05e44a4836f0ffa)))) (q (q (ReplayFast.packedGroup 6 0x1e1e46c8649843234640918c2f0f0e179408788a10bb2305c5248648982f048c3c38d190bc6043c61785e505be0f7433c850b0c9200e417d8b370b6228140428cfe8c93225422588a10bf6192444683b1182e336262ccd29106530be0918d19021e1e1c1ee85e315861e442f28ba10432226c5d9c89d112a32744464ba187ba229601c850f155a0bec1628c588f0f08643c341238246233408786638432224a091c1230cc6236c32085d7082e2bbc3da89bd021e2714443468584322252331c1230cc6086408788a103aa30ba331c10f087b2364122c219113d073e3d7876d14b22ecc1be41238246073c10c88cc839f34bc0e78d191742048c1d483d107ca233c22588c7048a20ac45382d30bc62352122c5df03ea09144528607087a178c665443d86de231c2c1850b0cc6178c46a82d31a1a1cfc36e849d11a61a145aa843d097534be0e78d191742043c56185e31a5e233c16f8ccb0072143c55682fb064631661b6805100e2316425c4d2f8bca2e860e788d8955323a44bb41cf8432048e3c38d19021e221c32488931a5e219c6998ac3113a073c2f288951742209c09188990bc6226c515c5691441048e449889507562b0c2828791155200e4515812301063302699c89307520f441f288951742209c554c88d1126178c554889a9a5f1e1c0878893110e34bc4138c2f1743192422583ab174134be0878d19010633fa3c3c10f113d1c6622583b1180112ce2ee84b28ae7140c529434b8fc215cc38c878706961aa2696c42d0595349e2ec897c97df15a45f74d1b8bbe1fea504c3431411280650087ba989710b46254d19821e3082640c4e112252aa61698d0d137e1ef45548c8090231cdc2e388109a0721e415b886c99bb346c4a2410f8bce043c4bf4cd3875625125f7c99f138e131c2e38b289513176c544410f8bce043a0f1c50b1a6504de5358d2e821f257c08788d882272afc415410f826e346408985f112fa17ec2ec864912e217cc16f89530896078c41e810f157e107c68187a90f660ec44e3876112262ca423f803912ee0d0c28682fa83c7078c4be458d85a6244a0f1c1d519b904de46c85f10c92346408985f305be163469a87f712e2254c41e8bff0bba2fbc0f18913026e027404f8d2712ee15a43b1814519a621fa693c0391a5904de01c808501761d8c50980f5028a04dc43f8d2712ee0d3e2b48cd283c71fd447c892f176e078c048834e9a6b16342f982df0c923464089897112d2254c5ff8bef1a6a244c69bc039166d34d63fb8c9d12ee14042a784bb028e02141554b378592141c17c458d8be602242c684a914522cda699c1dd02f516362f982df1a32044c2c68039010634c63fb89690a0e0be40a382aa8b1b02242f98cdb12e2254c122858c9a5f0e8c16989069a4f14346934d2d8a1a07745218a1897df25141d58bee966f25c44a98945093a0dbc1228b590c0e07dc59b8aa89a57051c50c458d922625142c68b5886033274395425b8e7a0c0412d4bd58dc20ec41698bd49a5320e441d8c9d1059349e1b182fa9a4b327449d4d238bbe250268fc87510da327443e4d0581d20e7a680c49d09b62dd2615c2c909fe0bd2603c22510c12fbe680883c8227179c4bf85e7022523061b782b711822a62566c6431a092a4e282850b12b22a644ae45d395321c8c2e948a78bbe229a364cc9d1285163655482d30f821cb468641138226257a1e2c67b0d92057a12dc9c704b50c7e041877a8227044c46c425d828e1d4212dc73d133e0e742e485cd0c5e2a4c26441138be20ea43248d1f125e23e43fa8971128a27b41e28913036a0b4c225858d01220e8c39f873d137e26943ac87bd15522d640f1883d048a25f42fd85d914de2bbc5668c9119120c7c205825d0225078e169844b074626fc3de873d0eb21924087825b180e343c0f185bf16f218bc644856f17dd16364a283c5036a112c2f8897113da244c16987f511f224bc3248d1907520224418810f069e16fc2e1839d11ee1cf44df856f0ae21d643de8c071a1e078c5f7862e869f112c169834f0f861f044de872d0b1a0e721a7c34f04aa284c5eec0850ec50d3e22582d30c92297c61586b50e8d096e087844b05a619241d187470e7a1d646038d0f03c60d3c12e825a869f26f45ee425b84b6274c5dd856f16f1044e2b789d302260d3a68fcd1f12fa07544d64d1f9a42347c1bd8649075227845ff8d01107a09145ac81f716622aa2690c37b1469347e1bd85f307cd34760b087629507176c54148a9893a0adc45484ae9a37176c4b44d199a2a345e2f388d895070adc5414d038c92340a68ac2250bce2182418c83d07ba20c20dac95307ba24ea0a1c1b50285344e359809a806b007c01a4c17821e305a688c62d0c6217ec22589549a1f04341a74d0d88962f02472c33511c9342e00c801d156a1f8a684c1fb01350ca61948d07859a04a2600c645180134162fd8c289a07043c4e84ba18bbe2e825edc36f0f761f044cd872d17b527462fd841f0bb22742680c945146a2e861b78ba099ff05143ab4cfd828e1d5a67dc2e914d200c267cc34316ed33860068ce099ef092c0464cf584362182679cccf10c133c629d8045032933be4d98ac099db04b408e805899d7086c42c4ce990c6086c4504b1f89ea2c7a2acc87f0ab215243dc4ce78aa215143dc443d887a0b32672c1470ec5) (q (ReplayFast.packedGroup 6 0xa52185c30b10a5295e1498a4f8bce3082331c2730bce198a525c3e3021d0a662f382989473304430e4a298bce32ba503c01d003613224f9c53d095524b62ea892c9183073446049d18c822742454c5db1151229e26c88a68a3714ac28d4905875624124f8c3ab1a19005615d801486970ce41a549b787622f6a205c40b17e524b626e8be09183136c59a48a9875a2302453c5db1151127e00e8b6085530aa424f46098756229a28dc6090a35191e26b8a06869f191c1a749058bbe2b92472c641157d161e31f858691bf007447248478c82293a3eec43118951e8e3068cc88dff153c60446cb8ce630b2360c5cd07091ace474849d108d1a164968ca28c4f199452485e3121d0c2e2878c7c859b0c145cf4273844e01d20e4c5bb0b7a151c2c04015808600a400a8aae822f175c29882b70c221ebc52c876d17f501d608b80750489057e21a861c80eb17c408b8a7500ea18f4323864312fa301c4bb881f06f6057c25481c9145e0b342f982df04e5057e08b8a7500ea191c6038977103e25a40af891307c200e44f985f305bd057e08b89710be61e144a9411780ea191c53a82930bce045c6108baf02d1045e0af8c93103901d603a82450bc601d408b824483f30b7c4f94117861607e403a8a75175e05a408b82958432226a0b4c2191139045e0b4807503f20c2c53a83e3052a14144f885f90bca1e4408b868700720bec24780bb004201f4695411782d201d466885fb11d21efc39187c10e5a175c342856909ba0eb452682a51a160cdc08b429594ea0dec51485c5052a334451686270a1e1a1e10c888c8c4f17142f2868509ba0b4c2d88731097d171610c8898897f0eb4544430b80ea0a66149861483f301d41498c2082bf1e8c40240758be234545e2816914ea0dec03a85e712e2244c51a83e10072057c4be85f312a60b7c1b789f312ee09cc0fc860716b20d3c48241f987c200e44f9897711d21eec3df872303f109ce01c83e10fee0a4c4b48d3100120274041814b159a292c12741f98ed60f8401c89f312ee15a43fb849d09ae329c53286dd10fe07dc0ba8b59042a05145258acc82bf00e41f089710bf6057c51c883d0be626dc16f87a913e6271c554415f80720f844b880a1013a0b7c69889f3052a25da03acd1514ea187c1bd85e712e228d403a897d04e617cc4a983ad05a60a6416983ad06f628d41708d1502d229d40af896903f225dc2b488e90b621efc371872304af2fa426241f98cd20c2c0e4415f9a2a05bc0af87311511057e24e82d306de08144cf89c703d2095c46f8c8903f21acc365815e8533172c64385c7133e189c12d427392e20b8426a84d909ba25a44bb86690a9e0724166830506ba06ca0e4c5010a9e12ea03ac5e712e224bc47c8d15178a17ec2f98953075a1e144b480750bce23e43fa892f12e22f1468a85f312a60eb42fd878504e625a203ac29905a60dbc2fd837b0bce28d468a820502d21cf44e38a4d156a18b422884530ade12fc03a81c884e709cc14cc7a9136e20f40a38cd684e70b4c1b785fb06f6179c51a8d15040a05a439e89c704b62ad4644862d08a2114c2b7807504e610845b4427386de1afc3438a6880eb0ac435c814700e907260f481c903f6295c04d842104e501d6358876300ea026a08bc2d306de17ec0b48a7508d6045a12bc36f040a1cf412d81e9156a114c68441c98f521ebc0f48a590b89045e2b484dd0fba2e0412b85b111ee14dc36086ff0f121ea422989b703920a642cb8063022d30c63c288568c4f189c26249f38a1a27ca5a7c4e110c10a5626b8294936f175c4db42a5854a0aa42624a4d86de0eb443842958a621f7212bc5fb0bae137447487dd0f7614dc29489a50d72103c309416994ea0a4c12c829502d218544508c21113e28b4287850509f217944468899113606263c2889482d305a45e24175842e027460381450ec505a612b8b5904aa179c0b48217013a0dec526416984aa095c5ac85e714ea2d3c603816102ca17cc0b48acd122625c40a9895306f6245c4b48175149a052c03f823b03120c1428f8bcc922f136448b4acd923e301c1f08039197e02ea14ac29504b229d41498acd0c2a308444f8baf113a183462b889917e230c262bccfd0296020c1294bf18ad2135c5f84acd84ae2d6412a837b178a179c5668217013a2932570c971122621fc4b48a250a7e1dbc6124a4d811a1d8c0a08a4c959b2f142f3825514ea17cc4a98b4f06de301c2fd8165123e315c04e8083107a10945668ae712260ea45704c579a3a301a617c539182f15a45a44bc58bce207a5d0c3ad05a62ad45ce84ca966b14d46354a758c3e0a4c26341cf856e073c30748a38b7e29d20dcc1b90b01131e08786490f0e23420d4c1a9098d1e1e40484c3166a315c64988d886532d5419481288c9319240878c468c93043c113881e82271a44068410f821e044c65b88a28b6315a44cf89c71789048e16984d9093a1b7462e87771931044e08988d1021e086444b4113821e19240918d1911b20f742f185e505be044c52480390a1e2e8417d85830b62290c0428c62822719240918787021e221c46c85e5119e112c2f188d511b6176432088c707620b4c60b8a4f04160e8c089873e982f236c2ec86410f76044e4d2808902251e1e32481231a32043c60b88cf0f0e0f742f18ac30f222e846654c178bca) (ReplayFast.packedGroup 6 0x17e426a84c50bf6048c36e83b10e7e2a4c1d28131088a188424a840713750e561bb8375054e300c4f9420f83ea127416986e1041e1ddc3be8779012e1dac36e87170f7a32f41ca8375073619ec31986990ade300c67d4359852631444a18a4903da142c5d78359064e16ec1b48051097200cc52185e30bce05b21acca490a162ebc49e8ce30ac6178449d89471292190468887bb134a252422586410bf6142c2fc83a9120e178c4a082d3115a23dc26c85c3127e29bc1668525179904de3338a490bc615341ac8943120e250410285e1158607b42858baf129217941d4893d1276112c16982411162181c32685630c661f043df872d0e460e7409b85cd041a1332326c327191e16ec1508b0106d1157e59c86328a9b199c2f18a4905260f742f085e50bce27bc5618c5b12a213542828053113a244449587f1069e259c429849d05a625740428439085a07d41d8844b001e2d4c28fc1390a2e0bc62ee8a1b04060acc15d86e3054e326a07ec23d16b1032648d87728117022c187843107a6194c4c9854d0abe022404282f1049e03241558a2f16c1032632980fd023e04bc06485e10c9a1fdc14340fd8a3e126c24a836101fa1e6c32682870f9e08643eb42f187a604c42188b0b0ca6125423180850bda02a424d80bb05e22d822afcab10bda1576652881e8a9b194c218855d0a9a0aaa0afc2c1030a1b4c382408b81161994329897e811710c41e98983061a0c0c0af89930abe090c126830f08b62e0c55d8c0f0116047c063430f82f225fa0afc43107a619a44c9815f0a8e2a94155c30f001a002c1558390954b0f4c218866906be124422d8aa512fd0c762a08195063a12ca602c56b02ae132a5afc60716bd2fee332864f098d2fce30081e881df113405f83a3137e03ba393c75d0e4d299e53385e10bce043c6224be1856e286a533c8d70c2a2ebc6494a1b8bba286a46ec5e1021d131e26388dc9167112c1b78a6711661cfa5edc10b13a12f165fe81d518e12e665cc8616838f074c0e389d2840f14e410347298e061ca25dcc3630b751e1e004808a8c5f112c1d14565944e022a073c2670466039c31741cf8bae14fc0e742458aca0912129c8d904a6185642485e7183d094e30a814711a6094c3c388d909f2142c55883d511aa235c46e830b139e236a5cfc2af07211e1e4688787173e043a3c3cb9f0f0e23725cfc5e111b1094e46c8615028a311c04483dd04a62e7c2fc46158ea2021468b8614834f099411881a70c592e7e2f08665021d2dd665389a193422a625b4c2030eda173c19d456186060c342b04a15942a12fa5b0c43107212d16315863103462eea59ac4e716e92bd603a887f0cce21aa053c0f3014d15462a885bc95cb1d1c3bf8bb895c317642ee896a959b14c449f42cb829625a212cc2cb04b12afe29f8c249563187c0bc4aaf8bae306a346c3630d19057e2aa815e910b07d40fb8884955330542a3895c851f03d41474457806e0bda075c0eb08ad157621a855d0c392a26517855b0975297e0aa813c94af10640674387870e2932201c1dd0a1616f207ec40301f916de21085b693872d142fd893283ff07fc0bf8a6085530aa425749b58a0216d248fc0050ec91c9e1d989c28dcf0f6437346b387221a1e1628c0c8d0b17ec54d464389ae1aca2f8c607017e113c52f823286b3179c449434f8cca26d214cc85907aa26d203ac22700e90a0e349872706b109662a884ba848b128c2624017803a005c17540878722021c15541f9852632a20bac3bd076a252a0b4c0cb011504ee2ea853f156101d603a8169048901d60b4881f00ea187c149810f07ae02143fb8299027600e43b181f904b225dc0ba8281828e25a212cc50d03ba290a0fcc11f174505d60b481f882770a640b4881f00ea0214672813b00ea05a440f861f052605d412c897682eb043c1eb817484b305a44b4829903f3207c03a80850ec6051443f834f145105d6218866910a504ee0b4824502d2207c14c80750d0a05a44be813b053225a40b4881f0c3e0a4c08781f90be225dc4e78970827701d409d829902d21a1440f413b82d209140b4881f00ea0a644b4897d0c8605d43438169053217cc4a9820512d209640b7891312fa17ec3218d270fea23e41408b59027632ba140c169103e01d430f8293021e0f5c14c87f705060a0448f80590066085405d417582d225a414c897d0c86207c03a81750d0f28942e2c5c510fd05d60ba87a88277136409d417582d2207c03a861f0526043c1eb897d0c8609644e38af5088a1a1c4cf89691226349c2f8897115c21b840a981748d0f1fdc602895284b305a414c881f00ea0964342c14717b9198e2b484dd0989096614c816904b2227c40f85f112fa190c693807515c217160a28bdc853305a4603429586de0eb41c041f987c200e42f985f103f1000e0018d1280eb05a403a894482d3187c14982991496198c2e28a570bc614143c885e7021e2ebc5168d37052a179c10c816919a21a1c2b485d909ba1a1253ac5690bf6267c3bc87890f7a164c2cb8b290a5214dc1a886be8b8b171414c86630c3e0a4c0878a4b14ae179c668830b8cca10c41854a69938e314a2e2ca690bce1712534c29914ae178c532861f0526043c5d789cf0bce05a209dc1f7093a1ea43d781b1133e271c0f4876d04621b846448377197a04ec1e24a658bce))) (q (q (ReplayFast.packedGroup 6 0x23cc14686cb12e123ce47883cf12b621745b0428d879e256c45788d50cda0c8c14682ce91e322bc46a864f079e256c4b985d912e21b2c2f385e1113625d40fa85fb11e219ec029896515962a6a478c98b12e123760808c2690bb0f3c4ad864f07c625c233dc64f079e256c33d83e3103714142fc47ab879e256c218864f07ae260a2d5c6010b551e7e0df85808e3314e45fb467b879e256c33986591235193e40d821d145d0f3e548879b08d6285444d8219043625c446a885d079e29242a687ab0c9e196c4a0897312ea17ec55b879e879f243c50a889b043223544b8867b080e1e6c4b785e10f5625d446e844b0e320f3c3ac8973138e264c52948dd8f4225c21e7ca15113625c42f089750bf617643d5879b12de0d3410d885d0cf6101c1d8844b17b214c446e40a1807202841e78a1119d90cee5f4833a8a9b1e442a648dd91e625923f6c4171445043e2f086bb021d12061a68ba50e32112c20e84811a1e04245f68b450b2d02ce67680b3142119ee33d8970879f0f3c56d467b954a19ec4a0879b12de23744b9864b082e1e841d587ed156d23763d088dd10ba331433d8d231282090412588b9107207dc477ca37120923763d0867b1282237c4b988ef1492243c33d8d2312821e6c4b7846b11ba17842f3824112ea226c45c824b0c8a112c41c8993083226da477c67b128211ac552864f12e617944a788df83aa05e2425c1f515d91fb62e58aea8e9b14e454e467b92e22a9433d87ed12e21d3445c846b011220e432789730bb233ba327c6670c9e043a33dc67b12e2212c2f3889b0bca253c1d8890f14920e52425c67b12e211ac61d881a8fdb25c43d5c79b0f5625ba33dc9710f3625bc33d87ab8c8a05e233dc9710f4225c41c982df0f56243c33d88d50f3611ac55282250a9a217233dc971154a25c43d5890f07b20e4c16f874d11721e6c4b7846b11e21fb404485e1107215344ba885d0c0e19ec4b986bb0cce135428185e712ca0e4444d85dd0c3a0abc131852511fd19ee22586070bb2107c560867b13a2212c3d487b304ce043439e89c70ec2237c5bc8479159e159c1a547ab92e21d3445c879b12de1eac4b28a6512e6180454d87b30ec22a940448839083e1c644774a658f5625c453d8a6511a929ee170866714f6206c1ee88528f5725c43d58aa5903629ee3cd8a7b12dd1eae4b8874d1172022441c8aa510ba33141ee879b12de17844ba844b0f5625cc4f78667096b187425a83908f57176420f8ac10f563002552c97107ba22bc28285e711aa27bc0bc889b12e6098c369474d8e9a2a4640d879b12de25c453dc4c311df17844ba474d81121d34517883910f61e6c4b7821903ea235412089731846081a3a6c8ef0e9a051442e8225047a2352477c085103608f44774a69946e1c724dcc71d13721e0a3cdc9710f36262e42e821b0bce226a3cdca690b0625c402985f9131629243cd4a69915e2354338897094a7090445c468d86c6014428685bb187e1a32517c89b142b179c4b849f983ee08d24f9c3dd0bf1275e328861c937713fc52947a58a721e924c9c60713ad1a2e013868a9317324c4b84931942a1fa2393ca590e4d17c613385f0923725d403a88d491e714e457f48af92e2229603a8178909717ec5778a690f511f2605c8a5d191d1e6e2c187ef0bee05e42f085e70f4201d453381ed0f36256c3e48c9307ba00cc05c8941054209c40ea864d12e606fc0e48581060a0da23e4c1ed148605ec0b68a5d0376323c150479b8d96262a3bfc9c5112d1cbe2ea853109c612aa382c16f149d0cb653388d885a30cb4168469983ee181c0f4467f839a080c4fc8194840f107c32582068a3f175428f8d008abf157c31985cd11e51886303823314c202fc060867e899b04dc266820f0a1321541d2c5e70436224a14cc641187a211a107c67107ba17842f285e70bc617e40bc84d509fa14240448085041e211444d8895104e22343ab88990bba04e424e83a5114217ec33d889702622e141678391080e24c4310829910cd188659a851f8a7e32ca1d2c6710bc6226c44c849d111a0b4c44787cd069e214c44b8cb10762112c28b8241110a0bc2107c5e3041e0e5610d885c841f19c41ee85e502f217e427e85090112179c3828391010a13541078c9e85332bdc0f38549007e0a8450e823d152222ba107c49d0ce207d41078699087210b410d87c910a2215c14c8b330e5e213c16983b10896147a107c407069e10bc21386b50bf617740fa849d04361f24428884b10ae2ccc397884f05a6145c09c820f041a0e5439f87771436131415982bb054e17ec4dd862107490e562ee876b0dba32f41ca4705859e0e3c517832314f61a644b5894d106e2564369c5d90cf51a6634c86b58436218a34cc6990436209234cc5d50436215c42c867b908e1eec4d288e4899b179c1cdc89d06b3086c42f4137852604dc1ac85e3073631b43388c7318de2ff426685e50455133614983dd0bc2316c2f183930896211c16f87bb0f822694396854d12220ec4169839d0b8613322a6c5e307ba179c45244cd8112239441d439b85260f742f08c5b0bc605bc52485e50bce17e426a850b0a0a014c44e8979122223d449587f112a2259c2ec80850bf607d40078139041e08341cd86b50efd0e6e0fa849d05a617e426a84c50ade0e6c1bb83751806286a1cdc49d05a6) (ReplayFast.packedGroup 6 0x9cc4af47ad8aea148a3d5c4f50cd607b42a385750b691e860ff86208f3f19ac56344ed893a2f8225ac32305410e2604f821684e725841c4893d096a1eb41398a76896b0e2449e84b504e605e225ac38912c205e4468893d096a13b43cf477b83ee286a276c9590bbe17944a58241044207dc276890b146e12fa276ca490ef512d64688307127a13b425a88d08abf17944a544b5927a17944a5839503ee101c2ef87e7124212d44858203075a0dbc30381f70bbe1b8c375873d03d21ce4526837d1a36114454344ed91a2177c3f388eb048208840fb861d16aa0924125852512ba21dc41a84b51216157c276850510b2073433f8203008a010437186e90e7a1b5c0c985e502fa06044a586bf1499157e1208221096a242c30e854b0ab630545aa895d0c0e07dc2f3889704c617941ca85f912960b4c2b484dd0752157c2228405017a08cc37989bf0ef22ad4395c20d099512d628186bb0f3d0e264b0872b00ea27041c487dd0f421e7c1ee84b513e51e861c487dd0ece21643cf83dd1492214a3cfc8170bce319a3bdc8590ecf086c3a8c5e7112d0e263a883890c3a152c4ac8305061a2aa4485807511a2092443b85e5072a2dd44a5475180ea23441ec85e7112e086c42c850f13dd0e2603a88d1049221dc48585e7072a179444b894b18ce205c1ee89f319d601d4468838915862a4c3a889588713152c28284bb071227ba3a8c95d0e97232c3bb472b8bc2258a377c817045202b442c468d85a62ad437789f48d131774612409586f6025233dc5e7113902562f289510bce227404a820b0141193e2ec88e4852f1cf44cf82968b9707ac56c445788962f6a050c977099a2072002c005014102ce00280b2880700142014087800a021a0f1c00503c510de0028cec807b001401e411b800a046a0eec00503b90f3e0028a1885bb001416e4323800a24a2036c00500d90a2e002828a850f0014143430b800a249a0ecc00503b10c26002892284e300141384059800a0162167c16309a50a36566894280ab113c5a3847c809b14341b18456804b111431940238afa09f431d401f884a175c00f82030dd6263c39c87af0043228c30b401f8b9617445514007882e192c2eb84e3056e14c450f8308800b1fdc00380050646001c00284370fee007c287872b06161a3401080230ef5007e18584370d1a001c00280210ef61fdc3278745003e1cac011cc9d059d007e14680550042013421b802306da1fdc012801f07ca0bea146c007000a0a32185c3950fed0b3e2f2874e80431fdc003800500420f8c14640218fee001c002875100421a343fb8055000e001463d8a7f0d121cac28284f90e9e1d2c167867b15620c2c3a2876707222a6429885d50bf618fc2038ac48043001c00287f70042007c1e78a1d051b1d9410e828c8d1b008c3f944bd897a1e7a194c4bd0d1906e625e81b8839312f40e440538652014a3cdc4bd18b11e3e68380528f0312f449a4627963e014a0a1c4bd028506ce25e81b2825304a402942cd897a0b320b3c16700a51346268805282c7058c02942d985b2014a2bdc57b00a515d62ba80528a2712f428944ed89da014a2f4c5e900a517be2f7805289eb13d402944ef89de014a27cc4f900a513ee27d80528a2b12f428a44f789ee014a279c4f300a5178e25e878082d712f40b5416d897a05b2269c4d300a515fe25e857e8af315e402944cf899e014a16fc4bd05bd160625e85808a2312f428844eb89d6014a278c4f100a50e562f1805286130adc2ed83b70c96105c184881106f9015602a83950f96189c3fb804d004a007c3c787db0a1e27f41f280ac8f1f015434487e50fee001c002877b0c4e17843f987f70ffa32742f187ee8d1317943fb40558fee17941ca87cb0c4e1fcc3fb8007000a1f9434480550ea31d4403a832395621d1202ac7f707aa10bc18180550ce62ac4234839106461242344c7f7051a001c33d83e3043a247a33dc007000a1e3c3fb801f004219ec3eb8a1d18f629fc48f87db09f214140298b930fd519ee002801f0042089c3e380bb024e0232327c5e10fed189e0118437872a1f2a1e7c7cb051a001c002821f0ea1008e1468007000a008c10c875080471fdc2858023003e27921cac21b05190d3e0f685010b790a363e785e7000e00143b14223848a1afa045c81d10be088c44e405392e20a3443d80530c7a0f3c4ad864f115e235409883e30d96092412389731072022c1a78407084a126c4a08391064610da1a7c08b12ca22bc46a828d10f60f3c4ad864f00a618f411e88b903ee09244b985d90d96135409880ab069e160c5d681e7121e0a8412a84cd056e1e0c50d86eb0b9a1ce41c2434f8116259445788d5051a21ec1248973047a22e44b782ef8a62269a146c3cf12b6193c45788d502620a344b285dd12e20f8c36584d5072a25042f3889b03ea080c374899d05de25cc29f8689142e101c5cf42ef88622d841a782ef13d10e563cd896f12e20f3c4ad88af11aa0a344b287a11262243c63d898a851b25c4045c67b1315014e4b885e711360e5445788d511e225c4124887b079e193c3d0895b0d96022c4a0862700a619ec498896481170f3c4ad885d115e2354478866d0c9e04c42188495088a0a3404587ab12ca09042ee88b903ee080c37189c7132628ba146c64f079e256c42e88af11aa23c4098843113d2)) (q (ReplayFast.packedGroup 6 0x20e61af82fa906b0d940914817902e14242c184cd04aa126433881ed0a162a044d882a10bf2204402c80b914ba0c9c1b485ba905f0d9424684b4902f204c6498a448d0b1434342481187c617e432889e300ea23323e5c04f0f9519e63308133024219e2407c42713051ff6381871a8fef086c40247a18c8a2ea2199c3330f4112061998480838f0ccc0e34621866618823f9c33313290a0e199828285530ccc15447ef86662eea37bc3330ded0456199811483af0ccc0eb41838666060a3f5c33318051c8619987208fcf0ccc5a647e586662f2a153c333054d1f6e1998b248f8f0ccc4d747a3866623b212fc33304bd1e5e19989d285ff0ccc17f468386661a0a35cc3330d711aa619986a88d4b0ccc35246a186661a82025c33300951a4e19986928e370ccc38d468f86661a3a0adc33302b51dfe1ae849a829b00240a640e58cce2fea001c01901ca000a0f9c05703e51d9e2258b288e9b15ac0e285968e53048402c46ef86ca0c2a365c49500de124235fc43109220d7c2a788528d0b0d7c2de467980b20c242bd85ba8ceb0f84098849a85e30ccc17846738c7e29d2077c10901dd045e27181168cdf17643a641a78c0e069a073c60701cd0f1600d83c484b30c0c12c466d8c7e24b21e7c3db079d133605584cc8cd3137c602431f8a1a0c7a2e5c12d0b95199631f86848047197c01144998ce22eb2189c66b062511ae235867887cf11ac1f343e988d60fa21f6c46b07d90da6235836886db11ac1b6436788d60d9a232c46b08c9119e2358466887f11ac21f41238932048a249c4930245125e24b8122892b125409144918922048a24dc49b024504be0978122826704cc091411f823e048a090c1210245116622c8122885710ac09144298852048a213c427024504c6098812287830f0409143cb8796048a1e3c3c702450f861f081228917122c09144898912048a246c48d02450d961b28122891f123c091436186c2048a1afc35f0245121e243812288c31184091446388c6048a22ec45d0245116e22d812288bf117c091435d86ba048a217c42f024510d621a81228cbb197409144338866048a093c1270245121624281228cc319d409146598cde048a1ebc3d7024510c6218812287c70f8c09146578cd2048a329c6530245194633981228c93198409143c98792048a1eac3d5024504ae09581228a9b199409143df8cb2048a1e9c66d02450ce61e98122866f15d453e43138ca219a41894333866624ba19ac3df02450cce1ca892f0a9a24bc19985e1126d0cce19c8337124a24bc19a8649111e086c428833312562a5c3bb87790ed61ef4653886f049224cc31f89c28c93179c4974339867224ba19bc92f066e0ce6407821d06710cde49783370a9b22944644337925e0cdc428821b0673179c4474337925e0cdc19a85e50a0a24743658123067224cc4f783dd12321824125882e8673178449b86cb02460cdc19c854d192219c43e08bad13e61cb44818a4d12311536495833706720cd436585e1024624dc6488c9d0f82240c396854d13e22462199cbaf0246142c3388bad19c627cc4818cdb066624622afc65b1475043e2878a2d021d0cce19c83350666127426c82b7177d131e28589ee863f07b456443138c92131a139c62d0c5609a435f4123824621643b3895e82eb196c13d82a082470c4c091831f1069048e4af85e712be0e54091889718ea17840fa8273062605d430689630bf6195c524890b0abe306428589f319c624f43cb894a8abf0c4c524890b04e617ec2af895d0a1627cc671893d1852252a2afc55f04e5195e13985fb0f8d0c4e40b8c6704e618344af80ad19261784514890b12ba30644b1831312b2157e2f2892d129505d64af877f127a1bbc485855f102e17940ba455f87521ca42af86568e5317e43d1850512b1157e3bf893d0abe1ca4377890b072a18f4139892d12c62b7410c87da8ddf1bbc524854d0b06195a3bfc2730bb20dec212895f0bca252c61b83ad1216292431e877f15de05e23bfc94b06de09cc2ec87b50f5e26f452c8385055e2ab416f8a290efd1cbe15b83850b9a1cba0dec1bd02d90c7e0918145063d1ca64ac83138296048a010c9a51336109401042c186260b0439483548fbb07f45f941238246257a3edc5ed112d1d462ec8abe8247048c3a846ed89661bb43b947c9893a2a9c612425b839a305a111c6ed0e8d04de16984dd0a7217ec5fb8569182e1ea45bb81c503a2267c12d83470445048e09181370f92257a1e7c039028e02141e747c999d61f6c2c1865704aa142c52485f9043223440f689b115020a843e480588fb7087440b413792be21dc0bc827312ba14e42ec8a8517ed048e13988770bb2257c091895d0a7204da326cc23144904de0bc85fb17ee18fc3d489c711d20e52091c95f0436216410e88170432234410282730b06142c33881ed026e2eb44f985f90752048c4ac83950bc20b345e685250a8a007c41a8125047e0a8425e864c82470864468821d102e257c3388bad043621642858ce312960dbc2fc83a9121607d413985d90a7e007c41a823f116a180409183948faf17644c647cf8bb227ea3e5c09f184d1e8e1ca82730bca29242fc894b121617840bc850b0f4624b44ae47c784e618f432b8a9b0f52267c4e3821915ba23a41048a628f2f0adc3cb465797fa195c03a896284e7) (ReplayFast.packedGroup 6 0x18fc4bb8365024617cc234429980fa21fc10b82470f0e32fa043c3b308ad01f614c8969010e09bc03e4087853225a42f989530bb22d642198255064609ec4bf869f0ea625dc56985cf028e0fb442386d30f7620f44d28c0b010d173e33085ce8ea7291c2d5469f92fe18f4320863f12ee173e2808365098316ec2de851d097910ce14c896900fb085c03e8ce4826f0ed409b430184aa09ec480897e853326b42ec881f0726173c2198299042e1a7c048863d060214fc24e844b027629bc3d4873d138e0e8c2608c908533095413d829912fd1a7e10b82a10ac301f405344338bda1a7c1c9853f095206342ec860d12fe273c4bb874f04f20c8c137829b15a60d9412889130866136424b88af0ac211a23a7c2170542289c053469f8c9219844bf89cf12ed173e1c982df0952063430683a907660ed448985cf12ee273c1804687854204ac12845cf8cc214341af86850b760bd42b0851d0d0d14461d7853f186505c6222812281470c5c40f851110c205c44308caf014600f40f0887f03da25dc2e7869f0d93329c3b98241137a2dec5ac40a3860200f413c80a302e2085a051c1ed007a070c051897d12ee2fc434fcce512d1186618b881f0a23089c46c43c584f20c8c01e8ad0873f160c47588ec83f714340fd431790c2001418b88d88713156c2a5800a86c3116c2148496862f01d4180c5ed12fd0a06097828081b30d8406c411186320444108c6b90ea507ee01c83e11071078e06180bf0f2d05d62f985ed02e9053e0c6814e82eb0014467807512ad04fe1b2849a81b30d9428840c7906621040ea883e816b109404ec5fb1869020e13c8388801f0acc2a08b10800b179c04e8089013a020c67289690bba28a424e800f122600144a9894506de335c09f8145063e21fc4bb8ca70ed202d413d826f12fe1a645ac40b59452020c6728969013a251466b814510fe003c489813f063e25dc65387690e7a00144a9836f142602d40488cd317fe0e7a04ec083013a2d64046808303ee33944b485dd001e244c514837b11e204fc0a2831f10fe18644bb409d810602743b140b5807204c41f080d8813b020c6728969001e244c514813f063e17b4120897712fe273c4be4083801e244c00289530012021404e8a35128a17b4508897f086e1d14481808312fa20f448280b38e7602c64de80af85120c1a007c5f305c228a4102816f018e024404e809f007a02bc1d480b3016a003c47c87f512a60b4c6728969093a136410885dd128a0f5c3b18139028a290c43f8511161a25fc225862f17aa1cfc3a1876b0e2a1c8c2568751197a0c5c262852f12fa15c4153824b04820f144188b5903f6030434f400f818e02bc05a80b3013e00f404e82e114520f8c0ba81e30162051c00783010e9d02c6063809f015e02cc05a81e3145200f40ba83e307ba0ea404880b1105e1b24108c2d315062ad20f1c03d0ce2078c10882a08333127426c8c94816302bc05980c7013e00f40ba83e3145206d44ab894d056e176c24e84d9095e1dc43b687390f5e1c74419823f04962d644aa86410fd902be06380b1015e0662417c96d193a259a058c0b1018d0666063809f007a02741708a29105e22dc2f387630332290a45bc0c7013e00f45868bd71452031c04f803d013a0244102816f11f21fd44a98bb70ec625fc1698139028e290c225862f12d2135439f8743093a2f542ee876b0e4612b465e84c50a3215c417881fb078920be063821501b10a0624d80dd15d106663b181470a21036604f803d013a28a447f88cb07a61924328897712fa25fc3b189cf0501031e5088437121602ec508843714520ea42f388f90fea254c2f6897f018e0f5c4a280d9042e054c0b8891711960a8451a896912ee18f41e9814b12fa04dc43f40d98bce254c06383d7128a0dbc2f6897f0fea23e41d48a2904aa0c8c137805b16b203644bb88a912d2052c0a38a3510fe335c0fb883d04061b8c37581b10e7222dc19940d9864607ac50884370cc220bc56c819901b20cc2063c5e70bda25fc4a982e114520f9c64e838b17ba02240428977028a051c509887f12d2095413c826f0532119c063897d157619ac51c490b82e600cc19182168d931b244a4447d93c226a4489433180920cc423e474580720f8405d430186021d1247fc8ff0541240e0ea88f091ff2e8c01e48f38cc225da478cbdd128923b65ac897d199a29b2475c97f0c7e25f218bc31b062e0b9a08fc12f023e016246ac12f06c2048a468c497092a0d7c1f5447d86060d7424b810308d1018e031811508f9018e031847c837b07b418f866b0b6a00e452181bc80c7018c23c48cb8cc204c415048c98bba080a33cc66113cd048627781330cf204841af80590af6059c45cc4d3116b17bc16d482f8cc220ba457c5bd0b7213d42b182d317623092451c50d06be0bf244dc1671481225e218861c8fb317543ec47e58e4a267425982c10b3118862b4899f0cee16c456b84ca849f063412745cf84f2028c10b44618242118409141ef83de0ca20d7c1af0a45104e21a861c87fb143c19a85f88027271c0d885fb0c7e14d40e684e516e62df46308b2716b60c742598b490b9e173402e8b430026039c5f687e50c4221dc209862907f9223e01e82a090f706c419948778182030c3f9486f8202125242ec3c7092107660ec85b890b30484428c13300b1))))) (q (q (q (ReplayFast.packedGroup 6 0x21e443685e510ea19b444081178862214a078c5e51a3d028e079887f014603c42f0888315ea01d452485f919c62c6c435886d07ba21d468f824105a621cc1b7808110d227c443c81fd0c0e1cb424e85db0e3d03c643f80a301e6220408d80f110d6178444186410bf604dc43989f307ba17943c8867110ea045c43e844b007214c42b484d713920d0c17d41378bc2220c2ea84a9082e04dc43e84990ce221b46818ce3076e21d41b7844b070e0df209bc4170bf619042ea85310c1e1ebc3b68bf4823721e4079887f0bca21d444080a30bb205e403a886b023627cc0ea88728237179443a81790896190416f81170bee0f3c01c8aad10e60bec157841706de0eac1a18bc2822f19c432d8d1f1105028e43f83e30bf20f7c32880a281e303c443f40f3872a21fa078c075016b178444140a3910601d443540818a9e13f41668bcc8027175433287a90f6a1ebc36d876d002501be31f8752809b010c02081fd066500a6014823307ea0fec5cc40298de606c436f87a907e6185a00ac5ed10c20c5c65780a30c3200a4040894502c2059440f897f016a0054280804d042604dc03780f30be603c2079c31316aa072421c836880df04dc280897f0be603c418982a100de0722078c97d103e254c043833e809b14040408945059203c4191803706c6013417e83c305bd03c60408945059214040b285f305be26ec0b9854f166e0bdc4be83390b52046c150401592fe25140b281530fea23e44b485dd01e625f4189824b0492090441e887f16b2181c14486e30dd604f43488015122614340c58329039201f4150805906b6042c07b80f1157630443dc861d0a2e101c06880cf019b010c0e040158bba0a24374899d0dd61a4437181b103ee127426c8689002a286c297831b10ee08d4119819104aa2be406640f3893a25fc0b28117122607bc32080f3014e0c520f7c66110b2084c15041178316045c09bc66110b20a8208bc97f026e045c41e418b86460a740f74117822e25fa09bc641047e091c5ac8c5f10fd046e40f811b107a045e04389ac81e7244c1de810b17fe274205ac861062e32bc05186190052054c0b28081016a25f44bb897f01e6130c40f40f382ca084c03e40b592ee25fc4a2881f0bb217ec31f80b504de02744b4823d10fe14e430887a9138e03cc59489130a0e0b242f9895305be112c42c83390542260c24582f481e718fc3fa88f9026e26b205ac5d916b22c1c4bf8977013a25a431f85ab1971027661c86648103207c040897d013a25dc2f6897f11d602d41d789ac816b02d441e8247031621fa04ec37b02ca0274586811b011d0276040897d01e6198420b881f077218f404e897e81e725fc040897d103e059407983b901f3105c320809c81e72164150832304de173c0f78b5912d2244c0fb821681030dec125808e80fb0f4c19e8729054100a630c80a3195e0c5c40f886100fa251451a808104de2d6407980f9022e25a401489130a0e0f12014c8610146186418b8caf00fa251451a80810646207c079825504f609bc5ac80f9022e25a40a5887f00b607dc4bf87f511f2080c37186eb049606c441e833300860ae40148680822f25dc5a8888a81f309bc5ac81f706460cc45698969042e244a079c26f16b207dc13d832304aa25f407989130776045c07c8969042f127426c8be081f3173c34f80f8822f25f44bf860712ee23ac3a98117059621fa079c26f064609ec1e28ad30a0e0e7c4bb40a789b204ea040c81f042e02442f985ed12a625fc1d7836f010208f45ac8607049225f455e8247107a2abc6198aa10e62149431e863f0e7a25dc55a86850b1902062f9895306de207c1d78081014e03cc20380b318fd0a7e5828b588383011443b40a78bda25fc4be85fb042e024440f85f312a62af443f836f075e020405382a10c7a19844558977107a062e29c823f14da2d62053c87f12fa207c4a983af014e04ac14f8009107a094461985110476149429c89690a4226d44bb40f38be617b410b881f060203cc0538241053e18740c58b550e9d062e5ac800910fe25dc5a889690712152c202818b0afe119c0e08850853313b44b4407d90c218640518caf062e207c03e897d0532085c40f85f30ac20c062f6897f05420c4c18083d2867b04cc1e982a086630c4c1d9429992fa1fd447c8255064609ec137805b12fe2d6414c833106262b4c1258913107a092443f833d12d20ece280854f097216f219ec1f7093a177426c8203002a21ec371433184f625fc180c4c312ed0a661378b5903ee09ec4bf86070646095409983d30862092c124887f053205ec180897716a225a425b889686030d9424d807307820cc214cc43112fe01ac01b849b092e244c1d483c1088a254c44b852501b225dc5aa89690bba283c34440d985a615a431987c10f7e1cb439183ed073901f64308619014632bc18b807d10fe0a6412a8279064609ec13b826f12fe0c0419e8133053a036424b849b07820ce44a9846912260c342c083b287db173433143b38296066c4b481d90cda25da06cc4b90296036219ec87f0766107c19e43b392fe19041d98b58860309bc5ac827b12fe21fc12a840707160c0432083b3961e1ea44e389ab13590c06203827b12fe17ec1378b59064609e412a842f084e04cc3dc83b3161e1ea44e383010c5a25dc2b1866106ca2bc21d9c97f0c7a) (q (ReplayFast.packedGroup 6 0x2542f085ce812b0a4c04a8643103a1acc2b2883a847b2544459889c8403177c2128a5106fd025614985e512a208045ac823d18e631543288095010e08fc41d4095847a31542e985e512a21944225829318e617642f38095103a1acc1ca883b05be19b416287a912221cf416983b1074508f62f3889d0ba608045ac81f5072a190c40e83dd149208f4120881b1222028c4bc8ae112ce283c3a842018d8619ea03dc20101820ddc03d874707411b0e36181788dbf097c077868e8d87098c10e80a08d672074002889d047e2d6435980a10bc22bea359c23f16b2092c4bc881d000a22743618c550d661942361c23f16b2092c4bc881d000a227452489110d860f8c35981788d87206c2fc896709aa13e415b849d0ef51ace32085df03ea2b2c3f6469f87c61a060918495064a0daa2b2c8d70bbe25dc2b28681113a07d41ac8acb0cd90d662b289770d3e0d641cd890512ce254438e83d10d650d66398873d0bca254422583590bca25445248395149a2442359c9110bf2143c1ac469f82f225da340c5e712ed19b663988e518a915964bb85e712ee19441f1889d0aca259c40d83588acb227432883e30bf2159424e83591492244415b865107c617e444e81f509aa286a2b2c4f906b10e6e4bb86810aca31cc336881d0bca254448283e30735159634089770d3e207455785648d3f10942ef869f0bca2544482829507c6244428185f88d3f2f142b24681914a25da33ac22711ae1cec057c9bd0bbe02ba336c9770c87179c621439b8bce206c1cd45658bca2542263c74b14c5122e20c844b09150f3e28383ce828b05140514175910e05d442443cd86be13fc2de43c9886e0a82007c345001d0e0e627839c849307345d341e983fa07a20e4c4590929025e40f83cd0a9a092419a83c907aa203440a88130482201c2ef80970c3a101c5288294812f131c40c8241100e09241ea88130792205419a880d0752072440e855b0a9633841f788fb0bbe025c0adc6e30511025e1ca82d30bbe0dbc3e2873d133e0e8404b815b14a20e0a263c31704920f541e48815066a20340e4881d1262204a124c54d0bce20140e4881d0482092440380a3072a2d4440c881b043620020e4c6570cc6208c03a8809039209245aa824b0ac9100e0fb8a0e8393207c26386430a8e198c41180751012195c33a866d1002100c28581ed00ae072233ac4f1066d131e331882300ea2024244881f098e19ce400866d8bce1fda334c5011799198e30f865d82f2207a321c429086a33822a9c553014518c64b5850510c506962cc81a50b211866203829482331a94361811887ef137c2b4834d06a60d24322873d133e271c0d582eb17de18c431581570b8e172430187ef098a1ae41fb8b9685d7137c2b4834d06a60d24225844f0f8e128c4268b8f0cd10b9e1758b6d05cd04a65aa81291a5a014a2e9c8171285173e4bd807514cd16364b6807511a516261af86748aff17542fd853f0c2d15862ba88b8849b093405141498292028a156c00d00160ab2290ccd71079146e2f2817900ea233a288c4f90a1632744bc44b787260b7c2f382930ce2194432d8c731302327448a84b7015a0b1e28783e5155a00e416382fb06da04b425cca8f198112de48a850f096e02b41f28a02896f24542f38393015a0b161ec850f155a00e416282fb06da04b40428cc089172f3c482446d839a30ba22bc21b16310c5618a80a2889b17e423e83dd1492237c483414b8296028a0a9c53102a511262dd832708670da425c805100d605b6521816c87f7128c28d43f7889a34121fac35f0cba12421f9c1fd04c629821f6c2d3150627c21efc4170bae183a1e2c5e7077b02b465043bb8e8211e42e18bea81ef03dc15040fd81fa028a0f3c1e701450ee621c879e8767179c650439f847a028a1c4c04f023a23721c3c5350487090c05143638e021a3a1adc64516f10cfe2ef88ee848f091c051431b907a20dc18d8178866314d418b431b863620fc1988395067e1794419433f95321ddc3b58ca7062d0cc6416810f01590c6e18d8178865308743ff431b83ee19943da89bd11910c5e12480a2862b08f412488be85870a8c3fe82c286271cf41ba81e907ee21c2180c52f0a821ae20d5c449176906a60d581a885fb28a444f42dd8c0e08cc0ff88768597337c1b4429d83a229c214bc3d90d6508d640980ad148907be0f7824b1199085e2f28d2484272c5c40f41ef8496094a0e9c82f1299070600a889e832300f4564418b88da16420b9c339101d029605282dc80cb164c032859082e30ae43f941658cc21a12032c06503ad008e32f802310b2125a0b0c4df15f9054e2fd85891735028e43f80a3043a2c6a09ec50314750246048877d184e02ec396806b02e2293209bc4f70bf1046e27082d302b20dbc1be87310e6e1cf44cf82970e2a2b3c264809705ce0ba425284a3068a00ac3f940f3885a214a078c5690c7e17ec16984cb17c6095413482a1038619ca051c0a3100502d62fd8a9b0f621c943d489c7133e14c42b4849d17e22f9c5bc8b2103a61f1a051c87f0146210c10d8b1a814721fc05a80f310fe028c2828879093a143c436850b10fa135403a856910d603c40988651023621cc68185db026e220429885fb0c7e1f6432181c3152904de2ed800510ce127412085e510d221d40fe860706de174a08dc65107c6) (ReplayFast.packedGroup 6 0x215c1ca82c516521eec4d282eb0a7217644728a8c85d7126466142c5872a137c2b487e311ce1d04162849919861ea43d8899f0e4a0bac2c842c58fc6239c3a085370a52325c2ec82c511ca0ca2162c4df0ad21ea43d8899f0e4a0bac2cb418b803e1d0418785fb000a02541ca85690932062c29c82c50f52271c2f286c301f90b162ec8aee8317007c04a8cc3072a007c04a87410f521ec44e38725041e2f9c2f28395000a007c16f82c51211054e2b485fb0a6212742ea84d702a612ac3b4876d138e1ebc3c6862b0316183a0a9c4ad09ae175424e85310ad217ec15184990c1e2dc43d487b10f6611c400d899f138e1c943b0815300aa131431588e9035616444ea82d508ea1c045a544ad8baa14c42fd8be70f1626943078499883e0ca2123c2470235110629c814a864f14c419341c98852072221fc0390c850fb601c83c98a1a190a1a0c5e7002908fe11f811a8653022408d41158496046a071cbd90906038c08a43278bb21094221431b8762296a166c1cd19e10936126811a825704ac08d42a786ea1e5a11cc1331069087e1e98896841f17ec3b341cf8ca6225a08dc11b107906e6330858881232e8404881608313175431f88c08237046c41285e70436209a09dc5290681046e0c48395023620dc00f883b063620a409d839f0a6a05e432883fd105a17944198a990eee1dac344413b82f204ec00f83950bca1e6a09dc395003e06e43a0850f023620ec18d8829106e04ec420855f015904ee26b849d02760e7a0dcc11b003e20ec18d8829048220fa08dc11b03132294415411b8a0a1784420811b107e27bc2f3882703120f8c1944189803e0e542f2879b02731aec056411b8bc2210408d85e7104d046e0a580751056007c41d85fb0c7e14e42ec8bf7043a1ea43ff89c7072a1794594883308960f8c328881a81bf25ac4a6893f03aa25b2063c5750cf102061ae8550803f02042f3801f1926328205cc21d10190206040801f19262002040cb1d003f160c153801f09fa17842c18671093227cc2e983950bce17e404083a907c605e41668bcd0a8a02e4063830901be04e443188a1171624543fc88fd16ae13840ac844b05a60fbc52687430e2a1c8c55c84cb099215c42b785c10d521e5c39082b1023504e62f0801f09fa19c424c83950bce17e41f182cd017227cc0bc85e50b06174c0ea81078e8e2252063c01f09fa19c44f984990bc20e541668bcd0a8a05e42fc83e30102179c2f285830ba6031c1b48051009e0f242338291047e08e421f84050dfe075462440c78bc2007c27e867109320e542fc83e3059a27cc5e685450cda05e42f280810b06174c26085bb020e049425e81b9018e177c128823b017a295c35b869114b21ecc48288e5171502e60f68433098216ec21b80b914b9007e00f850b027208142f0858302f201d4533867109321e9c0f683e303120f241ca843703da1d2c260803306d20c1425e83268313007c33887a707c607b424c850b027208140c482a10172226c52e84488313007c33887a707c607b424c850b027208140df84490729007e09c85e10b06007c24c8a6700ea21942c18499043d007e09c85e10b06007c3388440803f04e41028c9f003e2d6410784f1031204e42c18ae10d6a073c123817904c6190426687ed0f5e296410d884f0e3a20920e7c5830c0205e41318641099a086c20b884f076e073a00fc20f09e2062409c8583047e0e7c1f685d3040a327c10d884f10c620941db853f003d0fb6278839f041e04e44f9839509aa07d457082030dd226742d7849d095a14fc35a420f89e204e405583ed041e05e41318c8287db04e41f685af8436216a1f6c58309e2174c2f283950272086c1f644f1827217842c18440843f087c5334189827217842c181890883299c03a821f10c906261f18139040a02ac2f081310bf213c40c488cb04aa083c2d783651602048c24d823f04820ffc4c88441097a2c0a2d7c3e30bf2062446581310b5e04e41028c270566179405442b3807e2a3a09cc583027219641f18bad05661e9c2fc84d509e206244658255099a1d4c09c83e30cb22eb415981310f4e17e40c488cb0b5e17841b2812309360ffc2f284688ea70c8c1388899111a221427645af809e03fc613418982620c242d78389024504e61ca858302720acc33884990bce226444688450f4e0f741e881890ba50fb6618884e8567160c153c8a514cd04e62c1817900ea299c09c8221073e12642f38899111a127412088a10c82029a09cc583027219c41128a66827305bc5d681790bce17943038899111a1f3444a849d0f020b4c1d8844b07da224c04281f70bba286c101875707060acc15d89bd02720a9c2b78ae48aaf155c44b474f89c22eaa28cc49d09b6281c16986e1098a055428c82a68e9705b40bd47478436215a3a0c64102f11ca610d871e8983130415047279926005238fc09510bd0cae006832a871f0e3c5e846c386b62d7c44a46b38e4e2dba195c00b06551a1e2ea84ae8657089c3b2428186560cbc1c8418d831a1a1a0ecc18d0501028e0ec80a283e706340f9414d831a0532313c627014519b645d80a283cb07940514643831a28120cbc197014501260c68048833b067405141e183c2028a0c3c18d030d05460c6815084a3063412845498a92028a2abc5570145066e0cd80a28b9f0f2c24a409592ee))) (q (q (ReplayFast.packedGroup 6 0x7c26e80b5080e109408d81270112194440d85e70bca126c24a8343088a0e2423489c9060614e41b5839f03c9022601280b5084a046c0938407061e01d43ea88c309ba15a431f85d70bf6179c28d888706de0b4c04488f7109211142208cf9092502d626e830f0ad218fc01285d70bf601d42f380b511861f5428d888705a6022442484410c1e1ea433b820b0b61022616985690c7e238404440b5861e18fc01285d70bf6040432881310bca179c00f869f0246013c0358bc8816312c408d408986de15a431f85d70bf607d40b087770ef2269436e87bd16ba128c13940698bae080a030c395004a015c18785e5003e01a400f874101120dec66d84170bae17ec03a856912720d3464e84dd0a7214dc29489dd11ce1f8c22780b113b202d43d487b1138e1c9447485970346325c03081d6816b1d0457740b18bf62faa044c37b19b6244448487350b0d01a60ea895080af009400f830f0112015c03485e70bca0e545d980b5036a199c40d80b0816b199c00f8359022902c610d8091909e327442b406980ae0c3c03a832d041e0e5202bc089061e01d42a680570b1a17e4282861480af02242a68025003e0c3c09885e70bca0e5402b80950482206c5ac890d113225343038263075a0364222869f16022a0202bc131003e0c5c048805701522a3c03482b280af015c07f81f300f902460988c27017601a6028806900fa09045804089804a0c3c03a801f12f2236c4b58915072a13742b480890ca204c42f285e70bf2206c4aa88a10c620b4c0ac809081130c3c00f8979072a01be48a8c9d171500fe48a8c9d12a9009603782e101120f74012816f003e0c3c05a803f0bce17941ca821b176501be04483dd004a01bc00f80b1016a085c48a896b0592140c2b987910bf20a0417a82f90956194210bc3dd13de179c642850303a7086c44640b1872a009410d80b1003e19ea058c30f00ea009410d80b1022f179c44340b180de2e342ee833117ea02c43b94089874a0096037830f00ea007c38f8025128e319446688550bca0e54087893b120e32741f18811103624fc54c87770ed6022418b4025861e01d4129830f07ba007c38f802513de0c5c12085e70bca0e545ac85690c0e045c422885704c6074c281885b0bba12746538769133e271c34c8a97073218ca0e9c3dd003e1c7c187884f193a00fa08bc3dd072a199c2f2801f021e206c08b8b51036b074c4864025861e01bc1ee801f0e3e218c0028395114215a40da83150c0e098c10b85e513e629244aa8631122a144454c808502621de466087bd004a1a7a10bc39500de03c20dac863072a03c44318395003e1c7c2f289f3149225543188b751229062e524891481e312dc5c5406f861e01bc1ee83e3003e0f94483894307a206d464e839480df0c3c03a844300de233418780750bb218fc2fd80f111a614c433287a90f6a1ebc3d8899f138e26f43b68725067601d43ea83950ad2127426b8b2911d2329c0d4815381da0192078c30f00ea17643ea88c30c7e17ec38288490bce0e541e788870ad2146c46384dd05a611045fb8b770f520d441a3899f138e091413940b5861e029e03a825280df0c3c03784430c7e17ec00f86510262176405385e70bca02d41ca8a49010a330434f844516521eec4d28613080e0e44626849a814f03c403786510bf20c3c221863f10aa292440d84f9120e24fc37e849d16b2029c1cf40f180de19442fc8131061e110c0b780b502a60e5448388e30fbe17e426a85e70bca224c49d815901e1054e18784f70a06273c49f40b58bb219442fc84d502620c3c31f85fb0bce17941ca8569007e02d4179849b0246101c080c44514022ca205ac5d9026218fc54780bb0152040407f849502460a84203834303862bbc4e68596807f19442f285e70262007c042803f017602a402783890d3d00fe01f804f00d6126c091842708d101be00f806f016a179c1158395061e1d040a9818b0bce17e42f28217058a253210bc30f003e140c5d982c50e8d083e03a88c7193a146a0c5c741061e01d41ca818b0bf2054c28288d2816b01bc00f8741061e250c2fc820f16b202d442a881b09f21bf449f40b580de0c3c1078b590bf20e5426a801f12861f7c3a080b5127e140c10b420f80ea23342fc84d50bb2007c4a1839f0a722fdc3d7876d0112215412d83948113007c4a1881b09f2329c49f406f861e183400f846b011201d4628806f16b20e542ec820f11ca08fa107c7410f52271c107847480df0224306801f08d612642ec830f00ea31443a08395061e001444982630dfa01bc0a5893e893302242844217842e241a23ac5e5127502260448443803e0bae2f3822b913a007c394408981120c3c3a08153072902862ea844281131794306801f08d6062c24c8741061e17ec03a80ab0456112c162871f11ea1fc40508967072a0b7c044811b08ea0b24175891088eb0e5400f8475122215cc281828105ea0be4255c06b06d911d600f87f111ea1c7c22587410bf601d4175c4e107620b4c45685710ade0bac3178acf01d227441dd810d08e30d143cb42eb89c222b42b7857105a60ec422585fb0e7e1d0c39e89bf134a1c5439187590f7a2ae423c8055068a1e5c35283750d5e1bec061826d11ca05645de42c58e820c3c2fd85d90932184c3a0830f0f52271c107839484571d042fd80750456) (ReplayFast.packedGroup 6 0x10c41eb82aa8033007c02f801908b6304200cc06d0032195c01186ef01a901b630d805f8202007c083801901d204c400f81010cae0d8402f8657003201b4074801f16aa008c2c48463061201642dc85bd0af218e4540851481d300640e78657003e03d408b806d10b2047c01180e908c60c240b28860823f045c32b801900da21641b08101003e017a08bc101003e041e1ae89d708521ee207ac2290cc503a600f80230936117c1f5406d83be2c2200cc65701ca040400c800b001a007c3b14019803210a44eb40198032195c00f8c1108b610a435f83f509222514489834301d20eb407a40198202007c00c845b00da15543dc406d803212144eb40198752007c00c834306be122403683d71312251407ac65716aa17a400f861d01d214941698969093a13642ed82b71621035631d80d38b3e1872036c01f11b217ac00c835d02020cac32b848906ca123400f88d1039e155c55d859f0c760a1c06a824e8033195c08385ed0202006424b8361086a01b200cc0190cae18ec083857d0bda047c0fc86628033041c00c86570202089c04b812f092e0d8421a80d30bda2662069c28500db086451940198202195c00f8019128a10c40e783d7092e155407a813501a607bc55d832a8033040400f80190852017e21a87b88033195c2f4801f020e089c04b83e113120a2c14383a916aa125c036828f024e18d42dc819f023603a42dd852509aa25a4169836f003e160c2ed849d056e1a344538b1316220064211805f113e02641414107803e2362080c6570aee151c083861d022e122408041178aee195c083863b022e08e418541178bda043e00f889f003e086446c41078bda118c32b85770a8e041c2dc830903ba3082083c547090e275a080c6570a8e16e40d7863b0a4608dc0cb80f18282061a074c01f0bd6254a072c435158d037e2f08024815f01d446c409190c2022600f871e80df0c2446540678bda0c3a02bc5e9061d015615b85dd0406286c37585cd0e722fe201fc51f1451009600f803f00aa02542548151061e009401f801f00ea235c2b28246807f0e54187802500aa00fc02b806716b22d442a6831700ea179446785e71152221c463821b14922122033c03f00ae1534187802500aa176c03a838717ea1da44cf85e50482233c54c88c71492293a02bc30f00aa00fc01280570c06181c3028b59070e090c322856909ae329c2638a210c8e2a2c3b4801b038a07441a4873d133e271c54b82a5093e1ae43f087e70e0e03a416a83ab14d5015e03a80570f76266c3b58ca700ce241412640678bca0c5c46740578ad20d6c02b85e50fc5015e32285690c5a18ac22781ab06b601d42ed80570a4e14cc1c3853516b207dc1318b4300de02243b4876d133e019c3c68a97038e1e845c74089889e19142b484d7093a176c257819905462e3c0e387e10ee901be18b817480af19142b4862b089e18b41ad805709ae12743b4876d133e1e3454b81a917ce1ccc16a835306c5015e2ed8bf4807f0154012830f00ea015c322803f0bf614c41ef87a90f5e1ec44cf89c70eda1c941ca849d09ae15a46538997140e2ca447487330b26113c0d4835303ad00fe187805700c60e5401f80890a1e01ba01fc3e507a200fa044c07511b603c42fc406390c6086c5c64057861e009402a807500ae018c46d839f16b202241ca886303ee181c2ed849d043622842f9895506de17d41444089861e009402a807500c6236c02b8651073e2d640fb83e30bf213541fe84f909da2452031c05700c6194402a83e30bf2009412384d5064d018e1878075022e015418786650f6a26f401285db1389015e02a830f00ae01864e7839480af0e54187807511b6194401280550a6a15a42ed85e70bca22844aa89a30f0a062c431405580ae292c1f183d107ca0ea4012830f00ea007c05580610fe224444a88565072a0b4c225811b13e21cf44df87590f7a092c4bc85fb0e82105c629805500c5018603080570112292c1f1830f004a0f941ca83170ad20734048847d0f4202bc3ca4091993a115a044c061004a177c02b83d107c60f941878395007e105c2b4864507522bbc0ea87b10f6611f447387e30e4a1d845f387a102763002030c05707a20f8c1f2801f00c224344a6882f072901861f1830f003e1c7c32280250bbe292c1e883e5072a15a404880050a0a2ecc0fa85f7029601841208b590c0e2cc4361406187c60f441f28061193a113448a406188fa255429c893880af0c3c03a801f00ae01842c68503011204f423585e70f22037c424803905f6123c547825c81bf0c3c03a8c1e8113140c0728a3a80c3015c030865114760ff428185e7193d0186187802500ae018404480de81ff112c1d585690c8a2414245810d0e62296408489c70eba0d6c539841504d21fba06fc5e711321794012837b01be086c087885a8113007c28185e5072a179c3c886bb058e33a42b48107082e17ec2ef86450b0e0dbc1d5844b14b22774504837c80c301d400f89670a06179451d895118e607545fe4057803e0bac1ca830f00ae18fc03085fb004a15a404485e500ea234c00f86510bf2144c00289eb121a25341b783ad05a623dc222869f016b00cc25c4089804a02d404483ad0a3602d40128089075a194440d85e70bca041a05ac30f00ea231c328881b0bce074c4274089861e15a431f85fb004a)) (q (ReplayFast.packedGroup 6 0x5204fc0490339014e330813100320c8c1b2812307fe037457983d702621984124832304f20d9409180358be6096a006c01f10c2003411288d8801b007c430800d043604c4083801f003225f42928407113e00d412483230bf60d94029812307520f5c1e589451882254a029c019006a09bc1ff81d30077067c06e4035820e04c400c801f12fa0cbc20388cb00de079c2d6809f006a0ffc12981cf0bf600fc4b44035824604141eb80d708022bca006c01f0425002e02b866b00a613cc005800d1452071c4f38034801b002c02984f30cd6003418482830b76016451484f3006a059c26982ed03ad00d600f8cf2801b003407d801f006a28a467940358cd6007c51489b10ab9002e006866b01a615d4006811500a613cc00c866b030e15542d0803502c2063c07b84cf07860e340b482f70016303c01d804f04d103de1558169181e17bc13480fb01ed063e01a81870b4215542bd8575001a045418b80530cd60f6c21b804905561e6402c80fb0541058601a805309e6133c0b083db17210586514801f0ab900d6029801f006a28a40b084d1063e15720b0c053006a061c2d08555001a0a0418b84f30032007c60e843f031d00d600f81870b4215542bd800d0502014c27980190cd607242678b3f009e10dc01a816100e507262678c1d031e10dc25a8cf2831f17bc1f44187801a128202ac2290345003602984f30cd6186c00681df00a900360c783170482007c006818703922242006c18f085a10e400f800d0f5628a444f801f19e9063e08a82410032007c4a28b5903ee05d619f81298bde254a05ecb5903ee0cfa017c02f03961e72029c66b0252014c00c801f0b0623e43fa8969122617741208317022a2d640fb817509aa049c43082fd0f5622440c7861d0a4a080c1f782630c0e1b8c37481b1138e1b5c1f98233009a07fc0c0817d017a030405f81950fd62aec222863316ca0d2c20e86aa831f007c3d5824116b2098c0f681f70c0e0c5c08a85dd0fea23e400c866b038e1ee42da83110ac6080c37186e90362271c1f98233009a07fc319818102fa03040618877109a1fac34541758cd604a400f896912260bf41208b5903ee0c5c08a85dd003e1fd447c8019004f080c13186070dc61bac37481b1133a0fcc11981ff164e05f406080bf01861fac2598541031e0aa414280270f3904a600c81290a9e13ac544857502e902ce1448b5880a7160c0d98053003e2512029c01f0cd6014c66e896900320454059871c850b1a843cb830116c50a0e2798bb8850319ac5aa403785f20bd401b836c82a715a43d487b1133e271c39289871652054c474427f8ac6096213eccab01be202213dc2390b71032e3228480811b032c04640498196012208dc42b0235036e06d811a81bb037408d4125824a046a13ac43b0235035e06b811a84e7187c14842698c3e119a12ec61f0b01096e30f846884b318ec187425388c60c3a128c649061d093e13f830e849b09f4187424b84ea0c3a124c27b061d090e31b830e847715f418742398aee0c3a11bc579061d08ae31c830e842f197c187420f8caa0c3a105c65b061d07ee2f5830e82230fc408841f9940e1f1a014c5ff005107ce2eb872e83df137c23640938756122a03dc09300f500862eb802083cb0ebc619407789ca0922001c0770005022e04a808a832f0c5c0cb41e3877a32920b2c1ed02c907761f088d483af13d444d41d3803e15620e7c01f19cd00962f680248393151c3d641c7803e30420ddc5d3032f065c46641b58a96148a0d9c913003e24420d7c7f5003e1fc20d1c81f003e2072068c8f9003e23d2067c01f1659033647c87f5080e224406780d10a2e03320cfc0cb04a10666036881e832f01d418785e11289062e0b9833905920d7c27f8c2b14f20964156417b807207b41e44175859616ca0b0c2d105ed05662bd81bb09a505465148cce8283007c125811b0cea0e6a09ec953027717cc667413584762d62093c4e9003e244c2738968823f106408a4117964e1fca011c8970ab6152c01140a588b202942024107803e03562c18661015e32d2047c4590b9d01562bd85b48033006406a8055011d040622c885c8033092c00c405582020f2c32b8055085200642c4801f01aa28d45aa896912a6244c4a284bf0e760a7c12080188203007c32b805508522d5400c80d5026216240e48a3512d2254c4898945016612fa06ac0190cae01542148b5501aa16241eb80f281eb13d41af81fb007216ec268817a81d305fc0c087f280330064187801f015d039645a82ce80ab0064187801f015e195c00f805509aa304407281ed01d216f4489835d0f721eac10f84d9020e25a2072c01f1822015432b88610202045c4b484e7122603d407287b8822f015426a8657003e2d5454484310f7203d43c7410189aa006432b801f09b632044b4835f079a09045aa81b306122d64203843114f207dc4a28a35055e080c375873906fe0e141d4836f08c2254a02ac24b00aa046a07ac65701e9015632b80550a8e087c00f894502020054430889f0f5603a40fa89130532041e2a383050cd104060658547043e05bc18b814d011903d61af84f3066d03a60f6868480ab195c00f87b9086a2d54120896916b207dc06a81310b121dfc48983a907ae01544a240d5812e01b600f822904261c9c652405f846208cc0be81e28047) (ReplayFast.packedGroup 6 0xa60038075065a01b438f802904f6043c04481c103ea024400a81070256157406e852115da06e437586e903661ce44ce8751097e13d40b189530ac20f2c047877f0f7101b6014827b000e02240e081f5021e19043264029800e01d408a832c800f001c072802902ee032408781d3045201b407e841f0a6226cc66140a18156078c446406d815601b438f4007800e043c072802902ee032409981a309ca14c40508246800f074c32e800702ee039401480c9021e0304014817701fa0324072841f05de043a060c0890e3e02440e08015042e079c1cf8b59018204b421b811d053608ec12c818309aa13d4286819b0a4a16e41b4830303f611920cdc49d0c02107c1414183833616d2060c217073e2d640fa81e7035e034420f85d50542095407d805b0066071c26a84f50a1a12740d982850a5a14f4643849d0c0217540d8899f0fba08cc11880c1018602fc0c1879706f2057437042858c020a0e2ea8ab2800f0394064810f0506200440f800703450a0e014817701fa0394064810f005205dc141871f0a6232ea141c583003e085c0f38091002a26e448980390a1a015c0cd874b047616d20e3c2430336071a072c0e500520c5c0bb41d38052074a13dc97d003e25e2134ca290ab9094e033855c83bb007c2b281ba800f001c0ee40298052015a0f0c3fb0ef20912014c2530052086c11481e084a700a40bc820a849731e4406420b802a1572099c0df03ad00a6014817903ad01e62ee841914d2174409940298192043c0148ca70eda1ebc03c8207041608de06f897c841705dc01486c9021d01e6087825302ed00a6087820b02ee03240d980d1035e0244044871f09b207040f68217005201e44be853f0143107c0504079821e177406481f502ee07b410b802914d225141058079184a1494125861d03fa0e4c1c580b483fb07ec4a94079821e1774138402983ea13642ee849d024a0454150897d047e095429f875116b200a43b4876d0c0206c43ee87af046208cc3eb8617030201e420b847708361a0c0fe86ac8417082c11b41d78436075a05ac005025a02d2105c10f02de09a438f8177000a082c44f85dd194e09c60fa8a0e84d305ec0bb420b84162922129cb51016108360f682170a1a090c15041fd933e1b8439e81b1093a0b4c00781fd0626083410483a1074617241bb847304622c4415d80e8849b01141a283208497187421c889106d209ea121ca550e950786033880483bb02b44064133876e229a097c89f003e2272064c177021e032411b824116b20c5c00c809516a2015a064c0c901cb05e44be40db82660f5c05a40c9819208dc0b780e48193036c11b816f021e05dc0bc81c104a2207c09882a103c207b404a81f500ae032465340db846e05bc0bc8015194a036a072c179002a329206dc17704962d6407d8133046e093c0b7810f048605e400a8251103e07740728953049a02d41eb894501b6043c489836f02de07040bb824b16b207f430085d5048e14fc3e4805681cb043c0bb8237048605e407d825103ba244c1258b590c0217541e5812f0d960254666840701ba185c3d78a590eda07cc07288f08487019c12181791949090e11b817704a60944121888f0262197206dc1c9016a0f5c1f1894501b6244a126c133075202d432e4249885e1dfa11bc1790457075c0bc8cf4844f08442b281a28423139419341d98652207a0ebc067113d074e12381768397094c24a417782ee05c4113865c82ef05dc0b780df002a10f20e4cbc70e8904be0978834838f08dc313417782ee06760bc8860831f043c2ed812703660adc3608686830f025c4104177844a05c613e88d882db1f2c137806e813f0f5c04f41678ca20ff2054c2530151058601c83e1029f2a3c0464145884601141588319068e2964190407b876a0b4c03d836f0dc61bac4c786990e720fec252860b13fe0c640b84123885204c4047410f821e25a42f38898821f25a410e80df1031035606a849a820b08ac24b41038262198409140f784a204c401980fb02ee0a8207ac97712d2138c48940e5833e051206ac00d024616e41ff825b0455034e041806e813f232c0cf827106ca076202cc8cb033e012413883650b9500ee04c8210801b00ec2cf85a10a3a16742cd80d3001a0cbc00f855d087a232c0df80d50f72046c4898059013e172a02cc01f003225f40df81310b3e167413880590206048c1d483d7033e154c5ac894512d2036e15b820081af06fc12e874b006603ea06ac31f007205b407a403b803e034c2ae800d00320cbc01d843d03da232c292897d113e1ee42ec81f5084e046c4a280d50bf62b2c3e740d58032092c07d819f06ca06742e5403b81a6007c2ae8545001a034c06b8549061a035401d85a30b4e1694069800d065e101c00c801f021e232c09880e507ae2bcc06d8ad901ee03ee127824d00b10396098812303b2040c02c80f7049900ee00685490032039433081ed119616ec1b28271007503de4be891312d215fc3b7875081cb034c08740d7803e03dc07280d681ef14341af866113bd03961f08039071e228a06bcca9103d035600f80d501ee152406b800d09ea015c07d835f01ca053a07dc4f5003e16ec0f680ae81ef035c00c832f1919035e00684f5065e006400f85530a8a015c057866103da048415085bb06ca09c40cf811b0f71034e006816f003e)))) (q (q (ReplayFast.packedGroup 6 0xe542f28bf51342255201ac6c9072900b610e80df030d00a60148001000e043c016818902a100b60258029800e01d40b8802912fa010c21883d3005a05bc0098b17030e04c41eb849501e6086c44f87cb0069010e08780010a6a004c489834d0b0603d401681cd000e19142cc80630f1900b6014897d00021fd447c800700ea05c408785350382005401685dd022a1574218807502e20f4c0fa813107ae090424a8b59088a080c13186070dc61ba40d889c70dae01344c98633007f162c0ca402d8026244c000834d000e07042c180f5021e17740fa864700f21fd447c82030dc61bac37485ef138e1d8439289530762032a014c013122600040878945005224c409e4029838233744a280131226000408782710fd1004e0038001021e004c030801301be00a4170803f00aa00b40214055872a004a016c0070002191408784e5039a14d42b4849d118201dc2df87890f262e6c4e587d3133e03b40fc80410bca00b440a403f8026037c01f8043878a061a01fc0070002004c06f80ad09862002009c02905c2043c0008535000e23e43fa80550baa17ec31f8a9b0f6a1ebc3d886db0eda1c9401f837b00ba0734272801316b601dc6308193164e12cc18e856d0086057a02ec0550097070400385fb0002043c31f8a9b0f6a26f4425403f80aa001c2fd8001021e00a431f8a9b0f621c943d7876d0f6a1b6c3d485d50fea23e41708535128a00fc0e684e500262dcc4058cc716b601dc0c9831d164e15b40c286cf0da219f4385804b05fe0314204835480ab01544be87f511f200a4170800700ea05c402e837b00da09045ac81f7021e177400084e5039a14d40038063051219fc379878d0dd2010c0208333133a1f94259862305821652036c05512fa001c03a8171060e00a447c87f50436227c2f98953000e112c0fb86070002191408785dd09ca073429a8063051219fc379878d0daa1ef44de8043008a01042f883331646064c5a18797045e10341ba86c480bb01544be800700ea05c44a2805d060e0b8401488f90fea043c0008535039a018c36a81950086064c40582cd0de61774003860703ee0a240be818102fe0ccc37186eb137a21dc13387390f2e1aa41b884110c161b143a4822908a20efa02ec00100aa0734087853500521774272897d0fea23e4003807502e2017418340638bba263c5b4405d8c8a07dc14486e30dd206c44e38b6b0e4a039c5a187a280ab00fc00a81c110c225f4003807502e20004087805507a609042188b5916a2087419c8187026217bc3a2886f0391015647c87f50382015400380010c8a07d408785dd00ea05c42f7895304061b8c4e38c77060d015600380010c8a043c3238a2b194e0d4c1a481c50ed2267c4e38a6304121f9a01fc01510c200a4003807502e200fc2ae813102c1011e01c814e807f00040878029038207d466e894504061ba44ce8ca702e900a6003807502e2000408780550bf618fc014803f0ca20cd42c78136807f00fc1bd80e5007e0054036403f928a1fd447c80070002015431f85fb021e175429a8a9b0f6a1ebc3d889bd0db61db4392803f039a13946638b5b164e1e9403b80131416064c18e856d00ba011c0c286cd0d3900fe42581c08053000400380550c7e17ec08780290b1e0e52014c02903b2000426180068053043c0008535000e015431f85fb128a0f7c3d7876d194e07544a98029007e333a014c2d910c2082c27d802880ab001c03a817100aa01e408a800700ea05c40b3806280ab001c03a817100f2000432282e1021e0e543238569093a135c5158055194d01e60038075118a05c202ac35306921da40e2899f138e2a5c50382a50356015416a835b0c0e02c202ac6450e0e1c3435c86a90c06113c594402987262784501402784b6125a012c1b9001a0592007c60703d1000622180250002003c013821b145204ba013c16f12ee001c2fd810f0a7e01d4196851f00f2101c20f842516b22514114821b103e04bc0dc813107ae05b2007c0250002001c0e0809112ee01d4196820b021e001c2fd81f5001e25140f6860d004e198404f4027800e07d4611864e801f14fc61187ce8003110c014827b004a043c2ee81af01a2001c03a832d12ee00640058241093a2d6430381f7004e136c067821b025e01540d985f3176e254c22582d3001e0e0c03c852f05e200040bf81550d46146203cc10f0bba100c1ab4055821e25142ee89ed0512043c26d81f7000e181c24e85dd0dc61bac37481b114be1a64348899d162a2c9c2578541055e0e440668109021a017c2f98265054e254a013c27b000e01d4196824116b200542ae8007038201d41968977012207b40fb810f0016006401285dd035e03441f681b309b2009a014c27b004a001c03a837b005202240ee8054805300940d780d1000e01d419689770032002c0148307021e136c24e85dd000e0a243bd86e30dd20af415f8a5f0d322dac4ce8373022d00a60878977003200940038075065a002c03c8913012200540bd81e3034500960148025011e00a4072c16f147a084a047c029011e00960648229004a068a064c21b025d023e0478007021e14fc014816f00ea0cb44bb821b025e00fc109823f16b203040d98127056e1bb2060c0dd037100fe00385fb021e105c01f408f800e01d4196811504f500a6044801500522514036c3290ab9) (q (ReplayFast.packedGroup 6 0x1b4c3d487b304aa271c3b08b2912ee031404f83430b5216b457c847e816f333c059c861038203240fa833f1289026e4be809b0026015c05989450bae05bc0e081f50406263c3d7864f03f502ce064809b82762182009c09b01be026c00980af80960cd432885f88027026c0bc80130016091c04d85e505be02cc2f3800b0bb202bc0f780ad167502ce025801f00a60f64050803706060c1413a8296815f007c0dd823d0345026e04d8057065228d44be80af03ae09440fd83e10256218400a81c901ba072a057c00b048e02bc0f780c112ed02be1f0812b10c200e405b409b80ae25f451e80af0be6026c4a940af999e28f409280af12ee08fc5ac80a70c022e52053c8610072029a057c00b10c200e410681d5014f03444f08a8e813707540334093809a064202bc0570ab9002e1ca800a8123042c0494013802609ea034c2291029015e5968014804b0534046400f81d62ad2005ca2900ae227c0058117015e00941e9806300d2003c04d80a7016633d2007c0691226002c0578025062e045408b8945113e07d42ae8a35003225dc1e988f907de10a409182410c3a254c5ac852506de0eb40a28c8704c606c4048800e80d3002c05780250aba045444f8cf5026204a2012c89f19ea25f444f8117128a00940348b590c7e07d42eb8043159616aa034c63f0bf6045c4a285d7015e0e7c29c86110f6a26f444f81f5022e01a44a240b7951e0342040c445181d009605980af001625dc03681ed019a009402180810266157415080590bde046c16d815904e6117424a8521016e290a040c0b3001601b44bb81ed01021ee407980c68267002c4bb80430166157402c823e804b25dc005889f004a087440f406380c6104a094c11702c1016633081ed01020162015c2b90055023e19f89528017015c09f8b59113e045c4a2808f12260edc0fa8a35026602bc00589770c8a1fd40948419026e113c10180350dd615b42b387390ec228343ed4129815e0454099409187e607fc0c08090811f04f444f81f5022e28d409980af001625dc322894505c204fc5ac81290c0e098c1b78c770f861eec3e086f10dba1cb41f981ff13e2060416b8709011d04fe0578241026504f60998317015d04de3228c0113b6264a099c05712fa045c4a281d502510246048871a822f04cc06f811681ab013c330836503e2035208bca29022d04ce1ca8268825f1d04322827a824f01e415540a58782029202ec05d01290486452827c813b02745ee41178aba333c4308085810a0342000c2810001008e0118000821f062c0004107836a000207ec141000103d61a780008103020400040f3839e0002003c00705cd039640d800081a3339400040cf800e0b0a066c1210001032e0b9800081930f3c00040c593760002059c4ef000102c625d8000814f2f3400040a18dce000204fcc2b000102760a480008137304c0004091800e1b1a047c007094d01e62a5800080ef051c000407589fe0002031c55b000101862a9800080bb140400040558a9e0002029c2c90001013628380008097140c000404382960002003c4a9000300042f380428003001c026805500c6010c10d800700ba000418b810f0112135c003804d0c8a127403a804b0002087402980610bf6193c298815280ab0154261812e80c70e54021c0070086043c2ee80070096013432787b5137a018c059406586ee026a015c02b05d101863fa80df0f89015644f80df1009014e11b8820809b00040298055009a01540298001128a001c03a81710376007c3ef810f051a18fc030885502ce0e7c48388b109c607dc3eb87a90f6206c44e38725034e039c032856907290186029805500c208a4409406180a6015406f894480ab001c03a81710002043c030865100ee01540c38229011201e40b38395062e2e1c48a85f917260b8a03cc22913ed015603b800100c2001c03a8171021e17ec02a80890a62091c21287cf0f5e29643b681f300f2059c406821d01420794571407980c2015403b8b3c80ab0004030800700ea05c400f810f0452015203bc0df00c301841058b2d00c3001c03a8171000232b408785db000e01d40b88061038221840fa804b00c62d6403b871f004a244c15b8201075a254c2f7849d09b2286a03bc007021e2c1c33240638002001c03a839f02e10186000800700ea05c409880ab021e176c667839f16b201841238227084a084414481e711961bac374832304f21ce44ce8365031e0f842f980d480c30004003807502e20e7c306863d0cc223b2025c001000e01d40254055844e091a029c00700ba018406f813107ae01540008cad00c601b44bb81e70492014c02a800100c2037c65680c900c7001c08785310cca018c3d7406d8ca223ca030cb2f00a9017603a817080ab0154053800680ab01542c1805d01be0004003831712fa18fc4768001073d01760038075000201740b88341062e2e2202ec0550002001c08785310c7e05c41a0855d073e088444283950fae135c2b4809d17e21ea43d8801b034206c44e3872501ce019202ac0550121014e465832300a604fa02ac08900aa00042e240558112082a026c197128d012e1238170808701d40b88001195900d614487b716bd00a601c8a8f19ed004e2618820800300a4003810f00020184014800700ea05c4000810f006a00a408785dd0026001c0008535122a) (ReplayFast.packedGroup 6 0x1074237871b0e06001c38780338e7a267c1ce83a30b9a3262014c00b038221840178001041e0454012824116b207dc18b80170026244c26e88f90fea012c1c983b105a600a41bd890507ce1cdc52c8739016a1c943ae80fb006e0132014c00b04822d6418b80131226137416981e107620704430811501560d3447c87f500661d643ae875f0e7a1c4c3928acf17be0c6c3a68011019e14ec14e80288067002c18b84dd05a607841d8820f01560d342c18013006a1e4c3a68037009a095412780fb007a00cc0968053007211e45bf831106ce01240394053813203ba026c00b09ba0d343c9874d03c201342b18259088a11e45e9840d083a04243cb404d80161e4c37a877d03c2131426585910b8e082429d805e809700040fe4039881a10743cb4037853a28c450640358016137416981e1069a1c5c3968bdf06362b3c00880cf083a2614506810900621a5c34d869304be07140be856b0e9a05740d68794805f002c00b80250026244c1a684dd000225f4325802f083e00dc103866f0f521ebc3d887b3133e1c4c52c87250ec200d41d881fc806f25f4017864b1a4e0e7c6778b58806b002c20f864b01560d3426e87f5090611e4506810903fa24141698bdf0636111c1228011019e00c429b8697034a1a4a017c00b12fa091c29c864b1a4e004c489834d09ba0a4c11f8b590b5618043d9809f153e1d842b581d1005e0edc51e402f81561fd466a80e2805300c434b869b0d26026436f4025800225dc01b806719e6002c10b801300ba07b40128449047610da012c00b042e004c02e81ed0542112411c80d6802f094c000c00b002600046908025122600a464e89530be623e40098913076e0c5c00b86e50069005e00584dd0c8a1c443ad878b0f76005a014c00b0002004c48983b711f21fd40128d21062e045408f824116b207dc30380370052001400a8b4f05121b8c37581b1133e2dac52f87390ff60dfc1c082b105721734074867d13f200bc11880bf03521a3a014c02919e500de0cc8976802f002c2b481ab069a2f9c00b85970e9a14ec29581d10fce1e5c42680e117a500d64e2889e804b00040098913076e03e44be4001928a002c01a8025040a004c01b80050be6244c0e08953176e2d3c64e82d3089625dc0008241062e22445ac80390ac62b944de82890b82170c3a78b9d10e1011e005873d133e21c42e6874e8073002c1dc80550cd6001400981070286020c18485b906d201440784035801600d4012820500260a4c01b80ab0be6349c01c88f912fa244c4a985fb0c822d3c5db82d3089622b420585710ade012c35c86f9008e2d6411f86d313a204241364047801617ec320844b00960b4c20580468097150c20d834517b1011e00581f7115a15bc35c86b1190e002c22582d303621cf44e380e710e2019431740398016004c2f98d270fea23e44be891312a617ec3208b4f176e0b4c22588ad0ae215bc123841f13a20eec205810d021211c201bc213006b00940b780148053002c009809500ba19ac02a800103da16f41928432804b33cc4a280850ab9004e01280130096179c35d802903c6025a014c02502f2002c01280350026179416f804b0d7600dc01485e70c8a00e40238053043620140488894808f078c4004039804a004c0258138806b002c01280130bca0b7c02586bb006e08d2014c0250096004c35d801f037603f440e402580ae00d404d8013022a0c5c0148005004900a66798057006a04c41f0809b0052004a01ac03500ce002c01a8015007225dc26f88f90fea004c3228047128a01a42f9895319a604544828731010e1cda023c00b007225dc2b48645006a005426f88f90fea015c00985f3065209044a98b59089607dc303835b0f861f043df86f10db61c9404e81cd059a164c2cb852b06a6017c13382650f2e103406183750d7900e601a8013008e04542f98241128a02f44a94035806a00e44a28013113e07d408a81fb011d00e602b80c9199e067201accf3001601d4322889f0142251451a88f90fea004c01a895301fe045201ac00b00ae00e4026816f00ea15a444f8393014e034421b811d03b6024c01a82430bc601fc09a407580ae01d467940a180ae032467a40878e4a021a03ac0750129021e0058569010d01d60058075002601540de409b80260f4c03180cb067210c4093821e810f0fdc0e6859680d30c5c0094053822a004a023c053002601d402a80b0802701a4057897d00ae021c0238067113e004c67a404780ae021c064822a802701a409883e1008e004a043c00b0bb201a402b83e1002617ec0508945084a021c2b4863f15de1ea43da87af133e271c4de8a591652026c16f895306de0e1457382af072e02b443084df04ad02b60268aaa813704c41c985f3199e029a043c00b00d225dc036809b010e0b7a050c00b0192043c430897703de027204fc53916ed026e03483e1002606e41af807515be040c1ff8af2810f01d41af83c708c20c242de800d020203ca034c09b01be021c51f801300d2208404389470832042c04d85e502f2255409786b2810f027c04d40698026026c04f80a10bca01a40bc808703aa204a050c09b015a2cf204fc791006f02841ec80530096007c01b8adf0721026e4be800b01360b7c02b801312a602cc04f894503aa075a04fc3db016e019c00585d9083e19042fd8aef0896))) (q (q (ReplayFast.packedGroup 5 0x1884023802b0632189416e401187a6018c098801307ae10c424d836b00d6014403880bb042a01f2004c97d1a4e0092002c317073e25f46938b59013a002c31f85fb002615a400a8c81122623e43fa89450be6254c169836f075a23dc47086211702114c3d483a70b6e1e5c132815717c5000e0058057000e00140008131002601b44bb8019000600440cf826f1196034c03781df02d61f2c00483d70119004600585f3003204c403081e7119609dc13c832306ca035405183d704ba0c141868af3004d000e0058013122625dc2f9895305a600644be85fb002a320410280ab11f20ca4123823f128a2d641d681f70f061b8c37581b10e7a267c52f8717149a2ad40158003046609543148be501a5001e44f821b0016000414980131226015c098889f0052001c017801112fa0f4c03185690b0621841208b590c0e098c00b8945146a00cc011836b0d02111431987bb006a126c4cd861912a500d61e9824100c604c409187b908c2223c13981bf036e041a011c1eb00460cf2019c00b0ad20ea41e5895302b600c64cf8038804701440278272802f0f4c031813100260f5c011843101b60dac24d4011801613742b480ab0fea17ec2ec863f0e3214e404f87a90f5e2d241a88347133e271c52c81c511d218ac13581190d4a1d5400889451852115410480168023002c3fa863f0bf61c643d489c711d209ac2b4862b0f6a1a5447c83d70022101c21784270f72145c1fc8b40800f000402b802912ee00bc0038cf2805f010c6794029999e218403b8520804b07bc005400d8262094402e809515aa07b412880fb06ca03d42dd800d0209008e1e981230045005e17284ca8023002c2b485fb0a72027c5fb83430f52124c4e38b2a800f006402e80588003001c00081d6800f002c0178001041e045401280170026244c43081c10052012c1c983b105a6001c1bd89050c120f9c3988445016a267c07d827f0071001e005824116b20c5c009891309ba0b4c0f083b10382083c08a834d11f21fd4003801100b6043407d803108f600cc3ac403180161374169844504b2158c018877d0dd613142e082888063043402081128023002c26e834d05a6078400383b1007a02ac00880350efa1e4c36c80450a7600dc01f82b5006100fe005853b06361c4c126403d84c2014a018c00b0d261a5c0188bdf0e1e00fc01cc00b05a6137439588bc806f002c0e2856b0b2900d600580110dd61bd43be84dd05a607840fb82890b7e1704645805e8023002c26e82d303c20ec41a687170e5a2f7c18d8acf002200c406786970d3614ec12f80530d2607140be856b02ba1a9c3c48594800f002c16983b1081a) (ReplayFast.packedGroup 4 0x1e411088450556181c13180a510ae05a41da808101b1003e00085e7171100360058009000e001426e85690002000c32882930c1a17ec2ec863f0a721c6404f8c170f520d440e181c5133e271c59488e904aa03b410e818d045a1bdc00e801b0995002600080430ce6000402183b2800f00042f380130495000e00085e700050016000801f103a08a404440038016004c000801f0bca022c5d980b9193a130c40a40018006019c02b80030026244c47c8001113e07d40038005001200344a28a35001e254c008897d04822d64643800b05a60eb426e81e106de1cf455a8a4d01322944088401180160eb41b782d30a721094010814515461f4439f85fd0bfe00ec55a400f800607ea006c013000a160c44f813104a207ec1eb821b10c203dc06d80bb151e02a43404009800a001c44f801312260c5c4be8d27013a251421281fb12a60dbc1d682950e6229644cf80390f5e0e7c5ac860116ce161455140078016004c48988f9022a25f400284dd048e14e4194894503f6254c169836f075a08fc5ac860103c22a8c20784210d061d54111800f1781001644f800d19e9000e0058013122623e43fa800100ae001c00a8c810006160c2b48005001204541208b5903ee00444a28a350be60a244a986e30dd6263c169836f075a06c438b873907f6)) (q (ReplayFast.packedGroup 2 0x2c00080030ca2001c0028569001200340c385d90e3200943d488010bce03942f28805075200c440a400d8002179c0058009000e00040018005001a003c08a8011005a31a42f287cd111222542ef8241044201ec144401180160014003800100060034007811504521944031801307aa10c410f824101ca) (ReplayFast.packedGroup 1 0x1000a000a000c00102e1001600081208007086411281c0800300040bc800101be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486093 : (runProg 6 (evenMask 217) (s2486093,get4 s2486093 0) p2486093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  intro h26 h28 h60 h74 h82 h94 h123
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486093 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3940,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u57 Z1254 57),(R u101 Z2311 101),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z424 65),Z4015,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1590,Z2460,Z3323⟩,⟨⟨(R u71 Z749 71),Z4102,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 Z1889 101),Z2686,Z3620⟩,⟨⟨Z1032,Z4167,Z1032,Z1032⟩,(R Z2140 u10 10),Z2858,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3958,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 Z1400 28),Z2346,Z3219⟩,⟨⟨Z529,Z4048,Z529,Z529⟩,(R Z1657 u92 92),(R u57 Z2497 57),Z3384⟩,⟨⟨Z794,Z4118,Z794,Z794⟩,Z1931,(R u101 Z2742 101),Z3670⟩,⟨(R u7 Z1135 7),(R Z2194 u59 59),Z2889,Z3854⟩⟩,⟨⟨⟨Z261,Z3979,Z261,Z261⟩,(R u94 Z1530 94),Z2380,Z3267⟩,⟨⟨Z605,Z4064,Z605,Z605⟩,Z1734,Z2600,Z3470⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4135,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u101 (R u71 Z2000 71) 101),Z2772,Z3719⟩,⟨Z1177,Z2250,(R u57 Z2916 57),Z3885⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z3996 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1565,Z2415,Z3300⟩,⟨⟨(R u7 Z713 7),Z4084,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1818,Z2657,Z3545⟩,⟨⟨Z945,Z4151,Z945,Z945⟩,Z2055,Z2804,Z3762⟩,⟨Z1219,Z2267,(R u123 (R u121 Z3026 121) 123),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 Z1346 28),Z2330,(R u57 Z3123 57)⟩,⟨⟨(R u74 Z479 74),Z4036,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1595,Z2472,Z3333⟩,⟨⟨Z762,Z4106,Z762,Z762⟩,(R u101 Z1896 101),Z2690,Z3645⟩,⟨(R Z1072 u69 69),Z2154,Z2863,Z3826⟩⟩,⟨⟨⟨Z156,Z3964,Z156,Z156⟩,(R u28 (R u26 Z1408 26) 28),Z2358,Z3231⟩,⟨⟨Z545,Z4052,Z545,Z545⟩,(R u37 (R u1 Z1678 1) 37),Z2541,Z3390⟩,⟨⟨Z798,Z4123,Z798,Z798⟩,(R u101 Z1936 101),Z2755,Z3691⟩,⟨(R u7 Z1146 7),Z2223,Z2899,Z3873⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3984,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u94 Z1541 94),Z2385,Z3274⟩,⟨⟨(R Z647 u69 69),Z4068,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1752,(R Z2618 u59 59),Z3500⟩,⟨⟨(R u82 Z897 82),Z4139,(R u82 Z897 82),(R u82 Z897 82)⟩,Z2025,Z2783,Z3732⟩,⟨Z1191,Z2255,(R u57 Z2924 57),Z3899⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4001,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1571,Z2434,Z3304⟩,⟨⟨(R u7 Z722 7),Z4088,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1842,Z2666,Z3568⟩,⟨⟨Z952,(R Z4155 u60 60),Z952,Z952⟩,Z2059,Z2811,Z3775⟩,⟨Z1224,Z2272,(R u123 (R u121 Z3036 121) 123),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1384,Z2336,(R Z3180 u30 30)⟩,⟨⟨Z493,Z4040,Z493,Z493⟩,Z1605,Z2482,Z3337⟩,⟨⟨Z776,Z4110,Z776,Z776⟩,Z1905,Z2694,Z3653⟩,⟨Z1086,(R (R Z2164 u105 105) u122 122),Z2880,Z3830⟩⟩,⟨⟨⟨Z162,Z3971,Z162,Z162⟩,(R Z1469 u30 30),Z2367,(R Z3236 u59 59)⟩,⟨⟨(R u74 Z574 74),Z4056,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1723,(R Z2566 u18 18),Z3424⟩,⟨⟨Z803,(R Z4127 u60 60),Z803,Z803⟩,(R u101 Z1940 101),Z2764,Z3707⟩,⟨(R u71 Z1163 71),Z2228,Z2905,Z3877⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3988,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 (R Z1551 u90 90) 94),Z2394,Z3292⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4072,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,(R Z1763 u66 66),Z2639,Z3524⟩,⟨⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z4143,(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,Z2030,Z2791,Z3741⟩,⟨Z1198,Z2259,(R u57 Z2928 57),Z3907⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4007,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1581,Z2440,Z3308⟩,⟨⟨(R u71 Z733 71),Z4093,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1857,Z2678,Z3589⟩,⟨⟨(R u82 Z997 82),(R Z4159 u60 60),(R u82 Z997 82),(R u82 Z997 82)⟩,(R u57 Z2070 57),Z2824,Z3782⟩,⟨Z1228,(R u37 Z2278 37),(R u123 (R u121 Z3040 121) 123),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3954,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u28 (R u26 Z1395 26) 28),Z2342,(R Z3184 u30 30)⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,(R Z1630 u30 30),Z2486,Z3352⟩,⟨⟨Z783,Z4114,Z783,Z783⟩,(R u37 Z1910 37),(R u37 Z2703 37),Z3663⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2181,Z2885,Z3835⟩⟩,⟨⟨⟨Z187,Z3975,Z187,Z187⟩,(R u94 Z1476 94),Z2372,Z3257⟩,⟨⟨Z590,Z4060,Z590,Z590⟩,Z1727,(R u82 Z2586 82),Z3456⟩,⟨⟨Z811,Z4131,Z811,Z811⟩,(R u37 (R u7 Z1974 7) 37),Z2768,Z3713⟩,⟨(R u71 Z1171 71),Z2236,Z2909,Z3881⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3992,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1560,Z2409,Z3296⟩,⟨⟨(R u94 (R u74 Z695 74) 94),(R Z4076 u60 60),(R u94 (R u74 Z695 74) 94),(R u94 (R u74 Z695 74) 94)⟩,Z1799,Z2650,Z3533⟩,⟨⟨Z926,Z4147,Z926,Z926⟩,Z2035,Z2795,Z3758⟩,⟨Z1212,Z2263,(R u57 (R u26 Z2953 26) 57),Z3914⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4011,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1585,Z2456,Z3314⟩,⟨⟨(R u71 Z742 71),(R Z4097 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1868,Z2682,Z3608⟩,⟨⟨Z1015,Z4163,Z1015,Z1015⟩,Z2086,Z2837,Z3787⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u37 Z2291 37),(R (R Z3104 u92 92) u122 122),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u26 (R (R Z1313 u10 10) u18 18) 26) u30 30),(R u101 Z2317 101),(R u57 Z3116 57)⟩,⟨⟨(R u74 Z467 74),Z4016,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1591,Z2461,Z3324⟩,⟨⟨(R u71 Z751 71),Z4103,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 Z1891 101),Z2687,Z3635⟩,⟨Z1038,(R Z2141 u10 10),Z2859,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3959,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z1402 28),Z2347,Z3220⟩,⟨⟨Z531,Z4049,Z531,Z531⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2499 57),Z3385⟩,⟨⟨Z795,Z4119,Z795,Z795⟩,(R u101 Z1932 101),(R (R Z2748 u113 113) u125 125),Z3674⟩,⟨(R u7 Z1137 7),(R Z2195 u59 59),Z2896,Z3861⟩⟩,⟨⟨⟨Z264,Z3980,Z264,Z264⟩,(R u94 Z1535 94),Z2381,Z3268⟩,⟨⟨Z609,Z4065,Z609,Z609⟩,Z1737,Z2606,Z3472⟩,⟨⟨(R u65 Z849 65),Z4136,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2011,Z2773,Z3721⟩,⟨Z1182,Z2251,(R u57 Z2917 57),Z3886⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3997,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1566,Z2418,Z3301⟩,⟨⟨(R u7 Z714 7),Z4085,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1819,Z2659,Z3563⟩,⟨⟨Z947,Z4152,Z947,Z947⟩,Z2056,Z2806,Z3763⟩,⟨Z1221,Z2268,(R u123 (R u121 Z3027 121) 123),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 Z1347 28),Z2332,(R u57 Z3124 57)⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4037,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,Z1597,Z2475,Z3334⟩,⟨⟨Z771,Z4107,Z771,Z771⟩,(R u101 Z1899 101),Z2691,Z3649⟩,⟨(R Z1074 u69 69),(R u74 Z2156 74),Z2868,Z3827⟩⟩,⟨⟨⟨Z157,Z3965,Z157,Z157⟩,(R u28 Z1411 28),Z2359,(R Z3232 u59 59)⟩,⟨⟨Z546,Z4053,Z546,Z546⟩,(R u101 (R u65 Z1692 65) 101),Z2562,Z3397⟩,⟨⟨Z800,Z4124,Z800,Z800⟩,(R u101 Z1937 101),Z2757,Z3694⟩,⟨(R u7 Z1149 7),Z2224,Z2900,Z3874⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3985,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u94 Z1542 94),Z2388,Z3278⟩,⟨⟨Z652,Z4069,Z652,Z652⟩,Z1755,(R Z2619 u59 59),Z3503⟩,⟨⟨(R u82 Z903 82),Z4140,(R u82 Z903 82),(R u82 Z903 82)⟩,Z2026,Z2784,Z3733⟩,⟨Z1194,Z2256,(R u57 Z2925 57),Z3900⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4002,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1572,Z2435,Z3305⟩,⟨⟨(R u7 Z723 7),Z4089,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1843,Z2674,Z3569⟩,⟨⟨Z966,Z4156,Z966,Z966⟩,Z2060,Z2813,Z3776⟩,⟨Z1225,Z2273,(R u123 (R u121 Z3037 121) 123),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3951,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u123 Z1385 123),Z2339,(R Z3181 u30 30)⟩,⟨⟨Z497,Z4041,Z497,Z497⟩,Z1606,Z2483,Z3338⟩,⟨⟨Z778,(R Z4111 u60 60),Z778,Z778⟩,(R u37 Z1906 37),Z2696,Z3654⟩,⟨(R (R Z1098 u18 18) u30 30),Z2170,Z2881,Z3831⟩⟩,⟨⟨⟨Z184,Z3972,Z184,Z184⟩,(R Z1470 u30 30),Z2368,(R Z3237 u59 59)⟩,⟨⟨Z579,Z4057,Z579,Z579⟩,Z1724,(R Z2567 u18 18),Z3427⟩,⟨⟨Z804,Z4128,Z804,Z804⟩,(R u37 (R u7 Z1962 7) 37),Z2765,Z3708⟩,⟨(R u71 Z1165 71),Z2230,Z2906,Z3878⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3989,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 (R Z1552 u90 90) 94),Z2401,Z3293⟩,⟨⟨(R u94 Z681 94),Z4073,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1773,(R Z2643 u113 113),Z3525⟩,⟨⟨Z917,(R Z4144 u60 60),Z917,Z917⟩,Z2031,Z2792,Z3752⟩,⟨Z1201,Z2260,(R (R u57 Z2929 57) u59 59),Z3908⟩⟩,⟨⟨⟨Z386,Z4008,Z386,Z386⟩,Z1582,Z2443,Z3309⟩,⟨⟨(R u71 Z736 71),Z4094,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1863,Z2679,Z3593⟩,⟨⟨(R u82 Z999 82),Z4160,(R u82 Z999 82),(R u82 Z999 82)⟩,(R u57 Z2074 57),Z2829,Z3783⟩,⟨Z1231,(R u37 Z2281 37),(R u123 (R u121 Z3041 121) 123),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u28 (R u26 Z1396 26) 28),Z2343,(R u94 Z3204 94)⟩,⟨⟨Z514,Z4045,Z514,Z514⟩,(R u94 Z1635 94),Z2487,Z3353⟩,⟨⟨Z787,Z4115,Z787,Z787⟩,(R u37 Z1911 37),Z2722,Z3665⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2183,Z2886,Z3837⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3976,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1499 u89 89) u125 125),Z2373,(R Z3261 u125 125)⟩,⟨⟨(R Z597 u92 92),Z4061,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1728,(R (R Z2588 u113 113) u122 122),Z3458⟩,⟨⟨(R u1 Z823 1),Z4132,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R u71 Z1988 71) 101),Z2769,Z3715⟩,⟨(R u71 Z1172 71),Z2238,Z2910,Z3882⟩⟩,⟨⟨⟨Z334,Z3993,Z334,Z334⟩,Z1562,Z2411,Z3297⟩,⟨⟨(R u74 Z696 74),Z4077,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1813,Z2651,Z3534⟩,⟨⟨Z932,Z4148,Z932,Z932⟩,Z2049,Z2796,Z3759⟩,⟨Z1213,Z2264,(R u57 Z2954 57),Z3916⟩⟩,⟨⟨⟨(R Z410 u10 10),Z4012,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1586,Z2457,Z3319⟩,⟨⟨(R u71 Z745 71),(R Z4098 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1869,Z2683,Z3610⟩,⟨⟨(R Z1021 u92 92),Z4164,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2117,Z2839,Z3789⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u37 Z2294 37),(R u57 Z3106 57),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1341,(R (R Z2325 u105 105) u125 125),(R u57 Z3117 57)⟩,⟨⟨(R u74 Z470 74),Z4034,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1592,Z2462,Z3328⟩,⟨⟨Z754,Z4104,Z754,Z754⟩,(R u101 Z1892 101),Z2688,Z3641⟩,⟨(R Z1049 u5 5),(R Z2142 u10 10),Z2861,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3960,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 (R u26 Z1405 26) 28),Z2348,Z3221⟩,⟨⟨Z540,Z4050,Z540,Z540⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2503 57),Z3386⟩,⟨⟨Z796,Z4120,Z796,Z796⟩,(R u101 Z1933 101),Z2753,Z3675⟩,⟨(R u7 Z1139 7),(R Z2196 u59 59),Z2897,Z3866⟩⟩,⟨⟨⟨Z267,Z3982,Z267,Z267⟩,(R u94 Z1536 94),Z2382,Z3272⟩,⟨⟨Z612,Z4066,Z612,Z612⟩,Z1749,(R Z2615 u59 59),Z3477⟩,⟨⟨(R u82 Z891 82),(R Z4137 u60 60),(R u82 Z891 82),(R u82 Z891 82)⟩,Z2022,Z2780,Z3722⟩,⟨Z1186,Z2253,(R u57 Z2918 57),Z3895⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3998,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1568,Z2430,Z3302⟩,⟨⟨(R u7 Z716 7),Z4086,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1823,Z2660,Z3564⟩,⟨⟨Z948,Z4153,Z948,Z948⟩,Z2057,Z2807,Z3769⟩,⟨Z1222,Z2269,(R u123 (R u121 Z3028 121) 123),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3948,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u28 Z1349 28),Z2333,Z3158⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4038,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,Z1598,Z2479,Z3335⟩,⟨⟨Z773,Z4108,Z773,Z773⟩,(R u101 Z1901 101),Z2692,Z3651⟩,⟨Z1076,(R u74 Z2158 74),Z2869,Z3828⟩⟩,⟨⟨⟨Z158,Z3968,Z158,Z158⟩,Z1447,Z2361,(R Z3233 u59 59)⟩,⟨⟨(R u28 Z552 28),Z4054,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2563 u18 18),Z3403⟩,⟨⟨Z801,Z4125,Z801,Z801⟩,(R u101 Z1938 101),Z2758,Z3701⟩,⟨Z1151,Z2225,Z2901,Z3875⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3986,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u94 Z1546 94),Z2389,Z3279⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4070,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,(R Z1760 u66 66),(R Z2620 u59 59),Z3517⟩,⟨⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z4141,(R (R u82 (R Z911 u66 66) 82) u90 90),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,Z2028,Z2788,Z3735⟩,⟨Z1195,Z2257,(R u57 Z2926 57),Z3905⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4005,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1574,Z2437,Z3306⟩,⟨⟨(R u7 Z725 7),Z4090,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1851,Z2675,Z3570⟩,⟨⟨Z969,Z4157,Z969,Z969⟩,Z2061,Z2815,Z3778⟩,⟨Z1226,Z2274,(R u123 (R u121 Z3038 121) 123),Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z3952,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,(R u123 Z1386 123),Z2340,(R Z3182 u30 30)⟩,⟨⟨Z503,Z4042,Z503,Z503⟩,(R u28 Z1611 28),Z2484,Z3339⟩,⟨⟨Z779,Z4112,Z779,Z779⟩,(R u37 Z1907 37),Z2697,Z3656⟩,⟨(R (R Z1102 u18 18) u30 30),Z2174,Z2882,Z3832⟩⟩,⟨⟨⟨Z185,Z3973,Z185,Z185⟩,(R Z1472 u30 30),Z2369,(R u123 Z3255 123)⟩,⟨⟨Z581,Z4058,Z581,Z581⟩,Z1725,Z2579,Z3430⟩,⟨⟨Z805,Z4129,Z805,Z805⟩,(R u37 (R u7 Z1971 7) 37),Z2766,Z3710⟩,⟨(R u71 Z1167 71),Z2232,Z2907,Z3879⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3990,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1553,Z2404,Z3294⟩,⟨⟨(R u94 (R u74 Z684 74) 94),Z4074,(R u94 (R u74 Z684 74) 94),(R u94 (R u74 Z684 74) 94)⟩,Z1787,Z2647,Z3530⟩,⟨⟨Z921,Z4145,Z921,Z921⟩,Z2033,Z2793,Z3754⟩,⟨Z1202,Z2261,(R u57 Z2951 57),Z3909⟩⟩,⟨⟨⟨Z387,Z4009,Z387,Z387⟩,Z1583,Z2444,Z3310⟩,⟨⟨(R u71 Z739 71),Z4095,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1865,Z2680,Z3595⟩,⟨⟨(R u82 Z1000 82),Z4161,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u57 Z2076 57),Z2833,Z3784⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u37 Z2285 37),(R u123 Z3083 123),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3956,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 (R u26 Z1397 26) 28),Z2344,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z522,Z4046,Z522,Z522⟩,(R u94 Z1636 94),(R u57 Z2490 57),Z3372⟩,⟨⟨Z790,Z4116,Z790,Z790⟩,(R u37 Z1912 37),(R u101 Z2729 101),Z3666⟩,⟨(R u82 Z1121 82),(R Z2191 u59 59),Z2887,Z3839⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z3977 u60 60),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u94 Z1528 94),Z2375,Z3264⟩,⟨⟨Z599,(R Z4062 u60 60),Z599,Z599⟩,Z1729,Z2594,Z3463⟩,⟨⟨(R Z833 u18 18),Z4133,(R Z833 u18 18),(R Z833 u18 18)⟩,(R u101 (R u71 Z1997 71) 101),Z2770,Z3716⟩,⟨(R u71 Z1174 71),Z2241,Z2911,Z3883⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3994,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1563,Z2412,Z3298⟩,⟨⟨(R u94 (R u74 Z697 74) 94),Z4078,(R u94 (R u74 Z697 74) 94),(R u94 (R u74 Z697 74) 94)⟩,Z1814,Z2653,Z3536⟩,⟨⟨Z935,Z4149,Z935,Z935⟩,Z2051,Z2799,Z3760⟩,⟨Z1215,Z2265,(R u57 (R u26 Z2955 26) 57),Z3920⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z4013,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1588,Z2458,Z3321⟩,⟨⟨(R u71 Z746 71),Z4099,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1870,Z2684,Z3613⟩,⟨⟨Z1025,(R Z4165 u60 60),Z1025,Z1025⟩,Z2138,Z2841,Z3791⟩,⟨(R u57 Z1248 57),Z2299,(R u57 Z3110 57),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z1344 28),Z2329,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z473 74),Z4035,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1594,Z2463,Z3331⟩,⟨⟨Z758,Z4105,Z758,Z758⟩,(R u101 Z1895 101),Z2689,Z3644⟩,⟨(R Z1070 u69 69),(R Z2143 u10 10),Z2862,Z3825⟩⟩,⟨⟨⟨Z154,Z3963,Z154,Z154⟩,(R u28 (R u26 Z1406 26) 28),Z2356,Z3225⟩,⟨⟨Z541,Z4051,Z541,Z541⟩,(R u37 (R u1 Z1677 1) 37),Z2511,Z3388⟩,⟨⟨Z797,Z4121,Z797,Z797⟩,(R u101 Z1934 101),Z2754,Z3689⟩,⟨(R u7 Z1145 7),(R Z2218 u105 105),Z2898,Z3868⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3983,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u94 Z1540 94),Z2383,Z3273⟩,⟨⟨(R Z646 u69 69),Z4067,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1750,(R Z2616 u59 59),Z3479⟩,⟨⟨(R u82 Z894 82),Z4138,(R u82 Z894 82),(R u82 Z894 82)⟩,Z2023,Z2781,Z3724⟩,⟨Z1189,Z2254,(R u57 Z2923 57),Z3896⟩⟩,⟨⟨⟨Z360,Z4000,Z360,Z360⟩,Z1569,Z2433,Z3303⟩,⟨⟨(R u7 Z720 7),Z4087,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1839,Z2663,Z3566⟩,⟨⟨Z950,Z4154,Z950,Z950⟩,Z2058,Z2808,Z3773⟩,⟨Z1223,Z2270,(R u123 (R u121 Z3029 121) 123),Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3949,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R Z1367 u59 59),Z2335,Z3179⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z4039,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,Z1600,Z2481,Z3336⟩,⟨⟨Z774,Z4109,Z774,Z774⟩,(R u101 (R Z1904 u69 69) 101),Z2693,Z3652⟩,⟨Z1080,(R u74 Z2161 74),Z2875,Z3829⟩⟩,⟨⟨⟨Z160,Z3969,Z160,Z160⟩,Z1461,Z2366,(R Z3234 u59 59)⟩,⟨⟨(R u74 Z573 74),Z4055,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1712,(R Z2565 u18 18),Z3410⟩,⟨⟨Z802,(R Z4126 u60 60),Z802,Z802⟩,(R u101 Z1939 101),Z2760,Z3703⟩,⟨(R u71 Z1158 71),Z2227,Z2904,Z3876⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3987,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 (R Z1547 u90 90) 94),Z2392,Z3291⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4071,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,(R Z1761 u66 66),(R u123 Z2637 123),Z3521⟩,⟨⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z4142,(R (R u82 (R Z915 u66 66) 82) u90 90),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,Z2029,Z2790,Z3739⟩,⟨Z1197,Z2258,(R u57 Z2927 57),Z3906⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4006,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1580,Z2438,Z3307⟩,⟨⟨Z728,Z4092,Z728,Z728⟩,Z1856,Z2677,Z3577⟩,⟨⟨Z970,Z4158,Z970,Z970⟩,(R u57 Z2067 57),Z2817,Z3780⟩,⟨Z1227,Z2276,(R u123 (R u121 Z3039 121) 123),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3953,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1388 u89 89) u92 92),Z2341,(R Z3183 u30 30)⟩,⟨⟨Z509,Z4043,Z509,Z509⟩,(R u28 Z1624 28),Z2485,Z3351⟩,⟨⟨Z780,Z4113,Z780,Z780⟩,(R u37 Z1908 37),Z2700,Z3658⟩,⟨(R u94 Z1104 94),Z2175,Z2884,Z3833⟩⟩,⟨⟨⟨Z186,Z3974,Z186,Z186⟩,(R u94 Z1475 94),Z2371,(R u123 Z3256 123)⟩,⟨⟨(R u74 Z587 74),Z4059,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1726,(R u82 Z2580 82),Z3454⟩,⟨⟨Z808,Z4130,Z808,Z808⟩,(R u37 (R u7 Z1973 7) 37),Z2767,Z3712⟩,⟨(R u71 Z1169 71),Z2234,Z2908,Z3880⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3991,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1557,Z2406,Z3295⟩,⟨⟨(R u94 Z688 94),Z4075,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1788,Z2648,Z3531⟩,⟨⟨Z924,Z4146,Z924,Z924⟩,Z2034,Z2794,Z3756⟩,⟨Z1203,Z2262,(R u57 Z2952 57),Z3910⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4010,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1584,Z2447,Z3311⟩,⟨⟨(R u71 Z740 71),Z4096,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1867,Z2681,Z3596⟩,⟨⟨(R u82 Z1008 82),(R Z4162 u60 60),(R u82 Z1008 82),(R u82 Z1008 82)⟩,(R u57 Z2080 57),Z2834,Z3786⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u37 Z2290 37),(R u123 Z3084 123),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3957 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 Z1399 28),Z2345,Z3211⟩,⟨⟨Z525,(R Z4047 u60 60),Z525,Z525⟩,(R u94 Z1648 94),(R u57 Z2493 57),Z3382⟩,⟨⟨Z791,Z4117,Z791,Z791⟩,(R u37 Z1913 37),(R u101 Z2736 101),Z3668⟩,⟨Z1129,(R Z2193 u59 59),Z2888,Z3840⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3978,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u94 Z1529 94),Z2378,Z3266⟩,⟨⟨Z602,Z4063,Z602,Z602⟩,Z1732,Z2595,Z3469⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4134,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u101 (R u71 Z1999 71) 101),Z2771,Z3718⟩,⟨(R u71 Z1175 71),(R Z2248 u60 60),(R u57 Z2915 57),Z3884⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3995,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1564,Z2414,Z3299⟩,⟨⟨Z705,Z4080,Z705,Z705⟩,Z1817,Z2654,Z3543⟩,⟨⟨Z938,(R Z4150 u60 60),Z938,Z938⟩,Z2054,Z2802,Z3761⟩,⟨Z1217,Z2266,(R u57 (R u26 Z2956 26) 57),Z3921⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4014 u60 60),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1589,Z2459,Z3322⟩,⟨⟨(R u71 Z748 71),Z4100,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 (R Z1888 u5 5) 37),Z2685,Z3614⟩,⟨⟨Z1028,(R Z4166 u60 60),Z1028,Z1028⟩,(R Z2139 u10 10),Z2853,Z3792⟩,⟨(R u57 Z1253 57),(R u101 Z2304 101),(R u57 Z3111 57),Z3939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486093 ok2486093)
