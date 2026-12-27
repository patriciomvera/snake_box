import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1797603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1884239) (lf 57349) (lf 57349)) (lf 10994736874783114616866) (lf 14832738501) (lf 8658067553)) (node (lf 927837191354318982) (lf 12282388643) (lf 119311441666201) (lf 3260747)) (node (lf 84628054252196339615170568) (lf 35738221977645) (lf 123709890896033) (lf 85772107743256)) (node (lf 123705863954589) (lf 96718788228421268288176160) (lf 9298240007367613317292) (lf 12886392896))) (node (node (node (lf 2483134469) (lf 1966294) (lf 2483134469) (lf 2483134469)) (lf 97318390292621) (lf 132505178579089) (lf 3195139)) (node (lf 10403111059) (lf 9002857885867424759972) (lf 9224371956933029675162) (lf 3252619)) (node (lf 120409073885339) (lf 139100906021037) (lf 195719848296484) (lf 94568469331996)) (node (lf 2885984291) (lf 1630403) (lf 2007267) (lf 13893058618))) (node (node (node (lf 1368199) (lf 2081008) (lf 1368199) (lf 1368199)) (lf 12819243183) (lf 1531274456747122708) (lf 3424537)) (node (lf 99516071190675) (lf 4362543157) (lf 123709890928797) (lf 10200743943)) (node (lf 121508719763613) (lf 1564735) (lf 1974473) (lf 138548935098396)) (node (lf 12148056227) (lf 127008023060679) (lf 729145) (lf 15436611648))) (node (node (lf 95118293082253) (lf 132504104607919) (lf 1777753) (lf 3211583)) (node (lf 1237015) (lf 105016045559963) (lf 140202833862815) (lf 1105999)) (node (lf 12819095707) (lf 140200551866543) (lf 68726792233005) (lf 16107536428)) (node (lf 15503646887) (lf 1794253) (lf 9445872513900345131228) (lf 16913031292)))) (node (node (node (node (lf 9518817198302440767492) (lf 16913129596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 14832738445) (lf 141304359002353)) (node (lf 10805715085) (lf 1482805) (lf 1008925627905638600) (lf 3424597)) (node (lf 119307280507017) (lf 68723839311917) (lf 9445746397716005191840) (lf 105563317338136)) (node (lf 88521223381137) (lf 106115691421857) (lf 140203773485287) (lf 14228570196))) (node (node (node (lf 10000375941) (lf 15436873824) (lf 10000375941) (lf 10000375941)) (lf 130303739125901) (lf 132506252353681) (lf 3449251)) (node (lf 1220629) (lf 9002857885867424645268) (lf 51133398294557) (lf 3449251)) (node (lf 981886983952629915) (lf 139101174472885) (lf 16040911047) (lf 105563585773596)) (node (lf 15235063971) (lf 55531042054213) (lf 2056403) (lf 125356808634426))) (node (node (lf 9740205138888510980100) (lf 16040452267) (lf 9003002018649834406084) (lf 3178789)) (node (lf 86321931657349) (lf 12416639157) (lf 139103053717709) (lf 11543085063)) (node (lf 8117288054694580748428) (lf 106115691405495) (lf 15906726115) (lf 102266124582956)) (node (lf 125906229436579) (lf 1646665) (lf 16980598971) (lf 1597519))) (node (node (lf 112711552835717) (lf 106114751766673) (lf 5973385289) (lf 3375425)) (node (lf 100615985504407) (lf 9224227824150620029082) (lf 1843297) (lf 1753095)) (node (lf 8191210140627843104918) (lf 7084410014100092207262) (lf 139104127639725) (lf 102266661453876)) (node (lf 1368229) (lf 1794243) (lf 9335178535360133824700) (lf 14362935368)))) (node (node (node (node (lf 1597573) (lf 125358553464916) (lf 1597573) (lf 1597573)) (lf 1053944579064430763) (lf 778319) (lf 141304358904001)) (node (lf 14026940553) (lf 1387139475112755220) (lf 14967087323) (lf 3440993)) (node (lf 7969822186296669536392) (lf 68723570810909) (lf 15772459235) (lf 10201194520)) (node (lf 123705863938193) (lf 9445602264933595545760) (lf 141303419363565) (lf 1884342))) (node (node (node (lf 13221798021) (lf 15436906596) (lf 13221798021) (lf 13221798021)) (lf 6936768500368374268044) (lf 14698586323) (lf 3326221)) (node (lf 29139004497941) (lf 7010591510958326464662) (lf 68725718556749) (lf 3219847)) (node (lf 88521223397517) (lf 103915996946589) (lf 1071983720075411622) (lf 10469629980)) (node (lf 15235113123) (lf 125908377215173) (lf 16980549861) (lf 17047175226))) (node (node (lf 10268844169) (lf 35737416622125) (lf 9003002017000365523092) (lf 3326257)) (node (lf 117110136316053) (lf 12416639129) (lf 9298167940976811344076) (lf 1491079)) (node (lf 8117414157133615890572) (lf 106115691372719) (lf 16040943787) (lf 109962706092076)) (node (lf 12148056197) (lf 110514274869385) (lf 16846250171) (lf 1753283))) (node (node (lf 647185) (lf 16174817457) (lf 53332287234073) (lf 3522881)) (node (lf 118209782145171) (lf 1548349) (lf 106390194929469984315408416) (lf 15301927012)) (node (lf 35736342732825) (lf 1581121) (lf 132507057627309) (lf 13893009460)) (node (lf 12416508041) (lf 1679437) (lf 140204578693311) (lf 138551887888456)))) (node (node (node (node (lf 1597587) (lf 17047388244) (lf 1597587) (lf 1597587)) (lf 90673421238059478307651620) (lf 1958095) (lf 1157564759124345056)) (node (lf 1812111379) (lf 134702591025301) (lf 14967070931) (lf 3424613)) (node (lf 10404368998033204142098) (lf 103916399665325) (lf 15772442787) (lf 15436283928)) (node (lf 123708011454617) (lf 1597507) (lf 141303419347153) (lf 105565599039546))) (node (node (node (lf 188423) (lf 1966310) (lf 188423) (lf 188423)) (lf 8707709976289488437388) (lf 14698569875) (lf 3260687)) (node (lf 46732801155093) (lf 855785096552431766) (lf 139103053766869) (lf 3441021)) (node (lf 121506572230797) (lf 7084401006900703232156) (lf 1974503) (lf 123155772080156)) (node (lf 55528894341157) (lf 7822338331541218279556) (lf 16443547829) (lf 116561118134336))) (node (node (lf 9887797112474236461060) (lf 106114751783085) (lf 999917878962176150) (lf 3473717)) (node (lf 6641530511650192507012) (lf 1531963) (lf 9298167940976408625308) (lf 548871)) (node (lf 10805829783) (lf 140200686117023) (lf 68726792478821) (lf 14362705964)) (node (lf 8412526040113556504708) (lf 876623) (lf 1711438235534458940) (lf 1884227))) (node (node (lf 9961593105864873607174) (lf 12550840499) (lf 119311441764553) (lf 3490121)) (node (lf 7896026205551422750854) (lf 68723839311931) (lf 123710025212065) (lf 1966215)) (node (lf 53330676293657) (lf 35738356162593) (lf 9298240007368016167116) (lf 16107601972)) (node (lf 1400875) (lf 14027432133) (lf 1153061709118423230) (lf 1753167))))) (node (node (node (node (node (lf 155655) (lf 1884367) (lf 155655) (lf 155655)) (lf 102816082665643) (lf 15906480325) (lf 8658067521)) (node (lf 1187857) (lf 12282388627) (lf 123709622493337) (lf 3342667)) (node (lf 84628054252200188107210760) (lf 35738221977629) (lf 141302345474209) (lf 94568200896536)) (node (lf 106113677910169) (lf 96718788228421268019740704) (lf 140203907735787) (lf 1597622))) (node (node (node (lf 10000343173) (lf 16913186940) (lf 10000343173) (lf 10000343173)) (lf 103915460059301) (lf 132506252353737) (lf 3227907)) (node (lf 14161207443) (lf 9002857885867424759956) (lf 1810525) (lf 3375481)) (node (lf 120409073901723) (lf 139100906021021) (lf 125909316706469) (lf 98966515908636)) (node (lf 11208532131) (lf 1728707) (lf 2007251) (lf 116560715481146))) (node (node (node (lf 1630343) (lf 17047715964) (lf 1630343) (lf 1630343)) (lf 16040468655) (lf 1531272257522401300) (lf 3490073)) (node (lf 117108257235091) (lf 3825639449) (lf 139103322218701) (lf 10201653272)) (node (lf 121508719730837) (lf 35738356244527) (lf 1925227) (lf 17046929436)) (node (lf 15369281699) (lf 7896134315035445444742) (lf 206716776677432) (lf 16107700288))) (node (node (lf 112710479126669) (lf 12953460909) (lf 53332287332425) (lf 3277119)) (node (lf 1252017190627065862) (lf 105015911211163) (lf 140202699612375) (lf 1695879)) (node (lf 14966579355) (lf 140200551866527) (lf 139104396091627) (lf 138550008840236)) (node (lf 8486322024707295297670) (lf 1925325) (lf 9445872513900345131196) (lf 2080835)))) (node (node (node (node (lf 1106053) (lf 2080847) (lf 1106053) (lf 1106053)) (lf 129205167022243) (lf 8707854109071898083468) (lf 141304359002337)) (node (lf 14026940557) (lf 31339638464533) (lf 977398781112287384) (lf 3473749)) (node (lf 119309428007049) (lf 68723839311901) (lf 9445746397716005126304) (lf 10201096216)) (node (lf 106113677893785) (lf 141300197744817) (lf 140203773452463) (lf 1753270))) (node (node (node (lf 13221601413) (lf 16107962464) (lf 13221601413) (lf 13221601413)) (lf 103915460010125) (lf 8855446076609906966728) (lf 3514795)) (node (lf 29138736029715) (lf 105015777091735) (lf 68725987057749) (lf 3506553)) (node (lf 981886983952621714) (lf 106115557073053) (lf 16040911015) (lf 10469531676)) (node (lf 11476983971) (lf 55530236715013) (lf 2056371) (lf 15436562490))) (node (node (lf 84122371432581) (lf 12819226791) (lf 8117540287063797563540) (lf 3326251)) (node (lf 99516339658901) (lf 101717107974297) (lf 121510330736797) (lf 11543830572)) (node (lf 8117414157133615939732) (lf 106115691405487) (lf 15906726059) (lf 105564659515436)) (node (lf 12148121765) (lf 44535120437257) (lf 17114816747) (lf 14227767363))) (node (node (lf 112711552966797) (lf 132504104607917) (lf 48933972287513) (lf 3408193)) (node (lf 118208171548823) (lf 9224227824150619963546) (lf 106389051217826615441096736) (lf 1753223)) (node (lf 1318945) (lf 9371810785588751483038) (lf 139104396091621) (lf 105565196386356)) (node (lf 12416589991) (lf 1925315) (lf 9445872510601273245884) (lf 123158724870216)))) (node (node (node (node (lf 1204359) (lf 15436775508) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 1712335) (lf 141304358772929)) (node (lf 11879587985) (lf 1387141674136010772) (lf 14832853203) (lf 3490145)) (node (lf 7969822190145161576584) (lf 106115557187765) (lf 15369789603) (lf 13892780056)) (node (lf 123708011454621) (lf 9445602264933595480224) (lf 132507192107217) (lf 1966262))) (node (node (node (lf 7231862348606289805445) (lf 16107995236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488486564) (lf 14295916691) (lf 3162383)) (node (lf 46731190542357) (lf 855785096552530086) (lf 68725718556701) (lf 3375485)) (node (lf 103914654638235) (lf 139100905971885) (lf 16175128805) (lf 13892812828)) (node (lf 8338730055520019054755) (lf 117111478853765) (lf 16980549845) (lf 13087801408))) (node (node (lf 110511187435657) (lf 35737416605713) (lf 9003002018649834291348) (lf 3375413)) (node (lf 99516339626117) (lf 12953526453) (lf 8265136760400524181660) (lf 12482723847)) (node (lf 2080595991) (lf 106115691372703) (lf 15772442795) (lf 11543371820)) (node (lf 15369412773) (lf 14564270277) (lf 16846119099) (lf 15033172035))) (node (node (lf 253959) (lf 16174686353) (lf 6510288921) (lf 3547567)) (node (lf 118209782210711) (lf 35738222026805) (lf 123710025212121) (lf 1884167)) (node (lf 53328528777241) (lf 35738356260921) (lf 139104127590605) (lf 14362771508)) (node (lf 1515687) (lf 6241755205) (lf 140203773386943) (lf 17047289928)))) (node (node (node (node (lf 1597603) (lf 15034138720) (lf 1597603) (lf 1597603)) (lf 90673421238059478307651596) (lf 12396644407632502292496) (lf 1157563658807279808)) (node (lf 1812127763) (lf 134702859460757) (lf 16846151899) (lf 3457381)) (node (lf 87421711769747) (lf 103916399665309) (lf 8634112179769926238370) (lf 16107372568)) (node (lf 123708011454609) (lf 565315) (lf 17248952529) (lf 13087752250))) (node (node (node (lf 581639) (lf 16913318012) (lf 581639) (lf 581639)) (lf 1433647) (lf 8043744303020015894674) (lf 3211543)) (node (lf 46732801187861) (lf 855784546461073558) (lf 121510733455517) (lf 3506557)) (node (lf 121508719730843) (lf 9298023808194401697948) (lf 1892553) (lf 125354795368476)) (node (lf 55528894275589) (lf 8412634141899923931268) (lf 16443416757) (lf 14362869824))) (node (node (lf 86321394720901) (lf 132503030849709) (lf 972895731106496662) (lf 3506485)) (node (lf 7822122132367603810436) (lf 1414164371881812010) (lf 1826911) (lf 1597447)) (node (lf 12819112095) (lf 105015911309487) (lf 68726792478765) (lf 123156845821996)) (node (lf 12282290339) (lf 12175328519692063703106) (lf 1711438235534327868) (lf 1884355))) (node (node (lf 1302673) (lf 12148170915) (lf 119311441764505) (lf 3162443)) (node (lf 1253401) (lf 33539064504349) (lf 123709890961617) (lf 16912539772)) (node (lf 53330676293649) (lf 96716463925156082222497824) (lf 9298240007368016167084) (lf 138550545711156)) (node (lf 32438613270563) (lf 14832771277) (lf 1153061708313116862) (lf 15033172047))))) (node (node (node (node (node (lf 286727) (lf 1966159) (lf 286727) (lf 286727)) (lf 102815948431523) (lf 13758931085) (lf 70926889394241)) (node (lf 3288473609) (lf 12550824099) (lf 119311307448473) (lf 3178833)) (node (lf 84628054252200188107194376) (lf 68723839311925) (lf 9445746397716005191888) (lf 12215058456)) (node (lf 123705863954585) (lf 96718788228420168508112928) (lf 140203907735783) (lf 13423263816))) (node (node (node (lf 11074084997) (lf 2080982) (lf 11074084997) (lf 11074084997)) (lf 95119232770189) (lf 123709085524113) (lf 3252619)) (node (lf 14161240211) (lf 9002839869819446395028) (lf 68725987057755) (lf 3408249)) (node (lf 837756402579759250) (lf 106115557138605) (lf 15369543845) (lf 12215091228)) (node (lf 11476967587) (lf 1859779) (lf 2007219) (lf 14362820666))) (node (node (lf 1122313) (lf 11745452199) (lf 121510330785941) (lf 3522841)) (node (lf 99516339626131) (lf 4362543129) (lf 123709890863261) (lf 10469212167)) (node (lf 121508719730829) (lf 35738356244511) (lf 7315742763) (lf 98967589650476)) (node (lf 99517413499043) (lf 8486430125394151096454) (lf 17114833147) (lf 138551351017536))) (node (node (lf 112711552868493) (lf 11879686289) (lf 6510288981) (lf 3326271)) (node (lf 87421443301523) (lf 7010609527555859234970) (lf 140202699579551) (lf 14227767303)) (node (lf 12819095703) (lf 140200551833775) (lf 132507057873069) (lf 17047060524)) (node (lf 11879637157) (lf 1794255) (lf 9445872513900345000124) (lf 2080963)))) (node (node (node (node (lf 1204357) (lf 2080975) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 663631) (lf 141304359002305)) (node (lf 10805715081) (lf 1387141674337476644) (lf 1008925627905540248) (lf 3490133)) (node (lf 6789122479188201341064) (lf 33538661785629) (lf 9445746397715736690848) (lf 13087473688)) (node (lf 123705863938201) (lf 7121298999747529801888) (lf 8855513644349823500462) (lf 15033876576))) (node (node (node (lf 11074183301) (lf 138553498501216) (lf 11074183301) (lf 11074183301)) (lf 130303739076749) (lf 8855378520966094717072) (lf 3547567)) (node (lf 46730922074131) (lf 105015642841255) (lf 53332555767837) (lf 3539321)) (node (lf 1286173) (lf 139101174472877) (lf 131407143526599) (lf 13087506460)) (node (lf 12013854883) (lf 97926090784102505085681668) (lf 1728691) (lf 16107651130))) (node (node (lf 9731907717) (lf 16040583343) (lf 9003002018649834406036) (lf 3522861)) (node (lf 99516071190661) (lf 12953526455) (lf 139103053717661) (lf 12080021511)) (node (lf 8117414157133615939724) (lf 106115691405471) (lf 16040943843) (lf 11543273516)) (node (lf 11611185285) (lf 12101460473106039095364) (lf 17114816731) (lf 14228676692))) (node (node (lf 918828892453707908) (lf 132503030833297) (lf 5973385241) (lf 3440961)) (node (lf 118209782161559) (lf 9224218816401005428890) (lf 106390194929471084095537184) (lf 15033171975)) (node (lf 35736342749209) (lf 9371810785588483047582) (lf 139104396091597) (lf 13087703092)) (node (lf 11879637129) (lf 1925339) (lf 141304358756543) (lf 15436677192)))) (node (node (node (node (lf 1335431) (lf 16107864148) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 1695943) (lf 141304224686305)) (node (lf 14027202705) (lf 103916265447589) (lf 16846135515) (lf 3514795)) (node (lf 7969822190145161560200) (lf 106115557187757) (lf 15772475619) (lf 123155503644696)) (node (lf 106113677861009) (lf 9445602264933327044768) (lf 17248952559) (lf 16912924796))) (node (node (node (lf 1105927) (lf 138553766936676) (lf 1105927) (lf 1105927)) (lf 8707709976289488486540) (lf 14698602707) (lf 3211535)) (node (lf 29138736029701) (lf 855785096552530070) (lf 139103322218715) (lf 3391869)) (node (lf 121506840682651) (lf 139100905971869) (lf 1892581) (lf 116558702215196)) (node (lf 1351717) (lf 125908377247941) (lf 16980549813) (lf 109964048269376))) (node (node (lf 13490069641) (lf 1369121227842879504) (lf 122610110881943) (lf 3391797)) (node (lf 117110136348821) (lf 12416622745) (lf 9298167940976811344028) (lf 12483354682)) (node (lf 4228112407) (lf 140200686117047) (lf 9224444023324234498218) (lf 13892943916)) (node (lf 99517413499013) (lf 647245) (lf 2072701) (lf 15033983072))) (node (node (lf 647199) (lf 132504104607889) (lf 5973286937) (lf 3195205)) (node (lf 6715326495144419672198) (lf 35738222026797) (lf 123710025212113) (lf 1884295)) (node (lf 53330676293661) (lf 35738356260897) (lf 139104127590573) (lf 123157382692916)) (node (lf 1515685) (lf 7315497029) (lf 1153061709118554334) (lf 14227767375)))) (node (node (node (node (lf 873787397950718084) (lf 15302574180) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390292645) (lf 132506252353741) (lf 3162371)) (node (lf 10134659219) (lf 134702322458773) (lf 14967070875) (lf 3285391)) (node (lf 102815008792731) (lf 139100906021045) (lf 195720318328900) (lf 138548666662936)) (node (lf 8264866511433774596240) (lf 581699) (lf 9445818464107209818288) (lf 109963645616186))) (node (node (node (lf 1122439) (lf 2080998) (lf 1122439) (lf 1122439)) (lf 3288719403) (lf 1744981) (lf 3227927)) (node (lf 46732801122309) (lf 1515577) (lf 139103053766813) (lf 3539325)) (node (lf 103914654638229) (lf 9298023808194401632412) (lf 1974501) (lf 15436316700)) (node (lf 10773348923200854310916) (lf 8412670170696942895236) (lf 1135041811574325428) (lf 123158187999296))) (node (node (lf 95117487743109) (lf 12953460911) (lf 999917878962077846) (lf 3522869)) (node (lf 7822230218758660702340) (lf 1414164371881811994) (lf 140202833862875) (lf 1105987)) (node (lf 14966595743) (lf 105015911309471) (lf 68726792429645) (lf 125355869110316)) (node (lf 15503515811) (lf 1695949) (lf 1711436585126035516) (lf 1966147))) (node (node (lf 1433745) (lf 12148170899) (lf 123709622509769) (lf 3195211)) (node (lf 84626873552489231146975240) (lf 68723570860085) (lf 141302345474265) (lf 2080775)) (node (lf 88521357631641) (lf 96718788228421268288241712) (lf 8855504637150434525356) (lf 17047126068)) (node (lf 58827831877675) (lf 15906513101) (lf 1148555359906676926) (lf 15034081376))))) (node (node (node (node (node (lf 286739) (lf 1966287) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 15906611405) (lf 8657838145)) (node (lf 5436219409) (lf 12550824083) (lf 123709622395033) (lf 3391829)) (node (lf 88520954929289) (lf 35738221912093) (lf 8302034753247350751392) (lf 102264782405656)) (node (lf 123708011454623) (lf 106115691421873) (lf 140203907735727) (lf 1695926))) (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 130303739125925) (lf 132505178546321) (lf 3285391)) (node (lf 7748434236364146507923) (lf 9002857884217955877012) (lf 68725718605909) (lf 3424633)) (node (lf 981871590655615122) (lf 106115557138589) (lf 9003074083391570215076) (lf 102265050841116)) (node (lf 12013838499) (lf 1613893) (lf 2056419) (lf 123157785346106))) (node (node (lf 40133852274697) (lf 12819226795) (lf 121510599237829) (lf 3195163)) (node (lf 117110136283283) (lf 106115288719541) (lf 139103322218653) (lf 10470088732)) (node (lf 6936696433977169445004) (lf 1432179320012783646) (lf 16040960235) (lf 12215222316)) (node (lf 125905692565667) (lf 8486466157489704943750) (lf 16980599003) (lf 17047224384))) (node (node (lf 95118293049477) (lf 16174686381) (lf 53332287332377) (lf 3350935)) (node (lf 100615582834835) (lf 9224227824150620029098) (lf 8265145767599913156766) (lf 14228185172)) (node (lf 14966579351) (lf 140200551833759) (lf 139104127639781) (lf 12215287860)) (node (lf 11208532105) (lf 1925327) (lf 9445872513899808129212) (lf 116561655005256)))) (node (node (node (node (lf 1335429) (lf 123159530176596) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 647239) (lf 141304358904033)) (node (lf 11879456905) (lf 1387141674337476628) (lf 1008925627771322520) (lf 3408225)) (node (lf 7969822190145161576596) (lf 68723570810925) (lf 9445746396616225063072) (lf 109961363914776)) (node (lf 106113677893777) (lf 9445602264933595545776) (lf 9372022478413690945710) (lf 15302312036))) (node (node (node (lf 13221666949) (lf 17047486560) (lf 13221666949) (lf 13221666949)) (lf 130304812884109) (lf 14430150867) (lf 3211529)) (node (lf 46732801122323) (lf 105015642841239) (lf 68725987057693) (lf 3187075)) (node (lf 88521223397525) (lf 139101174472861) (lf 131407143297191) (lf 109961632350236)) (node (lf 15235080355) (lf 117111747322053) (lf 1126034062429536434) (lf 138550948364346))) (node (node (lf 10268778629) (lf 1450033) (lf 9002984002601856041108) (lf 3178801)) (node (lf 117108257235077) (lf 106115288719513) (lf 139103053652125) (lf 12080701492)) (node (lf 8117414155484147122316) (lf 140200686117051) (lf 16846282987) (lf 13087637548)) (node (lf 15369347237) (lf 114912455614661) (lf 17114816699) (lf 1753155))) (node (node (lf 253969) (lf 12953460881) (lf 6510288969) (lf 3506497)) (node (lf 100615985488019) (lf 9224227823600260169882) (lf 106390194929471083827036192) (lf 15033491552)) (node (lf 53330676293663) (lf 9371806279240076607646) (lf 139104396091565) (lf 12080242740)) (node (lf 1450151) (lf 1053962173398220994) (lf 140204578824383) (lf 16107765832)))) (node (node (node (node (lf 1335443) (lf 138552693194836) (lf 1335443) (lf 1335443)) (lf 59926672416805) (lf 1827023) (lf 141303419248833)) (node (lf 7674638256168252833928) (lf 101716973625493) (lf 14832853147) (lf 3391845)) (node (lf 1269787) (lf 106115557187741) (lf 15504007331) (lf 125354526933016)) (node (lf 123705863905425) (lf 9445602263833815416992) (lf 141303419363505) (lf 2080950))) (node (node (node (lf 73735) (lf 17047519332) (lf 73735) (lf 73735)) (lf 8707709974640019669132) (lf 14430134419) (lf 3244303)) (node (lf 46730922074117) (lf 828762948696850582) (lf 123709890977949) (lf 3416479)) (node (lf 121506572230805) (lf 139100905906333) (lf 16175128777) (lf 14362574876)) (node (lf 55528894275619) (lf 125908377182341) (lf 16443547861) (lf 13893107776))) (node (node (lf 13490135177) (lf 11879702701) (lf 999917878962176198) (lf 3424565)) (node (lf 117110136283269) (lf 12953526425) (lf 9298154428528259072156) (lf 12886007872)) (node (lf 6375858207) (lf 140200686117039) (lf 1941613) (lf 116559775957036)) (node (lf 125905692565637) (lf 745551) (lf 1711438235534458972) (lf 15302418532))) (node (node (lf 647215) (lf 12282405043) (lf 123709622509781) (lf 3227975)) (node (lf 7895918115861830975622) (lf 35738222026781) (lf 141302345490653) (lf 1966087)) (node (lf 35736342700049) (lf 35738356228129) (lf 139104127393965) (lf 15436513332)) (node (lf 828759099600830600) (lf 7315628109) (lf 1153061709118554302) (lf 14228774996)))) (node (node (node (node (lf 1089541) (lf 1884374) (lf 1089541) (lf 1089541)) (lf 103915728511147) (lf 123709085556881) (lf 3187075)) (node (lf 10403094675) (lf 6936804533563976614036) (lf 14698569883) (lf 3482023)) (node (lf 102814874558611) (lf 103916399599773) (lf 195720318328868) (lf 17046896664)) (node (lf 1335331) (lf 1614019) (lf 2056437) (lf 12482895930))) (node (node (node (lf 1237127) (lf 16913399932) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 1531274456747122756) (lf 3408153)) (node (lf 86321931657363) (lf 35737953542169) (lf 139103322218709) (lf 3383707)) (node (lf 121506840682645) (lf 9298010295745849426076) (lf 1876169) (lf 16107405340)) (node (lf 11611185315) (lf 1468216364241534982) (lf 1056825) (lf 125357211287616))) (node (node (lf 112709673787525) (lf 16174686383) (lf 999917328870719638) (lf 3359035)) (node (lf 7822230220957683957892) (lf 1414163272302936090) (lf 140202833862871) (lf 1597575)) (node (lf 10671579287) (lf 140200551866551) (lf 68726792429613) (lf 15436447788)) (node (lf 12282355879) (lf 1679555) (lf 14020102025498287898684) (lf 1966275))) (node (node (lf 1302663) (lf 12550856883) (lf 123709622509721) (lf 3244363)) (node (lf 84628054252200188107210772) (lf 68723570860061) (lf 141302345474257) (lf 2080903)) (node (lf 106113677910173) (lf 96718788228421268288241696) (lf 9298226494919463764140) (lf 12483739706)) (node (lf 58827831894059) (lf 14027432077) (lf 2105473) (lf 15302516836))))))
set_option maxRecDepth 524288 in
private def p1797603 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43e0b4843d021d25a62af8832821f1e4c251830f09120af430085db0d7a19cc32e82930152043a3fec3df07d2134226cc3ed09a1043e1aa85d509aa062c08784d901da208226cc8af0572043402081e100a2200c040410f86aa062c07482b9021e04340f6813b071912263008969051905a64b887bd0e2a17544bb87fd0dde085414489790f19043e0b4810f021a139402b848889ab13641f084d492f30b5c1aa890112f2077c04080e903060ad41ca839104fe07b419f8143021925e615982b90b5603b407485f90922139a4bbc611105525d629e882692e30b0c05c846d094625644b84973807e010c22f4971861e0a3a4b7c6d5010125b6300896b851e25a632b88fd91fa176a4b3c551041d25960df82050461258e10281b292c30bf414946af80c206240a8461d8d5e187400440f98226045404e80f892bf212c1b385f6915f0b34457495d84c60e3a4adc28f12b321fc220495788a2112c217848c92ab12bc2ed42d385a60a7a4a9c3050f8d1a0e058888087b71a0c1ed495184f20c64153494f91120ad2440c10511020a3a4a6c5570bd1252e179828e929312e425048fb91f6176a4a3c5d1120d251617e85da88a70c9c14f444b8896168c2294943836a07da4a0c2c3115e0d44070838f0bfe245a49fc0c9017e007249ec31b054124ee2558440915b0bf4147489b91f61102322c1db1135190e45686428c831aa4320462d8c5a191231ac63500f124e630385c2926f02a415449358aee246a499c1e10565217642e85c29263074c150468b8a421a2c221492f81e20ada496c2f7125919fe33f83da925b05c41bf41f5854607d4153492b8b8a24a641e89278a722102492c0ed08b524660508918924703b415a4921822e05ac0a6491f80d6054248ec0b9088514ce29988368d03076c15942a98552170a313c3db0c4e1a0248dc06b047124660af812a922f170c07f86ab122b1a54321487b8642082411b4185830a21ea489c0ed056e043c08980231111244607682b68a6714cc420490f88ea170a154c84f051d0a7e14f85a50551243617382e50ba6057c093490b8cf62426427828c920f09fc1a482e8920b0c3c1464903880e152c1f74901832a09bc48148b5862609e415041d780f20d1c31c869d0cc5071e0eb81c70039097e12f80808cf71d0c39e87250cf61ce448086070c0217fc39487410e7e0d54397c5c5116919ee39287370e7a1d0c26f873f0cf6183c2c285c30bea17ec2e283550e82180c39442758a821cba130c27504c20202481c2d7072919ee230867b0e0203b422c845d085e0f0439a84690e5d19ee230847508da1cbc39a83c11105090e04982430101187e30f867b07b5240648085c308e61c02480c5c308c21194237873d0e6e1c9439a872f085e23fe07688b2878f0f1c29d83c28d1b1a342ec48fd8d521ae242dc52110b60a320c6c18b031a1ef247dc6b911f31aa434445eb84c6238a2f3c5e70b3e17aa479c8f3010223de08e835d05d123ce10188f291cb080c472467d8cfa0f6a47ac31905d123ce1ad82e691e308a40a648ef85ea1eba476c82d06121d6a475c36106c60202474c60b11cf137c2fc488985022222472c11d0101238e0df81f691c316a422c48df8a821e4a46ec20505d9236e26685b3085e113246cc12107dd0d362e485cf10850d2e1a5834c917b0ba4176815b1179235e12b808091ab0c8c2f248d386be0ad2468c4cd065e1792323c7390e821d0c390860b0c8d233e303882a919b0c04179874891970d5c1ac808091930d2415a48c783b60ada462c1df0101230e43f844291830c041828762917f0a1c142801c917b091c04048bb880610042f048b98b6a0ccc15048b78b8a178245ac5850bed0bbe2e782ee91670f0422d485d90ba0e12458c1db003914be29785fc8c8f1714323469f83b60a0415b469b86aa17da1a6c34d01011a2e34d869f0d1522be0ef8351057122b634a86ba848309040ad80809157097404046978d6e1a5a454c1c1054121562b785e28c8f16cc42a463b8c761ac432348a784fa03041514485890a229613182670f8512163a582710ec1030e24280c30221228e42986a4914316e415047cd8f9a007244fc433014d1e6e3cd86d50039121e24381990225058e0b18126913b01e41ed86350d6219f244dc2b3056e059407b48998982113242ac5e30bca15a442a4897897e113244ac4ed0cdf19bc349c6950d25224e27686b50d6e1a3a448c42f08b5223e13e80c705452236256817509d9222e35486a691130a0c00e4887898a12dc1f748858c5a1972441c42f08ad220632a86b70c7d21fe315865a90fb12cc2ed487b832e020243cc11d05d121de030823890eb0c3c0dc828c90e706ac0f14187830e066c04045dd8aae1772438c4b70a151a3631486b88c5718ac34641a5847208d40d2821290db05e4436486f90d20dfa436c37f10d7176c434c66b10cf1adc35a486583a60a92431c4290a1521860d4851a90bf0dfc42ec6a70d5219b2312c00900f2188435886348c470024312862290b7196442cc69f0d35215e21a845e8ce318b43384855897213241f7433986aa0d7c19c48538d6e1a1a428c3ed09ad18a63148656909f1a94327c6b70ca918ce03c82550c661abc327484d863e0b8c11a484b8b9617341f741818322060404048498656064c1c9484787d60072422c3b10891) (ReplayFast.packedGroup 6 0x63c0bf871b09fe020209fc5d5087a0af4161813f065623841aa835101f2063c03083970c3209ac38f85d5087a238407c818f10a109ae1fd859909a20fb40d2413f86560d241c6818b0d8604fa089c1e3021e128c135846904c6044a234c6ef035a1b52089c10f03c60cac2ea843d11c211a4029c46108ca25ec4bb898501da0634167838d0226014c07c446984d6175421e88e108d21222295c3fb080e1672244c32b087a1754166838d071e05ac0c5818f02fe020424484ff8c2213fa244c2cd09121c6a27fc16b059a0cac38f848981722502234c32b0baa10f447087fd09460d5407c818f00c220bc3d882fd12da122405481b5028e08e41188497120509ae19584a3087a175413f834911fa13442038469007e010437786f90562119413582cf12361b0c0da8493817208aa234c2630baa10f41958349027e0a46166838c845725641484221840a00720f1c7c30a721f020d6c601128a1ad435b86a508ca170a087c0eb0e8e166c46f843d0baa0a2408785ff0f0208841ee87850da21e4c3cb87250a9e09ac18880bb08d20af44558397072a232c1ab842910a20144458822b045e07dc24984950a7a167429581e30b7a06bc0d685ae88d311a427ec4a312b50a4e18882fd0e4d096609382e884431e1c3c186d10f261e5c443826b0afe212421488ca822b10a42bf410f8b36128c21e8289022a22ac3c086d10f0e1c1405c896b05e20c4417e87250efe088408741158b36237c251843d0baa1e040c5878508d204543bf82fd128a1ad435e86b70ce61a9432e82590e4a02ec145829284b309a41958259057a098c1cb42698c2e1e4a12cc78508d2170a08ac7870da2175421e818b09460a2418a82590e4a0c4405d896b057a098c1c68397069613fc27e805110a20454089805d1301096618a87870da21e0c087831504b1043e3c38783110e1b4408785650f25096612c8269069624fa087c8870412174411a831f021d166e07587470b3618043c6413f831e04fc489459b8baa10f426a87810656238446f87970da2166c15e88ab04c6062c1cb838d0c22232c030885107f610aa2cdc78d11be1e044c284a30baa1a1c49d80b90e0a166c3bf82fd128a0a2c24446878d0e1adc4c3c6a50b85166e368843d09aa23840c582d70656098c1c68397069e0d2c30c80610b3621424c2c46908ca1faa110c26904b20cac0c980810696047417582090442221c0a38019002203724c1c0bb12d50f964a286b50d7a1adc33986a50cba19ec05d88ac87bb0f741f284d69303027406f493f810204741758205044224fc0a3469d85ae0e3231cc69d0c7121ce16b81bf0bd608c429d887292ff155c11c491389aa0cac4708913026a05fc040820305d70bac2d582e492ef1194236871492271ff426a891312ee25f620384d092f7119440d497791c21ff426a891309a210240a3897191ca08d2489c49711fa051c03388be91fb125424b82e891c30f741f284d0918b15c42ce48b1812e102403084d691570b0c38245dd80aa025a2bfc5830aca16722a7c4f90336061c46585870bf5121e26f847d11c217e21e0c3c108ad04e62e883ee821f019c09c88bf05d903ae0758487021d140615a82b301d22312243c53910790cfe35c85dc83330d2419f418b8316066426a410f81d6210207cc35306a20202075c10f12e208542ea828901d603e4243870d0e121b0c3898355059a14042fc85ab0b9e212c15984c503be0cfc0c383908a0313e4270839509e709bc455448785a2121c0cc835512020e54138825d09f613d427988fc89f717ec2fc84190b56153c15981e10b19121e16887bb0f8211fc26f80ed03c210b622c85ad056d104e1688051009e22241f382b50566039c45843e786ca0d9c0404359884a143207cc60f01f107be16886d70f661eec3e081e1122503ae087835901d603e630987c281d70d64087897107ce1c6c3e184f509f6140410a85d5051203ac10a85d505121f0c16b857f05ae07bc03d805101f107be16b83fb082610b44658057072204540a1897681d713ec28082d701d609bc0288901072e04541a78143067d03ae16b83fb0a02104c0f7842d04ba015c243803f01d602021f3c35912e21c6c1ac810f042a1f0c0cc82d707ce09bc12e88fd09e61be440382150baa0a2446583910bf625dc26284b712f616342a785f892f717ec2c489798fbe0fba4bbc33f0b9e17e247ec50d082e1384040857f807e00f408943e78baa0a240cc82d7072a0e5c1a7833f028a214440381ee86b3043c4b882150baa0a24307878104e20d64382819905ae0e541cb834f067e13140a2885103de10641f3859d0a7a15fa428c051012d1ffe2e7884b098a0cfa34cc54109150d66138860f0baa0a2420984290a021c140f7c2d7072a0e5c1a7835706b20cfc040814303dd05a61f18850821f043c29e816883df00fc01e810c82d3043c25181690baa10f426a8971061e1a6430881ef0e2e09c40dc8489057a1c141aa839502820e3a0f7c5d50c22128c10a828903de1bc43ff89790f1d07be300830f03dd1a66300830f0f7e07be0dc855f0bbe1ae435486990a3d043e3e189710e36175421e84a302d2119430084d50316043c3c982cf06aa07ba353c60108ca0a2c2ed41ef851625143d6827f062e0acc0f7838c8d1323f4353428b8d721aa434486b50d6e1a942e1828b0881)) (q (ReplayFast.packedGroup 6 0x12c384828b0e52019416187810dae1edc072879903161ef40c8822881cb04543c0406580961e0436b87b70f66014c21e80e50bfe18043de87c30f8e042c0f7841d0ae2142c287859d09be1384245858707a60204032840a82170d7c0d640e580961c2416180b908da1e0436b87b70f66014c21e828905161ca408580e504c10ac607882b481cb09fc18f84ff00460394035822507de04841724023833204fc011428b858602e418884b312d5042e0258709058602e423687810dae1edc029843d0512042c130c799031b0bf4154410b86b60d7418f80810213018406f80e582a20534016811f01b9012e3c086d70f6e014c072818d0bfe18043de87c30f8e012c0cb818507ce161c0f7841d1189012e3e387c30c021ef42ff86d70f6e1ecc0d681ef083a15c4285850f0b3a13842c380810096019404b404b80960424085894e83df1f1c3e186010f7a17fc3db87b308d2212c1f784dd0bf106b60d683e6831b03943cc87810dae1edc0f7818d057a098423287bd0f76061407681df10920ae2130c2bd05161b5c3db818902fa02040ef82610f7603b415c42618dae1edc114418d83160634130428b8e5212cc05d825b928a1af4339865d051625820f7c78103de096c15e80e50f321e0436b87b70f661ef425589450d7a19cc32e82b101521f1c3dd841301da0432158c4ab05fa1a9c4b042618e5212cc1f2425b81ca1e640c587bd0f02096c3e387bb0f8203b423f84df08b211742d685a90a5e0aea12dc7c301ca1e640c587bd0f021b5c3db87b300a606b4114c3e70f8d06b603e807b08520dac089860f10c613742f988c507dd062e25581ac81cb1e0436b87b70f66014c13f80e50bfe18043de87c30f8e0d7c2e785f90bee138426e85830b0e0fbc0c2808100ca107c28780970216042415a40e58f02039415e827f022a237c15a40e581ca1e040c5872904430c440f6c4b31305062e13f86d70f6e0c7c0c488f30b9e1f1a072c7c30f021b5c3db87b300a603943948311096602ec4b582bd04fe045415981e10f81039618f80e506b60d740408061031605342b8856511b1050e26f842308fa141209fc31f00d6050a011c31f027e05440a682310242047c2a580dd07de008c1fe809683330c7c119891b047208141048067003a0fbc45f811f0ba60ba2087c26d04b60202072c10f01c904e610282e681cb0c7c072818b033201ac03382250271066618f89710299062e18f80610d5e08d405f80c90441050e0338229027322fc17582e7024204e209fc31f029a2394118410f863e15c42b283ef024223c417540e5863e08e403080e4820f174417340e5863e08e4119891b00ce080c1028209117e020400e83ef023a02fc0728439014d03ae212850681bf0c7c0a682e30461014e075810f00a61d2c24280df0baa10f426a810701be1c8405d8311094610f42ea8289027e1b54381413f83160b3c1ca8199072d041e30b876081bf037c3b086110ec9037e25180df0eaa041c38180b9058604fc0a181ed12d60bf4166826f04ba0e440bf85bc83db1d54365874f0c021d6c3b08765098a221c130858312bd050e06f81070e0602e4161813f059a0e3a09fc7550e9e128c2ea828905e225b43b2875b0ffe1d8409f8886820f037c21e85d503160b3c1ca839102861d3c36587550baa10f40c582cf04de097404080e9021a013c0f688890561037e1aa876480a7043c029810704c6037a117c0f30569064e2d585f881bf175421e83dd09aa037c11781930bfe102414984fb09f20b3426b85f90b560fec15981df030d135e0b586ff0e3e061c23680b9058622bc26b80e10d6e18fc07f44fb81be08bc0c985ff059a0e5224ac495092217e226bc655051d10261ee84d5062a09fc1c988fd07f6061c26b8203080e102411a449388da124a1fdc03f00820aea0c9c0df045e175421e84d509460b341fd8503062a064c309839509f213ec2fc81df0a9f16ac1594503871a140c1c743fb81be08bc2ea843d07ba13542518617071e0e5418a84f90326153c2fc803f0b560ad2117c4a306920a4c1aa871f08da02e435a41938e3e1ec416183e481bf175421e84d50316037c16783950c2e184c42040df851210f42ea818b059e037c1ee819301f1037e009803f001600f406f810c83270d542ea843d03160f740b484d510820d441aa82cf0c2e10a429c839710a2163c117859c820f0fec087805311621b5c3d985d5087a0f7426a87fd0e120b440c98185032e077c28082b91112041c0e681f68ffb1ca418880bb0ff9238644d85da91bf03b43dd48b180a61ca405d83110baa10f41ee84d5021e1ff4384819310931b5c0c283650f8d1ff625186d588da1ad6161895a8327175421e805309aa07bc087411586be1f1a029c10f00a6045413181928b7b16f4040827f007e010415845bd8f4225ba0c9c32b03260a440c9832b06aa0b341cb86171081045608a83fb81d6121208ac1150f8507be0f7847f0f75045608780530f6e1ecc4438115098a1f1c30783fa89ff09fc18f84fe8b3709fc27fc5d104120b9a244c60f0bed11a63db87b30bfe1f1c1fdc84b027f160c2fb41158f861edc3d988870dae1f1c089c60f022a0f9a029c1e304c6044c0f1832b0baa10f4470810f027e11943778052827f04fc135c6f90a721bd209fc5d5087a0af4161832b11c204fc1c6838f0316) (ReplayFast.packedGroup 6 0x195623e85088ca310d42d7464d84ee0b1c1aa82b28c97202400d801100320f1a324c5b10ad61782323c41d0a1518f62b785770c73201c4bc452f8a5e19aa31bc73f0ad61cea318c277058e0a82310c0c50c3b034c3cd410382aa245a01cc1c51236006a01bc039006e040a30cc277058e0a8a30bc4ef1082185441744ef8c161824415441186d60d4c2d7440d881a104427743f388820fcc221439b8736110a2f5c16d068a0dfa2bac5750b6217a22e3c0b91295037604f80dc8b830cd42f245bd81c20aea281c7b70a05135600884d48b3300e401b81008a1f1dc4287458f82f205c439c458d8f0e006c0088019078514be4298467016612b422041a9835216ba26bc01109ad146e2b785e68a231d543b0856d09cf0044273450f8036006400883bc8a07006c00c8011077d140605c828e89f7034c0a844f984fa0314151412b82a20534062812a89cf006400d839e89af006c00c879a89ab006c00c83a48917122c39082f50e4d122e17b83070e91121618f8061046111be214860f0a1d11a618f88768733162428a855486df0dbc1cc8624820f0814083801a8877174c250443988721c5423a87ea887311cc237870e885716dc28885ae85df09fc1af82ee872f0a1c1428396883716dc4224415880e100c228441384fe0d7c2e782e6881f013404b44098696020408e82ea87df0a1417643eb8b3e16a422743e98b4a16b422843e58fee0814104801100320eea1efc35b08a106f630e86230c9219fc2ae81bc84870c7c12142418e66090200ec6f900390f7637783dc878f1bec1e343c58d860f121e1c6d107850efe36b83be877b1b3c1de43bb8dce1f321dcc6eb07750eb637a83b8874b1b1c1d643a38de20e921d0c6ff07450e7e36583a0846b171c11a4229882a08a21cec6e307bd0e66370839e806b00d41cc439380860e4a1b7c6dd06dd032620a80c880a71054029403b881e0e7401d43df8dbe0fba00dc01b07dd004600883ee803300641f7401d8fbe00721eec7d500390f1e3f0801c878b1c3400e43c38f0600721dfc7b300390ef63b6801c87771f4400e43b98fb600721d6c72d00390e963eb801c87471f9400e43a18e9e00721cfc7c900390e6636d801c872f0fa400e4393874200721b7c39900390dae1d1801c86bb0f7c00e435b873e00721a9c3a500390d463338664869f199c328433f8cce192a19dc6670c610c56350863c85cb1a8433b42938d6219f2004c6b100110a463588674851719cc32642698d2a19e203cc63700f109861688500848709fc47942418e5a191a11ac431129108ae2b4887a84530e841e3422187360eb2024c037009100ee01d83be83df103420d40e38072038a098c35f026107b620c8242839f16ec44741c7873e0ee207bc03f01ed03d601f80f4835b10642c64199874610ea0c6c39f0775062e1cf83bc827f0e944304117874a146a084c41709cd03261d083c280a70e841e2404b8492259a011c04b0046014c06485c10211042e1aa8611072904261498109096602ec470410981920af4392874306aa0e54308873e81930a4c0f6867b0e4e1ab41f2867309561c943a1865d0e720d544568613072a02e4167870080a7012c18a8053057a0e341a4834f0f2d014e02583150216008c02940bf8c7201e2029c2210e49008e0258053087a0a2419580bf00460af416188ab071a1c4c0648108804702fc011871308da02e408b818d0f4104c62e785fc8047008c05f804b0656014c21e8289022e0a44084c32b06a20d4c08480f8822f008c025832b02170d2414840238f0e02fc025832b00a6008c08587050efe02e417e88ad0f2e194c30986bf0726197c1a088cb05ba018408b814c80131884004410980c205340a8809f025603741f6800f039a0422085c023017e012c1958053087a0a2406482690725008e05f804b00a6008c4bb87050f1a1dfc05c84ab05fa256a084c2130461037e02681f6804710f414480c9087a0a243c187050f1a008c05c810a81930cac084834a817f012c19580bf0f0e0b3c1c68355101902fe025832b00a6175406f82cf072e0e341a4835106a603e403086af029a02fc064812b07c20fb41f481a5003a04c430b8579038e08c40d580510bd504c602580df06560b3c1c680f900c20d441a48053029a0d4c35780bf02560fb40d28355072e175430c859910a1037e025832b01be1a72085c1b50225037e025805301be232c3cb40df81be0cac03e807b00c21abc1b7814d017e032409583e107da0fa40d2810b0039045635f865e821701f416b885100a221cc1cb85990c2610aa06fc32b0baa0d2c03086af01be053405f80c902162132089c4ab08ca08aa085c2d710a225940e783970b320ff400e83eb0af1024e049824081cb11b405c82a880cb099446b404b914a1e04025870901720b0c03280e50bfe18043de87c30f8e042c0f78571083a16742c287c082171b5c3db85d50512044c1af83e706ca1e64044819105fa22b4394833b0cae12cc0d286a9067d03960258709058602e4236826101ca012c384828b0e5201943c086d70f6e1ecc13f831f09fe042c25587bd0322060447982030ba60b941f78131046a15c43e1410b8f02012c384828b0e52039427f831f04fe019416186d70f6e1ecc24981b5033204fc11882050f8e173c1748121023e04bc1f7801d080600cc04688f281cb))) (q (q (ReplayFast.packedGroup 6 0x112643f8872805f1124017844c871708dc279838b01e60ae2363c449089a22ec363441b88f2106a444c4b7086a10ea31dc87f0a01046604d81190c76038a341c1710d05221e226802f0d6d21ee3ca8789099a1c9243bc8170e82132c25d864a8973133425c84c909a921ce1d4891c900f0744403420184020b7a20bc4170d492036219836a900f033414f480384ee0b2c15146a9898e0c8c2f34565857607cc15a452582d6142a283c451089a149401883d3031910660e6880c87df03542dd8418872f094c44e434b85920a8211bc8030a72201a083c8150ef21c6c09a882a80cb0e5c18f8015040a041c1a58965012606fc0328237023a141a1a5c31f040a041c1a582ea872f0c7c00a800f072e0814083801b06960fba2aac0e1122d141e203814c86db0054007839706da21cc2b2883e86db0c7c1028107037e08da116c3050f01041e00a800f072e0c7c035822d020d07760ee86a886970474032c01500ca2592142c5b310ed091e2608506845b081400a800f072e0c7c142806b00c2006c1a588eb0a320fbc2e8816104860db4123824d045a155243bc015001e0e5c18f85c9099a17a4439c5770ad2006a436c5e3080e179226cc3e309b10e5e18f81210ba60e5c46e444181721102430c8610f251ece26387b290c314e43c841f180a6117a0e1c513038607c40d9420b84160fba428c5630bcd2036033823887df17441f747d58ba6048417447a18bc61e6c25e876b8ac61632371c3050c9e0a3235fc2cf05691aa61428517037e258a2b2c5710aca192a21dc121087501f649585b309721782012c07d00491a8600a86e28b8f0afc2e34581885e1afa2bdc5190d5110962e785cb0b9a10920d0c57b07c61602012c043004905760d0815c86df18143504039866200e201ac03506dd057e166815e8427003c10946e3802e1b8a36ec31f0db9041e14281068eab120447f4317802a0c5a396c6050ed50e462b8839081bf099406f46bf8b661f52354c2850d7d19f613e86a88a23139c288463d81aa19f2273c5690c790e662e5839889af1d5427344258f42135a114c0430451014e021805287570c7c0a8814b00ce047c1d04169901a00440b44227819a088e0e882a4843b082417641bb875606ec2904169901a006c00c83a0826b181425583050e5900960d68053084a1434282819102d1003602e800d00620094111821d044e0ba404b840b026a049a427c34904fe0aca06fc1cd01bd032602180c8909b03e41178080865b0cb44ae4317802e0c5a425c43701e2117a424c31f023e053a3a6c2d70e991cee15b816505650e8e39d80d3074521160cc85ae90130a0c07b47ff896e12823fec4330fee16b415247f7838207441b547e5889e1134200818c8fc300fc02082b68d0309f406282a48c8b077c1b282b2881315342d7431785021912131c2810d0107fe0f082b682ff02840ff415f84fe0d2418b82b50566077c0ed817f04c609bc040840902be251c10747df838207441d047db84f622a23ebc04b0bf90e8e1d180c50e7518962e48279063a0ba220cc3270c3105fe18b817f0719105e43386788343106420b85f482bb0204465839502ba17e20bdc17b06f20b6c0d0823d0c4907fe0af80f680f319fc0ff80788fab11dc44b47d189ba17342fc47cd8956176a3e4c28107250c4618883030f891cce141892e8ca30d7c19e45c184f223d226ac73309a913f617884fc849716d42e04247848e092c0d945598b9a194207ac39d0032006c1b583930772137c22f845708fe03d216bc5590bb109760dc85c3109e2412074c2d704de097407c808101d20ae23dbc0ed08f622421fac4af0c020c4416180b112d50d5e2c583570bed0886290851f07ea08823d9c92b0bc91e1e3c387ac8e5f182439747878b86180c3d787ab0f0e1e923d4c1b70c451e6e267856d0bd11e1e2e186070f6224ac3d3818f8b0a1dc20bfc18f02fd07b63d084bd03d90e46133891a82ff05fc04041ed899e135a0acc35507220e3c0ac81ec8f0705ac48b477189be183c2fa455b8ab617623b6c1790c0a0e120c9c28f0326176a3b5c1790ea7119c25584ec8e9f02a40824009815a02dc004474d8bb617641fb84a50cfd064e05484a3089905660ac815d03251cb605c896a8e3f17e422a82b48463224c2ed4213839a019c11c82310a96084a2f6c0ed124a11742d685ed0569064e0c982b48e270ea43d4470d839622e2381c42f08911c06022824f03ed1bc628a85ae8ddf033c227802702211b9e12681ac8dc709ec16486448dc324ac32446df860a0be43b441c585f2071236bc0b30966226c33c4245848a1b5a36ec6db078e04e614281388db70a1c08f82e88daf06ac107425f84e6097a36ac1cb04f20c6415046cb84fe2322363c02f03191b0e13b82cb056d1afe10581b28d6f0a04141835a8c3b137c44141c585e20c14184830b0ed21d24393861d03aa07143cd862104fa0a8a34ec4a70d3a176a34ac73d01a61a5235ac7250d63034c1e146af81e210dc45946a98662031415346a788ce24ea350c4ab10d91a7635c88f9087d1a5639e80c5075919f606980c5077519e617f887c8cef160c2e585f48cab137c32a461d85420a7c13e827b0c3919d617c82fd0ed519ce0bb83848ccf1cfc19887608ccb1ce4198875a8cbf11d43f3465d8e72031406983dc8caf1d4c364874d1139) (ReplayFast.packedGroup 6 0x9c1af815d0a7614e4024415d8f720bcc3d1402785e211cc00380270f021e24303830306020bcc39287470efe077436d83c300ce0734115815d0aea14ec3c787850d0e11aa0aec4bd099e1632013c9290e5e001c013853b009104663cc82fb0e5101263e180b903c211cc494860702f20bcc29a85c3122e1a940708853067e2474389879c808304643dd402785e21ee4181830105e61cd43ab87a304fe104c0ee86db05d20fec1dd8121048607341f2801f84ca15dc23440079252001c013879110520d5416681b71062007c41d83f50c02057c3d582fd10721844138838f06561d7c43a855f0d19007e3c882cd06aa098c239881f0c1a17142d98581065a17e439e875f09b613940588173061a06e414788810cb6196448a869310b203fc07088af05720ad4020828309e605741d68083003e1fb4290851f0796155c27584a3116d007e00f843d079201243178291044106de013819d8a7a20e20afc2cd02be01044274027800e24a4013878d03c20d5416682b30b561a6c4154027836e001c4948473033a18040ec81e106aa0b3415c884f056600fc07985ab09e61a6c2e186ad0d4a221443381e305520a342ed80a9036a128c0fb83e9004e1ada0f1c2fd0f5906760ce81d98a721e4a0cec929000e06dc29a80fb051207841aa82cd056616ac34d883f059a07841aa82b9007e03cc27982b30b561694131853b085e18342c0832d117e17e41ca819d09c6115404686c703ee132400881d8836f001c494878b03c20d5416682b30b560eda003c1e3048217540db86f310521f6440083f508e620e400387ed008e02d405582170a7a20c207ec5cb0855001e239881f085e20043ec86f30f220c14301847906a2116c4188007015202d405580fd074f222c2e143518b6e10bc23c83b1083506de29c81b6842f0c1430185c30dc61a920dbc0fb0a7610e4120882b060a180c0bc85350552170c42e80b501561ab435286ab110a18b44338693051a00dc2ec85db081a085c25288330fba06da1a7c5391041090612081e2850b14e43e14241925203ec12082850a7220ec41485b30c1211cc303834f0dc222dc418856f0ebe170c0dc8908869f181c23984cd0e7a02c4154428585e20c0c18082f3023210bc1a7853905090b7e30485e482331e2c40f882303c20462120c241107220ac23988cf0a6a14ec15485c3015202c43568885051a20fc2d982df099a1cfa16fc9290b8a233c23985c30d4a1a5c07d8957074e20cc39f81b90a3a22e43b04241904210bc49482f106060c04179834f050a0b7c41682410eb61e9c2e285b3099a0d7c13f85e911ba13fc2bb812111950a1641d873d0ebe1eac2e285b3099a0a141af88bb0aea13fc08b42df9252233c41082f106060c04179834f085e078416f80a9107e1cfc3b087ad0b8a16cc26688db067e17a422a843b09cd0d3e217843d0f2a1dfc392887b0e8e17142d985e90aee15a446f858c85bf05e423981e105bd0cfe1af827f05750b7e3d6825586be09fc2de8916840310f425c88768233171418182f30e6e1e941af827f11b22372023c4710c0a0c140bc828f1102194c32d8629008e045448a866d0d7203fc3b6837f0bb2176c44d8155047e0fdc25281d7113a04642a282de81fb11e4217860502f219b435c876d06fe17642ed874d05ae0d0411f83f70abe128c252862307b61134225819f069e16941d9835b04aa03c405380830576046c0ef8080800f18141828179051e194c32d8629022a245433686b90eda0dfc2ec85db11361d3416b823f07ee157c252831507b60cfc1a7835104aa01bc042834701fa038c08c80070401237e271843a91bb0c8c17448d982fe0aea451c8a308d51f2614187c8917f172c45f48d780320072469c47d0a1915ce2d884c30ae52346008801900360ee2443c4bf085e11dc2d788870e05232e00c801100360f721fac83b10520fd439e43b78f161a6c41043b5876e0ed41ce801900360d6a34dc6110b0a1a6a464c0190036231600883ac8ae715cc45b48bf8b121a6a2c0c60d11a113f628985ae878309fc469409d8c16027209ec47d078103662e285b10ad61b8427e85e2813b16cc2e284df085e11dc25f858108b200bc2f28509013a04f406c47a98c16183c41f46e390ce1b8c3d4874c9177173c45d48bd860a0bcc11687af069a22ee13f85ae8837106c22784a3015225aa45cc3371299192630486488e3f167c2d2871e88b700fc021845a91670f9c2fc85f709ca22c62c3808088af014c22b48ad906611ac3f741bd906a205c0de87f082b3056434d48ab8f8a22ac3dc48a9807e22a2455c0b90956256a454c041057118ee407863b101e11ac41348a5905e131c3a1487384ca090a235c46b10e5009602184df11ce17d401283e68327193c4338192913718144aa4237823e1042032c23700c913ce11b84f2850b08dc142436d846e0db2074c23701d103d611b80f482bf08dc0af484d846e213212fc23704bd00e611b8038802308dc0084019846e006200dc237003503e611b80f8812708dc04943e7846e0f9a44bc23711d5098611b8260821f08dc0874185846e06120c3c237030d224e11b88bc848708dc1214081846e02020c0c2370301223e41d83050f8108b6116879490ff23043e2830f0e950c461888741060a1ca2224c953108506f623584490a0106de16b81b70379)) (q (ReplayFast.packedGroup 6 0x37630287cc81b316ac2d482b50be21162012c0ed08fe137c22e805308b210bc2d480251166108c0cb850c816b06141ac40b18b9a0ed204ec08107ce08ba04ac3050c0a12ac47d802281231f841f382608083014c2f6402782de05ea011c3a908c610fa003c2c3000e008c4948613004e207c3c884df06aa0b342fc85fb04c616ac2e580b50121009e0118929000e184c07d804109be009c0ec40418c2601043c540918c8a21340d6818704de042a020c1e106aa0b3401382b905661384404402783c20d54166854f0bf1008e0038023004e207c41e87c1008220c40488813017211b4280895b0cb6128c315846b0fda025441d809b8c060aa204ac47d09be182c2828423107102460138007107a207c26f84771106014c2a080271071010601387c1000e20f440f84df0046010441d860301220394409409188ee220c03cc53f00a501060138791000e20f440f84df004603ec14485c50c1602742d8802f11ce204c1b280b908da256c06c84a3035a159c2f0402f8b8a182c2fa402783b2008c013802f00821ee412a8500808314ec03c85350a7206f4301804080f311b432f4041855202e440a402f8082168449381e1000e00bc26f8477110614a4493802303c2009c02085a10b6e00bc29d800709be167c3b885f50bfe20fc3f7883308ea097415487610162024439f402f805e08a42984041924e009c0118285069e14ec020800708ee10bc30181930d4a14e448787ee8083001c26f8477085e116407087f108ea0104147865b122a03fc0b581710e8213043d48508808310bc23b80a9016222643a0402f8b0a2082013c023000e009c2e2860b008202541a784df0bea161429d88150a02196c315802f04821ed2017c5010cb618ac00384df0a76171430585f50b0a00bc2d888ac805f11b405c895b0946001c26f85c50c1617d42c2858906ca0d7c1a082890bc2179403c83390a6a00bc009800b002a007203cc0b908da140432d862b07360fcc48a85990c9e1a94314866d0ca604544ad83370cf605c434184a90f0e03fc1bd808505b60b740a9809b01c6201418a8078812b001c07d8289013a0d3a020c0070c16171439788e7104100be19b81810afa0ff428540279256008c02088250dfe001c25f85b308ee10bc4438703005e14d428b835b0d5e009c36340419032140432d862b0a761fcc2358532804f13a430b402380461e44011883d103e001c08987c1111e0bcc30587ab06be239a011c023045a008c3cb82f1000e03ec2e2860b00821e0426f830306020bcc2fa87250e8e1dfc2c484c70f661aa42d1857708761632011c00701f6009c2248113008201241af827f07f6008a024c289009219d41828798809306dc3e24023862221fc048804909be0a2447385fd0bfe16242c58181012a19d4182802310e61e6204ac87f06220bc43e282f30f5e09fc36e824305d2019c02682650242025c20f864a812311dc217845b09be11dc441842f03c2116407885290bfa0d941f382ab0302099406f82470726024447140418f760c14020402785e2001c07d82890baa009c089860b0082137c04e88e70bea0d7c2c4858501561ecc2d1897306ca0d7c305809507cd02ae08c830305e61c9a04ac4c70f6606042f385b10a16107c04a808b0afa05440a6821301b9009e2ea82f109d21bfc3e3830306020bcc3a188a50eca1ec41a681dd048606441328061029a048408f83a1039a103c115841f02d1001e4948007004e02ac4098791105202e42368355059a098c05a815912b612ac256883b0e7a0cbc0ab415986aa0b3413180b505e2055c41d83f505fa057c3d541578c1a17140ac40b58026002c1d640ab804e001c49480b50f1a203c23680ab0a761fac29a863a816b218405a8473004e001c49481e106aa0b3415985ab0d36055c40a80b912b612ac41f415783c224a40138355059a0acc2d582b9007e038405a84730c1a0d5c2fc815902ce0cbc2798081072a05ac04681f7036a0a34485865b0162245407f40b5800e24a4013847310c202ae17881e106aa0b3442782b90566038401f85ab02b217fc30680ab017202d41c58783071902d641182fd0f4902ae40b82fd0f45009e0138047905214e4415401f8f1a1ef4178811306060c1418082f30e7220b43ad87a706be09fc36d81dd05d2166c1fd83dd0242090c0e6801f0021009e0038027008e204c0ae87c0808f009c239800702ae22ac0ae88170fea1f2c372853b0fce011c05a80ab042e14d44084157804e055c280815d04ab196c31582410a761ed2120c46b0a6a1efa0abc1570682009c23980070f72181c110c17903c70dfc1d3866c82af24a4397802702ae1f0c0aec4730172181c154415792521cbc0038814826b055c0eb4027800e24a41788113004e204c3e08791111e04d4181830105e61cf43af87ab06da0d7c13f859b0db60fec17483ad048604840e68265126a0042089c2890b4e167c2d485c50b9e22f40f14027800e009c11681e10092057408941e38f8a19d43cc41b785e61eba0aec0130016005437d8135077d044e0038049017208b418882f112520a240ae87c5022612ac35386010cea0c3c0da88f90f321d2c35c82430bae0994030897e82bb02e4239860702f204d417982550f5d01263dc8305102d009e2398007004e1e043c486070a761e1429a85c311461e3a013c0071252) (ReplayFast.packedGroup 6 0xdae25388e0828f01840a3848486b30c243a3435781ae031c1d6435181ae031c00e427b853e0a8413d863c869f00c41ad434d898a004214bc56f052d09760e8825c867f09dc0ff4337859224ca0ffc2c903fd0cbe164832b05420a8c3ed88a901e200b4208432d8aa606c408b42458b920c7413c82e70c4a16d4164824505420a8c3ed88a9005a027c423432b85920ad2122c1bf0592091415c410f88fa014a052c0a5021d0c8e008801b08210c86123829e815702ac391431586460c8439041b984a206e2006c3e10019054e0a9872485870b0c249409986e202620dcc3090371003603d800c83e71f840f942a9863e0aa2057c281015d00962dd8024861f01941d54291863e0a42086c015021902461688090850f0c7c14340ef850603ba0aec5b902b90c3613f88f6813304b404c422785aa089a16fc5c505bd0c16185889a804f0dc401342fd8c1615ca015c405005507de02881f685f700fc0798080859f05c405980fe859b1634033811a85830c640e582c90daa0a7c2dc826307450aee262891e8553019415442ab8a92045a120c16d04810a5e26383370bcd0a1625a84d48377131c0dd41538e8e1b44198827900ca0a140a982970ba6048425b814b0322224a0a9c72506361d1c032828503aa0a5c1e18287109201ac0a9414785c6051a13ec0d30771096e0b880b304fa096a114c741018a08a2147c2790636019414742a98296054408f806700390a4608f828702950a3e0ee895103aa0074009811f050e21240a5828d80d6018444985d302a50a1e25b84c502a7054c2e88018850b1c9433e86b512a109f632180fe84df21a412d411b898a0542077c0ef0236029a130c4c30bc109760e083c684b70c2c43e4259894e176a12bc3ed0ba2096212ac1d10749091e0e581c103a20e7a120c1770c6908a61148740845b0b243ca422b84f20a9c16487470e4a019433e86b48453034c1e3421784ee0b243ed865d0545084e0e881c1003907ce39d825f03ed077606280d30039076613b82c9054506fe13b82c90e1906f6337837e8377172446a41b98ab60e5a0cec24304da11a20cac1050e020e0a0c9c27d01820a920c4c1f30af505f62dd87fc82cf072c14f404188ca0102043c08709e1057616a893082b31d8c17c874882af0cdc28d4153850e047c10e801882270754153402b80560632088c06702a2051c019849702b9015e3ae83a90ea1013e3f28031089d00f613b82d1007a044c088403d80ae013c01e80d10b760a940e081d3101a1f92088c0d10b7604441528227007e07043fb835b089d044e06080e70221043e24f819881330bdc04c410d837e07dc07ac25701bf099404040d981ce07a436140cf819a0a92061c36b07bd02f60288189021902ee0be80f4816b043c11c40af857606ac173409981561da204ac39308bd0126460877b06121d12021c8cd0ed20bd43a240418752214c21f40278dbe01243bd4025818e035c208401f8efa001e00f8027105220f40038719103e11fc3c880ed09be117402180530082009430788388083137c076847f08b216a422e80430c1600bc473824d016a0f9a013c01f103e1e44003871901da20f40138355059e054c35f88a90f5616942d585ad05060a041d681bb1026119445780bd009e055c2ff860d021a20ec05484ab04b5009e00f881f0f22001c38c80ed10021f64379883d0f820b0430382d107821eac17980991026119405788311072010424087ed07520254089885b1076009c05d81b90b8a18241a0873d0ebe1c7c2b783370bc5010600f8839103e001c38c87910132204c23287c1107a03b416883c10f560bcc30382c1126e0102057c01f0339010616880ed01b2044401e805100ae0104459409985a203b423d87b700a6015c0618111019e1f2446383ac803f076400f892703c20d3c26f816701da0b4423f842c803f076404c8927000e0d3c06f81bd015e007a06fc34f124e001c0f080df06aa0b3415c82b301da16ac0c940df83c20d3c0b380ed05a2037c0ac4167800e14e438d40998132076205ec90102ce17e204cc9270b8a001c04c80bd003e0edc057c355015d007e2df80e901da0b440f08159056e1ccc2d285ad050214d43aa81bb003e181c14240e98f76181c40d40bd8e2a065430387088133249c2e28099017a18341aa82cf06ae22a40ab80e8817b02641a780ed017a0b440f080df8e660adc2d285ad05021d5429a81bb050a0b44493835f06820b0400f80df0a7220143ee86f7004e1eb206fc5391029007e0f08927003e203c3f583dd104e002c1d483e710b6037c0dc875a837703b423d87b70dde0e4a013c465004d02f604c834f015f03b40ac4099924e1714003809903261c22013c2f30582170c15486a30d5a02f405781150ce222141be837f004e0a3204cc007124e07741af870705e60d0416087150d821c2c388853b0a6a10e438787170b860aa435186ad0d4a045433888850d2e0b741be837f051a06ec04c802683bb001c493872f0e3506f638a86010e3906de34485c2832b1c140c9c69b0e35061630186071059060e2e585cd003505ee301883e82df0474040415985a20562074c39503c203a20b3c4e50101057e2e786da82bb1004268415983c20ae20abc195030602020a9c0ed0d9504662e684e30be9044e461828e81eb062404040e589760ed2071c01101e9)))) (q (q (q (ReplayFast.packedGroup 6 0x17f42c2861a815b00043bf409f8956180c344407580ea1e2a03bc603058a156c0dc8673113901d61a088e700e7183c3c9407189b617e405b85fc8013097c2ee400383fa07ec00480028003000440585cf0c060f641eb83d500ee01d4038834108da0b1404f87fb02f21034347886701ba0c1417883090e6201cc32b409f90161fe42e788e70c1e2012000c6030001016e24e8162800309e400082f106160c2402d859f0b9e1d943a1806500ba0e840e5867c80bb034c089405b80020c2418582f104f20d0417482e700b61d943a1813904121f5436d811d074205a4057884080b709e41a0800105e20b9c174805b09d20c24185837506e617541b880ad0e4204e410482030e4a19ec35586930ea6136c09885f90c3616442cb805d074a027c0b7405d83aa017411c40ad80b60004184830b06ea0dcc1788341015a01ce13c82e7041204e4174811d0db61f5423384e90baa0dc405a80bf002202bc30d80730bf102fe09c86db044a0f0a05bc5950c3502d613c80a90d6a0fec0818555078102be2b880b4815b09e41a0800105e20b9c02d830906e61d1c05681ab050902b613c82e708ce012c098807389b61cb4035c3a70d21016e000830906160bc413c834100b6167c2e785d10ba601ac37f882f0eca1d0c0b4818100ca080c175812f023e0a9c0ea835c80b70004184830b05e209e41a082e700b61bfc41787650e8604e410482030faa1b6c1d08169030201ca02dc2790682000417882e9061603ec05687250e7202bc02d40ad85e20c2418586db015a1d6c3c681390cba0f740ea82c9053d02b617886db04f21f541738309061610f41cb81390412080c047802080b705fc02d408f84f20fec0c0808e80431b440c080be800309e41a0800102d605c40bc8021071601ac17380ad0682000401080b68207034c14c8410817f1e3435a82cd078502de0b5817102f201ac21e80bf011f09e4035838b05ce0ba42ea87d50db604741cb8139041202dc1fd824300c2040c32e83dd02a207544be8111011e11a2081c06b04f20e2c3ea86db05d2047409c82e7041202dc1fd824300c2040c473860f03ba00741a682a882070ee446880d3023502de3c680e30d6a0aea010c46d00020ddc0b880210b861a94433810480b70b241e04021800205e40b88341020611b4000837706f205dc0b8827906820b9c0fc805b0fc61e5c3a185c30d5a1a94145886704b2156c01c83db067602dc010405b868200041bb837902f205dc0b6817102d6016c05fc58f0e6e02be473860f0e7d016e13c834105ce0ba410a82d901f61b6c08e80bf0f161ba440d817f07f6075c057823b00960ee404081310bee034c02d84f702a102fe13c834105ce07e423680bf0fa61e342e186ad0d4a0a2c43382590ab600e41ed833b0042157c16040bf84f20ba408e87d505ce07e410a846d09be239c2fe860f049215440258015003602041f884c500c6054405485c30d5a1a94145885310ce0e6c12c855b07b60cec1498020807312c401c406b8716173c2e885d3105e1d943a1816900ca1314035830f029a027c06983a0815b20bc3b28743027208243ea86db02d20e84039c4c500d613ea02cc5cf0faa1b6c2fb82e70332012c0d885ae8043086c10c802100b100061628000806b012c2fb4001800202fc00082d9047e11b412d8155006900de23386bd0d7618b43498037026a1d4a01cc5610bbd00062368001047e2172000c46d10ba11b4000825300720e9c35c40398bb604142ad825905b20d04258803900e6055405641058b9e17643cb8743016f157c1a340ad88da245c25884ab04b202b405b855b042a09e408182e7020a19fc311819f009617642af83210f2e1d0c1a3c36d106d0c862af829309121ce43c682c186da209a149c9690e7e0db43c941058fa61f8c3e783830fb9040e16c831b07261d0c39f83830e7100e61a381d705261982000c2d900020b1401c823f017f09bc1c2403988da0b1412d8155096600d44358384806b12cc05983470cc60ec431f8037020a021405f4001858a000411f846d10b9001612c82d7113a12c42ae85de80070dac1f9889c80030eac236810307560b641a083470cc60e8c01c80bf0002000c00286c90d8a03140698065006900e6236885d08da0e2c13c824f010a041431f891510a6219c1d886ab07360964258867b0c4e17643ea80c50a860b5c190855700720b0435a43b190ce176a1d5c0a906820e8e1c582790642072c153829f0b3e0b2417381390f2e1c943c9820902be1f541c8801107850e5e3b2875b0ec21d642e783838c1e239a190c747066e1d7a119c7430e721cfc39e818f0e6d05be0e5826702de0a7c23482c90e490896164832082df072c14f823904660b2411282030e4a1b440b7428585920aca0ddc6150b92178c2f2886d03760a12091c4c7072d01a62e8838280bb002c02e80690102048c26a422584f21704175859f044908762e8821c851b09e400980c510920a341484225844a0a9a05ac00b00ce075405a43978c2a055a07ac065023a047c00e800b01ea106214bc2970ef105660ac830911dd0a4e36c8292852f185439182970e890a162b18284872b14e441d4315862a21442f3856f0a221f5439043938f4a0c6c39b438f84ee0b2c491431f87161c8c18f874487170c6c18c87208707152c176436d84fe16e40e982c91279) (ReplayFast.packedGroup 6 0x2fc2fc40778f2a1c9418d81550f261e2c30784df0c06000403b80dd0b9a172c2f786d10b1a067c09a855702d621bc2ec40dd80ee137c1b887710b06161c36883690302058409a81690b1901de301846d01ba239a039c07304ee01dc0d58740827304e40d7c4b710c506ae11684f904ba0a8203bc073033201dc10b419980020dba03bc603000201dc39586c50e6219ec35686a50ce2219c1bf837d02da00e4390816f84ee05ba03bc0770c1e027a03bc077013d05be0e5834a82c709dc0b1407587c201d204fc2c903b21f6c0ee40778c0611b407d8077013e04ae13b812b02c70b243f0412b86ca0f9c0c08863094606da04fc4df0592076435084f904f901de301846d04ee0fec3e8809f0bf601dc2fc858300be234204fc7d104ee0fec21e84df09c2027c07985f7015a160c0c8807511a1027e13b85cf08261b6c02c8205013d01d62628063025501ce3ca80730f2a00041b7878d00ea00040b185cd0b9606642f785f10c061b44392858d02de17642ab8793033f04d420e80930b3905be26286bd02de19c41ff852506fd06660b185cb0b9a1e2c36887250b1a137c03b879282df1acc35e81150ce20b74490837e82c701d416c837102c6180c3c586d10e4a137c23685f5049a0da40c081650b861a9443385db09461e4c32a818f0b0604d402988570b1905a621a87fe82c7239c3c5407580ea173c3bf407580ea1dfa098c18109be17d44448547010a0ff4203850a80eb04c403a879500e701cc0aac00102a901d61b0836300021e54368889700ea05561b7878c80eb1e2c39286d109be17d403a8792827317d42c18085026b131432340758302218c25b80750b06038a098c0010f2a1e2c1b78603026201cc3c641318002239c2fc878d09b605e40de8752807300e412c81b882430cd413b81d9059203143ef82a0823707ac04b40018002007c0008341023609dc19b883c823700043cb4113898615dc45b41118c12055a07ac7930ec209fc27380f505d100060038000820f17fc4738184820b0e4441f4001858a0002081c27f0ecd03fe304879281d3045c2d740b98ada133c45b40b78c121de204dc4990b5d021e436876b0bc502161ce808680df16d419a87b2801b06bc00b8844800311b41a08001001a1dcc3c5882104ee0fec2da892b06e218242fc85f709b6160c0378737010a206c074806b1119021630487d111a215b426188b680df16d419a809a801b00040068341006e1de2006c5b5068224ac474806f02f2163c19a800c80df0d04042806e813f0174208409b8c121e6c16f85f7092a160c043c0190645003647484ef001a20aa042c27707f616d449588e906560cdc164826301c203c420881d1054a02a407f89150d56170c038c607105101be3c9872f0f210006000877b00021e541a08277066e20ea01bc72f0eed00362fc85f710da138c2c188ca80030034000801e801b00042ea800d0b9e009c01b80b9057e11b404d40378baa000400685cf004e02140388774801b001c1628001010a10f407d8107000202143ba84ab08ce18140bc8341001a0be411884db0eee16142fe400d800202143ba86cd0ede1b3c03785d506821da401b827f05e20c2c024841305d21c8c2cd824300ca048408f850f04da0ef42108571001a11a2042c0070c060b140008341010e173c3b4809f0ef217342e5850f010a1dca04fc1050e45021e000877900020d0430788e70ee501be0008005800e1d9a000c00100de1ec41a183450f2e11b41628603000901c604f808680df01c41a0810300de0d0c1a280b680df01c4081806f0b3e0004369879f0f4e00dc16481c48207180c162846d00021dfc17c878d013e170a038c06f0b3e16ac1a0810300e2044c08888208227172c2e680110306235a082c417020904461fd8603058a11b4164826306560384078825b06ba084c39f80d3054901c6037834100e203ca082c46d0dae19ea079c5ab066e207a038c60f0b560fec30182c508da137c2fd858500e2038412d805f8c1e137c2fd85870b0a01c417d80f101e6172c2e682c904c6097c46284290c1e137c2fd858500e203842cf85ab010a0d7412a805f054a103c0548782817f109430784df010a17ec05f872682071e4c30182c508da01bc1a0878b01bb172c2e6858d0c1e137c04285fb0e4a02fe2c2825b01c201c2042c60f09be17ec03b8585007e01c203bc41d098a17ec2858587030101d60c084c510c501c626f85a9090e07c2037c00108da0b14301806f0f620d0c1a28797000b170c13b87b105f21f8c40586fd0c060b1423686ad0d4a19c431688670cf209642ed8743096201dc3b2833100e205dc00288370592072c45040718eca202c37e83850592072c319829f010a1d3a037c34100ea01bc1a1834500e202de17c8603010e1ab4352867110ce09642ed84ab09621fec3e986790dda01dc3ad8665015f0b2413181cb0cba0a7a038c07104ee0cdc41c40878c060b1423685c280e3183c47385f70b0a207a037c2c508da00042ea834106e202bc3d387870d561a4c038872c806f05e430182c5016e08fc043806f006e037205bc2c50eda19ac43380dc810f12ac0bc8603058a11b40eb83b10cd61a3c043876c815f00041a087a511ce183c3d640ad8c1e17e42fb84e1116101d6301846d0baa0d041b88075015a0be43c68179095608c43c884db0bf2)) (q (ReplayFast.packedGroup 6 0xd8417382490bf9012e26f88890c1e09e40258361112e060402b808500b20a9c0a581d1038208da02cc27901a6031420881c103121f6a02bc279083e018c0a8814d01a60314171841103821f6c02b85130386046c0d9404b89be222417382e90bfa092408e85510096020404281ad001e107c031853500af06840c5840a802b09e400082f1002a131425b808500ae072c4a881370439015e000801500d212dc13c84c5010a0bc426f85f50a9a15442d782ed086e04dc15381cb00161fda00ac01508da000402b828f04f20004178843d00b20d7c3c5406990460c243ac4057825a239c1af8057042a01760a986d480af239c1b084df0bea22240bd827905e210f40058181112e04c42858655083e022c04281510a9a02a406980c50b5e071c3fb85270b861a94429844300ae0c243f883a91069005613c8001087a03ec039805d0d32005202ec2f1098a12dc04286770b06138427a805d0b3a097c133800a80bb152403480a50b5d0056000807304f20bc421e805d05e201641b0800b030211bc44b400b8026002c00a86fb01370c241cf407385e2137c44480730cee004c00580150df60e74184824707220e7a04ac4e70a22158c3b0409380ca1b6c17382e906ba080c08e80df083101363048854807f019436786db05ce1f5417483bd04060824287811d00ce0204132841907fa100c207812f006701340e68032800324a416280008077123c22b4001800e0002001c83b0b6a1dda000c00100061dcc01f85b9103a208400087cf0ff2180c40f846d007500fe3b985b5104500ee01d85370fd1000601f80bf000e024c236803f00021dd40bc80b8812700fc001859f031e028a043c5a3016d00fe00185b5007e20fc00185b5007e11b42cf800101e620b40c28220807f00fc04381991055021e001803f0c0616e426f88331072024c23687dd100a00ec3f7403f800616e42da803f08da06140cc87d30ff6209c414803b0a6e1faa01dc19900020ea4487869d0d121ab435286ab096219c4433826906fe0b5c0bb867f0c3e0b94342803b03de0f3201fc8610006168c2cf84df031e02dc04380030b3e183c3b8858709be063c01f82fb0e7a06040d781348127168c09e400d912a0dfa001c00302e2000400685ff08da0b140f1400d858a0032046c4e309320c5c15585ae80e3098c2fc82ab01350036001800d012611b404680950cd619b4297864f0c820b3c07080c900e21cbc1af87a70b8e0cfc3ba40c9801a000c04a852f0f190256001800d011a024c4958171025a000421e837b06fe093c30380710e5e16142fa8095116e15b409c8119103502360b880011056233c0464071800601c4297882880e3000c0b8800100e20dfa04ac5f3092214ac2694093810e05c40008185105a0236297837e8073097c2ce400d81ba00e400688211256000c059812d09be23a42fa836706be20e42c4808d0c7212d421a84a1024a0a0c425852d0ab1023649588e90df20f9c26f846d10da0bf42618113083e20cc282850b067211f4049808d0fde0ea434581e10592250a006c03912560374001812d087a03fc04a80eb0e5e16141b2835f0bea137446885630a2a038c2f185e10a6e13d4064859d0a62087c156800d041903ae001812d01ba00e4495881f012b03fc26f88e90cee03ac0428019003600442d682af012903ae474835f06ce03aa01cc003010e00e2056c3e7015903ce0c7883a810f05c4000808681d712d407540b7816e117a075c435031e137c07984a100a6212c09240dd81ba1e2a071c563073103761b880eb12561e4c47484df005e093433b818f01fe038c095836901ba0594029845f0b5a10d404240e381fe137c33b88e906c6038c25a843509420b842f240ff8ada0982075c00302e200043ca80878c06021a05bc10f08b1021e137837e80df11f40754003858a001c001806f016e01bc043877508ce05e400080b98eea181c0f1408780de1c8c0018779098e22dc36780b90ac6143c26e802f0b0e164c0c0850a80df01bc04380010e72163c33d860710bd021e001808701fe182419a809e81ff021c001892b049612f413b83350bc621b40428563013d021e00180ff066a24ac12584bd1256021c3c941399196158c415412b82b60da2037c0030c1601bc274892b0465000e001812a826b04d433b88c8825702fc29c80a281e7183c0a140dd8c1e108c26f88d2817f001c3bc40a3800e1dda041c583010901de08f8287051901ce2e782790bea17e42c38897030204e202ec2790dd6019402e83b9018a0a440af83610301017e1af82b2800701cc03b800300730e5441f40038512000430180030e561b14398867b0d461ab435281150ce2219c1bf837d02da05dc01c831f0e4e18cc11e82da80070cc418d805f0cce20843d681630c0609dc21e86f7100a1f741648645013a020c00185d90aae25a40e982a501a607740ed85130a7e149c0d981c707c6084202fc163033209dc05f805f10360b24322809d010619940cc86ed0ff61f4c30180030bb2157c4ba40038c0611b400086b30d7a1ae408a867111f20dfc1be85eb04a2090400182da80bf180c236860f00be04ac26f8539103d017e307860308da09dc07d805f01e60b2419b84890bf20ad42c184e101ee028c34085af03a604fa02fc60f02c6017c47340bf86360664301846d0f4e0e4c30784df0256) (ReplayFast.packedGroup 6 0x12ec265805905e201840c280091076004c15282bd0596176c35c888b0b8620a42398718802716ec06a844f00b204ec26584bb098213341f78277052a004c02780310fc201341ad8019113e172c07885af0086150402e4009899a13042dd80d504ee0fbc25184bb099601641788061030a111c032864b0b9616bc28c822d054a097402c813b09820fbc13b80d50b7603bc44f800901e2010c02b406588c2176c35c881f111611ec2e182c50e31018628180490f81017630d854d0be9015e25d84c100ad004e0c181a880130d9c13b80d50b76004c21983e708a2113c004805d01e2227c09d81d880bb130406a85bb00ba200c246405d84ee130406a813b113e039c246400981aa16ec2198451099612ec00c82770b9616bc2a684c1099a113c00983ef008a11e408485f50c36109c02c8145001101662dd80d503b1015e2fe85f9099a132c041861a809b01fc077835a8093172c378404581aa09dc2dd82c903b219140b182a50266050405d818102fa07440e0844d08a2030c44f80f107a61232021c10909360fb4074404184ee05240a88919052a0ad415b87e107ce07940f38096806f09c4085819b030e02b42d58644806b068c0d382b2806709dc16382b2800b01e400240278b9e00d41774021889e0394226401f85060ac200ac1e90e65002e2e28648800b11dc30e4001800a007c002800100161ec417c82f7108600843a1400b800a000400a874306160c1c4218765037e002a00ac005002a210c010c5b50242002a00ac00500020bc4184876500ca002c00a82c902cd005606980c50741002e3cb8005858a00041b88021000a002c04c80aa8017000401080050916002c49582f10b6a013400087ad05ee1cfa002c02100160004002801502f200cc01b4015800a0084005800100660104000800b00420014019804308da009c17987790c12055c25184cf097a01ac00a40278002002c0108005008611b43b487ad0f0e18240ab86a50946214c22040058016000417885b5000a00844958027013d010630380378f4e0bcc3ba403380860854096829702460bcc3d6402785e2182416f85e3097a158c04a82f503d90086020800b1256009c00082f1004200cc13f835f05d218242fc805b01421592010c00105e2009c13f835f0faa0104005892b07f600dc04a80210b36011408880f4808b128c267850f0c720b0c0da819c80430bc43ea812d0042182418a85f7099e160c26b4037842a0c0401b80208083002c495802700020bc41af80fb007f16d413f82e9065e05fc122402780020014013872506061d9a019c77906061cfa013c027001616d4002892b00020bc4019804d0f2500ce005892b00021d1c17883070cf61cfc39c86a50c120b7c2f184a30c6e010413a4027801616d4002892b00020bc430585e50bc612d41788095060e06ec39f40158eea143c27684db0ced001600a800480431de41808760802b002c2da892b00020bc43c982df0c121e82005c0010016173c2e685cb004e056400a87af0c96000417b874105e2072c08240158002002c2e78159004e0be4212800105f2008417881cb07221eb2005c0010016005401087af05ee1d02010c30b05f21c9a00ac00106e2002c188846d002a1d040b880b3060e1d8c010877b06be170407d82c9078203840bf8107122d0086005800106e20c443ca801580020c2c391801506be09e419b873c802b0004185872480170004178800b004e056400a80210df600cc2ff818502f602b403d819104da10a403a857f0c9613744384033801600840008027002a0564096846d05e200cc416817903960b2414f80a90452155434f403380421bec000800b004e005413b8159025a0bc407d81cb02de0b242d085b90c8a0a7c0c0822903b61a840d9873b013a03cc103807500c209942bc81a4804300040058027002a056423682f10c060be42e186ad0c5a09dc0e582c9053e02a431081db0d3e1cec070810d008a040200ac00b0f2a000417c877e8017001c00a8021001600fc1af8185025a00041788033015d00fe0c2800111da00ce0bc800105e20d7c36d812d08da0b2402b8263016a0a7a005c0490042002c019879506c60d840e5818508da1e3436884ab010209942348557130e219c2eb40338b4a000417882e70412080c2e0811d0faa1b6c032812d0da21ad41e1858d0102019c019840301250086274800b0b4a04b400082f1087a00fc10a806503960084164864506be0a7c0478228804300fc0e5800105e20164010836106c61b4402e406389be021a02ec081030209940a34021801600fc00082f100ee019427485a5025a0b9c3ea82030412008202cc00105e201dc03286b0809715042bc403f8016000417880fb00920b241e0835f061a1b6c13180f709be00fa024c059000100fe2d287d705cd002e0058015800201241788015020600fa00ac35f0ecd002e00a800b00020bc410a812d039608ac36a400b8002002c13c82f1087a012c15381c100ae047c36d82ed06c2225c02e84d9041d01760a780890295012e000812d05e2034c062804b0fb60b2402cc3590f29015e12e8309048d012e04d8228802b09e400082f10096002c00a84c5096e02140fa827901a6031409b820b0821012e096800105e208540b7805c802b0004178800b002a10f4034827909be012c02b818100de225c43c808080af))) (q (q (ReplayFast.packedGroup 6 0x16ec00c4009802e1c6c000881500121e4a01ac0070ef200ce16487928033006413d4017802e1e4a00ec7db114e0072018c213053d00660e78212801f003c00c402b850213f200fc02b0e05006e21784330b7609dc164801b054a034418b801e805f16ec012401785a2005c0068911104100b619384f8805711dc02340298906011a013c4bf008d009613b82c90549000e13b80028047039c001401f84d6009200dc26b0fed00661358352802f001c3bc82770f25000e0ff8002802b0cdc00140119266000a007c517000500360f08002801714e40014005822a0b6a001c0a30f22207c00282c7002e007c0088005058e005c00f80330512003c00185b90b6a168c2cf800d001609dc37a826303be0eb400c829b0d2a034c0148015056a0bec11784f3071a066c131801f120e243412b812700b6083c1f0803b009608e200cc005058e0a24007800308a60b4c39e8313002b00543d54017802e0012007c005001e005e1aa883c801f00140078277058e0a9400f8011806a0182007c005058e003c3d58349116a007c01680350759003e002800f0d2a004431883291076005600282c70dea0054300883d105200dc41c4015801a204c005871908da1b5a008c00f000a0b1c01680150759003e005800d000a0b1c00b800f01b60c9c3ed400d800a0b1c13b85bb00221eac006883b0652073c15180d70fb60eb2008c5bb000a0b1c13b8349116a0c4c00f80350546035c1d6400d801a11dc414800507de1cf4257860100161c640b9847900a611842dd82c705fe08c426d884b107a0d5413183ad01ae0042006c00d107a035c06383ad000a0b1c1aa8262801b10bc00283ef0b760b1c13b86f50c320a94227844d064a00c4200806d001a03c40e0834e801b0ad444880f9070e0e2402983cf07a2025a005c005008620f2002c7c1001a20a441e80051026000438c800b103e03b4031400b8f82001440980010e3220f400688290dea002c30585c5107203fc056842900f6065c00d88c90ac6160c01c400b8f82001440980010e320b2c41e82770016032c02482a480171f04002881300021c6441e800b06be0e3c40f400b8032002c19e40198f820014409800100ae1c62005c7c1000a204c0008719059620f413b8091044e072c03d8051032600641d64005907a1f0413b86f50b76002439e80051076180c1648645008a0a8415280a901ae034406383ad0e321a840ed8171013a017c39d802300aa006419e4005800a20f400485bb001a20a413b84bf0c1617142f285e1063a009c00585631071002e00588c8804f15b441c400b8b8a182c26e87d1086200fa002c5bb107a00344148005097e182c2e282fd001617842b3802b1191001641e80090b76003441482c90042074c0028059062e0d5a011c719058a1fb423a8917121e038435682b90ce218b41a08194801b1f0441e8023004e16d400682cb005e03640c9402f84ee024402885b5044e0b2c02783ad03b607cc41c400d907220f44958719005e00044098009037e122c164817908e60b142da860704ee00342b685630ad623242188071011a00fe2d78367046a045c00b8124801b24ac2da883d0dea178403e84a3099201044648677007e136c1a0800c804f1f0441d80270e320004409801300121cf2013c0270e7a032c1658277012202f4076881e804f01743e0883b04ee024403d82cb0c8a04b40118607004e03040c980e7053e167c2d185bb0782029c409833d02520fb424e8065035a17d2013c7c10c0e20ec1658175061612bc13b812d009a008c1d680cd019e0a7c2cf85bb1026009c0328838804f0cf41af802700b617e2026c263009a0d04127886b0701016613b809100a201ec16585b902ba089c0c983ad04c6006432840238046204c004873d0b761f0413b82c900b220ec02282a501a2004c38c4045859200242dd81d3039607040e883ad039e10cc19e83c11176028419682ee8047008c02240598c1220e2011c7c100b20bc430384e90baa12ac30d853d106201943af855f0bbe1ae447c854100461fb2032c53d106212ac18c83310a821eac39e87ed0cf21ae447c802280b31f04000871909d2015c2da80590c3501260658049038201860e883ac80b3000438c82cb04ee02441398059053e01760e081d101b20eb202cc29d019a030402683ac80af0b2c13b82a1114e013e11381c107590136168828103b607dc048404985a2039c14180bd0121011641c86091075010e1aa838e808311140be403f8b9610242fb402b80561b9c3e8402f863a17241af803e80571374017402184ee0b24432401b89ba12d4431401983b60432009c607061612bc34482c508e624e2004c0d50b7609dc00482c90fc2004c0be8450802709dc16487e101aa16ec152800900320724291834f0866004a00cc0d504ee16ec16482a50fc2002400c83af02fa141a00cc0d504ee16ec16482a500620a8c18d8009005606341f083f9008a0102009c45101fa02c42d74009859209dc00480d50fc205f2004c05905e2132c25d84c1099a128c1f7827701aa16ec0968061030a002407e8201004214d4032401184ee0b241114009899a13042dd80d504ee0fbc25184bb099601641788061030a04b40048049003202141008011073a006c2ed835b0d720fac44584610b862344162847b0789002626684c10b76035413b83ef0946) (ReplayFast.packedGroup 3 0x1c3bc8033000a005e40a87c3002b000400b871a800b1f0c003877900121cfc3d685bb00321c6c00a8333039605ec3c98277004a035c063835103b6003c0d981f9000a0d041314005858a0bdc49680050cd100660038779005200f43c940158f26002419e80fb000e1de413b80270b76210430b85c5116e006c2d78549002a15f420a840306a2007c18b4015803616ec010802b06a1002642080bf002e1c6c004881500021f0c00a83550f25005600b871b0012205400087c3005a169400a8792801300643e1800700121de200cc43d00320c9c05f4019803202fa016c327006a00b43ed821303ba114a00cc035102a)) (q (ReplayFast.packedGroup 2 0x1f0c00080170f26002439f80050e36004c41f8841000e1de413b85c5003616bc00180d7018e003a001c0070ef200bc109800301e22082002c0070ef209dc068802f0046084a000c7c3000a001c3bc8001002b16ec00a88148003001c3bc80190e36000440a80330fb6073c1a8803080330b54403801c800b) (ReplayFast.packedGroup 1 0x58001000e1de413c8793059221041af8010800300043c980070ef20034326884080031f0c0038779002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1797603 : (runProg 6 (evenMask 217) (s1797603,get4 s1797603 0) p1797603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h56 h58 h59 h60 h84 h116
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1797603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4122 u51 51),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1046 u5 5),(R u101 Z1936 101),(R u60 Z3276 60)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1276 121),Z2258,Z3666⟩,⟨Z570,Z1511,Z2476,Z3939⟩,⟨Z788,Z1630,Z2805,(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4143 u43 43) u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1105,Z2053,Z3319⟩,⟨(R u65 Z424 65),Z1336,Z2325,Z3854⟩,⟨Z635,Z1535,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3961⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1698 65) 101),(R u121 Z2932 121),Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4164 u56 56) u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1163 71),(R (R Z2140 u41 41) u58 58),Z3434⟩,⟨Z469,(R u60 Z1407 60),Z2368,Z3895⟩,⟨Z694,Z1553,(R u116 (R u84 Z2692 84) 116),Z3978⟩,⟨(R u84 Z892 84),Z1799,(R u60 (R u59 Z3062 59) 60),(R Z4074 u51 51)⟩⟩,⟨⟨Z287,Z1217,Z2223,Z3608⟩,⟨Z493,Z1476,Z2418,Z3919⟩,⟨(R u71 Z745 71),Z1594,Z2773,(R Z4013 u56 56)⟩,⟨(R u84 Z952 84),(R u101 Z1891 101),Z3205,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4129,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,(R u101 Z1940 101),Z3292⟩,⟨(R u71 Z362 71),Z1288,(R Z2270 u124 124),Z3710⟩,⟨Z581,Z1515,Z2484,Z3945⟩,⟨Z795,Z1635,Z2843,(R Z4041 u27 27)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4148 u51 51),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1112,Z2057,Z3333⟩,⟨Z440,Z1340,Z2336,Z3861⟩,⟨(R Z649 u69 69),Z1539,(R u116 Z2626 116),Z3965⟩,⟨(R u65 Z847 65),Z1726,(R u121 Z2940 121),Z4059⟩⟩,⟨⟨(R Z164 u20 20),(R u71 Z1171 71),Z2164,Z3488⟩,⟨Z477,(R u84 Z1422 84),Z2372,Z3901⟩,⟨Z700,Z1580,(R u101 Z2732 101),Z4001⟩,⟨Z899,Z1818,(R u121 Z3138 121),Z4083⟩⟩,⟨⟨Z292,Z1222,(R u60 Z2237 60),Z3614⟩,⟨Z525,Z1496,Z2435,(R Z3923 u43 43)⟩,⟨Z754,Z1600,Z2788,Z4018⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u101 Z1898 101),Z3209,(R Z4106 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1073 u69 69),(R u37 (R u7 Z1973 7) 37),Z3299⟩,⟨(R u71 Z367 71),(R (R Z1312 u25 25) u58 58),(R u101 Z2304 101),Z3760⟩,⟨Z596,Z1519,(R u121 Z2519 121),Z3949⟩,⟨Z799,Z1655,Z2887,(R (R Z4045 u27 27) u51 51)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4153 u51 51),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1123,(R u121 Z2096 121),Z3380⟩,⟨Z452,Z1388,Z2346,Z3868⟩,⟨Z680,Z1543,(R Z2646 u123 123),Z3969⟩,⟨(R u65 Z856 65),Z1752,(R u121 Z2977 121),(R Z4064 u63 63)⟩⟩,⟨⟨(R u84 Z184 84),Z1184,Z2168,Z3551⟩,⟨Z482,(R u84 Z1428 84),Z2376,(R Z3906 u27 27)⟩,⟨Z704,Z1584,(R u101 Z2742 101),Z4005⟩,⟨(R u84 Z904 84),Z1848,(R u121 Z3149 121),(R Z4088 u43 43)⟩⟩,⟨⟨(R u7 Z306 7),(R u84 Z1226 84),Z2241,Z3619⟩,⟨Z535,Z1500,Z2461,Z3928⟩,⟨Z770,Z1606,Z2795,Z4024⟩,⟨(R u84 Z1004 84),Z1905,Z3253,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4139 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1098,(R u101 (R u71 Z2000 71) 101),(R Z3311 u124 124)⟩,⟨(R u1 Z392 1),Z1330,(R u101 Z2313 101),Z3778⟩,⟨(R Z621 u5 5),Z1531,(R u121 Z2532 121),(R Z3955 u51 51)⟩,⟨Z803,Z1659,Z2899,Z4050⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4158 u51 51) u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1128,(R u121 Z2109 121),Z3386⟩,⟨Z456,(R Z1392 u123 123),Z2361,Z3876⟩,⟨Z687,Z1547,(R u116 (R u84 Z2680 84) 116),Z3973⟩,⟨Z882,Z1760,(R u121 Z2981 121),Z4070⟩⟩,⟨⟨(R Z269 u5 5),Z1210,(R Z2219 u123 123),Z3568⟩,⟨Z487,Z1447,Z2381,Z3911⟩,⟨(R u71 Z736 71),Z1589,Z2758,(R Z4009 u43 43)⟩,⟨Z915,(R u37 Z1880 37),(R (R Z3180 u58 58) u61 61),(R Z4093 u51 51)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1268 121),Z2251,Z3658⟩,⟨Z545,Z1504,Z2465,(R Z3932 u56 56)⟩,⟨Z777,Z1614,Z2800,(R Z4030 u56 56)⟩,⟨Z1023,(R u101 Z1932 101),(R Z3260 u123 123),(R Z4116 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4123 u51 51),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1051,(R u101 Z1937 101),(R u60 Z3277 60)⟩,⟨Z334,(R u121 Z1277 121),Z2262,Z3670⟩,⟨Z571,Z1512,Z2477,Z3941⟩,⟨Z790,Z1631,Z2834,(R Z4037 u27 27)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4145 u43 43),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1107,Z2054,Z3321⟩,⟨(R u65 Z428 65),Z1337,Z2329,Z3858⟩,⟨Z641,Z1536,Z2577,Z3962⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z2933 121),Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4167 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1165 71),(R (R Z2141 u41 41) u58 58),Z3437⟩,⟨Z470,(R u60 Z1410 60),Z2369,Z3896⟩,⟨Z697,Z1555,Z2700,(R Z3979 u63 63)⟩,⟨(R u84 Z894 84),Z1813,(R u60 (R (R Z3078 u52 52) u58 58) 60),(R Z4075 u56 56)⟩⟩,⟨⟨Z288,(R u84 Z1219 84),Z2234,Z3610⟩,⟨(R (R Z519 u27 27) u43 43),Z1487,Z2420,Z3920⟩,⟨(R u71 Z746 71),Z1595,Z2781,Z4015⟩,⟨Z969,(R u101 Z1892 101),Z3206,(R Z4101 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4130 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1067,Z1957,Z3293⟩,⟨(R u71 Z364 71),Z1302,(R Z2273 u124 124),Z3712⟩,⟨Z592,Z1516,Z2485,Z3946⟩,⟨Z796,Z1641,Z2850,(R (R Z4042 u27 27) u43 43)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4149 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1119,Z2058,Z3337⟩,⟨Z443,Z1373,Z2341,Z3863⟩,⟨(R Z651 u69 69),Z1540,(R u116 Z2627 116),Z3966⟩,⟨(R u65 Z849 65),Z1728,(R u121 Z2941 121),(R Z4060 u51 51)⟩⟩,⟨⟨Z178,(R u71 Z1172 71),Z2165,Z3525⟩,⟨Z478,Z1423,Z2373,Z3902⟩,⟨Z701,Z1581,(R u101 Z2736 101),Z4002⟩,⟨(R u84 Z901 84),Z1831,(R u121 Z3142 121),Z4085⟩⟩,⟨⟨Z293,Z1223,Z2238,Z3615⟩,⟨Z526,Z1497,Z2457,(R Z3924 u43 43)⟩,⟨Z758,Z1603,Z2790,Z4019⟩,⟨(R u84 Z1001 84),(R u101 Z1899 101),Z3210,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4135 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),Z3300⟩,⟨(R u71 Z368 71),(R (R Z1313 u25 25) u58 58),(R u101 Z2307 101),Z3762⟩,⟨Z597,Z1527,(R u121 Z2523 121),Z3950⟩,⟨Z800,Z1656,Z2888,(R (R Z4046 u27 27) u56 56)⟩⟩,⟨⟨⟨Z87,(R Z4154 u56 56),Z87,Z87⟩,Z1124,(R u121 Z2100 121),Z3382⟩,⟨Z453,(R Z1389 u123 123),Z2348,Z3873⟩,⟨Z681,Z1544,(R u116 Z2674 116),Z3970⟩,⟨Z859,Z1753,(R u121 Z2978 121),Z4066⟩⟩,⟨⟨Z185,Z1196,Z2169,Z3563⟩,⟨Z483,(R u84 Z1431 84),Z2377,Z3907⟩,⟨(R u7 Z716 7),Z1585,(R u101 Z2745 101),Z4006⟩,⟨(R u84 Z905 84),(R u116 Z1858 116),(R u121 Z3150 121),Z4089⟩⟩,⟨⟨(R u7 Z311 7),(R u84 Z1227 84),(R u60 Z2242 60),Z3620⟩,⟨Z538,Z1501,Z2462,(R Z3929 u51 51)⟩,⟨Z771,Z1607,Z2796,(R Z4026 u43 43)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R u37 Z1910 37),Z3257,(R Z4113 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4140 u43 43),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1100,(R Z2035 u56 56),(R Z3316 u124 124)⟩,⟨(R u1 Z398 1),Z1333,(R u101 Z2316 101),Z3780⟩,⟨Z626,Z1532,Z2537,(R Z3956 u56 56)⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),(R u116 Z2902 116),Z4052⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4160 u51 51),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1129,Z2112,Z3424⟩,⟨Z459,(R Z1393 u123 123),Z2362,Z3878⟩,⟨Z688,Z1549,(R u116 (R u84 Z2683 84) 116),Z3974⟩,⟨Z884,Z1761,(R u121 Z2982 121),(R Z4071 u43 43)⟩⟩,⟨⟨Z284,Z1212,(R Z2220 u123 123),Z3569⟩,⟨Z488,(R (R Z1469 u25 25) u61 61),Z2382,Z3912⟩,⟨(R u71 Z739 71),Z1590,Z2762,Z4010⟩,⟨(R u84 Z945 84),(R u37 (R Z1888 u5 5) 37),(R (R Z3181 u58 58) u61 61),(R Z4094 u51 51)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1270 121),Z2253,Z3661⟩,⟨Z546,Z1506,Z2472,Z3936⟩,⟨Z778,Z1627,Z2801,Z4032⟩,⟨Z1028,(R u101 Z1933 101),(R Z3262 u123 123),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4124 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1054,(R u101 Z1938 101),Z3280⟩,⟨(R u7 Z340 7),(R u121 Z1279 121),Z2264,Z3689⟩,⟨Z572,Z1513,Z2482,(R Z3943 u27 27)⟩,⟨Z791,Z1632,Z2837,(R Z4038 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4146 u43 43) u63 63),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1108,Z2055,Z3322⟩,⟨(R u65 Z431 65),Z1338,Z2332,Z3859⟩,⟨(R Z646 u69 69),Z1537,(R u116 Z2583 116),(R Z3963 u27 27)⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1704 65) 101),(R u121 Z2934 121),(R Z4057 u43 43)⟩⟩,⟨⟨Z141,(R u71 Z1167 71),Z2150,Z3439⟩,⟨Z472,(R u60 Z1413 60),Z2370,Z3897⟩,⟨Z698,Z1556,(R u37 Z2710 37),Z3999⟩,⟨Z895,Z1814,(R u121 Z3132 121),Z4077⟩⟩,⟨⟨Z289,(R u84 Z1220 84),(R u60 Z2235 60),Z3612⟩,⟨Z520,Z1494,Z2427,Z3921⟩,⟨(R u71 Z748 71),Z1597,Z2783,(R Z4016 u63 63)⟩,⟨(R u84 Z997 84),(R u101 Z1895 101),Z3207,(R Z4102 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4131 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1070 u69 69),(R u37 (R u7 Z1962 7) 37),Z3294⟩,⟨(R u71 Z365 71),(R (R Z1310 u25 25) u58 58),(R Z2274 u124 124),Z3713⟩,⟨Z593,Z1517,Z2486,Z3947⟩,⟨Z797,Z1653,Z2855,(R Z4043 u27 27)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4151,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1121,Z2060,Z3339⟩,⟨Z444,Z1378,Z2342,Z3864⟩,⟨Z652,Z1541,Z2632,Z3967⟩,⟨(R u65 Z851 65),Z1734,(R u121 Z2944 121),(R Z4061 u56 56)⟩⟩,⟨⟨(R u84 Z179 84),(R u71 Z1175 71),Z2166,Z3534⟩,⟨Z480,(R u84 Z1425 84),Z2374,Z3903⟩,⟨Z702,Z1582,(R u101 Z2738 101),Z4003⟩,⟨(R u84 Z902 84),(R Z1839 u52 52),(R u121 Z3143 121),Z4086⟩⟩,⟨⟨(R Z298 u69 69),Z1224,(R u60 Z2239 60),Z3616⟩,⟨Z529,Z1498,Z2458,Z3925⟩,⟨Z764,Z1604,Z2793,Z4021⟩,⟨(R u84 Z1002 84),(R u101 Z1901 101),Z3247,(R Z4109 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4136 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u101 (R u71 Z1997 71) 101),Z3304⟩,⟨(R u71 Z370 71),Z1325,(R u101 Z2310 101),Z3763⟩,⟨Z598,Z1528,(R u121 Z2525 121),Z3953⟩,⟨Z801,Z1657,(R u116 Z2890 116),(R Z4048 u27 27)⟩⟩,⟨⟨⟨Z88,Z4156,Z88,Z88⟩,Z1126,(R u121 Z2102 121),Z3384⟩,⟨Z454,(R Z1390 u123 123),Z2358,Z3874⟩,⟨Z682,Z1545,(R u116 (R u84 Z2677 84) 116),Z3971⟩,⟨Z864,Z1755,(R u121 Z2979 121),Z4067⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1205 u20 20) u56 56),Z2203,Z3564⟩,⟨Z485,(R u84 Z1434 84),Z2378,Z3908⟩,⟨(R u7 Z722 7),Z1586,Z2748,Z4007⟩,⟨Z907,(R u37 Z1873 37),Z3158,Z4090⟩⟩,⟨⟨(R u7 Z315 7),Z1228,(R u60 Z2243 60),Z3633⟩,⟨Z540,Z1502,Z2463,(R Z3930 u51 51)⟩,⟨Z774,Z1609,Z2797,Z4027⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u37 Z1911 37),(R Z3258 u123 123),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4141 u43 43),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1103,Z2051,Z3317⟩,⟨(R u65 Z415 65),Z1334,(R u101 Z2317 101),Z3823⟩,⟨Z628,Z1533,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3958⟩,⟨Z806,(R u37 (R u1 Z1672 1) 37),Z2909,Z4053⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4161 u51 51) u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1132 7),Z2117,Z3425⟩,⟨Z460,Z1394,Z2365,Z3879⟩,⟨Z690,Z1550,(R u116 (R u84 Z2686 84) 116),(R Z3975 u51 51)⟩,⟨(R Z887 u20 20),Z1762,(R Z2998 u124 124),Z4072⟩⟩,⟨⟨Z285,(R u84 Z1213 84),(R Z2221 u123 123),Z3570⟩,⟨Z490,(R (R Z1470 u25 25) u61 61),Z2411,Z3913⟩,⟨(R u71 Z740 71),Z1591,Z2770,Z4011⟩,⟨(R u84 Z947 84),(R u101 Z1889 101),(R (R Z3183 u58 58) u61 61),(R Z4095 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1271 121),Z2254,Z3663⟩,⟨Z567,Z1507,Z2473,(R Z3937 u63 63)⟩,⟨Z785,Z1628,Z2802,(R Z4033 u63 63)⟩,⟨Z1032,(R u101 Z1934 101),(R Z3263 u123 123),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4125 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1056,(R u101 Z1939 101),(R u60 Z3283 60)⟩,⟨(R u7 Z344 7),(R u121 Z1280 121),Z2267,Z3708⟩,⟨Z577,Z1514,Z2483,Z3944⟩,⟨Z794,Z1634,Z2841,(R Z4040 u27 27)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4147,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1109,Z2056,Z3324⟩,⟨Z436,Z1339,Z2335,Z3860⟩,⟨(R Z647 u69 69),Z1538,Z2592,Z3964⟩,⟨(R u65 Z845 65),Z1712,(R u121 Z2939 121),Z4058⟩⟩,⟨⟨Z159,(R u71 Z1169 71),Z2154,Z3443⟩,⟨Z476,Z1421,Z2371,Z3898⟩,⟨Z699,(R (R Z1579 u27 27) u63 63),(R u101 Z2729 101),(R Z4000 u27 27)⟩,⟨Z897,Z1817,(R u121 Z3137 121),(R Z4078 u63 63)⟩⟩,⟨⟨Z290,(R u84 Z1221 84),Z2236,Z3613⟩,⟨Z522,Z1495,Z2430,Z3922⟩,⟨(R u71 Z749 71),Z1598,Z2784,(R Z4017 u27 27)⟩,⟨(R u84 Z999 84),(R u101 Z1896 101),Z3208,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4133,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),Z3298⟩,⟨(R u71 Z366 71),(R (R Z1311 u25 25) u58 58),(R Z2275 u124 124),Z3759⟩,⟨Z595,Z1518,Z2487,Z3948⟩,⟨Z798,Z1654,Z2858,(R Z4044 u27 27)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4152 u63 63),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1122,(R u121 Z2093 121),Z3352⟩,⟨Z450,Z1379,Z2345,Z3866⟩,⟨Z679,Z1542,Z2639,Z3968⟩,⟨(R u65 Z853 65),Z1749,(R (R u121 Z2945 121) u123 123),Z4063⟩⟩,⟨⟨(R u84 Z181 84),Z1182,Z2167,Z3545⟩,⟨Z481,Z1426,Z2375,Z3904⟩,⟨Z703,Z1583,(R u101 Z2740 101),Z4004⟩,⟨(R u84 Z903 84),Z1845,(R u121 Z3144 121),(R Z4087 u43 43)⟩⟩,⟨⟨(R u7 Z304 7),(R u84 Z1225 84),(R u60 Z2240 60),Z3618⟩,⟨Z531,Z1499,Z2460,Z3926⟩,⟨Z768,Z1605,Z2794,Z4023⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u101 (R Z1904 u69 69) 101),Z3252,(R Z4110 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1089,(R u101 (R u71 Z1999 71) 101),Z3310⟩,⟨Z386,Z1328,(R u101 Z2311 101),Z3776⟩,⟨Z599,Z1529,(R u121 Z2529 121),Z3954⟩,⟨Z802,Z1658,Z2894,(R (R Z4049 u27 27) u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4157 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1127,(R u121 Z2106 121),Z3385⟩,⟨Z455,(R Z1391 u123 123),Z2359,Z3875⟩,⟨Z685,Z1546,(R u116 Z2679 116),(R Z3972 u43 43)⟩,⟨Z873,Z1758,(R u121 Z2980 121),Z4069⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1209 84),(R Z2217 u123 123),Z3566⟩,⟨Z486,(R u84 Z1437 84),Z2380,Z3910⟩,⟨(R u7 Z725 7),Z1588,Z2753,Z4008⟩,⟨Z909,(R u37 Z1879 37),(R (R Z3179 u58 58) u61 61),Z4092⟩⟩,⟨⟨(R u7 Z316 7),(R u121 Z1265 121),Z2250,Z3645⟩,⟨Z541,Z1503,Z2464,(R Z3931 u56 56)⟩,⟨Z775,Z1612,Z2799,(R Z4029 u51 51)⟩,⟨(R u84 Z1017 84),(R u37 Z1913 37),(R Z3259 u123 123),Z4115⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4142 u43 43) u51 51),Z35,Z35⟩,Z1104,Z2052,Z3318⟩,⟨(R u65 Z418 65),Z1335,(R u101 Z2320 101),Z3830⟩,⟨Z631,Z1534,(R (R (R Z2563 u49 49) u52 52) u58 58),(R Z3959 u63 63)⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),(R u121 Z2931 121),Z4054⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4163 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1137 7),(R (R Z2138 u41 41) u58 58),Z3433⟩,⟨Z467,Z1406,Z2367,Z3881⟩,⟨Z691,Z1551,(R u116 (R u84 Z2689 84) 116),(R Z3976 u56 56)⟩,⟨(R u84 Z891 84),(R (R Z1791 u43 43) u51 51),(R u60 (R u59 Z3059 59) 60),Z4073⟩⟩,⟨⟨Z286,(R u84 Z1215 84),(R Z2222 u123 123),Z3589⟩,⟨Z491,(R (R Z1472 u25 25) u61 61),Z2414,Z3914⟩,⟨(R u71 Z742 71),Z1592,Z2771,(R Z4012 u51 51)⟩,⟨(R u84 Z948 84),(R u101 Z1890 101),(R Z3184 u58 58),(R Z4096 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1274 121),Z2256,Z3665⟩,⟨Z569,Z1510,Z2475,(R Z3938 u63 63)⟩,⟨Z787,Z1629,Z2804,(R Z4034 u27 27)⟩,⟨Z1038,(R u101 Z1935 101),Z3264,Z4121⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1797603 ok1797603)
