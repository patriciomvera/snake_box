import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 127005875314855) (lf 123159530176596) (lf 127005875314855) (lf 127005875314855)) (lf 869298094524989600) (lf 108203214782563297027211302)) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (lf 11879702699) (lf 15906513101) (lf 140203907735787)) (node (node (lf 84628054252196339615170568) (lf 131951596797976) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 34638441930791) (lf 122610110882003) (lf 1144050110474928310)) (node (node (lf 14966579355) (lf 12482838586) (lf 14966579355) (lf 14966579355)) (lf 12685107373) (lf 15101304989) (lf 3178761))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582280) (lf 139653278580836) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55531042021381) (lf 7584161893)) (node (node (lf 12013723795) (lf 10201653272) (lf 12013723795) (lf 12013723795)) (lf 26941055115281) (lf 53331750395977) (lf 132507057660081)) (node (node (lf 7969822190145161576596) (lf 126454307012636) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653868811560468630) (lf 5973401625) (lf 16846266557)) (node (node (lf 106113677910169) (lf 117660629778496) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244535) (lf 123710025195679) (lf 3375385))) (node (node (node (lf 92919001391241) (lf 3277149) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 44535120453701) (lf 15906726059)) (node (node (lf 10537345173) (lf 1105999) (lf 10537345173) (lf 10537345173)) (lf 132504104607917) (lf 14698586323) (lf 1007699)) (node (node (lf 18143888236565) (lf 126455112319016) (lf 18143888236565) (lf 18143888236565)) (lf 106115288719529) (lf 119311374647448) (lf 1148555360443678942)) (node (node (lf 1335331) (lf 15301640259) (lf 1335331) (lf 1335331)) (lf 106115691372719) (lf 123709890961569) (lf 3375401))) (node (node (node (lf 1187975) (lf 3506535) (lf 1187975) (lf 1187975)) (lf 90673421238059478307602444) (lf 1925325) (lf 16175177957)) (node (node (lf 100615985504407) (lf 85772107743256) (lf 100615985504407) (lf 100615985504407)) (lf 1466515) (lf 121510330785941) (lf 2023543)) (node (node (lf 8117414157133615890572) (lf 131952938975276) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 94905178115550791936065562) (lf 16846119067) (lf 3162371)) (node (node (lf 10773348923200854310916) (lf 17046683720) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1581121) (lf 107598678076773038304280644) (lf 3424567)))) (node (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 139652204838996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 811075) (lf 135255433986214)) (node (node (lf 14027071633) (lf 3449251) (lf 14027071633) (lf 14027071633)) (lf 11745452199) (lf 14832738445) (lf 140203907735727)) (node (node (lf 84122774184073) (lf 100066027552796) (lf 84122774184073) (lf 84122774184073)) (lf 93694038668630720082395158) (lf 8191327264458147414166) (lf 8255266875)) (node (node (lf 18144022470681) (lf 117660227125306) (lf 18144022470681) (lf 18144022470681)) (lf 12685107373) (lf 8265136760400524181660) (lf 3326217))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (lf 101166882300070) (lf 125908377247941) (lf 7047258153)) (node (node (lf 1220629) (lf 11275395112) (lf 1220629) (lf 1220629)) (lf 62125695672337) (lf 123709085556881) (lf 132507124760752)) (node (node (lf 1269787) (lf 100066832859176) (lf 1269787) (lf 1269787)) (lf 4362543159) (lf 5973385289) (lf 16779149500)) (node (node (lf 106113677893785) (lf 131954281152576) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211743) (lf 140202699612375) (lf 3490073))) (node (node (node (lf 24740957888517) (lf 3318163) (lf 24740957888517) (lf 24740957888517)) (lf 1053937981860438178) (lf 99135754527527676485877828) (lf 1941613)) (node (node (lf 954848893111279762) (lf 14362001415) (lf 954848893111279762) (lf 954848893111279762)) (lf 132504104607889) (lf 14698569875) (lf 679987)) (node (node (lf 85835946946058649289785356) (lf 102266124582956) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12953526425) (lf 6376104027) (lf 1148553160883421374)) (node (node (lf 11476983971) (lf 16107044931) (lf 11476983971) (lf 11476983971)) (lf 140200686117023) (lf 1013431976714698912) (lf 3522857))) (node (node (node (lf 1302663) (lf 3162479) (lf 1302663) (lf 1302663)) (lf 1062952877965025420) (lf 1925315) (lf 15906676941)) (node (node (lf 118209782145171) (lf 102264782405656) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 121510330671253) (lf 974903)) (node (node (lf 2080595991) (lf 12214403126) (lf 2080595991) (lf 2080595991)) (lf 9224227824150620029098) (lf 51133398294557) (lf 3252619)) (node (node (lf 30239724216359) (lf 14362992726) (lf 30239724216359) (lf 30239724216359)) (lf 4362592305) (lf 107598678076773038304034852) (lf 3309881)))) (node (node (node (node (lf 872488965) (lf 3408201) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 131955757547606) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 57731273498697)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 647239) (lf 9372022478413690945710)) (node (node (lf 101715631349911) (lf 13087506460) (lf 101715631349911) (lf 101715631349911)) (lf 93696104730989123407757334) (lf 9076798001593970114710) (lf 2056411)) (node (node (lf 35736342732825) (lf 131953878499386) (lf 35736342732825) (lf 35736342732825)) (lf 1581245) (lf 53332690034719) (lf 3244303))) (node (node (node (lf 40133852209157) (lf 3539285) (lf 40133852209157) (lf 40133852209157)) (lf 101166882300040) (lf 1630279) (lf 62129453998121)) (node (node (lf 15944596496389) (lf 12214919222) (lf 15944596496389) (lf 15944596496389)) (lf 91882494649641645491191824) (lf 1080978823360118928) (lf 958563)) (node (node (lf 87421711769747) (lf 13087604776) (lf 87421711769747) (lf 87421711769747)) (lf 35737953443865) (lf 53332287234073) (lf 2089087)) (node (node (lf 123708011454621) (lf 1597519) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705591) (lf 9371950412022486253726) (lf 3490079))) (node (node (node (lf 112711552966797) (lf 3391845) (lf 112711552966797) (lf 112711552966797)) (lf 59926672416805) (lf 647245) (lf 62129722662989)) (node (node (lf 30238650343447) (lf 15301640199) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 46734814781461) (lf 2023603)) (node (node (lf 85837127663781805736230924) (lf 11543314476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1531963) (lf 14967087323) (lf 1040449)) (node (node (lf 24741763391523) (lf 647240) (lf 24741763391523) (lf 24741763391523)) (lf 140200551866543) (lf 7181475939) (lf 3391789))) (node (node (node (lf 1695919) (lf 3309935) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 5436448837) (lf 1957999)) (node (node (lf 7896026205551489900678) (lf 10201137176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685041813) (lf 990909030104334484) (lf 7986798647)) (node (node (lf 6375858207) (lf 117659958689846) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 12839366271999406604316) (lf 3350935)) (node (node (lf 56628540137507) (lf 15302516836) (lf 56628540137507) (lf 56628540137507)) (lf 4362543137) (lf 1876164) (lf 3522875)))) (node (node (node (node (lf 2483200005) (lf 3162443) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061833) (lf 131956428636256) (lf 31339370061833) (lf 31339370061833)) (lf 46734143692805) (lf 62129454243881)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (lf 35737416622125) (lf 1695943) (lf 7584211025)) (node (node (lf 119309428007061) (lf 116558702215196) (lf 119309428007061) (lf 119309428007061)) (lf 9076653869361651925158) (lf 48934106603545) (lf 17114816699)) (node (node (lf 35736342700049) (lf 12885491776) (lf 35736342700049) (lf 35736342700049)) (lf 1548461) (lf 105785658228184424664121374) (lf 3440913))) (node (node (node (lf 40134926082057) (lf 3490135) (lf 40134926082057) (lf 40134926082057)) (lf 58827831877675) (lf 98531217821735768159698950) (lf 7315742763)) (node (node (lf 86321931657363) (lf 12886007872) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607919) (lf 5704933395) (lf 974947)) (node (node (lf 981871590655615122) (lf 116559507521576) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511056563710617518104) (lf 119311441764505) (lf 115457101795695841518534718)) (node (node (lf 123708011454609) (lf 14362001475) (lf 123708011454609) (lf 123708011454609)) (lf 106115691405495) (lf 123710025212121) (lf 3211559))) (node (node (node (lf 647185) (lf 3539301) (lf 647185) (lf 647185)) (lf 90671650296583557193433100) (lf 12175328519692063703106) (lf 132507057873125)) (node (node (lf 47832447049751) (lf 16107044871) (lf 47832447049751) (lf 47832447049751)) (lf 3959840787) (lf 102762974708232082422267924) (lf 137455463973042)) (node (node (lf 103914654638229) (lf 117659287601196) (lf 103914654638229) (lf 103914654638229)) (lf 94902964506261946789871642) (lf 14967070931) (lf 925761)) (node (node (lf 55528357437477) (lf 15033172040) (lf 55528357437477) (lf 55528357437477)) (lf 7084410014100092207262) (lf 7181459491) (lf 3244337))) (node (node (node (lf 3288473609) (lf 3359091) (lf 3288473609) (lf 3288473609)) (lf 4228243495) (lf 7315496973) (lf 69826438291503)) (node (node (lf 13745439023113) (lf 117657945423896) (lf 13745439023113) (lf 13745439023113)) (lf 12349489300) (lf 103367511432038939215151174) (lf 17114783927)) (node (node (lf 12819112095) (lf 131953610063926) (lf 12819112095) (lf 12819112095)) (lf 35738221912093) (lf 14832853149) (lf 3514795)) (node (node (lf 100616656707747) (lf 16107823216) (lf 100616656707747) (lf 100616656707747)) (lf 869299194305118384) (lf 108203214782563847118798918) (lf 3375425))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059360931) (lf 125358553464916) (lf 100617059360931) (lf 100617059360931)) (lf 565315) (lf 135255904018630)) (node (node (lf 11879456905) (lf 3375481) (lf 11879456905) (lf 11879456905)) (lf 11879702695) (lf 14832738501) (lf 132507192090799)) (node (node (lf 84628054252200188107210760) (lf 139648178307096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772698647) (lf 122610110881991) (lf 13872483031964266987576)) (node (node (lf 12819095703) (lf 12482895930) (lf 12819095703) (lf 12819095703)) (lf 12685107357) (lf 14832804045) (lf 3211529))) (node (node (node (lf 581639) (lf 3440973) (lf 581639) (lf 581639)) (node (lf 89464347826477860678565896) (lf 131956831289446) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 97926090784102505085681668) (lf 62129454227529)) (node (node (lf 14161207443) (lf 10469212167) (lf 14161207443) (lf 14161207443)) (lf 62125695672361) (lf 53331750363153) (lf 132507124990160)) (node (node (lf 7969822186296669536392) (lf 131951865233436) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 53332287332425) (lf 16846135485)) (node (node (lf 123705863954585) (lf 123158187999296) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244527) (lf 140202833862871) (lf 3408153))) (node (node (node (lf 83572548509830) (lf 3211615) (lf 83572548509830) (lf 83572548509830)) (lf 102815948431523) (lf 40136939708425) (lf 16040943787)) (node (node (lf 117108525703317) (lf 1695879) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 14295916691) (lf 1007667)) (node (node (lf 15944730714125) (lf 131952670539816) (lf 15944730714125) (lf 15944730714125)) (lf 106115288719513) (lf 123159866687640) (lf 1148555360443678910)) (node (node (lf 2617548835) (lf 15302418532) (lf 2617548835) (lf 2617548835)) (lf 106115691372703) (lf 123709622460577) (lf 3408169))) (node (node (node (lf 1302673) (lf 3539303) (lf 1302673) (lf 1302673)) (lf 103915728511147) (lf 1794255) (lf 132507057823949)) (node (node (lf 118208171548823) (lf 92369177608216) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 117112149942421) (lf 1040503)) (node (node (lf 1302559) (lf 139649520484396) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 9224371956933029675162) (lf 3187075)) (node (node (lf 1368103) (lf 14227767375) (lf 1368103) (lf 1368103)) (lf 4362592317) (lf 107598678076773038304280612) (lf 3473719)))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 123159664394326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1614019) (lf 1108016365720617126)) (node (node (lf 14027202705) (lf 3473785) (lf 14027202705) (lf 14027202705)) (lf 12819226795) (lf 15906480269) (lf 140203773485287)) (node (node (lf 101715094462613) (lf 102265050841116) (lf 101715094462613) (lf 101715094462613)) (lf 93696104730989123407855654) (lf 9076798002144061571222) (lf 8255135803)) (node (node (lf 35736342749213) (lf 123157785346106) (lf 35736342749213) (lf 35736342749213)) (lf 12685107357) (lf 1826911) (lf 3244301))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (lf 96768366002312) (lf 116561924366530) (lf 57731139051561)) (node (node (lf 15944596496403) (lf 11543085063) (lf 15944596496403) (lf 15944596496403)) (lf 35737416572945) (lf 132505178579089) (lf 132506990543024)) (node (node (lf 32437673631771) (lf 102265856147496) (lf 32437673631771) (lf 32437673631771)) (lf 31339772715033) (lf 48933972287513) (lf 16779018428)) (node (node (lf 123705863938201) (lf 139650862661696) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956087) (lf 140202699579551) (lf 3522841))) (node (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (lf 1053944579064430763) (lf 99135754527523827993837576) (lf 62129722712165)) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 8043744303020015894674) (lf 111830139851395718072385586)) (node (node (lf 85837127663781805736280084) (lf 105564659515436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416524441) (lf 6376087635) (lf 9408965512754617893054)) (node (node (lf 12013854883) (lf 16107724912) (lf 12013854883) (lf 12013854883)) (lf 105015911309487) (lf 1013431976446263456) (lf 3195179))) (node (node (node (lf 1433735) (lf 3211631) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 1925339) (lf 15906676909)) (node (node (lf 118209782210711) (lf 105563317338136) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 990910679573217476) (lf 8523800679)) (node (node (lf 6375596059) (lf 12214460470) (lf 6375596059) (lf 6375596059)) (lf 9224227824150620029082) (lf 53332555767885) (lf 3285391)) (node (node (lf 56628003282983) (lf 15033172047) (lf 56628003282983) (lf 56628003282983)) (lf 4362592289) (lf 15839568068) (lf 3359035)))) (node (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 139652339056726) (lf 22542605918217) (lf 22542605918217)) (lf 46734412161093) (lf 57731273498665)) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 778319) (lf 1974385)) (node (node (lf 119307817394327) (lf 10469572636) (lf 119307817394327) (lf 119307817394327)) (lf 105015642841239) (lf 1777753) (lf 2056379)) (node (node (lf 53328528777241) (lf 139650460008506) (lf 53328528777241) (lf 53328528777241)) (lf 12953559213) (lf 69825498701855) (lf 3260687))) (node (node (node (lf 40134925950981) (lf 3359063) (lf 40134925950981) (lf 40134925950981)) (lf 1400875) (lf 56630687899719) (lf 7047028777)) (node (node (lf 46731190542357) (lf 12482723847) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783085) (lf 1728595) (lf 958547)) (node (node (lf 102815008792731) (lf 11274879016) (lf 102815008792731) (lf 102815008792731)) (lf 4362543145) (lf 6510288921) (lf 8523735135)) (node (node (lf 106113677861009) (lf 1695939) (lf 106113677861009) (lf 106113677861009)) (lf 69823216672815) (lf 1843297) (lf 3359011))) (node (node (node (lf 94568470151309) (lf 3424613) (lf 94568470151309) (lf 94568470151309)) (lf 59926672416781) (lf 876621) (lf 62129722662957)) (node (node (lf 47830836387863) (lf 15301927012) (lf 47830836387863) (lf 47830836387863)) (lf 3691405347) (lf 102762974726248130400632900) (lf 2056403)) (node (node (lf 103914654638235) (lf 11543371820) (lf 103914654638235) (lf 103914654638235)) (lf 34638576115739) (lf 14832853203) (lf 8523751521)) (node (node (lf 55528088969251) (lf 1695816) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866527) (lf 6778806307) (lf 3440941))) (node (node (node (lf 927837191354318982) (lf 3342703) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 6241755205) (lf 62129856929895)) (node (node (lf 7896026205551422750854) (lf 10201194520) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685090965) (lf 990910679573102740) (lf 7986667575)) (node (node (lf 86441664369572614550798358) (lf 123157516910646) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738222026797) (lf 123709890978005) (lf 3416479)) (node (node (lf 56628540203047) (lf 15435874383) (lf 56628540203047) (lf 56628540203047)) (lf 96716463925156082222497824) (lf 15839568068) (lf 3244349)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3195211) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 89462576903014139050622984) (lf 139653010145376) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55530236715013) (lf 7047274569)) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (lf 35737416622121) (lf 1827023) (lf 111225344864161882050265136)) (node (node (lf 119309428072601) (lf 117658213859356) (lf 119309428072601) (lf 119309428072601)) (lf 9076653869361651925142) (lf 6510288983) (lf 16846250171)) (node (node (lf 53328528744465) (lf 12885549120) (lf 53328528744465) (lf 53328528744465)) (lf 1548445) (lf 105785658223678075989245982) (lf 3391763))) (node (node (node (lf 79790579942186610048679940) (lf 3539287) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58827831894059) (lf 963883583311200390) (lf 7449960547)) (node (node (lf 10268876947) (lf 1597575) (lf 10268876947) (lf 10268876947)) (lf 106114751766697) (lf 6107619411) (lf 974931)) (node (node (lf 981886983952629915) (lf 117659019165736) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953526455) (lf 123709622509721) (lf 140204310388959)) (node (node (lf 7084274890716363292816) (lf 14362894422) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405487) (lf 123710025212113) (lf 3227943))) (node (node (node (lf 647199) (lf 3359079) (lf 647199) (lf 647199)) (lf 90673421238059478307651620) (lf 1695949) (lf 16175177963)) (node (node (lf 84023517546408279781031942) (lf 16107233392) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499315) (lf 102762974726246480931749908) (lf 958565)) (node (node (lf 121506840682645) (lf 123156845821996) (lf 121506840682645) (lf 121506840682645)) (lf 94905178124558541550665770) (lf 16846151899) (lf 794689)) (node (node (lf 55528088969221) (lf 15301640264) (lf 55528088969221) (lf 55528088969221)) (lf 9371810785588751483038) (lf 1876069) (lf 3309873))) (node (node (node (lf 5435957257) (lf 3391859) (lf 5435957257) (lf 5435957257)) (lf 7449468967) (lf 100344827939109294114897932) (lf 110621361578709332567638062)) (node (node (lf 31337759301641) (lf 123155503644696) (lf 31337759301641) (lf 31337759301641)) (lf 12617924756) (lf 103367511432038939215151126) (lf 16577781975)) (node (node (lf 14966595743) (lf 139650191573046) (lf 14966595743) (lf 14966595743)) (lf 1423172670715281436) (lf 123709890928845) (lf 3522821)) (node (node (lf 127004935774371) (lf 17046683727) (lf 127004935774371) (lf 127004935774371)) (lf 869299194305118368) (lf 108203214782563847118798886) (lf 3408193))))) (node (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 126458065109076) (lf 127005875298467) (lf 127005875298467)) (lf 581699) (lf 135255904018598)) (node (node (lf 14026940553) (lf 3408249) (lf 14026940553) (lf 14026940553)) (lf 12819243183) (lf 15906480325) (lf 140203907735783)) (node (node (lf 84628054252200188107194376) (lf 92369446043676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 30239992635415) (lf 122609976631495) (lf 2056315)) (node (node (lf 14966841503) (lf 13893058618) (lf 14966841503) (lf 14966841503)) (lf 1548475) (lf 14832803997) (lf 3227913))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (node (lf 97318121824393) (lf 139653412798566) (lf 97318121824393) (lf 97318121824393)) (lf 97926681079912863791333380) (lf 62129454227497)) (node (node (lf 12013756563) (lf 10470088732) (lf 12013756563) (lf 12013756563)) (lf 35737416605713) (lf 101553901350691461298487312) (lf 132507124990128)) (node (node (lf 7969822190145161576584) (lf 139648446742556) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558569) (lf 6510288981) (lf 15906611389)) (node (node (lf 123708011454623) (lf 125357211287616) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244511) (lf 123710025162911) (lf 3424537))) (node (node (node (lf 92368641532038) (lf 3244383) (lf 92368641532038) (lf 92368641532038)) (lf 129204227498147) (lf 48933166964745) (lf 16846250155)) (node (node (lf 14295441557) (lf 14227767303) (lf 14295441557) (lf 14295441557)) (lf 132504104607913) (lf 14698602707) (lf 811091)) (node (node (lf 51129237069845) (lf 139649252048936) (lf 51129237069845) (lf 51129237069845)) (lf 101717107875993) (lf 123159866671256) (lf 1148555360443547838)) (node (node (lf 2886000675) (lf 15435874371) (lf 2886000675) (lf 2886000675)) (lf 140200686117047) (lf 1013431976714764496) (lf 3424553))) (node (node (node (lf 1433745) (lf 3441003) (lf 1433745) (lf 1433745)) (lf 103915728511117) (lf 1925327) (lf 16175177933)) (node (node (lf 118209782161559) (lf 94568200896536) (lf 118209782161559) (lf 118209782161559)) (lf 12282388643) (lf 121510599237781) (lf 974951)) (node (node (lf 4228128799) (lf 105565330604086) (lf 4228128799) (lf 4228128799)) (lf 105016045559963) (lf 1810525) (lf 3195139)) (node (node (lf 30239321546787) (lf 14228774996) (lf 30239321546787) (lf 30239321546787)) (lf 4362592313) (lf 107598382910851810972958756) (lf 3506487)))) (node (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 8486322024707362447494) (lf 125358687682646) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1630403) (lf 62129454243941)) (node (node (lf 7674638256168252833928) (lf 3506553) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452267) (lf 8707854109071898083468) (lf 140203773452463)) (node (node (lf 119307280507029) (lf 105563585773596) (lf 119307280507029) (lf 119307280507029)) (lf 93696104730989123407855638) (lf 9076770979996205891734) (lf 2089211)) (node (node (lf 35736342749209) (lf 125356808634426) (lf 35736342749209) (lf 35736342749209)) (lf 12953559213) (lf 53332690034775) (lf 3162383))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (lf 101166412513416) (lf 125358017388738) (lf 7584161865)) (node (node (lf 46730922074131) (lf 11543830572) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446953) (lf 132506252353681) (lf 974965)) (node (node (lf 32437539397651) (lf 105564391079976) (lf 32437539397651) (lf 32437539397651)) (lf 3825655849) (lf 5973385241) (lf 137454792966332)) (node (node (lf 106113677893777) (lf 589891) (lf 106113677893777) (lf 106113677893777)) (lf 34638576148527) (lf 8265145767599913156766) (lf 3391773))) (node (node (node (lf 9887797112474236461060) (lf 3514795) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1417261) (lf 99135754527527676485877768) (lf 62129722712109)) (node (node (lf 30238247673875) (lf 15033171975) (lf 30238247673875) (lf 30238247673875)) (lf 8855234388183685070992) (lf 1744981) (lf 2056439)) (node (node (lf 85837127663781805736280076) (lf 11543273516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115288604825) (lf 8255168603) (lf 1040497)) (node (node (lf 12013887651) (lf 17046683715) (lf 12013887651) (lf 12013887651)) (lf 105015911309471) (lf 1013430876934635680) (lf 3244331))) (node (node (node (lf 1433759) (lf 3244399) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 1053962173398220994) (lf 15906480301)) (node (node (lf 6715326495144419672198) (lf 10201096216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685090995) (lf 990910679573217428) (lf 8523800631)) (node (node (lf 4228112407) (lf 13893025846) (lf 4228112407) (lf 4228112407)) (lf 9224227824150619963546) (lf 53332555767837) (lf 3293443)) (node (node (lf 56628540153895) (lf 15034081376) (lf 56628540153895) (lf 56628540153895)) (lf 4362575929) (lf 1933541) (lf 3391803)))) (node (node (node (node (lf 2483101701) (lf 3490121) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 125359358771296) (lf 57727649128487) (lf 57727649128487)) (lf 55530505183301) (lf 7584161895)) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 909391) (lf 62129856946257)) (node (node (lf 88520954912905) (lf 10469629980) (lf 88520954912905) (lf 88520954912905)) (lf 105015642742935) (lf 48934106603593) (lf 17114816747)) (node (node (lf 35736342732817) (lf 12885450816) (lf 35736342732817) (lf 35736342732817)) (lf 12953559197) (lf 52232909938719) (lf 3293455))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 22541666230281) (lf 22541666230281)) (lf 32438747504683) (lf 98530627489893313900199942) (lf 1925227)) (node (node (lf 46730922074117) (lf 12483354682) (lf 46730922074117) (lf 46730922074117)) (lf 106114751783081) (lf 5839167571) (lf 958515)) (node (node (lf 120409073885339) (lf 11274936360) (lf 120409073885339) (lf 120409073885339)) (lf 4362543129) (lf 5973286937) (lf 8523735103)) (node (node (lf 123705863905425) (lf 14227767363) (lf 123705863905425) (lf 123705863905425)) (lf 69823216672799) (lf 6510338129) (lf 3178789))) (node (node (node (lf 112161730035853) (lf 3457381) (lf 112161730035853) (lf 112161730035853)) (lf 59927477723173) (lf 745551) (lf 62129722466349)) (node (node (lf 47832447000599) (lf 15435874311) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 102762089264516544363790356) (lf 2056371)) (node (node (lf 103914386186389) (lf 13892943916) (lf 103914386186389) (lf 103914386186389)) (lf 34638576050203) (lf 16846135515) (lf 8523620417)) (node (node (lf 55528357404707) (lf 14227767368) (lf 55528357404707) (lf 55528357404707)) (lf 140200551833775) (lf 7181492323) (lf 3522861))) (node (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 7315497029) (lf 62129856929839)) (node (node (lf 1253401) (lf 13892780056) (lf 1253401) (lf 1253401)) (lf 12617973938) (lf 1761367) (lf 17114783975)) (node (node (lf 10805829787) (lf 125356540198966) (lf 10805829787) (lf 10805829787)) (lf 35738222026781) (lf 15101305051) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 15436734566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691421881) (lf 1892455) (lf 3211583)))) (node (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582308) (lf 126459138850916) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55531042086981) (lf 7047274537)) (node (node (lf 14161191059) (lf 3277185) (lf 14161191059) (lf 14161191059)) (lf 62125695688745) (lf 1958095) (lf 132507192107217)) (node (node (lf 6789122479188201341064) (lf 123155772080156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076626847213796245654) (lf 5973401673) (lf 16846119099)) (node (node (lf 53330676293657) (lf 13893107776) (lf 53330676293657) (lf 53330676293657)) (lf 12684992669) (lf 123710025195735) (lf 3522835))) (node (node (node (lf 79791760533807327459983364) (lf 3359067) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736874783114616866) (lf 1035941177349128326) (lf 109412288176133265261609002)) (node (node (lf 10537312403) (lf 589831) (lf 10537312403) (lf 10537312403)) (lf 132503030833321) (lf 5839151123) (lf 974899)) (node (node (lf 981886983952621714) (lf 123156577386536) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416639145) (lf 123709622493337) (lf 140204310388927)) (node (node (lf 8264866511433774596240) (lf 15033172035) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405471) (lf 123710025212065) (lf 3309863))) (node (node (node (lf 647215) (lf 3408231) (lf 647215) (lf 647215)) (lf 90673421238059478307651596) (lf 1679555) (lf 15906726117)) (node (node (lf 100615582834835) (lf 17046683655) (lf 100615582834835) (lf 100615582834835)) (lf 1532083) (lf 102762974726248130400518164) (lf 958549)) (node (node (lf 121506572181645) (lf 125355869110316) (lf 121506572181645) (lf 121506572181645)) (lf 94905178124558541550665754) (lf 14967070875) (lf 7584096321)) (node (node (lf 55528357404677) (lf 15435874376) (lf 55528357404677) (lf 55528357404677)) (lf 9371810785588483047582) (lf 64328745918501) (lf 3359031))) (node (node (node (lf 3288604689) (lf 3506547) (lf 3288604689) (lf 3288604689)) (lf 7449600047) (lf 14027432133) (lf 110621361574202983892762670)) (node (node (lf 84628054144109948558278664) (lf 125354526933016) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12617973908) (lf 103367511405016791359471638) (lf 16577781943)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (lf 12953559227) (lf 15101305045) (lf 3547567)) (node (node (lf 100617059377319) (lf 17047347326) (lf 100617059377319) (lf 100617059377319)) (lf 869299194305052832) (lf 108203214755541699262988326) (lf 3440961))))) (node (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 131955623329876) (lf 127005875364007) (lf 127005875364007)) (lf 680003) (lf 130857387475110)) (node (node (lf 11879587985) (lf 3424633) (lf 11879587985) (lf 11879587985)) (lf 16040468655) (lf 15906611405) (lf 132507192058031)) (node (node (lf 88520954929301) (lf 94568469331996) (lf 88520954929301) (lf 88520954929301)) (lf 34638307581975) (lf 9076798002144061571270) (lf 8523833403)) (node (node (lf 1318945) (lf 116560715481146) (lf 1318945) (lf 1318945)) (lf 103916399599773) (lf 14832738461) (lf 3293449))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (node (lf 828759099802173576) (lf 139654083887216) (lf 828759099802173576) (lf 828759099802173576)) (lf 97926681115943859833552900) (lf 7047258185)) (node (node (lf 7748434236364146507923) (lf 11274616839) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446957) (lf 132506252353741) (lf 1085498367919390896)) (node (node (lf 7969822190145161560200) (lf 94569274638376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558553) (lf 53332287332377) (lf 16779149532)) (node (node (lf 88521223381137) (lf 126456722931776) (lf 88521223381137) (lf 88521223381137)) (lf 35738356211759) (lf 140202833862815) (lf 3473689))) (node (node (node (lf 24740957921293) (lf 3277151) (lf 24740957921293) (lf 24740957921293)) (lf 837765199746654370) (lf 57729259970569) (lf 1126030764565946538)) (node (node (lf 14295474325) (lf 14228185172) (lf 14295474325) (lf 14295474325)) (lf 132503030800529) (lf 14430134419) (lf 811059)) (node (node (lf 51129237020685) (lf 100067101294636) (lf 51129237020685) (lf 51129237020685)) (lf 12953526441) (lf 1794139) (lf 1148555359906676926)) (node (node (lf 87650737709102135901454371) (lf 15436636262) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200686117039) (lf 1013431976714764448) (lf 3457321))) (node (node (node (lf 1695889) (lf 3457387) (lf 1695889) (lf 1695889)) (lf 1062952877763674252) (lf 1794243) (lf 16175177901)) (node (node (lf 100615985488019) (lf 100065759117336) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 119311307415701) (lf 974935)) (node (node (lf 6375612447) (lf 13087719478) (lf 6375612447) (lf 6375612447)) (lf 7010609527555859234970) (lf 53332555817045) (lf 3227907)) (node (node (lf 56627600613411) (lf 14362001487) (lf 56627600613411) (lf 56627600613411)) (lf 35738356162593) (lf 107598678058756990325784612) (lf 3522871)))) (node (node (node (node (lf 106663500726406) (lf 3375433) (lf 106663500726406) (lf 106663500726406)) (node (lf 8486322024707295297670) (lf 126458199326806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1728707) (lf 7047274597)) (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 663631) (lf 8855513644349823500462)) (node (node (lf 88520954929289) (lf 10469531676) (lf 88520954929289) (lf 88520954929289)) (lf 93696104703966975552176150) (lf 9076798002144061472918) (lf 2056427)) (node (node (lf 18143888220177) (lf 126456320278586) (lf 18143888220177) (lf 18143888220177)) (lf 12953559197) (lf 69825498701915) (lf 3211535))) (node (node (node (lf 22541666164741) (lf 3490133) (lf 22541666164741) (lf 22541666164741)) (lf 828759099802173576) (lf 125358554259650) (lf 7584161833)) (node (node (lf 46731190509587) (lf 12214255623) (lf 46731190509587) (lf 46731190509587)) (lf 62125695639569) (lf 1008921229322190992) (lf 1007733)) (node (node (lf 50031738724379) (lf 11274838056) (lf 50031738724379) (lf 50031738724379)) (lf 3825655833) (lf 6510288969) (lf 15839494332)) (node (node (lf 123705863938193) (lf 1597512) (lf 123705863938193) (lf 123705863938193)) (lf 34638576148511) (lf 9371954918371161129118) (lf 3522845))) (node (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (lf 26941055082509) (lf 99135754527527676485861384) (lf 59930565189677)) (node (node (lf 47830433718291) (lf 15033491552) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 51132995625029) (lf 2023635)) (node (node (lf 85837127663780156267462668) (lf 13087637548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 864792845495894168) (lf 104576584825608357357961242) (lf 1040481)) (node (node (lf 97867944738979) (lf 17047249022) (lf 97867944738979) (lf 97867944738979)) (lf 140200551866551) (lf 6913040483) (lf 3309867))) (node (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 1679437) (lf 8855504637150434525356)) (node (node (lf 7895918115861830975622) (lf 13087473688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416606357) (lf 972894631594852500) (lf 7986798679)) (node (node (lf 6375596055) (lf 116560447045686) (lf 6375596055) (lf 6375596055)) (lf 9224218816401005428890) (lf 51132995575837) (lf 3326211)) (node (node (lf 56628003266595) (lf 15301640271) (lf 56628003266595) (lf 56628003266595)) (lf 4362543153) (lf 15839568068) (lf 3440955)))) (node (node (node (node (lf 4630585349) (lf 3539273) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 126458870415456) (lf 57727112224777) (lf 57727112224777)) (lf 55531042054213) (lf 62129454243913)) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (lf 26941189365801) (lf 1712335) (lf 62129856946225)) (node (node (lf 101715631349909) (lf 13892812828) (lf 101715631349909) (lf 101715631349909)) (lf 7010591510958326464662) (lf 5973401685) (lf 17114816731)) (node (node (lf 53330676293661) (lf 13087801408) (lf 53330676293661) (lf 53330676293661)) (lf 12684992669) (lf 105784551419033653416149022) (lf 3326223))) (node (node (node (lf 40133852274697) (lf 3473751) (lf 40133852274697) (lf 40133852274697)) (lf 32438613270563) (lf 98531217785703672605851654) (lf 7449976939)) (node (node (lf 46731190509573) (lf 12885426183) (lf 46731190509573) (lf 46731190509573)) (lf 132503030849705) (lf 6107603027) (lf 1007735)) (node (node (lf 837756402579759250) (lf 13892911144) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825541145) (lf 123709622509781) (lf 69826438225983)) (node (node (lf 123708011454617) (lf 14228676692) (lf 123708011454617) (lf 123708011454617)) (lf 96114251527134608856825886) (lf 106389051217826615441096736) (lf 3309861))) (node (node (node (lf 385041) (lf 3506533) (lf 385041) (lf 385041)) (lf 59926403915789) (lf 876623) (lf 59930162339885)) (node (node (lf 47832446984211) (lf 15436144742) (lf 47832446984211) (lf 47832446984211)) (lf 3959840803) (lf 102762974726248130400632852) (lf 1728691)) (node (node (lf 121506572230805) (lf 116559775957036) (lf 121506572230805) (lf 121506572230805)) (lf 67624193450011) (lf 14832853147) (lf 925793)) (node (node (lf 24741763391493) (lf 14362001480) (lf 24741763391493) (lf 24741763391493)) (lf 140200551833759) (lf 6913024035) (lf 3359023))) (node (node (node (lf 1140957193) (lf 3482023) (lf 1140957193) (lf 1140957193)) (lf 4228243499) (lf 5167947789) (lf 69826572574823)) (node (node (lf 18143619768341) (lf 116558433779736) (lf 18143619768341) (lf 18143619768341)) (lf 103366442500244) (lf 48934106488855) (lf 17114783959)) (node (node (lf 10805829783) (lf 126456051843126) (lf 10805829783) (lf 10805829783)) (lf 33539064438813) (lf 14832853205) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 16107044943) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421873) (lf 57731273252903) (lf 3350935)))) (node (node (node (node (lf 188423) (lf 3260747) (lf 188423) (lf 188423)) (node (lf 89464347826474012186542088) (lf 131956697071716) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 46734412128261) (lf 57731273269289)) (node (node (lf 10403111059) (lf 10200743943) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 1712209) (lf 132507192107185)) (node (node (lf 7969714099905612644488) (lf 125354795368476) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653869361651826838) (lf 48934106505241) (lf 16846266589)) (node (node (lf 123705863954589) (lf 116561118134336) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 140202833862875) (lf 3277079))) (node (node (node (lf 79791760605864921497911300) (lf 3440987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736881380318601250) (lf 8486466157489704943750) (lf 16040960235)) (node (node (lf 14295408787) (lf 1105992) (lf 14295408787) (lf 14295408787)) (lf 106114751766673) (lf 14430150867) (lf 1007715)) (node (node (lf 1286173) (lf 125355600674856) (lf 1286173) (lf 1286173)) (lf 12416639129) (lf 123159866687700) (lf 140203773386943)) (node (node (lf 8265006124671624773776) (lf 15033983072) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117051) (lf 123709890961617) (lf 3326247))) (node (node (node (lf 9961593105864873607174) (lf 3457383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238057828838834188) (lf 1794253) (lf 15906726061)) (node (node (lf 118207768879251) (lf 17046757502) (lf 118207768879251) (lf 118207768879251)) (lf 1466531) (lf 121510330785989) (lf 7852564565)) (node (node (lf 8117414157133615939724) (lf 126455380754476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 94905178124558541550600218) (lf 14698569883) (lf 1729451533659799616)) (node (node (lf 10773096719422698307588) (lf 16107044936) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9371806279240076607646) (lf 59930162274341) (lf 3408183))) (node (node (node (lf 82209907429036952849055752) (lf 3539315) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 91277957943850287122169894) (lf 14832771277) (lf 132507192090855)) (node (node (lf 84628054252200188107210772) (lf 126454038577176) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499191) (lf 103367511432038939215052822) (lf 16577650871)) (node (node (lf 12819095707) (lf 13087752250) (lf 12819095707) (lf 12819095707)) (lf 12953559227) (lf 15101305037) (lf 3383707)) (node (node (lf 127005338443943) (lf 117661971955796) (lf 127005338443943) (lf 127005338443943)) (lf 869299194036617376) (lf 108203214782563847118569510) (lf 3522881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x288a514c6d105e9 0x287a515c6210c1e 0x28b65158a1d0c2a 0x28be28d852f13ad) (w 0x28bc505851d13b1 0x27fc28d8a00945f 0x146c29988f89463 0x13ec364830c9467)) (q (w 0x15e42c3846c946b 0x135435984dc946f 0x28e61a582f489ab 0x11b251dc201045d) (w 0x191a51ec7150e2e 0x15f44ea4a3f8d02 0x144c51785170b8e 0x1ca2520c9d70e06))) (q (q (w 0x15d42364a438732 0x26bc393847f095e 0x1f741864a4593a6 0x2212523c77f01b2) (w 0x12b40394a49912a 0x290e3338a429497 0x1dbe00187710edd 0x28bc25681b90b95)) (q (w 0xe445144a2f8a26 0xe442004a4d8646 0x23c41a681b3149f 0xc340f680d51266) (w 0x220c3bf87dd0616 0xe443944a518e06 0x1b6c4ed866114a7 0x28bc1688a4d14a2)))) (q (q (q (w 0xefc03989810592 0x22fc4e983c9078e 0x275c3a3839f0dc2 0x277437c89690dee) (w 0x1c9a517c7410dea 0x27543308a4d8afa 0x294636d86dd13b6 0x24cc478834b05f1)) (q (w 0x135c0f680d50152 0x1f74415830b061a 0x26043bf877305a2 0x1c0c1b18883110a) (w 0x11b428b84b5147e 0x15f42ba857f13aa 0x26bc39487270aca 0xe7c37086d113a6))) (q (q (w 0x277437b89d70e8e 0x28bc4cc83290dea 0x1d0452886f912d2 0x1d9c440881c947f) (w 0x107452ac00308b2 0x7c406b870903ba 0xc341ae85e30bc2 0x1f743f588510616)) (q (w 0x220c442877f0ee6 0xb442e785170e06 0x23c406284f094af 0xc342f080d50822) (w 0x1dfc3b987dd10a2 0x13aa52cc883110a 0x29643818513085a 0x26041688a5713aa))))) (q (q (q (q (w 0x158c1b8812906ca 0x173c2a385750e56 0x196c33289db08da 0x294451f86490cc2) (w 0x26bc4e889ad117a 0xe7c37086cf13a6 0x277437b89d70e8e 0xca452189510dea)) (q (w 0x1be44b48a2f1332 0x295c4c04a3f8e82 0x158c1b883850252 0x27444d688bd0e56) (w 0x2a417d4a518a8e 0x18c03283d894af 0x29763ad89d894b7 0x28be5178999147e))) (q (q (w 0x276c51fc6610bd9 0x27745178a5f8c1e 0x11b2517c7410dea 0x20aa530c5750afe) (w 0x120c2f54a63912a 0x1a1452f89dc94cb 0x160c2364a5f945e 0x1df43ff4a678aee)) (q (w 0x29a626285108fff 0x276453084ad0b89 0x26bc38185130eb6 0x21dc42a4a6b93a6) (w 0xc3b4876694db 0x1d94449878e94df 0x1ff2538c00300be 0xbe2539c8871112)))) (q (q (q (w 0x1d6c4cc4a75867e 0x29de53089d90722 0x1ca434089af13a6 0x29ee44c87dc94f3) (w 0xfcc1858a7d8ff2 0x1bc4192829f03da 0x2a0644c885a94ff 0x178c2fd8a83909e)) (q (w 0x1bc42e781d903da 0x2a1e16d86d8950b 0xd1c20080810461 0x1cc4b48a851266) (w 0x1d6c4cc83c9078a 0x1c944a889db0dbe 0x1924333869f0cc2 0x1a2433888bf14f2))) (q (q (w 0x29844ec868513ba 0x274c3408a6713aa 0x172452e4a79935e 0x266417f83d902f2) (w 0x144404f81369513 0x8a2545c4c50ac6 0x78c0ec8933067a 0x216c42885fb0bc6)) (q (w 0x220c442877f0ee6 0x132436c4a8d8b9e 0x23c40208230951f 0xc8c19983351266) (w 0x277436d8a8d14d6 0x2a2c4eb86ef13b6 0x2a244b483d700e6 0xe144a8846d1332)))))) (q (q (q (q (q (w 0x198433283910736 0x1924333869d0d3e 0x1d1453c87270e56 0x10f434086890ce2) (w 0x277445f89d3135e 0x29e652f8a2f0d0a 0x64417d839b1225 0x35408081030152)) (q (w 0xd2c01688f10a42 0x17ec0f182290456 0x1dfc3bc885b0f52 0xca45358883111a) (w 0xfe2115c6db0b9e 0x297242dc391068e 0x274c4d7872b14c2 0x1c9425786aa94bb))) (q (q (w 0x29ae4e989af14c2 0x5d44ea8a591481 0xb44535856314a2 0x29741c289810742) (w 0x1b6c2e789d708be 0x29143554a418652 0x1cc520846d0cca 0x24cc42d89990456)) (q (w 0x22fc4e989af150a 0x1c9a115c6db13ae 0x274c4d7872914ee 0x199c115895090b7) (w 0x192433089db0d3e 0x1cf44b4867110b6 0x1b4437086f70df2 0x1a2452f8a790d9e)))) (q (q (q (w 0x28bc34289dd0d02 0x216e53d88828457 0xcfc517c0c505f1 0x12b42e44a4185b6) (w 0x20be3bc882e948b 0x1e5a528c041045d 0xc3a3b8c05f0ee2 0x1e5e37885fb0d8e)) (q (w 0xbea1c1c38305f5 0x22443c04a59818e 0x297602f803f0f1a 0x277252fc8790d95) (w 0x22543d14a6b8c3a 0x29e634e85c894ef 0x275a544c4bf0a0d 0x7b42fd4a8b8a42))) (q (q (w 0x2a4635886ad151b 0x17aa549c4c10db1 0x8043044a958852 0x1f8644487e0952f) (w 0x2a660be809f01d9 0xbea54dca811105 0x22244434a9d817e 0x2a8638986d8953f)) (q (w 0x225a551c2db05e9 0x1df43f348979132 0x2a9636b82f88fcf 0x2a9e16d838505e9) (w 0x2aa617080bf05ed 0x212a555c4bf0a19 0x15f4276484b909a 0x2abe3868728955b))))) (q (q (q (q (w 0x3ba558c5850e55 0x2ace18c831d0306 0x11643c788931035 0x22643d04ab580be) (w 0x2ade07f87dd8fba 0xb7c17a4ab9861a 0x2af60c081389577 0xbea55fca7b0f81)) (q (w 0xe8453f4ac185be 0xb1433086a494ff 0x2b1616286a89587 0x24b2563c6f70e81) (w 0x8ba564c3490696 0x22d40074acb858a 0x2224429497f92fe 0x2b3626180a690a7))) (q (q (w 0x2b3e46389e500e5 0xbd24dbc9b7001d 0x298c4424ad185ba 0x1f2a56ac4d915a7) (w 0x19ac39447cb9126 0x2b66442870295af 0x2b6e15d8347044d 0xbda56ecad30e05)) (q (w 0x2b861708adf8176 0x13723e8c8950fa1 0x142a26ec56d0a4a 0x12d426c4ae38dee) (w 0x299a573c51715cb 0x2ba6394872f0e1e 0x1ca2575c4c109d9 0xe4417a4aed8cce)))) (q (q (q (w 0x149456e84dc95df 0x2bc644a885089bb 0x2142579c2b500e5 0x1df43d74a499492) (w 0x2bd61e083168f5f 0xa1457bc17900e5 0x2bee368831e95f3 0x2bd60fe8af50782)) (q (w 0x2bf642a88771059 0x1d0a1dec3bd00e5 0x179a57fc3c50df2 0xc72580c5cf0c1e) (w 0x8c2581c1f905ca 0x2a0c2fe4b058576 0x2c261d083f2960f 0x222a585c34b145d))) (q (q (w 0x1a143a14b0d8eee 0x2c463868726961f 0x1c9a589c39905e9 0xc6a58ac4850906) (w 0x6ea58bc6f907ae 0x2c662e285cd02f6 0x2c6e15e86670d55 0x192458ec5650e4d)) (q (w 0x1eb644a87ac963f 0xbea590c66b0bd9 0xadc1174b238732 0x2c9e0fe8072964b) (w 0x1ca594c2c50461 0xfec595c3c70792 0x1d6c3ac8a18965b 0x16141ca872a965f))))))) (q (q (q (q (q (q (w 0x2cce388846c9663 0x18e411f4b358e1e 0xc6a59bc25904c2 0xe2c3954b39879e) (w 0xeee1dd83bc8717 0xef62c284bf09d9 0x26aa59dc24306dd 0x1bdc3a24b3d8762)) (q (w 0x19844d44b3f8b46 0xf4c0394b41934a 0x1c343a243d187a2 0x2d1637c831a9687) (w 0xbd21e5c3cb06d1 0xe841ae4b478736 0x206c22c4b4985a2 0x2d2e37f831a9037))) (q (q (w 0xf2a582c3471609 0xf341b542418482 0x90612080730266 0xc321e5c3291611) (w 0xd6a584c6ed0762 0x1ec2244b4d8e0e 0x12d427d4b4f8896 0x18dc31d85e096a3)) (q (w 0x196c3328b328c6f 0x4da31dc72f0e56 0x7c45384b3382fe 0xc3418580d703e6) (w 0x1b6c2e785e296a7 0x2d5e297891296ab 0x133e36584cf0bc1 0x1d8e3b1881908b1)))) (q (q (q (w 0x2066043828700e5 0x244a5acc5351225 0x2d7648c8b5b8a52 0x24345a1c3c51685) (w 0x246c48485a30eb2 0x249437086e70dd2 0x5e45254b5f8e9a 0x1a0453085c70b8a)) (q (w 0x1c343a087450d12 0x144c48b8911114a 0x171c2be8b5c9497 0xa4c1e480730372) (w 0x243438687410e8a 0x168c52589230eb2 0x1bdc2898917114a 0x2d76332846c9497))) (q (q (w 0x292e5258b571239 0x15f4393865b16b9 0xb2415c807296af 0x246c28e89128573) (w 0x2382525c7031496 0x15f42e381b716b2 0x2d662898b5b1232 0x173423e870f08d9)) (q (w 0x16740db84eb16ae 0x246c470857d097e 0x14a428e85351232 0x2d6428989171222) (w 0x243448e89231226 0x24943a8874f0e9a 0x1d02525c7031496 0x248c3428b578e1a))))) (q (q (q (q (w 0x24943708b5f0b46 0x246c37289210dc6 0x2c3a5acca4b0dce 0x248c1e28b0f8e1a) (w 0x24743ad8757121a 0x2494490890916b2 0x1b8437186e50dd2 0x189c4894a4b9496)) (q (w 0xae43528661123e 0x2d6648b88a50792 0x183c4828ac3123d 0x1d0c37a89210c3a) (w 0x186c4894ac396b2 0x2b0e56186851242 0x2b0c5acc74f1249 0x1c345ac4ac39496))) (q (q (w 0x1d6c4864ac39586 0x244a561cac316b3 0x248a5aeca4b0c5a 0x1ca561cb5d1586) (w 0x3840394b5d856e 0x1a0432d86a296bf 0xb1433086aa96c3 0x18b44918633120a)) (q (w 0x292c4898627123e 0x2d962d1874096c7 0x180c331843b147a 0x249434286f50d46) (w 0x22945b1890d0ea2 0x2b0c48e89171222 0x189c48f862d1246 0x292c489861b1242)))) (q (q (q (w 0x1d042d1843a8cc7 0x1a1437a8a3d0c06 0x11b43888726947b 0x1984352867f14c2) (w 0x24143a8890d058a 0x129c51e89250c66 0x2484313891f0cc6 0x244c31689230c36)) (q (w 0x245c5258ac3123a 0x1caa331c8a51222 0x1c444868a3d8722 0x248c2368a670eb2) (w 0x1b6c2f8891e9497 0x2d8e1c88aae9587 0x17b4330865d1495 0x245c4888ac30852))) (q (q (w 0x1b6c48f86dd1232 0x130427846638cc6 0x5ec04380729497 0x2d9e1be8ad09587) (w 0xd341ff4b698692 0x4e25b5c1b30586 0x2dbe04c8b6d8aae 0x2dc6243864108d9)) (q (w 0x2dce17183b906d5 0x292a419c8991065 0x120c59a4a4b8aee 0x8725bac63b0e52) (w 0x10aa5bbc61303da 0x8418744e389c6 0x7b41854b79803e 0x1c3c5304b7b8de2)))))) (q (q (q (q (q (w 0xc72530c72f0e52 0x240c16d8b7d81ca 0xc8c194833512f6 0xa14041807296ff) (w 0x258a5c0c22d0452 0x27825c1c29f0732 0x1f1c5c182230072 0x18a4381888b0eee)) (q (w 0x2e1642687a89707 0xeb41854b87911a 0x1dac40f4b8983d2 0x105c4f0476b88b2) (w 0x2e2e0eb8222903f 0x17b25c6c1f90631 0x43c1134b8f8cd2 0x2e4e30d87029723))) (q (q (w 0x28925cac6e50a52 0xe40824b978dca 0x13525cdc52b1733 0x64c5cc4b9d8822) (w 0x2e86072831a973f 0x2e8e51b83950e5d 0x2b925d2c41709a9 0x148c5d24ba7882e)) (q (w 0x179c36284d8974b 0x2eae2b68ba49753 0x188e20b86230bd1 0x9a25d6c0e50a19) (w 0x173c2f042698912 0x2ebe57887c28913 0xa9c0ec82230bd2 0x19943368a2712c6)))) (q (q (q (w 0x29dc4154bb18c92 0x6745d2810514ef 0x29843978a1b0aca 0x2ece29589fd139e) (w 0x1e9e3e388770f4d 0x1b7c41588511751 0x26ac19d897a976b 0x286c381875b0dd2)) (q (w 0x1b5417a8a610646 0x2ede38689fd139e 0x76438186b90bcd 0xe644d589630666) (w 0x1aec26c4bb98722 0xccc3bb8703105a 0xe445dc89ab10aa 0x215636f870d176e))) (q (q (w 0xf6a5dbc64f14a9 0x14c18c806300ca 0x10bc007848d03f2 0x289c50d80bb094e) (w 0x1d643ad890312f6 0x1b3438183350652 0x2cd446f87130daa 0x176c26689cf13fa)) (q (w 0x1c84179839b0dbe 0xe444d583990e46 0x207422c47238e1a 0x1d9c2b48769103b) (w 0x17442e9800309a6 0x179c05b80af0d8a 0x214441586df176a 0x1da6374897a8ecf))))) (q (q (q (q (w 0x289450981fb16fd 0x2ec37286e7001e 0x240c51c82f90e46 0x273c36a86cd066a) (w 0x1c8e191870d11be 0x1c8c51ccaef1355 0x1c3436a83230a52 0x12e45db84ce8e47)) (q (w 0x1aec36286c9096e 0x136426a81dd03aa 0x2c4c054896316ff 0x20ac428876705f2) (w 0x22143bf877310f2 0x2d1c49287231106 0x27ec38286d50646 0x2cd423789cd11ba))) (q (q (w 0x1b7c38689cf13fa 0x1d9a391c529082e 0x21e4415885116fe 0x220c442877f0ee6) (w 0x3ac5c04b7f8dbe 0x284c100831d0632 0x1ba43738a2512f6 0x258c5bf8703172a)) (q (w 0xbe458989250152 0x1c1436a86cd168e 0x237c4e688dd13f6 0x273c4fe8b3508de) (w 0x14a420b86df0e1a 0x19243974b478e46 0x13543628565099e 0x1c1405482f309b2)))) (q (q (q (w 0x133e428882b0dbe 0x24944b180b316fd 0x133c17d839b0732 0x22143bf877310f2) (w 0xb4437487031106 0xcf41a5897b1206 0x27ec38286d5168e 0x1c4c4c989cd11ba)) (q (w 0x273c4fe8b3508de 0x14a420b86df0e1a 0xe6c39744cf8e46 0x11bc3b38925146e) (w 0x27ec46e89cd166a 0x1c344e7870f13fa 0x214420b85e90c92 0x1ba438188850ee6))) (q (q (w 0x1352391c5290dbe 0xbec39780a90aca 0x7644b183990ecf 0x2cd436a86650e46) (w 0x20ac4a289cf13fa 0x1b7c38188850ee6 0x14a4267870d0dd2 0x19b43b34723882e)) (q (w 0x17a23b3c6d50732 0x1d9c4b181d90ca6 0x20ac4288723144e 0x1ba438188850ee6) (w 0x1b7c4e789fd166a 0x133c4a28529082e 0x2cc49247238e1a 0xbec19f839b1206)))))))) (q (q (q (q (q (q (q (w 0x1c3436a80a905f2 0x21545bf89628ecf 0xe6c3908399124a 0x273446e89fb0e0a) (w 0x273c4fe8b3508de 0x2ec45d9446f8e1a 0xcfc4d589030072 0x1d9c23782f50676)) (q (w 0x273c4fe8b350daa 0x251429484170dbe 0x1c34391897b099e 0x179c57e84d888df) (w 0x221438186b90d76 0x1c8e36f8bb50ee6 0x11bc19183331471 0x1c3436a84cf128a))) (q (q (w 0x2afc110446f8c4e 0xb441d081ed16f6 0x27f45c78b34899f 0x1c342378a21139e) (w 0x1d9e0598b9e88df 0xbd23b9c0c105f5 0x20ae36a877f868e 0x135a3e2c8890f89)) (q (w 0x1b9c25a870315a6 0x120423f872e90a3 0x1c3423789e090ab 0x21e6100831888df) (w 0x1c0a51bc2810495 0xe841858a3990b6 0x25ec378860f05a2 0x78c0fd81f9144a)))) (q (q (q (w 0x1dde3bb87c695a7 0x4f23e3cb0d0f8d 0xb341fe41818302 0x18c0368185161b) (w 0x286c29b85c90b62 0x27f40c881931356 0x31c4924b47830e 0x13ac2788b4716ff)) (q (w 0x215431d866d090a 0x2cd438886d315d2 0x273c2378a0914ce 0x2d1e38689fd0e1e) (w 0x2e062e6847d09d5 0x6445d8c3911355 0x1c345a3839b124a 0x1b4c29e8b80968f))) (q (q (w 0x13ac08c84f09767 0xe6c57441198da6 0x1c3c5338119090a 0x27f42378a09166a) (w 0x2ec25dac70d139e 0x2ba45da8925032e 0x2ecc50d8119090a 0x299c59a8b471206)) (q (w 0x1c3c4e7846f1412 0x8440c3870d13fa 0x2e063698b80968f 0xe6c278848515d1) (w 0x18cc37387029763 0x144c29b89e11426 0x288433285ea976b 0x2cd43168627144e))))) (q (q (q (q (w 0x2ede38689cf13fa 0xd1c49281911355 0x13c408c8903018e 0x11bc5048a670da6) (w 0x25144fe870f139e 0x240a5dcc70d168e 0xd2c4d589250322 0x121457483910736)) (q (w 0x273c4fe8b351772 0x2d1c4a2846f1412 0x26409e4b478e1a 0x122c0af817f02c2) (w 0x26ac5d1839507f6 0x273c0c9819d124a 0x16c209ec18713fa 0x12041fd85c9030a))) (q (q (w 0x14dc5a387110e42 0x1c3c53381871702 0x27f459a846f1412 0x2ba25d1c70d139e) (w 0x4f450d8ba30722 0x11bc5048a67168e 0x1c4c4e789fd166a 0x4f6386870f0e22)) (q (w 0x189c5db84291441 0x28244e789fd166a 0xbda5d1c70d08de 0x24941cd8bb7818e) (w 0x1b5409e89ab0322 0x2d1c386846f1412 0x1b4c0618bb0827b 0x1c3c533813d1206)))) (q (q (q (w 0x27f459a846f1412 0xbda061c70d139e 0x2ee61c88bb1818a 0x30c49281971356) (w 0x4f44818bb31436 0x2cd436a8187168e 0x273c2378a0914ce 0x30e38689fd0e1e)) (q (w 0x4f61c8875b1355 0x14f42428a1b15d2 0x1b4c06284ed09e2 0x11bc5048a67166a) (w 0x1c344fe870f139e 0x2d1e2e785f8832f 0x4f254ac6691529 0x1d5c513413d8e1a))) (q (q (w 0x2824533813d0c76 0x27f438789cf08de 0x2a54510413d8e1a 0x1e3e3c7805e8c77) (w 0x26aa54ac53513c1 0x1c341c88bb38eb2 0x1df63be87aa9777 0x2ed401c888f020a)) (q (w 0x26ac4158945066e 0x2a44f086db0eb2 0x121427584f10a26 0x2cd43698bbb15d2) (w 0x273c2378a0914ce 0x240c06189fd0e1e 0x1c3409e8a1b032e 0x25ec569831c8f57)))))) (q (q (q (q (q (w 0xe406580d5128a 0xbcc08280ff001e 0x1b5436680a9017e 0x1b6c19a88df139e) (w 0x25ec14a83ca9057 0x1b5417c833d0d56 0x25140ec8b8295a7 0x1ff43d4882b15a6)) (q (w 0x221c44687750ef2 0x284c5d186e70e06 0x264c289853713c2 0x258c25380c30e26) (w 0xe444d583350732 0x298436d81971206 0x2cd43d58a270cca 0x4f450d89cf13fa))) (q (q (w 0x30e386846f1412 0x2e0458c80870d55 0x29841c8839b0186 0x1eac5138665094e) (w 0x11bc5048a67166a 0x65c4fe870f139e 0x30e386813d1436 0x258c278837716fd)) (q (w 0xdc4574866d090a 0x1c4c4c986d30186 0x11bc5048a67166a 0x1c344fe870f139e) (w 0x11bc5048b350c76 0x30e38689fd139e 0x1e9209ec70d1529 0x14c45cf41979112)))) (q (q (q (w 0xafc15980728c77 0x1dd621985fc8567 0x1de606a86f30619 0x12223d2c1f91565) (w 0x78c18e4489882e 0x3440668a708f53 0x20ae36084d68f57 0xb441f98a7d0ef1)) (q (w 0x1782443c3270742 0x145420b84d915fa 0xe3c17e4889896a 0xbe436b84ee94c3) (w 0xc6c1478af694cf 0x128c2264a7d863a 0x2ba62bb856295a7 0x184c5bb8baf0bc5))) (q (q (w 0x29dc26b4af78b9e 0xb741c082fa9633 0x2dfe25f84ee966b 0xbf222cc82108b1) (w 0x2a043e04821868e 0x20408a80429707 0x2bd61a08af4822b 0x2e7e36686650e4d)) (q (w 0x1cac394855316e1 0x1b625b8c6d3081e 0x1a143014ba38dea 0x22043c24bb58dea) (w 0x2eee06584fc8f0b 0xa402c8811009 0x9223b0c8910ec2 0x22d40394bbd8c86))))) (q (q (q (q (w 0x2efe23f86aa916b 0x2f0637a86850c09 0x2f0e0ff868d0c09 0x135a5e2c4b509f9) (w 0x125c3544bc78d76 0x1b343a34bc9893a 0x10404647478e92 0x2f2e41988828e93)) (q (w 0x2f361ea83d700e5 0x24ca579c2c315e5 0x186c4a04a6b94d6 0x1d02535ca6b0c66) (w 0xe7c5bd4bcf8da6 0x25b449b89f50e8e 0x1ca5e8c49d0936 0x2e5a5e9c3c30782))) (q (q (w 0x15442834b978dc6 0x37408e4bd58aa6 0xc640708b2697af 0x32c5a84b278636) (w 0x2f6e054812097b3 0x179a5eec4b509ad 0x17ba268c6c509a2 0x1ba44b84bdf8822)) (q (w 0x155c1b54be18dce 0x145c5054be38aaa 0x14b447d4be58a4a 0x1b8c3b44be78a4a) (w 0xdb436a83668ed3 0xdb6437879286cf 0x142628486cf0a1d 0x143e24d84970b95)))) (q (q (q (w 0xf7a3c9c68b0e85 0x24ca437c06500c6 0x14944ec4be98c4e 0x1bec3054beb8a52) (w 0x2fbe1df874697db 0x1c0a5f8c1cb0db1 0x121c3534bf38c4e 0x261445a4bf588fe)) (q (w 0x2fde0728508916b 0xa446f86f90641 0x15443a24bf9804e 0x1b543a245558aaa) (w 0x1bfc075831a97f7 0x145c29688f897fb 0x300638d836897ff 0x1c0a52fc89914bd))) (q (q (w 0x21c57c4c038c66 0x1fae44c87ea95f3 0x17a23f8c8010fe1 0x287a602c88b14da) (w 0x87a603c6290c5e 0x105c2254c0983da 0x1d963b280029817 0x13ea1b6c36d00bd)) (q (w 0x17ea606c4b501aa 0x9c54c4c0f8b9e 0x55e0ab8b6e9533 0x2ef208ac0250229) (w 0x103421e4b6f851a 0x1a4624e8690887b 0x10fa21dc40d0875 0x126c2d6443f881a))))))) (q (q (q (q (q (q (w 0x16c624d85b08b5b 0x10b2217c40b085d 0x103c265442d8816 0x16be24d85ae8997) (w 0x83a518cbe51461 0xa4104420f8052 0x1a3e24e868e8413 0x832105c0290415)) (q (w 0x9c078420d8052 0x3b601380ec81e3 0x3ba079c02701e5 0x125c25740ef804e) (w 0x12c624b84b0895f 0x112021c0250085 0x102c2154045804a 0x2ef616f8b128857))) (q (q (w 0x2062561c49b1585 0x7c06d4819893a 0x129624784a481b7 0x10da21ac0230869) (w 0x8c21c44378046 0xee00e803a8873 0xfa01ec01d0079 0x100c211403f803a)) (q (w 0x109e20184268847 0x165a2ccc4930b31 0x124c2cd45978926 0x19f624a867c8b37) (w 0x19ea212c4030849 0x840fb467b892a 0x7d601081f483ef 0x2c22580c6db1601)))) (q (q (q (w 0xb7c5914b0985a2 0x2b9e36e8ae69647 0x2d525cac6dd1729 0x102c2714b558c1e) (w 0x2ba62608ae889c7 0x2e025e1c6f51785 0x1b7c3114b818af6 0x134635984d08c47)) (q (w 0x29725f2c5191819 0x184c5424a5d803a 0x29fe1b98a7e950b 0x133a5bac40b16e9) (w 0x145c42844cf864a 0x222636f888890a3 0x1372291c5230ecd 0xb8c12044dd8dba))) (q (q (w 0x1d9e36f8ba88483 0x2c9a3d5c01f0f55 0x1bbc5a94b27868a 0xe3b6800296a7) (w 0x17a00dc77b0035 0x1e3402f476d8f22 0x17e3ca805e8ef7 0x25203fc79900fd)) (q (w 0x1e7404a478d8f36 0x5ce3d88172812b 0x9fa0e3c7b3038d 0x208c23d427f8fae) (w 0x1e4641e854e88f7 0x18f22a7c83f0a9d 0x219431e479590ce 0x1e6643d86ca8c7b))))) (q (q (q (q (w 0x1b2a3cdc87f0d95 0x22640e346cb90fa 0x9fe44c827e838f 0x204a3c8c8990f21) (w 0x21dc42f479d90ee 0x1ece43b88748f63 0x20523cac8770f29 0x213441c47d7909a)) (q (w 0x5ce42681729027 0x1e323f6c8950fd9 0x22543cc478d912a 0x1f5640087d48f33) (w 0x6a3e4c8010f91 0x200404a401b9002 0x20064488868812b 0x1d923bdc8910ef5))) (q (q (w 0x224c40d47659126 0x202e440880a902b 0x1e1a3ddc8810f75 0x212400147879092) (w 0x17e424805e8007 0x1efa3c4c7f70f11 0x102c00747bf8fee 0x117622e800e8817)) (q (w 0x3a207c40f001d 0x1034007446988d2 0x119e233800e881b 0x3a3fbc9b1001d) (w 0x26bc007481b9366 0x20e64a7800e9047 0x3a41ec931001d 0x270c007483f939e)))) (q (q (q (w 0x2136488800e9093 0x3a42fc9c7001d 0x265c00748659376 0x21a64b3800e90cf) (w 0x3a43ac8ef001d 0x272c0074877937e 0x2e005846c801f 0x11b2006c00d08d9)) (q (w 0x101421a446d9176 0x10de2028436886b 0x10d221cc4050871 0x124421b44358922) (w 0x10e62488438886f 0x10f240dc8c31035 0x126421d443d8932 0x10fe24c843e8877))) (q (q (w 0x1fda206c02b0819 0x230c23647f79182 0x21ee3888ae888db 0x20e2411c8bf1045) (w 0x22a441e4839915a 0x20fe46f883e907b 0x2132424c8d31091 0x235c42f484d914a)) (q (w 0x2196465886490bf 0x219a43ec8c7136d 0x22c443448679172 0x21d6450887490d3) (w 0x3a43bc8cf10ed 0x1bcc5f2400f91b6 0x22061688a7e90ff 0x902428c6dd10a1)))))) (q (q (q (q (q (w 0x1bf454b4241870e 0x224e00588669123 0x21f244ac40b09e1 0x1b5c27848998016) (w 0x22b636984ee914b 0x297a45dc2e906dd 0x174452f48c18ba6 0x2e5c102883e9187)) (q (w 0x121427848c78dc6 0xba423348ef890e 0x1bec21e491185d6 0x23c2285c5090a16) (w 0x14d447c49318a5e 0x2a2c478494f8a3a 0x2a54481494f929e 0x265e28d89e892cf))) (q (q (w 0x28cc505852111f5 0x21dc2998874935f 0x274c29789ec9363 0x265e4cb89ec9367) (w 0x26de4f6853311e9 0x26ee1218c010019 0x29c24dfc68b0c8d 0x270e4de89eb119a)) (q (w 0x24f24e3c6d309d9 0x180a4e5ca150c52 0xc2a4e7c6f50d16 0x7641114a7f8dda) (w 0x2a5603182cc9517 0x2a5e1ba83791291 0x17c42f684850855 0x241c1b9890a95d3)))) (q (q (q (w 0x74410f4a97952e 0x1f745844ba983ca 0x7943d54be58202 0x3444c4c0d83d2) (w 0x34005884c9133 0x34005897e9823 0x1c3c388866d1827 0x21d260ac72b0e5e)) (q (w 0xc2a60bc00d0016 0xb441958b09181a 0x2dea60cc3b10dda 0x92c0e74c1b94f6) (w 0x307e16f86d8983b 0x3086005800d1071 0x1f3e00187cf0479 0xbda605c62b1815))) (q (q (w 0x188a611c2e1017a 0x261460a4c258ca6 0x26740068892982b 0x309e336865f1127) (w 0x30a639587110e5e 0x135a615c6d505f5 0x2c4244c2d8972 0x25843328c20985f)) (q (w 0x11c1304c3192aa 0x175c0e34c338542 0xd43d54c35846e 0x30de195810501fe) (w 0x88a61cc4c50db1 0x412318c0390c62 0x2ad20cdc0350336 0x1cba2c7c58f0b26))))) (q (q (q (q (w 0x30ee1c985938cce 0x28f261ec0c31479 0x105c3b34c3f88de 0x173c2fe4c418c56) (w 0x1bc40f686131887 0x1db44058436988b 0x159c2b58458988f 0x312620b85e68ad7)) (q (w 0x82a625c0090191 0x28c36c4c4d851e 0x2cc2b684d68147 0x298c26a45278a4e) (w 0x314641987a0989f 0x25b4006800b10d1 0x6740c8891c98a7 0x60c04b80ee98ab))) (q (q (w 0x1a3a62bc319063a 0x7642f14c598c7e 0x1e8c5318ba498b7 0x317642c85e6974b) (w 0x179c62fcaf11021 0x2e942914c618896 0x402291c0b30ada 0x3a5d2c01f003a)) (q (w 0x1c44631c00b001a 0x182c4fa4c6593f2 0x78c065832098cf 0x31ae096836098d3) (w 0x1cb2636c39b0e55 0xbd2637c70f0cba 0x31ce1c88c718676 0x159e25b856709ad)))) (q (q (q (w 0x178a63ac0cb01fd 0xae263bc64b0ba2 0x2a417c4c798786 0x34005883c98f7) (w 0x31fe17082fa98fb 0x205263ec93718f9 0x320663b85e9083a 0x152625b854909ad)) (q (w 0x1362641c66b0e59 0x31c2642c4070806 0x15243c84c7185b6 0x1e4625b812f0ad2) (w 0x1ee2639c2db18e5 0x21042b84c878eca 0x11cc26c45718ed6 0x2304212447389ae))) (q (q (w 0x1d8c3b7880305ae 0x103c36c484188b2 0x32263358a1e9183 0x322e1cc839b120d) (w 0x32361c8839b1219 0x87a647c5d70bf9 0x19d440e4c918072 0x19d63b28a6f0f1e)) (q (w 0x882649c0bd10e9 0x15c200ac21d002a 0x15c62a484d708e6 0x305a64ac66b0be5) (w 0x305e47a870f0e22 0x178a64bc7111825 0xecc3c74c9983a6 0xab44a543b3876a))))))))) (q (q (q (q (q (q (q (q (w 0x30a44a542ad8546 0x248c330891e876b 0x2584330895c9853 0x32763738b509937) (w 0x30ba644c6671911 0x287c4f88665001a 0x318e4fc8c62985f 0x318a64fc6610cd2)) (q (w 0x412650c6670cda 0x26a2651c035031e 0x88a652c8930cca 0x327c6174ca78542) (w 0x32a63878711185f 0x32ae38787111125 0x2262656c6610e4d 0x14d44ea489993ca))) (q (q (w 0x12e405684d8995f 0x192c2ef84590ede 0x194440a45df8ca2 0xc32325cc771902) (w 0x70c1104c81875e 0x11e40264cb18446 0x11e60cc876c809b 0xc320f0c7b503c1)) (q (w 0x8723dac30b181a 0x2e2a659c1d103ca 0x32cc5378b8b805e 0x100463c83fa996b) (w 0x1c4463e4c798676 0x28f439786650cb6 0x234455a4cb78722 0x2ad265cc9ef1382)))) (q (q (q (w 0x32625d2cba5190a 0x2de44574c998ba6 0x101c20184d2915f 0x32ee5ef84d296f3) (w 0x32f648e80bd10ed 0x21f25a2c3c51689 0x272455a4cbf85be 0x273455a4cc191b2)) (q (w 0x1f40824cc391ba 0x331e20b8998998b 0xb84664c2df001d 0xb7c41f4ccb85f6) (w 0x1f6e3ed82b0999b 0x21d2667c2d116f5 0x76c3b34cd185be 0x1d9e5788a630842))) (q (q (w 0x8823e5c7cb0f1d 0x174c5374307860e 0x1c543a04cd3903a 0x1d840f04cd58d02) (w 0x335e36285fc83c3 0x320616880d11901 0x17825c4c2d11711 0x9cc10e4cd98ba2)) (q (w 0x12e43cc4cdb84f6 0x2f443e479985b2 0x337e2e88c5a99bb 0x3386314863313b5) (w 0x338e26482e10db1 0x33961d783ad0ed9 0xbe25eec51917b9 0x2f417d4ce785b6))))) (q (q (q (q (w 0x14645724397872e 0x33a640987e495cb 0xcc405981911735 0x33ae36284d29737) (w 0x105c3158ced8bc2 0x33c61c782f699df 0x33ce160838d0801 0x1c0a67ac6710bf1)) (q (w 0x204c44184fb0d66 0x148418887e514f6 0x1ad460d4cf781aa 0x7645bb8af70f82) (w 0xb4c16a87649837 0xa8c3298af685a7 0x33c5384cf983b2 0x16543b64cfb81a6))) (q (q (w 0xb9c2054595903a 0x12f452a4cfd85ca 0xcfc18e4cff8976 0x193c66f4d0185b6) (w 0xc6c1038b5e99bf 0x2d7e1a18bd30632 0x340e01780b10209 0x22b64568483138d)) (q (w 0x13aa050c0a101e5 0x1ec43f14d05885a 0x7b45bd85ff1a0f 0x342e0bb80ec9a13) (w 0x1122686c2db0631 0x2a043ce85f90d2a 0x22245728829105a 0x173c29586ef0866)))) (q (q (q (w 0x2d72687c4170dbe 0x7241244b5d858e 0x1de4674887e9a23 0x34461448d1099d3) (w 0x344e3b288090869 0x1aec25a84b90bfa 0x345e3ab898a9a2b 0x31bc3958669192d)) (q (w 0x31be4c2857d0e5e 0x1c3c38885831825 0x264433087290e5e 0x26141c88c6f1a2e) (w 0x262a637c6db131a 0x30c6564c978eb6 0x1d643a889911a2f 0x34663ad898b0afa))) (q (q (w 0x25f268dc6d709d9 0x1b6c4c68c6f1a32 0xb8416f840a98df 0x1d02533c2f914ce) (w 0x2c542164cf599ea 0x13b4241842c9a33 0x347e1c882fc9a3b 0x2182690c7fd07e5)) (q (w 0x2ba44c64d239026 0x31be63789870dbe 0x2dd63308b750bd5 0x349616f833d0f49) (w 0x1dfa693c4bf0db1 0x314407f4d298722 0x1df431d4c5189f6 0x2fc4bf4d2b911e)))))) (q (q (q (q (q (w 0x34be53b80fe9a5b 0x18c2698c17b0b61 0x134a318c8590f92 0x34d62f08d3395fa) (w 0x2ba260dc29f1835 0x298c41a4d37899a 0x12d426b84f91a73 0x34f638787289a77)) (q (w 0x17f269fc2c30801 0x1ec42f3844b0426 0x20d441b8af10f3a 0x35061e3868e8427) (w 0x1caa60acc151291 0x13b26a1c7110aee 0x173c1094d45818a 0x1aec3da42138c22))) (q (q (w 0xa1c3484d478d92 0x17e2143c6ab0d46 0x15dc27646919502 0x352e36285f89a93) (w 0x13aa6a6c02d0899 0x2a044074d4f897e 0x8c26a8c4490bf2 0x13e26a9c02d052a)) (q (w 0xb3c3d44d55896a 0x1bd4342860a8f53 0x1bf410283209aaf 0x2fec18d4d5985ca) (w 0x33d25fdc17702f6 0x32c18e4cf58b16 0x35763d8882c9ab7 0x21746afca6309a5)))) (q (q (q (w 0x178462f84489ac3 0x1f24183810298bf 0x1d92183c32b0efa 0x13f26b1c0ad016a) (w 0xb4c3c74d658d92 0x351e1958d469acf 0x1ec418786c70bf9 0x1bc441d88370fce)) (q (w 0xc3c68385fc9ad3 0x35a427e86c90d8a 0x1bc406a851f0866 0x7a40f28a709a0f) (w 0x35a6421859894e3 0x17fa6b5c0650085 0x10cc5ca8d6d9536 0x35c64418b949adf))) (q (q (w 0x2d546b9ca490e05 0x7b436385fa9aeb 0x6143a14d7796f6 0x35e634286f50e82) (w 0x15442aa8d410e81 0xfe45fd88189a83 0x2fee1e286f907f6 0x26142bc85871825)) (q (w 0x35f633f86049af7 0x35fe16283470451 0x36062c386650e59 0x17ea587c6f5161d) (w 0x48a6c1c27304de 0x28ea6c2c12702ee 0x29242f14d87868a 0x1d8440184229b13))))) (q (q (q (q (w 0x362e3408afe9007 0x1c0a5afc6fd16bd 0xc7a6c6c21d0f8e 0xad45e9807301c2) (w 0x334a18fc34d0586 0x362438145d18ba2 0x1782669c6bd0d8e 0x363e26c8d898d8a)) (q (w 0x158a6c8c3c507f1 0x3b26c9c4c90132 0x1bdc28885070a76 0x103c20688650b46) (w 0x3656236800b001a 0x103401386f714d1 0x23fa534c46710ca 0xd726cbcb7b0ef2))) (q (q (w 0xd2456f4d9986ee 0x2f3c2884adf85c2 0x126424d849d0dee 0x1c5c37b8c38979f) (w 0x366e3358aae9873 0x3676037807107bd 0x367e145828f039d 0x368601c85310209)) (q (w 0x12fc29b857d1a09 0x368e3a68a1a9a0b 0x2bec18b4da58eae 0x245e48b8c10862f) (w 0x2bee11480830459 0xc72608c0450249 0x182a6d3c2e5040a 0x1c5c3a24da98cfe)))) (q (q (q (w 0x14dc5564dab8b3e 0x207411d876c955b 0x5f60be80ee8477 0x20760ce83311b41) (w 0x368624e849b0e81 0x72e0e582e110cd 0x36b61e386890e85 0x13b427580bf0815)) (q (w 0x29762108a5c9b5f 0x21a26d8c5650e55 0x308c17a8db385be 0xb741c2836a9847) (w 0x11ac2c44db58e26 0x27e04f817c9b6f 0x13f20bec2010639 0xb945c64cd799ae))) (q (q (w 0x1e9617287a4971b 0xc62691cd2309f9 0x36ca6dcc1fd07aa 0xb7c4334db385c2) (w 0x9c014831c9b77 0x347668e84ee9b7b 0x317c54086990bf1 0x1b7c2e78489109e)) (q (w 0x1b7c2444dbf882e 0x370640988568913 0x36da6e1c4cb0db1 0x8e431e4db788c2) (w 0x60c18c463d8ce6 0x10c1164dc5863a 0x105420d8a549b8f 0x128e251844e9b93))))))) (q (q (q (q (q (q (w 0x1dd630885cf0ee9 0x372e26380e90a21 0x7e46e3cafb1b8d 0x373e21684f09b9b) (w 0x310a3d2c0090f49 0xb8417a4c438c22 0x374e1c28aba9ba3 0x2eaa6eac1fb0c09)) (q (w 0x1b5c2834dd78166 0xe542c3872e9bb3 0x10ee015843a9bb7 0x1ca2559cdbd1565) (w 0x1bfc04f4ddd8cba 0xee417183189bbf 0x378e20b84d89bc3 0x20cc5408d4b09f9))) (q (q (w 0x379630b84331a97 0x379e2e786110bc5 0x20fa6f4cabb107d 0x37ae4fe800d0016) (w 0x341a6f6c1e31b8d 0x2040224def8c3e 0x4926f8c1210246 0x7b46f74df381e6)) (q (w 0x37d61c2872a9bdf 0x17b26fbc65f0e51 0x193c33d46598cb2 0x36166c280f29bf3) (w 0x28826fdcd5f1021 0x2ec41f4dfd8be2 0x17f46ae84d89bff 0x12d42198515082e)))) (q (q (q (w 0x1e6a26cc5cf0dbe 0x359a3cdc7790fce 0x86a6aec035005e 0xe445ba421b8f4e) (w 0x2dd60e4820a8f4f 0x1b3414582930c8d 0x10f6015843c9acf 0x304a21fc02b087d)) (q (w 0x25546104c13930a 0x26fe38a89be9843 0x327a644cc891935 0x197c6504c9b8cba) (w 0x324e0608c92993f 0x17aa650c0c719b9 0x1bfc6e54cdd8cc2 0x231e46387689b97))) (q (q (w 0x3272618cc9f1861 0xb841cb4c9d8a2e 0x2eb637f8bac872f 0x36e25b2c6f716c9) (w 0x18442444db98df2 0x37be1958dee8913 0x1e9261ac2d71869 0x36f453e47a5800e)) (q (w 0x26ee17489ba94fb 0x330a660c9f71981 0x185c6874cc393f6 0x33fe2038cfe9a1f) (w 0x200a692c0091a49 0x1ad466948038806 0x352e3778d4a99a7 0x1e422c7c4930b1d))))) (q (q (q (q (w 0x1b7c67747918e16 0x1656249859499df 0x33ea684c6f11a11 0x1bcc67b4cfb803e) (w 0x35de3788d7699ef 0x29c26a3c4071a8d 0x1bcc51a4a718042 0x35062358d40946b)) (q (w 0x37226c7c6df1b1d 0x746ae4dc98806 0x192e36f864a9abb 0x1ed26dfc6171b7d) (w 0x125433a47b58656 0x32d61958cb48ceb 0x15c268ac6c51a29 0x17742ef45718926))) (q (q (w 0x177e20188408bbb 0x210624c849d0c0d 0x3806014802b0c0d 0x1c6438a87171825) (w 0x2ab625f8aac9c07 0x33da692c0071a49 0x1c5c6a04cf7865e 0x34562038d149a83)) (q (w 0x36ca2b8cc850ae1 0x15dc3934db385b6 0x18ac5454e058186 0x34863e28d209517) (w 0x316a3eec7dd0619 0x381e36d85cf1ae6 0xf6a704c6f50c05 0x371418c81cf0516)))) (q (q (q (w 0x28841d589749c17 0xdb43cf80da9c1b 0x1e7e32d872881b7 0x3002707c65b18a5) (w 0x1c6c45d4c018c82 0xfec1648b2a9177 0xcdc4944e118802 0x385602f88709c27)) (q (w 0x1cba70bc6810e8d 0x14a46c74e198cb6 0x12043524e1b882e 0x12cc26b4e1d8d52) (w 0x1604237872a9c3f 0x388e3a68c3c9c43 0x1d9a616c0ad1859 0x244459d4767816a))) (q (q (w 0x24461c381350e3a 0x2cee2bb858318a5 0x1caa53fc3b114fd 0x2502712c729090e) (w 0x183649f89430c1a 0x389e30986251445 0x389c50e8619143d 0x197c006460d8c1a)) (q (w 0x367c1ee46198cda 0x22ec38d817f0482 0x13c00683bb07a2 0x24441c382e900a2) (w 0x2c02027c243000e 0x13c4dd42419492 0x1c488838700a2 0xe1c30c8266809f)))))) (q (q (q (q (q (w 0x13c12180071222 0x1b1c35c830a809f 0x24e43148a0280a3 0x35640858318870f) (w 0xc22085c6fd040a 0xbf2184c3110d7a 0x2afc5bb43118182 0x1c6e6f789de87bb)) (q (w 0x250a45dc16d01fd 0xd1c55d4911980e 0x6c42c085c89377 0x161c2bc800c957f) (w 0x389e42089f49ab3 0x274a714c6f51b41 0xc3a715c9e50a52 0x2fba716c2d5019a))) (q (q (w 0x2f22717c49b093a 0xb2c3544bc9858a 0x279429688f49c63 0x374e1918dd29c67) (w 0x32c27b850913d1 0x381c18485fd0a26 0xe7c4b6832d03da 0x2afc09c836b16e6)) (q (w 0x213c4f68a7b1502 0x27f43758b550e9e 0x125c24d849d17de 0x1c4c24c846300de) (w 0x38c430985cf03b2 0x19c24b849d070a 0x1bae713821100e2 0x15f44f28a5710a1)))) (q (q (q (w 0x2d944f4872b0aca 0x374c3ad89fd13da 0x26741c2860f0ea2 0x24dc42089f5158a) (w 0x1c4c00481cd0dd6 0x30bc12582491a22 0x125c24e8c9f1862 0x27e4231807108ca)) (q (w 0x55c39546eb8c92 0xb741b7806f05f6 0x221a52bc3850e26 0x1d444fe48878322) (w 0x127417f83d90e8e 0x2674038806f0936 0x2dce3a8899c958b 0x27f2688c6f91b41))) (q (q (w 0x2b144b68d1116e6 0x2a8a390cbc90e42 0x1c863908aa3867a 0x2f243908ac512d9) (w 0x1bae4fc86eb14ae 0x118c23286db185d 0x1bae37589368e43 0x1d1a048c091061d)) (q (w 0x2c1c2444a57878a 0x143a562c5cf0866 0x1bf4301450f836e 0x2dce2318c9a960f) (w 0x12743548c9f0595 0x118c0388067092e 0x19e375821113f2 0x144c715857d0b89))))) (q (q (q (q (w 0x25b2038c4970936 0x1c46c6832d160e 0x78c371874f13da 0x1274704884113fa) (w 0x21064f886290932 0x14ec4e9888913d1 0x1d3c61e4b078a1e 0x279458389ed0b12)) (q (w 0xbdc05480c50182 0x25b447a82db0722 0x116c191832d066e 0x26ca583c62908c6) (w 0x2214583870300e2 0x173c3728b5515e2 0x25540ec884113ea 0x127435482950582))) (q (q (w 0x27c43148649092e 0x1bac4fc8b7300ce 0x127452b40678e42 0xb444c240718936) (w 0x1bae4b68e2f17a2 0x14a420b8c050e05 0x143c2be8e328e43 0xc54305450f8b8a)) (q (w 0x25b44f48747179e 0x1ba437389fd13ea 0x127437086e30dca 0x1c0c420c4990936) (w 0x26ce1c8872e92ab 0xc2c4fa81e317d9 0x27c624c849d16f6 0x261452bc2d114fd)))) (q (q (q (w 0x78c0f68c6694ff 0x2c1e3668499093a 0xc225b9c33f05f9 0xe1417b4bc983da) (w 0x1dce16e8772979f 0x1bc1b5815705f5 0x1bfc5d0406f85ba 0x26604c82fa82af)) (q (w 0x125c03386a313f1 0x37418e4067893a 0x2e8621989d293f3 0x265c2928a8913c9) (w 0x27b424c849b0a26 0x29d616d8a74932f 0x13e25e8c6d30a21 0x27a2109c4330426))) (q (q (w 0x8225f6c9f10ef2 0xb745db4c058392 0x1e163c2803c976f 0x127438686f90e95) (w 0x3045b94c3d8936 0x319e3ac806696e7 0x344618c8ddf062d 0xe446338c711339)) (q (w 0x26726e9cc67133a 0x2ec26efcc670722 0x26dc4f286d10692 0x265e2d98525132e) (w 0x144c4cb850f13d9 0x388a287c4970936 0x319c4ce80670afa 0x2c1c53f846e932f)))))))) (q (q (q (q (q (q (q (w 0x25544418a7b0e26 0x374c4b6832d0dba 0x377c28780670c5e 0x23d24dbcc67133a) (w 0x36745f683fb0692 0x1ba41a882d10762 0x1b744aa888314f6 0x25b4196899713ca)) (q (w 0x143c033862f1ba6 0x1cc4633899d1bbe 0x2c1e1a482f494ff 0x1bc364839f13e1) (w 0x2cc42884d713d2 0x1ba416e8b0711ea 0x126c24b8abf122e 0x29ec22d846308ca))) (q (q (w 0x25544428a631106 0x374c4b6832d0dba 0x377c28780670c5e 0x27944db8a3d0aca) (w 0x1be633899d132e 0x23d224bce290dd5 0x29fc1d881b717da 0x27f4037898505a2)) (q (w 0x220c53d89b7092e 0x265c4f286dd12aa 0x1ba4033862f0422 0x143c6e9896d065a) (w 0x1be633899d1bbe 0xe7c1d8874713f9 0x27b224bc49b093a 0x19c037850f8eae)))) (q (q (q (w 0x1bae538830e80df 0xbf24aac0450239 0xd2453049b78692 0xefc3a549ed8182) (w 0x304c24d849d1c06 0x116e232846308b6 0x13e2231c62d13a5 0x80430544658866)) (q (w 0x1be037893693a7 0x77e00187b703bd 0x274a3dbc6ff150d 0x24de0378499093a) (w 0x274e03783411a19 0x206a4f8cba113d1 0x78c2ff89f11b96 0x2a0424c849b13a6))) (q (q (w 0x19dc30a8b8d1106 0x1bc1a0893713ea 0x24de0338c3d13fa 0x206a4e9c0ed0a21) (w 0x1bc1c889bb15be 0x1d2c3a689fc9037 0x27a406585110da6 0x23d41978779061a)) (q (w 0x127416884971036 0x29ec03384990936 0x125e49b896d1106 0x19a24cc76f1019) (w 0x116c4fe874b8e9a 0x1dfc037445b892e 0x1be1c8845b0da2 0x1de222dc81b11e9))))) (q (q (q (q (w 0x27a422d8497865e 0x26144b686f705a2 0x1c345f783c51b42 0x1bc1cf874b13fa) (w 0x220c53d849b093a 0x116e1cd8b7280df 0x267224dc38515a1 0x1be033806f0eb2)) (q (w 0x19a24ec37f0e51 0x2672287c9970a1e 0x1d2e03387591036 0x27f44ce807112d9) (w 0x1c0c3a68759065e 0x19c3a588f50a5a 0x143c4f286dd00de 0x19e420806708c6))) (q (q (w 0x16142bb8583122d 0x1c6218844a80df 0x1b62231c6250bc5 0x3464275450f8ab6) (w 0x259437889a68e97 0x1ce03380729037 0x2cb21ddc0670775 0x19c15c484180ce)) (q (w 0x23d60338b708573 0x2c9a49bc06714f9 0x19c595496d80ce 0xf4603383d0930b) (w 0x2be24cbc0671799 0x19c5e9499d80ce 0x36033800c93cb 0x2a159c0670565)))) (q (q (q (w 0x19c63c400b80ce 0x27c60338b5c93d3 0x36524fac06716bd 0x19c18f49fd80ce) (w 0x29f60338e10863f 0x1e9a30cc0670c31 0x19c57947a780ce 0x13e033804e94ff)) (q (w 0x73a033c0671ab1 0x137c2f946458c8a 0x2b462be874a957f 0x25ca579c5831125) (w 0x40a57cca170de2 0x16044924b0782da 0x160448c4b279436 0x30c5584b2b9402))) (q (q (w 0x9c01483169563 0x2d765fd8afe965b 0x16ac5afc68900e5 0x2dc64cb87450e86) (w 0x2dce4d4865b1949 0x1132411c00d1045 0x2ed43518431093e 0xb8c59c4ba18d0a)) (q (w 0x2ec63428b649673 0x2c425e6c68b15fd 0x2fb62c18bd38cd2 0x2fbe005800d10bd) (w 0x11b4005800d0815 0x3443b44298852 0x344324bfb8016 0x15fc5e94c3d8016)))))) (q (q (q (q (q (w 0x2e0629b8b8097a7 0x1b625e6c7151799 0x15dc6f54c67898e 0x32962bc872a98f3) (w 0x3436316862113b5 0x34661e782e30641 0x343450f862713bd 0x35662c18bfa9a1b)) (q (w 0x283a6cac7150db1 0x17ca6cec6e50dce 0x1c345ae4da18cba 0x377e345860a9ba7) (w 0x371a657c52d195d 0x18ac6244e038402 0x1ca315c6b90d5a 0xc6418d820701c2))) (q (q (w 0x23fa356cdbd132e 0x1d1a624c8f90dde 0x38261cf86710b16 0x25b2708c1f90459) (w 0x18224b6cdbd132e 0x1c5c2144e27840a 0x38ae21d8bb49c53 0x1a8c717c08b0d49)) (q (w 0x28ee4f88a3a9c63 0x1ca2315cbaf0c55 0x344244baf8712 0x1040394e338016) (w 0x38d6090812701c6 0x12ba71bc00b10e9 0x1a9458a8e398116 0x1d0271dccdd0d46)))) (q (q (q (w 0x1ca71ec7170b52 0x1ca71fc1b30342 0x1c543c945ab8b56 0xc7e100831e8f27) (w 0x38ea58bc0e1162d 0x3471b4e3b8cc2 0x282a720c5831c6f 0x1d12721c9a10eb6)) (q (w 0x2d3c01d45ab8b56 0x1c34568403b8896 0x391605f88c095a3 0x382a1dec0c70779) (w 0x391e19e820105b6 0x3632724c42b19b9 0x1bf46d34e4b83c6 0x393620685109b4f))) (q (q (w 0x311a724c4831c91 0x6543b64c478922 0x1f2c11e4e4f8316 0x1f2e0658c9c847b) (w 0x1d44728c75b1435 0x39563a88a1a9ca7 0x268a72bc0bb10cd 0x394e72989ab0e9e)) (q (w 0x396600f802309fd 0x2dd272dc5871bd5 0x1c4c5d74b758512 0x39762bc8bfa975f) (w 0x1cac7128a190cb6 0xcfc5534e5f8e52 0x105c69985e6954f 0x2ba450a4d338b9e))))) (q (q (q (q (w 0x31366268d009cc3 0x69e02081a70239 0x7d244ac40f1129 0x24da3dcc7650f72) (w 0x48609181210102 0x73a731c6ff01ca 0x15dc5794e658466 0x2e0e5c185fe95e7)) (q (w 0x2d4427f843313a9 0x2ec06e81229ccf 0x382c1b181ce9cd3 0x2e9e36f8ba69c17) (w 0x39ae36e86db1405 0x112c736c79d1115 0x39c60548e1e9cdf 0x902739c4171601))) (q (q (w 0x2542120cb95082e 0x179a73ac95d082e 0x35c5384e778842 0x31f273cc30b061a) (w 0xb745504e7b8cb6 0x10de24c84369543 0x259224cc2dd179d 0xc225e7c333065a)) (q (w 0x356273ec01f0042 0x1b446ec4d598aee 0x39fe00a803c9bb3 0x295a73bc1db1ced) (w 0x37c2854e8183da 0x7b460740df898e 0x3a0e32d8898981f 0x134a09cc17f0271)))) (q (q (q (w 0x37ec2244e859052 0x3a1e29789329bf7 0x2122744cc9b0bd9 0x1a92745c2e105be) (w 0x199473d4e399c72 0xe0e16e83829cf7 0xdba746c4850cdd 0x266209cc3690272)) (q (w 0x2c044d34e8f8a5e 0x179435885e89d23 0x182401680708bcb 0x20bc3654071845a) (w 0x2aec5708866845b 0x2aec570887c8bd3 0x183c5a346cb8696 0x3a4e2168d4e968f))) (q (q (w 0x18da06fc00501bd 0x13046a44e958c4e 0x3a5e57088769a93 0xbe272ece251cb9) (w 0x21da74cc2e10176 0x3a761708e9b85be 0x37aa1eec3dd16f5 0x2b8441f4e9f8cb6)) (q (w 0x3a8e1a58ea19576 0x23da752c0c505f9 0x1cb2753c53317ce 0x2f8c2c44ea98cda) (w 0x1b642b28e1e9d57 0x1eb402381489c3f 0x1cac7128eaa9d5b 0x32b47248cdc9d57))))))) (q (q (q (q (q (q (w 0x3926017810499bb 0x224a1c5c7130715 0x209a757c5870af2 0x9e42fd47898f12) (w 0x209e332872e84f3 0x324e1cd8abb1925 0x20aa758c29f1515 0xcf458946af8d5e)) (q (w 0x1c4c60a482b85b6 0xb8441c4c158e56 0x3ad605e800e9d67 0x32275bc2690b11) (w 0x18cc1114eb985c2 0x2d47244ebb8072 0x36e00f80da9c93 0x19c30c824504cd))) (q (q (w 0x27620aec15d0af2 0xb8443b42459736 0x6660cc878e84cf 0x135a43cc6fd10f1) (w 0x316a75ec4b50a2e 0x136275fc5cf0c26 0x145423244d98c22 0x10242fc4ec1896a)) (q (w 0x183c4ed4ec3880a 0x3b1e14086469d8b 0x3b262b7841d09a5 0x173c62187a914bd) (w 0x129c14347a99502 0x2f3c19489289d97 0x136e6c484da9d9b 0x1c9a6c4c3e11d99)))) (q (q (q (w 0x4c40534ecd8afe 0x6c62e40e781ce 0x6e02481dd0062 0x882098c2d914bd) (w 0x8c00e80211706 0x2e0e01c8220803b 0xe2a23cc18d08f1 0x15d448b4c5d8b02)) (q (w 0x1cba768c65f1d9f 0x245a769c57f0cda 0x1ca276ac70f0e22 0x3b4c76a872b1da2) (w 0xbea768c371152e 0x15d432d800b0192 0x317439587291c4a 0x3b5e389838505ba))) (q (q (w 0x3082411c00b1045 0x26409c4ed98cd2 0x19bc32082dd06de 0xdbe28a8ba68133) (w 0x1ea20c6c18d0331 0x20a421988331776 0x66625a86df174e 0x2e9a3d4c6490911)) (q (w 0x14ac0c880b31a5e 0x2eee3338bae974f 0x40a5bec6ff16f9 0x145c5084c6998d2) (w 0x64405980fe9a5f 0x3b76169830c9db7 0x88276fc33d0935 0x320c4834ee18c5e))))) (q (q (q (q (w 0x324c24c4c83923e 0xa261448c049927 0x208224ec7130939 0xe444dd438d871a) (w 0x26ee2ed8c889043 0x377a602c6fd1c4d 0x1bd43c94ddf8dea 0x2ce637c8b388f27)) (q (w 0x38f268cc6f91a31 0x15f46ac4e278dee 0x38f62d98ea69ab3 0x308a6cdc3931b35) (w 0xb940854c23871e 0x3a9e386872a8217 0x1dd2734c33f1cd1 0x8c62347758dde))) (q (q (w 0x3b063778ec0988f 0x39a75ec6dd1d79 0x1bbc26c40e785ce 0x221e1ba888689b3) (w 0xc7a356c6fd0d59 0xd144b6431f8dfa 0x303e3098c0e92db 0x17a273bc6df1ced)) (q (w 0x1b6c74a45e98696 0x5761ce815c9d2b 0x37921cec7090c79 0x1844562463d8dde) (w 0x2dc637c8b70958b 0x17426f2c6fd1c8d 0x1bbc73345d18812 0x184e3098e069c8f)))) (q (q (q (w 0x34ca390c6db0e41 0x106c00d4d338dbe 0x1e6e379879a8037 0x39e25a9ce7d16a5) (w 0x1be44b64e078de6 0x303e3788c0e92db 0x2b121cec64d0739 0x1b94309464d8dde)) (q (w 0x1c8631387208c27 0x6a562c6111a65 0xb6c589401b8162 0x194426d4d33867e) (w 0x14a44a844db883a 0x107e20f84d48ca3 0x399e5708abb1099 0x3b6a73cc00d1181))) (q (q (w 0x2d2a193c3270fba 0x1bf40be47dd867a 0xcf443c417d867a 0x5a404980da9697) (w 0x1bf410083208127 0x1efe3df887281b7 0x21ce05386cf126d 0x39f601180210bf9)) (q (w 0xbda762c61b1d89 0x16141cd84ed0dae 0x1b5c68e4ee3818e 0x199460b4ee585f2) (w 0x383e3328e0e9dcf 0x8f614f82ab0479 0x393a774c42909d5 0xb7c65047858f0a)))))) (q (q (q (q (q (w 0x3a775c2fd05ea 0x2aa44264eed817e 0x20cc6b287789ddf 0x21da6b2c0d514f6) (w 0x1acc27e4ef1817e 0x1dec41284a49de7 0x144454c85628ef7 0xa7c6908a8a904b)) (q (w 0x164e1cc85929a43 0x1b4c38787111dd1 0x3bd632f80989dd3 0x1caa690c3731a41) (w 0x12661c2849909ca 0x348262bcc5705f1 0xa9c4a14d218072 0x1e663cc8a6e854f))) (q (q (w 0x1eaa77bc0930295 0xc2c18681f303e2 0x1a4634888829df3 0x55e16d833f02ad) (w 0x39ca77dc00510e9 0x2582128c48904a2 0x196c7674efd9626 0x3b9e773872e9dff)) (q (w 0x242a780cae1001d 0xc461a583110936 0x32b2781c39b0d95 0x1ca2782c7110aea) (w 0x3c263898f07870a 0x196c48b4f0b8cc2 0x3c3e33087289e1b 0x1cac7128c5d1dfd)))) (q (q (q (w 0x297277fc7130e52 0x2d3252ec07904a2 0x179a788c2d7046e 0x2ec448d4f138ba2) (w 0x249448e89231242 0x107e05a841e9e2b 0x2af2217c42f0919 0x246e14abd8aba)) (q (w 0x1d0c2d38b5e9b87 0x15042e24b5f8e8a 0x3c6606a8c509e2f 0x5b46284f1b896a) (w 0x176467d4f1d82ca 0x34e476045d9956a 0x59445d4d3986de 0x3c760b88f1c9177))) (q (q (w 0x3a9c32d85751879 0x26241c28e250e52 0x3c7e3868b3f1422 0x38942d4868117f5) (w 0xe14790c7450e86 0xe147124f238dee 0x313e62788849e4b 0x325c1cf875b1e45)) (q (w 0x3c8e1cf8f1f0e1a 0x1ca45f1865b1879 0xe1416e8ea71c4a 0xe7c791870d1312) (w 0x1d641cf8f1f165e 0x7440f38c349e3f 0x1ca431f8c5283cf 0x18940ec821c9e47))))) (q (q (q (q (w 0x3c9e3ad89728c4b 0x3ca63a8846f167e 0xcf45c680e91181 0x2fe423786f70fba) (w 0x2862074c2db0ea2 0x2e3659f86f71e42 0x1a04790c00b1cf1 0x360475387430aaa)) (q (w 0x326c64f866e9b03 0x38942aa85889e57 0x3b6a796cb3f0dee 0x15943be87af1dee) (w 0x1c0c58880b3111e 0x1b9430e8665123a 0x285c03a8f210736 0x27ac49e8b8d0b52))) (q (q (w 0x1d0c5878b710d02 0x3a4597875b0e8a 0x1b742378b3f0dee 0x3ca416d875117f2) (w 0x3a61cf83a10746 0x67462a839b1719 0x1d442378b3f01d2 0x12dc26b40e9873e)) (q (w 0x3c7c3ac80e8833b 0x2dc61cd8d8081d3 0x2e36332857f1621 0x1a047218dab187a) (w 0x1be423783e10e86 0x1d645084d818ea2 0xe7c07489711b02 0x3a62968f1f0742)))) (q (q (q (w 0x132a6c0c39b1c41 0x82c00486d90ab2 0x3bde7128f229c87 0x3c8278fc39915ad) (w 0x38943218f2188da 0x36d41c283690aba 0x2e346294f2385ba 0x3b6a5c6c9790d02)) (q (w 0x21fc485883b0efa 0x3ca628c83a101aa 0x3c8c79487591719 0x1d143a18dab0b16) (w 0x1d446c0846f073e 0x3cc62bf8b9e9e5f 0x196c58885bb16c1 0x25e45c6874718a6))) (q (q (w 0x1d1c34e8f16971b 0x2e342ba859f0e4e 0x133407a89791e62 0x159458c4f3389ea) (w 0x3bfc75380b31db6 0x162c70b4b19870a 0x3cc458c8f291826 0x360428c84b5073e)) (q (w 0x385e06a83a10ea2 0x389439486411e55 0x385c4c8838506d2 0x1b443a8846f073e) (w 0x3ab41b646418742 0x2cc76d88470f46 0x22cc4a485990322 0xe64794890b1306)))))))))) (q (q (q (q (q (q (w 0x158c3958129070a 0x19042a385750b3e 0xe841d383a901aa 0x11bc28c839f1e66) (w 0x1d446c085b30dba 0x1a3a1d3cf2f0d9e 0xe9a146c643051a 0xe8464b43a78eb2)) (q (w 0x1d143a18f231e4e 0x19063a8846f073e 0x19c2d68b6f0e8d 0x36d41b48c010266) (w 0x31b42bc839b0e52 0x264432d8d7a80cf 0x1ca42bc8c9f00ce 0x3aaa033c39b18da))) (q (q (w 0x133464b8133870a 0x19a321c75108de 0x3c9c1d086430eb2 0xe7c1d386410da2) (w 0x19e3a8846f09ea 0x2cba1d3c63f1e41 0x11bc1cd8e2116e2 0xe7c3a88bf90df2)) (q (w 0x1ca2320c06705b6 0x3c821d3ce25074e 0x36343c98c0717a6 0x36ac0e081d10416) (w 0x190e3a1829103c6 0x340c01781d70435 0xe8c3c786430eca 0x248c4c889611286)))) (q (q (q (w 0x78c1cf89c913ee 0x25844a18191053e 0x370c1058b0f1246 0xcf4148807300ea) (w 0x5b4067831b0642 0x1b9c27a801f0196 0xe643a28f230b4e 0xe7c6d58743074e)) (q (w 0x198a0b6c6f905b6 0x20cc62888830166 0x162c0b68b5107d6 0x146425a84cd0e8a) (w 0x1be437386dd08de 0xb6c1cf875117f2 0x1cac2aa83a682db 0xcf4721420b8e86))) (q (q (w 0x86e16d831b0642 0x31443ad80b31239 0x2c3c344821b0196 0x1d143a1858b165e) (w 0xe7c266816d18aa 0x11bc28c84b509ea 0x1d6437c86e70ea2 0xf8c07480670c82)) (q (w 0x3a6796872a80cf 0x5b64c583a112e5 0x86e059856d10a1 0x245a033c3e500cd) (w 0x19b458842918cca 0x30046f543e58afe 0x3894394857507d7 0x190616e83850e56))))) (q (q (q (q (w 0xe844c9846f073e 0x190e3a8806712f6 0x4d471283eb0e51 0xb746da83850266) (w 0x11bc1cf84cd0c86 0x19c4bd83a11326 0x1dc04941338ea2 0x1ebc76d814b02a2)) (q (w 0x24e05981910efa 0x1354381844713c1 0x27ec0498831111e 0x2cc17f80670ea2) (w 0x330a09ac6dd0a5a 0x5443c8804b008e 0x1e843d187ad14c6 0x4d44188bc687d7))) (q (q (w 0x18d41f581050126 0x15fc2ba89631bd6 0x1ca439383990aca 0xe8c09982ff13f6) (w 0x264c1ba8191074a 0x2cc1cf846f0c82 0x19c3a88d81124a 0x289a09ac6dd0a5a)) (q (w 0x15d46f587590cb6 0x386a1f5c72b1c4a 0x1b7431387031492 0x27843138add088f) (w 0x192436e86611442 0x1d440338759144e 0x207c39146418a5a 0x1984510862903b2)))) (q (q (q (w 0x2d2c4a28759144e 0xe644b18641172e 0xb6c296813507d6 0x2cc1cf846f0266) (w 0x19c3a88d81124a 0x24c0824133866a 0x3942049c0b30efa 0x4ce3a880670266)) (q (w 0x4d60c880b30295 0x39421f5c52313c1 0x1d44033839b1c42 0x19060338751124a) (w 0x289c321c5751d3d 0x38943ad87591436 0x19c23787290e56 0x176452f47ad8ea2))) (q (q (w 0xd4c00880770096 0x4d40a88357025e 0x1df43d78edb020a 0x23745ee88291062) (w 0x1d4403389cd13f6 0x2cc78e81910dba 0x4cc25a85190dce 0x278203bc3a3066a)) (q (w 0x289430785cf1112 0x3b6a09ac2db1696 0x78c3be83210196 0x28946c6888f0dfa) (w 0x18a430981d90e06 0x19241f48135128a 0x159468b87271442 0x25ec51382db00ee)))))) (q (w 0x264c4b183a10eb2 0x2cc3d683850732 0x1464237839f0c82 0x1d4437386dd066a) (w 0x33c13300ce 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,128657491853459),(6,128657491853475),(7,131952268165232),(10,89464347826477860678582277),(13,2353017036080757964170407656497157),(14,292187098568775816061250772999),(29,54503702640835042062978554688285376516),(30,9740205143287027277828),(31,9740205152083120300036),(33,10201727113),(34,11275468937),(38,9887945731261939687428),(39,102815948365981),(40,11437427216151650689062),(47,14942214005766452543494),(51,382841706682744857),(55,128657693253660),(56,54503337871927964073275492073225134148),(57,95668115996806),(63,126940162754778232313184264),(72,767558489734897463723427012627),(73,324017471605476366040061649034817244382718079036268569),(74,130869245464505973024653331),(76,41543243233435992865833255967204409500),(79,117658147291287),(80,963870387829194903),(81,1126035158719455379),(97,2056318),(109,8523251546600273944726),(111,999917878961709203),(115,7748456757111532191891),(116,77078245340859945532752028),(118,819742003801809042),(119,963857191877664914),(120,963870386419859607),(121,963870386419851410),(133,8523251546599267180693),(138,10805747849),(140,9261256434031359631513),(144,609131788111892360949530804372),(152,1022575349041176426090307477523),(156,619035913036677177452637946002),(158,137997165731865),(171,118210252169369),(174,995390636344713365),(182,8264979114614571147327),(185,129660762420795607546544150),(190,1040432131183288470),(192,1004422576154566802),(198,118477608307068424572575750),(203,3449113),(204,2743242137649885606854581325556615383649689620),(205,693275741697817789794676277265),(206,102762974726249779869425684),(211,55616823408919120069165201),(227,124825206662251983023669283),(229,105565130121280),(239,163421384845592134983488684036),(240,247607956756579826726766428164),(243,15237474508084322050083),(250,10846928735012546469922),(251,10847144907794660253730),(260,819750800968704162),(261,9408965512751396389042),(262,1035927981531660455),(263,1035927981531652258),(265,160632553081960117511931400151276110512169),(269,31435650370190558779121689),(277,1148555360108003400),(278,103065427659189656555765810),(285,65798611401359282513404559324264660998),(286,17613853133046236291952358486117171206),(288,3800484189480675639332),(290,693314125387869077034733117465),(296,107598198429891477224431661),(307,123157316124768),(308,8707858611021116997805),(316,886400735498763035597200678959),(319,124825649438156246720266278),(323,9372031486712725946576),(324,100067035119783),(326,131957436235947),(328,8892398125297182146588),(339,8855193795855399624744),(342,864785694038827049),(345,869292046472691846),(348,1085473624947933318),(361,14499438109751106387972),(387,71946574860353840919886549875855400968),(388,11437260579666835849238),(392,846769648946331676),(395,855785096552431766),(399,69822587350213336656715910),(403,19607898000342084483055836563415179286),(435,855787295844155546),(438,14794640053176776130566),(439,12544240881519320178708),(449,12550643860),(451,1026937274548166740),(453,14765482141),(454,106114483298452),(459,11611119763),(462,126941380505638513257439277),(467,9224480053769379741874),(473,118479416146543790589607942),(474,990897483754766380),(477,869299743993495686),(478,118761685950621),(485,96716463916148333144834080),(488,1148522920890466438),(494,2089338271804474187570574700912676),(498,140202833715373),(501,5152044030746380199968320124067865),(517,108312768168070),(518,13355991186),(519,116009349562502),(527,102762089264516544027893765),(529,11953868503918762827780),(530,11953940561512800755716),(531,11953940565911115702276),(532,1053968221517553861),(533,14228750533),(534,15302492357),(535,71335036063469213077577868),(538,179226167279687),(539,252561531298705554139634515972),(540,179227241136199),(541,1753287),(542,1884359),(543,15436792007),(547,6896311451735563062148320029245460),(556,15053020595190753755202),(557,12282208409),(558,112710814679174),(561,881448370989410184924271812644),(562,846786653983331405525146026057),(563,120407396073606),(564,129203489095814),(566,128657491853447),(567,16845357141),(569,102762974708232082422341652),(572,119686534126683053747281926),(573,126941195970631135958433804),(580,13134568225872584286281),(587,11437373172956055093273),(588,1126019218149957816),(589,1532088),(590,15839273147),(593,812120101421584147895967424520),(594,12396716473473078755344),(599,123159329734800),(600,131955422757008),(613,981902380739747986),(615,257522660409556646080314417160),(616,107598235323379625314517013),(618,12544200349672429617172),(620,31133566489239492302782484),(621,59157542118930243018153574775885766676),(622,292185284921710918889868861460),(625,116012168552597),(644,999917878962077846),(645,8191327264458147020934),(647,1108008118578200754),(657,250093207523047756379608817689),(659,102762974748764479068282905),(676,102762974739760578751537172),(679,126941712488478997090025498),(682,1148553159742546110),(691,102762974748767778006278164),(693,123314344747336099095494722),(696,56494542842845254245630084828641853460),(711,2576128492272046993798200480104454),(713,16175038637),(714,8032096675049588280127517135863814),(715,12913153249393756520478),(716,12913288357932669026334),(717,12913288357382577635358),(725,631424986976036317172239302790),(726,1008928926708973726),(727,1144037465621479582),(728,1144036915530088606),(744,250093812170447533423001124868),(750,254428528097405331854512304655125540310407590812106756),(751,2531773935528590794359474814497304204036807765383853424644),(754,13134568226422339960868),(756,864794493890797632),(774,1080990369708310633),(777,32644797613786116519206953),(780,130306759041187),(785,107598567396306945705582628),(786,732894659137843766874228465702),(789,89767132886386055603101732),(792,883923342897642492283918254105),(795,107598678090285486655184964),(797,693275741144415467583658205204),(798,1022572628662875835702933266454),(801,76775681943649302175383678),(802,1130532711032996003),(805,65305546110558776927524043133746167844),(806,32644797613785568709779494),(808,94563973373996),(812,16175161573),(817,206718655463452),(826,153826074712310752356334116195437035700228),(829,13503584177088541573166),(830,13503584176538450182190),(839,1080995317913796782),(840,113945612425733335698653254),(854,77077544224957612397109392),(855,12544339963460102823956),(869,954866486438207572),(885,28317910073432023093210896719680852574400040534020),(909,72539681711468855488225305),(912,35667296630261778424987684),(913,257522056795314166894040481812),(931,140203706269886),(932,62870636635070971071570060),(933,9224398978530592596178),(944,14351864145614343290884),(945,14352044320389790793794),(946,14499438098204019703812),(947,1032473428561955796012945842181),(948,17047142519),(949,14794766178158820032578),(950,14610172612439680614406),(951,15089733908562725355524),(952,15089787958356128956422),(953,103366643654809),(954,13208332683068834390054),(955,3481897),(956,93694961032856553415655449),(957,2271867584580155762065474714730502),(958,3547417),(959,106115490005161),(962,106180062849765389539109875396269857357828),(963,3318025),(964,2760969),(966,126033542186047456325828627),(967,14462598659850004201478),(968,8377477000597060416286307802914836),(969,140203505017022),(970,128452869835063674763231274),(971,7261870194180952373614738944606230),(972,4650245762565425922575085990649413202125832196),(973,20273079937896535517608669670483050521),(974,3481929),(975,137455128633532),(978,74356833941526190025367704),(979,16175112385),(980,13135149190224515080265),(981,1582191373794443236556237485244420),(983,3547421),(984,3481959),(985,3481969),(986,421969742677092898114105378711087295365124),(987,137453383598263),(988,1338772745269375909803418336673796),(989,3252519),(991,3006759),(994,3449129),(995,3088681),(996,3547433),(997,1540314091997552725),(999,2150098839976533167854894152990724),(1000,3416365),(1002,3547437),(1003,3514697),(1005,122105640140007374858846224),(1006,7932955736241568293014),(1008,3449143),(1011,3547447),(1013,3383611),(1014,3416379),(1016,3547451),(1019,10872832079),(1023,3547457),(1024,3187055),(1025,207996898847158477818741964804),(1026,3252549),(1029,3252551),(1033,3514711),(1034,14499618272979467206722),(1036,1076457628526428294),(1037,1035933479626268736),(1038,84628386370172851560062996),(1039,1143983581363347525),(1040,12953395363),(1041,128657491853384),(1042,41543364890752995782598201984075350168),(1043,132505916776636),(1045,12282339497),(1047,3514709),(1049,3383639),(1052,94568872820780),(1054,92369849565224),(1055,139648849559678),(1056,77076142290422957528449158),(1060,125355198398564),(1061,3514721),(1062,89070912028700),(1064,3837337146331765342228),(1065,3449189),(1066,14027432124),(1069,3088695),(1071,126454710026342),(1074,117658617004118),(1075,105563989098560),(1076,100066430959670),(1079,1144019321196298385),(1081,3732416506929425325266455986593936),(1082,89070643593240),(1083,123156175143008),(1084,8523251547150365376681),(1085,122060489269402),(1086,116559105376340),(1087,12617996332616766644249),(1088,31132238197548901095252000),(1091,26296534919090384597655577),(1092,267426484283635823224025587732),(1096,127006882062505),(1097,1053962173263904832),(1098,8117526748223207784582),(1099,3383679),(1100,1053962173800874068),(1106,990909029164671124),(1110,1130522268021661844),(1111,11437801045707047976967),(1114,837765198806908986),(1117,84628054283738580041015316),(1120,9224480020230516654214),(1121,1022575349041176431039385059378),(1123,139649185103991),(1143,1067470223769706644),(1146,14161510571),(1160,1080989266169692265),(1163,1053962173263609884),(1176,83569393999896),(1179,74355727132375418508853392),(1191,14362542169),(1194,55616786528941771532173456),(1203,139648178307161),(1206,9408663734191557648528),(1215,102265454215226),(1218,1148524020670529670),(1227,1148522920622030982),(1230,105015240040582),(1239,123159664853081),(1240,1008895387174584409),(1241,15839494337),(1243,106115489800340),(1245,130307496738860),(1247,1148547663124029610),(1249,554626153516774707917492453380),(1251,1130524467246309524),(1253,1026943871617933408),(1255,140203505017030),(1257,4990022472863264961743147561582738),(1266,869299743725060230),(1268,8892199941622461628550),(1270,12953297049),(1272,1085464828318040198),(1274,69822587350213885338714246),(1276,74355727132375418844422291),(1278,631420150498008126055739801686),(1300,16577429688),(1301,131956831232101),(1302,131956832239721),(1303,117110337847449),(1304,123159665344601),(1305,117657945514073),(1306,6937351635686232000508412083757078),(1307,1053944579265757355),(1308,11474406302382025277496),(1309,596756921190862108112477814918),(1310,16779018433),(1311,1974501),(1312,14295687321),(1313,16779190445),(1314,8892344075504718184593),(1315,1022574138971415461419706368031),(1317,120410819035284),(1318,137454793007317),(1319,106115221553312),(1320,6789194545579406074001),(1321,16779149505),(1322,2150158270771006118228631549427716),(1323,11437553315291949621286),(1324,117110606282909),(1325,864796144299327633),(1326,3969672858456849990580679957162054674584682505),(1327,124826092412252981700476978),(1328,106115221397652),(1329,3416405),(1330,129757741818061),(1331,972894629849628806),(1332,9408839397116543647830),(1333,15436415081),(1334,3481957),(1335,14647012050793696116740),(1336,1582191373794258791636246970105860),(1337,3088705),(1338,12282175636),(1339,2793753),(1340,72846599242925462586622112),(1341,3383607),(1342,77077913200374232416256134),(1343,869292046204256390),(1344,3383655),(1345,2941285),(1346,287235338559208272290812108841),(1347,137455463973047),(1348,9076798002144061595846),(1349,732891031327367254858969456648),(1350,886400735498763035597200613417),(1351,1126035161471139987),(1352,108203177889075699699343401),(1353,1126035161471426738),(1354,8855234388183685071007),(1355,837764099160416317),(1356,100065961246871),(1357,3088743),(1358,117110606282899),(1359,3449209),(1360,16510501051),(1361,12617965737),(1362,14161477780),(1363,12550856857),(1364,117110606332051),(1365,9076770979996407218326),(1366,123709488275604),(1367,17114693820),(1368,117110606110846),(1369,609131183648982553635815882898),(1370,2150158270771006118235229424582662),(1371,93997229354213564211183636),(1372,19607897943394122334557266076468690964),(1373,12617973923),(1374,122606016749714),(1375,1062975420973621459),(1376,12617801876),(1377,1004400035360940166),(1378,255046176864330879080394727460),(1379,1148555359906676951),(1380,101715093749800),(1381,8892199939422498898056),(1382,7859114700806403817619),(1383,954858789118541908),(1384,9408866422016467181778),(1385,812120101421584147896101642248),(1386,113945538539667402288300052),(1387,137454322942125),(1388,15348222557861031116856),(1389,869289847181066376),(1391,106115489800339),(1392,103366442295443),(1393,9408839395470833500310),(1394,102762974703728481855021076),(1395,1531271707766587412),(1396,1876180),(1397,990912329042010260),(1398,137455128248493),(1399,12953518258),(1400,3416421),(1401,1053963823135326272),(1402,869295345141883030),(1403,2353026940205645760928668862193700),(1404,1035951071812313184),(1405,101166412513425),(1406,2924885),(1407,1148555359906439351),(1408,1603338098971279396),(1409,9076626847213192241302),(1410,106114483298440),(1411,693273020692386448246155976712),(1412,11437553315291949621270),(1413,117109935120537),(1414,4868256207162478249720956398600336),(1415,140203907670206),(1416,17114693852),(1417,12349489325),(1418,16778895557),(1419,9408668240540568117401),(1420,2843673082402696714499913179228651079338237974),(1421,132505111208105),(1422,16779149405),(1423,16778109021),(1424,1876141),(1425,11611168916),(1426,8892159402078050238600),(1427,1144035809843478556),(1428,1085473625417785480),(1429,995412072324562972),(1430,104465954168967),(1431,16107962433),(1432,137453249241245),(1433,860289793879400594),(1434,12550774932),(1435,49852094148566569341403767552728121356),(1436,1148520721666203798),(1437,1053963823135244342),(1438,9371810715761507786807),(1439,1148555359034204350),(1440,1067458672320086080),(1441,1148553159809441975),(1442,9408708773487305965718),(1443,13208400242012121243718),(1444,94905178138069340432818202),(1445,1040435979809603753),(1446,94905362591999278646181930),(1447,99135754527523827993837585),(1449,3456755716564354659121853792878012351750733828),(1450,1603340847884836900),(1451,140204243271902),(1452,105563586043932),(1453,85767880351772),(1454,77078245241767559188373638),(1455,631424986976153430005078163590),(1456,140203907702992),(1457,17114693825),(1458,1148555359906701527),(1459,12953542840),(1460,12953542809),(1461,869299193029795985),(1462,995382389537726610),(1463,131403183644834),(1465,1067472971340054592),(1466,126455314186407),(1467,732891636823294734149783724068),(1468,12544308438262711230531),(1469,93695551328666912121307177),(1470,7932928714643804045465),(1471,972895731307806868),(1472,9261278953130149126304),(1473,732891938021731965830582026265),(1474,3514649),(1475,3088665),(1476,93696104717478324525719593),(1477,732891937394506636878170759173),(1478,631417430156596518016798031926),(1479,1876173),(1480,55617081717386495095152791),(1481,113643380997850725406548024),(1482,1693410090444988472),(1483,17047535735),(1484,693273021061321334668216442900),(1485,84627943648315082530856985),(1486,12544673229832528240660),(1487,135805861069005),(1488,6653261772264271978367790092984328),(1489,1148555359436816562),(1490,2084403467049405538270549240874693975910806444111651045392),(1491,2048738797228021553196900435566614),(1492,732891937394538162075562434568),(1493,102762421346442267177754644),(1494,7969961829224420925593),(1495,15839223981),(1496,9408965510005369086167),(1497,139650862661745),(1498,140203907670214),(1499,959370087273791645),(1500,959372835851485337),(1501,16174768301),(1502,12349448355),(1503,1085497267401105584),(1504,140203907670182),(1505,140203236122793),(1506,103367511405016791560798230),(1508,93695551328666912121233430),(1509,3088727),(1510,1148547113099468983),(1511,105565330546729),(1512,9261373532570748764310),(1513,140203102314701),(1514,9076793500193768792262),(1515,55617339931263982684496008),(1516,103368729025237493704482901),(1517,7969822190145161576469),(1519,15839567941),(1520,14362787959),(1521,8154447273364238590130),(1522,2576083914944398493133443833167880),(1523,123155503587413),(1524,92366023991336),(1525,15033114709),(1526,140203102216397),(1527,1053968771273293926),(1528,1126035160867070115),(1529,113643380997849625894920248),(1530,1085498366912733360),(1531,8191327264457341984921),(1533,1053965472738410592),(1534,7932955736791659724959),(1535,117657945448533),(1536,8744815141316982169778),(1537,113643380997842478062567465),(1538,127006882062499),(1539,131956697014313),(1540,732891939128536614101445804040),(1541,812119194395164532798566768648),(1542,1582191373794258791633498526580740),(1543,13208364209366676987945),(1544,65288783417701809146478736),(1545,1053962173263855674),(1546,120958895996972),(1547,138002400739352),(1548,51510160895823749418672850371321397252),(1549,2190755283370248495375868175425577),(1550,70729023437987629401161891),(1551,137455463973027),(1552,1053962173263740972),(1553,869295895367360566),(1554,107598567364772951415431204),(1555,1067472971340554304),(1556,1067438881110786076),(1557,16845865108),(1558,102762974726248130400165907),(1559,1067481769177907300),(1560,1067481769177907244),(1561,742796666782169733297973993489),(1562,124825391170226766032961571),(1563,3122224120148755144278218918196238449356472324),(1564,140202431144114),(1565,132505916678317),(1566,1053962173935091798),(1567,120959232098389),(1568,7221379648655332684584615657373716),(1569,108203214751036998446268454),(1570,13208332683067693391913),(1571,3763460089245669244944),(1572,1035945572240908312),(1573,954852741670437013),(1574,609136019610515423686621864086),(1575,13909259411126936436756),(1576,19608019702233996458672799008914849812),(1577,1053962173263822902),(1578,1008892082800304153),(1579,74356833941526190629372056),(1580,1080995318115123374),(1581,881448370804924729788666847273),(1582,15101026461),(1583,19275996696640531701773554442528407620),(1584,19275915559573569796012425065751937032),(1585,1080992568060772464),(1586,1130535463570473072),(1587,1126035161202704531),(1588,381157128566432429790713034152267753922568),(1589,777463219122592087540249108499),(1590,16779018397),(1591,12483207226),(1592,12953551031),(1593,1581239),(1594,84630378686081858195890196),(1595,107598678099292685909925924),(1596,9371999953267587645566),(1597,12349489173),(1598,1053962173263708200),(1599,12617678995),(1600,93696104717478324525588505),(1601,75565981140069254185713692),(1602,12544308436063486500884),(1603,10883876259756947587076),(1604,130299644903468),(1605,12683935772),(1606,12684099612),(1607,108203214755541697383677987),(1608,732891938021731961982089986073),(1609,102816686514200),(1610,15369535661),(1612,107598678076773038303813667),(1613,130307497607280),(1614,1540282755446382614),(1615,130306759041136),(1616,89070979162196),(1617,693273020434064475570141560849),(1618,137453651853469),(1619,732891937394493123879929782280),(1620,138004615004260),(1621,138002401067072),(1622,137455128584412),(1623,14227808281),(1624,89464347826477860678557704),(1625,732891937394538163725098360867),(1626,540417582215828345356596821566431277760518),(1627,1085488469428731944),(1628,564532698138107373520033136656),(1629,841870561786547103951902908498),(1630,1008895386972848156),(1631,116560246227028),(1632,594245072691046850945888796688),(1634,693273020434100502167801700360),(1635,864746659497156672),(1636,131953409015920),(1637,131954013012080),(1638,139649990410366),(1639,93695551328668561455898665),(1640,98416492429336),(1641,32644834507274263938359332),(1642,1148553161084854494),(1643,59489889687644719326815724927050891286),(1644,107598678076774687773073476),(1645,89464606297072073175277604),(1646,137455128584404),(1647,107598678072269438676475945),(1648,15301681193),(1649,137455464046739),(1650,119686534117683002794442758),(1651,12349530260),(1652,232759024658453856363122933785),(1653,102762974757775527016833092),(1654,59157542118928731860879056489618776132),(1655,7221379650771432515789579843346473),(1656,869295895098925204),(1657,1085473625417818272),(1658,59488125444868289422899942028556886086),(1659,31435539689713472071057433),(1660,287236245069096510587331256361),(1661,1764762774112797123438590556241924),(1662,108314177724550),(1663,262469585527588075253608267780),(1664,1107986124788408470),(1665,693273020434064477219677478917),(1666,1026944424528748748),(1667,257522661221276436268543426585),(1668,2231322579062277784232364159156265),(1669,819743653069250706),(1670,16107995241),(1671,279805582444985181619504750612),(1672,57430765657770610398552216),(1673,212947450041573385342862540804),(1674,59485062437015105915108400262820184068),(1675,132506520879230),(1676,1148520721598955670),(1677,990910679572963476),(1678,1026939476592181396),(1679,12953518228),(1680,16782984223636575101623001793100513305),(1681,108505446138378965351972886),(1682,9076761955202013356184),(1683,1126035161202991282),(1684,12953469097),(1685,933436108765779240914088304660),(1686,959368986084155450),(1687,1080981565830013013),(1688,1144036915530088609),(1689,12282339481),(1690,19275996696640531701791573239889805380),(1691,1876053),(1692,31133566520765790011596820),(1693,2393611563733162676467502080901140),(1694,15839617212),(1695,7121289990348245041297),(1696,77078097879507244225880257),(1697,14698586300),(1698,990910679573217433),(1699,6287752498754880331020211216056324),(1700,120411020501140),(1701,1022571721747150195846537592854),(1702,99136972084698533870510150),(1703,990910679707459780),(1704,19608344260406572436250161416688418884),(1705,101166411554825),(1706,103367511432038939215175750),(1707,1148550411634393254),(1708,128657693253728),(1709,9076626847213796245527),(1710,1582191373794627758048966672064521),(1711,126034796753829742013726788),(1712,108505372369417618980487236),(1713,118780098020886115820675078),(1714,8376927346756989315111820814901273),(1715,1112518866104737967),(1716,14462814860124271362078),(1717,11745296521),(1718,113945612425733335698423846),(1719,2393596711475411624805697893892134),(1720,1855539677030326328),(1721,13171506757163304026168),(1722,2393611567964845834538164414775332),(1723,7261870194180952373618037546737705),(1724,1148555360108077215),(1726,1108018015256764582),(1727,132504104542374),(1728,123705595248725),(1729,108203214755541699262816303),(1730,4381530368342877960579801465110664),(1731,8523220017553987543176),(1732,100066832949305),(1733,9408965510005637259447),(1734,2393611566755329507414853835604004),(1735,7221379650771543236786418746949652),(1736,9408708775686396371120),(1737,9224371956933029175443),(1738,1148553160681996466),(1739,6288116475492480264428802510569513),(1740,777463219196379063835288641562),(1741,140203102052525),(1742,15436791927),(1743,105015307264163),(1744,15772459204),(1745,139653010038880),(1746,17047486577),(1747,1040432681274597526),(1748,9076883580983415718054),(1749,1148553160010981566),(1750,9408965512754818982063),(1751,8117540287063797284998),(1752,16778756189),(1753,1466422),(1754,12752216218),(1755,1058469072567173276),(1756,9408668240540568248489),(1757,105565129949248),(1758,1107986675685277831),(1759,2393604140324573219754021319417926),(1760,2924887),(1762,9076626847213796245663),(1763,101166412513432),(1764,2150185509078721673959301611405318),(1765,999917328065290387),(1766,828762948092846232),(1767,8412706206641659936916),(1768,12617973907),(1769,9408708775686396371078),(1770,1108016365720379555),(1771,102762421346442267177754649),(1772,999917878962077875),(1773,129756130975901),(1774,137454725931196),(1775,1148547113099509926),(1776,9076667381809868628134),(1777,841834289289466077568756686868),(1778,76775312806084401725513891),(1779,107598678076772488548261924),(1780,1144017671794344062),(1781,1144042962843959422),(1782,101166412398631),(1783,3800421132487614603289),(1784,7969822194543208087700),(1785,4381530368342877992108847482945672),(1786,16779018427),(1787,137454725595309),(1788,906210194052786854044901949485),(1789,19275915537287626663686616996913922116),(1790,139651131097188),(1791,1144003376062832766),(1792,15973802119),(1793,1040432681274646680),(1794,129757070663806),(1795,3456733936997246824981584219912791172441047044),(1796,140195182403647),(1797,42207978814360285542790812102980583587),(1798,9371972910221762240575),(1799,1085497816955404342),(1800,828762948092846216),(1801,819747494983811097),(1802,13540261456164526620678),(1804,132506923532476),(1805,881516070650823149021578207252),(1806,132507124736176),(1807,6896638309618302803164300118237204),(1808,1013413280788496469),(1809,14765531249),(1810,16778895548),(1811,140203706245335),(1812,9408970009756571443397),(1813,140203907670230),(1814,93696104703966974746763283),(1815,1085498367919399057),(1816,132507124990097),(1817,1053967671761666148),(1818,4381532844222661455497714086346886),(1819,1053962173263577112),(1820,8892402629996724232396),(1821,1126032413967556832),(1822,116558433886297),(1823,869290396399902854),(1824,8634071641874781896728),(1826,75566940483363176556175494),(1827,103370979460460491859222550),(1828,693273021504043192437245681669),(1829,3387454592721786398483201567039524),(1830,74357129229057800763785362),(1831,119686534126683053747314694),(1833,17047486656),(1834,139653009899585),(1835,864780199165861952),(1836,12618104422856315822087),(1837,9371999953267922804862),(1838,75566497811068644672905312),(1839,9224380946535936819296),(1840,123159530209376),(1841,65289927187904619238072468),(1842,97867676278827),(1843,846777895485644828),(1844,972878135094829192),(1845,15302557813),(1846,3088713),(1847,113945095817803035383988232),(1848,102766479864342707608158293),(1849,13134545706773861965860),(1850,1026915278745280556),(1851,107598235323386772274356229),(1852,619044377214654560520776073350),(1853,1085497816955289640),(1854,13208400238713586335751),(1855,402938189067800922036604726386664038072329),(1856,93696436957031684236566569),(1857,8892398116500686864468),(1858,124523639479311455545344068),(1859,92365487022120),(1860,15369715824),(1861,15302287460),(1862,8855504637150434468012),(1863,105559626555456),(1864,107602884312722561298858020),(1865,8412706208291262996684),(1866,13134581738870489555012),(1867,8264988122917767422048),(1868,12349284499),(1869,123157315993696),(1870,15033852000),(1872,1144017671794401406),(1873,1144017670787768446),(1874,117110606332057),(1875,17114562748),(1876,1126020866880536749),(1879,1053963821725753408),(1880,732891031327407791653662302216),(1881,98417834737708),(1882,1080952981548081264),(1883,4787203330400589339405592286306460),(1884,954861537763459221),(1885,89463204128345290686365721),(1886,1531274456680013844),(1887,107598678076772488548032553),(1888,12618036868861838139465),(1889,13208400242012188368963),(1890,15301681255),(1891,9224444023324234096815),(1892,841834289289466077568756719645),(1893,76775681939150650954490061),(1894,137454793007309),(1895,8634089657921954873372),(1896,8301872588466258681884),(1897,123708816982189),(1898,138002400772124),(1899,1085491219483025560),(1900,8744810659159844683820),(1901,693273021504083733080027897878),(1902,65304613132084923109252828698909917188),(1903,12550856873),(1904,89464679867871187450511368),(1905,118761551495325),(1906,1026939476591968404),(1907,9261351013471287967768),(1908,1130529415317094613),(1909,103366442328148),(1910,1080981019430133872),(1911,7859159753296157311004),(1912,1008923425392205920),(1913,103367511535621730644574230),(1914,41543243233438108855015522233394618524),(1915,9224448517025102741558),(1916,3456776136164825906999493341162072378068566020),(1917,89070643503128),(1918,1080965077584969772),(1919,1085491217872412700),(1920,8855283933276473073776),(1921,954856040272437332),(1922,132506520920283),(1923,16779149499),(1924,1933499),(1925,16175112379),(1926,8892398116500149600284),(1927,137455128584380),(1928,94905362591999278646140963),(1929,3969690553638714926067063953873865666218475524),(1930,619017172398739073801984327708),(1931,68010268698601198112604312),(1932,19608019702233996458672811653768355860),(1933,19608019702233996569353276096025665556),(1935,16779092141),(1936,9224480051020600803506),(1938,16778895547)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a03bc39b1545 0x15042e3406787c6 0x4d61e783188267 0x3be21a9c7a91419) (w 0x3b021abc0370062 0x2c7c26a43e38b16 0xfa631384171c36 0x125c58c82d11215)) (q (w 0x14b403384b501aa 0x198c4418a7b0dba 0x244a28cc7511b02 0x3c1448b45d987d2) (w 0x9440ef464197a6 0x63448983f31ce6 0x2d40f981f11ac6 0x183c2ec85fb015a))) (q (q (w 0x190448f8c0f0b9e 0x168c5b28cd50ce2 0x146448d8f150dee 0x16cc23780670d26) (w 0x14b448a88a3121e 0x223c3ff88831502 0x198c4428af114c6 0x1d446c089090dd2)) (q (w 0x6363ac8922815b 0x2b63a88d81015a 0x77e6148e1f0e4d 0x77a0f9c57f1d9d) (w 0x1d446c0846f0bb2 0x2bc453186dd0a5a 0x77e34982db0df2 0x122432481f30e4d)))) (q (q (q (w 0x168c66a8641123e 0x16cc237891b1e2a 0xcf417c41f38d26 0xf8c66a425185b6) (w 0x247c5d086411242 0x322a1f1c6931852 0x134c2b2872b1d62 0x18cc01c83e3082e)) (q (w 0x7cc25a8251120a 0x20cc36e852d08de 0x298c44787c91106 0x22343eb888515e2) (w 0x1be43a88d810cc6 0x22140ef80a91226 0x6343a88d810cc6 0x2b63a88d81015a))) (q (q (w 0x77e42f840d1769 0x35920f9c17907b1 0x196c50f43e38de6 0x286228ccc9b185e) (w 0x1d6c2eccbfb0cb6 0x1d442378e250e52 0x11bc63685790eb2 0x1906056839b0ea2)) (q (w 0x2b4320875b1239 0x190624084b0815b 0x20923d4c4331b7d 0x9fa3d6c4c50b52) (w 0x1a74320427f846a 0x168c52d8b570b92 0xf62320c6f7167e 0x5e45ab88258526))))) (q (q (q (q (w 0x1bdc59f85a30c82 0x2b619a80ac8c83 0x29ec3be83570209 0x14b45ca8883111e) (w 0x199476643578dd2 0x158c1b2872a9167 0x27f448ac575098a 0x335459f84f507a6)) (q (w 0x260e45986f70b46 0x144436b84c51e41 0x260c1ec8183087a 0xa4c66a8bb11166) (w 0x2cfc2d186f716ae 0x292631f8f069307 0x292448a8f2513f9 0x1bdc5ab84f507a6))) (q (q (w 0x277a1e9cb3f0b46 0x6440338a2306ae 0x25e44fb89c90166 0xf843a8846f1306) (w 0x19063208b10922b 0x19042bf857518c5 0x264416889150d16 0x2d5c4c1897907a6)) (q (w 0xf8437b85a308de 0x275a1e9c0ad0ea2 0x279c4dc8a0f06ae 0x644033832701aa) (w 0xd5e29680ad0166 0x162c2cf8f191879 0x30f406a8b188c83 0x1cac32d85750d92)))) (q (q (q (w 0x14b41ab83850e52 0x1d4423788b30dba 0x1ca41b189be922b 0x30f24dccb0f0cb6) (w 0x26e4320c641096a 0x1bd43428b570b3e 0x2b40598191122a 0x1d4423788b30a5a)) (q (w 0xf442568b60922b 0x22c44598c53171a 0x26e42ba8df49373 0x1d445f0846f122a) (w 0x1c0c53983f2922b 0xc242fb87029373 0x2e1453d83e3111a 0x262406a8edb0f42))) (q (q (w 0x19c1ab82d1131e 0xd5e36e852d015a 0x19042fbc65b137d 0x2d5c1ec859f0516) (w 0x2c3c37a86851af2 0x14b405983e106ae 0x2f843a8846f1166 0x21421abc0ad0322)) (q (w 0x1c9c2b289690c36 0x34c52e46418cb6 0x41457282990f43 0x298c57883f31db6) (w 0x223c44287ff0efa 0x183c4a387030c26 0x2c444ba86490cce 0x190462985751e0a)))))) (q (q (q (q (q (w 0x2b4059819100ce 0x11bc45986dd0a5a 0x314a320c96b0ea2 0xf642cf828b0bee) (w 0x1bd43428d790e82 0x25c43208977161e 0xf84459891506ae 0xd5e3a88be108de)) (q (w 0x298c1c28db11d79 0x3b6c16887a31322 0x25e450880d5064e 0xf4c5f0846f06ae) (w 0x2cc03387510a5a 0xfca193c759015a 0x372c09b43578532 0x168c2b1843d07a7))) (q (q (w 0xd6a320c4c51762 0x9b63f5809304da 0x223a320c5750c81 0x644033888304da) (w 0x9b626b86c90d5e 0x1e8e37c899716bd 0x2cfc1e783d70c81 0x1b5c1898e4c8c83)) (q (w 0x1904790800b001a 0x1be42d18b3f19aa 0x16ec39343139166 0x167c236865b16c2) (w 0x15d423646419166 0x6ec3208cd50266 0x1be41f087a300d2 0x3c82099c3131166)))) (q (q (q (w 0x3c5a320c6f905b6 0x2d8432085750b3e 0x133407a8133095a 0x1d4423783131166) (w 0x4ce056813f064e 0xfcc14c839912c1 0x19c44787ff0126 0x277a049c9f70322)) (q (w 0x1c9c2b28093172a 0x288c347863f0e52 0x13d429682ff015a 0xf5437c85a30e82) (w 0x24e3a8846f167e 0x250c100833d044d 0x267404089df1a42 0x12a450f85c912c2))) (q (q (w 0x19c5e9857f07ca 0x264446d89970b46 0x1d442378b3f079e 0x4dc1738c388627) (w 0x318c2ba84c50ac6 0xf3c049868b0626 0x168c59f874107ae 0x1be40568191027e)) (q (w 0x1e82049c75108de 0x3b6c0828ae51b06 0x1df45318af107e6 0x223c4428a810ffe) (w 0x1c0c32486131106 0x28b458889610b9e 0x2f4c2bf83e5143e 0x2b4059819100ce))))) (q (q (q (q (w 0x1b9c4fb86dd0a5a 0x1ffc1ab43139446 0x15bc44780751982 0x214438189970ad2) (w 0x18fc4b08a2b0e86 0x327c28c80d30c6a 0x162c2cf8c5118c6 0x1be4059819100ce)) (q (w 0x1d4423786dd0a5a 0xd5e37384b511b6 0x1d143a083d518b1 0x1d4423786f906ae) (w 0x21442f68a2c86af 0xc4c1ab87270aca 0x1d4423780ad0166 0x26e2189c0931422))) (q (q (w 0xd5e4a18911053e 0x8ba320c2db02f9 0x277a3d0c99d0102 0xd5c32080cb174e) (w 0x2f4c1f28a1f12c2 0x14b4056819100ce 0x24c50886e70dba 0xf9619381330626)) (q (w 0x24466d5879318c5 0x32c4b0864106ad 0x167c6288c9f1936 0x96a1abc6e70b16) (w 0x109410b88050476 0x2e6c724870301a6 0x2b942398edb020a 0x1f445318197153e)))) (q (q (q (w 0xa7c1f987fb0ffa 0x132407786411286 0x19bc2ed82db0db2 0x64403380f512c2) (w 0x14b437c80ad0166 0x27dc46c89c90dba 0xf5c50886e7096a 0x265c03a83cf1322)) (q (w 0x318c2a3864911b6 0xd5c3a0863f0732 0x644033872b1622 0x2b436e852d0166) (w 0x284425a875108de 0xc4c1f289110126 0x85e09983270df2 0x1d04218858b1a75))) (q (q (w 0x15d4631868b139e 0xc4c1f282170aca 0x4cc0498a110dce 0x1d4429686dd08de) (w 0xc9c37c80ad0166 0xe141ec40938eb2 0x85e2a28ae28267 0x155411dcbbf0b11)) (q (w 0x3b6a193c6f70627 0x282c06a8ebd14ee 0x1c9c2b2832706af 0x11bc09f80b3099a) (w 0x34452e43278ea2 0x2bc476d81051b1e 0x223c442877d14c6 0x184c14c860f0e06))))))) (q (q (q (q (q (q (w 0x199c330895b142a 0x1b7405981910c92 0x2fd42c443e593d6 0x8ea320c73f0aa2) (w 0x4ca11dc4cd098a 0x1a2411d82170306 0xf8407a86f70e82 0x4fc320875108de)) (q (w 0xc9c2b28357099a 0x25cc1f287290e4e 0x1d6c5978af9142e 0x64403383f3052a) (w 0x24c237852d0166 0x2e72099c751015a 0x345c33085ef0aca 0x183c50a8a19042f))) (q (q (w 0x1d6c57c8a170e06 0x1fec3fe8a63153e 0x14b405987510266 0x8ee05680930dba) (w 0x2762189c4cd0625 0x3af41364327972a 0x262c193888514c6 0x1c9c2b28313079e)) (q (w 0x11bc36e813f0166 0x1be417f8751015a 0x522136c9eb052a 0x363c1278a5d02d2) (w 0x2bc476d810516aa 0x22143be87af14c6 0xa643078703111e 0x19844ad8a150c26)))) (q (q (q (w 0x1b9413686490cce 0xfcc3ad89eb142e 0x1b74059819100ce 0x85c50a4149815a) (w 0x285c37287030c1e 0x1ff43ad8a63153e 0x2cc3a881490ff6 0x282a0a4c0ad0dba)) (q (w 0x19942ec8e271e36 0x1d042c586411622 0x2c3c37a86850dd2 0x4fc266813312e6) (w 0x2cbc3a8846f0166 0xfcc14a80930a5a 0x19c05681910eb6 0x1b9c67d8c508267))) (q (q (w 0x282c0ee81d5096a 0x256c71387230532 0x19942ec84170c4e 0x33745888a150cce) (w 0x1d42c5864113b2 0x2c3c34289970e82 0x233c09986f90292 0xa543ad89bd13d6)) (q (w 0x4fc03384cd07e6 0x1d4423780b30322 0x2b4049852d165e 0x1a9470e85d88267) (w 0x38ec71389cb13e2 0x1ba406a87031416 0x8ec4b986851af2 0x2cbc3a8846f0dba))))) (q (q (q (q (w 0x3b6c3ad88cf153e 0x2b409987fd032e 0x24f20b4c0930a5a 0x52416d817d048a) (w 0x65c76d80cb02d2 0x2cbc09987fd0eb6 0x1d6405680930a5a 0x2a6c3814093866a)) (q (w 0x4ce2ad85b0815b 0x22145318af107d1 0x52636e86270e06 0x11bc296876913c2) (w 0x1d645138a3f1442 0x286c6c089250166 0x5a604987510eb6 0x27840a48e03172d))) (q (q (w 0x1caa10bc33d08de 0x8ee45987290c86 0x2494059821702d1 0x289c51f8d811442) (w 0x3d43ad87591436 0x5a63a880930a5a 0x1ff40cb8b9b13c1 0x6444b1829f07e6)) (q (w 0x360411d89250732 0x1d6c3ac8a1b144e 0x11bc0338169128a 0x19e19a87510126) (w 0x327c618865b12c1 0x1c0c42d84968127 0x1d6c3ac8e5e82d3 0x11bc03383711c42)))) (q (q (q (w 0x3bfc49141978ea2 0x1d641b8809306f2 0xdc439587290aea 0x65c3a8846f00ce) (w 0x24741bc895a842f 0x2cba11dc0670eb6 0xdc411d824595da 0x65c3a8846f00ce)) (q (w 0x197c6094217842e 0x1cac39483750aea 0x2a5c1b88ed31da2 0x11bc1b88aed165e) (w 0x85c0cb8a970ea2 0x2f441f406780ce 0x13fc2a58598832f 0x1c34656421789fa))) (q (q (w 0xc3c36386008477 0x20ec41b87e70f62 0xb7436c424f8de2 0x2d843408e3884db) (w 0xc9e37c8a868627 0x125a1abc2011aad 0x13f21f2c2d10742 0x19ea1f4c405080e)) (q (w 0x349a2a5c4951c2a 0x2b43ba46018dee 0x190628e86e50db6 0xc620b2c165160d) (w 0x17f2321c2db0676 0x1fee37384330c36 0x24460da8e3f1ca5 0x252a48ac7170ac5)))))) (q (q (q (q (q (w 0x3a444d249b98eb2 0xcd419988e2939f 0x24b419b88ea93fb 0x5dc07749fd93fa) (w 0x217c307884881df 0xa9e14f82a69093 0x13c46ca8e290db1 0xb6c1cd8a589457)) (q (w 0x29261d08cce945b 0x29764b983291345 0x26944a581d91259 0x48e6c2812294e7) (w 0x291253bc6f50c11 0x1892522c59f0aea 0x36462346258546 0x13aa543c4fb09f2))) (q (q (w 0x35c21b4a9b8afa 0x145c25a8c9d09f2 0x2b7628e87029547 0x19ba572c7130e55) (w 0x186257cc45f08d6 0x2c1e397872b0e22 0x2fca34bc69716ed 0x14cc3814b198a6a)) (q (w 0xd8c1458246963f 0x2d4639285ec967f 0x2bc426b86c508c5 0x15dc720446394c6) (w 0xd6c0f18e6496af 0xb443f887e70616 0x4d637c81348fe3 0x1caa5afc4c11c6d)))) (q (q (q (w 0xb7c6d74b6596ae 0x2dc637d84bf0db2 0x2dde157829d1569 0x9b6260871d04d9) (w 0x13fa38ec5231331 0x20cc1f18d4b1c12 0x9f46ae4b8d81aa 0x7b45e48c0f061e)) (q (w 0x243432d8eae9737 0x2e0e30f8b82973b 0x1bae1688c810dd5 0x1792281c5030875) (w 0x11de32b826108ee 0x13b45d0c6cf1e41 0x103c2754ba79a92 0x11b4006800b0816))) (q (q (w 0x2efe51e89aa9763 0x269429083370c25 0x268449688eb134e 0x2f4e613894a978f) (w 0x41e08380971a15 0x2a0e3ba8a831bcd 0xeea5eec1b30801 0x6ce20083f90366)) (q (w 0x29520c0c55d0301 0x36525f9c1d103ae 0x10cc5c64bf58dea 0x2e3619786e50c36) (w 0x10da5fcc2df14b1 0x10de27d84f9019e 0x1b54060834919e1 0x31463a68a249863))))) (q (q (q (q (w 0x14d4286818718e9 0x277468286cd1702 0x12fc3be874b087a 0x2ab406288ff0152) (w 0x2b445cb8b189703 0x223c36d85db13ba 0x23fc25f85db1702 0x288a568caad018a)) (q (w 0x1b6465686f718a2 0xb7c5688a1d1dd2 0x2b4625f88d71b5e 0x2fe45c0c2e110bd) (w 0x269c0338a0514b2 0xb7c42f4c518736 0x23fc06082fb05c2 0x25b242fc39b18a2))) (q (q (w 0xd1406e82e7034e 0x7e4528896c98a3 0xc6a528c34505ca 0xb6c00480dd189a) (w 0x1d6c4d34c4d867e 0x192420885e498eb 0x330619e8dcc992f 0x330e4d387511449)) (q (w 0x2a4e38686f91525 0x1994667c7591445 0x2a4e5498bee99e3 0x33c4549865b199d) (w 0xb6c2be870d0e4e 0x330c63a8a17134e 0x2f5e05d8bd69527 0x6d45228b6117dd)))) (q (q (q (w 0x288c45987a3095a 0x285c46b870d0eb2 0x19c47f8cc318ea 0x1e8e4d38a93140a) (w 0x277246bc33b19cd 0xf0c53f4a458a3a 0x28f21e1c40107f6 0x31cc3d14a938afa)) (q (w 0x3b7c5ba8d108f47 0x2a9c3898db506d2 0x1b6c58c4b7585b6 0x333e37b87429987) (w 0x1dfa673c7571445 0x105c4ee4cf185ba 0x18c0418df299f7 0x342e31389dc9a0b))) (q (q (w 0x1c44387885517dd 0x2212688ca3d0b92 0x14b4059870308c6 0x349e3a780c288c7) (w 0x355e388870f17dd 0x1ca42ba865f17dd 0x35767698d57147a 0x1ca42ba865b17dd)) (q (w 0x2aec5c082f49ac7 0x1cbc2bf8d569703 0x2e026b2c6610e52 0x62407f4b818722) (w 0x59c51a418981a2 0x20cc53d80ff1176 0x344447877d1106 0x22ee54c850882cf)))))))) (q (q (q (q (q (q (q (w 0xdb46238847042d 0x15f44138d56842f 0x2e9251ac3911526 0x2e24651879119be) (w 0x1df45318af11902 0x220c447888514f6 0x1c8c4c78703083a 0x281476b852d0166)) (q (w 0x1b6c31481d9146a 0xc8c4f98d65143a 0xd1c4a0834911fe 0x1e8c4bb8b810dd2) (w 0x1e461c88d5d12be 0x15d46ab8ddd17dd 0x19a46ab4a358afe 0xe4451a8a3d0e5e))) (q (q (w 0x28142b28462988f 0x1d340618a93147a 0x1e44511862f0ca6 0x1ba41a488ff0646) (w 0x76436d87a312ee 0x35744af8c47143a 0x2e041a389410722 0x57c05e818088c7)) (q (w 0x1cbc6ab848b02c2 0x31742c08d11147a 0xe4423189210362 0x2f46938a16817b) (w 0x5863308ce682bf 0x60636d8629163d 0x6040b0c1611439 0x2f46738a1688c7)))) (q (q (q (w 0x1e4677a8bee8917 0x15dc36285271409 0x196c4af8bef18b6 0x1b6c314848b0cce) (w 0x389451e892102c2 0x22145788a630c92 0xe440af872908c6 0x25dc37480bd142e)) (q (w 0x23fc1a389410f46 0x5865c083230692 0x15e45f7865b19cd 0x28f43948e2502c2) (w 0x2f450b839102be 0x57e1518b8a817b 0x31d20b0c0bd10bd 0x29143814463817a))) (q (q (w 0xbec1cc895e8917 0x221457885e503b2 0x2c2c4a086290916 0x13b427986d70822) (w 0x269c19486e90a7a 0x15f43d18977017a 0x122e5568a0f0db6 0x220c42fcb1913b9)) (q (w 0x122c47f877914f6 0xe841688aad141e 0x1e8c4bb83290dd2 0x122e36d80bd134e) (w 0x269c19486e910bd 0x1b6c3d18977017a 0x283c29b8ad090bf 0x217c4418a7b092e))))) (q (q (q (q (w 0xb4424580c511fe 0x25dc2be83290742 0x122e05e89a70f46 0x1d443ac8d171445) (w 0x15f42458a1d10bf 0x269a245c0bd134e 0x28d242fc0bd10be 0x118c50b885f16a2)) (q (w 0x2f43ac89a690bf 0x22cc6b18ea69283 0x298c67d84d292bf 0x342c3814a45910a) (w 0x291636e8565148a 0x134c66c856f14a9 0x1c8420b80b70386 0xc2c06b89dd0292))) (q (q (w 0x29ec5318af1061a 0x342c3818883110a 0x2c4432d8bef0a8e 0x283c28b84b5148a) (w 0x250451189831166 0x28942378d811242 0x1b7442f8a1d0ea2 0x118c50b848b140a)) (q (w 0xb444f989c511aa 0x263c19486e90742 0x2f44d387a312ee 0x291425a8a0e88c7) (w 0x28942378b111306 0x269c19486e90ea2 0x122e3d18977017a 0x14f406288ad1aad)))) (q (q (q (w 0x145c245485f949a 0x28942378983141e 0x2f44d387a30ea2 0x122e47f885f140a) (w 0x192424585ed1439 0x3b2c6ab448b88c6 0x15f45268b110e1e 0x269c2458067140a)) (q (w 0x118e2318649017a 0x118e23189411445 0x118c245c75b142d 0x2b92231c0bd134e) (w 0x15d43c847a3870a 0x2b947128729146a 0x1c4c1c2816112be 0x269c3a88a2508c6))) (q (q (w 0x2f44d3848b017a 0x12fc29c84ec817b 0x1bdc4c285aa82c3 0x122e2bb809288c7) (w 0xfec20082c90775 0x1e461c98df68b57 0x2d0a42fc0830239 0x29e43a348ad8df2)) (q (w 0xba455e836a91ab 0xbac55e42e98012 0xba45b7836906ce 0xba638c87430e8a) (w 0x250c508871b12f1 0x1d4443342eb9202 0x237c003800506cf 0xcec01380291a32)))))) (q (q (q (q (q (w 0x18403588b5165a 0xd9a1b4c8b100d2 0x1c00283690772 0x1ac45a8d1911be) (w 0x9c014806900c2 0xcec6de43699162 0x22e41b5c8b11b66 0x24540aa8b328e37)) (q (w 0x292c2cf8dab0982 0x22cc32d842d08da 0x236c588872b1a2e 0x1d443ac883f0186) (w 0x142be836b10ce 0x5561b48351000e 0x55443b875b0e35 0x22820aac007000a))) (q (q (w 0xdac43380671a02 0x9c002815510fa 0x5564588029000e 0x22a21b4c58308d9) (w 0x31cc458436b9596 0x55437c88df06ce 0x55600380051162 0x30221b3c6f70f59)) (q (w 0x1b5c1d3471b8072 0x1bdc53485110e82 0x9c002883f08de 0x9e465802b000e) (w 0x87a454c0c5136d 0x9a458cd8d00f2 0x1c002883f0b46 0x199423640279196)))) (q (q (q (w 0x232e1cd8ab0916b 0x219c0338751159e 0x140d581b11df6 0x1ac0348061000e) (w 0x11b43888c6c80c3 0x388c46d8e190cca 0x11b247fc39b0e5e 0x235470c86650b3e)) (q (w 0x1d443ac883f11b6 0x1cbc47f886707b2 0x1ac0348007000a 0xe6c030815505fe) (w 0x2e346b840618716 0x1821c5c52d065e 0x1a1470040618b02 0x161c23648499092))) (q (q (w 0x196c55748d58af2 0x1d5c46d8c6d11aa 0x1d3c41f83950186 0x18443b875b1172) (w 0x28f2030c007000a 0x1b3c2b148d58e1a 0x4dc1ec859f1b56 0x3a9c459838508da)) (q (w 0x2354433875b119e 0x1ac0348007000a 0x1c34030815505fe 0x22ce51e88b880d3) (w 0x1c3403488db0eb2 0x1c4445a872e80d3 0x236c45c8a3d0722 0x1a446f874d0ea2))))) (q (q (q (q (w 0xda62bb836880d3 0x21dc3a78b63107d 0x1a4243857f116b 0x22d246fc007000a) (w 0x1c00280690aea 0x2cc4db88a0916b 0x18442688510152 0x2122030c005000e)) (q (w 0xdaa424c007000a 0x21240308323065a 0x29a445a87250cc2 0x154443b874f107e) (w 0x9446f846d0aea 0x21f42b281550052 0x1c002806906d2 0x15d42bf846c804b))) (q (q (w 0x22e401288da80c3 0x18443b875b0eae 0x96003800500d2 0x236c41f865b16c5) (w 0x1d6c3ab874f1172 0x1860128007000a 0x1c3c034c65b14a5 0x22fa1b5c02506d3)) (q (w 0x197428b88d30f52 0xe445b180270c92 0x15f443e81550dd2 0x377c05e8061119e) (w 0x1c002874d107e 0x236c012802b0052 0x91c323402786d6 0x196c5218729070a)))) (q (q (q (w 0x1d6441f88db0d02 0x1ac01388670ea2 0x943878005000e 0x236c32d8726800b) (w 0x14012870f0eb2 0x9438780051166 0x1e0628122800b 0x1e6a012c0c509e5)) (q (w 0x17d4380402785a2 0xae2fa843c8053 0x2f2030c5f5087d 0x180c05e406b8d0a) (w 0x55630480bc8247 0x2f21b5c6050179 0x182c05e443d8c0e 0x83e2fa820e887f))) (q (q (w 0x832236c5f50d1d 0x1bf405e420d8bea 0x181637d80bc8c07 0x2f2303c6f50179) (w 0x19fc05e42018402 0x182e34580bc8c13 0x2f233fc68d0179 0x81405e46858d0e)) (q (w 0x7ee0fd80bc840b 0x2f20ffc1ff0179 0x2ed405e4207840e 0x1a2e5d180bc8d0f) (w 0x29aa346cbc30179 0x26fc05e468f8bea 0x1bee4fa80bc8deb 0x2f237ecd790179))))))) (q (q (q (q (q (q (w 0x35f405e4701961e 0x21262fa8d408f37 0x365a143c5f5050d 0x36a405e48a18bea) (w 0x18362fa860c9167 0x2f2085c10b0179 0x17d440d48b5980a 0x22e671580bc9037)) (q (w 0x2f245fcddf0179 0x1e4c05e48cf979a 0x234e2fa8b968f27 0x312246dca3b0179) (w 0x17d46ce48df8bea 0x1ab635680bc91ff 0x2f218fc31f0179 0x369c05e49219bca))) (q (q (w 0x224644880bc9283 0x2f2038c0710179 0x2d2c05e487990f2 0x5f60be80bc92bf) (w 0x2f24bbcdd50179 0x361c05e40db81b6 0xd5e1ab80bc9307 0x31622fbc5f70179)) (q (w 0x2f0405e498f8bea 0x26de2fa89ce934f 0x2f1a4dfca770179 0x2fd405e49c58bea) (w 0x2f65b880bc939f 0x3132146c5f50519 0x17d45ba49dd8bea 0x1a241e387468beb)))) (q (q (q (w 0x26c454d887c93e7 0x102c20785130a5a 0x1ce24d8c00510ea 0x219428886710b16) (w 0x1de40f180cb087e 0x225c52b8b0916f6 0xb44207840d14f6 0x225e00287070762)) (q (w 0x27d61c883470801 0x28161f280d5156d 0x1be437b886910ca 0xbc43954a0f866a) (w 0x21340c88a0f1cf2 0x225428980a91942 0x219c033887d1b5e 0x11742338469147a))) (q (q (w 0x144bf870d081e 0x14f46ac8bb092ff 0x35643d14a0f8b66 0x117423384691826) (w 0x21d4033887d0b66 0x1d6c6ac4a17800a 0x14234806710fa 0x288e3ad8876943b)) (q (w 0x28744bf4a17942e 0x3d441f8a1706a2 0x1be4460497f8ea2 0x21a600288691b66) (w 0x25fc43a8a0f1445 0x14233845d08d2 0x1c343748868941f 0x28763a88ab0942f))))) (q (q (q (q (w 0x16145988ca90e5d 0x7ec21e4a23872a 0x28d621a8c8e944b 0x28ee36e852d0e05) (w 0x290e19681d90e41 0x26a2522c51d1725 0x318a526c99106fa 0x300451e848717c6)) (q (w 0x26a41df871905ba 0x1ce002807294d3 0x21021ddc0050775 0x145614841800a) (w 0xae600282b894d7 0x261240cc0051031 0x141e84985800a 0x265e002899687a3))) (q (q (w 0x27924cec0051339 0x1428549e5800a 0x1176002845c8a17 0x11a2207c005081d) (w 0x142334469800a 0x102e002840a88cf 0x27a2159c0050565 0x1446049e9800a)) (q (w 0x299e0028a669183 0x1bea4f8c00513e1 0x1467e46fb800a 0x29e60028dae94ef) (w 0x29fa53ec00514f9 0x147224a7f800a 0x2a6e0028b5c9527 0x38d246dc00511b5)))) (q (q (q (w 0x1471f4aad800a 0xc7e002831e9563 0x225255bc0051ba5 0x143d04895800a) (w 0x6ce00281b28f43 0x244205ec0050179 0x142314911800a 0x16ae00285aa88c7)) (q (w 0x29a2002c0050785 0x318a1e1c991149a 0x318a526c5830aee 0x1b622abc4870aae) (w 0x2ee2534c4bf0c0a 0x13c09c4abd8692 0x3a027c0090486 0x21c039424395be))) (q (q (w 0x2b0e1fd828302ee 0x2b2e4198a8119ad 0x1222567c03715a5 0x10cc3778bc51b82) (w 0x586062816095a3 0xc5a569c07500e5 0x19745884b0f81c2 0x100416489e4965b)) (q (w 0xffa598c34307f6 0xf045584b4393ca 0x38ea1e0cb3107f2 0x265c1ec4b4b80d6) (w 0x38c40c283d1050a 0x2d463a187410d4a 0x2d425aece5d0e55 0x35625b8c60f0c0e)))))) (q (q (q (q (q (w 0x198411d8bed0626 0x33464343139436 0x7de52b8b0903ee 0x2dd638786090c8d) (w 0x21da5c0cb330e89 0xd1c68f4b979552 0x4fc5cb80c89747 0x20845d18e97197a)) (q (w 0xd1c6e88391068e 0x1a341ec4b978722 0xbe2346c7010dfa 0x19c5008ef104ce) (w 0x99e5cb89a311f6 0x282c4d78a3907c9 0x2ed637488fb066a 0x18025dcc6f70db1))) (q (q (w 0x1a32300c70d05be 0x262c4b98bb50c1e 0xc4c50a86db0e1a 0x23ec0338a010e62) (w 0x1be469243139346 0x19c50086010626 0x28645cb89a311f6 0x99e1338abb070a)) (q (w 0x3952189ca3f1429 0x99e5cb89a304ce 0x1762300c39b1439 0x3a9c3948e250aee) (w 0xbb43a8868d9436 0x268c0338a010daa 0x2ee450d4a1d972e 0x28740338a01097e)))) (q (q (q (w 0x99c5cb89a311f6 0x28765cb89a30ea2 0x268c50e870d1ca9 0x162c0b94a1d972e) (w 0x181c10b87410256 0x183c313881300d6 0x2ed43f282a50532 0x247462a83e5110e)) (q (w 0xe6c4c5816d12b6 0x1c3434683850732 0x27ac36d87511436 0x268c0338a01119a) (w 0x26bc3748a19172e 0x25cc50e8a0b01aa 0xc4c47d8267067a 0x1d644d141739432))) (q (q (w 0x3a6a0b9c173172e 0x85e0b9834b1d32 0x28544ec8beb0291 0x1ba43ac8a19147e) (w 0x11bc054897314ba 0x28045cb89a30ea2 0xd2c10b82f9018a 0x2bec4b6426782e6)) (q (w 0x1d4450d826703f2 0x268c74c821710ee 0x5ce0b9834b172e 0x6fc08f82f30249) (w 0x15442c441bf8736 0x3a9c3468b5d1c4a 0xd7210bc70d0e62 0x2ad4133c70b025e))))) (q (q (q (q (w 0x337c1f9818b032a 0x2bc43fc829988ee 0x1f7c53d87d10fda 0xc4e1b981d9053e) (w 0x1ffc3ea8af10531 0x220c44788850fd6 0x28761b981d9053e 0x1f4457887fd0531)) (q (w 0x1f043e187c50fd6 0x144c0df802d0446 0xc340658a1d0e06 0x85c1cd891d0626) (w 0x1d04135828b0bee 0x1ac37e8a5b07b2 0x394c38686070e02 0xf8446689bd13d6))) (q (q (w 0x1ba417f86290db6 0xe841ee837306a2 0xa7c19982d103b2 0x5cc49e87591432) (w 0xe8469089d8837f 0x23ec0b9893d0666 0x180462a4217837e 0x19c500821704d7)) (q (w 0x28020dfc1bf11f6 0x23ec1a78067176e 0x1924394421787c2 0xbfc3b982168533) (w 0x6fc4c5838502e6 0xc4e0358740842f 0x36dc2c4866f0aa2 0x1a4c04c43dd8c0e)))) (q (q (q (w 0x38941ee868d0aee 0xe143898ae50e52 0xccc14c8af70e62 0x1b6c2ed829f049a) (w 0x1c4c0b9893d03b2 0x85c0df898b070a 0x19c50041bf9caa 0x85e22d8a2d11f6)) (q (w 0x1ff43e28ebb13b1 0xf760b9893d03b2 0x184c2ec85a9135d 0x356458886490cca) (w 0x1c043a187450d02 0x2cbc1ee83f3073e 0x19c62a8a010eb2 0x24f414f833301ea))) (q (q (w 0xde437c870d02e6 0x25cc72a8217123a 0x14e473143dd837e 0xf7452088fa8bef) (w 0x3402300c1bf12e6 0x220c0f188330f96 0x1b9c28b87031b1a 0x8743158d8c8ee7)) (q (w 0xc7428981e313b2 0x18a436d80e51cc6 0x1d473b87848c57 0x173c12081eb07e6) (w 0x1d04035839f132e 0x1be431483330e8a 0x1ffc3e48af10446 0x162c597888f110a))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc3818d8d0f0b 0x18ac5058a310dce 0xa7c19988cd13d6 0x24f40ec86290db6) (w 0x1be438682db02e6 0x395410b891d06f2 0x25cc1ee88fb067e 0x18ae3008a01037e)) (q (w 0x28c43b987850e05 0x78c68080e51416 0xa7c19988cd13d6 0x1be40ec86290db6) (w 0x1e1650088fb06f2 0xccc3c28beb1b19 0x76431486db053e 0x39450547859402))) (q (q (w 0x1e1437286e71282 0x180431580bb10ee 0x24741ee88fb067e 0x25cc72a870d042e) (w 0x6fe0b9893d037e 0x85e36e8ad50e05 0x39821eec70d1695 0x1c345dc4601837e)) (q (w 0x1e1637c89dc8c57 0xf41ad86bf0ff5 0x1d844e18781046a 0x1ddc3d88cb3002a) (w 0x6543ef87e30fda 0x22042678b7b0316 0x25cc0b682d103da 0x23344de861d0f0a)))) (q (q (q (w 0xdcc49e829f0666 0x1a2c04780f51316 0xb84261862b1416 0x62e300870d02e6) (w 0x18aa1eec3dd165d 0x2912267c4bf1d36 0x220c4ec87fb0d62 0x2dec3f18a7b0f62)) (q (w 0x25cc0b682d103da 0x282c74d82f9067e 0x62c1ee86e5099e 0x24f4199839b123a) (w 0x1804062898b02e6 0x1a320b6c1bf142a 0x1cc40b6818b8eb2 0x22020b6c6010e1a))) (q (q (w 0x24f44b983dd04d6 0x18040df8a1502e6 0x5b60b688fb1316 0x198411d8abf0db1) (w 0x1be416d870d1432 0x6fc50a816d0eb2 0xe140c5416d8c02 0x1804398870d02da)) (q (w 0x1c34122416d9caa 0x256c1cc83e11ca6 0x3564583416d82da 0x5b44d183910f22) (w 0x33e44b9418b9de2 0x1b6c6d28aff0d16 0x176432e863f142a 0x38946ac857709c2))))) (q (q (q (q (w 0x62c4ad872b0e52 0x3bc447d82df066e 0xe440b9893d018a 0xbea0c5c16d1346) (w 0x268c1c8818b1d3a 0x209c50c418b82da 0x6fc3868da2837f 0x1c3c3888bfb1ab2)) (q (w 0x62c0b689a30722 0x91663889728317 0x28040b68c3f1345 0x21da135c74d0316) (w 0xe441a48adf1576 0x3a21eec16d1346 0x268c1c88a1b08de 0x3a60c58a0102da))) (q (q (w 0x21dc560815d0191 0x62c0b689a30722 0x5764ad83dd04d6 0x31dc5388b771b19) (w 0x2bc46518189033a 0x223c442877d14c6 0x108436e86e91476 0xcdc0598723083a)) (q (w 0x9dc3ca44cf8c5e 0x1ed44e1867514aa 0x1d9c26d81d30bba 0x23344de89eb099e) (w 0x2bc44418a7b1116 0x223c3be81891946 0x1b1436486af033a 0x28ec4428a6309ae)))) (q (q (q (w 0x1b7419b862f0dd2 0x9dc64a8a1484ef 0x221453184d50822 0x247405486e91476) (w 0x31c41cb82fb12e6 0x256c0ae808f05c2 0x18bc0b689a30722 0x28045f3826b0aca)) (q (w 0xf7447d83370316 0x96a047c173127a 0xdec11f8b37009a 0x7a401a8c0d0dd6) (w 0x32cc3748d8d0446 0x3692026c3371716 0x76450a865d16c6 0x1e2c3e687f3009a))) (q (q (w 0x32cc5c58c2d14de 0x29ec3ea87c914c6 0x28ec441888f110a 0x23344de89eb0dd2) (w 0x18bc36e816d1346 0x62c5008be70aca 0xa8c1ee88fb066e 0x4fc0b9893d011e)) (q (w 0x161c2bc8bfb0c6a 0x2adc6d1404d84d6 0xe4402689730676 0x3a2026c16d1346) (w 0x351c3b2839f0766 0x32cc5c58c2d09ae 0x1df43e48a631946 0x220c447888514f6)))))) (q (q (q (q (q (w 0x21443748a0b1476 0x247463980b312e6 0xcdc04782a3009a 0x15941ee88fb17ce) (w 0x26f44f5862f04d6 0x268c0b9893d119a 0x62c50086dd02da 0x1cbc38885d8809b)) (q (w 0x1341c881bf0e56 0x179a047c16d1346 0x2bc420b81d919d6 0x2fac381888514c6) (w 0xcb437486dd13b2 0x268c3d38a151396 0x28640c58a0102da 0x24f40478565009a))) (q (q (w 0x1c4475b40e982e6 0xe4433382c10e52 0x5ce0d082b882bb 0x3a412241bf8782) (w 0x62c1c8815d12b6 0x5b44d1804d1432 0x176469e40e9811e 0x3a42c3857917f6)) (q (w 0x268c1c8804d011e 0x18c4311404d82da 0x3a60c283fa811f 0x10a20aec1d91849) (w 0x3a020b6cc39139e 0x384608418b8656 0x8fe21d835683d3 0x73a122c37d0365)))) (q (q (q (w 0xd43b6426b840a 0x33c213bccb50442 0x180c6f0435786fa 0xdf617389f886f7) (w 0x2bd21cbc0dd1671 0xece55881fd1722 0xac21e0c6070e89 0xac603e87d908f2)) (q (w 0x3894395865f18f1 0x124424a85f887bb 0x133e28e846488f3 0x291226dc5351725) (w 0x278a270c4cf1796 0x1b1423c458780ce 0x20cc54084f90bb3 0x173c30884788bbb))) (q (q (w 0x184420b8d508c03 0x1254248848f0b9e 0x35412784fe8c47 0x93e24984950922) (w 0xe42268e6d0e05 0x23ca315c6330a6a 0x2c3fb45878b0e 0x18c6332862f801a)) (q (w 0x1320d8c1b10099 0x14f4026457d8afa 0x16e62dc804c8a7b 0x1322c0c5810099) (w 0x6ac02641af835e 0x15fe2bf804c8357 0x1322bdc57b0099 0x168c02644a7894e))))) (q (q (q (q (w 0x167e2cf804c8b47 0x1322d0c5a10099 0x169402645a78b4e 0x16ee2dd804c8b4b) (w 0x1322dec5bd0099 0x12a402644ad895a 0x170e2e1804c8953 0x1322dfc5bf0099)) (q (w 0x14dc026453b8a76 0x6de0db804c8a6f 0x1322e0c5c10099 0x15d402645738ae6) (w 0x16762ce804c8aeb 0x1320d2c1a50099 0x67c02641a38346 0x6e60dc804c833f))) (q (q (w 0x1320dac1b50099 0x171402645cd8b9a 0x171e2e3804c8b8b 0x1322e4c5c90099) (w 0x16cc2d6404d8b96 0x16be2d985ae8b5b 0x150a257c5b3095d 0x16cc2c445438b66)) (q (w 0x6f62d981bc8b13 0x14fa2a2c5b30a89 0x15f4595453f8b66 0x172e03289108b67) (w 0x1902002c3410009 0x1bbc52246418c22 0x119637784648ceb 0x6fa298c531159d)))) (q (q (q (w 0xd341d941bf8686 0xc961928c1a8687 0x1c6a1d9c0210f71 0x1bbc270461f8c3e) (w 0x8f614d823c89c3 0x2e3214dc3311a41 0x1bcc54343318a3e 0x66637781988d1b)) (q (w 0x225a357c6f11df1 0x1bcc55146eb8dda 0x1c6e3788b9a8ddb 0x149447988a913c5) (w 0x1caa3b0c3910a66 0x215431747858afa 0x17342e3855b0e1e 0x1d022adc391147a))) (q (q (w 0x15d4317478b8b46 0x1ed63958e250f2b 0x1c44317857f104d 0x1f0e2d18bf68f73) (w 0x28fc3e5c74d13ed 0x114422a805b1972 0x1f3622b805900ba 0x278c0db857d0ab5)) (q (w 0x144c29a852911e6 0x25ac19689348fa3 0xc8c20089e9058a 0xfe44f2896a8fb3) (w 0x6e447982b9065e 0xc8c3ec81b7034a 0x1cbc38886308fb3 0x278c2be8e190e56))))))) (q (q (q (q (q (q (w 0x22343eb8449082e 0xe443e887d90e06 0x1d343a7899b13ee 0x1b8c36d86270ea2) (w 0x2744248848f0f9a 0x18bc32d89f68c63 0x1f362be85770eae 0x19744fb87570f69)) (q (w 0x1ca439587cd19ba 0x18c44fd870d1c4a 0x20443628d5e8fa3 0x189c20b844918be) (w 0x14a436e87d113de 0x19242b287cd13c6 0x123c71287290e56 0x27ec38689d10922))) (q (q (w 0x1d5c4fb47d18c62 0xe443ac899a8fe7 0x22e44fb47f78fa2 0x21de31889fb0fee) (w 0x292c27785ad0a79 0x23363ad85a2912f 0x1f441c8899b10ee 0x1c34303806b0e82)) (q (w 0x18c44fd87f713ee 0x2a042ec84648c63 0x176637784931066 0x12cc4f180c5112d) (w 0x124c24884651aaa 0x1f4631889e70dde 0x1643008a3f1971 0x1154228805d00b6)))) (q (q (q (w 0x21de31886ef08ae 0x1acc47980fb0ce9 0x124c23284ff0fa2 0x104422688830dde) (w 0x12442ec880f0892 0x18c430d89e70a3a 0x19743da40fb891e 0x266c247c39116c6)) (q (w 0x21dc65c89f70eb2 0x3ec41b87b10c02 0x114402e805b00b2 0x279c377845708aa) (w 0x3ee2d3870d0c62 0x1772247c70d091d 0x176637784930922 0x16c207dc0fb13a1))) (q (q (w 0x17762ba85bd01d2 0x1cac099817b01d1 0x7b412740e98bba 0x23cc49a896b0a42) (w 0xc8c1a483470676 0x279c377839101d2 0x266a074c0fb0c62 0x3ec4fd80e90ea2)) (q (w 0x2c443308cb881d3 0x19d44fd89f70db6 0x176444187510eb2 0x2744479861b066a) (w 0x16c02c85130a7a 0x115c22a845100ba 0x1d0207dc57d0c62 0x198434e874b0d9e))))) (q (q (q (q (w 0x30c4fb8b110267 0x17143a8875913f6 0x4cc2e2424f8afa 0x3ec12741338afa) (w 0x27dc43b89d081f7 0x13e441b87b10eb2 0x3ec4f184b50a2e 0x18c437784930922)) (q (w 0x60c5ed8d3a81f7 0x278c03986dd0a2e 0x1342b2857d0116 0x1bbc24984910ab6) (w 0x6dc1fd8401050a 0x3ec4cd83490722 0x1f2c4fd424f8c62 0x32e4270848f0fb2))) (q (q (w 0x278c31186dd096a 0x93c289853d13a2 0x17402d80590926 0x1bbc22b845508a2) (w 0x3ec4cd86310722 0x1d3433289f6849f 0x1c3c38880c30c5e 0xe442be8a3d0e5e)) (q (w 0x173c2478cb88ab7 0x18543a6847913f6 0x114402e805b00b2 0x123e318845708aa) (w 0x176630787a71971 0x123c4fb87d91476 0x20dc41987b11106 0x14842ad89e31aaa)))) (q (q (q (w 0x266c1c8824f11e6 0x124c24880e901f6 0x114402e805b00b2 0x279c377845708aa) (w 0x1642ec40e98c62 0x1154228805d00b6 0x32e207dc63108ae 0x1d3c2e780c31e1e)) (q (w 0x1641c880fb08f2 0x1154228805d00b6 0x355441b87b108ae 0x279c37780e90a36) (w 0x3ee24884930c62 0x1fca127c75b01d1 0x3a4127899b01f6 0x3a9c71287cc81f7))) (q (q (w 0x1d3c4fd80c316c6 0x278c074824f8722 0x1d6c4cd40fb81f6 0x2a6a074c0e901f6) (w 0x364207dc99b0722 0x184c164896b0646 0x192423189ef150a 0x36b478786dd12a6)) (q (w 0x278c37b8aed16c6 0x1d3c12789fb0186 0xe443b0875713ee 0x3a431884951336) (w 0xfe2127c75b126a 0x29f4231820f0f42 0x1bdc07d8dad058a 0x1d5c4fd80c313ee)))))) (q (q (q (q (q (w 0xe4441083470e9e 0x18c4127875b1336 0x18fc56340fb81d2 0x30c5b185a30f6a) (w 0x3ec1c880e913f6 0xe443cf87b4849f 0x15fc397446381f6 0x118c38787b888f3)) (q (w 0x93a231c0fb0722 0x93e23189f70e9a 0x2c1c3878ee91d19 0x1e52231c72b0e5e) (w 0x161a247c0fb0afe 0x3ec074853b0a6e 0x345a248c24f1336 0x14a43118cb90ea2))) (q (q (w 0x17402d805913c6 0x266c22b845508a2 0x274431886e5049e 0x6ea02cc7f713ee) (w 0x12fc1de84ed018a 0xac284817700b2 0x18c42e385c50112 0x3ec248824f01d2)) (q (w 0x168c3a889fa80b3 0x266c07d80e900b2 0x168c66a4059849e 0x1d444fd805b8dee) (w 0x1fdc4fb8059091e 0x93c4cd80fb01d2 0x171c04485c480b3 0x129c2bd85c480bb)))) (q (q (q (w 0x3ee19b8b9881d3 0x5b2127c3370c55 0x169c3a3416d897e 0x41c17c43bd8792) (w 0x263c3a341118222 0xfec16282b514d6 0xd1c1c88b6307f2 0x2394033894a88a3)) (q (w 0x157c2b086d888ab 0x123e2ac850e88af 0x402248c74d1355 0x29ec06a81670e36) (w 0x223c3be88831502 0x6fc598410180b2 0xcdc6958a3a82cf 0x1d4444941bf8166))) (q (q (w 0x125620585f08927 0x1c44387800b001a 0x1b454a450f971e 0x157e1968e808ab7) (w 0x1586371832d1472 0x17222c3c32f10a1 0x14a438145d98b4a 0x173429d85b08bbb)) (q (w 0x12a603184a90b92 0x1eaa300c05916a5 0x16460c462380b2 0x18be02c8c368c57) (w 0x3032318c0590ed9 0x16402f471b80b2 0x1d8602c878e80bf 0x1dc21b6c05906d9))))) (q (q (q (q (w 0x16422c476d80b2 0x1dc602c881488b3 0x1d8a3b5c0590ed5 0x1645d2476380b2) (w 0x192e02c864a8f1f 0x2ad22efc0590bbd 0x164672479580b2 0x1ed602c8cfe8f57)) (q (w 0x15aa3dcc05914e1 0x1646e4456b80b2 0x1f3602c8e4e8f97 0x17423e8c0591c0d) (w 0x16411e45d180b2 0x1abe02c86ae847b 0x1dea3ecc0591e25 0x16452a477b80b2))) (q (q (w 0x1fde02c8bf28fe7 0xac213bc05904ed 0x374680405980b2 0xc4e30383128563) (w 0x205616d86030db1 0x15e42ba83eb1249 0x198432d8a211bd6 0xe4451e87291c4a)) (q (w 0x19c4d5846f066e 0x1e9c51343eb944e 0x234c38148779356 0x2ec46348978c3a) (w 0xb6c19f8b7d1cc6 0x15742d748c78ed2 0x284c29d88c68b5f 0x28bc50448c78dce)))) (q (q (q (w 0x7a603181e891a7 0x23ce19f80e5126d 0x124a47dc5751131 0x267a488c5750afe) (w 0x16cc395491d8ea2 0x1cfc4f886a8926b 0x168c3a249378b4e 0x6c41fe493d8dee)) (q (w 0xa5c150862292a7 0x187c5c18ba903ae 0x1324adc1ed0072 0x196c352496b895a) (w 0x25ce03988990d06 0x129c25685750572 0x142402685c701c6 0x12b44b9498b836e))) (q (q (w 0x15fc7414973894e 0xae44b985cd0d56 0x6dc4c585a50b3a 0x144c2978caf11ee) (w 0x3afc4ab498b93aa 0x255a4cdc6490cce 0xa54160821d03b2 0x303c338899b0d4a)) (q (w 0x221454087c915e2 0x262c6018883111e 0xac3d38a030db6 0x7b430e86e513aa) (w 0xe44365498b865a 0xac630182b09337 0x1c343958e2511f5 0x389432d88fa9347)))))))) (q (q (q (q (q (q (w 0x23ee50387290e56 0x32b24d7c6651d05 0x30c78f49bd8a1e 0x6940dc80729387) (w 0x273e3ac899e9397 0x1d143a083d508d9 0x27665aa881493a3 0x199c4eec757140d)) (q (w 0x1c441cc872b0aea 0x278e336865f1132 0x1c4444c874f0afd 0x1ca4061872f0e1e) (w 0x25ba4f1c39913c6 0xe6455749e7865a 0x27be2d1850693d7 0x24e24fbc9cf140d))) (q (q (w 0x268c3c98cf908a2 0x29fa4fcc9e312ae 0xd1c1fc83fb034a 0x18fc57f896e93f7) (w 0x30c5b189a313f2 0x27e636d874d1412 0xcdc1fd81b711ed 0x27ec49c89f90646)) (q (w 0x4b409787f293f3 0x1e54523884e9403 0x366435f870b18b6 0x12411b82351402) (w 0x1f4c130825b0096 0xddc16881d90fde 0x5c06c87d08fa7 0x214c111830d0bca)))) (q (q (q (w 0x27fc3e987c50fc2 0x18d431f87410b46 0x30c5b189a3126a 0xb443748cf90c0e) (w 0xf144c2896f00ea 0x23144da874d1412 0xe7c31086db0ca6 0x255c15181d913f2)) (q (w 0x1d3450447c593c6 0xcb44b783c50fa3 0x27744fb89f90f8a 0x123e2ca03140e) (w 0x281a3e9c9e50372 0x6e420047ef8fa2 0x27961e4898514fe 0x1f1449c83470fde))) (q (q (w 0x280c4ee89f713f2 0xe444e747c5940e 0x268a3e2c7c5140e 0x12741c283bf1802) (w 0xb743ab8759133e 0x1f144c387d1140e 0x16240db47c5940e 0xcb40f686408fa3)) (q (w 0x268e4cd88f68fdf 0x25bc194832f133e 0x65415283ca939f 0x36478186011232) (w 0xdcc16883a1061a 0x179a0cac6e5136a 0x654300c1dd0836 0x267c3658385130e))))) (q (q (q (q (w 0x1ffc57888f71336 0x223c4428a7b0662 0x255c4e786751106 0x183c2e786db13c6) (w 0x280c4b787ef1272 0x352c39b8e46832b 0x2c64441883307c6 0x1b9436d832f01aa)) (q (w 0x268c219851d0c1e 0x6545048751133e 0x280c4b787ef1272 0xf8e48e8c73032b) (w 0x223c01c87c91d61 0xcfc33a893911ee 0x1b2e36d8323067a 0xd6c0b582390a95))) (q (q (w 0x9ec36486c106ba 0xdcc72384fd00ea 0x32c1cf89970bf2 0x1fac4198a81130e) (w 0x220c09a831d0632 0x2314320867503c6 0x183c2e786e50db6 0x282437c84330a3a)) (q (w 0x5ae2bf8726826b 0x30c22d80550cca 0x1d6c0da84ad011a 0x23dc4b682c70082) (w 0x4d419983351272 0x1a4c4f189570d96 0x282416d8a030f8a 0x22b2046c19507c6)))) (q (q (q (w 0x21844098e470b16 0x32c32181e30ff6 0x267c19d8b45078a 0xf8c50486f9011a) (w 0x173c28e819505b6 0x31cc48e408d9406 0x158c6e58b80826b 0x26bc39285a9098a)) (q (w 0x3942a241958dfe 0x15442628bd50a22 0x15fa1f1c6ff0aea 0x233466a88990eb6) (w 0xe140ca872707c6 0x282406182f50736 0xb6c01587c5026a 0x267c04689ff0dfe))) (q (q (w 0x1f1c758413598e6 0x24e447b80391632 0xcec19e833f133e 0x278c4ab81350646) (w 0x4d63728a030db6 0x1bdc58887ad135d 0x6563a88a090186 0x30c38787551221)) (q (w 0xa9435743e387c2 0x6c16883a10796 0xe1448c89870322 0x173c4da83710736) (w 0x1ffc4418a7b0c1e 0x1b9436d8b19111e 0x11fc02642a58652 0x376428488990222)))))) (q (q (q (q (q (w 0x14ec2d18bd519aa 0x28243e2875b0dee 0x4442e343cb8ea2 0x14ec2d18dd90a12) (w 0x4d401583cb0eb6 0x2344ff87511412 0xf8c3ad88fa8223 0x44447b8195054a)) (q (w 0x1f1434989e312ae 0x2344ff802b1406 0x1aba088c13512de 0x261c0de82d100ea) (w 0xe7c24d81790036 0x27d477583f91232 0x278c4ab89b50722 0xd1c162860f0b9e))) (q (q (w 0x2344ff898b1272 0x29ec088899f0f8a 0x280c36d8b191106 0x25bc47b832f0dca) (w 0x11e444c4195826a 0x23ec3878711135e 0x1a4c0ca8391054b 0x266c088899f0f8a)) (q (w 0x4444cf898b1272 0x2344ff813512de 0xb6c58b408d8f8a 0x23604689d48223) (w 0x3bac1fc81790379 0x4d61a3839113ea 0x6562ba857f1131 0x261c0c8829b13a9)))) (q (q (q (w 0xe7c1cd83851232 0x2824061870111f6 0x255c1f0875b123a 0x2343e2869313c6) (w 0x1a4c152429b9406 0xf2e3a78a08854b 0xe4415289af16c6 0xf8e3e2829b133e)) (q (w 0x28f42a883130795 0xa9404683e30e22 0x1f1414d899f0722 0x1aa403583de8537) (w 0x204044849b11b6 0x27d41fc806500c6 0xd1c1628391026a 0x26ba044c7c5011a))) (q (q (w 0x3a9c18987290aa2 0x1d6c4cf41358e1a 0x24e407a80890797 0x27c44b943df8536) (w 0xc4c37e859f126e 0x24721f1c70d0e02 0x24e41f18a090722 0xf7c15287c5011a)) (q (w 0x11e214dc7c50536 0x26bc44c899f0722 0x30c38787110ea2 0x392c45943df8f8a) (w 0x275421d88990a3a 0xa7c3738b110afe 0xe1c4ff89af03b2 0xf8c2d1859f1272))))) (q (q (w 0x1d4450486070626 0xf7c47d8391133e 0x1f1434989e312ae 0xe1e0468a030db6) (w 0x1f1409a83910795 0x1b6209ac387011a 0x26bc2a98a29197e 0xe4451e8adf0e52)) (w 0x28243a8899f0692 0xa6c47b87c5026a 0x9ac3871a4e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048942596),(2,869298094457823392),(3,534854782361775399214800584840),(5,128657491853459),(6,128657491853475),(7,131952268165232),(10,89464347826477860678582277),(13,2353017036080757964170407656497157),(14,292187098568775816061250772999),(18,990910679573102745),(19,20273079937896535517608671319817642009),(20,1144050109400924263),(21,1630311),(29,54503702640835042062978554688285376516),(30,9740205143287027277828),(31,9740205152083120300036),(33,10201727113),(34,11275468937),(38,999917878492004448),(39,75565907353110007013286051),(40,11437427216151650689062),(44,980482362844958496334863867910),(45,1148550411902967904),(46,999920078052008032),(47,1823983139865886726),(48,14362927207),(51,5704785945),(52,137455128633537),(53,140203907735654),(55,128657693253660),(56,54503337755557066797666502654636400708),(57,11678236816),(59,12282306717),(63,126940162754778232313184264),(68,68916594006808762824532052),(70,125358553489492),(71,18777536190788711387962550160942465049),(72,767558489734897463723427012627),(73,130306758541356),(74,130869245464505973024653331),(76,41543243233435992865833255967204409500),(79,117658147291287),(80,963870387829194903),(81,1126035158719455379),(86,13245293733458142232632),(94,9224362947534483267686),(97,2056318),(109,7010587004609315913830),(111,999917878961709203),(115,7748456757111532191891),(116,8892330561406831796320),(118,819742003801809042),(119,963858841145106578),(120,963870386419859607),(121,963870386419851410),(125,84628054328766330044620820),(128,513162925175962207406937283337794862915604),(131,100066363891861),(133,7010586996361904955494),(136,1148519072331456665),(138,10805747849),(140,9261256434031359631513),(144,609131788111892360949530804372),(145,135255903748198),(152,1022575349041176426090307477523),(153,631424986791667973221951119456),(154,125358553333816),(156,619035913036677177452637946002),(158,137997165731865),(164,619005686681007435400897560596),(170,135253219131494),(171,118210252169369),(174,107598567364772951415431209),(175,732894659248524229666949767173),(176,120960709206169),(178,84628054283738580041015304),(179,1085473625686335641),(180,19608465954859660468503673833521561625),(181,137454792843360),(182,77077470577609399957078118),(185,1085473624947957913),(190,824256599686299750),(192,113643380930293430313361433),(196,693273020434127527064704851988),(197,93696436957031684169343001),(198,131951864848412),(202,1053963823067430996),(203,1144003376331268222),(204,334868425006089547084445215388860987023380),(205,693275741697817789794676277265),(206,102762974726249779869425684),(207,88521357631584),(209,88521357598816),(210,106113677910112),(211,55616823408919120069165201),(213,88521223381088),(215,88521223315552),(216,106113677893728),(217,7121289991998519247001),(218,88520954880096),(219,106113677860960),(220,106113677795424),(222,5940563246247708852321),(223,292185284921710921637641297945),(227,124825206662251983023669283),(229,105565130121280),(239,1148550407003455590),(240,247607956756579826726766428164),(243,15237474508084322050083),(244,65288783485260202073383065),(249,7084410014100092207265),(250,10846928735012546469922),(251,28318010459452523766274832325272410839485494902788),(253,92919941062758),(255,96218610196582),(256,100616656707686),(258,100616522457190),(259,100617059360870),(260,819750800968704162),(261,9408965512751396389042),(262,819750800968704103),(263,819750800901554279),(265,160632553081960117511931400151276110512169),(267,292185284589669533260483854356),(269,31435650370190558779121689),(277,1148555360108003400),(278,103065427659189656555765810),(285,140203907653852),(286,262462935181043952552486617094),(287,9408924962762094092390),(288,3800484189480675639332),(289,8855306453473633181808),(290,869297544769175705),(295,35667591683584768331816985),(296,12282306708),(307,94904034426425971558465565),(308,8707858611021116997805),(309,824256599753515110),(310,135254628802747),(315,221502996637416473869690162192082727867824498890915846),(316,886400735498763035597200678959),(319,1022571720197425513278413840422),(323,9372031486712725766247),(324,100067035119783),(326,131957435752551),(328,8892398125297182146588),(332,16778756205),(338,1085484071046086740),(339,1080956273908129837),(342,864785694038827049),(344,824250001542766694),(345,106114751766686),(348,132504104607902),(361,14499438109751106387972),(372,77078097654304170831085724),(373,72543445203088799530090599),(387,71946574860353840919886549875855400968),(388,11437260579666835849238),(392,846769648946331676),(393,1148555360108003430),(395,855785096552431766),(399,7121267468501817434214),(402,267426182052032287033119842345),(403,140204511477943),(408,124830999178606649434103833),(417,7121267467952061685913),(425,881484945238682047069211500617),(427,12953542825),(435,631424986016823653483358371992),(436,16175161537),(437,135255903486054),(438,1805968741356404742),(439,12544240881519320178708),(445,7121285486749557244006),(446,9076626847212990832787),(449,12550643860),(453,77072821421571695779962905),(454,106114483298452),(459,9408681751889541537939),(462,126941380505638513257439277),(467,9224480053769379741874),(473,163424407381515613989675089924),(474,990897483754766380),(477,106115691405456),(478,1148548759816495200),(480,1148555358832672870),(481,9408920471802084851770),(488,140200551866512),(489,549710364511261551708943384731),(494,76776013985036029662699646),(498,11437373174605591011353),(500,12618104419557713666070),(501,9371513504575856648217),(517,13221773458),(518,13355991186),(519,14161297554),(527,102762089264516544027893765),(529,11953868503918762827780),(530,11953940561512800755716),(531,11953940565911115702276),(532,1053968221517553861),(533,14228750533),(534,15302492357),(535,71335036063469213077577868),(538,179226167279687),(539,31240913380765589101129951235070679341565734862852),(540,179227241136199),(541,1753287),(542,130855172620390),(543,1108016363505762406),(547,6896311451735563062148320029245460),(552,1148524020603625575),(554,864785696656367660),(555,135254628515995),(556,1837526928123854914),(558,13758644370),(561,72543666717164813407453347),(562,103366958029716727928602697),(563,14698168466),(564,15771910290),(566,1080995317913337959),(567,16845357141),(569,102762974708232082422341652),(571,7221280614359363798183568682098724),(572,129756130934880),(573,126941195970631135958433804),(580,13134568225872584286281),(581,1067474622016782380),(583,135254897287346),(584,139650862555200),(585,1053962173263904895),(586,15369257106),(587,11437373172956055093273),(588,1126019218149957816),(589,1532088),(590,15839273147),(593,812120101421584147895967424520),(594,12396716473473078755344),(595,132505178579040),(596,628940038920755726285538467936),(598,132505178087520),(599,114912656490593),(600,131955422757008),(613,981902380739747986),(615,103367511472574634396368969),(616,107598235323379625314517013),(618,12544200349672429617172),(620,31133566489239492302782484),(621,113643380997850724399775769),(622,292185284921710918889868861460),(624,35062649221489629466271800),(625,116012168552597),(641,14967054535),(644,999917878962077846),(645,999917878962176150),(647,2056421),(652,130306758541412),(657,250093207523047756379608817689),(659,102762974748764479068282905),(664,99135754568056224639819793),(667,119311441764448),(669,119311441272928),(670,119311307055200),(671,119311374647393),(673,119311374155873),(676,102762974739760578751537172),(677,311994743918519630106273644550),(679,126941712488478997090025498),(682,1148553159742546110),(683,8855504637149964361840),(685,1080961228892078239),(687,11437553339481406758953),(688,314471832664642100546121424937),(691,102762974748767778006278164),(693,15053020599040051159106),(696,56494542842845254245630084828641853460),(697,121510733455456),(698,14832853088),(701,121510330736736),(702,14832803936),(703,14832738400),(704,14832345184),(707,31435465902749821616463892),(708,8154442781860312612961),(711,2576128492272046993798200480104454),(713,16175038637),(714,8032096675049588280127517135863814),(715,12913153249393756520478),(716,12913288357932669026334),(717,12913288357382577635358),(718,122610245099616),(719,140202699612256),(720,122610244640864),(721,140202699579488),(722,122609976205408),(723,140202699120736),(725,8892199941622730260640),(726,1004422578033639521),(727,1144036911503073377),(728,1144036915530088606),(729,121502478008348),(732,122610379333728),(733,122610379268192),(734,122610378874976),(735,121510599204960),(736,121510598811744),(737,119311038685280),(738,999920078052524128),(739,999920078052130912),(740,999920077515260000),(741,139648782508177),(742,990910679237263456),(744,30529029805961730265759748),(748,8117535780712035377248),(750,113643380997851274961035320),(751,309054435489329930952084327940960844097060681967255556),(754,13134568226422339960868),(756,864794493890797632),(762,7010609527556261994599),(763,64987621946024667106189460),(768,881448370657337264749163159557),(769,16577388646),(770,16577650790),(771,17114783846),(772,132507192090726),(773,140203773485158),(774,1080989266169634919),(777,32644797613786116519206953),(780,130306759041187),(783,732891635790277066021579030553),(785,163424709612943488351884935172),(786,89464680070537568997154854),(789,6287861433851449305176072557559812),(791,381130873798179934303072853734261856043012),(792,1783450743219552262),(795,107598678090285486655184964),(797,693275741144415467583658205204),(798,1022572628662875835702933266454),(801,1107991623957405862),(802,1130532711032996003),(805,7971868421699069449160649796501540),(806,32644797613785568709779494),(808,94563973373996),(812,16175161573),(817,206718655463452),(826,13872474017617045692472),(829,13503584177088541573166),(830,13503584176538450182190),(831,140203772993638),(834,132507191599206),(835,140203907399782),(837,1148555358027268198),(838,56826565858344053000806811550511120400),(839,11275149415),(840,113945612425733335698653254),(843,49183728031182735686621860478933344292),(854,77075810226508333615022182),(855,51509674088281491799233474916081860612),(885,68626385156295483456201211433240043545),(886,465523227511552005697698957750849952071684),(890,1148547663123529830),(893,7121267469050499432550),(894,1148555360107487334),(909,163424709428498565612926271492),(910,3894472737108643728621855209398297),(912,35667296630261778424987684),(913,257522056795314166894040481812),(931,140203706269886),(932,62870636635070971071570060),(933,9224398978530592596178),(944,1765436344710070278),(945,1751958535203815490),(946,14499438098204019703812),(947,1032473428561955796012945842181),(948,17047142519),(949,1806001730732261442),(950,1841997538375368710),(951,15089733908562725355524),(952,1769972933713297474),(953,2743240771535691209784629339039222976536191012),(954,13208332683068834390054),(955,3481897),(956,93694961032856553415655449),(957,277327586008310771481005129734),(958,3547417),(959,106115490005161),(962,137453249200224),(963,3318025),(964,2760969),(965,9408965512754617835616),(966,126033542186047456325828627),(967,254443782598804386995916655379606466156684559087992848),(968,137454725636269),(969,140203504681062),(970,262470491963644309505084358662),(971,7261870194180952373614738944606230),(972,4650245762565425922575085990649413202125832196),(973,1108018015256232038),(974,3481929),(975,137455128633532),(976,7047484991408358826129),(977,1802427),(978,74356833941526190025367704),(979,16175112385),(980,2393604140324573219754021453733961),(981,14610105065593773359110),(982,5172633493307874108342654270357656),(983,3547421),(984,3481959),(985,3481969),(986,32039744327097051387052036),(987,137453383598263),(988,163424709428498568361369796612),(989,3252519),(991,3006759),(993,77076990962255236231798880),(994,131956697890900),(995,3088681),(996,3547433),(997,262473817026188621641226010630),(998,14610114065644726231046),(999,2150098839976533167854894152990724),(1000,547235391643645406485945745561),(1001,7121303503347090006112),(1002,3547437),(1003,3514697),(1004,484581366410975943123347069784183116185604),(1005,122105640140007374858846224),(1006,7932955736241568293014),(1008,3449143),(1011,3547447),(1013,3383611),(1014,3416379),(1016,71948075944373351016497093117005463607),(1017,262470491963644302907209203716),(1019,2150158270166174178968100162125830),(1021,13208332681419566948390),(1023,3547457),(1024,3187055),(1025,207996898847158477818741964804),(1026,3252549),(1029,3252551),(1033,3514711),(1034,137453047832678),(1036,131403519107230),(1037,864791192000061504),(1038,84628386370172851560062996),(1039,1143983581363347525),(1040,12953395363),(1041,128657491853384),(1042,8818408463377465000094),(1043,132505916776636),(1045,12282339497),(1047,3514709),(1049,3383639),(1052,94568872820780),(1054,92369849565224),(1055,139648849559678),(1056,9408708775686396182672),(1060,77078097879502296289124455),(1061,3514721),(1062,89070912028700),(1064,3837337146331765342228),(1065,3449189),(1066,14027432124),(1069,3088695),(1071,55617118570335098304102545),(1074,117658617004118),(1075,105563989098560),(1076,1148555354805780534),(1079,1144019321196298385),(1081,3732416506929425325266455986593936),(1082,89070643593240),(1083,1144040207890120768),(1084,7010591510958326489190),(1085,122060489269402),(1086,116559105376340),(1087,12617996332616766644249),(1088,31132238197548901095252000),(1091,26296534919090384597655577),(1092,267426484283635823224025587732),(1096,108863933456486),(1097,1053962173263904832),(1098,990909026882715794),(1099,113648398512238774404448297),(1100,1053962173800874068),(1104,6287923342037010454826710857039913),(1106,990909029164671124),(1108,117110941909145),(1111,11437801045707047976967),(1112,49183829455608642626948272235716313105),(1114,108863933407334),(1116,140203907530854),(1117,67103352950434545473380504),(1119,1148547110884655206),(1120,1126035158719545490),(1121,1022575349041176431039385059378),(1123,1143998426448322656),(1125,14295474302),(1126,140202699579457),(1127,1148547110549250150),(1129,9371774749642691952724),(1130,17114562753),(1131,12953510036),(1133,72844569857852184036704358),(1135,963853891127795736),(1143,1067470223769706644),(1145,74356870830507988501078160),(1146,14161510571),(1151,14362271847),(1160,1053963821725507680),(1162,9408839397670125191322),(1163,1053962173263609884),(1168,76773873933023404409249894),(1176,83569393999896),(1178,1126003267378774044),(1182,1148555358362910816),(1184,828762947690086502),(1191,14362542169),(1193,7121298999746992775264),(1194,55616786528941771532173456),(1197,402911604487605293018183310578057482543127),(1199,855784546461098086),(1203,139648178307161),(1205,8892330561403274535008),(1206,9408663734191557648528),(1211,1108016361559580774),(1215,89070240276505),(1217,6752301057431114416230),(1218,140200686117008),(1223,1080995318114664551),(1227,140200551833744),(1229,954869235217277012),(1230,12819243169),(1235,140203907137638),(1239,1085497816955650132),(1240,89070643593305),(1241,15839494337),(1243,107602810525747365972279332),(1244,105564659916844),(1245,130307496738860),(1246,16175112412),(1247,140201021456486),(1249,15369347198),(1250,4624919286004033131535120814571565),(1251,1130524467246309524),(1253,106114550341728),(1256,631424986976148931355400921191),(1257,4990022472863264961743147561582738),(1260,107603622263595385634988068),(1266,77076142303935957044633696),(1267,954863182198284329),(1268,1085473625686335648),(1269,17114693805),(1270,12953297049),(1271,77078097771412606093410400),(1272,132503030800542),(1273,1148550411030372527),(1274,106114684625056),(1277,869299194304995424),(1278,105564391800889),(1280,2150123604822501335320604474130436),(1282,1785067466335404190245430227050516),(1287,117108861190209),(1291,140198605373559),(1297,959372834039005284),(1298,1071965574308061286),(1300,16577429688),(1301,631423777423049934681876611220),(1303,117110337847449),(1305,117657945514073),(1306,7261909810680061145029287881261091),(1307,1053944579265757355),(1308,11474406302382025277496),(1309,13872483025365921890329),(1310,16779018433),(1311,1974501),(1313,292186493995104488857432072233),(1316,93695551342179360338010153),(1317,120410819035284),(1318,1080992568262172784),(1319,106115221553312),(1320,9408663733092046102681),(1321,16779149505),(1323,11437553315291949621286),(1324,117110606282909),(1325,864796144299327633),(1327,124826092412252981700476978),(1328,106115221397652),(1329,3416405),(1330,129757741818061),(1331,118761551495316),(1332,1126018118638256230),(1333,122607426191521),(1334,3481957),(1335,14647012050793696116740),(1337,8412580083309285474341),(1338,12282175636),(1339,13221945523),(1340,990910679573217442),(1341,3383607),(1343,106114751733918),(1344,3383655),(1345,287234733911822009344501006372),(1346,287235338559208272290812108841),(1348,9076798002144061595846),(1349,732891031327367254858969456648),(1350,886400735498763035597200613417),(1351,1126035161471139987),(1352,108203177889075699699343401),(1353,9224480039473044013205),(1355,837764099160416317),(1356,100065961246871),(1357,9408965483614204002487),(1358,117110606282899),(1359,3449209),(1360,16510501051),(1362,14161477780),(1363,12550856857),(1364,117110606332051),(1365,9076770979996407218326),(1366,534855083523274103454310801556),(1367,17114693820),(1368,106114550341785),(1369,609131183648982553635815882898),(1371,1148524020469530807),(1372,19607897943394122334557266076468690964),(1373,12617973923),(1374,117110941827225),(1377,58337681405931764204232855),(1378,255046176864330879080394727460),(1380,101715093749800),(1381,8376927351593282970459234346778646),(1382,7859114700806403817619),(1384,267426182052135883570458206230),(1385,11678236689),(1387,137454322942125),(1388,15348222557861031116856),(1389,869289847181066376),(1390,113643380997851275095253048),(1391,106115489800339),(1392,103366442295443),(1393,9408839395470833500310),(1394,14765490363),(1395,1531271707766587412),(1396,1876180),(1397,990912329042010260),(1398,137455128248493),(1399,12953518258),(1400,3416421),(1401,1053963823135326272),(1404,1080994217999425708),(1406,2924885),(1407,1148555359906439351),(1408,1603338098971279396),(1409,9076626847213192241302),(1410,106114483298440),(1412,11437553315291949621270),(1413,117109935120537),(1414,4868256207162478249720956398600336),(1415,7010591510957521100953),(1416,17114693852),(1417,12349489325),(1418,16778895557),(1420,113643380997849624888147993),(1421,132505111208105),(1422,16779149405),(1423,113643380997851275766202393),(1424,1876141),(1425,11611168916),(1426,8892159402078050238600),(1427,1144035809843478556),(1428,1085473625417785480),(1430,140203505000668),(1433,860289793879400594),(1434,12550774932),(1436,1148520721666203798),(1437,1053963823135244342),(1438,9371810715761507786807),(1439,860291444220715170),(1440,1067458672320086080),(1441,7121271975400449507472),(1443,13208400242012121243718),(1444,94905178138069340432818202),(1446,94905362591999278646181930),(1447,99135754527523827993837585),(1448,77078245480487480121458880),(1450,1603340847884836900),(1451,1053963823134998552),(1452,105563586043932),(1453,85767880351772),(1455,8634035609228868255768),(1456,140203907702992),(1457,17114693825),(1458,9224425996278186573848),(1459,12953542840),(1460,12953542809),(1461,869299193029795985),(1462,995382389537726610),(1463,131403183644834),(1464,631424986791672484516548386917),(1465,1067472971340054592),(1466,1085497268340342886),(1468,12544308438262711230531),(1469,93695551328666912121307177),(1470,7932928714643804045465),(1471,972895731307806868),(1473,732891635790277062173288349721),(1474,3514649),(1475,3088665),(1476,93696104717478324525719593),(1482,1693410090444988472),(1486,8892398118148610981916),(1487,135805861069005),(1488,9224425999028509573298),(1489,12953395348),(1491,619040749920677880319677186196),(1492,732891937394538162075562434568),(1493,102762421346442267177754644),(1494,7969961829224420925593),(1495,15839223981),(1496,8634067138275356352716),(1497,139650862661745),(1501,16174768301),(1502,12349448355),(1503,1144051759070560320),(1506,103367511405016791560798230),(1508,93695551328666912121233430),(1511,105565330546729),(1512,9261373532570748764310),(1513,1067472971339661356),(1514,9076793500193768792262),(1515,6789226065828122878088),(1516,103368729025237493704482901),(1517,7969822190145161576469),(1518,7121289990348714746001),(1519,15839567941),(1520,14362787959),(1521,8154447273364238590130),(1522,2576083914944398493133443833167880),(1524,92366023991336),(1528,1126035160867070115),(1531,8191327264457341984921),(1532,117110606160029),(1534,7932955736791659724959),(1535,117657945448533),(1536,8744815141316982169778),(1537,113643380997842478062567465),(1539,131956697014313),(1541,812119194395164532798566768648),(1543,13208364209366676987945),(1544,65288783417701809146478736),(1545,1053962173263855674),(1546,120958895996972),(1547,138002400739352),(1550,70729023437987629401161891),(1551,137455463973027),(1552,1053962173263740972),(1553,869295895367360566),(1555,1067472971340554304),(1556,1067438881110786076),(1557,16845865108),(1558,102762974726248130400165907),(1559,1067481769177907300),(1560,138001662582937),(1561,742796666782169733297973993489),(1562,124825391170226766032961571),(1565,132505916678317),(1566,1053962173935091798),(1567,120959232098389),(1568,7221379648655332684584615657373716),(1569,108203214751036998446268454),(1570,13208332683067693391913),(1573,954852741670437013),(1575,13909259411126936436756),(1576,77075773269958246540673171),(1577,1053962173263822902),(1579,74356833941526190629372056),(1581,881448370804924729788666847273),(1583,19275996696640531701773554442528407620),(1584,19275915559573569796012425065751937032),(1585,1080992568060772464),(1586,1130535463570473072),(1587,1126035161202704531),(1588,381157128566432429790713034152267753922568),(1589,777463219122592087540249108499),(1590,16779018397),(1591,12483207226),(1592,12953551031),(1593,1581239),(1597,12349489173),(1598,1053962173263708200),(1599,12617678995),(1600,93696104717478324525588505),(1601,75565981140069254185713692),(1602,12544308436063486500884),(1604,130299644903468),(1605,12683935772),(1606,12684099612),(1608,732891938021731961982089986073),(1609,102816686514200),(1610,15369535661),(1611,13135149241901763043364),(1612,107598678076773038303813667),(1613,130307497607280),(1614,1540282755446382614),(1615,130306759041136),(1617,693273020434064475570141560849),(1618,137453651853469),(1619,732891937394493123879929782280),(1621,138002401067072),(1622,137455128584412),(1623,14227808281),(1624,89464347826477860678557704),(1625,732891937394538163725098360867),(1627,1085488469428731944),(1629,841870561786547103951902908498),(1632,100616656674968),(1633,13872483023715849142297),(1634,693273020434100502167801700360),(1635,864746659497156672),(1636,131953409015920),(1637,131954013012080),(1638,139649990410366),(1639,1148555359906619582),(1640,98416492429336),(1641,32644834507274263938359332),(1642,1148553161084854494),(1644,107598678076774687773073476),(1645,89464606297072073175277604),(1647,107598678072269438676475945),(1648,15301681193),(1649,137455464046739),(1652,232759024658453856363122933785),(1654,59157542118928731860879056489618776132),(1655,7221379650771432515789579843346473),(1657,1085473625417818272),(1658,59488125444868289422899942028556886086),(1659,31435539689713472071057433),(1660,287236245069096510587331256361),(1664,1107986124788408470),(1665,693273020434064477219677478917),(1666,4381530368342878068671140659871889),(1667,257522661221276436268543426585),(1668,2231322579062277784232364159156265),(1670,16107995241),(1671,279805582444985181619504750612),(1673,212947450041573385342862540804),(1674,59485062437015105915108400262820184068),(1675,132506520879230),(1677,990910679572963476),(1678,1026939476592181396),(1681,108505446138378965351972886),(1682,9076761955202013356184),(1684,12953469097),(1686,959368986084155450),(1687,1080981565830013013),(1688,1144036915530088609),(1689,12282339481),(1690,19275996696640531701791573239889805380),(1691,1876053),(1692,31133566520765790011596820),(1695,7121289990348245041297),(1697,14698586300),(1698,990910679573217433),(1700,120411020501140),(1702,99136972084698533870510150),(1703,990910679707459780),(1704,19608344260406572436250161416688418884),(1705,101166411554825),(1706,103367511432038939215175750),(1709,9076626847213796245527),(1712,108505372369417618980487236),(1715,1112518866104737967),(1716,14462814860124271362078),(1717,11745296521),(1718,113945612425733335698423846),(1719,2393596711475411624805697893892134),(1721,13171506757163304026168),(1722,2393611567964845834538164414775332),(1723,7261870194180952373618037546737705),(1727,132504104542374),(1732,100066832949305),(1733,9408965510005637259447),(1734,2393611566755329507414853835604004),(1737,9224371956933029175443),(1741,140203102052525),(1743,105015307264163),(1744,15772459204),(1750,9408965512754818982063),(1753,1466422),(1754,12752216218),(1756,9408668240540568248489),(1757,105565129949248),(1762,9076626847213796245663),(1763,101166412513432),(1765,999917328065290387),(1767,8412706206641659936916),(1771,102762421346442267177754649),(1772,999917878962077875),(1773,129756130975901),(1774,137454725931196),(1777,841834289289466077568756686868),(1780,1144017671794344062),(1781,1144042962843959422),(1782,101166412398631),(1783,3800421132487614603289),(1784,7969822194543208087700),(1788,906210194052786854044901949485),(1789,19275915537287626663686616996913922116),(1790,139651131097188),(1791,1144003376062832766),(1794,129757070663806),(1797,42207978814360285542790812102980583587),(1798,9371972910221762240575),(1799,1085497816955404342),(1800,828762948092846216),(1801,819747494983811097),(1805,881516070650823149021578207252),(1806,132507124736176),(1810,16778895548),(1811,140203706245335),(1814,93696104703966974746763283),(1815,1085498367919399057),(1816,132507124990097),(1817,1053967671761666148),(1819,1053962173263577112),(1822,116558433886297),(1829,3387454592721786398483201567039524),(1835,864780199165861952),(1836,12618104422856315822087),(1837,9371999953267922804862),(1841,65289927187904619238072468),(1843,846777895485644828),(1844,972878135094829192),(1845,15302557813),(1847,113945095817803035383988232),(1848,102766479864342707608158293),(1849,13134545706773861965860),(1850,1026915278745280556),(1851,107598235323386772274356229),(1853,1085497816955289640),(1854,13208400238713586335751),(1855,402938189067800922036604726386664038072329),(1858,124523639479311455545344068),(1859,92365487022120),(1860,15369715824),(1861,15302287460),(1862,8855504637150434468012),(1863,105559626555456),(1865,8412706208291262996684),(1866,13134581738870489555012),(1868,12349284499),(1872,1144017671794401406),(1873,1144017670787768446),(1874,117110606332057),(1875,17114562748),(1876,1126020866880536749),(1879,1053963821725753408),(1880,732891031327407791653662302216),(1881,98417834737708),(1882,1080952981548081264),(1884,954861537763459221),(1886,1531274456680013844),(1887,107598678076772488548032553),(1888,12618036868861838139465),(1889,13208400242012188368963),(1890,15301681255),(1891,9224444023324234096815),(1892,841834289289466077568756719645),(1898,138002400772124),(1900,8744810659159844683820),(1902,65304613132084923109252828698909917188),(1904,89464679867871187450511368),(1905,118761551495325),(1906,1026939476591968404),(1907,9261351013471287967768),(1910,1080981019430133872),(1911,7859159753296157311004),(1913,103367511535621730644574230),(1915,9224448517025102741558),(1918,1080965077584969772),(1920,8855283933276473073776),(1923,16779149499),(1924,1933499),(1925,16175112379),(1926,8892398116500149600284),(1927,137455128584380),(1928,94905362591999278646140963),(1936,9224480051020600803506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6c0be80e5047d 0x23dc3a8896f1412 0xccc19a83291272 0x59c4f38938847f) (w 0x8fc4cf83911336 0x59e3e2808d026a 0x23dc04483371271 0x267c1c882a502ce)) (q (w 0x2343e28135047e 0xc4c37e85ac8113 0x59e5748088826b 0x31b211fc59f0625) (w 0x6bc039429b8af2 0xa962158da0835f 0xe1e3a281f30b91 0x186c33a84330d21))) (q (q (w 0xf7e2be87268797 0x1ca1f1c34b1d31 0x37405c81a701ce 0x31466682f88173) (w 0x2822073c3e30696 0x34720d3c0e71a6e 0x2bc2e8442b8a7a 0x2bc457385e1016e)) (q (w 0x189c20b86df14c6 0x5bc13d877a88b7 0x3b0462f8b4f0bf2 0x173c219864d15a2) (w 0x1c0c194897b1122 0x217441a8811110a 0x1c9c373864908b6 0x15bc29d8a130876)))) (q (q (q (w 0x23742b285690ada 0x14a431384170dbe 0x1d6c29d445b88de 0x174625a8a130a8b) (w 0x1c0c100832912f5 0x12242f086b900e2 0x134c416879d14da 0x189c20b86df0ba2)) (q (w 0x2bc467640718a52 0x1b7c038888514c6 0x1c62948627082e 0x1344320c1d50fe5) (w 0x135425b84b9016e 0x1b7c5318af109a6 0x5bc13d854a8d23 0x1dd45a785f9178a))) (q (q (w 0x22442e784331d82 0x14ec4bd8a130876 0x2374381875b0652 0x14a431384170dbe) (w 0x284c16d8b7c8d73 0x1b9437387690402 0x1e7435c46c98696 0x20a441688331502)) (q (w 0x174403884d30c9e 0x14a420b86df08b6 0x28040a640718eb2 0x195c0ee825703aa) (w 0x1746100879a88b7 0x1ebc536845b1ce5 0x284a22dc831105a 0x134c25984b5175a))))) (q (q (q (q (w 0x174422d802b0d73 0x15942bf85751bd6 0x273446e86490e4e 0x11bc29484170dbe) (w 0x215c41786b888b7 0x105c36f802b0912 0x804158883e8ba3 0x32c56846b99242)) (q (w 0x1b2e5be831d1426 0x1b2c0fc8a8f107d 0x1c9c332865b1bd6 0x11bc51085d10aca) (w 0x1744327845a8ba3 0xe144c980710d72 0xb6c751892512c6 0x289c4bd80771056))) (q (q (w 0x1d6c19483ed07e2 0x1c0c1a583e10eb2 0x39c50486df0a52 0x1b240d38a210c4e) (w 0x1de1c88ea280e3 0x1c603883f19356 0x1dbc2b4856f08b1 0x174c00c80af09a6)) (q (w 0x386c2f28cd90d8a 0x189c20b86df0bc2 0x2c7434844598a52 0x116432486570c9e) (w 0xe641cd8963124a 0x298c578846f1d46 0x189c2948071110a 0x28844e688dd082e)))) (q (q (q (w 0x1c60738a09034e 0x28242b2846f0e4d 0x190222dc64901ce 0x3a8a2e8c6570c9e) (w 0x371446d46418736 0x2c92365c2db0402 0x172c03941ff83fe 0xfc63ad83f08e03)) (q (w 0x152a038c07113c1 0x5bc13d86370d2a 0x17e42448b4f0892 0x1f5c7608bc50eea) (w 0x22344198a8115e2 0x105c36f8883110a 0x122231bc4330b9e 0x298c57884d308b6))) (q (q (w 0x69c51084170dbe 0x3a8c1c286b90a52 0x284c25a89e100ee 0x39c50480710dfe) (w 0x1dec229854a8d2b 0x2d3c224827b02de 0x1dd42fc8ec1178a 0x1a5442e88351022)) (q (w 0x173c50984330eb2 0x1b2446e86b90dfe 0x69c5108627082e 0xe140738a090a52) (w 0x278403b89ab1d46 0x1a421f8c3f100e2 0x116432b845b0c9e 0x1c0c4428a6315e2)))))) (q (q (q (q (q (w 0x258c1f8897b0652 0x190458989ab124a 0x105c313852900ee 0x1b2403886d113c2) (w 0x28840738a090dbe 0x273446e834b034e 0x2aec0cb8a6080e3 0x19c4d5838f068e)) (q (w 0x30fa03bc0711206 0x26ac05984d50aca 0x1dc49240e780ce 0x298c038890301ce) (w 0x1da458c89e080ef 0x240c36f897b065e 0x207c03b888500e2 0x19c3d389aa80ef))) (q (q (w 0x37aa073c0711206 0x28f4712865d0aea 0x65e28783910e52 0x39c51381a78eae) (w 0x1c448180671356 0xfc63ab857481cf 0x14b403b80e71441 0x126203bc0711206)) (q (w 0x354c08140e78e26 0x232c4928191110e 0xcbc1f287e5170a 0x14dc50980d50a26) (w 0x25ec03b8a090eb6 0x264a229c0711206 0x1dc504845301ce 0x289c656874a81cf)))) (q (q (q (w 0x30c03b8a090eb2 0x2812229c9ab01ce 0x2a9450980a90a42 0xcbc03b8a09097e) (w 0x116e4bd80711206 0x114c24cc75b0af9 0x3b8c492819108b6 0x240c073849b1326)) (q (w 0x26ac03b8a0900e2 0x1dc24c8a0881cf 0x116e3ac8a2688a7 0xf92229c4531355) (w 0x1b6c5098b1910b6 0x28845d3853713c2 0x289c65686650cb6 0x1d6c061832f0eb2))) (q (q (w 0x1c9c39582f305da 0x19064818a090186 0x114c32087a31325 0x25ec03889ab01ce) (w 0x37a2073c76900ee 0x39c1a383911552 0x31cc03bc0771412 0x33044bf40e79356)) (q (w 0x19c5048251017e 0x1dc07380711206 0x1de05f8dce80e3 0x1e7c073c5791cb5) (w 0x114e0618c6d0736 0xf7606183dd0e51 0x1d92320c41d0fe5 0x3b7418580cd03ca))))) (q (q (q (q (w 0x202c51a469585a6 0x35406886310c46 0x19f633e869a8d73 0x1b262be80c3177d) (w 0xdea3aac2e118cd 0x1e021bdc3410402 0x1c44a247638ec6 0x1f1661189088f37)) (q (w 0xd0416287d307f1 0x117605f845c8fa7 0x1e523f7c1b707fd 0x23a240fc239046a) (w 0xc4618888e11926 0x20ae1c2839112f9 0x238a42dc2dd1579 0x22b656488eb068e))) (q (q (w 0x1462459c1fb08cd 0xdfc572849d17c6 0x232e15a8ab0918b 0x2b8448288211099) (w 0x399a46dc3490722 0x243247dc3910692 0x26247dc8fb0ea2 0x245c32d865f0cba)) (q (w 0x3894394872b0aea 0x1d3c1c28713123b 0x220c53d8b091216 0x238406a832f0cc6) (w 0x6142d848fb91f6 0x248622f84a70b92 0x171a49bc53d0b8d 0xf0451349738a82)))) (q (q (q (w 0x1d021e0c7510186 0xf8430383c1104a 0x20963a88a270186 0x318a4c3cc970e4d) (w 0x7ca4c5c57f0aea 0x266e4cb83d10526 0x6ea4d1c7410e8a 0x266c2e3415982b2)) (q (w 0x14ec49e874100ba 0x1d44237499b8dee 0x6d40d18072936b 0x12fc37b89ee939f) (w 0x18fc1b549d58a6e 0xd0c0208b4293bb 0x289a4f1c345044e 0x28824f3c7570e9e))) (q (q (w 0xb6c37d49f78e9a 0x80418f82270082 0x15442d6431f868a 0x25b41e28b6a8df7) (w 0x232c1a149f985b6 0x232e4fc80708687 0x2dac0394a058e9e 0x2c3a18ac0e1062a)) (q (w 0xd144f18a7f07ee 0xc524f1c343000a 0x2d0a18ac9e303fa 0xd0c1a28041044a) (w 0x136450f422593c6 0x2782505c9df140e 0x59c26c8a158e9a 0x2ba450589f71416))))))) (q (q (q (q (q (q (w 0x2a40f183ff058a 0x282c1fb82309417 0x27e418f8a050a7a 0x47409289e3000a) (w 0xd0c18a8345044a 0xd141128b28800b 0x4943a7853a8463 0xd0c18a8345044a)) (q (w 0x1d3450842259196 0x232c1188005044a 0x105432b8c5e800b 0x2944163896c844b) (w 0x14ec3e1423185ca 0x26843a88a12862b 0xb94432431f800a 0xd1470842e585ce))) (q (q (w 0xb9e18f896d0082 0x14fc56684570275 0x2ec628811d036a 0x219406e83971cd2) (w 0x18c02086f9068a 0xb94173831f12da 0x16bc59c813a85cb 0x29c6e5817f0aba)) (q (w 0x14ec07284c70172 0xac43383451cc6 0x34043ee8e5703fa 0x2c0c00282db02fa) (w 0xb941a286ff01ca 0x1b4c26388c0800b 0x1bfc0728b030dae 0x1c2053c2e5068a)))) (q (q (q (w 0x1bfc0538511119a 0x14172875101ca 0xac1008d00800b 0xb9407286ff000a) (w 0xd64361835e800b 0x1b1c35f835c814f 0x15243b88d688173 0x5d4439413b88e6)) (q (w 0xb6c05d895500c6 0x7f619f80e100c6 0x12d46aa85d50275 0x2a0453187fb0866) (w 0x221450980a91066 0x2e5429d811d1106 0x27840f480450a52 0x2734070816300c6))) (q (q (w 0x5e436e89450666 0x20fa022c1e3118e 0x7f407080451282 0x1e62022c33f0222) (w 0x1c242ea88450832 0x4ec2cc82170382 0x13840548dff0a92 0x23740b189e105f2)) (q (w 0x298c30e84b5139a 0x1b7428b8897110a 0x34045098603128a 0xb6c463804516fa) (w 0x264c4a2833301c2 0x1d6c19f8111079a 0x8740ec8dfc808b 0x10445898963053e))))) (q (q (q (q (w 0xbe43e480a9042e 0x12d430e8897111e 0x78c37086030a2e 0x55c18b831b1426) (w 0x38416d86dd008a 0xcfc08889450666 0xcfc08882db11a6 0xb6c09040458ea2)) (q (w 0x31ec57340e1867e 0x446531833f05b6 0xa3c090c49b07b5 0x444509815716fa) (w 0x14a420b8c03110a 0xccc19f82db07c2 0x180c6ad41118dba 0x1862188061178a))) (q (q (w 0x2514463811113c1 0x398a088c75b008a 0x58e19f82db0a76 0x10442f9866108b5) (w 0x2a4199861d042e 0x70625a851705f2 0x180c1028e0b0215 0xb6c19f82f505f2)) (q (w 0x55c6cf81208217 0x20fc08581c11426 0x28843ad88c71d32 0xcfc16d83e10222) (w 0xb6c4698945008a 0x15d42e4410b867e 0x22fc60e41118b3e 0x2f629b80bc8243)))) (q (q (q (w 0x2aaa0abc6450db1 0x272c1ff41c18a6e 0x1bec2be84ca83d3 0x1a2c0e488bf0a0a) (w 0x61459f81cd0012 0x1e4c30586f50e82 0x1c94387846b0c0e 0x7262be874a8013)) (q (w 0x15dc38884c10e95 0x7f632e8ed8839b 0x28f2172c5751479 0xb7c41c42e78afa) (w 0x3a647088838863f 0x1d444b1896d0082 0x115419f82db1296 0x17cc3ac8c888687))) (q (q (w 0x85c2088e75082e 0xccc29486e7096a 0xbe405489510c66 0xac3ad8314868b) (w 0xd144ac80e51282 0xcfc16d8e991072 0x258c1a1892708aa 0x1ca21a1c94b0ea2)) (q (w 0xd163868ea70916 0xc9c1acc75112c5 0x1e94549435f9296 0xb6c19e82f9018a) (w 0x25821cbc4bf0d9e 0x2c444b143cd8eb2 0x1d6404984990ea2 0x255c1af84c11296)))))) (q (q (q (q (q (w 0x1c341ac43438686 0x24a1a1c94b0686 0x9ec0fa435f8b3e 0xf7a0fac5f90bfa) (w 0x14dc6a743f78126 0x1c341af83de882b 0x122e38a8d8a86bf 0x12664f989cb0b91)) (q (w 0xd0c1c88c710685 0x14460bb80728687 0x324229fcac307f1 0x1caa2a4c633066e) (w 0x1874546455d8a1e 0x187405685998dd2 0x18dc33a40ad8dd2 0x24616a80908b5f))) (q (q (w 0x4e0098019043d 0x70200cc2df1d65 0x162c23241c18dee 0x162c27042d58966) (w 0x271c0e683f68c8b 0x252a1fbc6930a7a 0x1d3c4b188d50eb6 0x3142ed83f70d87)) (q (w 0x1bd6049872e87ef 0xfde4de83f712b9 0x1b4c3878e8d09d5 0x25823c9c7850e5e) (w 0xf323ccc3f70e9a 0x23544a543cd87ee 0x1e644b183cd07ef 0x14f40628d48879b)))) (q (q (q (w 0x5b4052831e8f33 0x1bdc2b187ad0056 0xd0c1e685430b52 0x28aa0b6c7170982) (w 0x29451547a585be 0x167c2b187a51072 0x2582052c7170982 0x249c4de8d291372)) (q (w 0x1b4430387a59bde 0x5b429b8959014a 0x251c1e688e515d6 0x1e944ac40a58686) (w 0x251c36886070dee 0x26c18f416d8686 0x1c5c052816d0db2 0x26e26083cd11ca))) (q (q (w 0x2963a689bd12c1 0x21ec0b6ca990a15 0xa43a985370b3a 0x2944b1431f8982) (w 0x26e2f884290136 0x1fc2052c3311105 0x30c39783b106e2 0x1d2c24282df0e0a)) (q (w 0x105429b8e9314f2 0xfdc4b1474b897e 0xcbc06a83e51612 0x1d2a1fbc343128e) (w 0xd0c4a386e90d86 0x29ec1fb8959111e 0x257436d8b191106 0x239419786e90136))))) (q (q (q (q (w 0x26e1a18947079a 0x26c4a483851829 0xa6c3ab80928137 0x1d3c4b180c3155e) (w 0xfde4c28b0c879b 0x1b0e3078d731601 0x241c3ad839b1269 0x23923a9c70d099a)) (q (w 0x61c0c8835f126e 0x1d6c1f9857d0eb2 0xe84194875306ea 0x1caa1afc343128e) (w 0x24c39443758b02 0x30c3ad8ea70aea 0x1d4e3a889630eb2 0x50444187eb014d))) (q (q (w 0x25745b888510e06 0x145c32382330bda 0x241c02d868112b2 0x15fc39285811842) (w 0xf8437485650aea 0xd0c4a383a10652 0x5061b889570dba 0x2564119c5af12a1)) (q (w 0xc4c4cd85130c1e 0x1ba4455859f0b8e 0x30c1a189470652 0x25741f084550dba) (w 0x1c9a3d2c9630476 0x61c0a087a50126 0x255c3a9837107e6 0x30c4b0896306be)))) (q (q (q (w 0xca43ad87590ea2 0x5061a189470742 0x266c4ac85170465 0xf8437488ab08aa) (w 0x1cc41a189470652 0x8ce189860f0db6 0x8cc4ab809b12a1 0x2c44049865b0b3e)) (q (w 0x1c344b0823b12ba 0x1f3a11dc3590eb2 0x2dc268835b0386 0x135413786c10972) (w 0x298c578830b09a6 0x220c4428a7b0fd6 0x257473a86270e06 0xb44374894d1156))) (q (q (w 0x14a436e8343128e 0xe8419482a512a2 0x18d44838343128e 0x30844ab8351152e) (w 0x15d42bf857d0b02 0x1d6c0a0823b0aca 0x32241ef89568283 0x30820e1c6db0dba)) (q (w 0x345c2ba857f0cb2 0x255a11dc96112ba 0x255a137c3df0ca2 0x15d42cf81330466) (w 0x1c0c289826f0126 0x258c0e1823b0c1e 0x1d643a880c312c2 0x2a7c19486e90eb6)))))))) (q (q (q (q (q (q (q (w 0xd0c4a381410ffa 0x1d444d389628387 0x1fe453d830b03c6 0xe8416886e90652) (w 0x25841a189470282 0x31b20a0c7590386 0xe143a941c38b02 0x1e120a0c1411292)) (q (w 0x39fc77042338eae 0x9be1d4830c8477 0x7f60fe85750ab9 0xa9625f853709d9) (w 0xf1c66786fb0e8d 0x5ec1fb435980da 0x11443a386fb00c6 0x1c341ac8391199e))) (q (q (w 0x14f4533435f91aa 0xfde1a483a9818a 0x15f4395870f0135 0x25440a0894b0722) (w 0x15f4387872a8137 0x1d3c4b144518722 0x252c1c8834508ab 0x26e04d87570282)) (q (w 0xd241c8801905e9 0x6647281411296 0x7f60fe850f0e51 0x1ca42ba870f1841) (w 0x28f21a2c4790e5e 0x241c17d85810daa 0x2bc422384590152 0x254458c888514c6)))) (q (q (q (w 0x7f44ae83450c92 0x1b74374894d1156 0xcbc0a0894b0722 0x255c2968343128e) (w 0x7f41c883cc83fb 0x13721a2c1411296 0x1ba44a88e750c4e 0x2cc2ed8343128e)) (q (w 0xcbc0fe8345120e 0x255c1a189470032 0x2d8c22a43438136 0x640fe81411296) (w 0x1d5c64441418136 0x640fe81410686 0x23d409c40198136 0x1c4c36b84c5098e))) (q (q (w 0x1d0c1e485ac8137 0xb8444a41418e82 0x29640638bf90b0a 0x162c2e441fd8736) (w 0xd163878ddc8687 0x240a0fec1fd02cd 0x38bc25743cd8e9e 0x1acc69185f888ab)) (q (w 0x112426d86990d62 0xa4198880f1106 0x78c6e382ed0db2 0xcbc6f78d07125a) (w 0x268447580d50866 0xbfc3ab85370a7a 0x10444cc862d0dd2 0x2bac28984c109e2))))) (q (q (q (q (w 0x1b640e581548053 0x72c30384908397 0x26aa23cc5370876 0x10ec3a781cb0c0e) (w 0x29a43aa8dba8397 0xa423c81cb0c0a 0x176c5a0850f15d6 0x197433488930982)) (q (w 0xbc434584908053 0xc7c4d541cb8982 0x37b4496431f85fe 0x1bdc4d08def1a0e) (w 0x23ac36c832f063e 0x72c17980c505e2 0x2d044cc862d0a1e 0x224c26080290bb6))) (q (q (w 0x17b4392865d0cd2 0x67e0cf81ae8053 0x195c12b8a01029d 0x39cc24481dd03aa) (w 0x20c441687af14da 0x53e20b852909aa 0x6be25b856909a5 0x2d420e5c61d0ac1)) (q (w 0x181c03586a50572 0x1bdc4b8431f8dfa 0x2de434844798df2 0x298c36d8627082e) (w 0x1dc2248c6570c9e 0x19ec2a5886b0b22 0x310c2fc827b0b1e 0x1ef2263c5cf1cfa)))) (q (q (q (w 0x13460fa803b0f0e 0x1fca13cc27d04f1 0x137626984b9096e 0x158627e816f099d) (w 0xecc3de84bd00be 0x17e413d8e7d03ea 0x18022c2c6e50866 0x10aa2c7c6db0c4e)) (q (w 0x23e2215c4bf018a 0x17d22c8c8f70a6e 0x14dc54445f5870a 0x19461c287848c03) (w 0x1d4431b46598e26 0x173c4418a811cfa 0x1c4424980c28c6f 0x1b0a345c3df0e1e))) (q (q (w 0x147437286db07de 0x12ec069879487df 0x34e219846509fe 0x195c3da85610ef5) (w 0x17e42f084491d2a 0x2a0457887d71cfa 0x220c442888d1066 0x173c37286db0c4e)) (q (w 0x11922b0c4330a3a 0x101c1f4805f02de 0x14740fa85850f7a 0x1b942fc827b1cfa) (w 0x194c2f043e98866 0x1c0c442856115e2 0x1d6c36d83e90652 0x9ec0ea81d90a3a)))))) (q (q (q (q (q (w 0x189c37285cf0bf2 0x7d21f4c7750866 0x1d44194867b0f7e 0x223474a86750eb2) (w 0x2d3c40887d715e2 0x1dd42fc827b07d2 0x173c37286db0c4e 0x7540ec84330a3a)) (q (w 0x12943c4803a87d3 0x19d43ac8657066a 0x220c2f08449169e 0x21845408af10fae) (w 0x173c36d862710ba 0x101e219851d0eb6 0x19d4194833509a1 0x20dc419879d1106))) (q (q (w 0x7640ea840707d2 0x173c37286db0c4e 0x37e21f4c4330a3a 0x1d441f6825b1002) (w 0x1d640e2878103de 0x134401d87750bf2 0xcd454087d50fae 0x216442b83290666)) (q (w 0xfbc2f386c3109e 0x1b9436d862707d2 0xee219851d0b9e 0x96413086390cf5) (w 0x9ec3a883ed10da 0x1dd42fc87590f76 0xca454087d503ea 0x213c42c80330022)))) (q (q (q (w 0x163c1f78c610d86 0x189c01d800103ba 0x14742e786e50db6 0x153423240018866) (w 0x4641984bb14be 0x26945018a23123d 0xee42fa837a8077 0x236c47041c58682)) (q (w 0xf2453f41ef865e 0x6920fac3fb0802 0xaec53f8af90b12 0x162456d8af884b3) (w 0xc2c0dc808103c6 0x9641fc839f130a 0x3894777834703ea 0x20841a388d516c6))) (q (q (w 0x1a4c3a689250e1a 0x220c53d82d10dd2 0x31cc48481ef0cc6 0x9661f08c8d0422) (w 0x1ca415dc3930031 0xfea1a0c6490ca6 0xdee1c88349036e 0x2ac41e382b507f1)) (q (w 0x1f1215ac34d03ea 0x2c121dcc32303de 0xe440fa838d022a 0x34a41708494822b) (w 0x83c6bf438d9042 0x2aac33781351b5a 0x1034234857d09ca 0x208438684670192))))) (q (q (q (q (w 0xad446a8b63090e 0x45417086d10722 0x41c46a815b071a 0xe440fa870d1536) (w 0x4565d1839105ea 0xc6209aca850031 0x2ebc00c415b932e 0x17e20fac6490ca6)) (q (w 0xad621984b51ac2 0x621f4c9970e89 0x175c31143ed8582 0x29ec5408a8d0f2e) (w 0x3b021f7c1ed0de2 0x10cc4198a8119ea 0xec45a644078dde 0x17541ce446585a2))) (q (q (w 0x15fc2c08916873b 0x12962878ad6892b 0x12ee47c806713fd 0x1032268c06711f9) (w 0x90a272c00d0016 0xe442a6c3491576 0x16162ba8e328ac3 0x23122fac60513b9)) (q (w 0x160c58845f985ba 0x1a462d1899a8c73 0x174234cc6e5168d 0x3bcc33a46f1815e) (w 0xcc43f288831026 0x1ba43bc80d50866 0x159c20f878e8663 0x373a05ac0b50ad6)))) (q (q (q (w 0xe6400c441f8afa 0x15741a28b568ad7 0x164e2c980188dfb 0x124a3a9cbbd0031) (w 0x1d523bcc65b0cca 0x1d6447547818e1a 0x1e263328e368f0f 0x1e223c7c70d063d)) (q (w 0x1ac713878f0cb6 0x1e3e2ac89d88f13 0x22e23cec57f1c6d 0x19945b147898f12) (w 0x38dc2aa88d48f4b 0x1be41e2848b0f4a 0x38dc02d88f88917 0x642ba857f0002))) (q (q (w 0x24522aac9eb1622 0x1e8c6e584c51666 0x15d414d88f90e8a 0x6471b80010b3e) (w 0x1554333865b0cca 0x23f438687890056 0x122c475875b147e 0x2d7c19345558df2)) (q (w 0x23dc1ef865b0cca 0x28fc47e8555082e 0x1c3424588eb0eb6 0x15562ba879c8917) (w 0x1e265198aab1c79 0xe061c0871915d9 0x1d1a3cecb9511e1 0xe1403b86711666))))))) (q (q (q (q (q (q (w 0x164447883cb0736 0xc4c099887b0b9e 0x1c9438686e90b3e 0x130433088fd0db6) (w 0x196c3328e3711ee 0x238422c88f08b23 0x22141cd8a6315e2 0x23b42cf83130f3a)) (q (w 0x240c3868329113e 0x199471b86490ea2 0x1d6c33088fd0cb6 0x1e743ad85908f3b) (w 0x1d4448189010652 0x261447388eb0b23 0x1a743a087470df2 0x167c3868693095a))) (q (q (w 0x1e76332865b1c6e 0x1644473848b11e1 0x1e7424c88eb0d26 0x199432d8e370b3e) (w 0x122e386872b1622 0x1b7419485af11f9 0x23ac47385ed0c36 0x1d1c1e483d70a2a)) (q (w 0x16ec763807311e2 0x1a9471888f911be 0x1a0402d8b61063e 0x15f42aa88f70cb6) (w 0x227c398870d0916 0x155460b80688917 0x240c3a888eb0afe 0xe4477340698916)))) (q (q (q (w 0x1d444758069147a 0x1552034c48b1206 0x155224cc55d068a 0x27ac1cc8ea70cbe) (w 0x18b42ee45919206 0x17762ce85c68b5f 0x1e76034874d1201 0x20cc37645918b22)) (q (w 0x23c20f2c88303ca 0x2bfc47386e91486 0x1e964f289fa8ddb 0xf8437688e3115a) (w 0x23dc2aa863f0f0e 0x1ca4324872b0f0a 0x164400c849911fa 0x24043ce89030186))) (q (q (w 0xe443c3449980d2 0x1a603489010932 0x214224cc3970db1 0x1d6c03445558aca) (w 0x164463988ea8b23 0x89625082248ddb 0x1e1e1c9879116c9 0xe4c16082691875)) (q (w 0x1d3c03442c18cda 0x1eee38689030f5b 0x154c36c8ce319a1 0xe4471283451c6e) (w 0xf323dec7bb147a 0xf3603486931092 0x2a1447188ad0229 0x1eb448187410ce2))))) (q (q (q (q (w 0xf3448086670032 0x15dc2a888f70dbe 0x1ca43248a3d07c2 0x1bb447387bb0722) (w 0x78c2fa411591fa 0xa8c3c48cf91b1a 0x1404282832d03b2 0xb7c41086d911c6)) (q (w 0x1e040c2887501da 0x240c3a087430282 0x1ba436d86210f5a 0x18fc37688e700d2) (w 0x64394865b1202 0xe447128e370f22 0x28f2076c8fd0f76 0x1d5c48041418f76))) (q (q (w 0x1eb44818313079b 0x1eec03487bd022a 0x4563dd8a3d0aa2 0x3b471b83910689) (w 0xcb40564501822a 0x14043348a64815b 0x3b608a814101da 0x303c47e8f0f0799)) (q (w 0x2a041c887bb00d2 0x187419687031106 0x23a208ac0ed0dc2 0xe7c1df88a105a2) (w 0x366c37b835f11f2 0xe443dd80691e1e 0x1e9c480414181da 0x19c40a089030cee)))) (q (q (q (w 0x6432486128283 0x24044748bbb0e52 0xcb43dd86770396 0x23dc0548ebc86bf) (w 0x3afc00c878705f6 0x1bdc324856511f2 0xd7c4818b6311aa 0x2bc408a814111fa)) (q (w 0x220c4428a7b14c6 0x1b441c887bb0e06 0x187419680ed0dc2 0x23dc37e88fc822b) (w 0xe4408a86dd0db6 0x4544988068822b 0x4542c888ea822b 0x50626d89da822b))) (q (q (w 0x4c18382710c45 0x3de3e480f901ee 0xc1e5c180151a25 0x24f437b85a317a1) (w 0x32c06a8431141a 0x14418785ff073e 0x5044418a7b1502 0x1ba436385cf1442)) (q (w 0x5060f6861d065a 0x340a1afc02b13a9 0x61c29a84db170e 0x254c1fe8435123e) (w 0x18c431183931016 0xa8c14e82af0032 0x1ac446889c1052a 0x354028839f0bae)))))) (q (q (q (q (q (w 0xcb4363830f01a2 0x27da14ec6e903da 0x222c51d8a0313aa 0x283414e83070eee) (w 0x1ba4716830f01aa 0x27040f6861d065a 0x10c42eb86c711a2 0x14844ea8a0c853b)) (q (w 0x28ec3818a0313ee 0x10c414e8a7b1106 0x1ac430e832d0dd2 0xc3c06a8a0c853b) (w 0x218c1cf87e7127a 0x17fc6848a210186 0x1ba4363829d0e9a 0xa760f6861d065a))) (q (q (w 0x148418786b50e05 0x218c3f386e901aa 0x29e2157ca811106 0x1054231c39108c6) (w 0xabc50684bf0a6e 0x220c51d8a030afa 0x269414e85991502 0x7b430e832d0dd2)) (q (w 0x1e14657429d8d26 0x14d44cc813d0726 0x33e405680190e9a 0xcb414e86db0b9e) (w 0xea09ec7570eb2 0x1db440e863b016a 0x35dc3be80f707de 0x34400f8c0f1522)))) (q (q (q (w 0x2a040f68a7b0f2e 0x1db4009819a8077 0x2d6404880d0eca 0x1aac1c98855095d) (w 0x322403a82ab134a 0x10d44ad803b0032 0xc1c14a8271016a 0x3442eb85d5143e)) (q (w 0x303c2ff801f01aa 0x35dc3cb8ec30b32 0x1df43e48a631c5a 0x223c4428a7b1502) (w 0x187419686e91106 0xee299813d03da 0x23545b185770a31 0x1d3c05ac9a51442))) (q (q (w 0x28ec0c08a030eb6 0x187419686e90076 0x1d2c637403b827a 0xabc2be8a0d0f46) (w 0x1b6c5488a0310c6 0xcb43748a3b0e06 0x26320cdc1ed0c3a 0x50452b829d8bf2)) (q (w 0xe7c2cc8a91134a 0xcb430e8a7b1aee 0x2a04607813d03da 0x280a09ec1150076) (w 0x4f40338e0d0382 0x32c06a8431141a 0x35dc3cb8c0f0bfe 0x1ba417f8a7b1502))))) (q (q (q (q (w 0xec0f6861d065a 0xe64397413d822a 0x17840ec86490032 0x15f420a84111602) (w 0x253c2e786db0c3a 0x66c29a89db109e 0x4f444181150076 0x4f44418a3b02ce)) (q (w 0x45430e832d0dd2 0x143c65689de8077 0x4f629a8caf0afa 0x2a044458a910e05) (w 0xcb437487c10eee 0x256c4dd41418c3a 0x29ec54087970bda 0x277c4e48a3b1106))) (q (q (w 0x187419686e9140e 0x50401d811503da 0x135c0598c8c8337 0x1b14531816700ce) (w 0x1ba438180ad110a 0x7062b2861d065a 0x1ca40e086dd02cd 0x143c0cd8661137a)) (q (w 0x4f608a803b027a 0x14642ce88bb10f5 0x32b450885370bda 0x4f4015857d0a1e) (w 0x4f601d85db05fe 0x2e0c1518b210031 0x28520cdc1ed065a 0x66c01589d713aa)))) (q (q (q (w 0x70651d81668337 0x50401d819b15d1 0x259a0cdc13d022a 0x253c01589d50e9a) (w 0x4540cd813d195e 0x17e02f87da827b 0x1f407d801303c1 0x17c1f380fa80fb)) (q (w 0x187c4ad807d01ee 0x1df40f6861d065a 0x9c4068801f0f92 0xbc0098cc480fb) (w 0x202440687650eda 0x3443be807d086a 0x1f2400f830704e2 0x4e196861d03da))) (q (q (w 0xabc3cb8a911471 0xcb437480d50a42 0x4a03ec1ed0c3a 0x35dc01d85db0eae) (w 0x223c71685990bae 0x1f409e85330bfe 0x1e5c08a86e91d86 0x2a040f6861d14f6)) (q (w 0x128a009c32d1106 0xe44dd805f17be 0x1014201844a80bf 0x2e0c138805f12b6) (w 0x17e06881ed0072 0x19843d380290e51 0x17c4ef80f78a1e 0x1f5c4578b7b061e))))))))) (q (q (q (q (q (q (q (q (w 0x1d5c43188610fce 0x70435a8a910eb6 0x14cc0a08013163e 0x45401d807d027a) (w 0x187419686e905fe 0x15844d4401383da 0x1b7401dc16701ee 0x17c05a8a0280bf)) (q (w 0x1b6c3ad87570e9e 0xcb437487030dba 0xd6202fc0130c3a 0xfe455881a11032) (w 0xe4446a834907f6 0x3004719407d8e1a 0x1e8c712872917c6 0xe844c6838505ba))) (q (q (w 0x4c386807d134a 0x2a046bb839f181e 0x220c53d832d0c3a 0x2da44c640b580be) (w 0x288470681cb134a 0x2a4400982ff016a 0x18745408d77181e 0x17c4418a7b065a)) (q (w 0x2b7c20585f2816b 0x279a07bc3491576 0x4c03e80f70cc2 0xcb430e8d77073e) (w 0x220c54080b514f6 0x1d5c5a040f780be 0x395c63f8866822b 0x31426a899e827b)))) (q (q (q (w 0x17cc17d84110152 0x1cb42b2813d05be 0x4c07b850f022a 0x2a04607888514c6) (w 0x3de05a805f1106 0x267c646856d1975 0x298c1c88029022a 0x18746078a91110a)) (q (w 0x220c54085990d8a 0x1d6c07b80b500be 0x2d61c88ea480bf 0x4564d580f78692) (w 0x45437b802b0a19 0x17c3ad85130026 0x269209ec4bf0e9e 0x20ac105419b853a))) (q (q (w 0xb441cf86f70e1a 0xc3c1848115059e 0x7b42ff88630fce 0x87c00b8b00822b) (w 0x66c3e48af103b6 0xb4c1cf886310ba 0xc3c184879705a2 0x7b430e832d0dd2)) (q (w 0x276a0d0c7570eb6 0x6843f187b1181e 0x8c20284351012 0x1ba409e80cb022a) (w 0x14bc009861d065a 0x1d3c02f875b0a36 0xec02f8525011a 0x1d6c02f85250026))))) (q (q (q (q (w 0x14bc28d89d70eae 0x167c61e405f80be 0xf7c099865b0cca 0x4d4506408d8a7a) (w 0x45632486610cce 0xe144d08a491311 0x303c43187e716c6 0x4f42f68a0c827b)) (q (w 0x27fc36e8115065a 0x4c02f80c3011a 0x27fc36e81150e52 0x17c0618013011a) (w 0x2b428b8166811b 0x276a09ec6db0b9e 0x220c54085ff0866 0x280c36e85170e06))) (q (q (w 0x7b430e832d0dd2 0x32ea0d0c05f07be 0x145c381888514c6 0x1ba40b386dd096a) (w 0x30c1ef861d065a 0x70602f89bd0aca 0x76e2198d6d0ce9 0xf7c09e81c10341)) (q (w 0x276a09ec05f0186 0xcb437481db150a 0x198432481ed0c3a 0x14620d0c6670032) (w 0x1b7436d81670f32 0x4c046813d0342 0x19841ef408d80be 0x1b6c0b38a21027b)))) (q (q (q (w 0x28820d0c0c30dba 0x19243308667026a 0x1ba40ed89e0826b 0x6840f6861d065a) (w 0x23602f808d1426 0x295c1cf83ab0335 0x15f43f389bd16f6 0x1b6c548816710c6)) (q (w 0x187419686b50dba 0x276a0cdc05f03da 0x26620e0ca0d03b6 0x1d443d389a103b6) (w 0x187419686e90382 0x216c0b341c183da 0x76c28b89991302 0x268424e898883c3))) (q (q (w 0xcb437481e1022a 0x1d4400981ed0c3a 0x2b443187e714ae 0x66c0e085cf181e) (w 0x23604681ed065a 0x4a08ac3451315 0xd142ab419b8ac2 0xe146da87a31e12)) (q (w 0x2dec524839f1322 0x1b1c2e78a7b143e 0x145c38180ad1106 0x187419686e90dba) (w 0x24c1d083248383 0x1c9c4c886490a32 0x3144e38d490f46 0x704503853d0afa)))))) (q (q (q (q (q (w 0x234508819b1352 0x62046c05f0026 0x33cc00c419b966a 0x7861a484008383) (w 0x27ac3958575184d 0xe4c0f0420b8732 0x82c4d541e1836e 0xa8c00c80c303c2)) (q (w 0x1d6402f8013052a 0x7a20f0c08d0e9a 0x7a603683c90ab6 0x1e5a138ce990025) (w 0x29ec54085ff09ee 0xcb437487c10282 0x49a0a0c1ed0c3a 0xdea04bc125012e))) (q (q (w 0x2a046bb829d873e 0x187419687c114f6 0x17c04687591342 0xa7402842ab8026) (w 0x2b4381888314f6 0x7b430e832d0dd2 0x1d644d0805f0026 0xe4c420429d811a)) (q (w 0x27fa0f4c06303d2 0x144c29e829d0dba 0xb40f480f3024a 0x268450982ab0442) (w 0x1874196821105fe 0x1a4c02f801303da 0x784046874d0eb2 0x155446a429d84e2)))) (q (q (q (w 0x47429e80a902ce 0xbfc0f480f3024a 0x1a4c02f80130422 0x8840168271011a) (w 0x7b4196829d0282 0x27820f4c1e10c3a 0x1ba429e81671ade 0x4c0f6861d065a)) (q (w 0xaae046874d00be 0xffc1fd83930ab5 0xaac09280f30306 0x4c10882ff03d2) (w 0xb4138808d0d26 0xcb414e81410442 0x7a60f0861d03da 0x11b436881cf08d1))) (q (q (w 0x8343a38745051a 0x3cc03681830b4e 0xa366b78998841b 0x834092853d133e) (w 0x88401681e91356 0x1ba417f829d0282 0x7b430e832d0422 0x1d64349805f0026)) (q (w 0x2343a680c303c2 0x1ba414641e984e2 0x17c0f481b71342 0xcb404687590026) (w 0x1a106c61d03da 0xb4106899f0a7a 0x6dc4d081410442 0xcb417f827103d2))))) (q (q (q (q (w 0x17c00981ed0c3a 0x1e04681e10eb2 0x32320f4c0290f09 0x1ca43fb8425035e) (w 0x1ec34d86490caa 0x1dbc3c188070476 0x1ecc18780d70eca 0x22144458a7b14c6)) (q (w 0x1c0c36385d51106 0x1b7428b81db015a 0x189465981e9133e 0x26ac105801914e6) (w 0x4c07a8211132a 0x1ba400e875900be 0x884046874d0186 0xcb40a08015043a))) (q (q (w 0xd240f6861d03c2 0x268200ec0070026 0x1d64003801d0692 0x3a82003c013011a) (w 0x761a4874d0722 0x157c41585ab1301 0x59c29489df13c2 0xd2402f81b707c2)) (q (w 0x7436d85cf015a 0x1c2ed842b0026 0x304200ec01300be 0xe7c4378bc90196) (w 0x84417f87ef048a 0x3042046c349036e 0x23416482b901c6 0xd240db853b0422)))) (q (q (q (w 0x1d340cb89f6811b 0xcb400e808d0ac2 0x76003805f0026 0x1d340968b671325) (w 0xae43b285610f1a 0x32c07180a91012 0x49409384350cc6 0x54016844513da)) (q (w 0xd2427a82950442 0xa8400a408d8046 0x21144238a6f06da 0x175c0468a4e815b) (w 0x17fc38186c70d8a 0x220c7618a910b32 0x1f8c53d87770f62 0x6dc1a4801d0fbe))) (q (q (w 0x7b430e832d0dd2 0x4c02f80070a76 0x1f3400a8a6e803b 0x1ce44d58881047a) (w 0x7b411a80ad0b2e 0x17542eb84090d7e 0x226c097812b025a 0xb441aa8b7b0fc2)) (q (w 0x2364e18a20802b 0x2343a88b211349 0xcb437480150032 0x1c27a805f0c3a) (w 0x2cf200ac5cf003a 0x541ae40ad8742 0x289c4de8373164e 0x26ac04687590032))))))) (q (q (q (q (q (q (w 0x3424011805f1442 0x1ddc3ef87ed0c3a 0x740568b7b0fc6 0x173c35f82d1065a) (w 0xec5ca8998802b 0x543a68751134a 0x29ec44180130b9e 0xcb400e80ad16f6)) (q (w 0x24442ae401585a2 0x8e3a889a5068a 0x26ac04683730031 0x541ad83710046) (w 0x1ec42cc8c0f0d7e 0x2dec3ef87e30fda 0x17c19682d1015a 0x3c2c5134015803a))) (q (q (w 0x264c00e89ab0eb2 0x4d47834023802a 0x1b6c3ac8a270e26 0x26ac4c980231442) (w 0x2442011c015003a 0x20ac3d187130f3e 0x1d343a889a912fa 0x17c00e80150046)) (q (w 0x32c0158508802b 0x8e2d1801d9792 0x14a431f85ed13b5 0x37645ea81671e42) (w 0x17fc381843113aa 0x29ec3d888831522 0x187419686e90fc6 0x171c026847f03da)))) (q (q (q (w 0x1bdc3a08293139e 0x14ec00a85a3127a 0x8c02f8013000e 0xcb4386893d073e) (w 0x1c00a80130a76 0xe7c00e402380be 0x218c3f3870d127a 0x542d18023181e)) (q (w 0x17c003853b065a 0x31415240078026 0x238406a891a8027 0x76150854a802b) (w 0x8e3868b7307bd 0x1a00ec2a30039 0x14496403b8cee 0x19ec34c405f92ca))) (q (q (w 0x1c3c632408d886a 0x49e1ca8ddb0e52 0x2e8a097c4a50031 0x13f209ac8211dda) (w 0x2ac25e80951076 0x329204ac2d9025a 0x2084121412d8e22 0xb6c6dc41418722)) (q (w 0x76e55d8f00832f 0x332417c41e18736 0x7861a581e083d3 0x332a105c751144d) (w 0x24040338a07018e 0x7861cd89a903c2 0x49a052c0a50ce9 0x49e1ca812d0126))))) (q (q (q (q (w 0x2982096c34703c1 0xe3c0968abb1d6a 0x1d444d4412d83c2 0x1c3437c849883c3) (w 0x7860f082db144e 0x2092106c53715c5 0x284419883c102fe 0x277c54c8535041a)) (q (w 0x326c2cf887b0982 0xe84168833501ea 0x15f4588899112f2 0x220c58c89de841b) (w 0x1ba419a83e514f6 0x12fc0e442218db6 0x287c1108a110a6e 0x1d44513870d041a))) (q (q (w 0x26a44c881e112f2 0x1320e4c3a91202 0x15fc4d181e18962 0x168c49e869114b6) (w 0x2844002853b0dee 0x8ee58e84908443 0x287c0a480a903d1 0xca45748e9913be)) (q (w 0x88428b86e712f2 0x24043a88a27136a 0x72450389a900ce 0x262c265815683d3) (w 0x43404585cd0222 0x94452881f91606 0x25b437c82ff10d2 0x2f5c0cb89cf05b6)))) (q (q (q (w 0x65c4b689cf0082 0x88427a81e905b6 0x1d444808a27136a 0x26a40e48a0700ce) (w 0x1b6c68687028117 0x83453d8a1f1106 0x289c508852107ca 0x281c2be82a50ea2)) (q (w 0x24044bc80670dd2 0xc8c1a5833d05e6 0x22e4d489910116 0x2404086c34b03b5) (w 0x1c343c28a0700ce 0x1d6c4d4808b0416 0x2c4c00c408b9352 0x726639897882af))) (q (q (w 0x2cc2c341db8116 0xd1c1c887a483d3 0x886149846c841b 0x26ca0a0c1410115) (w 0x111c26a86490aca 0x2c6420b888514c6 0x248c059852d0dba 0x1c3c4c5412d825a)) (q (w 0x277a11ec7290e5e 0x22c3748a1f025a 0x504480832f140e 0x4b6045838d03b6) (w 0x1c2444e84730ed5 0x11941ad875f0d82 0xb441d6830b04ea 0x22c09a812c8283)))))) (q (q (q (q (q (w 0x22c1c2810c8117 0x4b61e78878821b 0x4d604583571351 0x19c3ad8651140d) (w 0x24040458713026a 0x594318408b821a 0x2f24150829714de 0x256c5c18ba903ae)) (q (w 0x4360f680390c3e 0x21fc39b8171076d 0x1b1c16885fd086a 0x9f43fa880900ce) (w 0x188c1508276826b 0x9f409a830f01a2 0x7b471681d70eca 0x35421a40d183a2))) (q (q (w 0x34402883090bfa 0x75c0e887651012 0x4d2028c1ed1c5a 0x1ae45e4830f05a6) (w 0x87c4588cdb005e 0x14b436e810d00a2 0x1df45408833000e 0x29ec716888f0f92)) (q (w 0x7b430e8a3b1106 0x9fa017c3370dd2 0x336c14b81eb04f2 0x31cc4d440519502) (w 0xd465340d180ce 0x1d3c08a8a3c821b 0x143c1c88607144e 0xbd475a8eb8826b)))) (q (q (q (w 0xe4407a8abb05fa 0x59650380671352 0xbbc36c809d001d 0xe44665409d8a1e) (w 0x3a220b8c0671352 0x5c404e8c4b0536 0x4d4287816501ea 0x27650380671352)) (q (w 0x26a41c882990bc5 0x277a09acaf100ce 0x1ba404e8a1f0e42 0xcdc50380d112f2) (w 0x596324808b1286 0x49c2ba85271245 0x5940ec8093147a 0x287c03389a90dba))) (q (q (w 0x301c51d888514c6 0x3444bc86e9013a 0x22c4a18337140e 0x178420b89de82cb) (w 0x1b7432481650d8a 0x28ec50f888515e2 0x25e4374809d180e 0x250c19b8a0701a2)) (q (w 0x26a41c887290116 0x277a0b2ca0700ce 0x125c40484391816 0x18ac1d880350d2a) (w 0x1c4c237899105a2 0x29ec3b387d702ca 0x28ec4418885111a 0x1ba404e8a1f180e))))) (q (q (q (q (w 0x272446c80d112f2 0x250c19b8a070a5a 0x62c0e440358116 0x26a4389846f1322) (w 0x28ec4418a7b00ce 0x281c01a86e50c3a 0x2760458943066e 0x4043178059060d)) (q (w 0x19e44c88b350152 0x1f243be861d0396 0x2a046228007111e 0x23644e48a6f0032) (w 0x220c53d81ed1c5a 0x22c4a183370dca 0x18c40598ca280b3 0x49c5c48c811246))) (q (q (w 0x1645138b630786 0x4d471681d314de 0x3444bc81ed005e 0x272446c85cf0ece) (w 0x19c4d4852d0dba 0x1df44418a7b110a 0x1b9430e8a3b111e 0x1660458943066e)) (q (w 0x23640178ad70031 0x287c04589431392 0xd404e80590392 0x281c03389a90722) (w 0x197424789d0806b 0x289c37c85ed0a32 0x26a428782db0ea2 0xd44808a1f0ac2)))) (q (q (q (w 0xe1408a8ae480b3 0x34637b878a813b 0x1c0c28b8a110416 0x26445248a7b1106) (w 0x1b9430e86dd013a 0x1c33883330a1e 0x287c3ad808b1286 0x15844d4805912f2)) (q (w 0x16601a8901140e 0x11d42b387630079 0x39cc580821f1162 0x76466f8ebf0152) (w 0xd244e48efd05ee 0x1f240f683911202 0x2bc473b8a63111e 0x1b741968703110a))) (q (q (w 0x18742e786e50a4a 0x90a04ec08b1286 0xe44480809d05be 0x1d6c4d4409d8392) (w 0xd4503809d0203 0x34bc309409d80b2 0x15d431f809301a2 0x8f439586491316)) (q (w 0x277a08ac08b1286 0xe6400c81d90482 0x1d441998a27022a 0x22c4a18a07136a) (w 0x25e2093c09d00b2 0x1c3455b8115065a 0x277a08ac08b1286 0xddc46b80a9029e)))))))) (q (q (q (q (q (w 0x264166899110de 0x248c31a865f0126 0x38942b2898b0aea 0x272446c8a3d0386) (w 0xa1411e85db0116 0x4541bd81b70802 0xb3204cc3490722 0x1c7c6318c9f0952)) (q (w 0x45404c870f0e22 0x6dc11e8401050a 0x26a41a4839106f6 0x22c02c809d024e) (w 0x16601a8901140e 0x25e204cca4313bd 0x1c0c6c680b703ca 0x145c42887730e42))) (q (q (w 0x764508858b0dce 0x301c0688741054e 0x197431f85190126 0x15944c585751246) (w 0x8f439583750c92 0x26d436e89c911b2 0x250c2b089a90666 0x1a32049c6070116)) (q (w 0x1f544bc8b891866 0x223c3b98a7b1066 0x1c0c2c587211106 0x1464603874103b2) (w 0x1b742358b2d0c7e 0x181c4a18333136a 0x1b9c324808b054e 0x287a04ec517096a)))) (q (q (q (w 0x22c00c89430132 0x12c41c340998c92 0x167c412806d00c6 0x25e404c8c9b0cd2) (w 0x1a4450886e70c0e 0x3a04cc9a9136a 0x181c64d8ce304d6 0xd0c3b9400f85b6)) (q (w 0x301c33781d90902 0x6d4125800f143e 0xb6c19f86ad00ca 0x1a44508809d0132) (w 0xccc4da86dd0e4a 0x248c1b886071286 0xa9c1c289910736 0x22c04983990032))) (q (q (w 0x262a007c5611352 0xe640078b110012 0x15844d4820b0126 0x16401a8901140e) (w 0x135c3628c5a8013 0x402007ca6315e2 0x2401a89010a9a 0xd41c88100806b)) (q (w 0xafc00c40358012 0x24e15e801880b3 0x6204cc3890031 0x199c00c409d8cd6) (w 0x45633680188203 0x91a093c24d0495 0x9341244135849a 0x5c612682ca82cb))))) (q (q (q (w 0x19ba029c24d00a5 0x197c00c418b849a 0x15612680548387 0x620e4c2630031) (w 0x2c6c00c41d184ca 0x76e591801883af 0x2dba0f2c24d146d 0x30ec00c420b849a)) (q (w 0x8f61598018843f 0x62121c24d0559 0x34cc00c42458c32 0x9261268a72848f) (w 0x62125c24d05d1 0x1e4400c4263992a 0x13e027801884cb 0x62135cbbb0031))) (q (q (w 0x3aa400c427187ba 0x9de4f5801884eb 0x482134c2690031 0x93457c4121849a) (w 0x936126879284fb 0x6213fc3810031 0x133401a40198582 0x121424384ea851b)) (w 0xcac06a8be4852f 0x9963878264853b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,31133566489232894897692717),(1,14942159955973048942596),(2,100616656592982),(3,60480052191273),(4,131955623329888),(5,128657491853459),(6,128657491853475),(7,567610264020821997588389257824494290280468),(8,68623788893962735405804080137983565874),(9,990910129816936544),(10,7895909108656132816919),(12,132504910045228),(13,2353017036080757964170407656497157),(14,2555858464787174035735602555764742),(17,77077064740221028515184704),(18,990910679573102745),(19,20273079937896535517608671319817642009),(20,8449568158045404921911),(21,1630311),(23,255041340201673087950111580166),(26,16107864176),(29,572019281995685929),(30,9740205143287027277828),(31,9740205152083120300036),(33,10201727113),(34,824251101457096769),(38,999917878492004448),(39,75565907353110007013204012),(40,4605506797427230633339424310229253680219365412),(41,85771571798061),(42,112160656171053),(44,106114751537196),(45,1148550411902967904),(46,999920078052008032),(47,7084238822330750910504),(48,465541838833386192893560110034127875137621),(51,5704785945),(52,10201333784),(53,140203907735654),(55,128657693253660),(56,17047036030),(57,11678236816),(59,8412706206641659936915),(62,1148524020603494497),(63,126940162754778232313184264),(68,15302557780),(69,16107511920),(70,498232874737442811029871467561670750568494),(71,18777536190788711387962550160942465049),(72,93696104703966974746730515),(73,132503030800428),(74,2393542236974530723470984396062739),(75,7969822190145161552008),(76,12685107244),(77,968389930979385500),(78,15906676780),(79,117658147291287),(80,963870387829194903),(81,1126035158719455379),(82,631384482684733896932301660185),(83,11584834534455803985946),(86,1144019862696714295),(90,117110941876377),(92,11585001168741595570202),(94,9224362946984592326752),(97,2056318),(104,1148555359906619488),(105,255925562459845447475668252214355256617511153448386566),(109,7010587004609315913830),(111,999917878961709203),(112,9076770962400194248852),(115,1144042963044900990),(116,8892330561406831796320),(118,135252883472408),(119,963858841145106578),(120,963870386419859607),(121,963870386419851410),(123,14295769241),(125,84628054328766330044620820),(128,16175177772),(131,100066363891861),(133,9371770240545506443329),(134,732891937394493123879929847825),(136,1148538315462672480),(138,15906480172),(140,9261256434031359631513),(144,5172504729408351405383511922491437),(145,135255903748198),(147,1053944579064422445),(150,77075920911479125956698214),(151,15369469996),(152,1022575349041176426090307477523),(153,631424986791667973221951119456),(154,837765199679471661),(156,619035913036677177452637946002),(157,3791298205339090199059127659341176099041427476),(158,1126032413363445856),(160,1145926921029587634413651126509656208170293337482929730917724617826324),(164,619005686681007435400897560596),(167,9683596973184320242387442383595701802462825578502),(170,135253219131494),(171,12349489196),(172,58035412935928474223419536),(173,77078097627279823683764368),(174,107598567364772951415431209),(175,732894659248524229666949767173),(176,120960709206169),(177,968374535467466848),(178,1053937981793255469),(179,1736788),(180,19608465954859660468503673833521561625),(181,137454792843360),(182,67103352950441142543147160),(184,7084346957107299483693),(185,1085473624947957913),(190,824256599686299750),(192,113643380930293430313361433),(196,693273020434127527064704851988),(197,8855504637150434525229),(198,131951864848412),(202,1053963823067430996),(203,1148519072331587753),(204,334868425006089547084445215388860987023380),(205,12550570028),(206,102762974726249779869425684),(207,95668317429856),(208,1144046804959928416),(209,88521357598816),(210,106113677910112),(211,1144040212386529393),(213,88521223381088),(215,102762974721744530773147677),(216,106113677893728),(217,7121289991998519247001),(218,88520954880096),(219,106113677860960),(220,106113677795424),(222,5940563246247708852321),(223,292185284921710921637641297945),(224,1085473625417711660),(225,15906725932),(226,106115422937257),(227,124825206662251983023669283),(228,103915728494636),(229,38387674881308721003552809),(230,125359024177365),(232,103915728248876),(235,132505111175212),(237,10939957292),(239,1148550407003455590),(240,72543740504136157959946336),(242,1053944579265749037),(243,15237474508084322050083),(244,31435465902749821616496665),(247,7121145805333529427996),(249,7084410014100092207265),(250,102811921391717),(251,28318010459452523766274832325272410839485494902788),(253,92919941062758),(254,1286228),(255,8892159402078049992806),(256,100616656707686),(258,100616522457190),(259,100617059360870),(260,819750800968704162),(261,131403116462125),(262,140200685936736),(263,819750800901554279),(265,160632553081960117511931400151276110512169),(267,292185284589669533260483854356),(269,31435650370190558779121689),(271,132505916678188),(272,1080995317913477223),(274,19275915559573570128121376235560943661),(277,1148555360108003400),(278,103065427659189656555765810),(280,9408924945718724288665),(281,137453249200241),(285,567632531185912203596919477190765513515014),(286,106114751643692),(287,9408965510004562772064),(288,3800484189480675639332),(289,864753254150807593),(290,130306758959148),(291,12282175532),(292,8412580081103282741285),(293,77078097654304170830954541),(294,594280135746240852876858228781),(295,35667591683584768331816985),(296,12282306708),(300,68915892922440421361541148),(305,15369535532),(306,15772164140),(307,94904034426425971558465565),(308,8707858611021116997676),(309,16174768172),(310,135254628802747),(311,767558490066943363399410769942),(312,1144031415957962796),(314,1126020866880536620),(315,17114693676),(316,108203214755541699262930991),(318,1080994217999425581),(319,140203907309612),(323,9372031486712725766247),(324,100067035119783),(326,16107044949),(328,8892398125297182146588),(331,1067471873238515917),(332,16778756205),(333,16779010205),(334,2576083923406989910909086607769608),(338,990910129816895584),(339,1080956273908129837),(344,824250001542766694),(346,1315901876010552648484297580021708470518095940),(348,132504104607902),(349,12953559084),(362,103371385775223821027696713),(370,137453651894368),(371,137453249241184),(373,72543445203088799530090599),(392,6936804526958852669464),(393,1148555360108003430),(394,9408807860375689306208),(395,855785096552431766),(399,1148555360108118118),(403,140204511477943),(416,1126006017298899045),(418,15772459196),(425,881484945238682047069211500617),(427,12953542825),(431,1148536116774494304),(435,631424986016823653483358371992),(436,16175161537),(437,135255903486054),(439,12544240881519320178708),(445,106115624018016),(446,9076626847212990832787),(449,12550643860),(453,77072821421571695779962905),(459,1126017018992451753),(462,15495773987504701005869),(467,9224480053769379741874),(473,163424407381515613989675089924),(474,990897483754766380),(476,7121262953349800853532),(477,106115691405456),(478,1148548759816495200),(485,292188912178866189981889142840),(486,131951596675096),(488,140200551866512),(489,549710364511261551708943384731),(495,137454792908896),(497,11342651539),(498,11437373174605591011353),(500,9408965512753543831696),(501,9371513504575856648217),(502,132504104607788),(504,14832853105),(507,117110941622368),(515,68626567915889585532600275154972090441),(517,13221773458),(518,13355991186),(519,14161297554),(522,990910129817288800),(527,8412674679794597789792),(529,11953868503918762827780),(531,11953940565911115702276),(532,1053968221517553861),(534,15302492357),(535,71335036063469213077577868),(539,31240913380765589101129951235070679341565734862852),(541,1753287),(542,130855172620390),(543,1108016363505762406),(552,129206912032864),(553,139654151250046),(554,8892402629995717558369),(555,135254628515995),(556,7221379650771432484256134839115782),(557,139654083887169),(558,117111747002517),(561,72543666717164814279942337),(563,14698168466),(564,15771910290),(567,16845357141),(571,7221280614359363798183568682098724),(572,140204309135414),(573,126941195970631135958433804),(580,13134568225872584286281),(581,1148550406331957272),(584,69288220313027234383694908344546598918),(585,1053962173263904895),(586,1053963823470084124),(589,1532088),(590,15839273147),(593,812120101421584147895967424520),(595,132505178579040),(596,628940038920755726285538467936),(598,132505178087520),(599,114912656490593),(605,963886878691082305),(611,267898183939766524827427024594004150859299438960590864),(615,103367511472574634396368969),(616,1026904284635766849),(618,12544200349672429617172),(620,31133566489239492302782484),(622,3791284592382594393244929773927636009186541572),(624,35062649221489629466271800),(625,116012168552597),(626,128657491853511),(641,14967054535),(644,999917878962077846),(645,999917878962176150),(647,2056421),(648,95668317380752),(652,130306758541412),(657,250093207523047756379608817689),(664,99135754568056224639819793),(667,119311441764448),(669,119311441272928),(670,119311307055200),(671,7121298999747529728151),(673,119311374155873),(674,119311441272897),(676,10920801276951391404057),(678,1080970026058719344),(679,126941712488478997090025498),(686,15369732284),(693,1548332),(696,56494542842845254245630084828641853460),(697,121510733455456),(698,14832853088),(701,121510330736736),(702,14832803936),(703,14832738400),(704,14832345184),(706,8634103168720836526176),(708,8154442781860312612961),(711,13134536697924534247429),(713,16175038508),(714,8032096675049588280127517135863814),(717,12913288357382577635358),(718,122610245099616),(719,140202699612256),(720,122610244640864),(721,140202699579488),(722,122609976205408),(723,140202699120736),(726,1004422578033639521),(727,113643380997856222763360312),(728,1144036915530088606),(729,121502478008348),(732,122610379333728),(733,122610379268192),(734,122610378874976),(735,121510599204960),(736,121510598811744),(737,119311038685280),(738,999920078052524128),(739,999920078052130912),(740,999920077515260000),(741,139648782508177),(742,990910679237263456),(744,2211032737889233837254991509766148),(748,8117535780712035377248),(750,8117553799512282366048),(751,309054435489329930952084327940960844097060681967255556),(754,13134568226422339960868),(756,864794493890797632),(762,1067482318732836966),(763,64987621946024667106189460),(768,9076798001594171441248),(769,16577388646),(770,16577650790),(771,17114783846),(772,132507192090726),(773,140203773485158),(774,1080989266169634919),(777,32644797613786116519206953),(785,163424709612943488351884935172),(792,1783450743219552262),(795,62642262883220053145554774862628200513),(796,140203571978445),(798,1022572628662875835702933266454),(800,17614319690375003425671461013129576452),(801,1107991623957405862),(802,67401894552059272984338488),(805,7971868421699069449160649796501540),(806,32644797613785568709779494),(808,137453249192032),(812,14295720032),(817,206718655463452),(826,13872474017617045692472),(830,500956458844291995273170048441107347800110),(831,140203772993638),(834,132507191599206),(835,140203907399782),(837,1062966623739576416),(839,11275149415),(840,77078245363379593070977120),(843,49183728031182735686621860478933344292),(844,1612349146651205702),(854,77075810226508333615022182),(855,51509674088281491799233474916081860612),(865,292188911920602760251867332644),(868,1144031411796967488),(869,74357830065706170340933734),(885,68626385156295483456201211433240043545),(886,12282167320),(888,148379895306603288717191989463518229348356),(890,990911777406320684),(893,1004424227301081185),(896,1144009973669544089),(909,163424709428498565612926271492),(910,3894472737108643728621855209398297),(912,35667296630261778424987684),(913,257522056795314166894040481812),(931,140203706269886),(932,62870636635070971071570060),(937,12349366316),(938,137455464013971),(944,1765436344710070278),(946,14499438098204019703812),(947,1032473428561955796012945842181),(948,17047142519),(951,15089733908562725355524),(952,1769972933713297474),(954,13208332683068834390054),(955,3481897),(956,1085497816955486335),(957,277327586008310771481005129734),(958,3547417),(959,106115490005161),(962,137453249200224),(967,881488874063150915857012269092),(970,262470491963644309505084358662),(973,17046683688),(974,83571407323160),(976,7047484991408358826129),(977,1802427),(979,16175112385),(980,2393604140324573219754021453733961),(981,14610105065593773359110),(983,3547421),(985,3481969),(986,32039744327097051387052036),(987,137453383598263),(988,163424709428498568361369796612),(989,16845570072),(994,869295895366516764),(995,3088681),(996,3547433),(997,262473817026188621641226010630),(1000,547235391643645406485945745561),(1001,8892199941622461702240),(1002,3547437),(1003,3514697),(1004,484581366410975943123347069784183116185604),(1013,3383611),(1017,262470491963644302907209203716),(1021,13208332681419566948390),(1023,3547457),(1025,207996898847158477818741964804),(1026,3252549),(1034,137453047832678),(1036,131403519107230),(1037,864791192000061504),(1039,1825605051164074658084741137432582),(1040,12953395363),(1041,128657491853384),(1043,132505916776636),(1045,12684099642),(1047,3514709),(1049,3383639),(1054,92369849565224),(1061,3514721),(1062,89070912028700),(1064,3837337146331765342228),(1065,3449189),(1071,55617118570335098304102545),(1074,117658617004118),(1075,105563989098560),(1076,1148555354805780534),(1079,1144019321196298385),(1082,89070643593240),(1083,1144040207890120768),(1085,122060489269402),(1086,116559105376340),(1087,12617996332616766644249),(1091,26296534919090384597655577),(1092,267426484283635823224025587732),(1096,108863933456486),(1097,1053962173263904832),(1099,113648398512238774404448297),(1100,1053962173800874068),(1106,990909029164671124),(1108,117110941909145),(1110,101709120864280),(1113,986381238335062118),(1114,108863933407334),(1121,1022575349041176431039385059378),(1126,140202699579457),(1127,1148547110549250150),(1130,17114562753),(1131,12953510036),(1133,869280500257456156),(1143,1067470223769706644),(1145,74356870830507988501078160),(1149,702631366697082908),(1151,14362271847),(1160,1053963821725507680),(1162,9408839397670125191322),(1163,1053962173263609884),(1166,9224218816399528427548),(1168,628946385855136236521752100960),(1182,1148555358362910816),(1184,828762947690086502),(1191,14362542169),(1199,855784546461098086),(1205,8892330561403274535008),(1206,9408663734191557648528),(1209,67103500519891230627397728),(1211,1108016361559580774),(1215,89070240276505),(1217,6752301057431114416230),(1218,140200686117008),(1219,107603622308639078221652004),(1223,1080995318114664551),(1227,140200551833744),(1230,12819243169),(1233,77078245480477031673372816),(1235,140203907137638),(1239,1085497816955650132),(1240,89070643593305),(1241,15839494337),(1242,16845021249),(1243,107602810525747365972279332),(1246,16175112412),(1247,140201021456486),(1250,4624919286004033131535120814571565),(1251,1130524467246309524),(1253,106114550341728),(1255,95668317397088),(1257,4990022472863264961743147561582738),(1260,107603622263595385634988068),(1267,17047617633),(1268,1085473625686335648),(1271,77078097771412606093410400),(1272,132503030800542),(1274,106114684625056),(1275,139653278474340),(1277,869299194304995424),(1278,105564391800889),(1280,2150123604822501335320604474130436),(1287,117108861190209),(1291,140198605373559),(1298,1071965574308061286),(1300,16577429688),(1303,117110337847449),(1309,13872483025365921890329),(1310,16779018433),(1311,1974501),(1313,292186493995104488857432072233),(1317,120410819035284),(1318,1080992568262172784),(1320,9408663733092046102681),(1321,16779149505),(1323,11437553315291949621286),(1324,117110606282909),(1325,864796144299327633),(1327,124826092412252981700476978),(1329,3416405),(1332,1126018118638256230),(1333,122607426191521),(1334,3481957),(1335,14647012050793696116740),(1338,12282175636),(1339,13221945523),(1340,990910679573217442),(1341,3383607),(1344,3383655),(1345,287234733911822009344501006372),(1349,732891031327367254858969456648),(1353,9224480039473044013205),(1358,117110606282899),(1359,3449209),(1360,16510501051),(1362,14161477780),(1363,12550856857),(1364,117110606332051),(1366,534855083523274103454310801556),(1367,17114693820),(1369,609131183648982553635815882898),(1372,19607897943394122334557266076468690964),(1378,255046176864330879080394727460),(1380,101715093749800),(1381,8376927351593282970459234346778646),(1382,7859114700806403817619),(1384,267426182052135883570458206230),(1385,11678236689),(1388,15348222557861031116856),(1390,113643380997851275095253048),(1391,106115489800339),(1392,103366442295443),(1394,14765490363),(1395,1531271707766587412),(1396,1876180),(1397,990912329042010260),(1399,12953518258),(1400,3416421),(1401,1053963823135326272),(1406,2924885),(1409,9076626847213192241302),(1412,11437553315291949621270),(1413,117109935120537),(1416,17114693852),(1418,16778895557),(1420,113643380997849624888147993),(1423,113643380997851275766202393),(1437,1053963823135244342),(1444,94905178138069340432818202),(1450,1603340847884836900),(1451,1053963823134998552),(1452,105563586043932),(1453,85767880351772),(1456,140203907702992),(1457,17114693825),(1462,995382389537726610),(1464,631424986791672484516548386917),(1465,1067472971340054592),(1466,1085497268340342886),(1469,93695551328666912121307177),(1470,7932928714643804045465),(1471,972895731307806868),(1473,732891635790277062173288349721),(1474,3514649),(1482,1693410090444988472),(1486,8892398118148610981916),(1487,135805861069005),(1488,9224425999028509573298),(1489,12953395348),(1491,619040749920677880319677186196),(1493,102762421346442267177754644),(1496,8634067138275356352716),(1497,139650862661745),(1511,105565330546729),(1513,1067472971339661356),(1515,6789226065828122878088),(1516,103368729025237493704482901),(1517,7969822190145161576469),(1518,7121289990348714746001),(1520,14362787959),(1524,92366023991336),(1528,1126035160867070115),(1531,8191327264457341984921),(1534,7932955736791659724959),(1535,117657945448533),(1537,113643380997842478062567465),(1539,131956697014313),(1545,1053962173263855674),(1551,137455463973027),(1556,1067438881110786076),(1557,16845865108),(1558,102762974726248130400165907),(1559,1067481769177907300),(1560,138001662582937),(1561,742796666782169733297973993489),(1562,124825391170226766032961571),(1566,1053962173935091798),(1568,7221379648655332684584615657373716),(1575,13909259411126936436756),(1577,1053962173263822902),(1579,74356833941526190629372056),(1581,881448370804924729788666847273),(1583,19275996696640531701773554442528407620),(1585,1080992568060772464),(1588,381157128566432429790713034152267753922568),(1589,777463219122592087540249108499),(1590,16779018397),(1593,1581239),(1597,12349489173),(1598,1053962173263708200),(1600,93696104717478324525588505),(1601,75565981140069254185713692),(1602,12544308436063486500884),(1605,12683935772),(1606,12684099612),(1612,107598678076773038303813667),(1614,1540282755446382614),(1621,138002401067072),(1622,137455128584412),(1623,14227808281),(1624,89464347826477860678557704),(1627,1085488469428731944),(1633,13872483023715849142297),(1635,864746659497156672),(1639,1148555359906619582),(1641,32644834507274263938359332),(1642,1148553161084854494),(1647,107598678072269438676475945),(1648,15301681193),(1649,137455464046739),(1652,232759024658453856363122933785),(1655,7221379650771432515789579843346473),(1659,31435539689713472071057433),(1660,287236245069096510587331256361),(1664,1107986124788408470),(1665,693273020434064477219677478917),(1666,4381530368342878068671140659871889),(1670,16107995241),(1671,279805582444985181619504750612),(1674,59485062437015105915108400262820184068),(1675,132506520879230),(1677,990910679572963476),(1682,9076761955202013356184),(1684,12953469097),(1686,959368986084155450),(1688,1144036915530088609),(1690,19275996696640531701791573239889805380),(1692,31133566520765790011596820),(1695,7121289990348245041297),(1697,14698586300),(1698,990910679573217433),(1702,99136972084698533870510150),(1704,19608344260406572436250161416688418884),(1706,103367511432038939215175750),(1715,1112518866104737967),(1717,11745296521),(1722,2393611567964845834538164414775332),(1732,100066832949305),(1734,2393611566755329507414853835604004),(1737,9224371956933029175443),(1744,15772459204),(1753,1466422),(1754,12752216218),(1771,102762421346442267177754649),(1777,841834289289466077568756686868),(1781,1144042962843959422),(1784,7969822194543208087700),(1789,19275915537287626663686616996913922116),(1791,1144003376062832766),(1794,129757070663806),(1799,1085497816955404342),(1801,819747494983811097),(1805,881516070650823149021578207252),(1806,132507124736176),(1810,16778895548),(1816,132507124990097),(1817,1053967671761666148),(1822,116558433886297),(1829,3387454592721786398483201567039524),(1835,864780199165861952),(1836,12618104422856315822087),(1841,65289927187904619238072468),(1844,972878135094829192),(1845,15302557813),(1847,113945095817803035383988232),(1848,102766479864342707608158293),(1849,13134545706773861965860),(1851,107598235323386772274356229),(1853,1085497816955289640),(1854,13208400238713586335751),(1858,124523639479311455545344068),(1859,92365487022120),(1861,15302287460),(1863,105559626555456),(1865,8412706208291262996684),(1868,12349284499),(1872,1144017671794401406),(1875,17114562748),(1879,1053963821725753408),(1880,732891031327407791653662302216),(1886,1531274456680013844),(1887,107598678076772488548032553),(1888,12618036868861838139465),(1890,15301681255),(1892,841834289289466077568756719645),(1898,138002400772124),(1906,1026939476591968404),(1915,9224448517025102741558),(1926,8892398116500149600284),(1928,94905362591999278646140963),(1936,9224480051020600803506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa862ba857f18f9 0x3a12151c4d11349 0x12d42e78417080e 0xab64bf88748557) (w 0x32ac39442af8016 0x19c47342b397a6 0x135a15ec96512de 0x224a15fc4b9015e)) (q (w 0x38941a282c18aea 0xe2c4cc42cb8e56 0x1ba41978168859b 0xb3e2bf8b1082d3) (w 0xc3f442d38cd2 0x2cc05b80af0672 0xabe00682ae85d3 0x31f2177c08b1285))) (q (q (w 0x45c2e642f38b3e 0x381431c82ae822f 0x5cc0d942fb8e62 0xb241dd430787f6) (w 0x9ba0d9c3070366 0x34c42e640d981b2 0x10b422f84a701d2 0xfac50440e989d6)) (q (w 0x9be03889450d26 0xc1e061856b0f09 0x8e43b8430984de 0xe941d187610096) (w 0xfcc619826104b6 0xc9614f87ff0faa 0x2f44bd88871425 0xc9442c8ebf13b2)))) (q (q (q (w 0x37ac14f85470982 0x196c1b889ab03b2 0x28f451086490cca 0x4f41ef87851326) (w 0x30c32881a10afa 0x251419b89cd11ba 0x114c492826f00e2 0x235c4bd413d8612)) (q (w 0x3ac4054871b1356 0xe407d85490206 0xcdc314810d139a 0x40e038894503b2) (w 0x1da43ad88d71355 0x1c44a283370302 0x33c05580fe8343 0x1ddc44581a084df))) (q (q (w 0x278407d81030152 0x1c44a283371a06 0x114c492813d0a66 0x284c6d98a6881f7) (w 0x225c37386e90186 0x3ec5c2888d0302 0x1a4c36d83eb1412 0x14cc0388945066e)) (q (w 0x1d6c43b40fb827a 0x3ec510813d0d26 0xfac1388a0881f7 0x1c44a286930ad6) (w 0xb8454e40fb81f6 0x64c0c886c88207 0x3ee07d8453124a 0x3ec50483eb0f35))))) (q (q (q (q (w 0x1d3c2be40fb8d26 0x31f41a38156827b 0x30c09e859282af 0x4f6080856b0e52) (w 0x9a20abc01902ad 0x55c49684930126 0x1c4406186d50b26 0x4f404489b50e1e)) (q (w 0x4042b58729025e 0xa8c38e890c8127 0x8444fe89111d5e 0x31cc629415781ea) (w 0x18a438188830dd6 0x1b8c36e852d066e 0x304c719800d0016 0x1b342c981570032))) (q (q (w 0x26d438787110186 0x1ca4097813d0112 0x22604981010ad6 0xd2461887d10381) (w 0x1b342c9801901da 0x4042b587290e22 0xbda00cc089027a 0x2262b587531cae)) (q (w 0x1c3c00c874f1221 0x164c2b587290186 0xa4c4e740198202 0xcb434b8b548127) (w 0x24426b412f800e 0x151c2ba87f30a4a 0x178448b8d15083a 0x4540e185650912)))) (q (q (q (w 0x74c13b88d50c92 0x298c5788e77025e 0x221453d8a810f92 0x24943398883111e) (w 0xec0038cf90cc6 0x31cc48481ed065a 0x1b9436e890f1146 0xee48f85cf0c1e)) (q (w 0x96448283571215 0x242201dc03b120a 0x242c36e81cb18e6 0x5403e837a8123) (w 0x2dec187839f199e 0x198c338888314f6 0x7b4196800705a2 0x24942378c731212))) (q (q (w 0x2d6c48586e50122 0x1c3c0de8494802b 0x1ca443781790e22 0xd1c64689f507f2) (w 0x236c48282c507c2 0x2d8c01d8923002a 0x246244891280fb 0x2bc448f807d0c92)) (q (w 0x24240f78663110a 0x199476a4015802a 0x546468a3d0e5e 0x31cc01d892307c2) (w 0xd1c3098904802b 0x15d424d85250646 0x9ac324865b122e 0x247c3d1849d1c4a)))))) (q (q (q (q (q (w 0x1c4c1bf803b1246 0xfc448b4015802a 0x15741a28e251246 0x143c1f08c8d0f4e) (w 0x167c48b4015802a 0x1f600a8b588077 0x63208ac33f17ad 0x10408a88690462)) (q (w 0x26d40cb896d139e 0x19c470833f05b6 0x4be4848015121a 0x175453a80a90ae1) (w 0x246c25a84e1080e 0x244c0158529062a 0x198c441888514c6 0x4bc482861d0666))) (q (q (w 0x1b7448486f900fa 0x24944da806711c2 0x1f600a890d0ea2 0x244a097c3851239) (w 0x246c5b885170c6e 0x17b402d8681123e 0x15fc48b87591246 0x26d437287270aea)) (q (w 0x249403e83290cc6 0x4f600a890d0ea2 0x2bc434980911851 0x1f41948663110a) (w 0x4f43248015121a 0x2461c2831080fb 0x54486807d0319 0x23841a5809080fb)))) (q (q (q (w 0x1d6c03e409180ce 0x4ba00ac015121a 0x2a9c470407d8eb6 0x38942a88f0c827b) (w 0x55e1898ea70e52 0x26d43a88925031a 0x290c4894197802a 0x344484890517c2)) (q (w 0x233c0e1891f04b2 0x15d424a83450c7e 0x192400a870d0eae 0x55c557872b1246) (w 0x24920d0c0150e1a 0x243448581a10e9a 0x31cc48641bd832e 0x1ca20e1c1970383))) (q (q (w 0xfb408082691daa 0x20402141d3843e 0xb141a3822f13ea 0x1ee210fc90511b6) (w 0x3204066810d0ece 0x3360ec86290a5a 0x244a086c74f036d 0x49405485131882)) (q (w 0xa54111802d023a 0x23841a4810d0802 0x87c31481d9019a 0x2c2452b80cb03c6) (w 0x29ec3e48a6315e2 0x198c441888f110a 0x1e9c48f86e3121e 0x24940e981c31212))))) (q (q (q (q (w 0x6f4491890b0342 0xee2066c197121a 0x70c48480cd065a 0x179a066c197121a) (w 0x43635f870b0c82 0x6320cbc7091185 0x76448f818d947e 0x32320d0cc8b191a)) (q (w 0xc4c49141bd831a 0x246c64e87590b16 0x78c6808b7d0196 0x6f448f8629043a) (w 0x26d4645829f0342 0x543a889250c0e 0x223c3e488831066 0x238419f82db0cc6))) (q (q (w 0x6860668c8d00ce 0x1b9c42680610241 0x1407280dd0a2e 0x684482817d0402) (w 0xb6c19f86ad00ca 0x19c4708c8b002a 0x3346468751124a 0x18633188831066)) (q (w 0xc2c49181e3134d 0x1ba41d082d10eb2 0x220c53d80611212 0x249448580150cc6) (w 0x1860668c8d0ea2 0x29440e7860b03c9 0xb6c1be884d06d6 0xca448289090402)))) (q (q (q (w 0x181c03083230666 0x19c3a888e1124a 0x540668c8d1916 0x3363a8892480c3) (w 0x540e2812d121a 0x48603082e30646 0x48448283370279 0x7bc486412180c2)) (q (w 0x4844848329065a 0x24341ab89048243 0xd44482809100c2 0xefc125409180c2) (w 0x38942a98916825b 0xe1438987a3068a 0x4b403e890c8343 0x181c0308713070a))) (q (q (w 0x120c271407d802a 0x320c0cd82631542 0x1c4c303807d0132 0x1f648f801500c2) (w 0x246c30281a11541 0x247c03e892511f6 0x244a03ec061002a 0x4bc2b2852519de)) (q (w 0x18438987a303ea 0x198c4428af114c6 0x1f603e80910242 0x181449288fb1235) (w 0x10c434340918c0e 0x2494189858b09f2 0x1c4c28b84b511f6 0x198c441883300c2))))))) (q (q (q (q (q (q (w 0x1f449186e90242 0xe140ab4099802a 0x1f449180610e26 0x26c550407d802a) (w 0x24943a8890d06fe 0x24404c891b00fa 0x4f200ac061002a 0x54484806100ce)) (q (w 0x5600a89090382 0x199432d803b0625 0x1d4406183df124a 0x248c00a89190eb6) (w 0x243201dc90d0eb2 0x196c1484061831a 0x1be43a0407d9622 0x2941e589090ce2))) (q (q (w 0x14f44708913066a 0x1f448d859f0266 0x16cc3868b1106be 0x5448c87591246) (w 0xec2e786e5121a 0x1d6c030891f0db6 0xee48680cd121a 0x1c3c76a806f104d)) (q (w 0x1ba030c0151232 0x184394872b0cb6 0xf8464680151232 0x6e44b540618076) (w 0x1843a6892280df 0x3234386823280fb 0x184491803b07c2 0x1f449280151232)))) (q (q (q (w 0xee11e83fc802b 0x9d203ec26b0031 0x37fc0cd40918afe 0x13e16e8575009e) (w 0xaec04cc3491d41 0x29632d8ba68137 0x30c1ef8d1b0cca 0x116c3ad857d0a7a)) (q (w 0x62066ca09018a 0x18422c86490476 0x273446e845b08a6 0x22145788a6308de) (w 0x1da406685291806 0x251419989e10216 0x18651086db00e2 0x114c00a829908b1))) (q (q (w 0x278451089cd11ba 0xe145788a6308de 0x5405483828243 0x1cb2096c4591c36) (w 0x1d740968649009e 0xe140908a2702ba 0x22145318af100c2 0x334294846f1806)) (q (w 0x273446e810b0ed2 0x278451086290db6 0x13e03889450666 0x13c48180fb08b5) (w 0x279c0618784809f 0x13c4d5839101f6 0x184454890280c3 0x13c4d583911412))))) (q (q (q (q (w 0x235c521897a80c3 0x135426980a90d76 0x19242f28857105e 0x1b6c39587290aca) (w 0x13c4d583910c52 0x11bc4f08529082e 0x251451081d900c2 0x148c2ba40cd80e2)) (q (w 0x38940738deb002a 0x240c19b82650e56 0x18423780cd0136 0x278402789ab0722) (w 0x13e03889451442 0x2ecc07d8a27034e 0x18648180fb144e 0x18603083910131))) (q (q (w 0x13c3ac8a3f144d 0x1772027c0611356 0x11f408b40618aea 0xf7c34589c70232) (w 0x161439540718afa 0x24615d82650122 0xaca04cc1ab0029 0x26e1da857f0aea)) (q (w 0x224204bc0971a09 0x199417940cd8b9e 0x1d4411f804e81cf 0x3ee2ba8cb7125a) (w 0x2ec08489411079 0x10ec45a883c8213 0x4240708e6301ba 0xf844fe82db0646)))) (q (q (q (w 0x13a070cd890c06 0x81421d8751137e 0x454092883d01ca 0x1c02084cd890646) (w 0x10ec21f89bf0526 0x250410280e50632 0x39a430182db107a 0x11419180e10212)) (q (w 0x3866c483e113fa 0x1aa439f875b0099 0x214041875905de 0xc643a8804f02b6) (w 0xb6c191831d021e 0x4261f089fd1b12 0x13a085ca2f1271 0x42437c810f8ea2))) (q (q (w 0x29d44fe41099b12 0x24fa08acd8907c2 0x24e426c811795d2 0x78c08a80a9018a) (w 0xf844fe81091266 0x13a084c93b01c2 0xac5fb8751119a 0x36241f089fd0212)) (q (w 0x3746f8410981c2 0x20a205dc3230176 0x6641b78705080e 0x183c28b804f0df2) (w 0x80c0ad40dd8b9e 0x24ca08cc6f900e6 0x36243a880a901ba 0x45406289390646)))))) (q (q (q (q (q (w 0x45c07083e113fa 0xf844fe8115018a 0x4943ad89ce81c3 0x194070893b01ca) (w 0x20f43a8804f0232 0xb6c19180bb0212 0x36241f089fd008a 0x18b434382ee808b)) (q (w 0x91a05dc9330d1e 0x2bc2b787d90ba2 0x116426981af016e 0x229c497841706de) (w 0x335463e40e1896a 0x345c16985b90aea 0x39ec5884109809e 0x418980fb0b72))) (q (q (w 0x91c084893f082e 0x1d6c17789330e1a 0x1d4402786f90eb2 0x1146c483e113fa) (w 0x27f4191810b1276 0x15146c482db07c2 0x11602283e113fa 0x30475e856d0029)) (q (w 0x124422c40fb8152 0x2ee21d80ba8213 0x2d22085c3911259 0x5242698929028a) (w 0x19c471841701c2 0x1fac49989b5096a 0x22145788a631106 0x1d4402780bb0e06)))) (q (q (q (w 0x145c373804509ea 0x1d6417740e18dba 0x45e49f8a3f022b 0x24ac1b8810b01c2) (w 0x3861cd8015070a 0x5242c786f10bcd 0x2bc4531841708b2 0x145c3738703110a)) (q (w 0x2ec08b81198dba 0x38435f870b1266 0xe6c4da892b002a 0x114453892f070a) (w 0x13d40858751009e 0x1a0415040bb8ad6 0x1d6c068869105de 0x238c4da83e10eb2))) (q (q (w 0x13c05d893b00ce 0x5205dc10b0ea2 0x147449940e18736 0x238c29a8932822f) (w 0x2ec49c857d02c2 0x48408b893a8243 0x2c5405241179d0e 0x271c279811507be)) (q (w 0x2f2052c57d1a36 0x13c061893b06be 0x2fa436d875102d2 0xb442be89bd127e) (w 0x29406288e30742 0x2ec49c81170eb6 0x330c49f40a5822a 0x29ec1538883137a))))) (q (q (q (q (w 0x238c49983e5110e 0x29429b853d1276 0x15ac02280e10dd2 0x1d6c05d89390afa) (w 0xc4c32d80e6814b 0x1d4402780c307be 0x1be416a874081cf 0x13c33880c3064e)) (q (w 0x39c2e783cb0ea2 0x1b6c38188831066 0x1144de893f17d2 0x294494857d022e) (w 0x14dc49d86e71266 0x4543ad80bb1272 0x24ec2598644822f 0xd7c19383df0266))) (q (q (w 0x24cc3a8804f0186 0x26f449f86db008a 0x24a408b81150afa 0x2ec49c875b014a) (w 0x24e43ad811501ce 0x307c20540a58176 0x29ba073c4ef0177 0xe14495411783aa)) (q (w 0x10cc56540a5814a 0x296052810a8243 0x42e2e484810315 0x52092ca590029) (w 0x90c4d440c7818e 0x27bc432412d853e 0x103c20685130a2e 0x28342488488825f)))) (q (q (q (w 0x196c58885ed0aca 0x2bc418980d11192 0x30f209ec70d00fa 0x2c420a2c5750afe) (w 0x55e3868cad06a6 0x16040a2813d0029 0x2e544428af102ae 0xc4c3a084790652)) (q (w 0x1a8a09ec70d01a2 0x196c588865b0b76 0x199425386a282af 0x1c340688157187a) (w 0x12ec4d0415b8b3e 0x1a9c32d8144831b 0x6e425682c90b92 0x1d1c09e89a1130a))) (q (q (w 0x3444eb852902b6 0x53c4d2413d8e1a 0xdc44ca88b71056 0x55e340815682b7) (w 0x122c15e80670599 0x59c09e86f90626 0x196c1ef81570e82 0x56a0ccc6810e1a)) (q (w 0x1f42f6834b17b6 0x542b283130c6a 0xf640c18b110b02 0x66411583df02ce) (w 0xd8c6b386f903e6 0x196c39487410c8e 0x55c38686810e8e 0x66c0b886a48337)))))))) (q (q (q (q (q (q (q (w 0x359c37c8a5b00fa 0x1ca43a0864706c6 0x1a043a3865b0e1a 0x353408f419b82ae) (w 0x214444680a90fae 0x186c0cd83290e06 0x159402d88ff0dba 0x127c1ec81831622)) (q (w 0x66411584330a2a 0x359c37c81f3009a 0x191c1b18167027a 0xf7c3a387290e82) (w 0x55c18986810cb6 0x105c000404d8e1a 0x1f42f689750003 0x1be409e865b0626))) (q (q (w 0x1a0438681570e82 0x59c115804d12ca 0x55c3a086f907be 0x13632d86810e1a) (w 0x1d1c026806f1309 0x2d82026c68102ae 0x196c588804d0b7e 0x32b416982c0809b)) (q (w 0x224a02dc04d0e1a 0x462037c5750afe 0x2664568864d0606 0x151c48a8153002a) (w 0x268444986490202 0x1cf45cf86a71d4e 0x268c4ce86cf0dee 0x173c307806f0b92)))) (q (q (q (w 0x22dc4b2805b134a 0xc4c289804d132a 0x1aa208fc9970e1a 0x17244d1899d0e7a) (w 0x14642f641538e1a 0x1c0c31b81579c66 0x314c36e861b0652 0x54c2ba857f028a)) (q (w 0x1a429d822b11fe 0x134349811f00ce 0x265c38683130a26 0x5e40fe81ba823f) (w 0x59c2be853d0b92 0x1304193411f823e 0x54e3868a5b02ce 0x5e63c2836510f5))) (q (q (w 0x1994157815302ce 0x60e08f870d009a 0x1340c182fb02cd 0x6d40ca85c88307) (w 0x47c02681830a7a 0xe140b281388307 0x3438682dd04fe 0xaac0ab41398016)) (q (w 0x186c09c8a5b0df2 0x16042bf81450dba 0x8ac2e481110aca 0x19c034853b036a) (w 0x144c02686930306 0x47c032870d0626 0xac1e989148273 0x2c445b98541098a))))) (q (q (q (q (w 0x1bc031869314b6 0x13343868313009a 0xc1401886ae82af 0x4f433885fb1332) (w 0x1df407f810501aa 0x220c4478a7b1502 0xf3c15e832f0e06 0x144c26680b302ae)) (q (w 0x1b944ca8075073e 0x269430785cf0db6 0x122c386831300b6 0x5e40a94031802a) (w 0x67c018899f0046 0x1bc2e48187036a 0x1a4c08f80650272 0x2662018c70d009a))) (q (q (w 0x273c245832f0796 0x259436d85c90b9e 0x16c03789a51342 0x1c3418988ff009a) (w 0x16e34486710df2 0x1d61c28077026d 0xabc033891502ce 0x32b45cf8ea70916)) (q (w 0x1342e0819f139e 0x1d1c02d86890d9e 0x1c34018893d0e8a 0x36d400c406780c6) (w 0x31f4163874900aa 0x314c157800716da 0x4442c0857f0016 0x13403180670b92)))) (q (q (q (w 0x16c33886f90626 0xc449e87450e8e 0x173c71940198e1a 0xca411583cb147e) (w 0x51444c8c530dba 0x1724088857f0afa 0x1c3418988ff009a 0x2e7c2b182ae80ab)) (q (w 0x1542e089cf02ea 0x1a2402d801900e6 0x1d1c36786f90ce2 0x1c34018893d0e8a) (w 0x31b403a4019809a 0x1d1c018c17f0f0a 0xf7c43d84c10d3a 0x16fc65685c312e6))) (q (q (w 0x129c02682af0e1a 0x13415783670032 0x6401585bf094e 0x268202ac70d0626) (w 0x1b6c19783cb06ce 0x224c4cc881b0b9e 0x13402a89a512ca 0x32b4189802b094e)) (q (w 0x122c38680190b7e 0x158c157802280ab 0x1d1c4b986cf0062 0x15433880d10e82) (w 0x129c2e1804d0d26 0x1c3400c85bf195a 0xc637c83e88047 0x1d1c02ac69d1621)))))) (q (q (q (q (q (w 0x60008e3280b7 0x184436f841718bd 0x104c3f940678b9e 0x35c0f882390832) (w 0xc3418580a70892 0x223453d87eb0fae 0x4a419486751106 0x10cc0008547122a)) (q (w 0x269416886dd0c36 0x25d446889c1131a 0x4041b8843300ce 0x2c44753813d0c92) (w 0xc4c02686cf0e7a 0x19e1cf870d195a 0x59c03380550e81 0x8ac47f805b07a2))) (q (q (w 0xc4011853d0a76 0x127c25384ad0b7e 0x144c38683130032 0x642dc8b108033) (w 0x26bc00086868047 0xabc206853d1046 0x2dcc006800b187a 0x32b401186650202)) (q (w 0x642d1859f0b72 0x66026870d0d26 0x167c006800b03bd 0x1994026870d0626) (w 0x1b9436d8d748047 0x19e03389a280ab 0x127c053c03107a2 0x17402d8a0313b6)))) (q (q (q (w 0x15d409985c50b8e 0x1343868e330b3e 0x35e33286610032 0x27fa02ac60f00a9) (w 0x147429481950d22 0x4cc65780690456 0x44600c804d0e1a 0x167c61e851d1045)) (q (w 0x199402681110b46 0x59c244822a8223 0x47e386859f039a 0x208c507848910f9) (w 0x2bc408f800d0016 0x640268703110a 0x1b6c33286610c92 0x1b9408880d70c1e))) (q (q (w 0x2c43440d78046 0xc4033411f801a 0x16c3d18167093e 0x8ac2e285c700ba) (w 0x47c2cf8575039a 0x1b9408880d70652 0x198400c804d0e1a 0x16a018c0230cca)) (q (w 0x267c4cc849f014e 0x4cc2e285c700ba 0xc403788930b3e 0x199401186e50222) (w 0x8e00c804d0e1a 0xc601185751621 0x38ca02dc0231621 0x208c30d82ab0bd6))))) (q (q (q (q (w 0x640978507028a 0x2c206840b081e 0xf7c44c86dd001a 0xc4c02680310046) (w 0x6602d85650e1a 0x226403e85ed0001 0x6437b81451046 0xf7c449831300b6)) (q (w 0x134018870d0046 0x8c39d86a28003 0x38ca00cc0010b76 0x1b7430d82ab0bda) (w 0x22642d18c3d0a2e 0x64411856507be 0xc4000870d0046 0x1c34011831f009a))) (q (q (w 0x8c16780231622 0x208a00ccb630003 0x83408f8c7d1486 0x285c2be81950e1a) (w 0x30bc2ba800d0016 0x402686930aea 0x6408086650c92 0x63868001147a)) (q (w 0x662be853d1761 0x31f410481cb0879 0x1a7c14282c51826 0x27a420081b31c1e) (w 0x13c1bd83490722 0x1a4c61786db0002 0x1994006800b081a 0x14a44114023836e)))) (q (q (q (w 0x199400c89af0046 0x6c43c280c88047 0xbd45d189f50daa 0x31f41a382c50722) (w 0x30bc08086490c26 0x2c01189b10d26 0x1f4a018c665001a 0xcbc63e8e0f0722)) (q (w 0xa72026c665066e 0x30f40548d2d0072 0x14dc20f87a31046 0x34207857d14f2) (w 0x1c84411405b8016 0x19240ec805b135e 0x1a4c61781010cc2 0x26c40268c731c1e))) (q (q (w 0x1e74332800d0016 0x402786e30046 0x6e402181fe801b 0xb141a389f51396) (w 0x134018800d18fa 0x13c33280230f3a 0x1b54393400d8002 0x2bbc36a8a528047)) (q (w 0x15f40ca4031801a 0x1ca40648c2a8087 0x15f400583910692 0xc44d985810afe) (w 0x10842ef400d801a 0x902018c417083a 0xda4006404d83b2 0x16e3a889a4801b))))))) (q (q (q (q (q (q (w 0x2cc1978c4f1475 0x38c075879d12ca 0x16fc00a805d8a12 0x169439385650b02) (w 0x354403984331342 0x196c37186710d06 0x14a420b85cf0e1e 0x12b424f8001009e)) (q (w 0x176371805c80cf 0x268425a84331bf5 0x16fc2dd801500ba 0x127c29485650b02) (w 0x19c35289f10e4e 0x13c36d870f0cb6 0x2ab202ec4170002 0x2682033c9cf0a76))) (q (q (w 0x1a44568067056a 0x32340a780a90166 0x1ca42b283711056 0x1a8c15b86710e4e) (w 0x84402e81d70d56 0x1c3c32d86350dc6 0x22dc4ca85cf0db6 0x40278529082e)) (q (w 0x2a40b189a080bb 0x2b145e7814f096a 0x15941b8882b191a 0x1c9c3948249009a) (w 0x16c387863500fa 0x24b429488b7132a 0x196c000804f0ea2 0x19c4fe804c80cf)))) (q (q (q (w 0x266402e892d00fa 0x16c762802b0ea2 0x1a2c0b38001009e 0xa1a02ec4610cb6) (w 0x1742498665094e 0x176000804f001a 0x1784033c1dd0ba1 0x173c30786db136e)) (q (w 0x172053c8b7132a 0x181421d405d947e 0xe1409a8977144a 0x38c414081c902e2) (w 0x1743048b750d4a 0x2bc408440c9801a 0x1ca206bc52914c6 0x2ae2064c70f0192))) (q (q (w 0x35405682d1065e 0x26744af896501c7 0x3ae02786e3030e 0x2b4168832f19d1) (w 0x162c4af89650203 0x17407585c91242 0x2684000852d094e 0x5040fb4109801a)) (q (w 0x12dc53d87eb14c6 0x220c44281dd03aa 0xcbc58c8723042e 0x5c40be821112ca) (w 0x21c0dd806d02ee 0x1b6c02e86e30d26 0x3d445b899500fa 0x2cc000804f0a5a))))) (q (q (q (q (w 0x105c0068627002a 0x9244fe87228223 0x27c42ec8108823f 0x105c08f86ab0222) (w 0x14b405989990c4e 0x8c2538a3f01ea 0xe144be807d06e2 0x1cbc1cd8015001a)) (q (w 0xb1c029842e8213 0x12a40b84111894e 0x1a14351411f939e 0x129c02e8111023e) (w 0x1a4397839b00fa 0x24440b387510212 0x28fc02d80c90926 0x1aac000804f001a))) (q (q (w 0x340648493094e 0x5a2064c001009e 0x3c2084c0ad05a2 0x3c60bb8107054a) (w 0x32434584a70d55 0x4027800d0ef2 0x189c0568cf6820f 0x26644be89a112ca)) (q (w 0x5540f18751134a 0x5c42c94111809e 0x1b403181111122 0x162c28185b10f3a) (w 0x17342e4853d0a6e 0x2e7c2538a3f00ba 0xf7c389857d0d16 0x13c00687790192)))) (q (q (q (w 0x6ea031c1070002 0x1f41cd817100da 0x81c2884111810e 0x36a08fc3190636) (w 0x36e4ce89f102ee 0x36c088811b00e1 0x8c397805d023e 0x3242be868b173e)) (q (w 0x4027800d0ef2 0x41c0318087133a 0x14f406289c680e3 0x1de406483df0afa) (w 0x36e000804f001a 0x17144e3817b02b1 0x123402981d0823f 0x7ec0e7405389ce))) (q (q (w 0x164c0f281710253 0x14c2788acd0816 0x8c0dd806d02ea 0xe6c043872f08c2) (w 0x1c406d80f1023e 0x1c4c0838063010e 0xf7c39784a70da6 0x1de4064857d0d16)) (q (w 0x4027800d00ba 0x25945218998801b 0x16c3a88167062e 0x1b8c29e81130236) (w 0x10f420b82128047 0x268425a843b1332 0x1b6c4d0851700a7 0x1b8c02d875102ce)))))) (q (q (q (q (q (w 0x1740628aea80bb 0x8c2e2858b0b3a 0x273c15b8283014a 0x2674000804f137a) (w 0x1a8434f864900fa 0x3438885750e4e 0xcbc05680268047 0xc6a013c04f0e0e)) (q (w 0x173c0138965067a 0x2cc41589a101d6 0x16c0b386db0ea2 0x12cc36784c50a26) (w 0x158c2e2887b0dae 0x6ec0ba817702f6 0x1a84011879d0222 0x1c4414d8727002a))) (q (q (w 0x13c0068575137a 0x1cac043899d0002 0x8e00685750e22 0x92436d8e4b0879) (w 0x33843a889a5138a 0x26f407a83370a06 0xa54000804f0dc6 0x144c34f864900fa)) (q (w 0x27c4052859d0b9a 0x1c9c35085c90b42 0x15d4388872b0046 0x2f6418d4027801a) (w 0x213c16d86031066 0x25941918a8307b6 0x1c840f182830bca 0x266402984171486)))) (q (q (q (w 0x338436d81d91342 0x14f402d875102ce 0x27c4052802700d2 0x144c2c585a10b3a) (w 0x1a7c35085cd0b92 0x1e8c393872b0c92 0x26f4388802300fa 0x13c371800d0aea)) (q (w 0x3b0440a40238002 0x26844ec884f1066 0x14ec2c585591332 0x378a013c5cd0b92) (w 0x13743f981470972 0x98411b82390096 0x113c019821904b6 0x215c3ea87d7105e))) (q (q (w 0x105c29485e510b2 0x265436d849f1332 0x23ca019c629116e 0x1fca029c2db0dfe) (w 0x97c02ec2370472 0x134c05b80af028e 0x1f544178ae71d92 0x14a42f2885910ae)) (q (w 0x18e25a86db082e 0x172c02989a11332 0x151c5e78033004e 0x1c9c324829b002a) (w 0x20ac45b899506e2 0x18a403e89bd0492 0x15d4388872b014a 0x2662013c001001a))))) (q (q (q (q (w 0x26f412480270e42 0x1f4000804f0dc6 0x1c442ba87270c92 0x189c0314027801a) (w 0x26844cc88b7132a 0xa6c00a807d0a8e 0x20ac1b887270c92 0x342ba87110e56)) (q (w 0x171c0ba81368067 0x131429d80df0ac6 0xc0c17440538b3a 0x2b4432688890232) (w 0x8a2036c5170b9e 0x2664313806d1166 0x268401981d51d32 0x9c108834b00a6))) (q (q (w 0x1d440b38995116e 0x13c4de854700b6 0x1e8c03e80230002 0x1c9c324829b002a) (w 0x1a400687110aea 0x14f400980e8804f 0x403480270982 0x4e0068575137a)) (q (w 0x9e10086031565 0x73c1138d6b024d 0x92419e846703f2 0xeca019c2db08d6) (w 0x1cd42678f11097a 0x1a6400d86790e66 0x9c0668a830866 0x1c0c191833713fa)))) (q (q (q (w 0x1fac4198a81110a 0xcc4ec884f15e2 0x189c084896505b6 0x265441589a11332) (w 0x13041b886e30e22 0x1b6c21d80f5129e 0x16c0278751009e 0x117c2608077009e)) (q (w 0x1f40118001137a 0x192414d80150f46 0x15d4388872b0e4e 0x2762011c013001a) (w 0x9e442896515e2 0x9243148a3b0212 0x13c37180a513fa 0xce29686db01ea))) (q (q (w 0x14e531836f1331 0x334036c8891331 0x14c41a8d550862 0x54059852d0dc6) (w 0x26842ac80330536 0x16c0b387511056 0x1c9c32480130046 0x26f4027807d0e56)) (q (w 0x400687110aea 0xcc31389988067 0x26f4027805b0ea2 0xce000800d0aea) (w 0x1b8c029c1491331 0x54059852d00b6 0x59c3a887110536 0x15d44de8001009e))))))))) (q (q (q (q (q (q (q (q (w 0x1c60098023001a 0x3bc04f84c90ac5 0x5f469c8998810f 0x25cc03889fd010e) (w 0x4044b282db0066 0x54059805b01ea 0x1cac41580130536 0x59c3a889a10e22)) (q (w 0x15d44de8001009e 0x1b2019c023001a 0x19240be860f0b9e 0x54059805b0e4e) (w 0x59c3a889a10536 0x21c4de8001009e 0xcc2c5802312e6 0x1c442ba801301ea))) (q (q (w 0xc2036c2db001a 0x223c0cb877d04de 0x28ec10b8cd31106 0x2944fe82490c52) (w 0x2cc29686db01ea 0xaf2018c4b5116e 0x61c018806d01c6 0x1c1c019858b12e6)) (q (w 0x14b4059882b1342 0x8c02d81670ea2 0x13c37189bd0a8e 0x54395807d0002) (w 0x15d439386490536 0x4c07a800d0e22 0x2cc19780528047 0xaf43a8852d0063)))) (q (q (q (w 0x5d403a805b02ce 0x3d400a872b0dc6 0xaf43a880308067 0x144c29b805b02ce) (w 0x1b8c22f803300c2 0x158c07a829b002a 0x15d42ce8711098a 0xb6c37f84568063)) (q (w 0x167426285630062 0x26f438880130046 0x4027800d0aea 0x6c25e81168003) (w 0xb92009ca5f0bc6 0x400680238e22 0xc63138adc8003 0x3d44a785a3021d))) (q (q (w 0x118c27540338a66 0x14cc2bd845f001a 0x32bc07a894f097e 0x11f42e2400d8a26) (w 0xcc299857b09d6 0x12fc289800d1332 0x3607a894f195e 0x2f41af874d009d)) (q (w 0x143c2be800113be 0x144c006857d1d26 0x14cc65780f5129e 0xce53b86d8801b) (w 0x14e2ce816d0ac5 0xf7c334865d0031 0x130438888148033 0x1862bc801480b7))))) (q (q (q (q (w 0x98412d804b103d 0x1c6144864680db 0x13b2036cc3300d9 0x1d6260853d0ae6) (w 0x31aa043c4550d45 0x1e54537823905b2 0x85412d409f8c62 0x8dc16b8c99038e)) (q (w 0x2056c1d90ba6 0x1d3450f40bd8e9e 0x3cc42f40c98002 0x2b7c0db89850802) (w 0x23f4054837b0692 0xef450681e910a2 0x18fc064804f01a2 0x1ca471285650316))) (q (q (w 0xcb417f80910e56 0x1e145018001180e 0x24438689f68123 0x1ca2048c001143e) (w 0x1d6450f40cd8a32 0x27da068c75b0002 0x26940008a1f11aa 0x24400a40db81a2)) (q (w 0x26941c880db0b02 0x168c027409181a2 0x1e603c84a281b7 0x37e059819302a1) (w 0xb6c321853f0635 0x12450040e38676 0x13a074c14b02a2 0x1b3c6a240eb8b3e)))) (q (q (q (w 0x26000800881df 0x28607980a10145 0x23ba012c53d0049 0xcbc4b240a388ba) (w 0x116199804481e3 0x3c2006c5350019 0xb6c4af40f1866a 0x41e32d8b748203)) (q (w 0xbaa084c6d3072d 0xcdc0c0410f8116 0x44e28a8ad08223 0x1b2a08bc6e7099d) (w 0x130c03b4119867a 0x46e36f8ec880ef 0x6206cc6f301b1 0x15b406f40198a1e))) (q (q (w 0x47e4e38ba681bf 0x1b0a097c633037d 0x9cc00e41338db6 0x2560678094803b) (w 0xb2a067c6ef0241 0x14840b441218a1e 0x4637780108273 0x34d209ec55d0499)) (q (w 0x1b7c00741418dbe 0x51e2948148801f 0x10da09dcc850275 0x184426341499cb2) (w 0x34e72c80d28297 0x13a0a7c719009d 0x1bdc02741518df2 0x55638a804e82a7)))))) (q (q (q (q (q (w 0x13a0abc717009d 0xf3c02741598c0e 0x1ae035804e82c7 0x13a0b2c681009d) (w 0x19fc0274169878a 0x5c62d4804e82db 0x13a0bac3d7009d 0xf1c027417787aa)) (q (w 0x5ee1e4804e82f3 0x13a0bec60b009d 0x1d1c027417f8b4e 0x60e3a1804e8303) (w 0x13a0c3c745009d 0x30400a404f8e82 0x6561c780148183 0x520cbc1a90029))) (q (q (w 0x160400a4199835a 0x4de09f8136802b 0x44a09fc13f0b11 0x3e4225419b8ca6) (w 0x14ac2198d0f0336 0x215c3eb84170c2e 0x61a07cc6530912 0x26620cdc04f0442)) (q (w 0x36c21d419f811e 0x6860be804f087e 0x3a4a0d3cb7f1341 0x60a0d4c4bf052e) (w 0x3ac0cd416382c6 0x6b62b98aea8357 0x6c6219851f0895 0x12fc29b80db0a15)))) (q (q (q (w 0x6d600089a88367 0x6de1a681970801 0x6ee2bb89871495 0x1a9a0dec00f1109) (w 0x48a0dfc6650956 0x294c2a8865b09ca 0xae403981bf147a 0x60c027817b02f2)) (q (w 0x2f40ac80c300d6 0x7065f882088247 0xbf20e1c2ed0db1 0xcbc47141c58182) (w 0xabc44941c7865a 0x23ac19488e68393 0x5e403941cb81e2 0x5440b141d182f6))) (q (q (w 0x36c0a9860082c7 0x36c0a9804e83a7 0x5440bb818283af 0x14a406b8ad883bf) (w 0x6a20f2c6db0c4e 0x6bc03141a98a6e 0x1b7432981d9082e 0x7be035818280c7)) (q (w 0xcdc66187c71515 0x1c421f41f58072 0x1c60ac817d02aa 0x4d4105828b0305) (w 0xb7c16e86d50da2 0x7de0b28646826b 0x3d417082df0559 0x7f606d818683f7))))) (q (q (q (q (w 0x60a019c4df0065 0x59404341ff873e 0x3ee07d82f8810f 0x742101c27d027d) (w 0x6e469f42078586 0x5a40a880e28413 0xb601680fc81c7 0x3f6338800700d5)) (q (w 0x82e062853d1dc9 0x2692106c757143d 0x2f72109c0d118e6 0x7441a482158572) (w 0xbc0c088fd02f6 0x48c4e088d101fa 0x280c2a880e312ea 0xe4439485190aee))) (q (q (w 0x26940618a3d0d26 0x1dfc49f402f81a2 0x3444d28391005e 0xbe10680bd1d16) (w 0xbe017807d0419 0x242106c0151479 0x2461098975005e 0x27ec10480c903a1)) (q (w 0x269401783470722 0xbe048893f01a2 0x332048c1f11869 0x1c0be40c99a86) (w 0x3940d940cd8ce2 0x53e0a7816281a3 0x58e0ac81550341 0x540d0c0e10e55)))) (q (q (q (w 0x28420f8c0c30367 0xa7c3ac81f50dce 0x30c07087848427 0x171c0498186842f) (w 0x24e06180db03ae 0x2fdc72b802b0409 0x75a102cb7d1cc6 0x15ec2728155019a)) (q (w 0x3440b081d312ca 0x26a066c0c500ea 0x1ec33e409b8ad6 0x1e0c435803d00ae) (w 0x15a4057819c80af 0x5c02b864b0eca 0x88c66f85e51932 0x1f245318af10f66))) (q (q (w 0x184c44788851116 0x1b9c28b87030e42 0x194c0ec86290db6 0x5f40268998802f) (w 0x14ec0eb809300de 0x3d400b89a102a6 0x4b40618995116e 0x5e00089a90136)) (q (w 0x76400b819f00d1 0x26a404d8653025a 0x1c2c09840178002 0x1e0c05c87710eca) (w 0x8dc28e803d1402 0x1c0c1cf80490096 0x30cc130825b0446 0x1f543e488850306))))))) (q (q (q (q (q (q (w 0x2bc431a863f0fd6 0x179408f884f10b2 0x104458a86e70966 0x268468d80ef09da) (w 0x33429e80c5004a 0x1b6c4ca88b701ea 0x194c09681d90c52 0xf7c00089a90136)) (q (w 0x1e1441583710afa 0xf6061801702ce 0x108c0a488050b29 0x11dc64c82350d8a) (w 0x57c62d8cdf0bca 0x1f245788c3304b6 0x223c44288330faa 0x14840fa87031106))) (q (q (w 0x22dc4d089c50dce 0x76431486db132a 0x1a40d4802f0ca6 0x1e141b8882b007a) (w 0x5c0b383df0afa 0x44d4809b025a 0x5e01781f10186 0xf616d8c7b01b9)) (q (w 0xb6c06d853b0409 0x57457e80628093 0x2a9c4be899906ee 0x59c28b80890012) (w 0xb6c3148995116e 0x2f3c4fe80491342 0xbc0f880170646 0xb6c4fe8323145e)))) (q (q (q (w 0x1b200bc017179e 0x216453d87d501b2 0xb441bc829f109e 0x5c3ac80088093) (w 0x18e53a897880af 0x213c02487eb04cd 0xe8416881d90bca 0x15ac1b88a110822)) (q (w 0x58401289910c92 0xf7c3c289c911b2 0x30c000857d0cb2 0x15c02287590c52) (w 0x9601781f1002e 0x1d64012800100c5 0x9602b8017018a 0xe428f8c691705))) (q (q (w 0x1261838056808b 0x11dc2f280ad1005 0x1f545788d0304de 0x220c44788850efa) (w 0x84c37385210e06 0x18a436d81911422 0x23641bc829f03b2 0xf7c4c886490352)) (q (w 0x30c000857d0cb2 0x133419980690eb2 0x15c0128049005e 0x24b200bc1f1002e) (w 0x5c00082ef0eb2 0x30456482fc802f 0x1b9c374805e804b 0x349405f88668093))))) (q (q (q (q (w 0x266202bc25102a2 0x2bc422c406383ca 0x1b6c2d7888514c6 0x22c32981f11332) (w 0xbc4ca88b70002 0x5c10880490136 0xc0c326406d82ce 0x296c0f040898226)) (q (w 0x61c2bf829303e6 0x36c29d809303ae 0x24e00080c302a6 0x60c1b5828f07b1) (w 0xbc409440ad82b2 0x49c020811d1cae 0x5b40be89cf00e6 0x5642f480a1015a))) (q (q (w 0x1bc08587268143 0x68c0bf804f02fa 0x268404481590142 0x25942f483850126) (w 0x30c036832302ce 0x4045809b0ca6 0x1b64cc802f002e 0x219a044c5290f51)) (q (w 0x5dc1588127039e 0x224080820102c6 0x1416d85e9070a 0x844024899900da) (w 0x22c04d865302ce 0x1601780170002 0x12036c34b002d 0x6ca002c06d0416)))) (q (q (q (w 0x266406181470166 0x72c4b286e902ce 0x1b6017800511d6 0x63c03f4089842e) (w 0x110c22080470552 0x1b1400985e10f56 0x35427d84ff0d82 0x562009c2d11066)) (q (w 0x6040c386710c7a 0x4e41cf80130b16 0x20ac06a8af105a2 0x26844418885153e) (w 0x266400681a91986 0x26c36d8995116e 0x1ba400281cb11d6 0x1e142be808912ca))) (q (q (w 0x30c03683df0c92 0x5c000808b0c42 0x5d45fe4013805e 0x3e41008c56808f) (w 0x26844cc833d05b6 0x404588eb02a2 0x26c002801302ce 0x2662036c02f002e)) (q (w 0x18d40be83a702b6 0x2cc2b2806f0aea 0x30c03682db03ae 0x7c40b388eb02a2) (w 0x1be009809b000a 0x80424087a10b91 0x1c9c31f898f0316 0x5d4039833d00de)))))) (q (q (q (q (q (w 0x36c0eb81870526 0x5c061800100da 0x1b600981510136 0x3494051807710cd) (w 0xf7c0d4857d0212 0x5c03680c30afa 0x160098151000a 0x22a009c06b0d51)) (q (w 0xc2036c0010eb2 0x1b400240318db6 0x20c04b4005802e 0x1b609d887e802f) (w 0x5640aa817d0305 0xfe40d2881880df 0x4dc2b1407787f6 0x15cc26081ad1b26))) (q (q (w 0x54c0fe407f82ae 0x24e1a480048113 0x54c06d840f13a5 0x91427281450016) (w 0x6f451d400b84ca 0x18fc0eb8be11276 0x2cc428800b0316 0xd042b280150a5a)) (q (w 0x294c51e81671c4a 0x24c03480230012 0x5ec1fa87851a1a 0x40618005005e) (w 0x18fc0c5400b8646 0x5fc2de803a812f 0x2860f481448077 0x99477b860d1132)))) (q (q (q (w 0xec0c0818702b2 0x159400a85750afe 0x415d8785147a 0x2c044809300d2) (w 0x294a01dc0050186 0x451e857f012e 0x14061800b0306 0x79449940ad8076)) (q (w 0x25a205cc92f114e 0x2e40ec8cf9011e 0x59c1fe810f052a 0x159400a85bd1cd6) (w 0x294c51e87850c92 0x2b437081590722 0x1a41918001005e 0x30c00580890126))) (q (q (w 0x25a044c03b000a 0xe44529808f9c4a 0x2c01d80890302 0x2e00080c3000a) (w 0x2a01dc08f0e51 0x141a380050676 0x6042de872a8017 0x1de06183fb00ee)) (q (w 0x1c0c05c80a90379 0x5c0798513023a 0x2f8404186df15c2 0x2214007893a8107) (w 0x2ffc0598a3b10a2 0x3e5f0808300d2 0x5c2dc8a29009d 0x71c709401783ae))))) (q (q (q (q (w 0x3434007801700d2 0x5402c803b03ae 0x59c20086490aca 0x7440dc8a53147a) (w 0x1e1403b816902f6 0x40618005005e 0x3e00283910016 0x5610481d100ed)) (q (w 0x14005800f0722 0x6845ce8728800b 0x2e64680c31352 0x26a2007c0050eae) (w 0x5e002807d0eae 0x265445b86e900c5 0x108450040598ada 0x134c08d82370472))) (q (q (w 0x1adc35d835b06ba 0x1fac41788850e06 0x1b6c427885715e2 0x331c2f2406386ee) (w 0x60c4be839f00c6 0x334c4d4806b029e 0x22dc06186130eae 0x15b42928629132a)) (q (w 0x1de02c896502a2 0x1b94031806b03fd 0x2bc444287030d7a 0x29ac42f40638db6) (w 0x4fc4a081bf1cae 0x1bec2a8807301ca 0x77c0c1804f02ea 0xcfc0a880c300d6)))) (q (q (q (w 0x20242c6808c80e7 0x1d9425b854f10e2 0xafc08687f30006 0x1f245318a0100a2) (w 0x221454f8a8103ce 0x39dc3818883111e 0x1cc2e7804d0dca 0x1ca4393882b00c6)) (q (w 0x195c329864f1352 0x25940a880770c92 0x1334292856d00b2 0x1b6c4ca88b70186) (w 0x3c00b82490c52 0xe017800511d6 0x2bc44428e8f0e05 0x1bea026c9650dd2))) (q (q (w 0x13c09a818514d2 0x30c0ac810700de 0x144c28d81a680a3 0x29ec1d7830a80b3) (w 0x1c0c6c68883003a 0x7b44db841100b2 0x2bcc1688051000e 0x2dcc39487271056)) (q (w 0x3f40268cdf0376 0x259437487571352 0x1b6c45b80c3000a 0x314124802f0c52) (w 0x5d437d401d82ce 0x2bcc0b28183009e 0x1d5c4d48b730e4e 0x1c0c4428af10376)))))))) (q (q (q (q (w 0x17dc4d0851b0dce 0x740a882db067e 0x30c0018167018a 0x5c12486290db6) (w 0xe017800511d6 0x7600280fb1341 0x7453a8e710f6d 0x1b6c0618857105e)) (q (w 0x15b4292802f05b6 0x1e3c5b9401d800a 0x1cc02787270c92 0x26a40a880c300d6) (w 0x1347398998809b 0xc8c2668757003a 0x5c1248003179e 0xbc00288eb001e))) (q (q (w 0x5c5178166802f 0xc1918bcf05b6 0x5640f7400391d6 0x1ca4101872a802f) (w 0x1d6c001401d9c4a 0x1d5c0024003800a 0x1d6c03e89a8809b 0x3a2026c005009a)) (q (w 0x220c44781e70f5e 0x1660c986e5163e 0x2dca031c71d0015 0x2c7a037c7291a86) (w 0x26843738139004e 0x5c027839f02e2 0x334c260815900d6 0x30c3248b730c26)))) (q (q (q (w 0x76429986290db6 0x9e03181671352 0x200c0a6825303e9 0x1ebc05880ab1402) (w 0x220c447805903ce 0x184c0998b1f0cae 0x18d40b280510dca 0x9c393856515e6)) (q (w 0x64c03783711056 0x26a403181670016 0x1b6c06188b7132a 0x1d6c0ec85330c52) (w 0x3d44fe804d0eae 0xe002802f0006 0x24b4005c75b0009 0xb7c20540038006))) (q (w 0x22945d084f0804f 0xd2c0e240519496 0x72202cc00301c2 0x389439480610cb6) (w 0x45407080c30342 0x3c02c80030422 0xcd437681ca801f 0xb3))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1974368),(1,125357211844734),(2,15301853280),(3,60480052191273),(4,14227996768),(5,15301853249),(6,729113),(7,125357211500572),(8,8376922399530709920105090140151858),(9,1085481871217770598),(10,7121289990348244762720),(11,1126032410745487462),(12,1031444175730712672),(13,2353017036080757964170407656497157),(14,619042563604537179293205504029),(17,14698422368),(18,846760846880473116),(19,13221912722),(20,8449568158045404921911),(21,1630311),(22,84629862177234599719125012),(23,1867876),(24,13872483023716788805688),(25,9224480043873439621303),(26,16107864176),(29,9224453032172286607405),(30,455617247462310743315223060553),(31,9740205152083120300036),(33,128657692295252),(34,221519075162676594288500895424861684237003136818216985),(35,7932928714643803988094),(36,864775249081139240),(38,125357211500588),(39,1126035162746568830),(40,75566497793049849190973588),(41,5071147160726861759037939098255456),(42,3984960646214125551652),(43,529902719198411212615589019712),(44,105563317346361),(45,120410818928742),(46,1825605051164074658084740332044292),(47,7084238822330750910504),(48,14832853020),(51,269901457261869364899290955782),(52,10201333784),(53,132507191197798),(54,255945841018088562416048703990274563338202206183825428),(55,9224331409141139374144),(56,71335294218790557849731174),(58,986405426651365472),(60,812120101421584147895967686673),(62,1974316),(63,4503237215037731240598471871037469),(67,8892393622246370820193),(69,16107511920),(72,124825391170232264060862499),(74,292180448849430019954954149907),(76,88520954478620),(77,105559559241772),(78,15906676780),(79,1924905698787624871766354893517496589961598047575550771204),(80,38884401819100968729242026921989218329),(81,1067470223769706658),(82,12684951592),(83,59155270677218497577164840661764382738),(90,117110941876377),(93,1126035160867315858),(94,1974399),(97,2056318),(99,14295408668),(100,1126017017448366180),(103,1022569908321459731210250272790),(105,31240913386211602475057159694135163161317279473680),(107,8458014896419112340029594753277958),(111,85837312243827926678839308),(112,1548316),(113,106115490046078),(115,75566940496893220112990354),(117,122610244370528),(118,135252883472408),(120,105565330546713),(123,14295769241),(129,14295728275),(135,8855401025766601654375),(136,13872483023717459632153),(139,12618036868861838114889),(140,9076883552391952138342),(144,1031429880401363008),(145,16174817382),(146,117110606282780),(150,1080969466973888553),(151,35666890729827963559452697),(154,98417767333933),(158,72543666717164812802719789),(160,2190757759251544686370865824809028),(165,32702415031709780842435662890326768215678576508944),(168,16577388670),(169,16577650814),(172,16576921702),(173,2542546320895447909755092852112564608479502356),(176,120960709206169),(179,1736788),(181,137454792843360),(185,1085473624947957913),(186,105015642677374),(187,105015642808446),(188,106115691307134),(189,106115691176062),(193,1126035162746306686),(196,693273020434127527064704851988),(197,8855504637150434525229),(198,963886881375977558),(202,12953559068),(203,106113677860892),(204,106113677795356),(205,75566940604991156847100007),(209,88521357598816),(213,619044377436087555242175815776),(215,102762974721744530773147677),(216,812120101642940573180854738952),(217,16778002460),(218,105560633245760),(219,7121289985950198472732),(224,75566940469854577502781607),(225,1126035160867250361),(228,1053962173263904920),(229,105565331324985),(230,125359024177365),(232,106115691053182),(233,968391031161602144),(235,1126030763155767392),(237,10939957292),(242,19608161689004137539742657389263036422),(251,9224457534123116150910),(253,12013019161),(259,869299743322611838),(262,137451906269212),(263,819750800901554279),(266,72844901921771755282833553),(269,31435650370190558779121689),(274,19275915559573570128121376235560943661),(278,103065427659189656555765810),(295,35667591683584768331816985),(296,12282306708),(306,15772164140),(310,135254628802747),(311,693273021577830163784080236563),(316,108203214755541699262930991),(326,16107044949),(334,2576083923406989910909086607769608),(349,12953559084),(371,137453249241184),(375,16107044904),(418,15772459196),(462,15495773987504701005869),(486,131951596675096),(495,137454792908896),(497,11342651539),(507,117110941622368),(517,13221773458),(522,990910129817288800),(531,11953940565911115702276),(532,1053968221517553861),(541,1753287),(552,129206912032864),(563,14698168466),(564,15771910290),(573,126941195970631135958433804),(580,13134568225872584286281),(589,1532088),(599,114912656490593),(618,12544200349672429617172),(624,35062649221489629466271800),(647,2056421),(664,99135754568056224639819793),(667,119311441764448),(670,119311307055200),(673,119311374155873),(678,1080970026058719344),(693,1548332),(697,121510733455456),(702,14832803936),(717,12913288357382577635358),(726,1004422578033639521),(739,999920078052130912),(756,864794493890797632),(762,1067482318732836966),(769,16577388646),(777,32644797613786116519206953),(785,163424709612943488351884935172),(844,1612349146651205702),(855,51509674088281491799233474916081860612),(890,990911777406320684),(938,137455464013971),(946,14499438098204019703812),(951,15089733908562725355524),(954,13208332683068834390054),(957,277327586008310771481005129734),(958,3547417),(977,1802427),(979,16175112385),(983,3547421),(986,32039744327097051387052036),(987,137453383598263),(989,16845570072),(994,869295895366516764),(996,3547433),(997,262473817026188621641226010630),(1002,3547437),(1003,3514697),(1013,3383611),(1017,262470491963644302907209203716),(1021,13208332681419566948390),(1023,3547457),(1040,12953395363),(1045,12684099642),(1047,3514709),(1049,3383639),(1061,3514721),(1065,3449189),(1091,26296534919090384597655577),(1097,1053962173263904832),(1110,101709120864280),(1114,108863933407334),(1143,1067470223769706644),(1217,6752301057431114416230),(1246,16175112412),(1272,132503030800542),(1274,106114684625056),(1300,16577429688),(1309,13872483025365921890329),(1310,16779018433),(1311,1974501),(1318,1080992568262172784),(1321,16779149505),(1325,864796144299327633),(1329,3416405),(1334,3481957),(1341,3383607),(1344,3383655),(1353,9224480039473044013205),(1359,3449209),(1362,14161477780),(1364,117110606332051),(1380,101715093749800),(1385,11678236689),(1394,14765490363),(1396,1876180),(1400,3416421),(1401,1053963823135326272),(1409,9076626847213192241302),(1413,117109935120537),(1437,1053963823135244342),(1450,1603340847884836900),(1451,1053963823134998552),(1465,1067472971340054592),(1493,102762421346442267177754644),(1537,113643380997842478062567465),(1551,137455463973027),(1558,102762974726248130400165907),(1577,1053962173263822902),(1583,19275996696640531701773554442528407620),(1585,1080992568060772464),(1593,1581239),(1598,1053962173263708200),(1624,89464347826477860678557704),(1633,13872483023715849142297),(1649,137455464046739),(1660,287236245069096510587331256361),(1665,693273020434064477219677478917),(1684,12953469097),(1697,14698586300),(1744,15772459204),(1771,102762421346442267177754649),(1806,132507124736176),(1810,16778895548),(1822,116558433886297),(1845,15302557813),(1847,113945095817803035383988232),(1849,13134545706773861965860),(1854,13208400238713586335751),(1887,107598678076772488548032553),(1936,9224480051020600803506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xfc2cd807b0b6d 0xd8201fc7831086 0x11ea031c25f0286 0x27a025c04b0942) (w 0x9e40ea825d00f2 0xd6c03181430256 0x2dc025805d06c2 0x1fac3ea882f1756)) (q (w 0x214c36084b70972 0x504427885910ae 0x105c2b685cf0912 0x6bc385822c8097) (w 0x2444274063896e 0x18c03380a70fe6 0x193c0ad80b7015e 0x1b6c168804b0cae))) (q (q (w 0x105c2e7852f0c4e 0x15b406b881110ba 0xdc44ca802f116e 0xf402f404b9056) (w 0xc8c2f4804b12ca 0x14017856d03ca 0x265445b800f009a 0x84400580491332)) (q (w 0x1c940fb403d8006 0x584025c13515e6 0x13c202fc0c31616 0x178420882f90096) (w 0x12e06185cf0db6 0xd6c62f841b00b9 0x13fc36084bd0b6a 0x44181830109fa)))) (q (q (q (w 0x173c219822505a2 0x2a043ba88330fd6 0x4412889648023 0x213c57888850062) (w 0x1b6c4ca88b70096 0xdc4024852f0c4e 0x2b240628aa51056 0x21c57940118422)) (q (w 0x1924018c7270b06 0x1bc02f89a10022 0x134061803d02ce 0x140058999005e) (w 0x296a008c0030116 0x1042a889830f46 0x1a9470e84af16e6 0x13c0c289f10026))) (q (q (w 0x4400b815900d6 0x22c002800b0186 0x95406f40118006 0x29b473985e104ae) (w 0x105c418882d0f5e 0x70a01ec5cf1bae 0x10625f81530186 0xdc31182790d5d)) (q (w 0x12c054810501fe 0x29ec540877d0082 0xb443818883111e 0x6c3728995065e) (w 0x2d540ea84bf1056 0xde31385cf0db6 0x1bc01b87b712c9 0xde25f808b0186))))) (q (q (q (q (w 0x2c0c11380cb0059 0xb6c0548a9303f2 0xb6c02389f104a2 0x221466183230396) (w 0xdc42c8af10efa 0x30c37288eb02a6 0x72c270402d8116 0x1f2c02b87b50b1a)) (q (w 0x22dc5aa85e103aa 0x173c4d08433044a 0xde29786270db6 0x14c413d814b01a5) (w 0x2a043eb87750d32 0xdc42788571066 0x2dcc3938af30c6a 0x10cc0e68095044a))) (q (q (w 0x265401689a10a86 0x20ac2e7801b0326 0x23ac01e816700de 0x1b9400180c30db6) (w 0x4400286270a5e 0xbc026800f1332 0x30c018401b8016 0x44475803d02ce)) (q (w 0x189c00d86490db6 0x14026800f1332 0xc045800b005e 0x15443d183d8801f) (w 0x2145b980650232 0x4c3528e1d095e 0x5c027818513e2 0x22c03581590186)))) (q (q (q (w 0x140058003001e 0x6da001c0050eae 0xd340ca83fb040e 0x11a40c5400b832e) (w 0x2084243801d1552 0x30c5298a3d0722 0x3e001834d000a 0x460bd821503a1)) (q (w 0xfea009c0a50049 0x4600883f902e6 0xd24008800f0015 0x72005c0030722) (w 0xf840028013016a 0xe441a480110186 0xa005c00b0006 0xcb467c400f81ee))) (q (q (w 0x59c00e828d0f8a 0x44005800f1cd6 0xbc061839101c6 0x2e0018349000a) (w 0xfa007c75705dd 0x6640e840118eca 0xd1c16289f507f2 0x389451e806118fa)) (q (w 0x30c529865b0722 0x3b44568a288027 0x89a00bc39107c2 0x7440bc8081041e) (w 0x208416289f507f2 0x6e1c880e3068e 0x6240828c2d0021 0xf43be8a631096)))))) (q (q (q (q (q (w 0x7540ee80b30436 0x59c4478885111a 0x151c2bb870300aa 0x229c4948c7d065e) (w 0x14cc0c9801b125e 0x19247128013002e 0xe440718a3d0aca 0x196c372860f0db6)) (q (w 0x184a008c0c314a6 0x239c5ab832d1c7a 0x3afc57888850222 0x192451e865b0022) (w 0xe4407180c314a6 0x3c008c6e50db6 0xc01780050016 0x221408883cc8027))) (q (q (w 0x440098ebf15e2 0x294c32486db0dca 0xc002802f0186 0x48c007400b8016) (w 0x3e0058003000a 0x4600581230005 0x16b425f81c10be9 0x60c027817b02f2)) (q (w 0x350c01d8a4d01c6 0x30c5298a3d0722 0xc0028011006a 0x3c108800b02b2) (w 0x66a005c0050eae 0x1d5c01a400f8aa2 0x443ab8a4c8023 0x30c03e8265147a)))) (q (q (q (w 0xe001800b000a 0x2e00080058e9e 0xe445a829d12f1 0x10ec19b86130152) (w 0x23bc05189df1422 0x1b4c3dd89910c92 0x1cbc28985370a7a 0x4f451e8ae518c6)) (q (w 0x15f422883910046 0x6d400582ef006a 0x14001802f0ea2 0xa002c0030e9a) (w 0x44ef400b8e9a 0x15f46a186f48023 0x1600282bb0016 0xc3a8874d0369))) (q (q (w 0x2c0044005800a 0xe001874f000a 0x338c05d40058bb6 0x31c17c40098982) (w 0x4e2f680028017 0x17c41f1802705f1 0x5e00180c50696 0x6e4bc875912c9)) (q (w 0x10a200ec75501cd 0x9600185f300e2 0xa013c5ef0005 0x14213402d8cd2) (w 0xc62f88002805f 0xa01bc65d0005 0x28fc001403b937a 0xfe2148002807b))))) (q (q (q (q (w 0xa020cda10005 0x1e9c001404795d2 0x12e28780028093 0xa014c0290005) (w 0x274001404d868a 0x1560908002809f 0x322001c0190005 0xe47374005800a)) (q (w 0x76a00ccc030c66 0x40c396840b09d2 0x9c027804b0ad6 0xa44b24027809e) (w 0x130429b80528053 0xfc01b8726809f 0x15f40258415009e 0x43a6808a809f))) (q (q (w 0x15e02582e680a7 0x4b40fd88870015 0xbbc50889a91322 0x14c1a7849b0e9a) (w 0x9c02780690002 0x400d874f00ae 0x12005c74f00ae 0x2401f40058722)) (q (w 0x12c0098031006e 0x3c82004c00b02b2 0xb401b82db00b6 0x2e301804b0026) (w 0x10144d6800d0031 0x2c004401b8806 0xb401b8f208013 0x3ac2b985c68063)))) (q (q (q (w 0x14e07b8008809f 0x15e06280750005 0x7202dc0090e9e 0x2429c84bf018a) (w 0x7602d81590096 0x119a02ec03700e1 0x12c2608ce3183e 0x144016802480bf)) (q (w 0x17c01f80c50096 0x2400b805d02b2 0x943ad8af2804b 0x7400b843b00ba) (w 0x5e02d80530012 0x9b40d1807f0131 0x14f4001804f01d6 0x2402d8159002e))) (q (q (w 0x4c02580308007 0x11c00580028013 0x2e025820c8007 0x4e025802d02d5) (w 0x10200bc04b0365 0x12d4036401d8822 0xc235800e804b 0x8406788bc801f)) (q (w 0xba00fc003003e 0x86658876f100e 0x2842016c00105dd 0x12c002402f8002) (w 0x1532002c049006a 0x1d3400240318092 0x163ab8004806b 0x8c63e83470029))))))) (q (q (q (q (q (w 0x12c1c8804d1c4a 0x10a00ac035000a 0x2c0eb85650142 0x12c1c88a3d009a) (w 0x54003861d0ce2 0xc01a800500d2 0x1b446948928800b 0x8c030800f025e)) (q (w 0x389459d8c5312de 0xe440248a3d009a 0x144b488e70096 0x1600186e5006a) (w 0x141c887570061 0x1c1fb8046800f 0x11ac0d54005800a 0x31cc00240078006))) (q (q (w 0x2e0708124800b 0x1d44002874d1351 0x7426a400f817a 0x7602583de802b) (w 0x8e002803d1351 0x2bcc0a880330081 0x12c037803b0052 0x8a018c0051352)) (q (w 0x5e00b80338eae 0xdc0a880070391 0x1a4c02a801d0052 0x3c009804b0046) (w 0xcc04d401d800a 0xcc00e4029800a 0x12c0038008803b 0x6340c480248013)))) (q (q (q (w 0x1b740a8815312ca 0x223c3be88831066 0x154415839d14c6 0x2cc4428033001e) (w 0x2a7c01480170a5a 0x23ac00e81671476 0x1401186e50c2a 0x159400a40258006)) (q (w 0x1c44980370e4e 0x298c0258013004a 0x14b451d80b3110a 0xcc00b801d02ce) (w 0x1a4c37288eb001e 0xc00280230c2a 0xb6c3ab8008800f 0x1a4c00380f102a2))) (q (q (w 0x1400788eb0046 0x112004c75b000f 0x1df43e483f3073e 0x4e00181fb0ffe) (w 0x2e00381fb0015 0x1f24681826f0041 0x220c447801f0efa 0x64127870308e2)) (q (w 0xe430e86e50036 0x43a00ac0030866 0x2b4a000c0030002 0xc843bd817702ea) (w 0x5bc06581e303d6 0x13f473e87fb08e2 0x218c0d8844d022e 0x54400988171076))))) (q (q (w 0x5435886b30002 0x74c01c802f0866 0x187414f802b0022 0x1b940078759005a) (w 0x6440fd8009099a 0x1c005802706f2 0x1a2000c00d0006 0x602380010012)) (w 0x140008059000d 0x1d6c3a780308003 0x11c00080570eae 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h60 h64 h66 h82 h90 h100 h113 h116 h122 h126
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z952,Z4133,Z952,Z952⟩,(R Z1658 u128 128),Z2620⟩,⟨⟨(R u71 Z365 71),Z3854,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1158 71),(R u101 Z1934 101),Z2834⟩,⟨⟨Z570,Z3956,Z570,Z570⟩,Z1346,Z2197,(R Z3050 u124 124)⟩,⟨⟨(R u71 Z746 71),(R Z4053 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u90 Z1531 90),(R u126 Z2371 126),Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z995,Z4157,Z995,Z995⟩,Z1732,(R u60 Z2658 60)⟩,⟨⟨(R u65 Z427 65),Z3896,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1194,Z2022,Z2901⟩,⟨⟨Z595,Z3975,Z595,Z595⟩,Z1393,(R u60 Z2233 60),(R u126 Z3193 126)⟩,⟨⟨Z790,Z4071,Z790,Z790⟩,Z1554,Z2412,Z3432⟩⟩,⟨⟨⟨Z184,Z3746,Z184,Z184⟩,Z1051,Z1819,(R u101 Z2736 101)⟩,⟨⟨(R u90 Z478 90),Z3919,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1223,(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨Z653,Z3994,Z653,Z653⟩,Z1425,(R (R Z2273 u100 100) u124 124),(R Z3258 u128 128)⟩,⟨⟨Z811,Z4091,Z811,Z811⟩,Z1584,Z2474,Z3508⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3791,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1102,(R u101 Z1892 101),(R u126 Z2790 126)⟩,⟨⟨Z525,Z3939,Z525,Z525⟩,(R u121 (R u90 Z1271 90) 121),Z2150,Z2999⟩,⟨⟨Z704,Z4013,Z704,Z704⟩,Z1472,(R u101 Z2322 101),Z3317⟩,⟨⟨(R Z889 u26 26),(R Z4113 u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,Z1606,Z2562,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,Z4139,Z964,Z964⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2644 u113 113) u116 116)⟩,⟨⟨(R u71 Z369 71),Z3861,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1167 71),(R u101 Z1940 101),Z2841⟩,⟨⟨Z574,Z3963,Z574,Z574⟩,Z1362,Z2218,(R u57 Z3123 57)⟩,⟨⟨Z759,Z4057,Z759,Z759⟩,(R u126 Z1535 126),Z2377,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1018 u82 82) u116 116),Z1755,(R u60 Z2662 60)⟩,⟨⟨Z440,Z3900,Z440,Z440⟩,Z1198,Z2052,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z599,Z3982,Z599,Z599⟩,(R u60 Z1401 60),(R u60 Z2237 60),(R (R u126 (R Z3206 u122 122) 126) u128 128)⟩,⟨⟨Z796,Z4075,Z796,Z796⟩,Z1559,Z2420,Z3437⟩⟩,⟨⟨⟨Z264,Z3756,Z264,Z264⟩,(R Z1072 u69 69),Z1839,Z2753⟩,⟨⟨(R Z488 u66 66),Z3923,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1228,(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨Z673,Z4001,Z673,Z673⟩,(R u90 Z1432 90),(R u37 Z2278 37),(R Z3262 u128 128)⟩,⟨⟨(R u65 Z849 65),Z4095,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1589,(R Z2485 u128 128),Z3515⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3818,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1128 u82 82),(R u101 Z1899 101),(R u126 Z2796 126)⟩,⟨⟨Z535,Z3944,Z535,Z535⟩,(R u121 Z1279 121),Z2161,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z716 7),(R Z4038 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1495,Z2336,Z3322⟩,⟨⟨Z922,Z4117,Z922,Z922⟩,(R u64 Z1615 64),Z2567,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3653,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,Z4143,Z970,Z970⟩,Z1712,Z2650⟩,⟨⟨(R u1 Z389 1),Z3866,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1174 71),(R u37 (R u7 Z1971 7) 37),Z2858⟩,⟨⟨Z578,Z3967,Z578,Z578⟩,Z1366,Z2222,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z770,Z4061,Z770,Z770⟩,(R u126 (R u90 Z1539 90) 126),Z2386,Z3385⟩⟩,⟨⟨⟨Z156,Z3715,Z156,Z156⟩,(R (R Z1022 u82 82) u116 116),Z1765,Z2666⟩,⟨⟨Z451,Z3906,Z451,Z451⟩,Z1206,(R Z2060 u100 100),(R u57 Z2916 57)⟩,⟨⟨Z626,Z3986,Z626,Z626⟩,Z1411,Z2241,Z3211⟩,⟨⟨Z800,Z4083,Z800,Z800⟩,Z1566,Z2434,Z3465⟩⟩,⟨⟨⟨Z293,Z3776,Z293,Z293⟩,Z1089,(R u37 Z1873 37),Z2765⟩,⟨⟨Z499,Z3927,Z499,Z499⟩,(R u57 Z1248 57),Z2126,(R u121 Z2938 121)⟩,⟨⟨Z678,(R Z4005 u100 100),Z678,Z678⟩,Z1447,(R u101 Z2304 101),(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z865,(R Z4103 u100 100),Z865,Z865⟩,Z1594,(R u57 Z2493 57),Z3528⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3824,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1137 7),(R u37 Z1906 37),Z2806⟩,⟨⟨Z544,(R Z3948 u100 100),Z544,Z544⟩,(R u90 Z1320 90),(R Z2168 u122 122),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z725 7),Z4042,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1500,(R Z2353 u62 62),Z3328⟩,⟨⟨Z932,Z4121,Z932,Z932⟩,(R u64 Z1625 64),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3661,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z987,Z4149,Z987,Z987⟩,Z1727,Z2654⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1184,(R u101 (R u71 Z1997 71) 101),(R u64 Z2867 64)⟩,⟨⟨Z588,Z3971,Z588,Z588⟩,Z1389,Z2227,(R u121 Z3144 121)⟩,⟨⟨Z775,(R Z4067 u100 100),Z775,Z775⟩,(R u126 (R u90 Z1544 90) 126),Z2406,Z3394⟩⟩,⟨⟨⟨Z161,Z3722,Z161,Z161⟩,Z1032,Z1791,(R u37 Z2710 37)⟩,⟨⟨Z467,Z3910,Z467,Z467⟩,Z1217,(R u57 Z2074 57),(R u57 Z2920 57)⟩,⟨⟨(R Z647 u69 69),Z3990,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1415 u26 26),Z2253,Z3237⟩,⟨⟨Z804,Z4087,Z804,Z804⟩,Z1580,Z2462,Z3500⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3783,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1097,(R u37 (R Z1888 u5 5) 37),Z2780⟩,⟨⟨Z512,Z3931,Z512,Z512⟩,(R u57 Z1254 57),Z2141,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z690,Z4009,Z690,Z690⟩,Z1468,(R u101 Z2313 101),(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z877,(R Z4107 u100 100),Z877,Z877⟩,Z1600,(R u57 Z2506 57),Z3547⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3833,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1146 7),(R u37 Z1915 37),Z2824⟩,⟨⟨Z548,Z3952,Z548,Z548⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2191,(R u121 Z3038 121)⟩,⟨⟨(R u71 Z739 71),Z4046,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1514,(R u126 Z2365 126),Z3337⟩,⟨⟨Z945,Z4125,Z945,Z945⟩,(R Z1654 u128 128),Z2615,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z954,Z4134,Z954,Z954⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u113 113) u116 116)⟩,⟨⟨(R u71 Z366 71),Z3858,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1161 71),(R u101 Z1936 101),Z2836⟩,⟨⟨Z571,Z3959,Z571,Z571⟩,Z1349,Z2201,(R u60 Z3076 60)⟩,⟨⟨(R u71 Z748 71),Z4054,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u90 Z1532 90),(R u126 Z2372 126),Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3674,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z996,Z4158,Z996,Z996⟩,Z1734,Z2659⟩,⟨⟨(R u65 Z428 65),Z3897,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1195,Z2029,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z596,Z3976,Z596,Z596⟩,Z1394,Z2234,(R u126 Z3194 126)⟩,⟨⟨Z791,Z4072,Z791,Z791⟩,Z1555,Z2414,Z3433⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3752,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1054,Z1822,(R u101 Z2742 101)⟩,⟨⟨Z479,Z3920,Z479,Z479⟩,Z1225,(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨Z657,Z3995,Z657,Z657⟩,Z1426,(R (R Z2274 u100 100) u124 124),(R Z3259 u128 128)⟩,⟨⟨(R u1 Z814 1),Z4092,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1585,Z2479,Z3509⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3792,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1104,(R u101 Z1895 101),Z2791⟩,⟨⟨Z526,Z3940,Z526,Z526⟩,(R u121 Z1274 121),Z2152,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z705,Z4016,Z705,Z705⟩,Z1475,Z2325,Z3318⟩,⟨⟨Z917,Z4114,Z917,Z917⟩,(R u64 Z1610 64),Z2563,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,Z4140,Z966,Z966⟩,(R u101 (R u65 Z1692 65) 101),(R Z2646 u113 113)⟩,⟨⟨(R u71 Z370 71),Z3862,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1169 71),(R u101 Z1941 101),Z2843⟩,⟨⟨Z575,Z3964,Z575,Z575⟩,Z1363,Z2219,(R u57 Z3124 57)⟩,⟨⟨Z761,Z4058,Z761,Z761⟩,(R u126 Z1536 126),Z2382,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1019 u82 82) u116 116),(R (R Z1760 u66 66) u100 100),Z2663⟩,⟨⟨Z441,Z3901,Z441,Z441⟩,Z1199,Z2053,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z602,Z3983,Z602,Z602⟩,Z1402,Z2238,(R (R u126 (R Z3207 u122 122) 126) u128 128)⟩,⟨⟨Z797,Z4078,Z797,Z797⟩,Z1560,Z2427,Z3439⟩⟩,⟨⟨⟨Z267,Z3762,Z267,Z267⟩,(R Z1073 u69 69),Z1842,Z2754⟩,⟨⟨Z493,Z3924,Z493,Z493⟩,Z1229,Z2112,(R u57 Z2929 57)⟩,⟨⟨Z675,Z4002,Z675,Z675⟩,(R u90 Z1434 90),(R u37 Z2287 37),Z3263⟩,⟨⟨(R u65 Z851 65),Z4096,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1590,(R Z2486 u128 128),Z3519⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3820,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1129,(R u101 Z1901 101),(R u126 Z2797 126)⟩,⟨⟨Z538,Z3945,Z538,Z538⟩,(R u121 Z1280 121),(R Z2164 u122 122),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z720 7),Z4039,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1496,Z2340,Z3324⟩,⟨⟨Z924,Z4118,Z924,Z924⟩,(R u64 Z1616 64),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,Z4146,Z973,Z973⟩,Z1723,Z2651⟩,⟨⟨(R u1 Z398 1),Z3868,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1175 71),(R u37 (R u7 Z1973 7) 37),Z2859⟩,⟨⟨Z579,(R Z3968 u100 100),Z579,Z579⟩,Z1379,Z2223,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z771,Z4064,Z771,Z771⟩,(R u126 Z1541 126),Z2392,Z3386⟩⟩,⟨⟨⟨Z157,Z3716,Z157,Z157⟩,Z1023,Z1773,(R u60 Z2667 60)⟩,⟨⟨Z453,Z3907,Z453,Z453⟩,Z1210,Z2064,(R u57 Z2917 57)⟩,⟨⟨Z628,(R Z3987 u100 100),Z628,Z628⟩,(R u60 Z1412 60),(R u60 Z2242 60),(R u64 Z3219 64)⟩,⟨⟨Z801,Z4084,Z801,Z801⟩,Z1571,Z2435,Z3477⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3778,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1092,(R u37 Z1876 37),Z2766⟩,⟨⟨Z500,Z3928,Z500,Z500⟩,(R u57 Z1250 57),Z2138,(R u121 Z2940 121)⟩,⟨⟨Z681,Z4006,Z681,Z681⟩,Z1459,(R u101 Z2307 101),(R u64 Z3272 64)⟩,⟨⟨Z868,(R Z4104 u100 100),Z868,Z868⟩,Z1595,(R u57 Z2497 57),Z3530⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3825,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),(R u37 Z1910 37),Z2807⟩,⟨⟨Z545,Z3949,Z545,Z545⟩,(R u90 Z1326 90),(R Z2169 u122 122),(R u57 Z3015 57)⟩,⟨⟨Z728,Z4043,Z728,Z728⟩,Z1502,Z2356,Z3331⟩,⟨⟨Z935,Z4122,Z935,Z935⟩,Z1627,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3601⟩⟩⟩,⟨⟨⟨⟨Z61,Z3663,Z61,Z61⟩,⟨Z991,Z4152,Z991,Z991⟩,Z1728,(R u60 Z2655 60)⟩,⟨⟨(R u65 Z421 65),Z3883,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1187,(R u101 (R u71 Z1999 71) 101),Z2882⟩,⟨⟨Z591,Z3972,Z591,Z591⟩,Z1390,(R u60 Z2229 60),(R u121 Z3149 121)⟩,⟨⟨Z776,Z4068,Z776,Z776⟩,(R u126 (R u90 Z1545 90) 126),Z2408,Z3403⟩⟩,⟨⟨⟨Z162,Z3724,Z162,Z162⟩,Z1038,(R Z1813 u100 100),(R u37 Z2712 37)⟩,⟨⟨(R u90 Z469 90),Z3914,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1219,(R u57 Z2076 57),(R u57 Z2921 57)⟩,⟨⟨(R Z649 u69 69),Z3991,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u90 Z1421 90),Z2256,Z3254⟩,⟨⟨Z805,Z4088,Z805,Z805⟩,Z1581,Z2463,Z3501⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3784,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1098,(R u101 Z1889 101),(R u126 Z2781 126)⟩,⟨⟨Z519,Z3932,Z519,Z519⟩,(R u121 (R u90 Z1265 90) 121),Z2142,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z691,Z4010,Z691,Z691⟩,Z1469,(R u101 Z2316 101),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z880,(R Z4108 u100 100),Z880,Z880⟩,Z1603,Z2541,Z3550⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3835,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1148 7),Z1931,Z2830⟩,⟨⟨Z554,Z3953,Z554,Z554⟩,(R (R u90 (R Z1339 u82 82) 90) u122 122),Z2193,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z740 71),Z4049,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1523 u26 26) u62 62),Z2366,Z3338⟩,⟨⟨Z947,Z4130,Z947,Z947⟩,(R Z1655 u128 128),Z2616,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,Z4135,Z958,Z958⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2642 u113 113) u116 116)⟩,⟨⟨(R u71 Z367 71),Z3859,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1163 71),(R u101 Z1937 101),Z2837⟩,⟨⟨Z572,Z3960,Z572,Z572⟩,Z1355,Z2207,Z3105⟩,⟨⟨(R u71 Z751 71),Z4055,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u126 (R u90 Z1533 90) 126),(R u126 Z2374 126),Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,Z4161,Z1002,Z1002⟩,Z1735,Z2660⟩,⟨⟨(R u65 Z430 65),Z3898,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1196,Z2035,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z597,Z3979,Z597,Z597⟩,Z1399,(R u60 Z2235 60),(R u126 Z3204 126)⟩,⟨⟨Z794,Z4073,Z794,Z794⟩,Z1556,Z2415,Z3434⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3753,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1056,Z1827,(R u101 Z2746 101)⟩,⟨⟨(R u90 Z482 90),Z3921,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1226,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨Z659,Z3998,Z659,Z659⟩,Z1428,(R (R Z2275 u100 100) u124 124),(R Z3260 u128 128)⟩,⟨⟨(R u1 Z823 1),Z4093,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1586,(R Z2482 u128 128),Z3510⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3805,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1116,(R u101 Z1896 101),(R u126 Z2793 126)⟩,⟨⟨Z529,Z3941,Z529,Z529⟩,(R u121 Z1276 121),Z2156,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z713 7),Z4035,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1476,Z2329,Z3319⟩,⟨⟨Z919,Z4115,Z919,Z919⟩,(R u64 Z1613 64),Z2564,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z968,Z4141,Z968,Z968⟩,(R u101 (R u65 Z1698 65) 101),Z2648⟩,⟨⟨Z386,Z3863,Z386,Z386⟩,(R u71 Z1171 71),Z1957,Z2850⟩,⟨⟨Z576,Z3965,Z576,Z576⟩,Z1364,Z2220,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z764,Z4059,Z764,Z764⟩,(R u90 Z1537 90),Z2383,Z3382⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,(R (R Z1020 u82 82) u116 116),(R (R Z1761 u66 66) u100 100),(R u60 Z2664 60)⟩,⟨⟨Z444,Z3902,Z444,Z444⟩,Z1200,Z2057,(R u57 Z2914 57)⟩,⟨⟨Z605,Z3984,Z605,Z605⟩,(R u60 Z1403 60),(R u60 Z2239 60),(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨Z798,(R Z4079 u100 100),Z798,Z798⟩,Z1564,Z2430,Z3452⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3763,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1076,Z1843,Z2757⟩,⟨⟨Z496,Z3925,Z496,Z496⟩,Z1231,Z2117,(R u121 Z2935 121)⟩,⟨⟨Z676,Z4003,Z676,Z676⟩,Z1437,(R u37 Z2290 37),(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨(R u65 Z854 65),Z4101,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1591,(R Z2487 u128 128),Z3521⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3821,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1132 7),(R u101 (R Z1904 u69 69) 101),(R u126 Z2799 126)⟩,⟨⟨Z540,Z3946,Z540,Z540⟩,(R u90 Z1315 90),(R Z2166 u122 122),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z722 7),Z4040,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1497,Z2342,Z3325⟩,⟨⟨Z926,Z4119,Z926,Z926⟩,(R u64 Z1619 64),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3658,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z977,Z4147,Z977,Z977⟩,Z1724,(R u60 Z2652 60)⟩,⟨⟨Z410,Z3875,Z410,Z410⟩,Z1182,(R u37 (R u7 Z1974 7) 37),Z2862⟩,⟨⟨Z583,Z3969,Z583,Z583⟩,Z1384,Z2225,(R u121 Z3142 121)⟩,⟨⟨Z772,Z4065,Z772,Z772⟩,(R u126 Z1542 126),Z2395,Z3388⟩⟩,⟨⟨⟨Z158,Z3718,Z158,Z158⟩,Z1025,Z1787,Z2700⟩,⟨⟨Z455,Z3908,Z455,Z455⟩,Z1213,(R u57 Z2067 57),(R u57 Z2918 57)⟩,⟨⟨Z635,Z3988,Z635,Z635⟩,(R u60 Z1413 60),(R u60 Z2243 60),(R u64 Z3220 64)⟩,⟨⟨Z802,Z4085,Z802,Z802⟩,Z1572,(R u64 Z2443 64),Z3488⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3780,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1094,(R u37 Z1879 37),Z2769⟩,⟨⟨Z503,Z3929,Z503,Z503⟩,(R u57 Z1251 57),Z2139,(R u121 Z2941 121)⟩,⟨⟨Z684,Z4007,Z684,Z684⟩,Z1461,(R u101 Z2310 101),(R u64 Z3274 64)⟩,⟨⟨Z871,(R Z4105 u100 100),Z871,Z871⟩,Z1597,(R u57 Z2499 57),Z3534⟩⟩,⟨⟨⟨Z334,Z3829,Z334,Z334⟩,(R u7 Z1141 7),(R u37 Z1911 37),Z2810⟩,⟨⟨Z546,Z3950,Z546,Z546⟩,(R (R u90 (R Z1336 u82 82) 90) u122 122),Z2170,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z733 71),Z4044,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1503,(R u126 Z2358 126),Z3333⟩,⟨⟨Z938,Z4123,Z938,Z938⟩,Z1633,Z2594,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,Z4153,Z992,Z992⟩,Z1729,(R u60 Z2656 60)⟩,⟨⟨(R u65 Z422 65),Z3890,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1189,(R u101 (R u71 Z2000 71) 101),Z2888⟩,⟨⟨Z593,Z3973,Z593,Z593⟩,Z1391,(R u60 Z2231 60),(R u121 Z3150 121)⟩,⟨⟨Z777,Z4069,Z777,Z777⟩,(R u126 Z1546 126),Z2409,Z3410⟩⟩,⟨⟨⟨Z163,Z3733,Z163,Z163⟩,(R Z1046 u5 5),(R Z1814 u100 100),Z2722⟩,⟨⟨(R u90 Z472 90),(R Z3915 u100 100),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1221,(R u57 Z2080 57),(R u57 Z2922 57)⟩,⟨⟨(R Z651 u69 69),Z3992,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u90 Z1422 90),Z2262,Z3255⟩,⟨⟨Z806,Z4089,Z806,Z806⟩,Z1582,Z2465,Z3505⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3786,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1100,(R u101 Z1890 101),(R u126 Z2784 126)⟩,⟨⟨Z522,Z3937,Z522,Z522⟩,(R u121 (R u90 Z1268 90) 121),Z2143,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z696,Z4011,Z696,Z696⟩,Z1470,(R u101 Z2317 101),(R u64 Z3284 64)⟩,⟨⟨Z883,(R Z4109 u100 100),Z883,Z883⟩,Z1604,Z2559,Z3572⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3840,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1149 7),(R u101 Z1932 101),Z2832⟩,⟨⟨Z568,Z3954,Z568,Z568⟩,(R (R u90 (R Z1340 u82 82) 90) u122 122),Z2194,(R u121 Z3040 121)⟩,⟨⟨(R u71 Z742 71),Z4050,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u90 Z1527 90),(R u126 Z2367 126),Z3339⟩,⟨⟨Z948,Z4131,Z948,Z948⟩,(R Z1656 u128 128),Z2618,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,Z4136,Z961,Z961⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u71 Z368 71),Z3860,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1165 71),(R u101 Z1939 101),Z2839⟩,⟨⟨Z573,Z3961,Z573,Z573⟩,Z1358,Z2217,(R u57 Z3118 57)⟩,⟨⟨Z758,Z4056,Z758,Z758⟩,Z1534,(R u126 Z2375 126),Z3357⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1017 u82 82),Z4164,(R Z1017 u82 82),(R Z1017 u82 82)⟩,Z1737,(R u60 Z2661 60)⟩,⟨⟨Z436,Z3899,Z436,Z436⟩,Z1197,Z2051,(R Z2909 u128 128)⟩,⟨⟨Z598,Z3980,Z598,Z598⟩,Z1400,Z2236,(R (R u126 (R Z3205 u122 122) 126) u128 128)⟩,⟨⟨Z795,Z4074,Z795,Z795⟩,Z1558,Z2418,Z3436⟩⟩,⟨⟨⟨Z261,Z3754,Z261,Z261⟩,(R Z1070 u69 69),Z1834,(R Z2748 u113 113)⟩,⟨⟨(R u90 Z485 90),Z3922,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1227,(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨Z670,Z4000,Z670,Z670⟩,(R u90 Z1431 90),Z2276,(R Z3261 u128 128)⟩,⟨⟨Z833,Z4094,Z833,Z833⟩,Z1588,(R Z2484 u128 128),Z3512⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3806,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1127 u82 82),(R u101 Z1898 101),(R u126 Z2794 126)⟩,⟨⟨Z531,Z3943,Z531,Z531⟩,(R u121 Z1277 121),Z2158,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z714 7),Z4037,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1494,Z2330,Z3321⟩,⟨⟨Z921,Z4116,Z921,Z921⟩,Z1614,Z2565,Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3652,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z969,Z4142,Z969,Z969⟩,(R u101 (R u65 Z1703 65) 101),(R u60 Z2649 60)⟩,⟨⟨Z387,Z3864,Z387,Z387⟩,(R u71 Z1172 71),(R u37 (R u7 Z1962 7) 37),Z2855⟩,⟨⟨Z577,Z3966,Z577,Z577⟩,Z1365,Z2221,(R u126 (R u121 Z3136 121) 126)⟩,⟨⟨Z769,Z4060,Z769,Z769⟩,(R u90 Z1538 90),Z2385,Z3384⟩⟩,⟨⟨⟨Z155,Z3713,Z155,Z155⟩,(R Z1021 u116 116),(R (R Z1762 u66 66) u100 100),(R u60 Z2665 60)⟩,⟨⟨Z447,Z3905,Z447,Z447⟩,Z1201,(R Z2059 u100 100),(R u57 Z2915 57)⟩,⟨⟨Z609,Z3985,Z609,Z609⟩,(R u60 Z1404 60),(R u60 Z2240 60),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨⟨Z799,(R Z4080 u100 100),Z799,Z799⟩,Z1565,Z2432,Z3458⟩⟩,⟨⟨⟨Z287,Z3775,Z287,Z287⟩,Z1088,Z1844,Z2760⟩,⟨⟨Z497,Z3926,Z497,Z497⟩,Z1235,Z2122,(R u121 Z2937 121)⟩,⟨⟨Z677,Z4004,Z677,Z677⟩,(R Z1445 u124 124),Z2299,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R (R Z859 u82 82) u113 113),Z4102,(R (R Z859 u82 82) u113 113),(R (R Z859 u82 82) u113 113)⟩,Z1592,(R u57 Z2490 57),Z3524⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3823,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1135 7),Z1905,Z2802⟩,⟨⟨Z541,Z3947,Z541,Z541⟩,(R u90 Z1317 90),(R Z2167 u122 122),(R u57 Z3013 57)⟩,⟨⟨(R u7 Z723 7),Z4041,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1498,Z2347,Z3327⟩,⟨⟨Z930,Z4120,Z930,Z930⟩,(R u64 Z1624 64),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3660,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,Z4148,Z986,Z986⟩,Z1726,Z2653⟩,⟨⟨(R u65 Z415 65),Z3880,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1183,(R u101 (R u71 Z1988 71) 101),Z2863⟩,⟨⟨Z584,Z3970,Z584,Z584⟩,Z1388,(R u60 Z2226 60),(R u121 Z3143 121)⟩,⟨⟨Z774,Z4066,Z774,Z774⟩,(R u90 Z1543 90),Z2404,Z3390⟩⟩,⟨⟨⟨Z159,Z3721,Z159,Z159⟩,Z1028,Z1788,(R u37 Z2703 37)⟩,⟨⟨Z458,Z3909,Z458,Z458⟩,Z1215,(R u57 Z2070 57),(R u57 Z2919 57)⟩,⟨⟨(R Z646 u69 69),Z3989,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u60 Z1414 60),Z2250,Z3231⟩,⟨⟨Z803,Z4086,Z803,Z803⟩,Z1577,Z2457,Z3495⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3782,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1095,(R u37 Z1880 37),Z2772⟩,⟨⟨Z509,Z3930,Z509,Z509⟩,(R u57 Z1253 57),Z2140,(R u121 Z2944 121)⟩,⟨⟨Z685,Z4008,Z685,Z685⟩,Z1463,(R u101 Z2311 101),(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z876,(R Z4106 u100 100),Z876,Z876⟩,Z1598,(R u57 Z2503 57),Z3536⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3830,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1143 7),(R u37 Z1912 37),Z2811⟩,⟨⟨Z547,Z3951,Z547,Z547⟩,(R (R u90 Z1337 90) u122 122),Z2179,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z736 71),Z4045,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1508,(R u126 Z2361 126),Z3335⟩,⟨⟨Z940,Z4124,Z940,Z940⟩,Z1634,Z2604,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z994,Z4154,Z994,Z994⟩,Z1730,Z2657⟩,⟨⟨(R u65 Z424 65),Z3895,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1193,Z2011,Z2889⟩,⟨⟨Z594,Z3974,Z594,Z594⟩,Z1392,Z2232,(R u126 Z3192 126)⟩,⟨⟨Z788,Z4070,Z788,Z788⟩,Z1553,Z2411,Z3427⟩⟩,⟨⟨⟨Z164,Z3737,Z164,Z164⟩,(R Z1049 u5 5),Z1817,(R u101 Z2729 101)⟩,⟨⟨(R u90 Z476 90),(R Z3916 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,Z1222,(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨⟨Z652,Z3993,Z652,Z652⟩,(R u90 Z1423 90),(R (R Z2270 u100 100) u124 124),Z3257⟩,⟨⟨Z808,Z4090,Z808,Z808⟩,Z1583,Z2472,Z3506⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3789,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1101,(R u101 Z1891 101),(R u126 Z2788 126)⟩,⟨⟨Z523,Z3938,Z523,Z523⟩,(R u121 (R u90 Z1270 90) 121),Z2148,(R u57 Z2954 57)⟩,⟨⟨Z702,Z4012,Z702,Z702⟩,Z1471,(R u101 Z2320 101),(R u64 (R Z3288 u62 62) 64)⟩,⟨⟨(R Z885 u26 26),(R Z4110 u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,Z1605,Z2560,Z3574⟩⟩,⟨⟨⟨Z360,Z3841,Z360,Z360⟩,Z1151,(R u101 Z1933 101),Z2833⟩,⟨⟨Z569,Z3955,Z569,Z569⟩,Z1341,Z2195,(R u121 Z3041 121)⟩,⟨⟨(R u71 Z745 71),Z4052,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u126 Z1530 126),(R u126 Z2369 126),Z3341⟩,⟨⟨Z950,Z4132,Z950,Z950⟩,(R Z1657 u128 128),Z2619,Z3619⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
