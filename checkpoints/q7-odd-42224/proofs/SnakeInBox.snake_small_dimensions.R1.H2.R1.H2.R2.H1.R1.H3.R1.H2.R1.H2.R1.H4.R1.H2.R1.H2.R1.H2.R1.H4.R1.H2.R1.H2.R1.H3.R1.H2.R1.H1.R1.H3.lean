import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2459268 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138553901154406) (lf 286739) (lf 286739)) (lf 93089501971846011145191444) (lf 68725718556749) (lf 8389402689)) (node (lf 29139004497941) (lf 33538661785629) (lf 1062977070777794724) (lf 3260747)) (node (lf 55528894275619) (lf 1646665) (lf 132507057873069) (lf 16912449560)) (node (lf 129204227498147) (lf 6107603027) (lf 1859763) (lf 126456320278586))) (node (node (lf 11074183301) (lf 12819308723) (lf 139103053717709) (lf 3547567)) (node (lf 84628054252200188107194376) (lf 1135011022429847708) (lf 7584161895) (lf 3391845)) (node (lf 99517413531813) (lf 647245) (lf 9298226494919463764140) (lf 139648446742556)) (node (lf 130304812884133) (lf 119311307530437) (lf 860249) (lf 13423370312))) (node (node (lf 109960827576452) (lf 3825541145) (lf 123709622460577) (lf 3457315)) (node (lf 103914654638235) (lf 581699) (lf 132506789404841) (lf 3424633)) (node (lf 56627600613411) (lf 7315497029) (lf 9372026984762097385646) (lf 98967589650476)) (node (lf 16040452267) (lf 53332287332377) (lf 2072701) (lf 125357748158536))) (node (node (lf 1187857) (lf 1548349) (lf 15772475619) (lf 3359035)) (node (lf 10805805200) (lf 112713432342661) (lf 15772442795) (lf 17046683655)) (node (lf 89464347826477860678582280) (lf 1827023) (lf 958515) (lf 109963242962996)) (node (lf 132503030833297) (lf 14967087323) (lf 140204511576254) (lf 123159530176596)))) (node (node (node (node (lf 1597603) (lf 139654889193596) (lf 1597603) (lf 1597603)) (lf 93091568025196665124454420) (lf 123709890978005) (lf 7584096321)) (node (lf 46731190509573) (lf 103916399665325) (lf 108203214755541699262988326) (lf 3244369)) (node (lf 55528894308389) (lf 99135754527523827993837576) (lf 139104396091621) (lf 98966515908636)) (node (lf 1053944579064430763) (lf 1794259) (lf 958565) (lf 548928))) (node (node (lf 319495) (lf 1564839) (lf 8265136760400524181660) (lf 3211535)) (node (lf 50031738724379) (lf 35738356244511) (lf 62129454227529) (lf 3539301)) (node (lf 125906229469349) (lf 1695949) (lf 110621361578709332567638062) (lf 11274813480)) (node (lf 8707709976289488486540) (lf 990910679573217476) (lf 8523833403) (lf 15033983072))) (node (node (lf 95117487743109) (lf 94905178124558541550665754) (lf 1013431976714698912) (lf 3408169)) (node (lf 121508719730837) (lf 1630403) (lf 128108474212521) (lf 3539321)) (node (lf 127004935774371) (lf 14832738501) (lf 132507192107241) (lf 11543371820)) (node (lf 1450033) (lf 6510288969) (lf 139105067049149) (lf 139651399532616))) (node (node (lf 14026940553) (lf 68723839311931) (lf 1876069) (lf 3522881)) (node (lf 87650737709102135901454371) (lf 125908377247941) (lf 68726792478821) (lf 12080021528)) (node (lf 8560118009301034123428) (lf 123709085556937) (lf 974899) (lf 123157382692916)) (node (lf 3959857203) (lf 14967070875) (lf 8523849841) (lf 138552693194836)))) (node (node (node (lf 4630683653) (lf 103916265447589) (lf 121510733455517) (lf 3227907)) (node (lf 117108525670533) (lf 139100906021037) (lf 1044962122311188646) (lf 3473749)) (node (lf 55528894275589) (lf 119311039013063) (lf 139104396091565) (lf 109961632350236)) (node (lf 59926672416781) (lf 46734814781461) (lf 8389566549) (lf 1695808))) (node (node (lf 22541666230281) (lf 35737953542169) (lf 9298167940976408625308) (lf 3424537)) (node (lf 14631256219) (lf 140200551866543) (lf 7584161865) (lf 3162479)) (node (lf 125905692565637) (lf 1794255) (lf 140203907735783) (lf 13892911144)) (node (lf 4228243495) (lf 990909030104334484) (lf 16980599019) (lf 16107724912))) (node (node (lf 112711552966797) (lf 138001528627387) (lf 6913040483) (lf 3522861)) (node (lf 8117414157133615890572) (lf 55531042054213) (lf 1925227) (lf 3416479)) (node (lf 11745419427) (lf 14832738445) (lf 1085498367919587504) (lf 125355869110316)) (node (lf 62125695672361) (lf 15101272277) (lf 139104999932092) (lf 15301640271))) (node (node (lf 7674638256168252833928) (lf 33539064438813) (lf 107598678058756990325784612) (lf 3162439)) (node (lf 11476983971) (lf 7822338331541218279556) (lf 68727060930605) (lf 1597464)) (node (lf 8560118009301034107016) (lf 132505178579089) (lf 811091) (lf 139650057355316)) (node (lf 3959840787) (lf 1810525) (lf 1040481) (lf 131956428636256)))) (node (node (node (lf 13221568645) (lf 846777897163571348) (lf 123709890928797) (lf 3416479)) (node (lf 116558702747780) (lf 139100905971869) (lf 62129454243941) (lf 3277149)) (node (lf 125905424130211) (lf 8560226109437932765320) (lf 130307497500845) (lf 125354795368476)) (node (lf 90673421238059478307602444) (lf 102762974726248130400632852) (lf 7852433461) (lf 15435874368))) (node (node (lf 92918464454789) (lf 3825639449) (lf 17114587355) (lf 3391773)) (node (lf 85837127663780156267462668) (lf 4362592313) (lf 132506789404901) (lf 3391859)) (node (lf 8412526037914533249156) (lf 1053962173398220994) (lf 140203773485231) (lf 126455112319016)) (node (lf 12819243183) (lf 122060287918278) (lf 17114816731) (lf 17047249022))) (node (node (lf 647215) (lf 9224227824150620029082) (lf 6913024035) (lf 3424565)) (node (lf 35736342732825) (lf 97926090784102505085681668) (lf 16846266603) (lf 196615)) (node (lf 1384489) (lf 647239) (lf 974965) (lf 139649520484396)) (node (lf 132503030849709) (lf 123159866671304) (lf 140204578824415) (lf 16912449615))) (node (node (lf 46730922074131) (lf 68723839311925) (lf 1062977070778040516) (lf 3490121)) (node (lf 24741763391523) (lf 12027628456416746422278) (lf 68726792233005) (lf 15033171992)) (node (lf 58827831877675) (lf 132506252353681) (lf 2056419) (lf 13893058618)) (node (lf 1532083) (lf 53332555767885) (lf 1024113) (lf 131956697071716))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139653412798566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 93091568025198314593337380) (lf 51132995575837) (lf 925793)) (node (lf 46731190542357) (lf 68723570810925) (lf 1892455) (lf 3293515)) (node (lf 29140078370853) (lf 48933166964805) (lf 139104127639781) (lf 17046683672)) (node (lf 129205167038635) (lf 5704933395) (lf 1728691) (lf 131953878499386))) (node (node (lf 13221666949) (lf 1564857) (lf 121510330736797) (lf 3383707)) (node (lf 1269787) (lf 1135011022027194524) (lf 7047274569) (lf 3424613)) (node (lf 95119098552453) (lf 745551) (lf 9298240007367613317292) (lf 94569274638376)) (node (lf 6936768500368374268044) (lf 121510330785989) (lf 13872483031964266987576) (lf 1597519))) (node (node (lf 24740957921293) (lf 12416622761) (lf 1013431976714764496) (lf 3178789)) (node (lf 121506840682651) (lf 680003) (lf 128108608430249) (lf 3449251)) (node (lf 56628003282983) (lf 14027432133) (lf 9372022478413690945710) (lf 102266124582956)) (node (lf 12819226791) (lf 5973385289) (lf 68726792364093) (lf 126457259802696))) (node (node (lf 10805715085) (lf 35738222026805) (lf 15504007331) (lf 3350935)) (node (lf 15033704604) (lf 125908377215173) (lf 16846250155) (lf 10469212184)) (node (lf 89464347826477860678565896) (lf 1958095) (lf 1007735) (lf 12080242740)) (node (lf 132503030800529) (lf 14832853203) (lf 140203706269886) (lf 125358553464916)))) (node (node (node (lf 13020446852) (lf 93091568025198314593222676) (lf 139103322218715) (lf 3162371)) (node (lf 46732801187861) (lf 103916399665309) (lf 131407277777063) (lf 3375445)) (node (lf 55528088969221) (lf 99135754527527676485877768) (lf 132507057823949) (lf 102265050841116)) (node (lf 1053944579064422562) (lf 1744981) (lf 958549) (lf 1597504))) (node (node (lf 581639) (lf 104465954128038) (lf 9298167940976811344028) (lf 3244303)) (node (lf 120409073885339) (lf 69823216705583) (lf 7047258185) (lf 3359079)) (node (lf 125905424130181) (lf 1679555) (lf 132507192090855) (lf 13087604776)) (node (lf 8707709974640019669132) (lf 8117540287063797563540) (lf 8255266875) (lf 15301640259))) (node (node (lf 95118293082253) (lf 94905178115550791936065562) (lf 1013431976446263456) (lf 3424553)) (node (lf 8117414157133615939732) (lf 1728707) (lf 132506789159081) (lf 3187075)) (node (lf 11745435815) (lf 15906480325) (lf 132507192107217) (lf 13892943916)) (node (lf 26941189365801) (lf 53332287234073) (lf 139104127525053) (lf 14227767375))) (node (node (lf 11879587985) (lf 33539064504365) (lf 107598678076773038304280644) (lf 3547567)) (node (lf 11208532131) (lf 117111747289221) (lf 59930565189677) (lf 12482723864)) (node (lf 8560081976655523119240) (lf 132505178579145) (lf 1007715) (lf 125356405981236)) (node (lf 3557187619) (lf 14698569883) (lf 8523849825) (lf 139652204838996)))) (node (node (node (lf 4630814725) (lf 103916265447573) (lf 139103053766813) (lf 3252619)) (node (lf 117110136348821) (lf 139100906021021) (lf 1071984270166769830) (lf 3490133)) (node (lf 88255274378863047984037892) (lf 119311039013061) (lf 132507057627309) (lf 13892812828)) (node (lf 59927477723173) (lf 51132995510293) (lf 8389566517) (lf 14227767360))) (node (node (lf 40133852274697) (lf 4362543157) (lf 15101321435) (lf 3473689)) (node (lf 1286173) (lf 17114325167) (lf 7584161833) (lf 3457393)) (node (lf 125906229436549) (lf 1794243) (lf 132507192058031) (lf 116559507521576)) (node (lf 7449468967) (lf 990910679573102740) (lf 16980599003) (lf 16912449603))) (node (node (lf 918828891648401540) (lf 138001528610971) (lf 7181475939) (lf 3440943)) (node (lf 1318945) (lf 55530236715013) (lf 7449960491) (lf 3441021)) (node (lf 15503515811) (lf 15906480269) (lf 1085498367919390896) (lf 126455380754476)) (node (lf 62126769446957) (lf 14564368585) (lf 1139548160517701820) (lf 15302516836))) (node (node (lf 1220629) (lf 68723570860061) (lf 107598678076773038304034852) (lf 3227975)) (node (lf 15235113123) (lf 8412634141899923931268) (lf 68726792429645) (lf 13422362648)) (node (lf 1400875) (lf 132506252353737) (lf 811059) (lf 12482773050)) (node (lf 1482931) (lf 53332555817045) (lf 1040449) (lf 138553498501216)))) (node (node (node (lf 10000375941) (lf 828761849185206420) (lf 139103322218701) (lf 3449251)) (node (lf 10330573015638421438472) (lf 139100905906333) (lf 7047274597) (lf 3318163)) (node (lf 99517413499043) (lf 8560262138234951729288) (lf 139104127393965) (lf 126454307012636)) (node (lf 103915728511147) (lf 102762974708232082422267924) (lf 1040503) (lf 16107044928))) (node (node (lf 110512261111941) (lf 35737953443865) (lf 1843297) (lf 3440925)) (node (lf 85837127663781805736230924) (lf 4362592289) (lf 128108608659657) (lf 3252619)) (node (lf 8412526040113556504708) (lf 1679437) (lf 140203773452463) (lf 131952670539816)) (node (lf 16040468655) (lf 1777753) (lf 17114816699) (lf 13422420040))) (node (node (lf 9961593105864873607174) (lf 9224227824150619963546) (lf 15504023779) (lf 3473717)) (node (lf 53328528777241) (lf 97926681079912863791333380) (lf 15906726059) (lf 524295)) (node (lf 57727649128457) (lf 909391) (lf 1007733) (lf 102266661453876)) (node (lf 132503030849705) (lf 1794139) (lf 140203773386943) (lf 16913129596))) (node (node (lf 46731190509587) (lf 35738221912093) (lf 1062977070778040484) (lf 3539273)) (node (lf 29139809902627) (lf 12027736546106338197510) (lf 110016824881924623630434348) (lf 15301640216)) (node (lf 96218878664867) (lf 8265082710607389065360) (lf 2056403) (lf 116560715481146)) (node (lf 1466531) (lf 68725987057749) (lf 1024097) (lf 138553766936676))))) (node (node (node (node (node (lf 1335429) (lf 138554572243056) (lf 1335429) (lf 1335429)) (lf 93091568025198314593337364) (lf 68725718556701) (lf 925761)) (node (lf 46730922074117) (lf 68723570810909) (lf 108203214782563847118798918) (lf 3342667)) (node (lf 55528357437477) (lf 40136939708425) (lf 130307900350637) (lf 92369446043676)) (node (lf 837765199746654370) (lf 1745107) (lf 137454121795762) (lf 138550948364346))) (node (node (lf 13221798021) (lf 1564851) (lf 139103053717661) (lf 3211529)) (node (lf 32437673631771) (lf 1564735) (lf 7047274537) (lf 3457381)) (node (lf 125905692598437) (lf 876623) (lf 1957999) (lf 98967321215016)) (node (lf 8707709976289488486564) (lf 121510330785941) (lf 2056315) (lf 14227767363))) (node (node (lf 24740957888517) (lf 12416614568) (lf 8302034753247350751392) (lf 3211559)) (node (lf 103914386186389) (lf 811075) (lf 132506789388489) (lf 3473785)) (node (lf 10847144907794593103878) (lf 14832771277) (lf 1974385) (lf 11543248940)) (node (lf 16040452263) (lf 48933972287513) (lf 114852565098911132447113276) (lf 131954818023496))) (node (node (lf 10805715081) (lf 35738222026797) (lf 15772442787) (lf 3408193)) (node (lf 1335331) (lf 117111478853765) (lf 9224444023324234498218) (lf 11274616856)) (node (lf 128105521160357) (lf 1712209) (lf 974947) (lf 13893009460)) (node (lf 797232803100295312) (lf 16846135515) (lf 1148555359906676926) (lf 126458065109076)))) (node (node (node (lf 2483101701) (lf 103915996995749) (lf 123709890977949) (lf 3195139)) (node (lf 46732801122309) (lf 139100906021045) (lf 1071984270166999238) (lf 3391829)) (node (lf 55528894341157) (lf 99135754527527676485861384) (lf 132507057823917) (lf 10469507100)) (node (lf 1417261) (lf 48933972369477) (lf 958517) (lf 13422362688))) (node (node (lf 1122313) (lf 1515577) (lf 9298167940976811278492) (lf 3375385)) (node (lf 12483526811) (lf 12819325103) (lf 7047258153) (lf 3408231)) (node (lf 99517413499013) (lf 1794253) (lf 140203907735787) (lf 109962437656616)) (node (lf 8707709976289488437388) (lf 990910679573217428) (lf 8255135803) (lf 15302418532))) (node (node (lf 112710479126669) (lf 105016045559979) (lf 1013430876934635680) (lf 3457321)) (node (lf 8117414157133615939724) (lf 1859779) (lf 1049465172316979368) (lf 3219847)) (node (lf 127005338443943) (lf 13758931085) (lf 132507192107185) (lf 116559775957036)) (node (lf 35737416605737) (lf 6510288921) (lf 139105000063196) (lf 14228774996))) (node (node (lf 14027071633) (lf 33539064504349) (lf 107598678076773038304280612) (lf 3178821)) (node (lf 11476967587) (lf 125907840311429) (lf 68726792478765) (lf 524312)) (node (lf 8560118005452542083208) (lf 132506252353741) (lf 1007699) (lf 131953475846196)) (node (lf 3557187603) (lf 16846119067) (lf 8523849793) (lf 125359358771296)))) (node (node (node (lf 10000343173) (lf 103915996881045) (lf 123709890928845) (lf 3285391)) (node (lf 117110136283269) (lf 103915996946589) (lf 1071983720075411622) (lf 3539285)) (node (lf 95119098552483) (lf 8560262142083443769540) (lf 139104127590605) (lf 116558702215196)) (node (lf 59926403915789) (lf 102762974726248130400632900) (lf 7852564565) (lf 15033172032))) (node (node (lf 40134926082057) (lf 31339638497305) (lf 140202833862875) (lf 3490073)) (node (lf 85837127663781805736280084) (lf 139650796044462) (lf 62129453998121) (lf 3482023)) (node (lf 6641602578041397330052) (lf 1925315) (lf 140203907735727) (lf 123156577386536)) (node (lf 91277957943850287122169894) (lf 1827033) (lf 16980598971) (lf 16913031292))) (node (node (lf 647185) (lf 7010609527555859234970) (lf 6778806307) (lf 3375413)) (node (lf 18144022470681) (lf 55531042086981) (lf 16040960235) (lf 3539325)) (node (lf 15503581351) (lf 8707854109071898083468) (lf 1085498367650955440) (lf 131952938975276)) (node (lf 62126769446953) (lf 15101272265) (lf 139104060407996) (lf 16107044943))) (node (node (lf 15944596496403) (lf 35738221977645) (lf 130307497681093) (lf 3408201)) (node (lf 8338730055520019054755) (lf 8412670172895966150788) (lf 68726792429613) (lf 647192)) (node (lf 32438747504683) (lf 123709085524113) (lf 679987) (lf 13087752250)) (node (lf 12550840499) (lf 68725718605909) (lf 8523751521) (lf 139653010145376)))) (node (node (node (lf 11074117765) (lf 846776247694688404) (lf 123709890863261) (lf 3482023)) (node (lf 10330573028833030774804) (lf 851282596235411612) (lf 57731273498697) (lf 3514795)) (node (lf 125905692565667) (lf 8560262142083443769480) (lf 9298240007368016167084) (lf 131951865233436)) (node (lf 103915460059301) (lf 102762974726248130400518164) (lf 974951) (lf 16912449600))) (node (node (lf 110512261177481) (lf 4362543145) (lf 123710025212113) (lf 3522845)) (node (lf 88521223397525) (lf 96716463925156082222497824) (lf 128108608659625) (lf 3375481)) (node (lf 8412526040113757855876) (lf 7315529805) (lf 8855513644349823500462) (lf 138549740404776)) (node (lf 11745452199) (lf 53332287332425) (lf 16846250171) (lf 116561655005256))) (node (node (lf 1433745) (lf 9224218816401005428890) (lf 15772459235) (lf 3506485)) (node (lf 53330676293657) (lf 117111747322053) (lf 16040943843) (lf 15301640199)) (node (lf 89464347826477860678582308) (lf 1712335) (lf 958563) (lf 12080119860)) (node (lf 97318390276241) (lf 6376104027) (lf 140204511707358) (lf 17046683727))) (node (node (lf 46732801122323) (lf 68723839311917) (lf 1044961022799544484) (lf 3195211)) (node (lf 55528088969251) (lf 15503794375) (lf 132507057873125) (lf 15435874328)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 2056371) (lf 123157785346106)) (node (lf 12550824099) (lf 53332555767837) (lf 1024065) (lf 139653278580836))))) (node (node (node (node (node (lf 1597573) (lf 139654083887216) (lf 1597573) (lf 1597573)) (lf 93091568007182266614972436) (lf 105181121531399715726917660) (lf 794689)) (node (lf 46732801155093) (lf 68723570745373) (lf 108203214782563847118798886) (lf 3178833)) (node (lf 29139809902597) (lf 57729259970569) (lf 139104127639725) (lf 94568469331996)) (node (lf 1053937981860438178) (lf 14698586323) (lf 1024117) (lf 139650460008506))) (node (node (lf 73735) (lf 1466535) (lf 139103053652125) (lf 3162383)) (node (lf 32437539397651) (lf 35738356244527) (lf 7584161893) (lf 3506533)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 69826438291503) (lf 102265856147496)) (node (lf 8707655931444491223180) (lf 121510330671253) (lf 8389615675) (lf 14228676692))) (node (node (lf 42334217805837) (lf 94905178124558541550665770) (lf 1013431976714764448) (lf 3227943)) (node (lf 103914654638229) (lf 1614019) (lf 132506789388457) (lf 3506553)) (node (lf 11342766243) (lf 15906513101) (lf 111225344864161882050265136) (lf 13087637548)) (node (lf 16040583343) (lf 5973385241) (lf 139105067180221) (lf 138551887888456))) (node (node (lf 11879456905) (lf 35738222026781) (lf 8634112179769926238370) (lf 3440961)) (node (lf 3422871587) (lf 125907571875973) (lf 1941613) (lf 11543085080)) (node (lf 6789194545579406164104) (lf 101553901350691461298487312) (lf 974931) (lf 116560312827956)) (node (lf 1466419) (lf 14832853147) (lf 1040509) (lf 131955623329876)))) (node (node (node (lf 2483200005) (lf 99517816152213) (lf 139103053766869) (lf 3219847)) (node (lf 99516339626117) (lf 103916399599773) (lf 1071984270166999206) (lf 3424597)) (node (lf 55528357404677) (lf 114912455614661) (lf 139104396091597) (lf 13087506460)) (node (lf 59926403964941) (lf 51132995625029) (lf 8389566565) (lf 647232))) (node (node (lf 22541666164741) (lf 35737953542185) (lf 9298154428528259072156) (lf 3408153)) (node (lf 14631010459) (lf 17114325179) (lf 57731139051561) (lf 3309933)) (node (lf 125906229502117) (lf 1925325) (lf 132507192090799) (lf 11274936360)) (node (lf 3288719399) (lf 972894631594852500) (lf 17114833147) (lf 15436636262))) (node (node (lf 95118293049477) (lf 105016045559963) (lf 1859683) (lf 3522857)) (node (lf 8117414155484147122316) (lf 1613893) (lf 1080992018976014504) (lf 3391869)) (node (lf 15503532199) (lf 15906611405) (lf 1085498367919587536) (lf 123156845821996)) (node (lf 26941055115281) (lf 5973286937) (lf 139105000063164) (lf 15033172047))) (node (node (lf 14027202705) (lf 68723570860085) (lf 107598382910851810972958756) (lf 3342661)) (node (lf 15235063971) (lf 125908377182341) (lf 62129722662957) (lf 548888)) (node (lf 8560118009301034123400) (lf 123709085556881) (lf 1007667) (lf 138550545711156)) (node (lf 3959840803) (lf 9224371956933029675162) (lf 1040497) (lf 126458870415456)))) (node (node (node (lf 11074084997) (lf 846777897163571364) (lf 139103322218709) (lf 3326211)) (node (lf 98966516703364) (lf 139100905971885) (lf 1908841) (lf 3359067)) (node (lf 99517145063587) (lf 7969930299079227113608) (lf 139104127590573) (lf 123155772080156)) (node (lf 90673421238059478307651620) (lf 102762089264516544363790356) (lf 7852564533) (lf 15301640256))) (node (node (lf 79790579942186610048679940) (lf 3825639465) (lf 17114603743) (lf 3522841)) (node (lf 85837127663781805736280076) (lf 4362592317) (lf 7047028777) (lf 3359091)) (node (lf 8412526040113757855906) (lf 1925339) (lf 140203773485287) (lf 125355600674856)) (node (lf 11879702699) (lf 1777863) (lf 17114816747) (lf 17046683715))) (node (node (lf 647199) (lf 9224227824150620029098) (lf 7181492323) (lf 3391797)) (node (lf 18143888220177) (lf 55531042021381) (lf 15906726115) (lf 3383707)) (node (lf 1035923583082487970) (lf 663631) (lf 1085497268139327664) (lf 138550008840236)) (node (lf 97318524526761) (lf 123709622493385) (lf 2089087) (lf 16107823216))) (node (node (lf 29138736029715) (lf 35738221977629) (lf 130307497435301) (lf 3457353)) (node (lf 1351717) (lf 1630279) (lf 59930162339885) (lf 14227767320)) (node (lf 32438613270563) (lf 132505178546321) (lf 111830139851395718072385586) (lf 109963645616186)) (node (lf 12148170915) (lf 51133398294557) (lf 8523751489) (lf 126459138850916)))) (node (node (node (lf 13221601413) (lf 846777897163456660) (lf 139103322218653) (lf 3514795)) (node (lf 10330573028832560971784) (lf 1135011022429913260) (lf 57731273498665) (lf 3375461)) (node (lf 125906229436579) (lf 8560262142083443753096) (lf 8855504637150434525356) (lf 138548935098396)) (node (lf 130304007577765) (lf 121510599237843) (lf 974937) (lf 17046683712))) (node (node (lf 92368641532036) (lf 4362543129) (lf 123710025179297) (lf 3359011)) (node (lf 88521223397517) (lf 565315) (lf 132506789404873) (lf 3408249)) (node (lf 1368103) (lf 6241755205) (lf 9372026984762365821102) (lf 139649252048936)) (node (lf 12819226795) (lf 6510288981) (lf 16846119099) (lf 123158724870216))) (node (node (lf 13825851536) (lf 9224227823600260169882) (lf 15369789603) (lf 3522869)) (node (lf 123705863938193) (lf 125907840344261) (lf 16040943787) (lf 16912449543)) (node (lf 89464347826474012186542088) (lf 1695943) (lf 958547) (lf 13087703092)) (node (lf 132503030833321) (lf 104576584825608357357961242) (lf 140204511707326) (lf 17047347326))) (node (node (lf 15944596496389) (lf 68723839311901) (lf 1062975421309026468) (lf 3244363)) (node (lf 55528357404707) (lf 1035941177416278210) (lf 139104396091627) (lf 16107044888)) (node (lf 102815948431523) (lf 1728595) (lf 1859795) (lf 125356808634426)) (node (lf 1482805) (lf 68725987057693) (lf 8389533761) (lf 131956831289446))))))
set_option maxRecDepth 524288 in
private def p2459268 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf441986309287204c0b681690372019c02f493f84d624fa4a0c291030606aa49fc1e9109524ee486812b127524f611f8702927705b423d847d06960064178489d8256227249cc51508b61f7c3dc85d5126e0d243fa84790c0612e440349378baa173c2d88824926b116c17e84bb092124ce46c85cf0692236a48bc81b040524562078932827b1664043820a826f04dc002813c90d304ac0b6486780d6017a432c2e907511c1638787050b1a1624384871910ce1c142c487190b0e1c7c4328917122a21a248bc7050b161c542c3871f082e245a434c70f0e261c142c3871f0b161c542c4871905d2236c2e648658e0a162c38a85890e32161c38f858d0e121c4c387893508fe15e42bf845f10d221941d849358e0a162438c85870e3e2456284891492670e1c1d8493188b60b8c25d847c921b04ac177847c8e0b1c3c389890d12221c5c382871109621c74251871b12660db4498892f8a6224ba499c90d0e0a1c44251871b09561c64258871d12221c5c24b87130e1e1c342f987210a62153c285892f902e24ae21b85dc922710cc221470592221c5c1ea890d0e0a244c38e84a105fa1c6a489c90d12221c5c24b87130e1e0dcc489870d0bfa17cc38f8721123a2094221844d086a243c19c850f0a9d2476296892c9227125c2aa855712661c6c24d89130e311c1648689110e2e125c495891d0e361284252871d0e0a0dcc18e803d0e261c3c38688c10bfa209438f49138a12244a48ec92b121a244438b84970e261c3c48e8373062a24cc2a7834b067224bc3908817124d24ce2988930925f17cc386491d921a125c38e84a709661c64382845b123924ae48689110e2e125c49783730e3a129c25087190e36116c495492f921a125c497871b0942126c38e871909fa153c296893191c61c32497c90d092e1184495c92b091924b627f854e925714ac29b871d0bde1c82494c43307120ee2493c4350bb924961c383a883b7076c02f492389fa248622e8478923f0bf448ec14f0921246e2bc85de921b243448bc7171223181c38648b78b5e22da486c90d0b3a1c6c2cd8721122210dc38e85310bba16bc489c71f0bfa1c32486c7130e1e168c1dd890d0e4217c42f785e70e2e1c7438f8917123a1c4437183c70e2a105c1c284330752244c16e891a923b0f3c371491b8b620ce248bc3bb122e1c5420b844306e61b8c1e78710922f0f1c371490d921a168a489c4170b9a13fc48b490d9226243438b491986ee017a48bc50f0671244e21b8913122b244438e491387761c4c387870d0bfa1c7c2d785dd0a6a14b4412844306f2017a488c6050e19243e03581bb00bd24361e686e2871f15dc1c7846a92171634484c1e904c6080a483c58908a211b2482c4d50a7e071c0e0825691b317542e884ff0a1e2362481c087078a24061028575073523fe417820291fb14d40ed855491f71b4c347c6c30d1d23ce02f817d11e523e6171847891ef19f419348f5853221c2479c2ad04ad23c6132878491df04a410d48ed8f2e14243cd48eb886e1782474c17f04b9239e2128385075923962da85bb1011238e2f9872091c30a4c2e848df8afe0eb246ec3690899236e2d888d98b660ce246bc6070c0a1fc246ac27504c61d0a469c8530735234613a82790ead233e0ef812502e1233622d84789197046c10e48c98da218e2463c50908f5231627383f10b99230e0ef85110aad2306070844c917f0d2c1a485cc917b0a5c10b48bb8b5e173245cc805100e16bc28b85cc916f14c42ef48b58c3a1b12459c5bb04bd22c6171847c915f217410348ad88a2126c23848ab840e22a64178470914f1a9435a8690914b06e402f48a38c3a196a31ec6210c79207640e86a091431b44350489f877e221c448489d8232002a44dc117042d226628885ce912f173c2ea85b1105522562d7882091270bf4248489187fa0efc1ce4887910e168a447c74503be1e6a446c5170b9d222e40c866491130e6c443c8270d7d22162be85d28f4f1e9c00546a38d861a8a3bac7750015220e2d785dc91030e242c2487f83e6085a43ec1f3043921ee232858490f3016c19386290d9a19f2216c33708590e862bf83a108f921de20c83ac90eb10942e84873882e0eb2438c813042d21be2da858490db1b0c36048699056117423f82ef074621a42c2486b88b612f4247486983ee002a433c11f0266002a432c0950015218e1c2858490c310942e9485f883a103419c485d8c42197a42dc3850771216604f88578cae2156368862e90a720f432e48518d6e15da427c0930439213602581ac9097040c1014849821a080a423c40d0891211632f85a30c421b22421c50d025e11ea420c50d08f520fe40f86d2907b187c349483b83d20812367c6d10d9d20de094883690730de422446ab8dae1aaa41bc4c703c605c40348556906b03bc23348338d86199a052c0bb016a011405380a50006016c30686cd0c5120c600186130c2120be32d882d8d6a1a92334c6210cd120ae2078421067120a6157829c904f1b4434648258816106c19c482380060c9c30886bb0cfd208620b85cc903f186c32c481d8da21afa40dc6bf10331b4432b48178b6e16e419c481581be017a409c117024e002a408c4c1029e05ba19ac33500150e5e1cb855f0739203e20984270671203617183a89017202c3fb84a10ff1202e253849b0ffd) (q (ReplayFast.packedGroup 6 0x16bc3dc87df11b60cec3db86e10fba169414c85c7052e1c84352838f0eb1188e0b985af0afa01cc4b9821c82cb05cc2d787b9102605cc121861307860594168859502e616bc3dc87df11b60cec3db86e10fba16942be88f5043622f439080730eb20e3c4ad8803029e250c115438f8b2a1af435f86230c321adc34686a10c220e6c1cb810f01fe159c2b8857507020e0c4c5838e8c2716bc3cf85af127905961688595060205cc2d784970786260c0b282970f3e1d644c686190c921afc30989630e7e24f44ad898e92c708f40e689628c2715f4309498d8b5e05cc14b875905321c8424b87b90fbe236c19d87b70dc21f742be86110c2703dc082898904351846350868d0b2a25e4238808900f615c4229845500060e5430883f70c2619fe33f83269313090c39f4165930616bc23481730f721f7c46d857d043208740b284cf0a1e26024c1c5af02e61ee44c188131306262430c86bf092e16bc3cf898d0b3a263e40184c1129d26362d7879f0b2a24f42d1498980e6125c2ca81730b5e1ee43ef88db06761edc37087dd0b4a1a3435086b912f20e6c1cb85670ae215d41c08383071e262414b8759021e03fc4c5c4eb104526264c1898782e615f44c2c243042d260e03985af092e11a40b987b90fbe236c39f84cf0a1e1a9435f86190d1a25e41cb810507e21d6414b85d48d4b16540b985af130626143cf86a5047a18742d186910ace0e6a4c2c2970f3e1d6411e81050b46159423849838b5e26063ef87b9126e25fe3fa897d8c0e1e7a4bdc2410e0525e62ca868d0d4225724bbc7b9102525d61e287df0f7224dc2ea87f507e2037446e80a110ab215434641d389ce143c28d88070eb2074c082816308e62284324497385321c84041870292e3114423544a985a212a4239496f810e25b61e0896b81ba02724b3c3fd11b925762388571073523761de88dc92ab036c04e48dd85a20e5a0e2c0db03891a06167839687571824403424b878a071601a80a082e716bc3cf85af12ae16bc3dc87df11b625440b985af0f7216c43ef81c5101e1dc4125859911b61a0432b86190c921afc4ae88dd12ca1cfc2bc8759039a259c24b83ab12aa04da4b3c5790b4605742ce8605027e200c40382fd097e124246ec8dd092e130c2d1890f8b3a200a46ec7df0c0a181c40387f506d60f5446e854f121e155a48fc5790b3a247c40149398af224e24aec5af0f7216c43ef880f0af203dc4b2875902062572340c5b50b5e1e1c131824b0b3207a4340495d821a1cfc3fe8939899211ea0b9c5af0ee2092c2cc85b50f0e07a43e481731006256c35f86190cae1e7c1318681927208120b9c5af0f920f0c0e287710b321a040b9879e92a703dc10341738b5e1ee43ef824b11b605cc2d186050c0e125c25b88070fea1cfc287836d0a9e155c299889d83c6017a0b9c5b50b5e1e1c13187b90b621f7c40781e911b616942bc86bd0d7e188c30c86610cae242410280f700e6254c0b987591096043439f87fd097a11ea0b9c29b02e51a062d787c90f7216c43ef880f049616642da87870aca159c3cf889d092e1a044b384b9129d22762d787b90fbe236c2bc895d095612dc3fe873f0a2a227423d4969810e0e6a4aec3c30b5e1ee42d887df101e092c2cc85b50f0e1a044ae89678ffa0b44485810d0eb2259614d85d4921722a4485495d8b5e092c2cc85b50f0e15e423d847901ee0b3c485865d0c3e1a4c1cd8939810e1c0a340c5990b6a16bc3c381e90f721f7c46d85b109ce145428d86810ffa1d64168810d11fe11aa0e2c5af0ee2092c2cc85b50f0e07a43dc87df11b615e4390826d0116081432b865d0c32187c35f869312ba200c0e287c9078624e42d1856707360b3c16887fd0a2a11e425c896092c7058c01a8702927316bc3dc87df11b616d42bc8497095612dc3fe873f0a2a24e423d8125053907162d787030b6a16bc3c3826d011616640f4824b040a197430f86930cae186431781c5097e2586403895f8c0a1e7a0e2c3c705fa16bc3dc87df11b616c42bc8491091a071429f850f06d6155c4af831506320f5401687f501b602824afc7df059e0d2444887f507aa219c46e495d8b5e1dc42da87870e4209b4045859903d2092c10286570c321afc3dc87df11b615e42ce895b0f921c0c1e385a3092e128424d88070ffa143c4aa495b8b3a0f0c4acc4a30b45255e1e3870292ab0b7c23c424b8b5e08e4381404d809a03320b9c051019e06ac05181730495254e2d787b90fbe236c4a8c50f129f1814403494d8996155a340c7df0f720984136826b0e421d64407867d8a361752323c1470455185619386150d0118e602881ac8c5715ec16e83d30751183e0de80f103150eae24b84ad08f61ff20d8c09d0d8e063e34e863481cf12b42d186c50c3a1934360861b0cce1afc30c86a10c721af4311866101b21edc37087dd04c225340b182bd02ba00d4018802f0bfa181c15281b1027e1f2440487f5051a0a5c3c387590552016c314862b0c1e184c306867d0c8e253c27b84eb07560c9c2d680a9016e02d40c780750496039c001494f88da241c22a814487570fc40f982970eb21f7c3db87b90fba139c27b84eb0b9a0c9c2bd88db07ee08ac3f5821307ae0b741d5494d839a1d6414b894b8bfa20224a4c57908ba20942e6494781b21c0a4a2c2e708f920ce11582a5013a) (ReplayFast.packedGroup 6 0x13c419487448cbf195c2d1465987ca0f842f046578d921afc33586d10cbe1a34326c64d04090e762fc89ac865317041c58817065226ac1ce442b8a6a154a1cec8170cae1bb43868285011617041c5842b073a179c3b986930f3d195e4ca88170e1a022c14289a50ee61bb41cec5a703d20fc42c983c7047223642f382050bf21e7c32b8659073a1e6c36886c30f1a1afc369895b0b4617143cc849709ce10ba4d2c2af134926b62f38806902f1e4440b89ab8bf207643cd4995837226540f089a6932b1e4402f4817902e269a42fc1f90b7a060c12b4817932a26743c8878b10be10743c8878b0bce1e7c40b89a98a5a177a4cac99d132a269e2fc879a932b1e443c5885f132a26962f3879e932b26544c049a38dca042437d49a1868a0d3c2a9499f82121fe20ebc1d703ba017a0ecc1e103b2017a4cec5fb0f29266e11c86ec9333143424049978956168a4cac3791319246e1c88394885f14c42a843318a1a0494240432986520cc4217425b8a62246c4ab425584b615f412a499382121d424c8c3e507ce09624c4c5130aa5260e4c1898885eb0b1c17a498f897e14c42aa498d8a5a14042a943918ae20e44238498b846e212a4c4c5550aae0d3c26a8338930f0f8c1f083b8921f166c4874985821a040c39b4983858e0b2418a44f189e21bb24c0c2b300bd25ee1b1835d0aa924be2b383988863131423c442b88620cb42154869807621a246cc5690ace24f244ec45b12ad1a4e2dd88ea89e30fc414183c7010e08e42fd85930f221e543498205041620ec2b78575021a040c3b986350f2e1ca427384f10f36131c2f3879f0b760abc2f085df087a14d444e85568d270fc414183c7010e08e42fd87950f221e2c2c986570cb2197436886c30d3a1afc36986930732159c2b685a30b8a17e42f3849709ce1e6c3cf839d0f1a128c3cc8531125e0db42a7439d878e0fc404385930cba1a743498399047217ec3ca85670bce1e7c21b85f90f36195c36886bf0b46125c1b983d50896034c04386570cba1b4434e862f0d2623641ce802d059e0c7a4bcc4df030d25d6095847a92e704540bf81a292e305fc07a496983c600f40b7496383d209bc104495f8d96182c00149578a6212324a3c4630b09250e00a8040927b08144298398927310941c283b0926f09e43cf491f8102215a342c685064d215e05088570409245e0f48263040923ee2cc896891eb0e141e983ac91b7103c1f748d98472021c05048c181ee059a22bc45708b2208a45ec56d073120ee137883a91470b443e448978462082a438c2d112e120ae103864d8aea0e62324c8a30c9918d62c885c511f60e62318c1090ff907161e581c482e71b0c31841618b5e19243fa87df0b621ee407387eb105615ec0b083d1075905862d787b90fbe039c3f58871112e18d432487f50b6220ac46d857b02e60ea40b082eb116b031c04b48718b5e16c43dc87df11b619243fa80e70fd620ac2bd88708c6b16bc32487f50fbe16c43dc80e70fd620ac46d85b50afa15ec2bc8635100e143c1b6893705320a5c0b983a9075a058446082eb042a0174035800b0312155c2a980f50916150a0b9c5af01ce1fac324817290e30d2c1e883a88c6f1b2405086218c4218da407c2310f3d18a6314805a8d4b215c05046138b1a245c2d145c7812608620b9c3d10fe905862bd844d06860ea2073c5af0c261e7c0b087c902e61ee43ef88db0d4a0a642e385c9052e1c8430387f506d21e7c30387f5129e1d6439f879f047a162c40784c5097e1ff4401810501cd209602881aa902722d432640e78b3a1c0c1e380e6901f153c2ab81bb03ca01ac360c3d50899187630e864c8d4b16bc3cf87b90fbe16c430387f5104a1a9235bc6070fe91a963ef87b90c0a236440346138b5e1ee43ef88db02e605843e486a50ffa255c30946a58a2a04a449c461b8a3618e2309c6130c35192e0db81888c3716bc0b087c902e61ee43ef88db0b62186c24b84a7100e143c1b586490fea209449b85570532078c1ea88c08c9316bc4be461b8b5e18d4403864b0b1616bc0b087c90996247c2d186c10c36199c3cf85b50f0e19243ac82650f721f7c46d836b0a1e05cc2d8857d05321c842a78557037607242a18947057a0a94350c243029e08aa325c5af0f7205cc40989868c9316bc0b087c909961ee43ef88db06d6230a31ac5af12bd18ce09089848c331ee443846118d86192a1c7c12f043905961a6847e82c316bc3dc87df11b605943fe851502e615f41e1838f04c20a6414b879f0e421d6430886190e7e12dc11e81cd0c6a186c33387030106036401a82bd01420a94319822b0c3a04fc32681608c6b08f425b858b0af2192c360895b12c6181440180f7100e187e25c847a8c3315e4094847b098e253a308c579042211ec4c4858b07861c0c06c8083045a00d405086050c6a201c30f84b90d8e256c401438f8b5e1ee43ef88db02ca1ff428a898083a7020c0e24165895616bc0b2873f12f616bc0b2873f07860b440b987b90fbe236c19d87b70dc21f741c780f70c46074c14c82970f3e1c843ac86110c3219244b141d385a216542d787b90fbe236c2d8879f0e0600d404181d30e42203c2ea46238b2a25e430c86bf0b4615942b38471114e0e6a1c7c5af02ca1cfc1e182d10b2a1ee43ef88db0c460e3c3cf8703006a074c4ba438f82e6))) (q (ReplayFast.packedGroup 6 0x81a4f2c59502122792523c373063d29161d483ad1487008c179470f8e1e0d2446d4a41810209b42c68204945713ac515498983f60b1a1b8c1e106e2262251fc2e3147611f251ec43710b526a62de82af135128ee2bf83ae947314942424a3789ea2752097c12f133128d62358571072928ce11d808301b2092a50bc133142d28c631386908033006416346c18fea1b043e44a2f85fa1efa516c383073528ae22989d48cdf023c3d3457783de11542bb42d98cde0b620f8c1f1070615da514c45308d5289e3e289350ffd289629685b70bb919fe33f84551061284e21b8a129447118c0a9848e9443228441382d7021624ca50fc26904de1d7250ec381072921e637087b710f1286e1e787bc943304cc0978a17823e19e250ac2c3057e0e524fdc45513f51eae22d84bb08f51b763e887ab0dba21e2509c3d5088d00ce01980a09423117c23f4a0f886e20e44c085e2805f00bc085816292d31f6c00480070d751f363e68968941b14242e64a0b8b6216cc4e247d394021f4a0e7c1cf02c528264e2850f0f35281e1b68448940b00c406b80a09407144428d87d69403142428a87d78fae0024003800a8fa71fe43e9850f0012001c34d46158a2218524ffc7550a121d424fec71d0a121c624dfc9bf0e8907560f489c083a307440ea874493f703f423649f9816602621efc33f07bd057e01a815e8d3316cc058464585321c3230ac5170ff1101e16582cd0b090cfe1cc833f07350f7e30a8699080d00a6322802887bb0e0405483f707ba0f7a4fbc1c902b927d628b85d287bb0e041ee839893e7021c48b49f183de03f422a83910d851cc6398800700121a0a4f7c12d02361aea360c3730d8127b61c083f3073110c616f843093d710e42ee404d816201324f4c46d02ba113c09f848e92d3001c4b449e7853217424f2c4710d521a9c42e883d040e15d447d49e3806a0f1404f49c58f22271234ec0070d39264e081899293c319240b149df820611624eec18f0139276e08e86b493b3114424f846c93af020c1fe89d703a50c261848471114219d24ebc62f104e23724bcc50f12f1271e28a85030ecb1d944e349d5820a11b24e9c4d50a79274606e80d90e2d273e4138396939b047c09986b487830f0404183fd0731272e077858492f3001c4bc44b58a22175222cc035096a058a074c17708b203a24dec1cf008606623a5c74b0eaa143c00389bc93930e0c1cc49c78012001c35949c58012001c35a49c382c6193c33d49bf8ba216cc2ea851b0a0e1e444df80090d6925ee3bc897a93831664043820492f725ec4dfc5d10baa16c42d9851b000d26f6004867893770bf424689838afe0ee24bdc5d10baa16c42d9851b12f300243ba469d80121a724b4c0090f4d258e4b1870704ca1c2a4b1c26704f61d0a4aec10502c5242e29b848c91ef1fb4256873491e70a3c02581a291b715ec1d648b386f2155a426c28f10991ee629b846109c91ed60bf868d00111ec636583cd0d711ebe38183cf0f911eb63d686f9079e1efa3d6c3cd07921bca3d4c45d0b091e8e0fc82af11650cce0fe83328f430d341d8478b869e0d2c1d8475f83f20abc2dd8256807300e4038474787ce16fc199872b83fa0972387c57b075d1bc62c183b08daf160c0fe86d1858e0ec2366c1a9034614042868009000e04e21afc23312150ce614788f285ff16cc46d42f986be0bfa015c35900550b061ac82f880570b0401542f985820be2004c0090671001e003833880171ec400546cb8f52002a35dc7b500151ae6378800a8d6b1e2c00546b38ebe002a358c7af00151a76387800a8d371eb400546978f72002a341c72b001519e63a3800a8cef1e8400546638f46002a199c33300150b26164800a85970b2c005432b8656002a163c2c700150b36166800a8007198c00143278d360c9a339c6bb0ce519c636688f68c1b1b34306405b8d96016a335c6cb0d61194e36586708c9f19ac32746518cd619422bbc6d10aed190634e86788c2f1ad430b463f8d6a1aca313c6b50ced0f7e36b83de81d31b5c07445778d7215da1efc69707bd0c9e3418326836b194c0da40e98c7e03a230bc64101d1016e313805a8007185c00140a584e20292485c5891215256e4bd89829277001c49d49338b2a2572481c599120523ce0fc88f2913f162c44f46578b32195a46cc55911b1115e162845683a70ef40e94905858e24ca2afc36312090e462af8390895316542544949859a2522448c58b112125062c98962920f132c4b448db870e236a41dc5931075233e2838940915b126c48345298b16256a17dc4c7119d05162c488ac805300a40a242db86b614a216cc2bf05b500de15f82d8804f009c01b402b80560bea17cc02b05f10d9e1ab83668bcb0abc2f2437d86c2219a178c2c705e10d761ae837c86f70d741bd453d86c614f2179c2c705e514fe1b1853e8a830d8c2a04835859a20d2233c2cd08cd150e1b1854285ff0b2417f41c1838225e24dcc451090d26de17e848c8bcb16ec2f249b587d202c2306c60d000526ce01c8166936312b425987f8830306040d249af8d8a20b423946618dae1982452c06b114926ae122822a934b117c07a46438af2123a305c57308d9044e00181130c161b2c3214995896e168a428c437102f0dcc1ea84428d871b5c428469382fe095a346c5bd04ad13c60c080f48653) (q (ReplayFast.packedGroup 6 0x1b3415785f5055a205254fc5b510e917d65728a9f0bea1fd2572c79d15c718144024ae1823a2b640d54adf83fa05fc147825712e6001419981d911e61b32395c17f000a0ccc14780cd0e56108c0044ad98a0a2b624b9c0050666014402580090b7a0ce2479c17f000a0ccc14781fd022a25cc4798051001211944bc805e95bb0014199828f0b6a10942e98adb8a36141c00446cd8352144c366477982361de256cc51900112a7e2f58a9e91d320bc1004885804a0b1a065c5cf069e1742031c8850439014e06580cf00c6014a216c32f08590cce14780ab0b7e0ccc4744ad78b1a15841034ad5810e0e62510c0851441272603c89c8805318340144ad3883e039c2e849418aaa0d1c2a846eb85a20f0c37548af915e1b22347c4f505a21a3a3bbc8270eed1cae2de872a907f13f423d468d8b4e164c4a0883f0b89136e26d868c95a313fc2e74acf845603d40df82b4959b142c27e8968959716242288a8113a9296e3088a5a92e307f4231811512e12576257895c9593144c2808968956f02ac0674a938306140429584e494ef15fc23c4a5f82c227ce20785cc93b3165c4ec49b3847227ca439c2311365148e1c288728a3b1474197852293e316544f8468f8b221a3a415c645156d1dde2cc882a8dd716543bb43dd8b5a0f722b0c5610dd529062bf8a5e8e4f0afc393493b84ee29da43cc7dd10f11ed60fe87b490d321a449d4713897a1c4a51bc58f146d27ce0f48a40936716644f940e983de03a2438c1dd1365127624e88708c3f116c30f44318a1610c23a5ca010e952a2625f8a8894071424549466f812619ba500c507140527fe2818a008c2b18544ff47b98b6e1ee2485c461121529362de8a4c86bb1f7c003835c958f0fc4340847881e303c40ab4ac58c92080a561c12704352b06204841500110b4e2cb82d3022211c21aec7df00121a5a105c34306b90806100856104152afe0a7816c9367048c4d94869899221a252ac2e3124313244904939812224e20b6c4bd14a9019e28185ce8083019c020816c94bf0ea452f83ac946328c41ca44998b2e0434277849892cf020c4b34abd88c605242474abb8d9e17124a1c067128605b255cc02305e12ade130875d0e1a0824086829b0e892ad615788ea8d1f1714369868f0d4628d2559c0950d7121c62ca887095632ac42c1821a9563045c09382ca955f0ebc1d6834905e52ab608b812700152aae0b4801702dd191e0fd8646913707dc44d42f586960bd2554c02d01352a9e17e831a901f0ddc2ab449988a212642364363901e1dc21b0c36306c217720b8c03d02e121ce1e88872954b10d42dc85e0954707ec1644a2f945e1be43f0873515431fb453ac3c5095e29d254fc7f50fe617a43f845f58c121e7c2fa879a8c131804304880480cf05a4033816c953b02bc12e4a9b8116020437b4a99850a09dc3ce471388b604ac08c82c909211a76389869c952f24145068a8d84c20fc449e4a85870a0f4420b8a4494b3130c5424a4d8b6a16fc4b44979837e070c07a43538b7222020b2c35302c9257e0038096927b166449e41818a0206023bcc295109d1dde1cd857108d51bae2b485730dd6168a33fc4530cfd10be21787728e4f257c33680368dd72074236442f949a08cc13b842f0eee1dec04587790f02126c303877d0bfa18143c287830dd625e439346eb86e6126c1198a4d0996230c3a1810d0dd51de63bb877b011609dc1198a4d0ef21c9c256897982121bae10588190d7e25e41e386ea8ef310bc26186070efa17f430285f30f0a1e0c1b9877892030bf451e4777816607fc30387770ef922a61d683a900e60b3c454820a8eef17f42f98a970f0a0a7420b81610ba110be2178777095609dc1198a4d120225e4364885d14b2082a4bcca8d14a524064bc8776885f1ddc526810d0e8610bc480877b0c0e1df454bc5fd0c0a17cc3c287830f0e16bc288882092f30f3c375490184ee08cc294808b05a20f0c36486bf10ba209c480442f821a1d0c08487270f0217f430285f30f0a1e0c3c384c10a22077c21747798ef21e1c0b08531123a17742a7843512f12a56101857308e12a3652685a30bfa16743c28a8d0f0120c60808830952712e44664a91821211ca547c4270a1e174a546c5f30c0e1e1c0b0877d151714c44954a898a5611844db4a878a5611842474a8585fa124a48cc919131d227625c889c950722b4540c81d0b45250e4a1821a94ff077c2a84a7d859e0ea253dc0f708f913a627480fd104529e6049887694770b3c51d4a778462020406c86a5112d182e305820294eb0b444694a3194620c32536ca6d08f129ce1c283a894e311842c24a6f881e0eb20ddc5570a9e06ec2a149d982122762536c02505e129ae2d9840f0ba125ee4bd874294d311ac453839494cf1aa4327845891a7021c4694a6590a604f2531c3d31019026614c809894c31b2431081c494bf008c16649058a12173c482857908f129761a48480949b29342c5877a94b7199c15e4a5981021baa52bc11d02620cd252ac45b092129362c4877f0b0e1e14526877294a718143c14a518486086a527c58307592936303877d082e18142f98783149705845064a498b621612463c4c7118d279613c82690eb5061e0de81868d2707f4349418781e2061a0edc1e303b5240e40c88271205234e2ca8235021227942b9857111a6) (ReplayFast.packedGroup 6 0x98c38b874f13ea1df258dc2270c62181c3c987291326021c1e685670aca15a42ac85af16361e5c08484ad040e197432d883d105a2b54462846c963716743cc83cd0ace15a458d82611382197441e88fb059e2c4258dc4690c0623b42e74aed85fa22724fac9f5033e07e4157842708262bb258cc5fd0e792c5e3038b158bfa1fca113c227162728243f98b058bfa1e52504c607132717ec3ce48818b76220233bc0090ced247e13c82630f0a2394440c1f90b09089e58282270b3a22023c8c29b13e9089e11386310b5e15643d6891f0f221fb43ca87bf11ee042401a893b0e2e21d44c9826114f61d3a3c8c631044e1eb42d786070f1a00d4301879b0a62177421c89391176173c21282610f221c3249cc79b09fe282248fc7ad0b5e116c58987950f7e00d41c2858503f207ec3be86cb04c60bbc48f89390e2d2c4e22d85af0c0e0e142c281fb0d6a0bbc588ca03161f180c3cd4b0d896e12cc3e24227844e2c1639486070e69298e287836b0a9d089e2ce822711031e6424ac6070fdd089e31883d3070a07fc2b4855905fa216c21c888114c6089c30387ed021222ac21289d10e2e0204103865d031e167c04e42278b5e1e5c08488ab0842271429b8461092a089c2c24a63892e26c445b853111a708a4249488185fa0f4c1c282e314c612ec1d78421084a242c4af46318b361e7c39f897f11021ebc31887eb160a252c043859b121e159c2b480e70c0a201c25c8a968c63166c4bf88810f9200d43d7879f1296166c1e88385121e105c2918a73148601cc0b089890b0a216422d86309103166c3cf8b0d0fd6252c2cd83c707aa243c17e80e70c0a201c56e8881059e1ff425688d2961b166c3cf894b070a0f5420b880d0ffa042425688aa92ff166c4bf48819512280c22d843105ce0d744c48880961726042ef8b098a6a017a54fc5670ad21fec3f48a9f0f8d2a8655087e0960f1cf458387c6960b2c143e44b078ff629d43f443fb8f3a1e4c04383fb11b11e462b485590f212c1639f87fd14ea1faa581c16110e92ba62b385690fc22ba43f088e10fd92c063f0841f0e292bfe3fa841f0e412bf6039809c94f7040c0e68a7a95f714c4247496f8ad2270432e818f12dd23861e288e0923f15a42ac891e95f316dc4b44af78842271257ac03510ad264e2d7829b10e926164c289930e452bce2bf83a308fd2106092845b1081138e27180f495e310641b0c38514c5067e1b0819e95b70d8456d4ad986c22b62366c3610d992b061b08ac08e570d84395425386c2094a433c36110cd257e1b0895e952f0d8454b491986c22462482c3611209076e1b081da941f0d84507400786c2001a0ebc36103ad00261b08008914b0d84452498186c226020ecc36103b125261b0894886730d8419c405f86c2017a40ac36110292a9e40082790f310b8601d82e1154d2bbe209850706b923462dd81fd128d0a0e468879d05061d12575c09105d60eca54cca990e3e09e43864937926e20224c8c36113222baa576c36110be2bae0038406953f0f1454f89c092db021c118896c808312f40204a9f90a62382549c293153d290e1d48023075921a61d483ad117e290a020c45b0e2621a4020416f80d201bc0b748ab8aca15a42ac83a911560eb247fc4610b7a2a4a455c073059e22aa33dc0870ace15a42ac867b0cea217441388fe95d3214c4e04859846a15a42ac8859040d2b9e3fb8a750f852b163fc8ac50f892b86032803e95bf00d404f491f81b2247a56ec4bf06e60c52562ca750fcd29ee2b48559158a058a4d7c58507520eb44d6c023131126ae17183b292e71fa438f8423082225a24b8c425081e108434e48ff91f6081c1678a7a91c30b4447d487f8522174a3efc02505e51f6e0848ad68f6b047c09982ca8f23036c48f475f8252231a2a0c10304010d863c8854106c21f6a2f6c20107e209842ea455f87860b444d785a286c3157c2d783608bd3090c43f455f8be61f7a2a0c5fd0f2114fe08488ff13b10e762da88e08667107c2e841a993621cea0cfc28f02fe25cc0cf833303b2144c0d44333851e05fc3af839d0e55067e1478005066605fc4b980090f6a11942de853f035213940ec81b9033e150229fc53f051e1cac0bf89ac8a7f14fc0028333001214043cd453f851e0014199817f0012140429f872b0ebe17b229fc5ff0e55133e1948792833f05fc26781fd08c6054c07a819f0bd1133e0fe817f08c6054c07a811b051e1d7c3bc8005066625cc57081a90d9a157c267853f1445157e1478005066605fc0fe846302a603d408d877912e61b340d4875f05fa125429fc55f0a7e071c4d545e9851e05fc4b9872b035207643af85e912e126b63af85e892e305fc3af89ac8bdb17b440345e98bfe17a43cf45418ebe150229fc5bd0b7614fa395c00506660a3c3958add12e2180c3028adb0baa107c3ca4add851e201450085d5083e235c3cd472b92e605fc0028333051e2b740d5811b15be16d43954add95b62b224b8c6050f3923ce11e82370eb91de60a4897084a70a3c129869315ba1de42dd88f315cb17f43cf499f9036225a479c28f04a62b742f387798d261cae47285f78be61e722fac81d02890ab639d899f0ed9094e0fe877912e60a3c54f82ad0e56094c56f828f153e0abc1ce879d101217dc40242ad851e0014199817f12e607f43bc88a511e6)))) (q (q (ReplayFast.packedGroup 6 0x1e7a136c227029e00e401d85670ad209b42d783fb092a10dc2ee85310c361de41e389c10cba20f447d82cf0f021e3447083390f2d1e062b383c70ad2270432e883d11f60b3c04388d907e2089c01d84370b5e17742988537056607fc2e685d10f0220a418c8339829e0ce23c0c087078e15a44e0865d031e206435f829b12321c123bcc7930ea718143f3461b87aa130c17e89830921125601d81ff11690fee01d85af11d50c6614d88150a3e0d1c224426d8b3605842cd8227029e00e401d85670ad209b43f58087078e270446c865d07e220f447d82cf0b9a0c643e488e10ffa0ce625e845b0e2611f218cc3d509860bf452c8315125213541b4835c84db21542c0841707a20e142c28463148100e62cd8039121e00ec48f859d0f32098c55a8780807300ec2cd8039126e247c55a81dd83fe077450f82790ee507764d7879c8073098401d82270b3607fc01c891f116a23ac1578a0f15a6012e136827704c61c2a01cc5c104c210ec3cf827704ea098c3908aff0eb21e1c47287790672037c0ee804b019a02ac34b81230072233c1b7835c8077167424a897f044e166c01d87950fde053c18c88d7098214c452c848f0f7e116c57443198f2a098448f827704f209d413187170fe61d3c3be82af03f21de412c885f0d9602ac19c8123109a001a01dc59d092a186c01d87e512de1e6201dc61b079a125401d860707f500ee30d85690ea627044b7865d107a0c6401d878c8633159c1e688fb059e23845888796807727dc4bf89810ace0f343a985690c36270432e883d11f60b3c2d78227029e130c17e8a59007a124418c85310b02118c037803a8ea71254395c6070f25186e2ce897f044e166c130891f12da1e64553860104ee09d4131871b0ea61e0439582af03f2217c12c86b1067202ac09181dd0c36001a48fc1ff0af215ec2d785bb123e289a4b6c96d1411289e3ce8a1f0ee526be131878492db12544bf89f7055e283c0438227029e0f342cd81ff135e1304298831712d9283e3c982630ef527de4bf88b7135d09b63b9826d0e1926be3038b0e807700ec587484d83ba146c42649718a0611fa2ecc581029e12445558aa2892b12542ec899c921b16dc3d445d98bfa1252170c14f070a0f4c17e84c314b20ee4248890b087217642c08463080e0b8400344958b3a25fc11381ff092a1e643ce8385029e16bc0b6890d0f361304298896d950e288c4b6490d892a180c3ca416d897a116c486816c892b167446b8495044e25fc260853103fe053c5118a87091e15e422d896d0c0e1fca4b6cb0b0bba078c21c85550aa225040348511000e04ec0b5495f88421ce24a9c9530ff212ac3e249538962129c3e0416d8b0a053c551816c927b0e2c4b88972927726242c2845f058d00ee04382270ad215644b684070c5e00ec40c895302d5240620a83d11582001c164885a91a7257c1d748ab87120fba44ec41514e521661ea844a8847106c2114855882e0e141e889ae8e73001c00486ca83a70f0442a81d28cf712dc25687c08c7f001c09a463185de0ba42cfc009058d151e21084238a2a22ea12dc42315d5089e12d87290bfa096c1138631086e167439c87290e7a16bc2ee85310c0a1cea12dc59f0b3a089c31881ff0ad2156412d8799086e19ec3c980870a8e1e74194863f0f1a00d42fc879b0a621794507877301a6287c42b463f8cf61e4c2a3879d065210dc2ce879905fa0f541dc857b088617841ba89808a8f19ec3c98087086e16743cc859b0ad215642d785dd0bc214942988537055e1e6c3b984b310b21e3401a8a750f2e22744e088d910ae196c1f880d30c7e173422484e70a2e0d940e88546913b09841368ad30e19216617e83d51252271420d8369088519ee21b859d0f3207fc1e888b50f3a17e43cd85311256178c2db85b9130227141b784150885096e2fe825a855b0dcc4fa425b844e22ac302838b0b3a18c412d8437055a2c1c56285af0bba14c457342ad8b3a021c2cd82ad062e20043e384b908b614c425b8035125616e433d8acd11390c5e2b385690b5e14245258a8d0b9d0ab62348087161a20143e285af006a23ac157878304c6236453d83f10c2a173212dc631044e22ac30280870b3a24041568801100a12fc17e853111a6096a156c22707aa18c421b88ab010e16742b385690b5e23ac2ee81c7055a0dcc298844307e2107c49e82770e350ab611383d503fe22ac30280870b3a1ffc4d887f9055a0bf431182cf00be21641ba802d062d2406480880115da2012480c5670ad216bc4758901098a2a5a480c3010452289a455c5fd0c0a1674113863103fe1564517890113ee1fa440088050f8e1fec1c283d10a6212dc01a8109125624ec2db8973115527de2ce81ff13ed24062ce8aa10fd220041eb8900954316744fb4a2f886e27dc400880508b612e429885e30452123a4fbc4370b5e177445a87e50a621f9a45ac5af086e0e141e884170a46290c2e888b5088d0c7e1718373098a0c7c1c28af1075e005404b489d8a6212e444e854f05ee0d9418549f58a6212fc2a7491981b20272113c631044e2c6c3ca8b150fc2021c2ce87ef0e6a15a42ac89f50fda2a8447b8a2f02121efc10388d70cb614c425f88b70c3a124c1598919027e27da4fac3c70b3a1fbc2b3856913ea270432e883d11f60b3c50188d693eb16bc130827704ea) (q (ReplayFast.packedGroup 6 0x29b6536847a92eb14244a48b39098e25d25b7c5b308162832343c2df0d0d2db63848b4b0e8128761fa8a1c8b3f132c2aa431b94860ea401fc2dd0b3d005e171831b062a01a401f8017002a28fa5b5c2bd16d3199c0b98b1e94b700d452d486f90de0b2252dc26514b52d5e2bd85b10b662d5a4f0c109095e2784484c10912112d9e14c85c6896b0a5c25a4a5b839a296c4ae46a58d4a0802343c50b0901016e02d868706cd2d96285847896c70254365493b94e6290c49d4b61812203425afc2cf14e52d761d48a43058d2d6e04a800a96b3290c04b466f843e085c0fb866e907f117441f487f8b6a21fa5a5c51116952d5e31883a896ab0e1443444f3852e2262270c4a309361f02233c4f308d503ce27080f308cd2b3e0038009080d2a9e14982910e0d29ee08c8a7a91bb0a34553467f877a23722afc4ab0abd156e2ce867e87bf156c1ef4319883e0c62454c597115129ee0fd8a7a959707ec5674aa783ea2a9a445c275111523762ca88dc8abf16242af467f893e2b2a162c2c50cfd14fe2cb853e8c2700e43094473845e11ca575ca9315d5042e2ca810a95ab166456a468d84de1a320d2c291034928b622d8a2c94e300f45384b538b5e1742420c4b91081257e20b895e959314445644acd8a122b32562c34d15892d460f68204963f036458f43df8ada0f7a5a7c29906652d3626b84668cef001c33b467d883619f25a5c41f12c92d26205869c968f107c1ce4b458c5e027a5a1c5550aae13fc2a14b418996076c0b8814b02d105c626581db02e2017a59fc14702d12cf60948b349677106c2e64b39898e14244a48478954f16d45538a9d07d6097259bc40305aa0e5259ac5091292231a160c2c109092756228849f13a91a0e3418b338242045c09386788d071c8c09686829663090c39e4b2f847e1c02511c1f51445007e00f82f08d07046c3414b2d8a1a155a595c035096e058a594c6c9164f03643108b1e87bf0f7c45e4b2583b6059a591c1f3048608624bdc5d10b6a25ea45ec55b11792c860e6895c963f020c04e4b1d8a36271258dc4270826271258ac5f10f292bae2da829315d5246e506891b1405222e11881cd02060af44458896834b141c0c181a491f70b541cb47a588ba11ea3bbc8190eed0b0e0a7886a857f0b0c15f87a511f61bba573c57b0b7e16f45734b1189fe0d724bac97505e125c622e8970960f1174281897494df0e1c5374a2d897a11f24d7c21b025226ba425c127043d15762cc807d145911ce13a884a88df11bc2ae847284b705143cc425384a60a3c2c1857b070e0b2c12b825b0306001a548c597152121be23181fd10dd215642a855095ef1d5c134874295df103c3184aed853612d2575c5d10196173c2098a9f89fe1f32085c10b153d2ba6096821c92bf103c4af4ae78c620ec2562c01f05e52aae2da85d0954f07d44374aa18a2e1fda54fc2d708e10e3e14b838e8beb14a416885f4952f0b440a24a8d955e00941d74a7f821a0802313c6270d8929ee0a3864708be2b3c12680f494e3132c5384a7588ba1392484c597121129c61bb831c94b3103c57b4a418b1616343b34a2f88a2127c51b4a2785c6131418a4a23851a085a50fc3410e4d286e08a81d702cd283e08b81270d69161e2c385890ff51b4616586d09413032c3f884ff08261ce2136c4ff04d91fde2da87f68c9b166440c88270c9903c60de80f093ef109c1ae442f885e1dfa4c1c29b1605246e1a489ea873f103c210839f1306161400380090599235646a875b04ca1d0246ec2d11142209c48d88dc93cb27940ee876e93d7280c28482f1004a187a429c853040126be10d8127155d260e2d88a70892b118c24a497f8126239a48cc095080d00e601c859d12321bf24b6c22106a5247e00380090d71246648c8039123e1bb449485af151625b24b7c5b70b720022467c509119d25b630286fe923f00e448f86ec925317f4380491f8c0e1be248cc59b00721c0a480c2ef026211fa470c4c114fd23662dc89ea919f116c25c8a03136e153c2a888bf10ab01bc1bd414d829a017a408c00700121a6a3fbc2910b9d1f0e0ed88108f032c2c30dc54f0bff01bc2a845598b7218c224ac15309210c5e3d4863084db104c1ae42278ba2032c2e7872115de1d6201cc239007100ee219835c807300ec2b38569007209b4487859d0f320c5c3fb82270fca021c1e389c111b219741f8883d11c21f0c1ea843708860dcc30287fe844f09b401d890f086e089c1e8885b05f21254265837303b6110c204895a892b09b401d890f0b3a07fc45a88010f3217fc3ff431784da16743cc831707f717f4400431784da167401d859b121e10dc01c81ff0b5e22d444188eb0fca0acc04383c711b20c5c1f8853d0a061732170c531092909b601c803b044e159c2b4814f04da0fec17085590f261e744e084370cba186c41e878d11c21e5c3c0886a8ab3089c0a7855910a921de2fe8ae290ab089c01d84370c3621ac2fe8a9e909b0f1c50d4495898212522acc5fd0a622b8a170c3fb04da00e401d822705c21e7421b85590f0314c44d34559829e1e0426089a685c3089c17085fd007610dc1e885690ab21f1c1e7884d040a19740c7809d01a6036438f8419088d21361c283d100e6020443b871e8f030f442478a2308c22904321c40912011256321892a87f709b42cd83399296) (ReplayFast.packedGroup 6 0x16dc4b483c701b2010c21b839d0a620afc2f1873d13020dc43ab81cd16d50e762fe85b90b6e25a42c583c7100216741ce83df09ce2b341a787fb10a2126c3e385a3103a12721cec43713022c242f140058bfa201403785fd078e10dc475892b15162c2c512880108ae25a41ce8549165220041c58475000a08941a944758b3a162c2d18529094a1f1c39e83d5007a291a22bc5fd100216742c583c701060f7c273834f0a1621443fd87c708a2126c168846b114e136a1efc5fd10020e762ce83c701b2010c5b5858b078e0724459849716fd0d8e2058389086e0c6605683ee85eb13fc3dc42c38a1e2cea15fc36d0a6213044a085e30a9e22941b1400588ea0bd40028b4c80df08fc03786b70c0a01bc22b8599010e00e42f982c301ce0f1c15f83f10cae104c21386070b461fc439c8617092e2c2c5bb85ff12390afe1c5806f078e115c161839d16ea21cc32e883d057e195433081e9117617cc07380870b82010c30387cf0fe20c645c184ff04921ce405188aa80df18140378457010e17cc16180e7078e1c14364865710ba0fc409e88730ba222ec3858aa7021a27f2037c605058617cc569829b168e107c22b871b10321afc2cc803900dd0c662d585ad07bd01be20f88bb15a6039c47584370566220c26a806f0632107c30c88ba80df107c45d84371106135407388eb0566292c4ff853d130220541e385a308b6284c2248497161a0d4c037873b0442176238dc1ff0be604f443987830e86292c4c2471187f223ea22bc45716e6115c38482c30e221c66302876c8e23107c45d8b8309fe1d9421a88830c3314d42a588150891115e22b86190d6f181c38b461988ae07cc16182990be6039c4f385cf0196104c56784ff11ad185e39c84ff0fe1134e4ff87d309fe1fe222bc5f305862de422b84878c0a1c7222bc5f305862de426985f316f21c1435f88a10a8a10ec073871b086e289422b8719093a139c24385cc89a71c4421b8851144a121e20d8b4888af108c5b7869c860f12ac16886eb118a0e5a161c3070bfa1c7c1618b1687d3115c24384d30c2d0b0e3b78877078e166401c86191382206435f85a305861cf425b84a5095a0fa43e388010ff616e456682ac85870f1c2d1849705861f1c1b988fd102a1ada161c529095620043fd8531058518660f48785055e186235bc373086e2162319c2af04550c1e0f985fd060e1c7a1f4c4b7094a12b43e388010ff60ab4298892715990c1e58b843710ee18641598981102a0fa441c840d060e25a2316c1f30c650136196804c860f16dc183461991d62a943bf8af886c70d3c22443078bba14b4567841d140d037614c80dc84cb102c58840dd83e6090c30c40438be60a9406e85fd1012039c021877104ca098413a82630ba2032c2e787590f0e1a4c28381f91321099630380dd0be6010c3b8808700720d8c2fe88090fea0994302880709fe143c1ae840b0c5909962f980dd078e010c3b8808706c617f440480e70b9a0fc457f864d0c5e2c7a113c26104ca099c11340438be6037435b823f01ba17cc2fe880916f21c8404182a501ce07cc1e38043060e172c14b875912a218b448786a10e7e1814403850909fe1ff41ae84ad020a10cc3118817114518b61e385f30bfa037440489510c0a201c01dc4ff0076139c2c585090ffa205c3e484ab110e136e2c584ab0b46207437543078ba2032c205835d0c0a13fc40340438b160f1c06e85f30bfa20245bc872101060a9407384db0f0e099c06c82a9054e173c2e6829707e2106c205875906ba134402180a1164e0c1c34a892e808718b431788c9104e02ec1ee8047008621e2183c58b078e020c06e85f3005a2c9c34a86c9072e168c16783070c0a125c3e4880707aa291a26dc1f5051a174406585cf0816136c1ae4b778a5a2e0c39c49dd8836146c45d42bb917e145446642b9821a0ade2b0861281bb0f1c15d80dc831f06c42d140dd8c0e0adc15285f30572039c47580dd010e08c446b88b70fde02742cc80390c5e063c32686c707e2168c525849b0fd90ae606e8087046217f41e38b7716da21cc32e82bb13b9037615c80dc915710e44554b838a1e109c45d4b818bbe174432c8b7b8196173c26a8ace96f30a6456940dd878e2de406e82a50be6039c4758b7281bb181406e4b7187020e6206ec2a50be6039c4758b7b01ba274414c8b7096f70a942f9858b01ce23ac5bd88d70c0e22dc39a8b710fde0a642ce84a50e2e2dfe59485a296fb1cec24b84a503522c343ff845d0a6e26da5b8c8eb16e21fc25bdc1f30be6039c47586a10486191c2038127043601cc04e818f0d8e235c3038b410fde14a43df40f981f205040744b7996ee18142fe858b0b7216dc4b48579054a201458b84370efe178c38f85311002167458f818f0d8e14a42d187c7093610c43fd4b778c0e17f415288eb0fe52dd6303877c96e7181c3b449cf939e1afa5b8c5e10bbe032c21c852d0e712db62d785bb0f092ba60ec85528eff10dc1b6841d0bc6112429a881487d3205420e8838809b107402640af87d202ba26fc19f0d2e023c574418789be061a38dc7210e2e1c74545871a8eb70b1423847438f061c2c3ad8b4b027a1d0c07b810d166a1dfa59cc243168113a650e82c508e213a42354af78b860e5a478cb6d0ed918562738615095a1f6a1a6caf704fa23c200fc34d003d))) (q (ReplayFast.packedGroup 6 0x10443ca80db085a028c3b983df0f3a0ffc05240a38dda1e5439480a311ba1e72051c70d01b6163c27a83ff050e0f2c2df825d014602d431d86a313aa17ac3cc879f070e23421e5c70d050e0ffc27a858f01b62a7421185a5138a171436a86210c561e341e5809b806a026a216c7950d6a039403983a5085a1dcc3a38a9d0b7617c43cf442d87e21bb4386879501b61ca436d878f0f1210b40528a590f390296138858f09ea169c2e286d50c7a19444de80a502ea072c0cb442d949210b2208c79b0f2e1ca438686ed07e61e742c784f5050e0b84256841107e2102456084230ee6169c2e286d30d4621b44568a370f32159454485a3079e1e32211c5bd153910462f380e70f3d0fe61e88a7287e7105c1efc5d50ba216cc49c43ab828a22b416784e709ea0eac3ce43bd882e0ea21d5c417104215ec1d4439d81221ad21c9c4ab04720f3c3094371828e286a0adc4c7165902362da869880fb00e416883bd0b2a12ac2d186230d7e01f404688a102b619fa1a2c95706890d46260895686671e5c3a281050e5109fe13f835103e616bc14c85d306e20ccc26b8862866716bc0f98333159d0dc61a885af0532174c04983850f150cce0f98299109e024c1968387066624521b7c3b1121a15642c2427f84fe2c4a1b1c1f3080d0d4620c842516250d360f9824315850d16358849b0d350cce442896f13950c1e1c38411057d0b86170872904821bb2170c23f047a1b9212dc25b0f2d0afe2dc83ee82c704240b1427f870a0f4453c414d87a210dc0268a250c86214422182f906f20534170427d8bfa1fa2136c50b0aad09a62088ab684cf14143d24227815a089a132c0b30159089e21c82fe844b18c45b240e787a210dc221844700da0382071c11902d101be2d78a0c809b0f4451e4043822220c2002c5f300860014026877104ea1d6413b8721126e039c130833311320eac3fa404d808600142f9804d0f0e09a440480e7044d013602185f3009a1c8403787f5000a09ec3ac827f11ca202427983aa80df17cc0218005009a1c8413f880904f61d64472826100de1fda026c5f300860014130804d01ce2d3c3fa83ab151e279c13685ce809b010c2f981f5000a0984404827d09be1d62021c0050086038c4b185f3009a039c1308899000a294c133848681c718140718043009a0014112826481c718142f9804d000a098456980e70c0e038a132c6070efa098c3b4422591aa063405988f11696098c3c140438be6013407381f9000a098402140e381c6279a0b9c52d09c9038e50485ce809b0014130804d0b7627941a685fd0f0a099c38f85b90b6e25a430288050a2607644f78638809b001402680e302e61e14133871e82e709fc134870a809b001413080e3069a17f458b88771616037c0f08379009a26344b48435108d056e1fc83f307261d6a071cab5162d010e1578b80807728043a584ff0ea9001611f8004803300e42c583c709560b442d189030d7d00162c583c7000a010c2f985fd1012039c07187710072021c30387f50c0a201c132803b0e42036400c873f11161d6414885110f0e173443981e907e2207c42b86570cce168c0ad82bc803300142f98605100e038c3b880390c0e1fd404385fd1012039c2c583c702e61ff403887c906e6132c4618759021a04f440c86bf0b46126c00c880282e70b0c043838b166a25d407b8a65044900ee00285f30c0a201c07187710072181c3fa80870bfa20241e3841f01ce0b0c01d85cc81c717cc00285fd1012039c2c583c70086038c39f86070c0a1fd44038b7904ca1c8414b80d901061d640e682bd0cca199c413817310da28cc3e482250ffa12b42d18019121d089650685091292131456340e38be600142fe880901ce0f1c02186070c0a1fd44038b3d16f21ff439080d90106038c180837309960994112828d03e61fd45bc85570b960afc5a182b50d410afe02e80e10d81099616185cf04ca1742071c24303e6039c3e484ab05a201c4311890f01ee053c260894280e3162c25585a30d7e209c4508306803312fc1b983d505fa2b7418e8495003101be2e8867d0a0e102c1ae4005847e0012016c37712990016302806f078e2da40378005078e235c2f98b1701ce0364059804307160af40e48607005a22dc29885dd00e222ec28788d90c2d00b60378b170b16020c2f9802d0cca199c303882710da1fbc2ce85a3092e129424d87350fda292c15f83f1025219343b4402d80de2c5c2c580d900860af430387ef0b3a00b428487ed09362dfa016c59d039217cc0378b1701ce02cc071808301b217340168981165216742c585290b461efc24b880e805b162c1c5802c857f292c284848107e21a02038c5db07c22684214402d8bbe196429a842900be0d141a8855700e2125c01686370b4508960e48b6a800b181400282250be6039c037808301b202cc21b88eb0bba0abc15f853706c61f5c205831987120c621b1c5f301ce23ac1578783130210dc1e380430196108c20d89dd06de1fe4221844910521d541ea88a500ca1f144a98a5b05a21cec311814f0486230215fc5f301ce23ac15984370bba162c1e3806f0ffe14f42ce84d509ba2ca429485a30f8a125c4058b7d08f624845838119058d08962f9800501ce01bc05982c3086e23ac51282bf044a2b3a15fc8eb055e0d8a002c06f0bfa201400285fd0b72) (q (ReplayFast.packedGroup 6 0x14cc026448b8916013229dc53b009914de29b804c8a5714ac026446388c601320a7c14f00991306260804c897b12f402644c389860132266c483099912ee25d804c897f12fc02641578906055a29ec4830a79124e249804c891f123c026449189220132246c48d009914c6298804c8c77120c41a446188c2013222dc45b0099150e241854285f3120c17c44b98972013224cc411105e126212dc53104b50fd61fa8b708c6f0f0c4ca462b8b76177c2f0862b038202bc12a462b83fa02bc12c461d878e021c2c68039074a006416886bf104e2bdc26d4619850a101432645eb853621822ecc45f03f707ec2c2426f83d209bc10145d3881e00ea2dfc239095615841c945ad83d204341c940e3828e038a2d5c23312d5166626288f88aff162425683f28a4716241d243fb812a087a026c7990a461e641fd85990bae15fc3f7803705f201322ccc7990be6200a2bfc6070f31148e29187e48ab3013c5b04523800a1bf2282cad9142113ce2f9816089bf1024469449f897e14ac2a8407780ee2d4224ac03903d216a4361403f85ca00fa01bc0370a45121e2c685890ed511d624b89b11016242c24782c902921cdc25381a887ff140c28a82c0812f09d453f4037806e025c45a896085bb20bc4ec42b987fe1d12073c4a70571025e20b809301ce025a16dc57f08ca0c6a04bc3d7082e025434b8097070a07dc0b083a905ba21ec1604097882e0f5c1c3880d14860cdc196803702c220842e8851f052e260c04b4037882e0f5c0b08821058613fc01b82c18012001c0aec2c705960ea201bc3d7082e0dcc489402f839a11d40028597038a196c416861d0caa1aac135810d03d200e4228849f0a7e12642388a2b005e05741a08143006e19b4329866b05b60b0223ac03513c111661308203040207a4040877305261c32211c5190a0a2712208c59710910ffe2838b1c87f312b42d143df8e1a13fc58d41d583aa1dca0b9c10302e50eae0fb88ca853f0ddc2aa425b8b72249a0e2c1e9021a09ac10141a183e6090c477419d8456241c4c04173806a1a9209dc42512c904e63a281d113bd04de3f580050e05039604380810f26109438640c9841a04cc08f82cb1219028e01080a301ca071406481370342096c3cf81390bf2180c3ce88950f2904e601080a301ca07140648797026e04e40d0825b0f3e03bc0ce879b0276058452f88bb084205ca064c07301ca0984051875d01ee071439482370402206435f858d007203242f7879b053e129425b87990f1a0b8c5018456853f168c2f885e707761e543ce841716ae28320b9c173138903263cf80e5014600841ef80c9018a1ad408e80ed07561e6c03787a3053d0eae07280c900e60984051875d01ee071439482370402196c30e842306c21e3212dc0970536115a0e2c0e504c2028c3ae802100e603dc2168119022a1e5c3a2825b07f21bb404b80c90b2e00e411c820110321afc0e284970cb620b41d5879b09de2d7c23743ab875613043cc43f98f2a1bb4051875d04721bb412d849701461d7421681190f2e165c0728261007201cc07b820110321afc1f9c3cd0b45096e051875d085a04643cb859701de03ac0728261007201cc07b825b0236080440c86bf0dda17c41e6879f0b46180c22c879a84b7028c3ae842d023203bc07580e504c2008403980f704b61aa442e899b0401096e3ca875d0f2e165c130803900e61bb404b82390192080440c86bf074a1e341fc82cf1126096a1d2c3cf132d07161dd83d70b4612ac3c640e581ca028c08dc99b0eb9039605180e50042046c09b8139038a115c2088096838b028c072811b004204e409b8797074a1e6c1ff813b81461d743ce813b1532067c0ee413b81461d7401080f7012e1e7c3cd819f0dda1dcc0f483930bf61e343ca841910a1046e051875d01ca1e5c1d2879b004201cc07b83f30f3e046c3a2813b01d603bc04b8b030506080432d882d0389116624b849b15f61e621ffc16111310fce1d2845707e62c520e2c5d7038a1e64103c4c115f5071645684e709ea1e740b085ce81cb00841ff8475074a1e6c48283a50f3611d439481c508b2028c479875d007201cc07b879d01ca080432a86ab040e005c17b880d090e113c2bc845b0f32129424285fb0bce14943ca892b0f3d121e1f88475074a1e6c051875d004201cc07b843111f2139c28684fd0d1a04d44e2877301da1d1a22cc2e30afe0e1c53b843109fa2712103c3d71339071605188f30eba163401c878d096e07143648458838b028c479875d0b1a0e943cd807301ee21743108201040e03940f483f30a121dcc3ca85b5038a174a23ac3a50f36028c3ae803900e603dc24b84c7098a1ca43c6858d11e61164364885d0c42080410380e503d20fcc3b987950b6a17440e2c425038a1c3222cc5a3079e1bb222bc5e70f3910b601086b48847008407b86ed0d6a116408e81d0838b07143764411884a21d42ea85b315b50ffe08c86b4874b0e941efc0a30042025a1d2c5f90bde2c0c3ce411b8042045435a40e581461d7401089db0505028e01080f7042a083c50786b5023e046c07680ef0e8a028c07283a5014a10842078a4913890f2e19683370a3d039607b8021042a083c50786b5023e03b4077811b0e8a028c05285d10bde0582052c5f90f39028e3cb86b501ca1ca4049870d0dda01cc36d878f0f12) (ReplayFast.packedGroup 6 0x105c06443d787ae0322156c34f14b9013635980c90be618143ee87d5055a013427f850f0cc519b6295892c8ccb17cc3ee46638012001c33144918af616c42d981fa86c30bf4248414d8f1e181435980c906c21cbc3ea86270fba1e3c0a6863a8c4f17cc3c743618b1a0d641ab8039046e1bd425b83cf006a0c2c31385a2863f199c37a42c38c0a1e3a01bc03708a21f44332878e806f0d843ea831f0f1e17f430385f30fb203240b086330f9600dc1618a84863f0c7c3ea8361807212841ad86ab0d7a1bd4250858d007208e426f83f30d7217e42f787bb01921f2c01b87d8863f0c7c11c86f4863f0c7c39780390cda1af4355835b09460d843dd46b78bce1f621b0c4c703fe1adc1b086f48cdb1bd433686b781921ace303878e8cdb00e42c684df0f76131c0ff83618cce0d8417183d71139199e3e580050f1d137e1e7895886c30b8c1eb8923070a0d8457884de863f163401c81ff094a08dc1ad86ab0d7a168c1dd86f507e61ae41e780c90f960c7c3dd46658c0a1f542fe86070be61f6406487dd0b5e1424410863b8f9618ce00286f486b70d641ad848484a7067c1298b5c811b06dc046805f00d6033230fc23904661bb21b5c36b0d6d0d4e31d83528c2f0ed41f7461183e62942103c6cf104e0a1c20284828293118c0a482068bd713244a2454795620eb2254c1f90c65032658280c887430b8c51f83a107610c6e29885de85eb116c2c24227880a1a3a08aca67095103263ca81150ed21fcc064874f052e17cc3fa85af1132235a064c7ab0efe089c3f68605022a1da40f987f30b5e175c3f8831b0a1201bc4af80c915e61ea213dc5090c3d08f62c588890b45089e37c87ab0a8e1c5c13d87f30b5e04543b481f305ea1cd40e6823d000a27443f0860511ae089c15e82a50bbe1784296895f1176143c21c8616844f0bd439a8105095a16243f986650cce22843088b2b0f7e089c45d84e713aa14c425f866c844f04543b487f30bae16bc18d828d12be0f4c1c28699044e16140a28b631475151e08a876904fe1dfa239c5310bb90bd63ca860505e90dde260849285eb04543b4824305e90c6e3f987f516a6173c065840f0c2d0bd63ca87ab0fe604543b482f511360a6414687950df200143f082278fe616bc08a876903ee1fc41c2858508ca257c2e6850f044e185a17ac1150ed21e5437c80050fc22d8c1a686ca849b0adc23783bb14f907ee4af831a83c32d641d641a58b62118429584e48277118c0fd41158f2a1dd43f9811511ae1cd4119858d0a8a04ec27385110a1213fc28786170e9e1fb447b898512be0e1c13a82b707760ea445482cf0ae62a44417847282771cd40ff813b034a17cc3fa85af0d0222ec2e7895f084a0a7412682f4834b1cd409d82330bd606943be81e90be61fd42d785310f4a1e0437e84bf0fda04243d68612834b21fc358895e827717cc0d285eb046616343fa85af117604ec3fb895f0e2e1df429681e9161607842a983770f7e1be43d689d101022bd20d2c23303fe1d3c13a85f30fea16bc45d85470b9e257c4d4829c822b08cc3ba87f311ae1ec408a874f04ea069438b87ab0a8f10942a288bb00de2a4c5c186170fda1df41c38451021a126c0f488a90776184a0d2c11503fe02cc0d2829d0f562d4c2d78ad112bd06962da81150e9e08cc2c680390df202042f987f5034a1fb408680970cb6206441686bf115a0e9427387bf1176132c4af852d0f0106963fa8509098e01bc2a3895f123a14b452a8854822b14440ef86b310fe257c0d28123022a1b2a359c6b30e2e077c28882330b1a00e43be87ab1176257c2968551098e132c3f687bf0df226cc40d83a48d670a6c35945eb84ee098c38b877d0b6a17aa3d8c7f311ae1dd43d887c311761eaa3e1c7b112be16c43d387aa8f7316cc4f947b18a8a143c30b87ab0a6223623d5c5f30fe91dd63f087750f291e9e29884c10f011e960ac84a511ee14c437e45ed8d92217435f85ed0eed1e8e0db88668f330a0453f477f8fc21dd600286f88da705fc0cf8a9c8a3b063428e46b98b160f1c2d1454185021502359c5f3160516b613585ac8cbb0f4c1dc4635810225522b7c6b506c71ae41a2c5fd0d7617cc005c697001616bc1b14335851a2aaa005c6b30472163401c83bd0b820b3419a82c90d6a00143d3856f0c6a1dd448b88190d7e17cc30286070b461a5c005895f092e01bc1a246358d6a0b2c16685f311021a5a2b7c33500e6020449e86d0877b1ae416382cb07760f1c3d883bd0f4d096e202859101160a1412d82090cba207c41e86d3090722f42e2425b8ade15d431a404d84b60132079c48301e5127e24f804c86a30d440264207840e01323adc48313a50bd617a804c85770aec026474b90de01323a3c9bb00991d0e55e804c8d431a840264739957e013239bca2d00991c6e48d804c873f0e7c026471393d60132382c86b00991bf6467804c8dab238402646c390820132360c7c300991ade4fa804c855b0ab4026416d82da0132078c48301e10106020804c8d6323fc02646a58e2601320ddc48303751a8e4db804c8d372334026469995120132346ca870099187e30f804c8d0322dc026467f9406013233ec7ab009919b64f4804c8cd7263c0264659928e0132329c9310099190e49a804c82ab05540264149829201320a9c15300990bf617e804c8a67))))) (q (q (q (ReplayFast.packedGroup 6 0x5a235bc43707710fae1f586b30fd1146e29886d487d70a5c28d85cf02c217542d885b307d61f3228dc6b30fd20a5c288851b0a0e1f9c3e685b30ba2180c20543558b120d5423646b38bfa1e4a342c3d5088503ce12e80f30b0919c621984428ccf0074506465d8a1e2a7a279c7e70b9e174406584ff09e519662f987ea8a5f0db41bc805f0f9a14bc27f85508c7328943e646378a2614043e6405589960152319c4370bc105ae01e816a8bb7176c10846298816106c2b74615803a1c6a293c5f30f2513ce20587cc819f033c3f5401785fa005a218c387081220321c7c5e715c905361c282fd029a19721aac44f00d9047e06787eb0482201c0b08131023e1c844c18aeb10ea10943ac878704c2292c08181e90ffa0bb62568612826305841dd83cd0f5e0dcc20b85cd08860e1427f843303f5047e2c68039019e1fac1208807023e206435f89950b461f2424b84a5095a1ff417185090d35047e04082410a8226cc30a87590fee1e1a067c0050f3d01b60f9858480a7014c3d080ce80b70e14036402388f211ec16780f710a60e5a00ec0230c6605842d985b10b6a15e42b7801d071e047c08c811d148217cc3b987930e8a1d74394859b046e24fc40c86bf0bde1e6c21886370f1900762d885b302c215bc02d802301ee18cc2da8579003a04c41768133025611e424b85f30ee61e4c3a2875d0e5209ac11b81e90c260f0c1df878d08360da41aa438f8b6216cc195856e806f01742a18552800300dc000422f806e08ba1a4c03710450b1601b82c4864f00dc193433b806e19c2155c0370d09072e01b8628836b021c45786b882eb17c40b041658786168a0a1c36d089902361018201009707a40254063829e1c1202dc5b30b620584234865880971dec045870a804718cc0118a4102c2166c2d985b10b6a15e402d84f3138a1ca43ae87930ee614540b288f303d211fc16f83490f1a0f0c4ca86c910ba24fc3a2804b040a01cc045870d053618e441287a301a1012e2da8261009606b404681aa80b715e4463816109e60262011c57d0046086c12180370afa008c10d822d0cc615e428a847f0692018c1c7847b092e0b7c167833b02c2166c31985b50be617c42f787290c8a1e4c3c686db0ee61d143cd858b078609ec4ca86c90d8e21b431086410dda00d404180a1061a281406a805b02ea072c0a182ab0a4e06d2332c2430e5102662f7879a804718cc33185150af211fc1a480230132084c2ea40998afa026410b46638b6616c42b746598bde1f4a31fc5f30f1900862d985b10af600840038421076118ee004800706c518ce2d885b30c6215e4319847f0a2a15be00480070add18ce0b086330be2105a319c5b10b6618c42bd83b102c217cc0514627801218fa1f6c0830482298435c43eb8be2106a1cfc43708e50df61f583ed0b090d6e37380050e890d660ed866a86af10dc221432586fa110a18ac373097e0bf41ea831486430dcc18a40378dea199c3598036863f12fc29886a2829b12fc0a6421183b615520a6c37307ae10cc17e8699007e0c5201bc14d006e1f6421b831e829b0c843dd814d0ec608441e8830b0c4e1f741928a250cc50c961c38409088e0eb402c809301c10c86190821107a20c2c1b982e3098a110c49184090cc50c8619083d1064a0be442d4325806e0c842ce87d1093611441ad86b70fba1ab4450821107a20c2c3ec83730886032420486630a5a178c452898d0aaa1d242658a2f0e5d0c8610883d106160c841b9844308121a64331432187a20844185832106470e14522432184220f4418580370fb210243318a25063f179c3ee430b86da105422142c38976116c47c4211806e1f642fc87d480db0bf432e4059888e01b422140378f1e1acc16187d5006e01642f987dd024f10dc51240378d661e3c01b84370cc901360fd844b09fe173201bc6b3024e013401b8763088e110c036831f12fe0382093c78f0d660f4431d40598d66106c37c40578a96177202ac3730aad013637a878f009a18143ea404d809a1cbc31387dd0b5e14c43d385dd0a1e13fc21c8662809b01343dd8127064a015402c805706420c8c0a687630c661e3c14b87490c0a0c2c3ea810504f61b72093c633009a1eec0a68763042a083410880f70f1e00143e582970e92189c3ee85af06161cbc094812715622abc1cf860507621f54179850f11750c2e11f83cf06b20d5c25b8035039a270c18546338c4e1f742d7804d0f7605343b181f30f1e18cc3e5838510c6196422d8919043a2a3437ec60707a10136026878e8df3102c33146cb886e1772274c44b07d3105c2e8400180020fa2117c58f09d104e611a813880fb053403e402f845e00ba11dc23b14b5164e2cb8a9481cf13bc0734225865a08920fdc3d703f509be2c9826e838b165c0e24491845e2422225c3d709210cc626383308877105c58043d988760f62214c43b08510dee21d837a8193112c0644445888a0322224c4490191111e22380c88887110c064444d889a0322219c4330191103620680c88817102c06444098812032221fc43f01910f461e880c887ab0f540644441888203221bcc37901910dd61ba80c886e70dcc064443d887a032221ac435019110de21b80c886db0db40644415882a032220ec41d0191106e20d80c886d30da406444198832032206fc0df0191107e20f80c8882f) (q (ReplayFast.packedGroup 6 0x1d14248c5fd0ead04ee09d84170c0e1d1209dc13b148619e223ac42516b91156048832a8877103c492440389a20d221fdc3d108990f6623284e30b090df61be83ee874316242c382970ea10d5e2f98770860f0be4127c3d1070a1ada105c4c9074103162f9860710ee058406283e907d5031606287f90be6201c43b81610c0e08cc1058073049e0c1c14d841f05261d543c1810d038a196c41683eb0ff229bc11183b311be139c16788bf08de22b43eb89530a6e0b9423a4307860e082a127c20b049e0c1e38e80810dfd093e13080c50ff221dc14d82930eaa1e0c08681e906ad082e06287f910ee181c119858d0072082c1ec83fb10321afc2d18953060e181c2f98807086e093a1fdc917012e1e0c1488754849f181c43b820b049e17cc403816100b20fde4c085e087b3181c43b824f0be6201c0b083bb086e111c22183d90fae0fec3f38a5f14de0bfc28f80c7052202b21ecc34706d2088c1ec87c4849f106c20587d6841717cc43b81610c0e0cdc1278a010415093e2f9880710ee058430381ff049e20a4319424f818a1fe43aa810d04c221dc149878303d2093c1abc0c50c0e08cc1dd861312a60c1e1eb83ea849f181c43b841f0be6201c0b0843700b2177429c805e818b17cc43b81610c0e03144ff820b8b9a105c1f5416f8b1a00e401184970cbd031643b85f3100e05842fe8607046607fc21a840b1172174445d875504c2093c3c1829d03d2031402e805901be0fdc1dd844906ea1f142ee875b08b6082c39d8357029e25b40b7420b820612dc30940c587d6102c21a8307018a030448a844905c6082a127c8770be60584303840b0ba2201c21a83fb0fce0bfc12785e087f7001437f43f78be6201c303843510ee17cc0b085e1100d0fae37f80050fcd0f661e187e687230f5c1b9844c86d70dcc2a7435f825617aa1abc4bd09721cea190c28d0ee50bc61b682f086070c0c17b8770860705844f3829915a20c0a176c3bf046e0bb2181c41313ed0bde08f879e855702041428039080a0f1c098c6570d71047e08f894e81bb1324458407b8e06090c3cf80050fd601ec06e87fd0342025453d834481bb2b94404879f0e0600143f580dd0e420364121807b04c207cc11f8605100e04c44bb861100e602541a281470556072441942ab8f3e1c0c00287eb08d2181c5728809082e181440381610b9a143c27f835d070e25dc3088095068a051c121816909960f44434427d825220fa03dc89b12ee0fec34b400f878612ac168859508d61bac2378a290ae21154007807b072a000c1fb8403055504de26083ea8113165441388a1072a0e5c1c0838301120e4407f83488027209c4508a348023004c0088200823f08cc30385fd1012058408f873f04fa04dc3fe8a4b0a12131c2e783f10836105c57f840b04c21fac045835d08ba008a09bc27d023e1cfc2fe88090c0e08cc09b816103fe105c2e885cd04c2139c287851109fe1d641ae810d070e0adc24b849b09561f241b983d7089a29bc52180c703b60a742aa853300be1d2c538427d823e1cfc2fe880902c2181c1dd82f70ffa09f4086875903be144402a87c907861fac20b8b5485ef17f440486071496105c09b427d8b420eec2fe88090c0e08cc09b8161082e17342e884e70a1e13fc130835d070e29bc126807311d1047e2fe88090a8a047c381402f894a12b401787fc8447105c2e6402f82c2292c25c82bb082e102c389835d06e619b2005c00b0ea6181c13e86590a62088a005c23b0ece08cc3bd826303d200e43a986070bfa17cc3f487eb005e002c3a683570a4a14b41ec8a4b0fc6126c22881c5021a1954309835f0d560eec167848505ee0c0c3de84cb06410d5e2f985fd0fd2181c3f582238b5e1b2a005c02f0be61fac2fe87e90b5e181c3a981df0a22002c2a985df06f22602005c7eb0b5e14d429683d906ae2c2c31984370892088c11480650dee0dc4438800a86af0de402f402f8be61fac2fe87e90c0e1d4c279877b0ea6181c2f985fd0fd21ccc01780b3094a1fac2d7823b0ece08cc13181e900721f8c08484910a7e1144309835f0caa139c355836b0e9a0d5c3de84cd060628e43c0435787760dcc21d83d906ad10ee2968ae886d708ec3b3877b04c607a429f84e7031a0a741b585d4805f08ec3b3871508762bb4525874d0fc600bc37b45cb81be017a11dc23b0ef114be157863288f3104c4f3434388f20d0c2a7423b8e5608ec29387eb0f2617f43f484f380de0dae20584370c710d4e21a847284771acc37b823b0e561de41a987e90e660dac29387ea87d71184295814f091d0dae26085af0d0211cc21a85db03b614ba11dc7930fc61fa41a987790a8a0fac3a686070a4e1fac0b0868108e613cc152843505320a3432e87150ef60dac06c823b0f790d4e3c986070f260d4c3de87790be6172c3f54639883618e22e5c37307aa10dc2218a250bfa1fa41ecc40b08361f321a9c59d0fc616241f5874d06a608b412187930e661bdc01a83a510262c821a9c7930bfa1e4c0f9830105f21de43f485270fd605841a98299051a172c2e683d90dea28943e6860708351bd6303843687b3102c1ec89868b9719742e5843906310d4e3bc82170b9e197427f83528153106c2e640a7814e02a41a4436b8a6212fc1b587810b7216dc3e646dd8a6614c415a41218242090c0a784c103be) (ReplayFast.packedGroup 6 0x22ec1c2858509ae03ac1c281a10bb22d6a13fc27f100e16862f9879a8b271f9c002879a84ff152c3cd86ff000a09fc3f3455d8f360314121876c8a971db4062879a8a8f10642a3421f955a087a1ffc3ff004105f60be80208347068c010425380421064129450d8a12088a285c23b0ecd1416282802089d31ae42d1823b148112be0028ad50732020c3228708809b105c1c2804c89330f1c1e783bb0f3e1e341e2879286330a5c01042bf8dda181c013429d88660c620b2c4b102c9009e01384af0dfd04ee02c81c700bd047e1358498804f009c38180618be61bb202bc8270d7e14a2013c0611176143c27f891f086a015c221802707aa1bca02bc50f09fe247c21a85af00ad0406077816680df0194064402789c61c043768607004e1ba42d7806f09fe143c48f8435081611e419a80ad871202b415f406f91760186205841b024e247a013c4e30e021bb430385af09d208cc01386fb00de142408f83f1082e173c37186f704c22a6c021c3c30cae14a2013c6ed0c0e0c0427482f9004e0b44285402788d2163427187010dda08cc30385af060213a417c84a30a8a1b64377850d0042144411186f7078617d429489a30222040408486bf0d8e209c45086410aba0a7458580430c1a01843448625004e0c3409d83668a1b08cc18082f9021a17d4285c24f0ded13a627484f389c61c021a1c50b068513a637685af0c0e0e7a271c5fd0dd912d61e186f6895f1814376449189fe143c2b7447788b601b223ac38700d9119e25a802082db0e140b644638a1a008210cc21701460862227c23f0dd110c633f866715de185208ec11d00410b260048007059110be00286fa8807210c01043ff803a2232092c12500410ee61b98442809b0dcc338804c83f7105c53988f508960e141dc843303c226b40fd887b08e90f1620b8a73086e216c1d7c30f08850e862fe876e873b26640104041829e0102162c4af078a0b4441388a114420b12101c035095e0f141688a31061a19d441388a11442080a162c203072901e603c840105890d860ec86cc86b71fdc0104359894a23cc30943138c5a0082179c9b3085d0bc6331822281ff0a341f4408989ee13ac413858909560b4450a808881730b441e183970d2a1a4431e882d152e127408780ff09ee065405380b8849b007420f879082930dcc17841198bfe0dea058c02100a61e4c08c878d0292112c1eb8425044602c43cb82f507fd02c60a4844b0446139c1eb82990eba0a4c3b98425049a29bc1d98939059e02c417986a8849b0a643ae810d0292112c11184e705261dcc0f4858d04c210940598073018e20ac1c8861f0cb61e6c41684a7070a09320a4c2990eba098421286030be21e6c3cf8a4b11761e5c273810d06260e74376861f079a0adc256849b02921ca2189c5f10f3e109430188bb12720a643ae879b14961e5c086858d00720d6c48a8a6f059e0c4c1dd86ed0c3e15fc11783590e510d6e149877305321d7421286c905e721740f482610b1a262c39486ed0c3e071422c879701ee082a08cc0530f1a1e4c58185f109d102c625380b081bb046406e405380a61e4a033c5b100cd014e179822d084a0c041ad875d01260a642e3866f00a61bc21adc61f05e71bb4010835b05e60a643ae803905261dcc0f48261084a0f3c2c685ad0f2e199c3cd84b10b461b2442e820500e60f4447342f385321d741498773084a1bb42d687970cce2c3a058c10d08dd014e012805310c20d2c23b82f280a70094212857b0b6a16cc058805286b721d421283010afa15ec2da801d0ee61e5c255835b0eba024c10a85d486b71e5c010826b038a196c4168797004204342ea84e704990d462c483a50d7e209c1e7808709b50cf6080840285cb0b9404a83ae85ff0e141e883ac85eb0f5c218429d88d612742278350845f126c5408144842b0ec43c587df0439080e2b88383033b119c117418f87aa11320afc4b70482057a09fc01d05e904ee1a0833d0619047e20f88ba81df04fc4dc814e81d7147c1a5803f87a229ca010c35b0e9a03ac010874501de1d5c2da85f30c0e047c3028223055e00fa077c5fd0e89004610185930c1607ac0f68011143d03ae075835b0e9903ae01081ff0e8a138c2f98607023e18140b083e90446105c3aa829d007610d42ee82ff0a960304224403f8bc210d401d40218e8a12443a280210b5e00fa010c35b0e9a0e141ad874d0e8a008401f80eb05f2181c1e886b681d71bf409d402186b61d3427180210b3616743ac85af070a0f4c09d403f8be61d62010c74506b61d343a084e300420e141e986050be61d640b0803f042613cc1d6403f96a6174c2e740218e9a067439186e7047e07cc5b3870701b2008410b821b144601cc04a834501d607cc1c283d301de16142d885b30b9200fc53940ef88be118c1d084a5031d03ae1dd83cd082e112c1c2858505b602b421982fe80431b9c3a681f300420eec1e6841708960e144e58b5c80431d340ce872303e61b9c5b3870701b2285c3a884ad0b1208fc2d186c90d7e1884450802115fa0862010c02101de03ac50b875101ee0854302875506c2051416784f30b410d8625f83608b430f4c1d94021910a19e404a8021122a14fe302803b0b9a13ce3038416833b05640ce86830c2106760f982430dce02541a281470be618143ac819d0ea9037622f80dc89c7))) (q (ReplayFast.packedGroup 6 0x1ec2cd85c10a8a13442d885cf064219142d48027078e0154044833305c21ae400086bd0d7e209c1a0405583b60152046c35509fe16c401b832f05e2173c02e802f01fe126c130832701fa0a44046432780ba00bc07f849b064d0d5601b837300ba00bc2b786290a1e17540dd8261092e132c0f0808d05220c9e29381f1805e03fc2f981f10eb9023602e802f01fe1144243800b0be61dcc3ae872903d208dc0f8810907020d6404686550cb620b41aa41e18896088a01bc05d005e0d742b786290a1e175401b8527044615ec19380c787a20bfc0a180c703c10c9e02e802f06ba15bc28780370a4e0db40dd84cd0c52175414c83d1071900de02e802f06ba15bc287836d0376133427085f301fe1e34193875d0a1e18a42ea829906da0e3401b83b5089100de02e86290baa0a6401b438d86da143c02e8629028600de0ed803701c10d7602e802f09c20cbc26884ff0b620bc407f85270be61e34193875d00f617342e783f10c8a0d7405c432780ba0f0c16881f10702033c04583270baa0fc41cb88270d7e1972193c291064e1dca1c0c41f0c150d76041802683e300bc2cd810d004e187c19c40ff8be61e5a042c84505e5000635c86bf1142209c228855b010a00040f880fe86ab12541c6847086930dcc25f866c868b114c275846c8683020c1ee4339878e1ae404385ec864f0fac01343038afa1732098c08304720a0409842f78e52001439940f1893602b62ce85891505017621b85af00ba0de41fb405d8b5e18cc093898100ba03c415e84490b960abc09382bd0a8a22ec056893881e303c4002802681e316bc23982af01e2002a15ec40b0836271214fc6710f19002e0058792817309843c486db064202e43cb41d18eba133c3ce41cd839a07443cd40938126033a044c0890e51093e127802e81130224399860716320af414f80890e66181c58c85f301e200ba15ec6050cc50a7e2f9802f02c2088c23984ff053d0aa62f9802e81131ca400286e4801f022400742a786e619aa14fc50f0cdd096e086825a84a7206c3cc424d8b2e00e411b83f883df26fc20d840b14160ae42e741b983ba2a640ccc419033e0a3c1298b5d0596024402785590766172c01281b8816309d414080b1019d05ee20c80ce82a305440bd89a4832f0934067402f8e0600bc4b0415789960a7a074c415007d033e38688e301d21c340678715122217f438f80f1849e0f441e282f8815f12a4078825f070a176405781570a6a1792074c70d0c0a1c7406787150bfa1c7c30385f302c2088c390850f09fe03a42394141812a0d1455940ff89ee0d2207ec1df00a903ee07d81eb0c2503a621a869c8003114435f88a10216209c35e86ab0d8a15dc4f889fb03de050407e838112660d04074800109f60c9c35740cf8c961c3203dc5110632173c2d8816108ce17c4314402f805e1e7a023c11d0a0900be4a5802f06061c8406c879e805f25f419c86b30d2e1c8417b8771019e01ec39f82410f6e1b840b080ff005e143411183e90f0e1ff4273850f09fe09843cf810506ba0f6c1c380470d520d52023c1cd0cd2194415e89bd0332065c15482a70396011c0bc833a8d670bdc3b880cf15ca2024358c16106320fa234bc2f70ee2033c20c809305fd09b61b6826c8d2718bc31a425b89ea096a341c1d90a02060c0d34681800a0afa33cc1d90aad19d638080050fd119c637980050f7919be21a87308cc703ac39d40cb8ba2032c033840b1389197601c85890dda187c1d246598936129c090821e8c970014371428983ea0a2410b436186c21f8a042c2d7010a24ca217c50714b10f2e37883b107530eac1d4821c841f04b410786d0875304b416541b9837e06e40d14361885e1e5a1a5c34b069e0ea2010c361004106360c683ca816306340584053831a014a126c24d004118e657480208c6f18dc010462d92020082090c1210041146e28d80208c571b4c01041d783ae0082313c18d0c4d189635880208c2b1b5401045598ab20082306c18d0c55108e21180208273063409c437186e2008213fc27f0041056e0ad802087570eac0104333831a0cca133c26700410cc619880208c172bb40104187831a061a2ffcaa1004117ae43f80208ba7063446a45c994360082141c18d0505171e3618020833f067c01045a1959200822c9c693004106060c080208abb295c010412f825e00820e8c18d03a107060c681c083b30764010453d90be0082290c18d0c950bee17d802080930124010417b82f600820cdc19b0041060e0c180208a0f141c010451f831a148228cc18d0a3d013e027802082ff05fc010429b8536008209ac18d026907960c681e4830b06340c24189831a06220d5c1ab0041069e0d3802080a3014401045178a3200820d6c1ad00410a860c682a08a03140401045138a260082288c511004113c628b802085230a44010428985120082091c123004104b6096802083bf077c010428f851e008214ac29500410a8e0c682a2843f164c37f41cf8b6a095a018c031039d03ae37f80eb100a17f43cd40eb8aba1e6c07580c5000a1db43f3828d043d135e0e3853c87d700e411c89b3052f206c35c40eb8f36181c3cd80eb018a1db437f80050fce090c10fc89b16b6087a075c79b07d61e6c062876d01d60a5c43b427f88ca13c2075c27f05421e6c062876d0b4207cc20b88070b5e) (q (ReplayFast.packedGroup 6 0xbc06c80810c0a031404b858d000a0c7411880070072181c17387c702e61cf4263818310321afc26f845b073e01ac1128af8830717f409380cf0be607fc151802f13660abc3c241278c0a0bc40624123886a00ba05dc097000a0c741e783cd00020b9c05d4097800a0c742fe8605018a181c00c809707760f3c3e381270551025e0d58605018a181c00c8183019e001418e84190bfa16341188039012e206435f83a5049a168c2f987c70e7a125c0178373072223f42e54097824606ac30280c50c0e00642fe858d046200e40e28785012e0e9412685a30be61f1c39e8497093600bc472831a812f001c0918231035610442b9809700e6181406286070032060c0678005063a106408685fd0b1a00e435f88a107a20ecc1678471045e12ac0a687c6824706ac30385fd0552048c0c180cf000a0c7420c82630f0a0a3c0cf86bb0ab2172c158819884c717f415481230306033c002831d000e07a443b82630f8e0e4c084873d060e01ac2d0851a84c710641eb837307720e4421a85cb03b216842154123800a0c742d78122835717f430286070ff600643fc41838356060c30282f10ff1060e0c181ab81021634002831d046200e42fe86050c0e17cc062802f003206ac04b88190d7e0e943e383d7024d06ae3038605018a00642f9802f0bfa0364040858d000a0c7411880390356098c39e81df03620e942d187c709360a9a131c58d000e04244cf824c83570eec1e78001024f17f443b8437024e0ee4185840912d1060e2fe87fa824714fc20785cd0a2202ee30280c4816b0a445554021864a00ba003c00704ee033c181842504ea098c130897a800f098413b80cf03ba09e413a819f0cea02d435d804f04d20e1401083b1004a0bac003868315c5008613a81dd04f219d41c5827712e6060c067841904c2067c05a86bb009e09a40ff80bb0246180c01088048177013c0d585010c1102d604886ba808b02d405d8045014d0abe157860c865f020c06d80ba844b0cbc1124335863a17ec34086748093075c0248123035908ce119844e866710e4017432d851e033a18dc31b06e6176c239428b8516033a18fc31f005d0c9e2dd852e864b0abc29e431d8bfa1fa4181c2f106050c56157802e8607181410f42f18c0e0062173c2f507ae0b8c1b984c5070a289c49180ff05910b7e1cf802e833310640cf828f033216ec1b18559087e1782029c081010e014c067424581021502057c5bb055e091405741198232153a160c58307510a761d68a4f0751034606880ce838714cc0e18492852f134c566880484271e6c0ac801906e6074410982fd07aa0c5418e82df05ce2b844e284330889084e34c879a83e3104c06741bb870e16cc0364143896e2c3400c87c6800300040a187c682ab10dc1c74001800221341c283cd0776105c1918a43003a17641de4001879a0cb43c681430f8e000430287c4828717f43c640ff882a2192063c155091d0306221836905821f32056c073010205ec17f400b800a18ec22a800a811b19d43ce4071886e00ba035c5b906a501762ab8553099a14ca026c4330d09012e04180810ecd00de14b813c8033009c000840b086616cc1c483ef006e0174017859b0cce013430580ab00960f441ea801901fe002c13085d30baa1d743c684e70c3e0d42025c001081610cc2d9838907de111c06085d080330f5401780ff0096187c29385f300321e32026c001081610cc2d9803700ba199c2e685d109ce1444130806b07aa0132035c44700b20382026c02f077603fc025810d0b7e18fa025c3570eb900de000840b0b6611e419a829c801f0dcc2aa4001809600dc03588a50922003c20b83030baa000403881db009a0912038c22b02aa017a026c06b05320382025c491001e105c2ea82230af60bc406380010922003c178836d0aae105c2a9848b0baa088c2da83030dba08ac10982fe806f1244007841705e20db41fd400f80ba00bc01b80ff001e15bc314804b047617cc01385d50532033c03d836d006e00041e3808300e21e3425582d1009a0ccc170862280e30db400084bf0a9e155c29983d506da0c940a1404b80ba00bc293804b078e009a025c05d005e17cc007856f06da00040258729009b13040ed8556809700dc02e802f0be61d7400786290baa098407f84ad11e6093408481f10bda184c1c082910095003e2d885cd083e033c02e802f006e00041a485270be61e341e185b101fe166c2e7804d09821ca4007875d11e6022c038400f883e033c1f8805d005e00041a4878d078612ac36d87890b12166c03d800f0d7e0b842d1400f8786209c450800e809b00dc02e802f00020d2429385f301fe1e34255852b034a154430d81b7033607940f8828d0e86061201bc0010cce142422d84b90836105c314834914d9000602e802f000200dc2f98509003a173c13086670c52117420f80cf082e0fc43c9875d0116009c30f83c702dd00de0008509003a173c02e802f0cce18a422e8417083e0fc42cd875f047602242c584a5004e0b841e386b90d7e07cc413858506fe12ba000c03700020f5c0264001811a01ec01b837300ba00bc2cd85c10a8a03fc11d85f30f121b6c49c83270c5206ec2ea85cd09960c8432285a501120ccc013849b0b120f1c12086b9015a1af435f84eb104e0d04000432780ba00bc11d85f30db61e2407f849b0b12) (ReplayFast.packedGroup 6 0x4a428f811989b21354056838e820f0aac154881081f708cc0e840ad8be6115a03bc57905560aa4164848c80b70c3c188843a8053006400e84310a1212e415d852b023100963cd80190f39005e2fc85e70f360abc25f836a800700e411b86ed004a01dc0018797095a042400b8029006e02ba014c78d03c21e740aa805a80231b2435f885d1142004200bc0030f2e042425686ed046e1e2436d865d079e0e4c01a86c90d7e03ec2b981ed0c9e22840b1815f05a606bc014400380ee00940ac86ed046e163401c801700060b0c3c68035132a1b2442e8621020e04f43b989b3015a065c3ce40ad846e1bb40ac802500ee005c00182c30f1a00d401c858d132a1b2442e8621020e04f43b980ad107504f622d862d013e01cc040817b15ce1b5c0cc400382b2005c234802503fe1bb411b858d00721e2436d80af010e04f407d85a30d921afc42e8621104e278c001413d892e0a8203bc02503fe139c0a6879700ee125c25b84b30f1a1e6c173821280ef0564273814d0f2e005c37682370b1a00e42d186c90c4201dc3c68035027a02bc043809e827b00e411b858d02b2139c0a68797002e168c364885d020e118c27880a50f35041e01286ed046e040c056820080ef00e411b858d02b2139c0a68797002e168c35f88270d92217407d80250dda1e2436d8301000602bc1eb82f50ca6108c051819f02f626aa001c077010e04f44e081070aea000c1cd833f05b1005e37683bb00020f1c25d8017015d053601286ed046e07fc2568109056e00041e380af029a0bf43cd81fb014900964c986030049014e1e6823700721b6c256810903d6184c36486bf03d221744508773040204f4008899301ca014c2f540258f36006401281750b9a17c449c8135855e0ccc0174025804a02bc3cd8019046e0564210840f14b2282c49c80d90a5611842e781350f2e12b4084816f097e1e341e4861303ce218a0b7c61b0aa2066c0db81e4826b12e42cc8118804b1e6c00c823703fe05641df81c507e206f43cb88ed0972116c13d801d0cfe05bc15d8905004a022c14d81f10c4e04d407680d8837b07141f88019077e08dc0ac86db095a042403e8263056e09343c681e909ce195c25f8773011607c419789c501b21894346852b093e06f430d81e4838b00641df82370cce1e5c2568109056e093427386c90bda175442e808b03890ed603884428767048c1c0409181221ad212ec2a7062a0c6a0ccc6b502ff0cb40bf8199015609721a5c38506960c8a1d6c0af075326fc21785ce838b0a6c14981c50ee50dbe197836e874b040c09c864904ed0e7e176838f80e200ba1c6c08f0d690e0601784d706490dbe0f889c486d3016402f435d86b211241a489c486b3037c1a0844886af076c2cf43558a0218e21a9c2c506350d46162805e854312cc25b878d094a084a059c0b3054103860598428819f02cc07040cd819a033a14ac295019d0a6e14d80ce81bf037c067434d883e033a1a4c41d019d0d0620680ce809f013c06740918122033a047c08f019d02f605e80ce8673109406742938526033a14cc299019d014602880ce865f109c06740ab8156033a061c0c3019d02fe05f80ce864f175c2a1402f8bba00ba192c5e1005d0c6e2ef802e860f178c01742ed8a6e00ba175c539005d0ac6158802e85670acc01742e98a7600ba162c535005d0ad6296802e855f14c401742ab8b7200ba154c5b7005d0a9e2dd802e8023165c00842a380720ce2101c59504050a5e2c782c482630f1c098428f8b2a29a20fdc3d703f5089e143822684fb164424141b58b1606d213cc2370fb509de003845884eb0f0c26d40cb803a032a0dcc283037108be2c4822e84d300e41a8426382120bb2103c591040d094625b83ec848b0f3c2df4139800e04e208fc1e9023d08d61fe832e8463165459b40fb846e03ea10dc2390555086612186c081370f3c04d42058b3a137a0f5c2410afd078e0458618835308e430e41a584822caa0cfc2350489055e0f1815682a304740a8419983fa18aa0c1c4c704f905ce2c883f481cb001c072415b83be056a016c1e30059050e2c88a1c812f16c404b412788d20a5a089c4c50d0d03fe04a834c81b313fc0d240c583e61a8205dc0eb035100061e78000815f0c743c940a1845a15f410c80a3012a1ad405d80af014102ee2bc81470c8e094456540af8b5e264a050c57d045a0e141e880bb135e028404a86b501fe25bc05740bb8afa086422582e50176236c387821b0a8e102459989c50b7a0a8205dc57d043215e405186b5028e191c1ec80f512f209440c4805f007a1722050c3d1070a15f410c8579135e028c04a86b5028e191c1ec897904a2028415a805f082a10dc02c40af845a187c3ae81a1012a086453d86b4814315ec4e283e51489025e2818a7480d7006410f400d8b96033a005c327005d001e002831d000e181c20c803f000e001418e8607083217f404b82e9001a15e42be857b149a17cc017890d0b7225bc005836e801b001418e80970c0e001c20c838507a224ea003c5fd024e1ecc36f8605018a02ec002831d012e11a42c68231000e00e40ff80cf010203642f9802f00d6050c364885d0c4201dc4d985ab112e0814050878516da00340f381eb073e02bc0ac81128287001418e85a30c0e0b9c3e3814309be171c39e406b8bfa049c05d80cf0be6)))) (q (q (ReplayFast.packedGroup 6 0x1bb4015879d02c200641a6817f039a1d7401c817500e20e3c3c6832507aa04ea015c6ed029a013c4d3802b02f600c41b983d7076900c637689a7005605ec27a85c1020a077408b875c8057151427a80af078e156c157802b0f1a12fc1ea80710e8d00ae27a83c70ab612b42c48105006a0b442af846f0aca055435486a7061210043278641005600c418686730d120d9a049c17b022d013e02780bd015e04dc06180930bfa1dbc00380cc812705ec14a8093053a046416083ab10fa0f5c22080df041e08541a886388187013c05e80af026e030c571413782c20672066c0270e01030e2fe804e817b0e2c0028027026d01760478362809f053425686ed009e05841a6829b093205fc2ea83e90eba139c0578039021201462b081b4809f05343ce89a7017a1d7414a804f015e05ec049829d03ca046416083ab10fa110406f820f00b9013e0e4804f01ee030c3c6837300a2037c02f82c50c720d54289856f05560e3a028c2950892048c43e81d9071a042c0c089b50012014406640c38186037c02f82c503cd030e168804f01ee12b40e486ed078e0a543c486db0b1221f4039838d03ee054c2ce8205047a030c35f4153855e054c038838f04fe1124155836d0011013e37683c7009e1e341b9818f01be076402f82c50c72155427380f1097d063e027878d06e607240c7404f895a072437683c705a217d431182af00e6013c06f805f03cf01c4068c2b3060d013e14a80d1009e0eac35a41c986820d242b781a585520ad41c740bd8f3a269c376814d095a04240d180af02f607943c6865d0d922174327826f034a1dcc0e4832d03ce037c18a80bd00bd079e1e8844d017f0de405f805e83cb05ec1c8837307ae037c221805f02460b141aa86390a2627120eec6ed0f1a000412280f103ba0abc12e41a38072021c1e380370d7206d435f85610b861dda02ec21500b9067614d83e882ff0a642e8417d856a18e2085c2a702fd030e45088270b1e15c41c1810b033902fe15382b106a502f6153859302fa05bc12a80c3017e02f43788885034505fe0fe817e806f00e401b41e385fa093a0d5c64d0d2505360d587968233024c0a6817b07960f5c08c41e187a201c41858322838b0acc115405d80be076402e416f854e0ac40b741c1854a0c6a0dfc3a305de262418b415d870a0f4c17282db02b906f6157802e836f010c28e41af80e20c920ccc1f30331067e0fb81f50afa06140e081bf0635066e302854a8333066430282f10a95066600383a082eb00d41208523102625720b8c2af063505be0be825682c70ce414985d082bf090c44d814110960d8a0a6c093052a05ec14e4119958a034208bc09305fd041e08b8b3e81f70e9c55c40438032010c2fb80e38bce010a001c0030e510186002831c808700640218409026e038c0218409003201840e8404381c601842a684d50a92010c1b9834f003225a44ad876507ae1f3431d832881c70d3c1c782ab055215ba025c2b30635010e1a780fb09fa15bc02183e107ca00ba021c0fb08c6038c00c854500c20abc17c8043009613f41a78107049e1f32083c409015d010e3e381270ede0d04140804280970abc03080fb02e213f423180e3069e139c025816f0ec9012e29486bf07860e2c1a081e3040e012c37440fb81c60d3c27383f1003204640a680fb0f821f8c1e1810709aa018415788110ed614a41a081e30d7d041e1a780fb020e0e3a07dc34f02be125c27084ab0cf60abc03b80fb0e59057e1a7815f02c60e3c08c815f0f7a00641f884e701c6053403081718ec205be2fe832882c70aac154867682bf00641f884e701c604640a6858702be000425a415f81c6139c1f881550b461afc0af82d1015d057e36788a109ce0fc4009846b08de142c2b5810d0b8a18dc142834082ab15942b380390a160b44147414d8b0e1f1c3fd87e909560f0c16880130d7e168c2b28567051d0466204834f02321404164824e823300641a7814d0a3d03ce17c824e80870fc420483410fd2022c021406182321354071834f07e200642b783e507ce0f8c204834104760184157808d0bfa1bb4041815504c20a1c13984630ee607d4079415584761bb41e3808d0b3a139c0aa86bf0d7212943324155904e1b3c13e41198032057c04680e302be08ec1a784d50ade0d040aa8119078e138a08cc01900c2138c157859d058a135400c84e7000a020c10386bf0d7214a4252878d0e5204640b8406180c2001422b415f89aa0d3c204856e82ab118c00c858709aa038c1a784e707e215bc1f083e508120d0411d8361026e1bb43ce85e7055e0c942ce849b062a1ae43b986bf04e6169c55d41378bfa19d208cc1290a3e2cca07dc4c1005e10f410840e385c208b41a780190232038c09b815f03be1534031851e81c7055400c816302320b84116834f02ea118c27e856f07ca0f9c204834101f607cc10b80b301c605ba0b4cb410f19038e27e8463098e153407181690382052c12f8327062905d6170859d02aa00640b18119045a0d3c2738175093606642b7851f07ca10240ef80af02de14942a4816901de1ab4450849d16820a7a0ccc01902c6136426a816e82eb1bec11f879682df179c0174155803205540b1cb2f0f39057e260814f02d104f62f3870082330d3c00c813d081204642b7414d89b213541c7413d85c20d3c00c80fb1666) (q (ReplayFast.packedGroup 6 0x181c08283cd095a16240b086db0f121e6c02780af00a61d7403c80db010a098419080ab0b9a0fc452c84d1013616742ad822f07e613dc35e86c9008a03e431e807f00ea029c39380b7032205d2055c79b079a058427389390ab604d2042c5cf14d624e2029c105079a12b4058805309ce0ada027c79b0f121b6c08283cd095a16240b0804f0eba01e404189d707fa188c3c682d5017a09841908085068a01141578699015600bc199856e808b036c2ce83f30d7a1b2407c863d008902f63cd81610b9e174427389390ab60f840de404f810e013a05dc03d05c201bc000814d0172181c25681610f3601ec288875d00a604241518261075902e6301800081570abc25f8a6280cb0c54032403b8536173c2e881f10075026e0b080d908c2067c43140858b12228435f85a30ad2167404282af0381021613885890d3e1a9c4508661107a1afc2d185630ace091c1248395046205dc0bc82d7014d01e632281610f3605fc1ef85ce80df01bc00d879c80df00043008993000101960558258807b1bb400dc6070001003e0a684a701750006000800f0036006430280ea8037006c007800102b200f4003819900ca1dbc59880ff070a057c049806f01660a9c18a85850c8e0b32037c19901122ccc308807107a2017c0a0837100d201ba032c5fd001d00f6494800e806b0abc2608554803700d40074017801a1122009c32d02de017a007c01b001e0e2c00981610032105c111818d00e20f441c780790695004e007801300021e7402c8050801f004c376801b00020534057800f0f3a058400c80eb094e01c41c78325038e0c543b9805f07d61d7412180170b9a13543ad8519029e0d1c2248a0f00ca22940b340178002053400d8013015e003c3ce801901d6129c376816100e20c9418a877307d61d7412181f3071e071c02f852501060f1c2c483f1057a102c26882ed09ba2dec2ce80b900da1e341bf8a0f07aa00f41ba839901921a2c45286ab0201003e37683c704b61d742fc879b03b6003c00b878d141e2ce2009c01302f61bb400d8001029a02140b0801902c605fc07587730eba187c2d6811f03c61e32042c79d002605ec000807107a20da41598307058a01462fc80ea80271bb400d8001029a02bc1e3801302c200641a680eb02fe13bc253875d0072043430f805080271bb400080a50f36004c11682390eba07cc03881a50112003401fc05f06f20d72009c0a50f361e74376801b0002053403880130f1a132c1b983d5007e110a009c07109ea02bc1e386db0956004c0d4859d02aa1d740a780c5055e0fc41bb83b705660da203cc4d5018100fe00d8341069206dc4e282b50a9d004e29186bf1142209c16884ab078e162427a81430abe09d4009846b021e01e200bc405050e089c2b680168037006c3ce80c30eba187c00d879d01861d7401c814d0002006407584a70b1200fc09b80bd0dda1264042403f80361e74061875d00720534000801901d6129c05786ed078e13a435e86c90d56217401f800b05e500fe061875d010e0f1c01c801901d6129c0b0829b069a175427382b90a0e09a456b812307021e3407b802f09860ba429281d700be03bc0b5401b8036026c01f400f892e126c25582af001e1e32044c14b038900fe00d817b0bf21e6c0f281e0803700040a6803f011208b408d8b330bf21e6c44781690242114432c80af0dda0f1c0418b33080a162416883970d2206941448611105a27e423580150036139c592860f034d0226067875d015e00fc000814d0bf21e6c044878d06e603f407185010a2627140918684811310142c482d107861bb404189cf0111033e057803f080a00040a68285011617e43cd888f019e1e341b984cb0aaa0abc24d821b0dd9033e01c858909560f0c32f40cd855e185201fc001029a17e401f8295062502261028120807f223c3cd80af0eba1bb40d4878d09960dcc07e85550a02144c16289c502460d6402f400585ee1b92000c089000a000401f80cd019e037c30280d102c2006420b8223031a0e141e8834b02ba01b206fc0cf000200fc00280cd0d621814068c0591009033e2fe8000819b17f406680070ede006438c40bd854e0a441f4403f800200d605e80ae80030b840004027858a034200bc4f505a21a3c2b5828e800305340028001002e1e740b08027015e088c20b8071049e0f4401f83af0695009e00c879b018613bc0e6810502c2009c1e381150ab61e34038838f07aa0bb415e803481870c640f74017829a00143768017015e026e4d3805980e20f4418581a50ade102401ac44700b2033a00bc405010617e43cd80710f121b6c01a878d06e60f542218043002d00d61e38035052e2d1200bc4ad078e17e43cd87890db6026c3c683730192034c0d886b90b3a005a04dc203052e0d9431780c901a6026a000c5890eba23cc08480010f3a05840138081009e02bc11183e909ce098413b82dd0005013e1e38109095a093436485ed10ba139c13c40018eba042447984ad0b120a142fc80030f361144376808103460804057865b103220b435f89d9145e11c412684e7059e0eec000837300e200fc185840902fa2712018c2eb009500ae1a6817e800b0b8400287290dca001c17b80930e49001601585fd019a001c00280af02f600c400c81170edd00c601585fd019a0014057817b022e066a015c14d009e) (ReplayFast.packedGroup 6 0xa0405380028023187c01c8063057e001c057801d01520a7c014821f02ca1b2432780ab004204e4394814f0236046402080110c0606bc033822100a60b22055c60302a502a60318117021e02ac01080a9015a1dcc1358003029e046409080110162062409982cb01c603d2056c10f022e07e418a8293039e1a8c0c3810c8043018c2e085f1004102ae00e81410536173a025c10f0282045402581108127053c086809280c7001c04680ad0156018c2fc821e8163048455140ab800e0cd44c940a9822e0ba406340a7829e043203bc143010900ae00e802a80df0d341498aaa80cf007405380a880bb01741c6404786820d2407d804680c7042c16f8117055e04b403b4053871204ca028c007022e0c7c10f404980ce0dba022c89101ee0b3c040400f819e007c0d64009803a0112003c009057e003c003801d029a0e2c001826101620ea2007c06f00120afc007801d022e012411181f30376011605380c1159d003e00482bf022e0114004812f019a00a4007400989e60024037800700a61e74141800300c60abc02840538012001c055899300a502ae0378117029e046c0a6812500220aac055406f80de00740a682bf071602e407280070162000a072c06f057e045c2f880d1008b029c060856f070e06ec022813281a3007411140cd803a0e140aa40b9803a05042f8822280df01bc09e4095800e1e72037c009000e115a029c00307a206e2025c11d1109012600e822301a20124022c1990eb9004e03780ea8013014c004879d0bee07cc0258ae28013179c009811703e617ec00482a910c50026022800901ca03a2049c2430081011608b82ab08e9004e2f3801b03e6045c02285fb0092004c05c82cb02aa033415484150add006e04a801a8027024c0f9821d002602ca066c15507620aa4072404583e6012c08b813f008a012405582a9070a0332055c0e50ade02ac0424001837e0002014c0290001055623b800082a7065c0004113822600020a8c2e70001049e0938000812f025c000414d82da0002065c0cb0001052e1368000828b05440004125824a00020a1c55d000105062788000827f2864000413b87fe000209bc5ff0001047608e80008083010400041358bb2000206ec0dd000104ce09f8000825f0b0c000406780ce000200ec01d000104b61a1800080c7018c000412b85ea0002094c1830001048e10580008047008c000412186be000208fc2ad0001046e25e800082331ce4000411788b6000208ac69b0001044633e8000821f12ec000410d8c860002085c4b90001011e023800082131cdc00041058f6a0002080c1a1000103fe0ad800081f3099c00040f1906e0002077c3310001039e4b8800081cb18c400040e38d4a000206fc12f0001036e4e6800081b3199c00040d1938e0002067c39d000103363d48000818b0bec00040c389fa0002060c503000102f623e8000817704ac00040b98266000205bc4c5000102ae28b8000814f145400040a385de000204dc47b0001021623f800081031204000407f88be000203ec45d000101d6201800080e7118c000406f898e0002036c509000101a6094800080cb0b8c000405b89920002029c76f0bfa1d72027c20d0b09012e000845b09720abc112807710c50126155812308120e1c1be40458c022c3a009c00108b607d415388628003004c000403d825a023c10e40358bce0092000c0010bce00042f980218bde009200dc1410d69004e2f8800080231184176848e801f180c3b640018002180c000801b00221e340a6800f002600f4022875d004203ac15784c103b600d44a0837b00d20862010c03d01d6006c0a680010026003c008878d095617ec3ce804b09ce16243768049015e01143ae81610b9a296415a8021070a161423280ff080d012e00d814d0026003c008878d000212ac1e485fb0f3a00f42c486ed009202bc06d80450eba03ac0b0859d0dda012c35488a10c421afc291822d03b6013c5078610809f07cc03980a31232051c554816680970e140b08085051a11442558589115a11ac07b82cf03e601b4308891908ca296413285cd14e6185c49c404988a2259c16886950d2218f44168a9708d606540c98234808b1bb430f808104a61972010c581033e1392008c0010c06006c01e800101d6004415785fb0f3a05840b881570566017a008c03d01d6006c0a68013001e1b6c18086ed00020f34008875d004200f400d8a0f1681008636d83cd0022090c3ae40118b3a126c2c4810d04720a042d180370021003e037801b001e1d7414c803d04862c8c2f4889b0859003e000801b0dda0f340378013007a053401c810d047200843cd800f09de039c2b081b5016100863768239021a0f340b08545004202bc19c81630b9a1dcc27389390b5a03c43c684c1055e05c40ab835700be016c0e140218dda08e408683cd0db6058403e878d00420abc0ab804b00bd008611c849b01e2139c15140138002181c037803d000205342c480b901d601ec288875d019a00e424d86ed0c3e0f341f986c90c4218d4376849b0072162430f83f30d7e228441383cd0f121b6c0b0829b00260ea42ea8773015e0fc4072836f03d206d402489ed0e22272419e40138536058408581f900ca008400982b9008a15ba024c2d702220512022c049065500f601e801b0e5100f60378001029a00f417080bb0c06))) (q (ReplayFast.packedGroup 5 0x1bb401a801101060ff42fd879d00da005c39484a504a204c444f878d0eba0b3c05b80db0101005e001879b006a1bb40078001015e00442fd879d01b201b400e80830b3a004c00b80690102047c16780e1113e0f84251802f0f1a0b14016805e802f000405780350dda003c00883fd01060f1c3ae828103550046001879b002e1ca44c984a500da00443ae81030545005e009801700f2264a00bc3c70f361d742fd8045010e036400e806d0b9e0fc41b7826100fa008a000c0030f3600d40288035001e264c3cd801d00da03643dc8a5900020ad401880e704ba025c0768184801f000c3cd859d0dda003c00b8729094a007c05783c701061ae436486bf0c42209c0108025080a086c1cb875d059e037c05b8adf053d008600186bf104e162c039859d0bf609441e0879d0f1a15d403d813b016e1d741308028803f00d400f879d0bf6016200fc073003a03643dc8a59000201f403b40178006003c3cd80730dda03bc01e82cf015e0f1c0418017004a03f4202829f00ae0e5a00bc08300e617ec448879d0d2a01ec1ad885d0eba26cc3b9400f8f3601cc01a803b0f3a17ec0078729003e00e409f8295009221f401080b703e601740478085008e05140a48071002d00e6001859d094a1bb405786b90d92188442e879d006a1d740e8808700a620ec14f877300e2092c06980bf0891007e001803500a1003e3cd8073006a004c09280ef03be00f407e80f90072007c2a8800f034e0b14196818a80a701cc05b83730cf100ee00e803a80a30544079403d8f3601cc009803c803704041c2801b014204d201ac0350be60262002c0dd01220012025c05d051601fc0a381070a4203d2024c075052a008201ac5f30be2151401a403d81de00e401e4045812a1dba020c003066e0eca019c0d7006500f605182c6807301fc08e809a8053022c36486bf10ba209c02282088043160403f803d0599001e2bc858100fa2b3a002c0dd00ca048c1d880bb0595000e0318005000e01ac00e82bf00c217bc001839f0579000e0318003003a07cc2e68053001100160318003005200840498007003a05541bf80af0b160afc170800503a60a7a010c007004100a6001809300c600740aa837f000e045c0878029007201ac02082cf000e02bc00e82bf05c200141e38083096608f42cd810d045206ba020c105017900e62f8860300a100a600380630006008615f806100230a6400e804902fd000e0038a4100c60c0c15f80af0eba0f1c04380390c3e0044010829f0052087c258816507d61afc3b9882703f204cc1bf823d15aa0b3c1f880b50502000c01b80f702110086003806306061d7452080110096) (q (ReplayFast.packedGroup 4 0x74000854501a2003e06080410add0036001875d000a000425086ed001a02bc2fc83eb0f3a04dc3b9400d8016003c006879c801f00740a08222801b17e40004005801600040078003000a1ca4005800109421bb43ae858d001a040c2fc879d003a032c033834d0b9a09841d280c1006e1e342b7812b015d00160058001000a003e01580a4800b000c00580010942167437680350eba001405786b90d9221742fc879d019601bc13081d4801b0004005815301490016001817b000a03ca005c603000300d43cd8001045a0b8430f80130eba04040f98069042e003400d800f0032004400580b28023031407780ff002a0522007c00105c2187c3ae80350f3608b40f980890bf61e7403680f100bd003603481f3042e04a4080804b00910006001879b0b3a1bb436d8789001e000405783c70b160044012800d0106101400b829f094614a435e86c90d7e1aac3108827040e00cc1cb8173073213e427685710676027c04e830501aa121424481b30395005e00180af0dda020c01a858b078e16741b980170e5212942d1807107aa06c406980c8802f0dcc00b812900d2044c2b780550086013200bc373016e00640e88016801b1e6c01a801100e2009c006803f056a0aa4017401783b6155c0a580c3009a15ba008c003000202bc007879b0b3a) (ReplayFast.packedGroup 3 0xc0008061000e0afc04640038006001c0008005006a18140798151025621dc09380d0800f17f400040058c0e000601a80010a8a0014170861f0eba04040f980690036180c2fc879d003a019c0208009138a016c55c80e6800b000c00084a10a8a1674376803500160014006800f015e0f1c2c586b901061afc41385f90f3a007406580670082271400380c10b9a0fc41cb8399059e0dfc02780e68013019c00e80410012001c04d400f8016000400880a4801b000c002800b000212842a2859d0dda00d43ae800d0bf21e7400e8067002202bc09883f1001e1732008c03500ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459268 : (runProg 6 (evenMask 217) (s2459268,get4 s2459268 0) p2459268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  intro h60 h64 h75 h91 h96 h107 h122
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2459268 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4160,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1309,Z2346,(R u64 Z3280 64)⟩,⟨Z452,Z1517,(R Z2593 u122 122),Z3666⟩,⟨Z873,Z1818,Z2783,(R Z3958 u76 76)⟩,⟨Z1056,(R u57 Z2070 57),(R u121 Z2943 121),Z4060⟩⟩,⟨⟨(R u65 Z69 65),(R u91 Z1368 91),Z2372,Z3339⟩,⟨Z572,(R Z1550 u96 96),(R u60 Z2652 60),Z3776⟩,⟨Z901,(R u37 Z1873 37),Z2804,Z3979⟩,⟨Z1120,Z2145,(R u64 (R u60 Z3069 60) 64),Z4080⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u60 Z1414 60),Z2479,Z3483⟩,⟨Z681,(R u37 (R u1 Z1672 1) 37),Z2680,Z3860⟩,⟨Z921,(R u37 Z1911 37),Z2857,Z3999⟩,⟨(R u71 Z1171 71),Z2236,Z3158,Z4108⟩⟩,⟨⟨Z334,Z1500,(R u121 Z2525 121),Z3589⟩,⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z1751,(R u101 Z2745 101),Z3937⟩,⟨Z995,(R u101 (R u71 Z1999 71) 101),(R u57 Z2918 57),Z4022⟩,⟨Z1224,(R u101 Z2304 101),(R (R Z3260 u123 123) u128 128),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4167,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1313,Z2356,(R u64 Z3284 64)⟩,⟨Z458,Z1531,Z2618,Z3691⟩,⟨Z879,Z1842,Z2790,Z3962⟩,⟨(R Z1073 u69 69),(R u121 (R u107 Z2102 107) 121),(R u60 (R u57 Z2948 57) 60),(R Z4065 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u91 (R u75 Z1384 75) 91),Z2377,Z3384⟩,⟨Z609,Z1556,Z2659,Z3783⟩,⟨Z905,(R u101 Z1889 101),Z2830,(R Z3984 u96 96)⟩,⟨Z1126,(R Z2164 u122 122),(R u57 Z3118 57),Z4090⟩⟩,⟨⟨Z285,Z1470,(R Z2485 u128 128),Z3509⟩,⟨Z697,(R u101 (R u65 Z1698 65) 101),Z2689,Z3864⟩,⟨Z947,(R u101 Z1936 101),Z2886,Z4006⟩,⟨Z1182,(R u60 Z2240 60),Z3194,Z4113⟩⟩,⟨⟨(R u71 Z367 71),Z1504,Z2541,Z3619⟩,⟨Z833,Z1755,Z2758,(R Z3942 u76 76)⟩,⟨Z1018,Z2048,(R u57 Z2922 57),Z4027⟩,⟨(R u57 Z1242 57),(R u101 Z2317 101),(R u64 Z3266 64),Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1325,Z2362,Z3321⟩,⟨Z484,Z1535,(R Z2644 u123 123),Z3712⟩,⟨Z884,Z1849,Z2794,Z3968⟩,⟨Z1092,Z2126,(R u57 Z2952 57),(R Z4069 u96 96)⟩⟩,⟨⟨Z158,Z1406,Z2381,Z3434⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1594,(R u60 Z2664 60),Z3818⟩,⟨Z909,(R u101 Z1895 101),Z2837,Z3989⟩,⟨(R u7 Z1146 7),(R Z2168 u122 122),(R u121 Z3136 121),Z4096⟩⟩,⟨⟨Z293,Z1477,(R u57 Z2490 57),Z3534⟩,⟨Z704,Z1726,Z2700,Z3875⟩,⟨(R u91 Z954 91),(R u101 Z1940 101),(R Z2907 u128 128),Z4011⟩,⟨Z1195,(R u107 Z2250 107),(R (R Z3207 u122 122) u128 128),Z4120⟩⟩,⟨⟨Z386,Z1508,Z2565,Z3642⟩,⟨(R u65 Z849 65),Z1760,Z2768,(R Z3947 u76 76)⟩,⟨Z1022,Z2053,(R u57 Z2926 57),Z4033⟩,⟨(R u57 Z1254 57),Z2329,(R u64 (R u60 Z3270 60) 64),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1337 u122 122),Z2368,Z3331⟩,⟨(R (R Z488 u73 73) u76 76),Z1545,Z2648,Z3746⟩,⟨Z894,Z1867,Z2798,Z3974⟩,⟨Z1102,Z2140,(R u57 Z2956 57),(R Z4074 u96 96)⟩⟩,⟨⟨Z179,(R u60 Z1410 60),(R u107 Z2420 107),Z3452⟩,⟨Z677,(R u64 Z1613 64),Z2674,Z3835⟩,⟨Z914,(R u101 (R Z1904 u69 69) 101),Z2847,Z3994⟩,⟨(R u71 Z1163 71),(R (R u107 Z2217 107) u123 123),(R u121 Z3143 121),Z4102⟩⟩,⟨⟨(R u7 Z316 7),Z1496,(R u57 Z2503 57),Z3566⟩,⟨Z770,Z1734,(R u101 Z2734 101),(R Z3895 u76 76)⟩,⟨Z970,(R u37 (R u7 Z1971 7) 37),(R u57 Z2914 57),Z4016⟩,⟨Z1212,(R (R Z2275 u76 76) u124 124),Z3251,Z4128⟩⟩,⟨⟨Z444,Z1513,(R Z2588 u122 122),Z3658⟩,⟨Z865,(R Z1787 u43 43),Z2773,(R Z3953 u76 76)⟩,⟨Z1032,Z2057,(R u121 Z2939 121),Z4055⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2340,(R u64 (R u60 Z3275 60) 64),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4161,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1310,Z2347,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z453,Z1518,Z2594,Z3668⟩,⟨Z875,Z1820,Z2784,(R Z3959 u76 76)⟩,⟨Z1058,(R u57 Z2074 57),(R u121 Z2944 121),Z4061⟩⟩,⟨⟨(R u65 Z70 65),(R u91 (R u75 Z1373 75) 91),Z2373,Z3341⟩,⟨Z599,(R Z1552 u96 96),(R u60 Z2655 60),Z3778⟩,⟨Z902,(R u37 Z1879 37),Z2805,Z3980⟩,⟨Z1123,Z2148,(R u60 Z3076 60),Z4083⟩⟩,⟨⟨Z261,(R u91 Z1422 91),(R Z2482 u128 128),Z3488⟩,⟨Z682,(R u37 (R u1 Z1677 1) 37),Z2683,Z3861⟩,⟨Z924,(R u101 Z1932 101),Z2858,Z4001⟩,⟨(R u71 Z1172 71),(R u60 Z2237 60),Z3178,Z4109⟩⟩,⟨⟨(R u71 Z362 71),Z1501,(R u121 Z2529 121),Z3613⟩,⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z1752,(R u101 Z2746 101),(R Z3939 u76 76)⟩,⟨Z996,(R u101 (R u71 Z2000 71) 101),(R u57 Z2919 57),Z4023⟩,⟨Z1227,(R u101 Z2307 101),(R (R Z3262 u123 123) u128 128),Z4134⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1314,Z2358,Z3317⟩,⟨Z459,Z1532,Z2627,Z3707⟩,⟨Z880,Z1843,Z2791,Z3964⟩,⟨(R Z1075 u69 69),Z2117,(R u60 (R u57 Z2949 57) 60),(R Z4066 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u91 Z1389 91) u123 123),Z2378,Z3385⟩,⟨Z635,Z1568,(R u60 Z2661 60),Z3784⟩,⟨Z906,(R u101 Z1890 101),Z2833,Z3986⟩,⟨Z1127,Z2165,(R u57 Z3123 57),Z4091⟩⟩,⟨⟨Z287,Z1472,(R Z2486 u128 128),Z3510⟩,⟨Z701,(R u101 (R u65 Z1703 65) 101),Z2692,Z3866⟩,⟨(R u91 Z948 91),(R u101 Z1937 101),Z2888,Z4007⟩,⟨Z1183,Z2241,Z3204,Z4114⟩⟩,⟨⟨(R u71 Z368 71),Z1505,Z2562,Z3620⟩,⟨(R u65 Z840 65),Z1756,Z2760,(R Z3944 u76 76)⟩,⟨Z1019,Z2049,(R u57 Z2923 57),Z4028⟩,⟨(R u57 Z1244 57),(R u101 Z2320 101),(R u64 Z3267 64),Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1326,Z2365,Z3322⟩,⟨Z485,Z1536,(R Z2645 u123 123),Z3713⟩,⟨Z887,Z1855,Z2795,Z3970⟩,⟨Z1094,Z2135,(R u57 Z2953 57),(R Z4070 u96 96)⟩⟩,⟨⟨Z159,(R u60 Z1407 60),(R u107 Z2409 107),Z3436⟩,⟨Z652,(R u91 Z1597 91),(R u60 Z2665 60),Z3829⟩,⟨Z910,(R u101 Z1898 101),Z2839,Z3990⟩,⟨(R u7 Z1148 7),(R Z2169 u122 122),(R u121 Z3137 121),Z4099⟩⟩,⟨⟨(R Z296 u69 69),Z1489,(R u57 Z2493 57),Z3539⟩,⟨Z758,Z1728,(R u37 Z2716 37),Z3876⟩,⟨(R u91 Z958 91),(R u101 Z1941 101),(R Z2909 u128 128),Z4012⟩,⟨Z1197,(R u107 Z2251 107),(R Z3209 u122 122),Z4121⟩⟩,⟨⟨Z440,Z1510,Z2567,Z3645⟩,⟨(R u65 Z856 65),Z1761,Z2770,(R Z3948 u76 76)⟩,⟨Z1023,Z2054,(R u57 Z2927 57),(R Z4050 u96 96)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2330,(R u64 (R u60 Z3271 60) 64),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1338 u122 122),Z2369,Z3333⟩,⟨(R Z568 u11 11),Z1546,(R u60 Z2649 60),Z3756⟩,⟨Z895,Z1868,Z2799,Z3975⟩,⟨Z1104,Z2141,(R u60 (R u57 Z3000 57) 60),(R Z4075 u96 96)⟩⟩,⟨⟨Z183,Z1411,Z2435,Z3454⟩,⟨Z678,(R u64 Z1616 64),Z2676,Z3854⟩,⟨Z915,Z1905,Z2850,Z3995⟩,⟨(R u71 Z1165 71),Z2223,(R u121 Z3144 121),Z4103⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1497,(R u121 Z2516 121),Z3568⟩,⟨Z771,Z1735,(R u101 Z2736 101),(R Z3909 u96 96)⟩,⟨Z989,(R u37 (R u7 Z1974 7) 37),(R u57 Z2915 57),Z4018⟩,⟨Z1215,Z2276,Z3257,Z4129⟩⟩,⟨⟨Z447,Z1514,(R Z2589 u122 122),Z3660⟩,⟨Z866,(R Z1791 u43 43),Z2777,(R Z3954 u76 76)⟩,⟨Z1050,Z2059,(R u121 Z2940 121),Z4056⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2341,(R u64 (R u60 Z3276 60) 64),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4163,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1311,Z2348,(R u64 (R u60 Z3282 60) 64)⟩,⟨Z455,Z1519,Z2615,Z3670⟩,⟨Z877,Z1822,Z2786,Z3960⟩,⟨(R Z1070 u69 69),(R u121 (R u107 Z2093 107) 121),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4063⟩⟩,⟨⟨(R u65 Z71 65),(R u91 (R u75 Z1379 75) 91),Z2374,Z3352⟩,⟨Z602,Z1553,(R u60 Z2656 60),Z3780⟩,⟨Z903,(R u37 Z1880 37),Z2806,Z3981⟩,⟨Z1124,Z2150,Z3105,Z4085⟩⟩,⟨⟨Z264,(R (R (R Z1446 u76 76) u96 96) u124 124),Z2483,Z3500⟩,⟨Z684,(R u37 (R u1 Z1678 1) 37),Z2685,Z3862⟩,⟨(R Z943 u27 27),(R u101 Z1933 101),Z2859,(R Z4002 u96 96)⟩,⟨(R u71 Z1174 71),Z2238,Z3183,Z4110⟩⟩,⟨⟨(R u71 Z365 71),Z1502,(R u121 Z2532 121),Z3615⟩,⟨Z811,Z1753,Z2748,(R Z3940 u76 76)⟩,⟨Z1011,Z2011,(R u57 Z2920 57),Z4024⟩,⟨(R Z1229 u96 96),(R u101 Z2310 101),(R Z3263 u123 123),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1319,Z2359,Z3319⟩,⟨Z460,Z1533,(R Z2641 u123 123),Z3708⟩,⟨Z882,Z1844,Z2792,(R Z3965 u96 96)⟩,⟨Z1076,Z2119,(R u60 (R u57 Z2950 57) 60),(R Z4067 u96 96)⟩⟩,⟨⟨Z141,Z1394,Z2379,Z3432⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u91 Z1590 91),(R u60 Z2662 60),Z3786⟩,⟨Z907,(R u101 Z1891 101),Z2834,Z3987⟩,⟨Z1128,(R Z2166 u122 122),(R u57 Z3124 57),Z4092⟩⟩,⟨⟨Z288,Z1475,(R Z2487 u128 128),Z3512⟩,⟨Z702,(R u101 (R u65 Z1704 65) 101),(R Z2697 u124 124),Z3868⟩,⟨Z950,(R u101 Z1938 101),Z2889,Z4008⟩,⟨Z1193,(R u60 Z2242 60),(R (R Z3205 u122 122) u128 128),Z4115⟩⟩,⟨⟨(R u71 Z369 71),Z1506,Z2563,Z3632⟩,⟨(R u65 Z843 65),Z1757,Z2762,(R (R Z3945 u76 76) u96 96)⟩,⟨Z1020,Z2051,(R u57 Z2924 57),Z4030⟩,⟨(R u57 Z1245 57),(R u101 Z2322 101),(R u64 Z3268 64),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1331,Z2366,Z3324⟩,⟨Z486,Z1543,(R Z2646 u123 123),Z3715⟩,⟨Z891,Z1865,Z2796,Z3971⟩,⟨Z1095,Z2138,(R u57 Z2954 57),(R Z4072 u96 96)⟩⟩,⟨⟨Z161,Z1408,Z2411,Z3437⟩,⟨Z675,(R (R Z1603 u79 79) u96 96),Z2666,Z3830⟩,⟨Z911,(R u101 Z1899 101),Z2841,Z3992⟩,⟨Z1151,(R u107 (R u75 Z2203 75) 107),(R u121 Z3138 121),Z4100⟩⟩,⟨⟨(R u7 Z306 7),Z1494,(R u57 Z2497 57),Z3563⟩,⟨Z759,Z1729,(R u101 Z2729 101),Z3879⟩,⟨(R u91 Z961 91),Z1957,(R Z2910 u128 128),Z4013⟩,⟨Z1200,(R u107 Z2254 107),(R (R Z3210 u122 122) u128 128),Z4124⟩⟩,⟨⟨Z441,Z1511,Z2573,Z3653⟩,⟨Z859,Z1763,Z2771,(R Z3949 u76 76)⟩,⟨Z1025,Z2055,(R u57 Z2928 57),Z4052⟩,⟨(R u121 Z1268 121),Z2335,(R u64 Z3272 64),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1339 u122 122),Z2370,Z3335⟩,⟨(R Z569 u11 11),(R Z1547 u96 96),Z2650,Z3763⟩,⟨Z897,Z1869,Z2801,Z3976⟩,⟨Z1107,Z2143,(R u60 (R u57 Z3001 57) 60),(R Z4077 u96 96)⟩⟩,⟨⟨Z186,(R u60 Z1412 60),Z2463,Z3458⟩,⟨Z679,Z1627,Z2677,Z3858⟩,⟨Z916,(R u37 Z1908 37),Z2855,Z3997⟩,⟨(R u71 Z1167 71),Z2234,(R u121 Z3149 121),Z4105⟩⟩,⟨⟨(R u71 Z321 71),Z1498,(R u121 Z2519 121),Z3569⟩,⟨Z777,Z1749,(R u101 Z2738 101),Z3927⟩,⟨Z992,(R u101 (R u71 Z1988 71) 101),(R u57 Z2916 57),(R Z4019 u96 96)⟩,⟨Z1220,(R u37 Z2278 37),(R (R Z3258 u123 123) u128 128),Z4130⟩⟩,⟨⟨Z450,Z1515,(R Z2591 u122 122),Z3663⟩,⟨Z868,(R u107 Z1799 107),Z2780,(R Z3955 u76 76)⟩,⟨Z1051,Z2060,(R u121 Z2941 121),Z4058⟩,⟨(R u121 Z1279 121),Z2342,(R u64 (R u60 Z3277 60) 64),Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1312,Z2353,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z456,Z1520,Z2616,Z3689⟩,⟨Z878,Z1834,Z2788,Z3961⟩,⟨(R Z1072 u69 69),(R u121 Z2096 121),(R u60 (R u57 Z2947 57) 60),Z4064⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u91 (R u75 Z1381 75) 91),Z2375,Z3382⟩,⟨Z605,Z1555,(R u60 Z2658 60),Z3782⟩,⟨Z904,(R u37 (R Z1888 u5 5) 37),Z2824,Z3983⟩,⟨Z1125,Z2161,(R u57 Z3112 57),Z4086⟩⟩,⟨⟨Z267,Z1469,(R Z2484 u128 128),Z3501⟩,⟨Z690,(R u101 (R u65 Z1692 65) 101),Z2686,Z3863⟩,⟨(R u91 Z945 91),(R u101 Z1934 101),Z2882,Z4004⟩,⟨(R u71 Z1175 71),(R u60 Z2239 60),Z3193,Z4112⟩⟩,⟨⟨(R u71 Z366 71),Z1503,Z2537,Z3616⟩,⟨(R u1 Z825 1),Z1754,Z2753,(R Z3941 u76 76)⟩,⟨Z1017,Z2035,(R u57 Z2921 57),Z4025⟩,⟨Z1235,(R u101 Z2311 101),(R u64 (R u60 Z3265 60) 64),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1322,Z2361,Z3320⟩,⟨Z483,Z1534,(R Z2642 u123 123),Z3710⟩,⟨Z883,Z1845,Z2793,Z3967⟩,⟨Z1086,Z2122,(R u57 Z2951 57),(R Z4068 u96 96)⟩⟩,⟨⟨Z155,Z1405,Z2380,Z3433⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u91 Z1592 91),Z2663,Z3816⟩,⟨Z908,(R u101 Z1892 101),Z2836,Z3988⟩,⟨(R u7 Z1135 7),(R Z2167 u122 122),(R u121 Z3132 121),Z4094⟩⟩,⟨⟨Z290,Z1476,Z2488,Z3515⟩,⟨Z703,Z1712,(R Z2699 u124 124),Z3874⟩,⟨(R u91 Z952 91),(R u101 Z1939 101),(R Z2906 u128 128),Z4010⟩,⟨Z1194,(R u60 Z2243 60),(R (R Z3206 u122 122) u128 128),Z4118⟩⟩,⟨⟨(R u71 Z370 71),Z1507,Z2564,Z3641⟩,⟨(R u65 Z847 65),Z1758,Z2766,(R Z3946 u76 76)⟩,⟨Z1021,Z2052,(R u57 Z2925 57),Z4032⟩,⟨(R u57 Z1253 57),Z2325,(R u64 (R u60 Z3269 60) 64),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1336 u122 122),Z2367,Z3327⟩,⟨(R (R Z487 u73 73) u76 76),Z1544,Z2647,Z3733⟩,⟨Z892,Z1866,Z2797,Z3973⟩,⟨Z1098,Z2139,(R u57 Z2955 57),(R Z4073 u96 96)⟩⟩,⟨⟨Z162,(R u60 Z1409 60),(R u107 Z2414 107),Z3439⟩,⟨Z676,(R u64 Z1610 64),(R u60 Z2667 60),Z3833⟩,⟨Z912,(R u101 Z1901 101),Z2843,Z3993⟩,⟨(R u71 Z1158 71),(R u107 (R u75 Z2205 75) 107),(R u121 Z3142 121),Z4101⟩⟩,⟨⟨(R u7 Z315 7),Z1495,(R u57 Z2499 57),Z3564⟩,⟨Z769,Z1732,(R u101 Z2732 101),Z3881⟩,⟨(R Z966 u67 67),(R u37 (R u7 Z1962 7) 37),(R Z2911 u128 128),Z4015⟩,⟨Z1209,Z2260,Z3211,Z4125⟩⟩,⟨⟨Z443,Z1512,Z2586,Z3656⟩,⟨Z864,Z1765,Z2772,(R Z3951 u76 76)⟩,⟨Z1028,Z2056,(R u57 Z2929 57),Z4053⟩,⟨(R u121 Z1270 121),Z2336,(R u64 Z3273 64),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1340 u122 122),Z2371,Z3337⟩,⟨(R Z570 u11 11),(R Z1548 u96 96),Z2651,Z3775⟩,⟨Z899,Z1870,Z2802,Z3978⟩,⟨Z1115,Z2144,(R u64 (R u60 Z3058 60) 64),(R Z4078 u96 96)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u60 Z1413 60),Z2468,Z3477⟩,⟨Z680,(R u37 (R u1 Z1666 1) 37),Z2679,Z3859⟩,⟨Z917,(R u37 Z1910 37),Z2856,Z3998⟩,⟨(R u71 Z1169 71),(R u60 Z2235 60),(R u121 Z3150 121),Z4107⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1499,(R u121 Z2523 121),Z3570⟩,⟨Z799,Z1750,(R u101 Z2742 101),Z3935⟩,⟨Z994,(R u101 (R u71 Z1997 71) 101),(R u57 Z2917 57),Z4021⟩,⟨Z1221,Z2299,(R (R Z3259 u123 123) u128 128),Z4131⟩⟩,⟨⟨Z451,Z1516,(R Z2592 u122 122),Z3665⟩,⟨Z871,(R Z1814 u67 67),Z2781,(R Z3956 u76 76)⟩,⟨Z1054,Z2064,(R u121 Z2942 121),Z4059⟩,⟨Z1288,Z2345,(R u64 Z3279 64),Z4158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459268 ok2459268)
