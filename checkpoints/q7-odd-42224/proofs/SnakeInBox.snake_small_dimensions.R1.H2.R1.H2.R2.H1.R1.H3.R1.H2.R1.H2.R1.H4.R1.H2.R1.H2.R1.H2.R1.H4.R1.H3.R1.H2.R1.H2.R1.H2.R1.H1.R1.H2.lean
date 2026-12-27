import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13892780056) (lf 286739) (lf 286739)) (lf 8486322024707362447494) (lf 1695943) (lf 7315529777)) (node (node (lf 927837191354318982) (lf 123157382692916) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288702993) (lf 119311441764505) (lf 210014909087806)) (node (node (lf 1677910025) (lf 16644694136) (lf 1677910025) (lf 1677910025)) (lf 68723570860085) (lf 6376087639) (lf 3408193)) (node (lf 2214846489) (lf 117111478853765) (lf 57731273269289) (lf 3391859))) (node (node (node (lf 13221568645) (lf 13892812828) (lf 13221568645) (lf 13221568645)) (lf 32438613270563) (lf 5704933395) (lf 13651140117477859147826)) (node (node (lf 1812127763) (lf 136351656640566) (lf 1812127763) (lf 1812127763)) (lf 4094074901) (lf 6376104027) (lf 3449251)) (node (node (lf 32437539397651) (lf 136354475212896) (lf 32437539397651) (lf 32437539397651)) (lf 103915996946589) (lf 141302345474257) (lf 3244363)) (node (lf 1335331) (lf 1646665) (lf 128108474212521) (lf 3441021))) (node (node (node (lf 79790579942186610048679940) (lf 13892911144) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 90671650296583557193433100) (lf 1761367) (lf 1761463)) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (lf 12819292311) (lf 53332555767837) (lf 3424537)) (node (lf 51129505521685) (lf 4228309023) (lf 57731139018789) (lf 3473751)) (node (lf 55528894275589) (lf 647245) (lf 59930565189677) (lf 11543830572))) (node (node (node (lf 42334217805837) (lf 116559775957036) (lf 42334217805837) (lf 42334217805837)) (lf 7449600047) (lf 53332287348761) (lf 14020088513050675347548)) (node (node (lf 47830836387863) (lf 123158724870216) (lf 47830836387863) (lf 47830836387863)) (lf 11511308763640348606488) (lf 139103322218709) (lf 3195179)) (node (lf 4228128799) (lf 811075) (lf 61029942616135) (lf 3457381)) (node (lf 125906229502117) (lf 6241787981) (lf 139104127393965) (lf 15301927012)))) (node (node (node (node (lf 1335429) (lf 125354526933016) (lf 1335429) (lf 1335429)) (lf 92919941079177) (lf 53331750395977) (lf 1657385142991847472)) (node (node (lf 5436088337) (lf 138550545711156) (lf 5436088337) (lf 5436088337)) (lf 3288670225) (lf 123709622493385) (lf 17249042680)) (node (node (lf 119307280507029) (lf 123159530176596) (lf 119307280507029) (lf 119307280507029)) (lf 4094074909) (lf 1004422578034032798) (lf 3522881)) (node (lf 53328528777233) (lf 7822338331541218279556) (lf 66527500738633) (lf 3375481))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (lf 96218878664867) (lf 102762974726248130400632900) (lf 8121131061)) (node (node (lf 10403111059) (lf 109963645616186) (lf 10403111059) (lf 10403111059)) (lf 103915996881045) (lf 14967087323) (lf 3178761)) (node (node (lf 10404369013426501148690) (lf 138553766936676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 851282596235411612) (lf 9445746397716005191888) (lf 3457357)) (node (lf 11208532131) (lf 99135754491495030974873608) (lf 1925227) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 125355600674856) (lf 110511187370117) (lf 110511187370117)) (lf 103915728511147) (lf 12617969311018801217558) (lf 17249018073)) (node (node (lf 86321931657349) (lf 15301640259) (lf 86321931657349) (lf 86321931657349)) (lf 3691421721) (lf 51132995575837) (lf 3326235)) (node (lf 103914654638235) (lf 105015575691422) (lf 107598678058756990325784612) (lf 3277149)) (node (lf 99517145063587) (lf 12175328519692063703106) (lf 7315693613) (lf 12214919222))) (node (node (node (lf 112711552966797) (lf 126455380754476) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 53332287332425) (lf 14020088509751603462204)) (node (node (lf 84022336846697872777953286) (lf 138551887888456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 94905178124558541550600218) (lf 139103322218653) (lf 3522861)) (node (lf 4228112407) (lf 46734412161093) (lf 13208364209916567142438) (lf 3408231)) (node (lf 56628003282983) (lf 7315628109) (lf 7449960551) (lf 16644104312)))) (node (node (node (node (lf 1335443) (lf 92369446043676) (lf 1335443) (lf 1335443)) (lf 128104447385737) (lf 53331750363153) (lf 958547)) (node (node (lf 14026940553) (lf 109963377180726) (lf 14026940553) (lf 14026940553)) (lf 97318457409680) (lf 119311307448473) (lf 3195139)) (node (node (lf 119307817394313) (lf 138552693194836) (lf 119307817394313) (lf 119307817394313)) (lf 8389107741) (lf 53332690018337) (lf 3227975)) (node (lf 6509830161) (lf 56630687899719) (lf 66527500509225) (lf 3473785))) (node (node (node (lf 319495) (lf 94569274638376) (lf 319495) (lf 319495)) (lf 102816082649251) (lf 102762974726246480931749908) (lf 7852564565)) (node (node (lf 46732801122323) (lf 117660227125306) (lf 46732801122323) (lf 46732801122323)) (lf 103366241058964) (lf 53332555817045) (lf 3211535)) (node (lf 120409073885339) (lf 4228341815) (lf 9445746397715736690848) (lf 3391829)) (node (lf 1351717) (lf 110514274869385) (lf 16040960235) (lf 3473791))) (node (node (node (lf 110512261177481) (lf 98967589650476) (lf 110512261177481) (lf 110512261177481)) (lf 6936768500368374268044) (lf 999917878962077846) (lf 8389615723)) (node (node (lf 117108257235077) (lf 16643981379) (lf 117108257235077) (lf 117108257235077)) (lf 8120623129) (lf 105181121531399715726917660) (lf 3211553)) (node (lf 103914654638229) (lf 516129) (lf 130307766132901) (lf 3408225)) (node (lf 125906229436579) (lf 1794255) (lf 68726792429613) (lf 13422878792))) (node (node (node (lf 647199) (lf 102266661453876) (lf 647199) (lf 647199)) (lf 12819226791) (lf 48933972287513) (lf 139104127525053)) (node (node (lf 100615985504407) (lf 14362992726) (lf 100615985504407) (lf 100615985504407)) (lf 104466222637210) (lf 139103053652125) (lf 3522871)) (node (lf 12819112095) (lf 55530236715013) (lf 66527500755045) (lf 3285391)) (node (lf 96218610196643) (lf 14832738501) (lf 7449960551) (lf 94568200896536)))) (node (node (node (node (lf 1409392645) (lf 102265050841116) (lf 1409392645) (lf 1409392645)) (lf 1044931881915957384) (lf 123709085524113) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 136904298930329) (lf 3293443)) (node (node (lf 972865490711134344) (lf 136353804124246) (lf 972865490711134344) (lf 972865490711134344)) (lf 139100906021045) (lf 12986944728738332016672) (lf 3457353)) (node (lf 88521223381137) (lf 127008023060679) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 1368199) (lf 11274838056) (lf 1368199) (lf 1368199)) (lf 1053944579064430763) (lf 120960776315028) (lf 2040023)) (node (node (lf 46732801122309) (lf 136351925076026) (lf 46732801122309) (lf 46732801122309)) (lf 3691307031) (lf 51133398294557) (lf 3326223)) (node (lf 981886983952629915) (lf 516127) (lf 6778806307) (lf 3539285)) (node (lf 55528894308389) (lf 8560226109437932765320) (lf 7315742821) (lf 10201653272))) (node (node (node (lf 7379454313395251101828) (lf 13087637548) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 66526426882133) (lf 1007707)) (node (node (lf 117110136348821) (lf 13422420040) (lf 117110136348821) (lf 117110136348821)) (lf 335897) (lf 139103053766869) (lf 3227943)) (node (lf 8117414157133615939732) (lf 1441185969645944864) (lf 127558718357668) (lf 3539297)) (node (lf 99517145063557) (lf 1925339) (lf 139104127639725) (lf 14362402902))) (node (node (node (lf 1433745) (lf 12080242740) (lf 1433745) (lf 1433745)) (lf 3288719405) (lf 66526963769369) (lf 139104060407996)) (node (node (lf 7896026205551422750854) (lf 15302516836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094124085) (lf 53332690034775) (lf 3391803)) (node (lf 12819095703) (lf 97926681079912863791333380) (lf 7047274569) (lf 3457393)) (node (lf 127005338443943) (lf 647239) (lf 7449976913) (lf 10201096216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116558433779736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707295297670) (lf 1827023) (lf 1657385143260479568)) (node (node (lf 1187857) (lf 125356405981236) (lf 1187857) (lf 1187857)) (lf 401453) (lf 123709622509721) (lf 210014908956734)) (node (node (lf 84628054144109948558278664) (lf 16912449615) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 33539064438813) (lf 6376054815) (lf 3440961)) (node (lf 6509830175) (lf 125907571875973) (lf 8121032805) (lf 3424627))) (node (node (node (lf 11074117765) (lf 116558702215196) (lf 11074117765) (lf 11074117765)) (lf 58826892337187) (lf 6107619411) (lf 8389599349)) (node (node (lf 3422773267) (lf 138550679928886) (lf 3422773267) (lf 3422773267)) (lf 3557072917) (lf 6376087579) (lf 3514795)) (node (node (lf 50029725442067) (lf 138553498501216) (lf 50029725442067) (lf 50029725442067)) (lf 139100905971885) (lf 123709890896033) (lf 3260747)) (node (lf 2617548835) (lf 44535120453701) (lf 136904835670185) (lf 3473789))) (node (node (node (lf 79791760605864921497911300) (lf 116559507521576) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 90673421238059478307651620) (lf 52232775721031) (lf 2039929)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 12282290327) (lf 68725987057741) (lf 3522841)) (node (lf 85837127663781805736280084) (lf 105015911309487) (lf 107598678076773038304280644) (lf 3490135)) (node (lf 88253503491431971867082756) (lf 876621) (lf 68726792478765) (lf 12080021511))) (node (node (node (lf 95117487743109) (lf 117659287601196) (lf 95117487743109) (lf 95117487743109)) (lf 91277957943850287122169894) (lf 66526426882121) (lf 14020088513050675347516)) (node (node (lf 47832447000599) (lf 125357748158536) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 123709890928797) (lf 3375405)) (node (lf 6375612447) (lf 1614019) (lf 13208364209916567371846) (lf 3506533)) (node (lf 125906229436549) (lf 7315529805) (lf 1067481769849749676) (lf 15435874311)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 128104447402149) (lf 5436448841) (lf 1657384043480219696)) (node (node (lf 5436219409) (lf 102266795671606) (lf 5436219409) (lf 5436219409)) (lf 401425) (lf 136904298930389) (lf 17249042656)) (node (node (lf 119307817394327) (lf 125358553464916) (lf 119307817394327) (lf 119307817394327)) (lf 8389107765) (lf 1843297) (lf 3547567)) (node (lf 6509830173) (lf 8412634141899923931268) (lf 8121032777) (lf 3408249))) (node (node (node (lf 7231862348606289805445) (lf 126454307012636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 102816082665643) (lf 102762089264516544363790356) (lf 8389566565)) (node (node (lf 84672462880915) (lf 12482895930) (lf 84672462880915) (lf 84672462880915)) (lf 12617949348) (lf 14832853147) (lf 3227913)) (node (node (lf 87421711769747) (lf 136354877866086) (lf 87421711769747) (lf 87421711769747)) (lf 1135011022429847708) (lf 8302034753247350751392) (lf 3178833)) (node (lf 11476967587) (lf 99135754527523827993837576) (lf 7315742763) (lf 3383707))) (node (node (node (lf 110512261111941) (lf 126455112319016) (lf 110512261111941) (lf 110512261111941)) (lf 130304007577765) (lf 12617996333166656798742) (lf 16712016089)) (node (node (lf 99516339658901) (lf 15302418532) (lf 99516339658901) (lf 99516339658901)) (lf 450601) (lf 68725718556701) (lf 3375389)) (node (lf 121506840682651) (lf 516157) (lf 107598678076771388835266596) (lf 3318163)) (node (lf 125905424130211) (lf 1695949) (lf 8389501005) (lf 12482723847))) (node (node (node (lf 918828892453732493) (lf 136350985551916) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040468655) (lf 66526963769429) (lf 141304224653533)) (node (node (lf 87421443301523) (lf 14227767375) (lf 87421443301523) (lf 87421443301523)) (lf 105016045559979) (lf 139103053717709) (lf 3522863)) (node (lf 6375596055) (lf 55530505183301) (lf 1071984270166769830) (lf 3424615)) (node (lf 56628540153895) (lf 100344827939109294114897932) (lf 909419) (lf 16912539772)))) (node (node (node (node (lf 1597587) (lf 94568469331996) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 5436416017) (lf 958515)) (node (node (lf 11879587985) (lf 12214460470) (lf 11879587985) (lf 11879587985)) (lf 3959857203) (lf 136903762026649) (lf 3227907)) (node (node (lf 720660063086346376) (lf 123159664394326) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570745373) (lf 12986944728738600517712) (lf 3342663)) (node (lf 87046200935750735069642768) (lf 98530627489893313900199942) (lf 136904835916005) (lf 3506553))) (node (node (node (lf 581639) (lf 98967321215016) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 102762974726248130400518164) (lf 7852564533)) (node (node (lf 46731190542357) (lf 123157785346106) (lf 46731190542357) (lf 46731190542357)) (lf 103366241058964) (lf 68725987057755) (lf 3244303)) (node (lf 102815008776339) (lf 516155) (lf 9445746396616225063072) (lf 3424597)) (node (lf 55528357404707) (lf 128107668971721) (lf 15906726059) (lf 3506559))) (node (node (node (lf 110512261243017) (lf 100067101294636) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486540) (lf 1777753) (lf 8389615707)) (node (node (lf 117110136316053) (lf 16644595832) (lf 117110136316053) (lf 117110136316053)) (lf 434217) (lf 123709890978005) (lf 3309861)) (node (lf 121508719763613) (lf 499761) (lf 130307497435301) (lf 3440993)) (node (lf 99517413531813) (lf 1925327) (lf 68726792233005) (lf 1695879))) (node (node (node (lf 647215) (lf 12080144436) (lf 647215) (lf 647215)) (lf 16040583343) (lf 66526426865689) (lf 140754468831452)) (node (node (lf 118209782161559) (lf 15033172047) (lf 118209782161559) (lf 118209782161559)) (lf 103366643761306) (lf 9298167940976811278492) (lf 3277113)) (node (lf 14966595743) (lf 55531042086981) (lf 57731273498697) (lf 3375473)) (node (lf 100616656707747) (lf 15906480325) (lf 7449927727) (lf 98966247473176)))) (node (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (lf 1044931881915941000) (lf 1008921229322190992) (lf 811091)) (node (node (lf 1204243) (lf 123157516910646) (lf 1204243) (lf 1204243)) (lf 3959840803) (lf 136903761928345) (lf 3326211)) (node (node (lf 972865490711117960) (lf 138552827412566) (lf 972865490711117960) (lf 972865490711117960)) (lf 103916399599773) (lf 12986944727638820388896) (lf 3490121)) (node (lf 123705863938201) (lf 7896134315035445444742) (lf 128108608430249) (lf 3375485))) (node (node (node (lf 1630343) (lf 13087604776) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 118761551593620) (lf 2039991)) (node (node (lf 83418980840614172431630340) (lf 138550948364346) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 11437260579116744491030) (lf 68725718605853) (lf 3326229)) (node (lf 1286173) (lf 4228341815) (lf 7181492323) (lf 3359063)) (node (lf 29140078338053) (lf 8560262138234951729288) (lf 8389501035) (lf 10470088732))) (node (node (node (lf 1155085) (lf 109962706092076) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 48934106603545) (lf 1007675)) (node (node (lf 117110136283269) (lf 13893173320) (lf 117110136283269) (lf 117110136283269)) (lf 991273) (lf 121510733455517) (lf 3260711)) (node (lf 8117414157133615939724) (lf 565315) (lf 129757741613220) (lf 3375461)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 139104127590605) (lf 15033171975))) (node (node (node (lf 1433759) (lf 13893009460) (lf 1433759) (lf 1433759)) (lf 3288719405) (lf 66526426767385) (lf 8255299679)) (node (node (lf 1253401) (lf 15435874383) (lf 1253401) (lf 1253401)) (lf 4094124077) (lf 6510338139) (lf 3522875)) (node (lf 14966841503) (lf 117111747322053) (lf 7047274537) (lf 3482023)) (node (lf 127005875314855) (lf 778319) (lf 7449976881) (lf 13087473688))))) (node (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 1958095) (lf 1657385143260479536)) (node (node (lf 3288473609) (lf 126455917625396) (lf 3288473609) (lf 3288473609)) (lf 3288702993) (lf 119311441666201) (lf 210014103650366)) (node (node (lf 88520954929301) (lf 16913129596) (lf 88520954929301) (lf 88520954929301)) (lf 68723570860061) (lf 105784551419033653416149022) (lf 3473729)) (node (lf 2214830105) (lf 125908377247941) (lf 7047258185) (lf 3506547))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (lf 58827831877675) (lf 5839151123) (lf 8121131109)) (node (node (lf 10134659219) (lf 12482797626) (lf 10134659219) (lf 10134659219)) (lf 7852171285) (lf 6107586587) (lf 3547567)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (lf 139100905971869) (lf 141302345474209) (lf 3293515)) (node (lf 2886000675) (lf 57729796874309) (lf 1117020816129425608) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 117659019165736) (lf 92918464454789) (lf 92918464454789)) (lf 90673421238059478307651596) (lf 12617996333166656897094) (lf 1693419988130267224)) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (lf 104465886920854) (lf 53332555702301) (lf 3195163)) (node (lf 85837127663781805736280076) (lf 105015911309471) (lf 107598678076773038304280612) (lf 3227993)) (node (lf 88255274378863047984037892) (lf 745551) (lf 8389501029) (lf 12080701492))) (node (node (node (lf 95118293082253) (lf 123156845821996) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 48934106505241) (lf 14020088513050675216444)) (node (node (lf 47832446984211) (lf 126457259802696) (lf 47832446984211) (lf 47832446984211)) (lf 94905178124558541550665770) (lf 139103322218701) (lf 3391789)) (node (lf 2080595991) (lf 1630403) (lf 13208364209916567371814) (lf 3539301)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 1135037413930401964) (lf 15436144742)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 128104447402121) (lf 6510223437) (lf 1007733)) (node (node (lf 10805715081) (lf 12214362166) (lf 10805715081) (lf 10805715081)) (lf 97318524526761) (lf 123709622493337) (lf 17249009888)) (node (node (lf 88520954912905) (lf 126458065109076) (lf 88520954912905) (lf 88520954912905)) (lf 4094009373) (lf 53332690051153) (lf 3178821)) (node (lf 2214797329) (lf 8412670172895966150788) (lf 8121032745) (lf 3424633))) (node (node (node (lf 73735) (lf 136349911810076) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 102762974726248130400632852) (lf 8389566549)) (node (node (lf 1220629) (lf 13893058618) (lf 1220629) (lf 1220629)) (lf 12617949332) (lf 122060556427418) (lf 3293449)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 1135011022027194524) (lf 9445746397716005191840) (lf 3244369)) (node (lf 11476983971) (lf 99135754527527676485877768) (lf 7449960547) (lf 3408255))) (node (node (node (lf 92919001391241) (lf 136350717116456) (lf 92919001391241) (lf 92919001391241)) (lf 130304812916909) (lf 12617996332616565440534) (lf 140754200363224)) (node (node (lf 117108525703317) (lf 15435874371) (lf 117108525703317) (lf 117108525703317)) (lf 450585) (lf 68725718491165) (lf 3391773)) (node (lf 103914386186389) (lf 4228358177) (lf 107598678076773038304034852) (lf 3342687)) (node (lf 99517413499043) (lf 1679555) (lf 8389500973) (lf 12483354682))) (node (node (node (lf 385041) (lf 138550008840236) (lf 385041) (lf 385041)) (lf 11745452199) (lf 53332287332377) (lf 141304224653501)) (node (node (lf 100615582834835) (lf 14228774996) (lf 100615582834835) (lf 100615582834835)) (lf 855787295844155546) (lf 121510330736797) (lf 3375413)) (node (lf 10805829787) (lf 55531042054213) (lf 1908841) (lf 3457383)) (node (lf 88858040197222780681601030) (lf 14027432133) (lf 909415) (lf 85772107743256)))) (node (node (node (node (lf 1597603) (lf 98966515908636) (lf 1597603) (lf 1597603)) (lf 1044931881915957412) (lf 6510223377) (lf 1007715)) (node (node (lf 14027071633) (lf 13893025846) (lf 14027071633) (lf 14027071633)) (lf 3557187619) (lf 136904298930377) (lf 3252619)) (node (node (lf 972865490711134356) (lf 125358687682646) (lf 972865490711134356) (lf 972865490711134356)) (lf 103916399665325) (lf 12986944728738600517664) (lf 3375433)) (node (lf 88521357631641) (lf 98531217785703672605851654) (lf 128108608659657) (lf 3539321))) (node (node (node (lf 1122439) (lf 100066832859176) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 119311307415701) (lf 7852433461)) (node (node (lf 46731190509573) (lf 125356808634426) (lf 46731190509573) (lf 46731190509573)) (lf 1499191) (lf 53332555816989) (lf 3260687)) (node (lf 120409073868947) (lf 516151) (lf 6913040483) (lf 3473749)) (node (lf 29140078370853) (lf 8560262142083443769540) (lf 130857723322538) (lf 3539327))) (node (node (node (lf 6198790635083801870468) (lf 102266124582956) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709974640019669132) (lf 53332287348821) (lf 8389615675)) (node (node (lf 99516339626117) (lf 16912449603) (lf 99516339626117) (lf 99516339626117)) (lf 434201) (lf 139103322218715) (lf 3326245)) (node (lf 121508719730837) (lf 499745) (lf 129757943210180) (lf 3490145)) (node (lf 95119098552453) (lf 1794243) (lf 139104127639781) (lf 14228185172))) (node (node (node (lf 9961593105864873607174) (lf 13087703092) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 66526963769417) (lf 140754468831420)) (node (node (lf 100615985488019) (lf 15034081376) (lf 100615985488019) (lf 100615985488019)) (lf 104466155389082) (lf 9298154428528259072156) (lf 3309881)) (node (lf 10671579287) (lf 55531042021381) (lf 57731273498665) (lf 3408241)) (node (lf 127004935774371) (lf 15906611405) (lf 131407344681134) (lf 100065759117336)))) (node (node (node (node (lf 10000343173) (lf 109961632350236) (lf 10000343173) (lf 10000343173)) (lf 1400875) (lf 5839167571) (lf 811059)) (node (node (lf 1543675923) (lf 125356540198966) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 9150593986187843240136) (lf 3350935)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 139100906021037) (lf 141302345490641) (lf 3162443)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 136904835899593) (lf 3391869))) (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 59926672416811) (lf 120960574849172) (lf 1892567)) (node (node (lf 86321931657363) (lf 13423370312) (lf 86321931657363) (lf 86321931657363)) (lf 105015642742935) (lf 53332555767885) (lf 3211543)) (node (lf 51129505521691) (lf 4228341807) (lf 6913024035) (lf 3408215)) (node (lf 55528894341157) (lf 8560262142083443769480) (lf 7315742765) (lf 11274616839))) (node (node (node (lf 24740957921293) (lf 11543371820) (lf 24740957921293) (lf 24740957921293)) (lf 3154468903) (lf 53332287348809) (lf 8255266875)) (node (node (lf 7822230220957683957892) (lf 116561655005256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 991257) (lf 139103053766813) (lf 3309863)) (node (lf 8117414157133615890572) (lf 581699) (lf 1062977070777794724) (lf 3391845)) (node (lf 125905424130181) (lf 1679437) (lf 139104127590573) (lf 15033491552))) (node (node (node (lf 1695903) (lf 116560312827956) (lf 1695903) (lf 1695903)) (lf 401455) (lf 103972048137830297449857048) (lf 7449862207)) (node (node (lf 13745439023113) (lf 15436734566) (lf 13745439023113) (lf 13745439023113)) (lf 4094124061) (lf 6510338135) (lf 3350935)) (node (lf 1318945) (lf 125907840344261) (lf 66527500755017) (lf 3506545)) (node (lf 6715398561535624495238) (lf 909391) (lf 7449944145) (lf 109961363914776))))) (node (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 2751782921) (lf 1712209) (lf 1657385143260282928)) (node (node (lf 5435957257) (lf 136351522422836) (lf 5435957257) (lf 5435957257)) (lf 401449) (lf 136903762043033) (lf 141304224751841)) (node (node (lf 84122774184073) (lf 117661971955796) (lf 84122774184073) (lf 84122774184073)) (lf 4094074925) (lf 1008928926708908190) (lf 3506497)) (node (lf 2214830097) (lf 125908377182341) (lf 7047258153) (lf 3252619))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318601250) (lf 1744981) (lf 8121131093)) (node (node (lf 10403094675) (lf 13087752250) (lf 10403094675) (lf 10403094675)) (lf 93091568025196665124454420) (lf 104576584825608357357961242) (lf 3383707)) (node (node (lf 10404368998033204142098) (lf 136354743648356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905906333) (lf 141302345375905) (lf 3342667)) (node (lf 3422904355) (lf 99135754527527676485877828) (lf 1117020816129196200) (lf 3539325))) (node (node (node (lf 92919001325701) (lf 123156577386536) (lf 92919001325701) (lf 92919001325701)) (lf 90673421238059478307602444) (lf 12617996333166656897046) (lf 17249018089)) (node (node (lf 117110136283283) (lf 15033983072) (lf 117110136283283) (lf 117110136283283)) (lf 450613) (lf 68725987057693) (lf 3277083)) (node (lf 85837127663781805736230924) (lf 105015844126878) (lf 107598382910851810972958756) (lf 3359067)) (node (lf 95119098552483) (lf 876623) (lf 7315693645) (lf 12214255623))) (node (node (node (lf 95118293049477) (lf 125355869110316) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 66526426882073) (lf 14020088513050138345532)) (node (node (lf 47832447049751) (lf 136352864600136) (lf 47832447049751) (lf 47832447049751)) (lf 94905178124558541550665754) (lf 123709890863261) (lf 3457325)) (node (lf 6375596059) (lf 1613893) (lf 13208337187768711561254) (lf 3359079)) (node (lf 1368103) (lf 7315497029) (lf 1957999) (lf 16643981319)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 128104984289445) (lf 6510223433) (lf 958563)) (node (node (lf 11879456905) (lf 13087719478) (lf 11879456905) (lf 11879456905)) (lf 97318390276241) (lf 136903762026697) (lf 3187075)) (node (node (lf 119307280490633) (lf 136353669906516) (lf 119307280490633) (lf 119307280490633)) (lf 8389107757) (lf 53332690018385) (lf 3227973)) (node (lf 6509830169) (lf 1630279) (lf 7047028777) (lf 3449251))) (node (node (node (lf 188423) (lf 138548935098396) (lf 188423) (lf 188423)) (lf 129205167038635) (lf 102762974708232082422267924) (lf 8389566517)) (node (node (lf 46731190509587) (lf 116560715481146) (lf 46731190509587) (lf 46731190509587)) (lf 12148048020) (lf 1810525) (lf 3162383)) (node (node (lf 102814874558611) (lf 138555109113976) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 9445746397716005126304) (lf 3375445)) (node (lf 93469629776035) (lf 99135754527527676485861384) (lf 7181459499) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 138549740404776) (lf 110511187435657) (lf 110511187435657)) (lf 130303739076749) (lf 14430036119) (lf 1024123)) (node (node (lf 99516071190661) (lf 15436636262) (lf 99516071190661) (lf 99516071190661)) (lf 991287) (lf 105180088500219139439820828) (lf 3522845)) (node (lf 121506572230805) (lf 516145) (lf 130307766132933) (lf 3375457)) (node (lf 125905692565667) (lf 1925325) (lf 7315497005) (lf 1597575))) (node (node (node (lf 647185) (lf 100067638165556) (lf 647185) (lf 647185)) (lf 12819226795) (lf 66526426865737) (lf 141304224522429)) (node (node (lf 118207768879251) (lf 14362001487) (lf 118207768879251) (lf 118207768879251)) (lf 104466222637226) (lf 139103053717661) (lf 3522869)) (node (lf 10805829783) (lf 46734143692805) (lf 7047274597) (lf 3506535)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 909359) (lf 92369177608216)))) (node (node (node (node (lf 873787397950718084) (lf 100066027552796) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044928033423917192) (lf 101553310987325458780586000) (lf 1007699)) (node (node (lf 14027202705) (lf 116560447045686) (lf 14027202705) (lf 14027202705)) (lf 3557187603) (lf 123709622395033) (lf 3285391)) (node (node (lf 972861642219094152) (lf 126458199326806) (lf 972861642219094152) (lf 972861642219094152)) (lf 103916399665309) (lf 12986944728738600452128) (lf 3424585)) (node (lf 123705863954585) (lf 98531217821735768159698950) (lf 128108608659625) (lf 3187075))) (node (node (node (lf 1237127) (lf 102265856147496) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 120960776315076) (lf 2040039)) (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (lf 3691405351) (lf 68725718605909) (lf 3293455)) (node (lf 981871590655615122) (lf 516143) (lf 7181475939) (lf 3490133)) (node (lf 55528357437477) (lf 7969930299079227113608) (lf 1941613) (lf 10200743943))) (node (node (node (lf 7379382255801213173892) (lf 11543273516) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488437388) (lf 48934106603593) (lf 1007723)) (node (node (lf 117108525670533) (lf 16913031292) (lf 117108525670533) (lf 117108525670533)) (lf 991285) (lf 123709890977949) (lf 3211559)) (node (lf 6936696433977169445004) (lf 401441) (lf 129757943210148) (lf 3514795)) (node (lf 125905692598437) (lf 1925315) (lf 130307900350637) (lf 14362001415))) (node (node (node (lf 1302673) (lf 109963242962996) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 53332287234073) (lf 140754468700348)) (node (node (lf 7895918115861830975622) (lf 15301640271) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 1826911) (lf 3359035)) (node (lf 12819095707) (lf 97926090784102505085681668) (lf 8121032807) (lf 3441009)) (node (lf 100617059377319) (lf 663631) (lf 131407076245678) (lf 102264782405656)))) (node (node (node (node (lf 11074084997) (lf 10469629980) (lf 11074084997) (lf 11074084997)) (lf 32438747504683) (lf 6107603027) (lf 679987)) (node (node (lf 1812111379) (lf 126456051843126) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 9150593986187843141784) (lf 3416479)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021021) (lf 141302345474265) (lf 3195211)) (node (lf 1008894837821505680) (lf 8486466157489704943750) (lf 136904835899561) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 11274936360) (lf 40134926016521) (lf 40134926016521)) (lf 59926672416805) (lf 990910679573102740) (lf 1892535)) (node (node (lf 99516071190675) (lf 1695939) (lf 99516071190675) (lf 99516071190675)) (lf 12819292327) (lf 68725987057749) (lf 3277079)) (node (lf 51129237069845) (lf 4228309039) (lf 1876069) (lf 3424599)) (node (lf 55528357404677) (lf 8560262142083443753096) (lf 68726792478821) (lf 11275395112))) (node (node (node (lf 24740957888517) (lf 13892943916) (lf 24740957888517) (lf 24740957888517)) (lf 7449468967) (lf 66526963769431) (lf 2072701)) (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 8120508441) (lf 123709890928845) (lf 3326247)) (node (lf 1302559) (lf 680003) (lf 1892455) (lf 3424613)) (node (lf 99517413499013) (lf 5436448837) (lf 130307497500845) (lf 15301640199))) (node (node (node (lf 1695919) (lf 117659824472116) (lf 1695919) (lf 1695919)) (lf 3288703017) (lf 123709622509781) (lf 210014909087838)) (node (node (lf 1677910037) (lf 16643981391) (lf 1677910037) (lf 1677910037)) (lf 8389107771) (lf 6510338079) (lf 3375425)) (node (lf 2214846493) (lf 125908377215173) (lf 66527500754985) (lf 3359091)) (node (lf 8486285992611741450374) (lf 1712335) (lf 7449747505) (lf 10201194520))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21c1d34a5f83ce07ec4958a5d8a6a159252dc65b05c9296644381b9124d295e3d087338f1e1cca4e8c16f13a129560658a3694a70b3c320883494a328fc5158080947f08ac51f4a4f8c722112526c37f0aa9292e20f84b7086129262f68602948f04bc0554a459376182a521c5d10dcd1c7e38f83c89483193c3314a3f86860bba51ec2f71477032c1564a3983b60aba51bc325055928d616b88769467071c1094a318d1a19da517c22d05e528b62778438945704b41a282f0945313f43414a2785ae2052512c28d01010536177814d05e9288e0fb8343058928862d18a0e943f030c156493b91a61fa4316893b064a24ba50ec2d70fe5286e3418a19930a1e6a50bc2190352086a50ac931142718ec3fa4a11860e0c2c4364a0f89361932506c49703360462505c8870c6a243a4f6c9ed10fa18c44414a098396085a503c03b13a928162ee855694070b5c4194a01839a27da366c79f0d9927fe16787f493fb12bc33949fb87e60fc433949f983f6085a4fbc323055527d631d82c70fe927ce24a89a693e312644d349ef858e22821bec9bf07760ef41be841a93db18cc31a890a93d718ec44d49e98c76279e163889693cb084c13281ae93c702fc157469f8d3e27863c5864493bf193c2e8866293bb0b3c44b49db859e226a4ecc6550cc9275e22989b30db5275631b8639073d274e31b888493a3149c0cf46e7848e1b9c33149cf8ef61e8a4e6c1f30425272e29a85710a91272600b89c786c60d941dd49c58ec21dec39a49c383e60b124e0c26902e202024dfc3ff08020ef2367c6a50d9d1b9e3d1877b0dcd26f61bf855893771dd43aec79f0eb926e60e482aa936f0ef41dd83ed07191a863508752936b11644d9c41d085d10ce260846b086526c624881188d8b1e6436246e58f3e1b924c3c0bf05591cc64c38730935f177433a49ad8922030408b46e18f321b824d5c1d310cd23064608016935321dc0ed88e2934f1a1c32649a58936124448749a38faa23b4040475f8f1e1d7a453c8a70f9a005a378c0d30922045a36dc49b090a2462325c5a103b6085a2a9c7710db5095e37882570aa6237431888e30c96263c4d0c59f0c99192e2a988dd0c5a23a431888e3117a18ec3258891059620f40ed8557055e15642ed80270711267e3b58358933b19fc4cdc9850e9d25e606982ac8aa725e42a9495180ea0f2435887990e3d154e37885530fa222f4165883d12a20aba4ccc4e30871260624589968f5313bc33b4553818e0abc00388bd130223a42a984eb0c76224416587a9107a1ff40ed8493071610ea2a9c0c7130223a4157800704ae22f421e855307160fcc3394553887a154c339499789c210e24c0c0c7055e18ac4cb88e284af095c47486230c5618bc47388e310ee26044cbc1db107a18ec16588908eab1d5c3aa498b8a2a1e744c3c79f0ea1260612b88e90c46239c31688dd0c5e21dc157897981a61ea43fe496f8ece1dd24b4c9850ee51a9e06382ac84af095c3fe86a705ba239a353c96f04ae1ff4353859f13011a9e12b87fd0d4e21dc4b7896903b626024b4c96f0d4e25d443b47a98c7625c23b5c9690f511a9e12b82d50ff9095e12b86a710ee18a447383350de318ec44846cb8f1e1daa353c25712de1f4445e86cb017e25e435382aa8d970ab4353c319066622a212bc6a704ae2382353c68711ce189c31488dd10ee034c270866b891a10e212bc2570cd621dc35388e70c4e2374069848113151a9e31c82568cd718a431c88e6854b1a94378425792de183446f84fd0d061ea435386cb0dfe261c43b86290c6a239c46e8493132e10e4257866f0cd613bc40e830903160d6413b8283050e0a9442d883d028e075c02d8256932f033440e830903160d64141828710b620f44cac5dd03ae26362cf8556930f237c30684fd0d061ebc350873f0f5a1a7c37c87a90d4e1d3c285896f0c221a344c688dd08aa111c06f8987019620744c9c4c11323062c28a498f859620f24c6c49301a6262e21c89898cde0ab24c3c6130c1a1f4445e82ad055e0bdc18c8979115202ac08e82e6930b1eac3d4496f91c61894473868711c218c446e863310ee184430688bd130a1ff431b86390c76239446f88910bda118427e80e3066a25bc34049858926034c21c843b0cde13ac1c580290565260e3b5878f0f5d260616c883c92ff1e3c3c6497d8d2a1e224bdc5ed0c0925e60e881e3002d25de163887692eb155c4b9c66d055525c6166889092df111c4b6c7af12d71e3c39f49698f561bfa4b3c46711bd1bbe35286ee8eff1884332877f0f561e6a4b2c0c10871258e265866492c3067404046a98efe1882021c07500861abc3cb86a88d731c4c34ec0750d3a1ae24afc4c70a291cde0d682028d471a8c39b495d8e021d9e3cf879c8d2b1eac3b341e5800e00440f2469380061a54349495b8ef61d82384c6a50e1125663cf873092af000c1e486930f0e1c824aac79d0f3e1e2a4a9c1d3055525460e481d9002d253e45488b5115e0db4214494d835608dc1ebc3d7002d10ae21586110865252e25a84f90a2925264a4845f08ea237a4a4c91308c623824a3c45f08f220124a2c90708be24224a1c37f086d250644c845f113524fe2c18577124924f62c1889c92770aac15680bf019e072400b4939858e24de1678886926b1f24499c2cf0fd124c616382cd0fe5) (q (ReplayFast.packedGroup 6 0x1dac54e4ae58eba1dd44bd4ad5882210244ea4ac98982062c28d4a9d8bda1a02528c7170eed281e29a85668047008c0ae48c18016230245fc00b117d275627d84ff12a1259e00a801300161dea46bc0d501861e0a469c5c91501233e0e682aa9197287c00b48c7881a2542462c9850d01230600a8013114d22fe00a80130f051ae6215851b06ce101c1df439787f21ae41cb48bd8506182a42cc2cb059a1fba17dc85910260bec40c488f8ab2155c43ac3f30711216617e830d10a920ee0ba80a901f1206e13e85bb12a11fee34e874c8fcb0a3c1468ad48fc308b40e381f3035d1f6606080ed0f7e044c511804d01011f56162863f05de08b40ff47d3825e0bc23e8c7d112ce1ff23e8c46308f620121cec4510c7a0e723e7c12d068a0bb23e0c5390d511efe0758133015504d609a83d48f770d8c21e47b9863629423d5c62315851e7e2008a06802f1f7400b47878fd61e1a3c2c7b90f091e0e3f487828f031f243c0477b8f8a1dea3ccc7d511811de63ec87788edb1f943b647578f761d5a3a5c7e10e951d1e3df87468e8b1f043a247438fa21d0a1edc7d307b50d9601d83648f1f10044ea473780721cda1cfc401073d0e6e200839a873b10041ce46fd8fa61bf21cbc3f9072d0e561fc839487270fe41c9439786ba0e5a1cac35d07290e4e1ae839287b71f3c1ed4015802a0f6a005c00b07b5004e00983da802f231c00b478791ae005a3c2c7fb002d1e0e46980168f03223c00b477b90ea005a3bcc8c5002d1db646780168eaf206c00b474b9196005a3a3c83b002d1d1642c80168e8722f400b46fd917e005a1eac3d5002d0d961b28016879b0f3400b436386c6005a34dc6fd0d351b7e37e86de8dab1bf436a46c98dfa1b2235dc6fd0d750f263a583c880eb1d2c03a40038e96000a356c74b0d591c7e3c387448db31e1c36c47118f0e1c42385c7990e3d1a463cc869084c71c2c13146e98e161ba235bc78f0d6d1c5e3c787168d671e7c35947298eae1d0a38dc7570e350fae3bd83ea8e4b1dec3bc47198ef61db2375c77b0e31129e3d584a68c431e1431046b78f061882359c7810c41129e3a384a687d71ca41f543c98e4a0f22131c6eb04c501d635b80748d331acc03a40038d32000a34dc69b00052a5e22e8ac894d718ac53549d786c22a5a4e3c631153924ee313893a936f271c4db404393ae2692016c02d00852b8e22d8ae29587117c3224a818c622a0255fc6251559281e1b28a068867189c21943018c5e0c02531c195157d276631789d88e3b124438e49d18ae2298a04ac09513a1292e3168a4a936b189c4da464b80a6192a4e5c625139507b601881ec81d300bc07441ef806207ba1bcc35b06f114161fd850486ef0d6c1bb4041805a01021cbc033072d0e560198394872700cc1c9441787ee105a4eac36513a90e261b1838880b300d402c4055806a015202bc03500ad106e1ff841a81ef00dc07b40f9806e03e239bc26d0e6d080601c820083ff00e40ff41fd807207f2101c0390405251656189448a0f100c283438b86c60e2a2fac4050be917de20285f68a13100c284439f86ca0e7a1cdc36507350e761b2839c821b00d40864a6d829e29b2570c40307fe2b8252ec5ed14b92b8e20e80e3088d2a661cc8a988d6b1ad403a46918d22000a022c04504251be637c879f0f592b8629588f495bf0b9c37dc70b0df51bde3d586f69383024c4e046a98f561aa256ec22d05dd2b6e4c2878895b31164239880494af295c3324ad781e6114256ac08115a700dc01c82c495a325543304acf8aee1912566c13705e12b2e281850112a12b2628983a308892b1e2f688b68ee3193c33244f587960f4427a46b58ee21ad2562c46b08e6201a561c46b08b2244a560c8b309fa22c21c6c36307192afe05e8abd81d604523cec41d08591a7e34f879c9577014c08c457f8afe16442be884a8aff20f42bf88e495731cec3c44099809a026255bc41d08912ad60e3822d04a12ace11681ae86030a4c18082a689f3108c27c84449563193c3414aaf80ca06640ae470f8f0e1c3a556c5830c891e363c6878f0eed1aae3c386aa9557126c2d18aa980a60efa39fc57907220e9c222873b0e291a86350873e821b023400e810d00ad2a9e32a84c70cc91c9e39383c8954b0c541584aa38b6e19e2550c4110759276618089d8953f1d842a24a9d883a115c1b6842f138a150a54dc49b0b462a6602983ba952f14ec29e8956952b18b425f842c9527185c2164a8386da2a0a548c3210555295e52b842c951f198c4b7860a939f0e442b34761939e1d82361c62b0b8a198a360c78f0d811a9635286c28d631ac403a4a8d87221e5e29a85628e57036415646af80ea1cac3cb86ae95171c241ac4a8984ca08e2543c40f0a352a160bb81388e431c841e44a838a6a150a540c36d0b0a153253ec4c108d229f253fc36d136529f61b6842a94f7075c2ab4a798b2e155a391c7490d2f0f2434b872294ef0e0c2ac4961832e258250dc6550676286c3314a758b2e0852539c63f0c82243422c891693bf18ac4ef4a7189b210f2537c5ed09fa182422287730e771eac39d4a6d814e12ac09b4a6b8b06171432289550cc529a62cf81dd042d16561bf85950ab1299e068843a8e3b01241c083ba8d1f1a3c38e83c894cb17b427e868494c7189429a854494c3107422340878756) (ReplayFast.packedGroup 6 0x1112592c3a70ac61a5438a4b1f81be0462571c65912a127f62f688b311622b0453283910f661ec43948719088a271e30d8562938b034421d8021022d231e1c08a66882b1054463495b83a627da193cb65106e03f4459863b0c6e18e444588b711622b0419a8a650f661ca4193895b11510c9e31b88b701fa22cc2078579064d256e2d18a210c9a1fdc2478ae3115d0c9e07e88b30c7222c431b88b70c76222c19a8a650f621c943d987551582256c1418855149216dc33a8673064e12bc40c818b0a2d256e07e88b312b622a42078637116e15e431d8639111622c42f683350c1225a4532495b96ca20dc5108b728e7f103c39f494f8b92181239fc4690a3519c64ac842c89cb158c3b786cb0e521ebc2228617168503f607e849916e503f64d384e50b6e1a1c2b6863911621cfc457867116e222d431b88b701fa2c9445440fd8a6a107416f845701fa0db425785430f97271421446718ce218dc45b467189ca19c439f88af0d0e18e4458856d0b6e2c9445480fd116a167c5b540fd88ae0e4420e82df0a6a0db44e385430eb61d8c39d871b089211141d383ab09ee101c07e852909321fda39fc4e50916138421b89810a9e0fcc0138b250715139634384e5115e138433944e58e7e1a1c31c88b1083a27f42b688b505be22b43e588a5115618dc33988b7095e139426a8535164a253c46088a90e5e1cd42d4836d08ae0e4439d86950dd6256c2a184450ac60e9c04385010a0617cc1f1895093fb109c3438639116210744fe8b1e929f107421382df1152115c4a74b258b462daa58fc63911620b7c4d3863b0c6e114c24c8495111622dc3fb88a9129e038c1c88b250e5d1cfe3438b7116ca20dc2cf855703b6075c19484e90ce50b7e5b788b9163e1fdc39f82df106d2dbe39f8b6a8efb1304207846903161df25b4c39115d52c7e5b486270c5222bc06988708e7f2da439f88b90c4e18a4457887101a60b743fb4a0f963e270a39fcb690e7e167c45a86330c6221c450788ae8e7f1cfc45a8631115e18cc4388b69141f034c5b9473f96d21cfc31d888b16ee22bc31a887103b6155c2ac83f3004e0e245078b6e96ef1cfc31d888b0c9a2da421a84930ab21fdc0ed82c910e11cfe5b48b7710e218bc31a88bb115e1a1c5bc855911660d9c1bf88a90c6e18e445b873f11612de601281cb114e030416a87f696ef2da4308860d03b60aac5bb88bb0c5a22bc06987f70ab20dfc31d88a90c6e18e444588b71162038c1c88465089225ac3d7833515392dde336855696eb1ca43b74b6996d222bc31888b50c6a21c431388b914722daa5b8c6770cea13545b84b6d83b20724453477d8a361df43054b6996d222e45b6843b09262dce3fb863b16e92db65b488b916da22d431588bb0c6621c45b9848f087218ec4458989059620da4c4c5a3131219325b9cb7316d218dc45c4b7396d222e45b688b50c5622ec4c088b70c7222c445483671166110439fc45d116222cc308840f15821cfa5b6cb6911722db45b94b75859a222a5b9c871058e18ec4454b71915a17542ed88c096db2db41574b6f859a1fda5b6cb691172076c5b5cb65106d2da631488710c4a22d416d8a39106d2d9e16d883696cb18ec165888a96c7222c32a88a296c30c2c17f88708f830bfc3e04b5f82fa046a5aec3590c161c94382495d850617341ac895d0cc52d6e0ed855896b309b40d6823696af0e4427e85630a321d543b74b5583a60c541554b5386ce0eda5a8c4f70a612d3e27180cd08712d3621b84391697009c1c54957884610944ab4b49846a06ba30fc61f08892d1e33f89690c0525be520896f0c091f0617b830b061e0c44438885510320aac0e687c105592d164ad87a30cc52d0e27e867e9683198c4b78602967f11a42158b0d06d2254259ec5d115f516ae17380a105ca0b9c2d581270d921c9a4cec99d0a2526ce4098a1f0e891e7640b80d50f0114be22d89b28a5b116c3ce43b38a5e0ecc2964b3b8ece199259cc7a10e6610a259bc421085d2cd614e84210d652cce32a830512c52cc629b8542965f1c8429c8692965b171445a4b2b8d8a049a391c82706422192267c723099d05960b282e696530d7c1ad84288fbf23dc46487df12a12c9e2f48562964b1cec2244b238c861a22357c6af082d2bce16f88028683101c295433f86820cfc35847c18186035445344d185b62bca250c4a1085a1a5c268470d818603543c2468f87ee0ff4304437986460c94409429b8e4e1a3c34d870d05361f041bc4b2187ee0fec28c4749881a12f42894697885a0f9421744d18d2e1d2426845ad8b5a19fa58fc32f15392c761af835b085d2c6e2ee86788943107c250842c82c7142c346416182c2058c3414b1987fa0fec33f433d8cb60cf42f7868095e72bcc426863b10b220d235bc6b70f5d2c5e2db8672962b0ccc3414b1386662bba588c10108912c2e16c880e95e72bcc5854b0f8bda19fa586c41f096210b2585c2d910192c262f68aef160f25a43024b05930a2bf2581c33706721a62580c22512a12bfe43f8afd8cb60ccc514496790f6259a57dc1b70a892be605280f695ef225400a800b00261e0257ac75d0a892bce42c8af2937726ec302477d8eaa1df2579c2d914252bc632d8a288b27164c2ab4aef8cb62a72576ca291131081e10383aa95d719fc4b6844495d312c425e872695cf))) (q (ReplayFast.packedGroup 6 0x1d6618b82ac892b132c52b445b859a116c3ac82f709292b9e5738358892b0b342d1863b0c6e226c44f8495134e228c5ed85b70b9a17144298b9f11392f6e327862d059a198c5de87a10ade1ccc44e81db055e156405683670a5d1d662d1863b0c6e0aac44d889f0362076c0e98495134e227442988a30c560c3c40d445b8c76116a230c2f7063203f457e8333133d116e27e8461031e116c16688a317ce02cc2608bdb0a2a18343ac8b650d9e0cbc1a58333028603f408e8be986320bc25f3c817064a1e725f2c1d905651e7640b8a1f05560ab40e4879c97c7196c57e8be185321ada5efc351131511860c7846097bb0c3c4ef446188c218b425f8bda94af18b452b4bdb8a2a1d3c3a8873b12b2298407f852c97b30fcc1c64bd58506218a5e9c28310c12da61418868809718ec025481b8b8a2da4599404b9036012c0704bd1887210dc0638362979f1d7c3d089de8097012c0e9881b17970b345e94b85859a22625b1c2cd11352cce31585c51261206e025863b10361fd219fc33f0d6213fc34149318a6a2e1240dc93103a62f3a338c6710a291c7e50b8202867724c43fa404b809618e440287f90f6e1ffc13b85a3042a079c1a98357050627d43f887f30c762d5431b87f501fa27dc15582af1016203c19080ad0c9e2c4c2f687ed0f6a1eb43d882a50d9e1d9c38c833b03e2039c404871f137a132c40146a589fa13045b244cd8c5a2cca25dc5cd10a511f619082b281c30b545ea404b8c76012c2d18277043600f410a81e706a60d5c16a82cd179a2f5415582af015a18dc31d889f111a1f1c44985a3050617b44298b5506460c8407e8b631146205c58987b50f5a1ec435286cf0ece1c6408181f101c2227438f89bd0996225a19dc29906760aea0f8c5350ade1592028c05103e22424230890683e311b422d891280a3200c40384551009012e2d184530c9a09dc10d804b042a00e4028834f06a60d5c4fa8bcb0c7618dc5e68bd5055e02b45e880fd08fa0b342308893112e22543e3888d113e226c32d80d9018e1a1c40b8781114607c41458a9d01021ed43d6815f0d9e1d9c38f84af097613344a18b8b0c56227238fc28b0286199c092881a88fb168c229864d04ee086c0258215007201441d086430ffe1edc4008803018e1e140f8808102be2f64145827d0d161a64285871f08f92f664fb8bce97af0b344514bd5926221ba5e8c63b17a20b344378b5517a70a0c4294bd18fe62d545e7c2830fe12f2e2d18453069e0d4c4fa83570c9a2f3422a845b100e1fcc343880f05062f2c3f88b5501f92f3631d863911320b344024bcb8caa18b422d87f312ba18dc3f882ab10160c8454e87ed0f5a1d9c59949f585aa27d25e4c5a300a6086a363c35f06b610c2028c5a300a2086a32ec6b50d8e2544093865d05cd2f1e18c833311712f1632084fd123105d60ba80f6978711fc4cb450f8f461c943cd89850ade17b4524850f0cfd2f0611881ae977f045400e8118977b193c2f68a4112de1e6c1a788c497770b4c16388349773210c42384551089023e10a808f042d2ede263898a976b193c2e28585160e17ac2f7862b0cc62a3c3cd840b08262614565868297671b2c3d7876f0e52111430b867e89cb0e4422e84fd09ca185430d8aea83fb07f431f81fe976324042ea85db117d09c61378271035d19460e882aa86070c0c17345bf8ca216fc3314baf885e186c2a14bad896a13ec28a4bab81e60e72597c537165d2a7e54f89de975303c408c416f823605bc08b4ba781fa0b5c45c497d92fa15a25d2c27704312e8e32885c30cc52e862b78b2c97330a2c40dc5cb10352e0e1b3843696cb1a0c4cd8514933303644cc4b07960e1a02596ca9d0bda2c1a563c0cd087d03f607e88bb05be2d9441b8b830ada166459688b70c9e2b1c5cc866312de1e6c1a78b7e970718ec44580fd11760b7c32782c70f820cd4438863717422e0c45b473d8ca613e439e8664974316dc2e685c510aa22d45cfc1d30aad2cb607e88bb0b3e2cb2563c599158d2e76332866307d212cc3904b9b8ed225642144b9981fa1f0445d4b978b8a15325bcc5ed16f11cf63b3873c972b1c6439a4b93895e10b25b4c75f16d12e46056811a96d31e845204423884614042f68b68971f0cdc5c6c33912a12e2e13e881b12a219443314b898bde17ac4a8498b931619925c3c01d004a085a010c0210052085a5c2c56f0a892e0e5208b818f362dfe4c28a9c96fb079c2b446718ce21d42547c5c50b0a2a3a5bbc7671481294601f841316ee29443044b7b8bda0cdc0f48b79953a260c2b4409d813a03a25bbc57907220eb25b9c755152e10a2350c6a108891e5e2b785ed0f2d29762b78a5c96e3034c0f082ae951b17b45464ad195a219125b7c4c70ee12d5e06982ae93fb17b44b749758ab2155c2ed83888f9b103c28c478f953a18542b143278bfe105432b868081fb0c9c07e87cd0c7618dc31c878f0c8e19244ba888b116e2b044fe82cb059a0cd416385ed0d0a22a441b87f710e21ec40298b710e4a0ef442a840705061822537cb7110a927f645888b316de11741a885791166103c2f688b113fa0e445ab834f0c3629ba5b8c9f703be28041918987114d2dbe45888b308ba27f24bac56d064e18ec31b888b116e0b2c163856f106e21c445a81db12e91cc6398842895c7195c5714b6b883a) (q (ReplayFast.packedGroup 6 0x30c63278287165930be2808682985b21245d0884a9857073c2eb8254985326143278a9c8bbf193c514410182021fca2ebc5d70bbd1ee6423824f8596226a032c22d001e28bc18d806900ca005417981770f720d241388273049e16d2613c98514c930962f085d90029177e2ef80149847211c41e88450b26212a610ca9d11092bb6576889a983f20cc424884f10960c2c40d4c1d84d20d222c3cc1d0b0e15ec4924c1d909215bc4254bf184e20d225e2c84705a622025c5c38101ae10ea550c67507ea19da01fc03f15412cfe002800f0e8528be18d8131145d2bde32c84fb0cfe17e4289495592aa277a568c4bf08d62b42276c4ed09b62bda559c5b305dd2a5e19a889c92bb131c0c584fd08ba2d923ecc4cb083a115c52b475981961d62388c1c71565163e09884ac864f0fdc19344a1963a1282144c2890b1d1016187895c872b00343ec4261880210142b54169897e18b432786650f3626145a184550e76107427e84450f421ccc21487a50eaa2a5c514826114c205a41fe802f0a2a144c04486990e2217b41ca429b86b60a6a528c28b17151b1e3638b3e89430fec250458f8b1e294256ac3fb15a92ebe3188bae97130ff45c4441587ee1052547c62b151d2b2e1fd8aca93ab0fec4ea46678c56199a4bac00912e9108e32c842292af0d7c4ab44d1840a1342553c305154d2a362b78a8c967b18ac59e4045851e01122dfc62b0b7d2d3e2b98bf081ff03ec07f4b2788b229821cbc033072d23062468b4e917f18ec5e2470d81961c3245cc8ad11811efe48088be873f03043df403b80760e7a389c0fd11711a6e2db83670ab50e4e20f84210d361c4c3938393164d306e25485089507029408c47cb86da19d433b85b7095e1f2c5414c198a6a18c420e839108ae0db42b38b95972a10ba60bc053136d305622b8391083a18c429a857306da15243ad87630e761c6c3518449075610bc06f803d015a045a534c04714d2086c1338202982726dc608c0cf181f07641574c0d85461522604c115011b023402c4bff8b3a26f25fbc22f05e50156048805497eb0dfc21d409580a6046c1de8095022d2fce03b804d01f20462319c63306e207042a44bd190ee164c43f4bcb91c6164c48a45458a6a15cc2a24b858af20e444e3c73b0d2a271c2244b8385aa04025aec63f125501160ea804482eb19040ba410182022c9616e88869313035c062877a92e3175433a439b80760e6a43ac08f00ae085a080c63b02011e763aa87cc88e318cc0de85c91261040607d80e081ff012c070897108e218dc5fb843517fe03fc5b18593131103fe2bc85ed0c722e1454683910ed21dbc3ae87670e361ca407f8bf30f3a122c5c181008f3b12bc2708bd70c9e1714315866082030e4423285350af22c941d584070202112c22484f70c2214a42a184e10b8a2f5a07fc4650c620db407f45938af217b427244358b3e26840ed8a390f3a15642ab843510e911c6070859303b211c45ff859f16230abc3cec0270ab111c60708593009625c423880fd0c6e2c42238c58503b20aac1578319062e036c5eb8c0717e6193c2e2862b0f3a11c45fa87a096232fdc02589710b0a2c4c3d88719151a262631c8b848f3b3024361459381c2012c2c9477d94322bba2c9c971059a1e744c4868b16c62f9c2c98bff0b0a256c5e588530b920c345ae877d06661e0407e876b863226e22c9c2ab05ee19b419183190b262f2c07e8bf716261dac5e8498992e21a1c5eb8989181a2ffc2cf86390c6e2e142ab8bf708ca0e442ac85b70bda15e41b38bbd0c1e18442b1876f0e361ca458883aa981b0b342c285c50c562ef4605479d859a06c40e481db03a61e045ff8bcb10a616142e4879d0efa2d8c3438bd71036302e31b889e8efb0b342858b5d0d160ccc5f380fd0efa0c643538bf2981307644c4465d843e1972603c2cd102d281e2b98a06980b262c3a786110e761112208c4110322146a601c4110a31273e2b98535139d300615c85668f3b0bdc186879c8a5f20041668894867713f45148617088903fe3b4876f12b21ca429780ff156d0386070833a97ff0b3444e4bfd901e0c2c3f94bfb8c9e19fa5fcc95914f92fde166889e97eb1d7c399836d01662eba310c4490e5218825f9c2cd112d2d760c7840f16b92fc63188a8297df1d9c257845a97b710ec21c83f107152bd63ba861515e92cce10a808f052119a65ba84488ccf17145a28b3288b719a430686668097116c025863b01c12f46199818f06b128562e68a4082eb02a40ba4607866e17cc340445b809628521f7c5b70c0d01461f7841a809718e422d88050096168c5e8880f13e6201c27e8bdb055a2fac40489b90e1a1fb40568807100a0aac0ec8785018e200c028841d17db18c4338c18b098219c25f5c1db05552f6e192846103161fb25e8c45b0096168c327863b0fea18dc19a880b153a1eb43b38ba11012076c2ab8bd1055616dc40182f70c5a29025d0c64f0b8a2e825e8c1db13792f3622a84bf0c5a13f432787a10ea61ebc33085130bf22d0a4c4c2f70555123e06a8be488b7012c2d182cd08b62f3431d8637112e227c2f6848f0c9a26244de82ab055e227417b80d90ade205c0c28b9f11461a1c230889a973f18ac2e2896e9313123c3e481b1039207640ed8bd10f02227406386a713120bdc451881b8c56206a22dc45b1799) (ReplayFast.packedGroup 6 0x70c482846707a60f2c4ad8451115a0c6433c84cd8556076c2f144518f122614228413185ae21ec3c4898502620b3c44a88ad08a32c4c31f88fc826304c442f8b5508cd04c611d81c3120a0c64233807f00fa0f4c09882ad046e29b417944018db22c0a1e8c4010806114423f868c84c3119c2cd82608403037c162417b88ce10041ff85a102f5070e0e1885f050629141e888f9040223f4198c56f186d080626686371201070e522898d08ce13344808201112a0f4447c862b0b8a2d5445683310caa198c3cd89850bc9000e00186d30385179631b8a9d11f91336522896e87a3119c4208201112a0f44233898d03b6080444a865f0c6e0abc47e864f066a2a742f282ab0f5a2d541908767115a208426688ed01a614ba2f2c63708ce167c03f83d30796179459983f50405291623388418f820c2c187887b16aa217a233c467108125be10088b9859e22521e8c2cf12010986233884103f60982100c3d307a20f2c10088b908ce21044c6863b0c7e2d5448088fd10be188c2bb84f58bda13a614185cd12dd08064c6846710820b8c27488f903b60abc31d863f120223f4311857716261ebc4bf84f50c8a080440046fd85ba2402274c2e30c9e263431585c50cc61e844bf8a451202160c16e880109ea2634327863f055e13a447e44f588ce210432f807f00fa033c06580bf01a613d437e81f315420d1c1624aa1821204140798ae10f5623c2522c62b0c9e1714331879b130a25ec58988fc945f0e4422249bf8c7624024c6c87b05ae0b1c480863b112925ee233884103f616641304931864228ea462c8c511e1233e2578aa282eb05d4162446788ce0b6c48048c58802100c56b47cf81a610ea324c617161d191e4cf8aee8bef02b415745b5883a13f4338458f819e0aca274c1b10ccd119e31d82cb11290fce06f844a871b0d541a58b6485930e4446d42b180fe01f41e982ef05e208dc53681ab056109ce18c82ac84e30784552420188ce080211ac30b1481080632088f0835b014c4df417b86fe0ed2098c2d70ed621ea028c8c50f9e18dc31d805110f60b1c44a40518c7604c402881cb07ea09c42ed85d5069200540bd84dd0b1d04c6125831f05e20bbc09881ab035a08d411880151542191c599405184961e7c31c863b063e13a43e78009065e09cc33c86770b6e191c3248051086e10e41b383f3019a178c11a82f3025a0d2413881b1149225ec2f685350ade17dc2a3860d040101462db8051119e2634517405197b20ed44db809100a109ce139832f049618e431d831f09d21f3c00484ef09e213744f6838d002a08d417985b5025a16dc1a4807904e201440d88a49148a2aac2fb888510160b2444f45f78bda24c42b7875b0ebe26143bb86850c0a0a0c5ea84fd10c913a634384e90ced09ce13985f69493220c163889c948b28bc2b785ed148a0a0c5e9885b169e1d7c3bb8865081e2922522c56f0c0a1dd43ae8a450e2221845a7885a948b21f45a78876945f21a44428b69121a247c47281bd150228962c2840f148926362f6898d110221944ddc2830e2126362f68bd113761c444c6886293770a0c5ea898d8b26216a4bdc88505aa202a467c92517962472462c7cf0c6e2414496824b111221b414185ed0e2224a40e5859f0aae15641f985e5169207cc12847118b921c423e7c31713711c46238856f13750fd60e5898c84ab11c43af87770ade094e2e4828312f5094616388a284970c6c03287110c7e30e412588cf0be9092e41a8833039a3112116c835059e21320dcc93710dd056e572893080cb0c6c032832f15b9019618d8065045a056c3e78a2507ea28bc61588cf0cbe06e460f824b0b8a0b4c44141b9863606c4128827703722c2a125c5870cbe30c460f4201918a1d6a0adc24b07ea0c6c0078a2f045a0194615820104a62ad44e08bf1038e289412a812d02b52fc6129831b00ca28bc1168c2b07ea080418d8c2c956b2ad4616425384020fd432f831b145e08b40328c2b05da04b45128835066a2c2c62182508403081418d822d00ca17d40e68251035e099c100424b863628bc1168065002a2b7412582530b6a09a42fb824b045a0c6c179812d0c7e3072125ca2f0636019411682f3025a289456e8c2b07ea092c616863f187220cc0e68bf0988b216406582b2985b197c6168c438362073460f4c2d865e08b41288b0b84ee30b2125c3f5145e16dc18d8065045a0bcc0968a2515ba0cbc615824b0b0e2c2c1558c30837306e41698ba1110506e649281b911092c2e18d8065045a28bc179812d144a30ac125858707ea16dc56e832f039a30c2125c31b045a019461c863f04962c2c128424b84960b2c155886e987318fc3888bba984b0c2c0b44c1d845a019418d8253183a2b72585c1cd0beb0b4c61c43f5863601945178c43184a08b41fa8251039a2ad42fa43f5863628bc1168065188630941258b0b109e289409682f282b70fd40ad4b0b85a6222455280cb161517d62fa884e9887310c18d8065045a09540e3884f039a17d6169888884d709ac2fa4c43863619e418d822d00ca094c177826905e605dc2748675069218ec3464c41910e30fe169884c987b0b6c61dc2d3110d30e6165886e80cb0c6c0328adc8e2307d43884a039406213261bc5ed173d28960078ab5051e289261ac2d3109130ce49385c5125d30c661882d31109)))) (q (q (ReplayFast.packedGroup 6 0x2f163d987af0e5225fc22286110c89060e01f8409084e060c427864113f60bfc18888370eb220420c1c627007e10242298a551022062c2608641108a13f420e85150ce21d3c0568985055a2bf418c8836807f18ec204863f08a62f1462b8c2309fa0b6c495892f134a243c32788e701a616042728391055a17c42f982f7007e313c0c584c7180a257a01fc2f70fce234447f84fd062e0c84389886b06662bf413f87b50f5a1ecc38487670e361ca41ac803f09f211140c189510c22130c3b84c5985ee25e417b8911062228ec4114c23978a308a62bca5518460b6c4878c4f01a6062c55a82ac98ab0bdc15680bf019e034c3cc882314020c344304c2385b62464240890e978b10245e28c2305b624bc629c169062228f44164c2385b6144a5e2c40908a6295416d882d0316144c27e841d156a0ab415580ad154219c40e8873d8c62249a289c641123110265e28ae10c7e308c4438885090e126c5e8434d82d212fc1a641918c9e13f43b8898b0e7a1e940c181910eaa2544204851298a3164c48c4c2395c218fc169884d090e126c6114c4f905a124c4114c4d9232124c483434d95620d3428a4c4b86ba0d7c46184fd0889312641583911039311e01780330895311616b887e988713bc18f8a3098730d0c162826d05dd309e6138788986f17742ad46fd8dfa21c2184c309102530c627e8c2d83160c445db4c2b89fa2c9a60fc58b0c892aae55582ae96171e243c589850ece2d2c5858bdd122a307657e88b498071a04342864f09fa246a5f8c2d711012f663c98bcb8eaa2a1a5e1c0c90ef52efe1ff8212831306246014b9b82fe061c34c4b1b863a2c6a5b5c4fd16d52dce0178033156e1f5a14bc29701d12d5e4128afd10312d2e48d8afd11752c2e4318afd10a92b96582878895c30b5c16d883295bb0b5c3bd4a1194222224187885095af060c28a4ac78b560aba55ac2f7178e0c8c18c886b0e2609fc4cf8afc955701dc0b88113003e0162550c0bf019e1e0a533c2f705591cc627e841d02d220bc474892903161304318836d0e6214524aec64f12b9291e4fb81df039a0ab405f8798948b13f4578896d14c128ce32787d8816f245441484fd016d28264228843102213f4502c635016d27ee42281691085270620e87ad0f6625643948b72937f221c4878a0b016f107405b49af825e055a4c6c0ed148d16ae0e481d90f0505960b285aa92f70abc0ec8bda91fb26e415688fd055525be1d58087008125860238212816f02dc33848db89d6002c00a88da920b07ec1624901870e299a47ec0250f0523e6217803d015a044a3cbc30b0f2e24ba47ac097010123c6077811691db075c50248db80261e12462c199010122e618e8674915b01141478a330f0522562778ac690f707cc504485f80f2067a420c84108aa11a446f4841920e117446e404f809e066408d4821808e2efc08b83ff004a084a400c6f714b51f9625784c70872033441647bf8ece1dc23cbc2f7060e26bc43546fd86120be440c46d3801a00143b645e586162442278c4dd09e21efa2f1c5d50ab514a627585288baf07dc040452f863e0bc2294c0130016005400b4385870e0e141ed8013002a0d8a266c381087d04c632f8309026205ea23dc1e708e70cbc162424b824a254203ec07d0495019603e806488cf01f42eb400b80fa002a009c07d00250e5603e8394880701f43f2401580fa00521ffc07d13810f8603e8960810301f404043d38616228a1e8c309061620ba1e5c437004e10e2158c437087227ec5a540918122025c10c4261804e0eda0d6c38306c505ee17b8307163621aa098c90f105a13bc497407f8a2a0f8428c407d80fa01fc480813111da189c0bd88f508d61914567858b11fa236c13088b882f701fc480846702f615b42bb858b11fa236c130889505a2200424b81ac82f701fc480813111da189c03e817b100211cc322417b80fe240409888ed0c4e01f40bd88db038711bc322417b80fe240409888ed0c4e01f424b82cf0c8a225422c88c4826301fc48081c3120a04c4270817b11b6122416e82d7100221ec069843882f7070c48281310562138403f890107fe100c2c5817b08a611ec231852b100223c41e88105178505ee03f890100fa119c32286250c520b7447c887b05922002098c07f120204c416e8800826301fc480813111e2190445c4131826201fc48088f500fa119c22f8abf11f205ec46d858b079504c603f890100fa119c22981311002124446d8abf0b1623e41e5c6450c5221ec164c1db16ad0ac60e1890507fe100c2708529091a2004098c6fd00ff133409888f500fe18ec297407f83862414343846707fe100c24c807f13e218dc29488db0b3e23f425784e1072223e4476879706da115c20e8631173504c6098863711f904c626684670b26236c025807f88ce168c24d81ac80fb04c448083d3115a0b2447e897b112a070c482846700fe01f41a482c710f62d5418c83cb056219e2164c13112020b24266c63911e10b2616488f5099a22543c48985066a2992164c1c3120a04c4480863911e2133444a85ed0f12261419a86810c2a0b244f8852e859304c448085ed0f121a54233856d0b460b242b144cd826226fa228c31d0cf10f4e09889010cb61e244c283330bc904c616b887b0262114445c43cb8386241418c846707a60f2c5aa84cc88a3) (q (ReplayFast.packedGroup 6 0xd9c0ed85f70855316618c8c4b855a26e4623c0bf019e1de2621c0530922114c16f8ace857f266c4c942698196158408981950bae0afc1344c2b8c9e30b2513c82f125219c40ed85f68d772ac41a5816885bf114c3c48793130a1d5435d8a2705be2d5c57e8993115d289e0658a550ac2044c5a5819515620cbc2eb46bb8f261d543c5876708a61d6416f84f9069a24444118c5916dd0d363c987550f1226144c9834d105d13e618c82ad137202b405f80cf0eae1e6420e867085bf241c4c988248177006c320829f007e18fc22980fb093a109c06982ad055e0bdc0d881c903a607640ed874918460e7c16f83fb09f613f446188df10c61de448a8825013602ac312818b023a19143ca878b0d9e1d744e5854506ce0dac1b885c1087a1c9c25786bb0176050a1cfc91710d2249431286450f121e2c4c2876715fa2f7445b831912590b7e31f803f00360a7c320849d01a60abc0ed8749055a114c1cf86450c4a300c4d4891506322f1457e82de873f006c01f8641093a034c15781db08a61e2439d8695130a0e7c513832f06660b1445888a9116a079c4e7439f88a6006c32087890e76312c3c98755130a00fc24e80d3055e074c0ed863f053e1d2461181d903920ab418c857f065e0ce419b8ad30f760e541cf817d033e2c8403f808309f115fe4c2873b156223a42bf891a984729543ac8b0b180619123a4c74911ca16244924c038c46189449447498afa15c44d4447b8e761a5422286170c361a0c23d85668217011c064856102260654040401b8036042c3a4412d819a1584511898d025a0d140404b8f819a13f457e8ab118061c4a3a4c90f0902313431f892b134a164c473410b803618fc2298749171e042c06f80f3157314bc59f82d7110a21dc43f857d0722191455c844a971b2614587410b8e92006c01f863f08a6042c24e8b8d0da5300e197898d02591b4e59f8b0d0da6264259fc6230c522222369c0cd0ac2288c4c6812d065e0d140408005001e1fac59f877915621b4c5e2c57d07222f12096c56113862b4c16285d7032a04b4515811305ea0c6c02383d716b11926324844697632f444424991932231725d6c52f161b2c34602474980361d245c7c49100451d2600d8749171b13f40858c448e93006c31f8453171a183430886290f8621cc43c888510ee21f42be848110fe1d241c884e518862f1422285f10be62054341873b03160ce43a7807f175a06244a84b8d8c7e301400d8453171e042c4c8c2d7067513e627c8c47132113e603f8b210fae2094571869d175a19fc2f8872686771f0c439887910ee205443f83910afa062c5e2864509ca1e243c985f10be61cec3aa833b09f2062403f8b8c93232b8c58747bb8f761d5c2578990971f006c229810b093a310c586c2d70e91289e341865b115215fc458474990ee21c443f83910afa2f1457e457f87220cea2b0c04d0332044a085c48100470b5c43e401b8036008c443892f061605a428940238c7e317400d8c6108a6308c242810b188a13f401180df05f32c9c119cab9159d042e6228a2705ae2224021c31102d1008e01f8053090a114c011800d017a044c0ca81990bae020419782bf07fe288c1194023807e014c24284530046010c0858113032a06642eb832f057e0ffc119cc670431042e0298c6303e6270c1978c67042e21ec0e38b0b05ae19142b888828087008c0298a230086318c08980a1832a2312021c9c3065e2b3c3c489850bda300a011c005001e2b7200dc427007e18fc2298c2300a6006c06f803701da03c4084810b014224ac36d84fd137e2984416873b12d61d3c3d78afd0e260c7c021808103ee0d0c177823104ca08cc3c1821309e2008a021c4fd0fce234447f808314ca2c3c3a480428143006c06f8c611846121431f845318ba2b3c3c4873b18563112021c6570cb22e3a00dc03f18c2308c02984270c7e114c2b0888711fe1f9c49586db117e10744df882d0afe044c05680bd01921e0c4e1832f17621c4c32d829305f22bf452287b50f5a1bbc37d89590d660a9c1738043161a1a5c050801b13ad2ec618f87e110d61a342f682830cee19d438884dd1762249a2bfc7e900a606640ca85d701020afc1ff8a2304321c4c2d0865b05262bf449387ad0a6a1aca2b0cc611846121431f84530afe311462e856106a2309e62284fd18ba318416b8815098214543a9897f159d15862b0818b144d158620e84fd0ac2316a2bfc03f1846014c613832f066615fc0a7c2c5063e28ac2eb8199029e044a613c63f18ba308c2428453184d14be27e8c44829f0c7c15f852f029e28c2613cc6105ae21fc6138ace98d73184511831f01020034002800f0ef213f420e85610a2a31a62578a3098cf15b43228789130a31945898ac08baf2b4c2eb82c484d30d1c134821898cb15b43228789130a17b43424c5b98b614522b0c74f0ea61cec4c2897f088a1a142b0864498c7032456e4c61884e189c5054c5f944e20b24eac6810c0e17c44ea4c5d85ae221262dc4c1144d315e56e87829847109c320849c980b221416b892a8f3b1e743d9457f85ae21c201fc63b007d10264c28b12807f00fc0c1c84705b6248201fc03f030618ec42641838c7e00fc425840908a6060c42184810922034c422857f107a0ab427e839105ee2f1457e883706320c5c42788110c9e188c5dbc18b176d) (ReplayFast.packedGroup 6 0x190418f8a2b029e30e41978c6b134523165158119187223124b5c90f08aa25aa611c7db05892fc614183588d6f1c4c32d82930d6e2bf24a4c887110a21dc43f89490c4a15c45f6c39109fa2a9e5538644937f24ac62888e6867713f444387c310e621e44428877102a25242be8391178a062c19d84e5017618342f885f30e9e1a0c0c48339137d2e566228918971b03b405e811695ff0b5c4414aa781761e221f3c8e7121e0f9c38941838c76060a4c9c4551325267e4118c4916d50fce143818b05fa267a05dc73b07e602ea44ac31d10a1153e1a1808089df0c7c27788950a9e19e20c1c183154e2d7216fc2df0a252ad6313862910f92a9e0c18a7185b6293631f884a871b193c42284fd108627ec25f838c947b2bfc43846a5862a21b20c1c6a5030526fe03f894b12a11a9635289bf147a213452680d31875293638983330036190448c8afd0f6a1eb4384876718760ab415782f7149a24bc538886b0642078441689270c562a9a538c27f17ba0d64493817d03c6074408a80ed0f05293652a8ab5031620b251ec6a5147a293237ec2fd0df929364df86a514e2190457082ad05ee0b6c41b8845109e2bf427e845f0c461eb43d78bc50ece25fc41e8a410c8a16dc2b68571149a2122538c9bf0d4a006c3208ae114aa0abc0d882db106e2114408865b06662bf427e845f03162d943d68bc5095e1d7441e843f06ce0dfc4e58848937f1a944df80d318821a944df8a3d81a62b824dfc641147a246427e8a71125e3104156875905ee0c54416886b098e26fc59ec5cd08b526fe32789be950b14d42ba8b3c943328644164a71947a21341398c3a947b190453882db108a213c27e845f0c9e188c57082ad0eb20bdc5db88108d4b2a143528a3d121e1c4c497865b06660bfc31684bf17021dc251ec64117191a965428a3d0d4a213448787130c82246427e845515fa1ecc3aa8993105a032c61d4a85947a02b45ca8bed121e24bc3168641150a246444384fd08aa1074065867110592fb65ca8a3d0c822b0457080cb05b62114427804310212e5651e80ad0c822e5448c890f09fa115420e8c411542295418c8651105a2fb44934b95958219044a28a3d015a189c5708a5505b621142da8810958f0c641554a3d947a2b1a5c6cac105b620dc422884f05fe05a2563c641150a2b1c443890f125e314c48c4ac79582190457082db108a213c5338168950b0b5c487892f184a246251eca3d150a1a94426888714aa1904156882d1232062c55a46a595c2295432089450d4a2b0616d88428d4b0b6c41b8811108a196c199818b0d492a16139888714e309cc5704a3d987e0a7c5704a3185ee28c250ccb6f137f2e343cd496b937e20b234fc69f0cc924ee0e38213051a0a3c04048f383e6071c3f08213051a0d1a00dc63b0035217e20e836d172a2a323edc17110be0d1a05bc9ed110602dc48543e795fa0e443d9872916d500fe0fb8212803700fc00d893b07ce03b408489a5055d0f9e49d801b124218fc48f803f08a625ac248805308120f9c05f80cf134a005c0f989c3042e0cbc2b681af0556191417585c18f1217b445989850cb61a021f3c01b0c7e00fc49d896b090a244c2488909083a248420483a10fb623cc48f8453055e06c40e981db134a219448e809b0ae219143c4878b130a1d743b389d113962f741f385c106ea248c15683191166196c1998c2f053526960e481d9002d25ae490891f08a623842be8641122612741c880d3055a0abc0d881c903a607640ed8865002e247405586250c8a1e243c586950eba1d9c50389cb17ba079c1b38923058a295418c8a71150924ee00d87dd97e224823a4ca230fba011c0268017010211ee1a289c284d31a4436b81ec8177261423d401b803600fc31f80bb01be00dc07980ed02122b1c1348625055e07240ec81db0e9509a6229826909221d2430f893b09fa1074593873b12d61d3c3c487af132619144158b570ae21aec27c8a268e93295430f874912770abc3ddc1c903b21e623a4c4fd164e25ac3d78afd0d761d6445d461f855e0afe0e481d90ef109a614f8453093a0abc0e481d303b2076c3bc8749184613f432287bb0eaa1e4a05dc01b007e18fc05d82bf04d226940298631124e16840ed887b15420aba134c2bf0c221834495845311ce09a4416818b0c82246424e84fd0722034c22282ad0e7625ac3a787af12be28a41dccbc7125d09a649d8641121e09a462642bf88a60afc4d284910db613f416f882d13261d3c4c28afd0e2613e4021892e85bf295451e8169125d0afe49587e711a223fc22988e70c82246424e84fd0722109c06982ad055e0bdc0e981db0b5621ac49380ab0ae6047427285f10be609a462782bf125e0c645e3871315e2196c3da87b30df61ca430f8302857f131c0c8426981a60abc0ed892703a621ac52a892f171e28645ee40bb803600fc31f84530c8202ec248805308120ee4486891709fa0b7c322856d158222dc1348afd057e20aa560c4fd121a114c3ac84f91056010c496440980a6189c312890b0b42076c43d82af017e033c3cc43b9807e014c31f86410076114c62184fd07722b041998c67081219142b8891503b621ec62382ae881310243c443b98922241c02984530eb220940c584c118b2246c32783110cca1e843d2873312fe1d54322851b0ada15c420383b9122a))) (q (ReplayFast.packedGroup 6 0x13f44c9874f0e762dac1c88c0a8c3f006c278438d871a1706249850e869b07441a6438d80361ee400d8bbb0a1e126c24384530b820e344198a55109d17062fa82cb0196225c44c889109fa28dc45184bf0c5a270435d452f8c5a0e7a28cc8910c6e164c44f450f803613e611684f185960b6c45044db83be1d1a1a4c171069110260d88548873f13f425f89c10bbd0e4e44c889f0b2622420f7c6d903dd0e160f181d10e8d0d360f1878086770cd4199888a85bf0db44e542018e7a243a0c1c8a10c4e225a096cbdb005210ea05bc40716a5006e31d801a806b06b40a58150803700d40c1801b025a06b431f80b6835b014c02380d3055e076c5ed40b7830604b40268035003602dc05f80ed01560454156816d0292067a05bc64100a6011c01e833b040202dc16f8918816f02dc420834d035a24343b688e5039226e42c482af05ee0e7c065895b0e6106b627e86250ae2053c0d6434d8c4a210448b890711be0afc2b882af0c8a02b4065878b17f2209219dc64100a6011c0ed888f055e083405680cb020e0b14197833b1242247c4848749128a189c2e08ace867721041a684fd067624ac486882b083a189c338434d9082246448b890711be20943138acf031613045ec42019242247c48488e1122624744a286250ae20e441b6864507561bac3c840b7816e2492096c0350306006c0a581510c7e04b20a8c0d3022e0abc608803703920d8c21d412d8036060c01a814b02a2190401d8c11007215b42d0812d002e2474490891f134a07cc4dc85ed128a102410981af159e09dc124879110ca1c944a7412d8076304401c85a10ada052c096838505be10241008645069a243216fc38509fa16ac487892705be20b41578631083a02b4338420189fa052c20486450f121cec4c2834d0f32299432481f3065e08021a6c789130a2bf43c987550e7613f4593899301be045c065834d09f2206201cc14b077626dc325887b070600e41b1438588be115448742f98d2a26142b28615161d04b61d0814b123223bc3eb88c3122e241c48a8945081214d42b8812d0c3e191441280ad019e1e243c58793031613043bc869512b21d5421581a1085a146c1ef83750725054600d8183006a052c32081511242247c48488e1122626944a2857d0c4e10741c882af0556191405680cb019e0bdc3c48827002e1cec51981f30892248c06f8319184604620a8c64110820be427e833b1256243447286270b1619143c9897f0eaa2f344c98150867713f414f859311ce2374313841d06760abc2bb81ad13510cee05680cb0ce2207217cc8411232245c48388df0c4e2b3c207812d0f2620943aa8ac8835b13f447388dd0c4a19143c48793130a1d5457e899311521d640d641958c6229fa0a8c82b14aa24b20a5c0bf01da045a096c0cb171a187a05bc841124e242c48a88e30c4e28aa01ac63b0fba02dc0c1801b006a221c31f892f0616193c317892b0c8200ec48c84fd143224bc612890f0c9e18bc09680ed02961174473805309e22fb4619850f0469052e497812d01be309448780cd09fa0c2c327862f0fca1dc44c5879b02fa1cec08d844b00a60e44473412d984a243c3f48b8f025a1eb438987e50ece276201ac63f016e190401a814b188a13f459f82d7102a30ac44440358c8200d40a5c45f188900d605b86410306006c0a880cd087210ec26d814b006a011c0298bdb070a065407682c3175a0d8c0e58b48832b14bc369414b819a10ec21c803b167e2e3408b816f023600dc16082c302a6052c1788bad09e22e2c49f83630c8a24ec5854151816e19040c1801b188a13f40a88035009a014c5868ab901be288c0408a63032a0d1408a89c318c5054605b8641188a13f459f815101be0b5c44282f910f9054605b8641167e060c00d81170676046400781f31386054419783ff118a08646338c0486772e346318116829f15f41c88aa6816f18fc0c1801b0c82053c05b833b0fd2221c4958919117e25ac2c988e700a6146407680f1058617b44638783127626ec435451980a626b44e281190f06270c3ed87e104aa21aa19dc0b7029e190401d81830036189435b84fd08be0b5c4428815067614d42b8818b00a619143c587930eba1d5428c8515080e12bc1db83670d1a2c5c2a146b78c82311205bc14f0c8200ec0c1801b016e24ac4938919117e25ac2c988e707cf014c27840b7829e190401d8183003602dc1f3805315fe13c61bf85a107750f9e32082d7067621fa0d6c81d189215f405d40b7829e190401d81830036251405b81ad00a616841dd887b07062b74076811902fa309c01141ad972a13f455a89451321053e32081830036268c0d6853f13da0f9c0a78887125624644878535083a1adc3f48053063e2314160868d063e19dc33a8ab309e1053e1f3853f13da19044a282d7110a21fc2b886450f12261451e84fd130a1cec3208945029d0f9e29f89ed0c8221044a4892b11ce246448788bf0ae60e441f3836d083a02ec18f872f18d210a24a4c64105ae25224dfc035022d06b6320803b0306006c4df8053171a2fb416b87c5035a220a5f6c7e9124e06b62d083bb10f606b2516c9250b420eec43d83830ed9053e0c18053029e037c32449bf8036268c3208841137e2ad416b888510ee21fc515c57d17d915561c4855493470334516414f8306006c08c819902fa) (q (ReplayFast.packedGroup 6 0x2054415831906f20a0c2c980fd08c22074522817d00a62c7a0ccc325063e22f443f80fd00a6168c54d8a45077a037c1f6841b033204624ddc6390829267e243849b058e22f41928319104a2d5c3d987290c6e267a45ec81510fe21dc18f8a3d0f661ca45b5839113a5103e2c285c9081e22f2034c051082a055c03489a988aa0b1c4d689b9130e264c4d449ad8c7221fa469c63910491f3631c8453108200ec469406980a20cd420a815700d226e44c389930f9a1d5c32484fd135318e43bc47cd930e26e44c9836501961f34159849b00a6168c0ed89b69327033c5f247cd930e26e4065848f05661d0c0d881d303b61d143e6874a80d3014419a841500d20b1c31b88850c7221fc369ca6513361b4a034c051066a055c20a89930c6e01a444288150c7200ec43f8bb109fa299402985a315361ecc1de872907da106c5308199163d234e02985a315360ef41f688d30835265602381169327121c24d82c7132318dc5d8441580a21eec0288157066a2644167882f12be20b417b83190646062c389886b082a1154141835913261bfa478c5ab055223c24c9c9190cb60cd44c2863d153a24aa20ac18b12be0bdc19a841512be0bdc37f8bf0882b130432d833503162d9414c86f714b6087c11284ff09f61f9c468828306b21c1c3aa84150a35264649c805092db13fc56b496b8a36096c19347bb859e243a2c7c9b9130e1e643dd858e92bf26e4463caa1055920be19280cb143e16ac15947118c6a02c459b437d87fa0fec3424069858e01460ab801b118e0144437860117ce03f419d806905062512034c2fd031620ba028c8c702ae006c44b805110a6257c1418639113201a440b837d113a18dc44f85198bda1c421bec8990b3e1e7c28c805306fa234e0cc804f017a2fca3e6c5c90506289446943f383ba0fca028c8c70036225c02888170e7a01a627e84551409014600d8157118e257c4ca889d112e18d432f80690f9a1e0402880fd0676196c149863911322bb420e87ad0d6614d460547cd808e03240b781170c7203e20e3c1d5038e1e02034c01b02ae01a405e80fd0676196c31c889915da13f422a8a450f66037c3aa8117022a014c0be87cd1121257e24d84870a3222624a4c5e10cf1231e00d889702ae22840c1850f10de231c4a2c95b10a5231e2358be70982231a1cec0bf01de045c029839c918f180419d8be70316222c32d82fd0bfb0a0c1ac86ff0e061c1c4c2897f0eaa1a0432285fd0a35143e00d850e8d430a0c1ac8bcb0e0d180618c89b904e630442a3c0bf0f01145e0e481d90f01143e16b88a087e7072c3c0424f86221f043ac882682af055c127422d8a8e183c2a6422b873615aa0abc01b0a1e0fcc1158835109e0cd40ab88110316131c1888639108a13f42ef87b50f5a1ecc38487670eaa0d6422d86010a2d055e0ab822b00362eec41980d3106a0cd41f9884f0a1e08b43ac87c10c72211427e85df0f661ca435086110c56212431b884b08760dfc41e845d145d1a8642783350bbe1eb43b3864f0cca136e257843884570fcc0ab850f045a006c16585f51146034c1158817031618e444c84fd09b6231c308862b113a18dc44f843b06fe224422e83910d42257a463c2cb0bea0cec156831510a613f44518311098e0d545b7845d0f4222443af86370876227c1bf8a85152d136e188818b0c9e2bb44a487b48457006c451864f0eb218e419d889915da1ed43d687b30e121d9c394822b1262214a115c4fd0eb21f0419d864f01a609fc5ee8359113a05f411580df087210ec257837f0cca2244308845d088d0fce287815700360fcc41a8335177620cc0698639128a211407e8afd0f6a1c2452a881103160bf41ac82831062280419182b30d4e136a1f9c50f02ae006c46382cb0bea22644a280fd0676295457e83f3102d2526384828706b1251606982728fa70bbc3e982f2918f18e428748c59142188c45148b9853e18bc59f892e86931a3445c40b98172275a17cc5ed05f1055e287801b02ae20d41a48bbb1066231c42783111189231e46384fd149d231e42183350c9218e45dc46498982062c5b2860d0c2e19221a4c01b02ae143c4088349109e2eec41987590f82231631c89fa8f732e2457186808693055c408834914aa20ca1a4c01b1775055e16581570a1e006c44b87b9069120be1ac86ff130a2bbc60547d382ee04da1a4c01b0692228c188874982d21cf21a4cbbb10de0d24197833b09bb0c6413982ef055602fc06781ab0f010d2660585ed0d0a1ecc3aa86d30e7908be0e687568457032c08a415785961d22034c31f017a04bc3e982f3045e08ac1a4815702b201a426e80128fbb25b434247db825e2fdc00947498a1e006c44b88170e921ee627e873c8e93006c2fa8a55114612fc316835508aa1cf631c889886ab193c1aa834b17bd0d563278ab116ca1eb41aa8b3a8da713f44c94671936e00a41dd461f8cb61c4a2e0c1d103c61e0a294c4d90a5108b62e0822c871b205c1658810827f04fc214422d845a093e423801b049d08b61c684530036187c41a884310220cd4260818b045a121c24d8a09108a20f441984fd083a14bc5b2884f0c1a192632d867101fa02b4139461f871a006c324861e8d77225c45188990c9e18b461846b788a6205c627882f104a207419a852e8c93126c24384530596225c40b88991122) (ReplayFast.packedGroup 6 0x9cc16789a3123220b44af871303160c8c57e886b0f6a1c245f8417381a610e426c811f02e606660cc8151835a05420ccc00d073905ce0b98506824f0abc0ed897a823f034c0d6811a81cf034c450860117ce0cec445818b0cb6039c44c894109fa136c5b240e781ce014c37880ef02a1039e0698439095e1804445865b17ce062c19d87c9112211d45b284f7073a145c15983230d42214a072c01b012606e2021c2f712f20bdc07388150dfa0c344288a3109b213ac0218966813f024c00c842702ae006c22984810922027c19a80e509fa049c0c5819912720b3c47f88d10fce239c4af8323063221ac389865b05322bf45b287b50f66131425a87090df61d541ac830314b6062413c811f16010666093813b02ae006421380930902124400d8453013e315449b41278036055c00c809308a61204248809f084e049c1678c4e824f006c0ab80190126114c2408491013e24e419280e78d1a1ea2072c2cf1899027e43788991122180427e8be71116062c3ce8afc812700640ab801b009e18dc3cf863900a20b1c1c940518926014c2d18a9b077a0dec0cc404f858e143a021c5d9069100660ab801b00a2006444b82cf121e0e9400c801b112e0cd4028891102ae0b3c487804310fa18e448385df0f5a1d9c2c788dd12ba208c190886117ba039c48540438032006c4f3401982ae013c02883a5009e010c17b805101260cd412d86391082039432784bf0c5a05a43b887d7118623bc46f887f06aa1e6c3d087a30f4a13fc37b89850e661d543408411024e209419083170c6e218c07e891705320b9c30385f113aa296c19f8ad50d8e174c1b483eb0442027c00c8690824f193c31682f7097e1dc43cd89850d021e943aa87a70e1213fc27d816911861f5c0c5841481cb024c31c815711120394318892901cf1a2c21a40e59236107427e88e91206235419a832701fa2d2c32d8299148a2f8c3da89c101ca039c37d84c10962296c17385af024e1b245744327883a13f43ac87310a7e289a12dc05100860bdc02782c70127006c3a488a2809f010c028815700360bdc034804f08a611542358469114224bc48c888711ce0cd425f862d00a61dc4478879b0f4e26143848ab10a220d6413b821b0ada166c2d0892b18662ef2027c06905ee1aec2428327009e18b417b84bf0ee21e6c4c28335156213ec32786810f4a1d544b687a10e662ca43d3870904b60cd4029862d05ee12fc3b887a70e12234c167893910d620b414180cb16be0d62027c0530c5a12fc3b887a50eaa1e844bf873302d21f24450889910de19141aa856d09ee0e7428b821b042e099c027881703161ae4056811b02de024c0cf404f8196013c0b78080890b0bdc35d8169064e121436d873d859e2262193c6bb097e18b417b87710f4a1d544b687a10e662ca4327879b130a1e9c384873d066a2ac434084fb0f9a234c12dc18b06b2146c167825b0fce0c9a469c2cf12720c8441647cd8c5a0bdc25f8771066a1e9c38489390f9a062c1678359050621aa3e6c62d05ee12fc3b8879b130a0cd455884fb0f4a1d544b6864f16321e8439986f7059e1f9c473886b105a104418b87130532296c173821f044a25aa39ec6bb0c5a0bdc25f87710f4225fc4508c1f11211c7e49c88a08d7724bc297c2cf114501a616b89ee8087055c03480510d7626a4028806902ae1aec19a873d0e3e193c25f862d0086062c1888b6f0f361e9c3d289850e121d5434083590bfe146a021c15700a201a439e871f097e193c00d80430d760cd4469899f117a13f420e81690a5e177c5b287c10f9a1eb40be8b5512b221dc54a80531721267e31c806892d71b1c19f809f1655234e40a89b91326261c3ab47cd8f821d64508473d80a201a416386bb82ae006c45186bb10de309439e46bb9372264c35bc9870f010e963458a208087114c24383a50d760b1c38f804311790e9624d848708a6190c35b83a5066a1f3446982c7117a05a429787c116aa21da469c3350936121c22982c7117a05a4297830f10b522f6625887e8f9b0b1c38fc8891372264c4c38786874b228c44c8c2502d221bc3ac87c080d301440ab801b00d20e92219c79b0f4e1e944c287090eaa1a0420ac96b06b10e9620a87c9114622840c1864f097e0b5c235886f0866205c0c58311185a1aec5b784f70f421e941ce873312fe1d5428b86450a360acc2b68407015a10ac1b383a515522242219c8a105ae21bc06582b3143e145a034c069082a130422988a31142060c0c586bb05ae0c44242886f16de22443d087a50e6625fc3aa86450a3616241d2889d0866076c05682b280d310540344649859e20b220ac939059e257a034c8a31142060c40b864f05ae21bc06582b303a6076c429889d061e17440b48ad111321624242889080a301440348335082a192417b8637121a0b1c43e832506320c8c41180fd17a6062c323464980a201a40ab858f058e21f220dc0530b462a6c1de83ed0333106c03c80970e3e0242034c41502ae014400d833500d20bdc0cc84550c6e19240c582c7135a0c6419180fd0c7222f2369c5c9160d192622a87cd11a5066603482f700a20cd420a819903160b1c31b86390da6192418c832309fa03f445ec863122e0a0c32346d390fe1b4c442446185060c7e2e48b2c833301a4028833502ae10544cf8637137600ec1638199104a))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc02587ed0ffa0bf40c584c108d21a844ad87f086f7005c268424f82d200b40d88017158e093a0d6c169005a005c0d6837986660d6e0d88355867e2b1c3fb82dd0e250cfe40782dd125d0bce16c82db101906b619a833301fa06c415583190c76228a0b4c01702ca05a4080419190d60cfc416416982d2064416e862d097e11b41aa82cd117e22820c8c169005a005c4068ac5097e18b40d8825d055e1dc405687a10e6625fc215864506ce15b42a08559101105a6081801702d100b6213802d0322005c0d6824f901e18ec5eb4191884e06b40b2824f002e0bcc0b4c25d02d206421a4c31503c20aaa179c427020606b2061c2f7061e0c4453387c10556030c0128b55137226ca12ec3110fda0c3c3e08a6704421fc2127c017020106b60168165002e06b412e833506a20d2c127846d05ba24bc450864f097e18b445f898a849f093c407425d84ba0bcc0c782dd125e193c316840485e7097400b880f101a0c3c167824f82d2093c3fa425d85e611b40c782dd05b223443f3892f0c9e12fc3168b6509f613fc1a4825d0e250d264358b5510990cfe03e88d685e7005c407880d0fe212fc3168ac505b60d543f784fb09fe074c179818b15221fb2179c7ef0c5a12fc32787f10f6e1fe45aa87f704bb0bfc2198770844301f438641ad964a1fca016c22104ba00b40d6833f030a0d245b182d9108e256c31f8865123e0a0c18683590dfe1c044c286e515de03f418c8273055626940ed80a7123a0bcc2e4821d04850d2619a89ea867f00b412e8221104e0c9419f82d9108d0cfe4dc848f119506b6016822101ab0b7449040b38ff61412016c25d0442005c236818f035a0c8c18c833f01fa196c1998349016613045b283fb09f60b3416c80d5005a20c4025863f10b621a4543899b15390d2618c80fd0666196c19282f7031e0de4603863f10560a0c573433f84ba06b418c8323064a08840c7846d037202cc26082dd05b223fc5e3871310d6196c152cb6509f600b20dcc2dd105906b611082a502070b3416c802f8c760352016c2fd0cb611b40c784c1067e0a0c35083590dfe1c043818707130a1b344ac86c10eaa0cf40a3842b0372017c02e835b035a00b4017810281ab03fc41a40c3902220c403e80c301aa1d1a19fc4ff12da2d943a88959064d0aee1be87b8854b0884236825d054a0aec41680b3059a0b64450884d0556076c10085b50a250c9e3068a9285770b7411042a584ba088416e82d9143e23f4426425d970608860b280170fe6201c12e880d04f202b415287ef0442012c3f687fd03161304234873f0ea225642158a7d06ce20240ed859f086a25cc2ae42a5802e097440682cb142509e60cc880709a21fbc110804b055a1fb43fe82f70646062c26084690d421fc212ec01702ca1fcc4038ac50c4e0b6c16787ef0fea096c05681ef0fda16d4127425b84e60ab43fb83250cb60ccc3f6818b09822d9427e824f8c822012116c1c903b21e12110c325055a07be19289b90e1906b634081ad0d0506e625e840d0a3506b627f8b8883330cd450941918c7220120b2c01713ea05920b9c63b01c1059600b82d705aa203208fc6b104fa2e2430240e7956a282a049c3e507d208b2027c0cb08f9006606781e30565005e00d81570032005c0b280e71102034c04989db1242124c31b811f087200ec02741658032005c491864f0036226c19a815712120b3c49080e7110205943cd89850c6e2a7448f4165823e093c31687711482132c2e6872280a31be452d40178032055c00d801701ce22040b28921092618dc3cf8051013d059600d801913b502562f68695130a1e3a00bc0190036226c19a815702e602543cf8637123e106c470857901ce22040b2811f002e22cc191891d0cb6118443241738032006c44d815708a60254243849b1226039c44081651166005c48e88e11212107432d82990c6205cc31b891e82e70e442b985350d6618843b48c00802f167c0ed863712ea03944f18016823f26e408f41658ed60c6408fc993130e005a073c01b00320b1c44d40e58b3e29a204ac0190036226c1678920809f025409340438b2e156200cc01902ae006c021804f01a6024c07284930c6e00ec15681270872025651080530b4602540a9811a81cb034c53380e5023e039c0b28335059e24642ef87e50f7e1eb208fc0d314ce109c24880e7023e0596311862b1472249a08fc64f08a60cd410282cf11fe2344626895f11ce13f44ae85df06aa20b43da87ad0f66130c259875906420a9437d87670e521c4c4358a41053205945d18a5b0576112c5ce825d034a0e440f740e7859e24ba072c0d31146228446288991282039427e8491087212bc1aa40e59146228446288991122193c27e8c2d102e299c3ac833b15da1eb43d7876712fe29043d585b70ada162444e81db0aad024e0698481087610e408f83f1055a054c27984a90331013e00c81570036013c31b86390076024c028899081270b1c0ab80190086013c31c86370926006c45183d3113e18bc0728a2101250396021868a8127226427e88a30c9e224c44687c7112211741c88bb7102e033421c84af09da1dc42d4879b03220cdc2bf404f8036013c0dc406980d206e2021c01902ae006c0498043092618dc3cf863900a22ec404fc0d3024d010e049801902ae006c04f804301ca034c073833502e6) (q (ReplayFast.packedGroup 6 0x114c55d4237883a221c40a84590929018e11181f707c207cc20e80ad0c9e315c064801d00c602045d48453092e295c11b84cb04f30b5c4164063815a088c32f8427065a037414780630132106411b82d7105a28cc4734237902a28cc43b4223987a280a0dcc3d91599069e05181698fe60b5c091c63b1019028e19a832f0146048c19d87f509ba228a091c0a302d208ec199832f005a048c0d3863b0372261c111871316da2d9a111c98715a60ab401280cb04f20b6c11181c90f0e0f5c1ea8be905de04dc03d82368447088c3a342799542088e0d582ee83730cbc569833305520ee416d81b9106e2db407682c5041207dc1d241b985522b4c18c884f039207641f28786834f1fdc407827306322fa401282ef014e06ac3c24123814605a411d8333024618ec155832f066600b41dc82db034e22ec41b82af182202fc45381f31386190408480f1020a041c0d7821315120994148809707b21424295866f0a61069e18c884f055e066632080cf017e1e1c0f989c3021203c40828107035e084c11882910d12025c2988c1b0a65051622b8391156e2dd42b44129836e17240ad41238fee2b1c40740a382d20d2c1a78335005a18b43278129028a0cec3e38893111a06e441a80a30362076c28b889d013602fc4ef85d10f4e1b9c374805b0486048c40b8317033626ba091c64f0c5a0ce419b84cb00be018402e8b030d2614e411181a712a2107c3bf40a3866a0d2c1a8819911420abc19a888d11261f1c327862d06720cdc016850b015a032c06780bf102e1e0426581a10cca1e6c3d387a1130a1b3c399814702860bb402f806100ba2c0c34e86930e9a108409180a312a214142d6877e8333066415741b98c5a0d2c19a84f10c6e227c2e6857b17790666316864f066a0cec3ac8817099619943d386cf111a224c3e38339066e02b406780bf0286051c3c0805f00c201740d08b030d26108409180a312a21dfc29d8c0a828b04a40b4834b06a205140cc8279055a18ec4c380cb03720e144dc8810854b16ac4264279828a0aaa0ccc9870c5a0d2c16d82ab0c76170449389df0f421d7c13c8b5c828b04a4327862d02d20d2c1a78339066e0cd4199832f005a06640a2863b0c8218fc152839d07d2076c0d88393062e22d445b89df0ba21d844e843938552197c11d832b10522f3c1c943e9906e0c5c408439d855218b432f823b0276132c19586650f421d7c4bf839303b621144258459159d0e4e0d88ad3073a07240ec839307cb03b41628a2304120e961f0811287271d2c1c9876c873b212442583938ba22742152c1b1053e1c4c42682e10eb21f9c47f882d03b61bcc49382a50d690e1640881d90ead0dee0ed8384854b01745214145855206c4327862d06960d3c1a88339066e0ccc16d8713062e18ec46887e711fe20b426586650f361e9c3d086cf0dd21d7c320863f123224ac20e8279124e170404d80ed015604740a18145016a018402e8b030d2614f435481a70486170c56584a712a109e62e885350aea2bea0ccc1290cbe05a411d81990656032c1574199825218b40b483170c760a9413c8811055e0cbc06780bf0eae07cc4e18107042e15b40cc4279825205a41a58351055e06e6327862d099619943cd898516321e8439987a70d9e0ce419b80ad019e02fc13c81470286017c030805d05da190431f877911861f5c48b81a103710bb620e845908590a961a5835105b620b415782798c5a193c26586650f4e1b3c47f87e711a20ce419b80ad1542051c0a181a10c7e017c030805d125606e6581869d0d26108409180a30e4e14ec3bf4199869618fc2e68bbd105504a6327862d02d20d2c19a83330fee1fd40dc83170fda132c33287a10ebe04a40d8819905e620343f781db101217444e8824f8c7e202a094c34b0c5a193c19987f702d206e418b87ed099619943d087330f4e1b3c0cc85f7101a0cd43fa87ff0f6e0d2c1a88339066e0ccc0a3814300ba1ac43628129085a07be3208ad882531294210812883730ccc3fb83350fea0d2c1a7832f055606c431d82f3101a1fbc0ed880913be17443d387a10dd21d7c12189d1043a202c17681fb02e905a6199816903de093c0dc825b11760c8c42a425b86321a92127c3350676228c4298ac704e628040ef8546837318ec0dc41ef8fe2203c0cc895b05e61fba0b4c335066605a40d681ef06760c5442941ef86660cbc0f7871310aa0b6c41b81d3055e02fc56980cf114e07cc4e180f1020e24ea0f7c64f0c5a0d2c18a83171026132c33287a112fe18ec43582db10621904431841d08b2295c32280ad055e076c2c18866835b1fdc18a87f082d30cd40b481ad03730aac4c381b905b607360e681d3039207643a241cd9062077c0e68746837321ac0e688c6835b0ccc19a81690fee1fc41798b550fdd05a615682ab004a284c4c3863b0f020734429402d805a035600b880701aa2d8a0b2c1850809035631d80d482030874400402f83a2155a016c165002e04040b4802d002e06b401781ef049e11b40c781b1067e0b741aa88ff109a196c4ad82af055621ac05683250372130415241ef805e06b40b4802d002e2034562824f0fde2034313880f03620b3c1aa8ac70fea196c12d895b03de1fc417d87ed031613042fe424f802e0bcc017c37b049e0b34017424f86f6093c07e81ad02d2005c40782790fde) (ReplayFast.packedGroup 6 0x804132853506da06dc2a4875b0ec61a5438d8207182a144a103c453090624641c88207139d0b0e1918a01118d071e31d8063003e071a151c57d0b022132136c36d05b6070c41888110f16013c3ae840884cb212416d892683ab18b433187a10ebe25fc5a781c3124d071e327862d153a1eb43d7876712fe07bc10581d504c2093c0ed82af038e304406580bf0aee1d5c0e181f30c962072130c56f0b8a06e2127c82910ce08360e9804e83ab193c54e87ad0ece0754105c30f142907be316831112c507560e382db106224c440841c790d624c441641b98c9e2ef41a98b2c82130a1c22b839102d2140c5bd8108834f0d741b0856282d3107422b8a2e828b1ed43d887090e4a0d64304817f030e1aba031c24f00c618ec40682d70fe60bcc3f7880f12b61fc4313801f0aee0a0c051880903b60d5432d8aef165a1ebc2db897f0c8a11bc3fe85a10aad028e14185c9165a056c32d835a80c7093c327863b101a189c00f8577153a1ebc4bf81ef0c89016e327862d0af22a745de87ad0b9616ec3b3870b096e199200fc02d066a028c00f805b01c221bc45182d70c6a2eec450849913e2168c2cf85990c72224444e889f1132115c60a82a310bd016e00f833301460d3c19c8337065e00b40b4863b044619045ca805b058a18fc06f80ed0076018c16b892b028a239c24b805317da055428c886a82ab0b140768223070a1f840dc81d518ad051647f87e711a2115c1c88ab70e821c643928109872217b42bc84230c1218142b183e3082614ec4a8406386660e14197863b0446190402d863f00760b1407680df172a109c073834f005a221c442888908b2018c0848877092e014c567811b0f121e2c3c8873b0eba1c94593867d028a06c40aa84070a4e148c1f7867282ab0ef41db85a106ce272c44141458446014c0dc821710a215b42d086050b92220a084c14f0afa0e4433e8645138e1e22031c88708b2037c111842701ce00b405681050212041c03182170ada19142f687890f161e4439d89590e4a2c9c176860909ee0396257834080b70cbc19983850c76088c3208b9515a60d3c01681e703e607ec0fb803b0152016c16b88e701ca05120a6c0ed18ad05160fd892b15a607dc1f081f303ce05543c180470226037c2f68579028903960168ad3044607cc0fb864103f600ec05488e71256079c5ca842701ce02b40a6892701ca082c012806303ae029c17a8b59079e16cc2aa414d8ae63062072c39108ae10742f6885f0af215a449387690d2a25643b9842f0d361812064c5b70ab5016e21380e7110e221443b845900b502a61f08223092e014c5d4811b02320204052841904c2315a02dc14f0afa0e4433e897d0c89007e19980a3070a0d2c1a78351066a0cbc01684270cbe18b400f80e110de1f2416b8bbb1142126402d80a901ca03240a680531122302c1a5834f066a0cc42bc8a97177a075c25d414d8432046c1f0819b04ca0a3419682ee8193109c072865f01920fcc0eb80a7017a0cb417840e58152085c0238053111e032644e8331181502a62cf80e480b70cd424c87c90cbe0cbc02d82090192046c08b83e1033609b417a82ef0152071c19640c9841206a401280990f021cdc05382f480b70cd4213805b0191039644e85990662227a064c4990f920394064820d009a014c447889d0662227c0fc81f507c2020455e8780819312643e4811b07c2099c0fc821b113e167c06440e589321f24004804702360f840fc889f01ca0326198889c80b70cd444687c70c9e18b419c832f084e02b402d80c9041a014c448888f113a1714547858506da2904209840b173e1e845c487331495032619a84990cbe0cbc04c889f0e6e0cc454b859f0aae086c0a682ef049a0cb204cc7c903f207d41f08a830f01016e056862d0cbe032400e8817099619943d387a10d9e1d7c0a1811d00b6168c2cf85991122227444f85c5169d016e10d82f105ea0924196401f8c5a197c19980a3070a0d2c197802d084e069c31d82230c8202640d8805b058a18fc076803b00c6007c62b87e1039606ac06e82ef092e014c196819b0235007e0d882230c9e007c0ea81dd01ba125c338856d046e0b5c4958667124d037616182d71256239c43580dd124d0b0e442885110ee220c06ec9df0ba21d842a24063804a037462b81ab0299016e04c80a3034e18ec1998385065e088c569834b06a200b40fb820907c20b0c3208b9515a6018c02d40998146069c31d8333070a0cbc1118ad30c5a0d2c1a8802d01320e740f981f707c2055462b804705870b0c089439d84460e1456982c50c7e03b407881b90726011c0268c57178202021c9c223042e15b411b82d7125613d44354237910a13d442841b9858a03c40768223070a1f84201896118ad055656980ed0226013405581330101026611183850cbe055402d82c505e203c40848105020e0bbc536821304ca100c1488689012e14ca02dc0ad044607cc02d80bd0192315a02dcad3044607dc1f08641172a1074327862d046e0b5c41684cb1466199452b88e70f4e114c02986cf02322ea40a380ed05de02040dc805b16b20a3c20c8098870b2e9c438415584462b4c32f8641172a018c16280f102120414083821308060cb43448155029a14cc13288f480c7107405682230c9e07dc1f0806301da02f411b82d7105a132c5198a5711ce))) (q (ReplayFast.packedGroup 6 0x23e41d5400186ce0dbc1b4870b0e4e1af436a809d01d20a9c25080010362071411f80c8816300e4016806309062e541c8841d08a6109c07388ff0fce23444438059040a0ad400f8089124e09b42f68a9d0846025457587b10dda1c5439787730a061c64036c5630ad201b41d3842f0e22102c05c406d8a7a14ec30e836706de0da438589d70dae02c40f682a700da06c4064c0c9023d022602c820501121cbc3ad8192811314d41c8841d056a1a544c286a90112281c30382950d7e154c0f642df8c2a1a5416f80ba852f15e4495426d8f2e147c0bd41938a6a0db46068194817b109c01c863b01ce24ac47f87e711a2221c1858641172a115c02dc391083a193c00f802d0a16016a044c41d056a1cec05d86a9156e140c14b405b8bda15e40dc842300b6025457585cb0da21bfc3b9879b0a0607bc52883590c1202240c940b7817a2f0a02cc0390c76088a01cc063003e00e402c82e10c7e00b415186270c8208143f188fb119a239401d8917092e014c22c814b145a160c322878b0f2225643ae87670e4a0c9c4968a5512b620ac4348b6904da172405b860a864f193c0f7820b105621a40e6804e85f70a0c545879485c300e45388039054504f631b891880b3109c1d082a30c4e0b6c2378059149a19040ed8beb18220abc17b80ad019602fc31f891710561db420e8a3303e606bc496888f043a256c0cc856d116e070c5b4865b0f121e543c586f70e1225641748359027a10b202cc2a300b21904170863f08de189c3f188fb119a249448b892d06da162452a81c310561e2c179c9590eba09b2170c641054618fc327846f0c4e249448b836d0b1210740e181450f1620ac3b38bdd041a21a202cc46f05b6189c3de8839107e21241b6858903861e2c4ac875d00b2213c52a881105ea09b6313841d136a10a405680b5015e132425c82af165e102202cc6270b12070c3c5876712b20db423782db074200b432781ef17ba204413688310336032c30d804f064210a40e681df095e03b4557805902250a8e31d8b5c82831d943b187090d460d6421781410851021605680cb010a20aa0a2c62d0289071e05680cb010a20b20a2c4cb167207ba045c62d06da17145a28b96810b0c443ec403980c6007c01684270abe18ec0e3808501160b6c0a282a30c82076c608803b055e02fc1708199007222a432d82f28073125c02985a100710bce31388df08b207a2170c8e90f0e07cc32542a38c4e213c320884508b2066441b82898cb607a654e8adb159d066618c8ac7130e0dea0a2c427005a022c16d86270abe07a4320803b028a185c32b86590cb6066452a895b1822081c24b8053029600e449f826308b219143c487950f161e4439d89850e1225643ae872516e60df41408289055e2b1c05688a510aa319440c8697047e1724281870b023d0a260d881cd0b922742140c74b0ed622d2131cc591161081e4548319130e26e43a141998cb6157c320803b0c4e24a448d88e9117615c422c849700a619140a587890f161a544c289590bda297434281e709ee066460882af03921e1a0ccc49700a61a240a587eb084e02b4067832700721e1c25781c90fc20ecc5df8198828b189c2af820712b624fc0a2891510c617b45ea86d2847f0c340c38280840f189c494891b0ae205120f4c427005a022c16d8627109e09942b88641108a11640f486450cb61e2c41b89590eba0c645638273036202b44e888cf064d07a62b88627028b11643228b7f0f11022e2af892f11ce0b0c24b886b011619040298c1112be0a0c01d814b00720c645f6856d0e2604a62e48b088117213404581290cb61c4c18c8ac7130e1702094c2c310d609fc52a882d061a239c24b850b02520abc2e080ed022a05f4573412984fe0c3447f87e7017e170456387130bda2a742bd87b5165a173c0a281e9043e098a045c2c310d6213413f820104ca15d40944085838e018c00f82070546189c2be81c308de1e243ca878b0f261cec34a89850e12256438d864116e608fc0ed8beb055e0bdc0568289083a053c1c885010a060b8434b8b1d06fa00b428586810c0e17c44a884a1030e0d64045808507590a2648d8c5915de22c211fc6270afa070c3c486950e7611bc15a8b73047e053c1c8828905c3185416fc67b0ac50a26281850107221074313857d03861e2439d846f089226141be87930e361e2c3ae89590f2a1c24016850b0d02181c2f88391083a11bc3138c1105120abc05682e109410a26237857d0362072416f88c90e96026c14480e885c3107405680bf032a1a5c3a589290fbe28044dc818710ce0bdc140c28106b108fe313857d03861e2439d846f16e626141be878b0eba1e54384891b18b224544618a5512b60bec458853506da272c5a7882510c6196c59a81bf036608fc303869317360d62151c207040a071c31d829f00c60ad400f892f11a223fc170895b0dea257c43583190e26196c320891908ae15e41418423165a16f42e783c8840f18ec00f82a3040e0b6c17982f58c822112179c62705db070c3c4839101290a2635e86bf0e161ad41b48086840f071c31d8063003e24bc10382c310d62954416884d0546157c1d085a70a2617b4186827f11fe1f9c468845707220a2421180950dfe1dcc1ac860502fe16dc2e785bd005e25445508b7b04e6187a103c2c310d62134151802d084e) (q (ReplayFast.packedGroup 6 0x1bdc237836d05e603a42fd85f906b20e9c0b08187072d03a62a18baf0c3a186c09f82e68193193c10581ef10a6083440b40a98c6e00e2052c64f0d022c1c3d6835316ed01663fa82cf0c6e203201cc001003e00e405480590192029403440c9913e0b3c49540b988a6120c0a2841d00d9029649a802d014a039c24b80530172192c0ed85a10436099c1f0820302320044328802f049a0a445f98419089e0ef205cc0b90d7603a4167892712be15bc06440e98bda228444e893d0c02222c57787b10e4a02c44a240e791220b3c47340a58bda08142bc80e703b603a435d8199014a0b3c46887e711fe20bc4af8713105a0bdc191865b15de0a6443587b50f620a0c38486fb0e4a18141ac823f14b60b9c2de85cf02fe087c12540e98af218b432781b9153a17343d687af0ece25fc0f781c3105a013c43540e78af202e435d80a5059e249c4af80c9864621ac14185c9165a0c6430f40a5884e22840c1860108de0a24445406d8e7a246202cc0a90072000400f806d00b20216442805b858e227a02cc01f000200e4054806d005a1264064859f134e193431c879f00b203940298a9b077a0e0c20c85270a42147408c811b006e20ec05280f9139212b403d83f5142e119c1484059803e0004070864f153a1ec438c87b30e5218b404285ed0af2115c1c88169034e2dcc02c83fb10de0f4c02d40c9805a109c4f68a4904c203844f880c90b4603964bb88908193109c4f68a4904c2038401686870c7202142f685790722032404a865b0e5e1d6c3b980fd08ae10742bc8193016222543e540e184a22222042c87f058e2262036c02d0932109c03680bd01c2021447240e18b46014c3cf8c12817b12640ed859f017a2f242ab879f00a6192c1338beb077a093420c8290810b01b401680b90c72126460884270076021420e80e1112223a412b88e3040e14d432d8be115dd03862d18c16810b237c48d85a313e101b621383a10c7201b420e8457017a03843f188cd124a1614318836d010a24b452a895b105621a45b485c9061a05042a1854d166218540d88b07055e17bc05681950e5e1ce439a89850e121c94341823f0c16102c565408586da233447d87e308ae10743278145010a20ac5338bb516d20c8415640bd83b6167c58880bc81c30e441d0802d0932109c2bc85ed012a1dcc60880bd0172032432d80fd01c224a418c8987050103862bc8c15016206c412d82aa819315e41c88457153a01643d8889d0e322a3205cc64f153a1eb43b3862d04c207bc105824e80db0e8414f8643084e22f448b8579182202f448a80b90c621dcc036898506322bbc38940bd83b6167c44740b98bda245431880b100da256c43140a98072000400f802d0fea038440582cf101a012c3fe85790c72201420e845707220164306864f0cb6203c3fb8687063210d43e5880880b32a745bc87b305721ca455b40398002007c01c809d00b213e204ecbbb0bea20ca02cc02d0152027406480b90c7202f420e805881731834327865b00c603f44f8868714aa2b1c18c82730ada16740d889870cea19dc06780b90b6e13540ad87d3050e06ac3a340bd805a02a424c809d01922a743d6876701ca16744d380630c5a07bc10580bc81cb02a454e87b10e4a1c643d685ed0172161c318853504c207c405886b300c60adc429832313ee28040ef86b68193263c448409d8152027431c8058817b0e3406582ad0642214c1658830813b00b420e8457013a1834327865b00c603f44f88687158e0c642b687cb0cea154405cc89d0596212204ec579013902a644f82cb1095027622b841d07222a742f6809516f21ecc3d88aeb0ee600c4394871907f62adc0d382b9021220d2031c84f0596228a02cc8990596211201cc8590fe9000631f803900020b5c3e286270c860164031801f005a22143208b950076116404e8877092e014c2f6857703d22b3c30a865b0f121e4434a87250aca079c0548851050602c43048883080e16841de40a9870a05543f08343015102c6141894e813b000401c86430c822e5416b88850c4e007c2be82ec800318fc02c803900c6007c0168427000218ec44387e91256239c073809d125e19045ca803b083a02e4058865b0e260954435831d0fc228fc05440b1953a1eb43d88719016102e602984970fd2249c5f685a1002203b45c688ed077a02a408c85270a46288c194867681631d7402985ed0fd2221c29a856f08e2297c359886b0526055438982c1068a23cc51180a8813b014c495864f011228344168b8103dd02260298497125603cc076803b04c22fb2036c91b04c22452000c059040a00e403182b5003e00b428584270c76221c3f488d10fce23fc49580e7017a24bc14b809d0c822e5420e8457072201b430c86150cae196432d82df0e261bb437f87150e5e1d6c3b98193124e02c42f685630ede2ecc39484f70a062adc06f800114460e9c21483e101c901b61c88457083a109c01c80e711fe1f9c468888700b2081415a801f0112249c2f68a9d0846025457587b10dda1c5439787730a061c6403680b185422e4c0bd409d925e109c01c80e711fe1f9c46887e9110e01641028063056a007c016850b08a6120c5ca841d072202c430c86150cae196432d82df0e261bb437f87150e5e1d6c3b98193124e09b42f685630ede2ecc3948503156e037c51183e10002) (ReplayFast.packedGroup 6 0x2f431b82f7121624342b7814312220c64191871310c22f4c09440678596225a025c01b053e0004401880d0fea0cd403687ef0c6e202c0a5880f02461fdc32d8067100e18e4402804b0289019e03380650c7220243fe808b1009052e03687f5066a097432787ef0c6e202c0a1880903b6167c31c82af17fe201401087fd03ce0e442bc8b7882472b1c064c273018e08b200dc0010192048c31d890f109a00d4246801a828718ac00140c9853e00040a181230c76243c49780d301920ab41578273178e1c4c32d82a304fe005c24684e112ca17044938575063d051e06d80c70f0905162c987fc82870a8c09180170002050c31d890f118220b20a1c123002e081400083110c76243c2bd85ed050e034c2468b9f055e10ec49381e30b820dfc0768c090295029e06781e3055d00ce01980310acd009618c82ef17d2050c15582ad13722b4c01280a707ad050e4ad8b590589050616688a0827f074c552413d864a287c47e40f385fa0c340798a6f0fed01861e185cf00c2089c122413b8b2e23b2097c5ed15461812095c62d15a104862318bc4823f073c61b410b82f22aaa084c56f02b5040e00288208203001408540fd801e24ea07cc62b172d03d6062898c81e704ec37e40eb8c5e08d205bc0cb016d03a62708528819321ac16188868187256c3f940b994aa0c645f482ad05de261c5698ac7019e06ac1ea813700f603c43ea894c816b05f42038530816706b43f940af8622221c4358713032209c2054c311061e0bdc12e82ad1476261c15580cf045e204a052c5ed173e0a1c00140a38b6e29ea033c6870b3e019421a89f10fe501962d189f280bb08142af800305ee0c2c1888a110fe6205424c8065033602dc08d8067008e01743bd40038ade17b42e2864f1482206c1988b410f360a2c13e83f70d2a261452e86810062068c19a800281331b640f6408b953a260c546406d85961fd2033c07d02ba0564033812f0ef501a658c89690d1d017626b84e70fb500e618784e8800710040f640018072000416e82cd1142000c2138b5d05ba0b6442682d5110e256c43582830cbe03ec02e8283124e08042e4856f02b60de4051405d83b60d541558325105a061402cc33305fa191a027c0f5025602aa001c00101f600e419f82cd05ba228416c884d005a142c02788e700b216845ae82dd05aa221c16c884d03b60abc05682ab0186193c31688ff0fce000c331879b0f4e1e844c286cf0e662c4c54e8b0f0c0e1c4c19c835116aa0c5c435882d0996050c0a3852d0946017405940038c9e16dc2e6802f10d6235c1a4800280b300e400082dd01f60cfc31682cd1142249c6198b5d0ade09841a58bbc809f000416682dd007222845ae800101f600e419f864f0c5a0b7416a888705b221342bc804f03b6030c1558bbd0b9a21ac1a4832100071c4c001882c809f15e400080fb00720cfc327862d05ba249c61982610696075201cc103000100865c38874800707bc199877c8003007c000803900b202a403484f9126a00b42138021059e000c07c80990c95000e01082cf0fce234427c84f1126a00b421389270402000c35d882f12be20b417b831906461c4c435865b053201b407384970b36014c04c8217043206c41528671055223c413b838f0116045c08d813d04b2037c027841d0dfe1c042e4873b0d521b94123844d0a6e018402e8aca8133014c24b81f903ea0f84550811a81170f8408d8115009a03ac040406d8742008416780030d7613e44af83190e260a6432d832310d60bdc417882d084e080449387e711a213c401685850506172458385e70132022c1ac817d00da0a94154811b022a084410480ef045501b631e806c8117196c58386ff0e0a1bdc4c2872506061a0c305812502ce104c2058b8880db13e44af806d08ae022a04cc36d053213e4167895f05ee114c241806d083a050454081b101170abc17b80ad154206540fa81af02021cba001c021059e13e449a802d0c9e000c07384970b36014c04c882d03de0c443d38709009e046c05f8aa10b5607d410b404f82fa0f841ac81f91749000e010864f0cbe109c1678201124e23fc3f388d1053e13e4278802d0b8a161434480a50bde03a405c8003105a066c065804f056621ac17b831705061c4c5478a1b080e2d42001c5850b8a0db40f784cb06221e8404587330ebe150c30d8539086202d405780030d262e6c20240b989f2193c074836d090602e4036882d038e0322074c5850362074c045830f10d5032647f87e711a2013c159886b05ee0a0c5da40998336032c08d402189f224d401680f301ce125c2cd80530042076c325855903f20e0c1f080990235008607980e7084e060c450888d11261f1c27c802d113a24f406486bb0c022f9c445865b05fa00840368459157e03a43c487950b72171c4c287090d021a0c19e85fb1596061c1ac402180a6166c24b839915320ef44db86710832033c010821b056607e4191829081d3196c20e8459157e1e243c586f7130a25643ae86810d0603a42f5850106e60dd414d829d02420b9a064c8a1127a13e4213818301921e844bf864508b218f403640f3884e060c450888d11261f1c27c855f0742162c0e1878b0ece032435d860117ce222c079889d01f3076c2cb8c11111d03ce2c581c30f12261432d8681067a0bf43c9871b0f161d744ac87950e12)))) (q (q (ReplayFast.packedGroup 6 0x14c3c180c5124e168443d40c58006203402980670036221c00b84e1091a2594056878303e6031407e80d6818b065c5d4405f810a000c40680670036221c00b804109c212344b2842711ce190448c80c50262022431f8783125607cc0e58391035e08742bc806100be1c4c149805180a22c4a02fc003010a010400d8887101a005c062806709c212344b280890f06072c4738641123218fc49583910af2109c09881f3035e018404a87730dc617b410e81a10fd223fc3f387e1046221ac1f08b330506090c120812f09de18242e785bd05d620b420389c300be025e29580df12ae13dc3ee844c80c317b40f981a10006203410282b500ce005c270848d0fd223fc3f388d1065e0ccc19c83370cd6270c38980cd01e2041c08287e1046220b4109886b010209dc04b80830a562c0c35884f70db21b840f6856905f21b2c37187af00c22b8c33f40c5808202140628003124e190448c88e701c21c4c32d808b81160a8a070c003101a019c00b804109c219ac00189270082021400d8887101a019c00b848d09c2259406887830fc2035e4358255054503160018927101a019c00d8887002e1384246896506661c4c31f866b1256034412a87830fc221aa056c0d1099902261c380e08083006c001871f00062034020808500a624bc327801b110e0c2c45c801700ce12343f480ad01320dfc2d083bf083203143898293011219942578942818b02941a2854e815b000c4978085018a249a044c003101a02140208053125e006c443830b1172005c033848d0f4e1bbc15380ad022e18fc04440c58006081400d88870616027631f814312550106001801b0e3e000c0208085101a019c00d8887002e123431f892b013a24bc327830b1172035c0628665095e259406e8713052630a437682a7015a10e206ec003101a006c443892f061622e400b8067091a1fa41a2834307c20204026811902360af406888ad0f06072c1c940d780060104042880d00ce006c44380170c7e24ac04e892f061622e43f480a50e2603144ec84af18521bb418080ad0cd503163278b80814b123417180a5018a07dc1f0839501ae315a020c00300361c7c001801b110e24bc06e80eb0006006c44380850c820e6c48c82b5124e027410288e7125e193c18588b911fe1f9c468879b0f42261438b875f0d02179c091871301ca24ac0fd856b0ada0102091c003101a019c00b848d010a1fa41a2834307c2020402682c102310376001892f0036221c06e80eb986603aa070c0d1087d0376001880d010a0ad4493809d040a239c497864f0036221c18588b9002e019c24687e711a21e6c4c28ab109ee038406e8713054603962b9812281bb006c001880d00ce221c00b848d125e02744c28ab109ee038434a892711ce0c2c45c82e30c7e24ac06e89cf03ce0552070c7e917562e5204ec085013a0266001880d066a22841998713065e006c443892f061622e400b8067091a1fa40528099018b02941ce82c503ba0532052c1f303960e72051c5ed0af2158a04ec32f010a0ccc3898003066a2284406863f0036221c497830b1172005c033848d0fd203743f08155013307dc1f0839501ae1e0a042c0030036088a014c02906c5019e00180658002243a02ec67d0ac5000e00d806700da0314001805d0c6e167c3cf863b002e27c446083e7010a167c31d863900ca0f4416380e101ca17b4317857900722ef4051885280cb167c43f886f1112205443b83350c9e0c442bc8391184202543d8879b0e32193c2f685790722158c3078663014608da001c0030036019c062801700da017431d80e10d0e1384032405d80360272001c01b000618ec524405b81321c82001c01b00ce031402e80a50c6e000c31d805a80070814317830b0005048e14985350f361e8437b8695130a1aa43af82e5139e181c2128633034a09a206bc04701a2046a052c01b00ce031402e8c350036019c06280a501ae04a2020c64f06162ac43408bb50a0614042f785ff05160aec34c836b0d5603e40e080410752110c1d740d785a60172052c01b00ce03142af805d0c5e0c2c2c380a480bb01b4441801700ba222434384e1013a019603282b080bb18ac32f809d040a274c001805d16c1027631d809c818b031400089e8818b006c05ec00110f901b624c801680cf006c0b94063818a035c3c2404b85fe0c3c3fb82710fe1006e000804b00c6243c0698017091a006c4cb892e8037012c0008063121e006c450833501a6019c4268a39002e1234069884d124e051408d817d0c5621343278405017a21aa033c063003613c2031c04b0036019c031806d002e124c0698981109e28e40a5406d802e034c533864f092601b431b81231472212c5c080d316e210e441884af1679048e19a8a39106901b60698a6700da048c24980d3029710e40a2811b0a4a288404f414580a6011c5ed4123824604a631b884a8247034c533864f0926050c54e88490f5a1d9c21c84af08b6173443380bd83a60aba036c335152e050c60540638096019c00d820500da055c10280d31302018a036c01b00da0b2c605406d8096019c249801b00da02f432782cb050e15ec5968b71097502f600d82cb050e2e8444e406d81a6299c19d8335055a0abc143857b0bda0c541988853113a17341a6860512ca2fbc3ba40678002012c00d8897066a005c03388430b1e) (q (ReplayFast.packedGroup 6 0x172408440e1898e1a7a06ec1f301f900de01b89be81b716fc5d1886681af16540e881e306c9031616e82db0fdd02e60ce8016816b0e442be8566815f0d741af8448815b171448540a583960852032c06506122142032c30d060e2052025cb190c9e240a016c80f17fa012c188830f05fe1fb43f882210fed007e00d800110060294411805d1086007c01183250b1d007e000805d1086029441188031222007c2f2830f10fa0834430401f8002017442180a51046006c401801f10c20834011401f8002242c00f8065005902960008803003e0174052890b1086006c16782d7112e21f44ad88610b1e0c64457865b0c7e243400d857108c1029648589110622006c16788970c9e050c5398a6a813718942c484630c890196488801b13be1e6c4c28ab109ee1e8c39285d10c9e189432186890b0629ac20282830c16114c05a405d85b6006a012c00d000a1e1200fc01b065e0ccc19a801f0002200c457889700462b4c52a831904e62fa405c89871372033c09a802501e204da016c017005a200a02dc0011005007e00d833505b6007c1a5890b112e244431f80648037022402d88a1059a006a02dc01b1706022402d882d00ba006c03b83251705016e044801b014a015c03b801b030a022404d805b06321c4c02c82a281370a1c141884d12b621aa045c3190cf101de044808b110e022403b802100ae006c04d809d86fe16845ad40778112006c0528089124e022400d82cd1142015c02d82f705b20274497406582862432030c061102a0c6c4284061862e0c54409405d80360004487805b85b20314426402180b61c4c010808900360b3416c82d511422134443863f12b604f4495886b105a0614141805880b70224010801b05b20b54000884d110e243c18c80c480af02240324021803602240a08089125e016c02b86410041015e17f805c8043022400d80a500b60224473806100ae246431f892b0002243c1c8801b01f6076c15780db018e03643c1882d03e60614010856d012a1bfc1ac8277050621ac1a480ac80af190402b405d8616017202bc3330e260cbc030805b0112006c07d82d50002221c48781db06920abc06d80c70f0607cc4e181af01ee08c403b80570522084a02ec30f015d016e044801b02821904044892f00ba1c4c19980610036239c02d892108ee249c31580fb1232127c03382d5073e20b4443890f01b2049a02ec0610112016c490892f124e017400d818f0c56193c16a8001110e243c062831501b90176320806100360224473892f124e246402e80a481370b64426405b811224bc493801b01f6016c389833305fe0184000890f059a228416a88870c82035c43585d117ba1e843af80c50656138c06c843d06ce18ac15781b10a9618740ec838b07ba0814152809b0f4e1ba43cd89850dee246447f87e711a203840c28181031a0d5c55882430a021972070c08900c2249c02d87130002243c00d82d5110e0b34450892f05fe0ccc315864f01f6035c06ec40510d5035e48c88e711fe1f9c46880ad04ee2ed2062c6a711f902b60e982af01b6031c3c181f3042606bc02b822900ee0d1c57c89c280b7022400d81410112249c030801b0112016c052c2d5110d016e044892f0c56193c00d80a500b60004487847f13322d54416816510d5016e15a8205011224bc315864f11ce23fc468891916aa21ac2e88bdd0f361e8434a89850ebe2ac43408501054614d42b98607139e15142f8854303660dac02d40a5811224bc473851300bb18fc49585730a6a006c232839116aa21ac5ee879b0d2a017405d40618112018442640998a76158a04bc0011085022e16a801a811318ec030801b01fe0b3441a4085862e1caa033c64f1861018616c801a80a318ac2e88a9e80830004486401b808206c4001880d0036005c033848d00a201842708965015a1e0c042884d00be249c062871e810b221c52c81b506fe047c435406180a201040d88003101a006c4438067125e0c2c06b884d00a6017c4938143125624e42cd89f91141017e2d089bc80a3000c406801b110e005c033848d084e022c02f84e10262022406b884d00a2000c06b884d01162034033801b110e005c02f84e1008206c458d886b03760a0c030871f09c22c6c435848d0112068447387e911fe1f9c32081f3123206bc31f823112560f842f68579072202543b9812f0c1218141758407081616f404b89c280c3000c06b884d01162034033801b110e005c246805f09c20224213813111ce01040d88335114219040f98919035e0a8c1c8857900c1017e00d8003110e24bc45c830b01321c4c04284af0ee21e6c4c28b1300bd021604c80850036000c443892f0616019c045880d002e123404480518e3e006c00188870e260a4c1998041036207cc0d7821d00a20a8a04cc085000624bc327801b110e0c2c45c808b0132029425787710f36261454e805e814b000c00d871f00062034033801b110e005c246808b12ca0214497830b11721fa431f80dd0149022604489650f05035e00d80031875022e0208003101a006c443801700ce123449381bd10d6035c27080e108a21c4c199871f0e26196c473864101162462070c5e11699035e001801b110e01044938a59125e0c2c0a1805f925624e431f88a080830104001801b0e3d0106001880d00ce005c02084e1091a2594042805f015a) (ReplayFast.packedGroup 6 0x96311857d01c1008e05c8080803b18941d08589025a114c07081828033008c00e8bd310c20064488830f0b9a006c31180250aee27f200cc01b00ae006c00e80e3004e27740ed89e300320c6451c80a70f3207cc32581af00860f3c1c485e280872a2411c821300f201ec13781070bad0096012802780ba210a012c0e3004a076c0a08043111e009c51c402581c6006c02e884303b602b40a085590082031c10b83b1004a16c41358158818f200c0a582d1112d0066328898700321e62056c1db01ae049c4f1814d0f3102962318a2a811f06fc1b88548810714d404185830c4a190c2e487890f161e4434a875d0e4a27442a1860b036206fc08483a30742281c00681e7011d015e16e8802803b00742db80a500ae2442052c0a50112243c4a98ac0814b0c844118089121e04dc45782ff018e188c32a801d0b6e029405681e105b60b7415788431006033c05f879903e606bc2ad86410c96092448388dd071204d423183f107da043c08680e101a9031e09d8896803b006c00e80c71045025e0b88096803b04dc457801d1222195431183050cc61e6c4c282cf112e2c4c01d40a58b1a160c2bb88431216074c020401d803a015e1918674803b007400d891112b6210c57989110646291a00ec137115e038c02b890f0276225c0ab8ac103c228e44a9824d0436029400e879905ba02fc40141578c46195417f86630f36261416d88431626050209dc7bb00af190c02b41378692038e00d82dd003d031e16d82dd05ae210c401820d10f9025e137808080ef064c4a14075817a076c04b402180422542038c021099d01be0108726806f008403a401580422e62009c1a9006d002e00980150016005a034c1db135501560ed89e28097076c020402182ce01dc02588f70042240c2e2858302d1012e0d6805500de012c010890307f60ff41fb864f00d22672037c04b08a611e43e787fe80d312bc263881f01b210f202ac04b06fe236423a83670042240c1fd83fd07f20fdc3278bfb133a1ecc263871b103e0e9c06c8591147220fa025c02100962c8c03b404b8042240c1fd83f900e223bc02a80c7009623fc311806f08a6060c32287ff0f121cec034844b01c600ec449406f818e012c03788fe8097015401083fd07f205f431d89a102ae224c41f81eb0ad21b2c02540c78042240c47b85c502d2015602a88f70b0615bc063405580aa15dc2bd88ff107e05f44d040558ada05e443c805511b2162c063c15711fd01560bd80c706fe056c5fa83bb076a076c0f180d300a901c603b80fd00e221e203bc02100ed01c60c881a68043006c01082cf0c82224a010c01b004215dc03888ef08be008407e887900d21d3c16e8b210ffe062c0d2407191de006c01083fb07f201c44758627083a1164119844480e71e24567407180de060c0cf406f81fa069c43c406987f60fe409b40218042068c46c801b0b1218940bc887907f60ff403483191156059c19986850f5e25fc32282cf05b60b742298893107e00d43ff406980d205e4155887880d3006c01081a311b2162431281b102f221e41fd83fd07ee0b6c41f81d310ba17245a38af50c0500861e3806f00e60f041e280710fbe068c46c817910f200842c5813b00d2196c45582db05ba06643ff413b850e0a0c41f813b10b9068e0d181ad81fa21e20d1c01b000223ac0d181a785ba1ffc16d82cf107e00d444941a594aa207a0d1c491033f0b743ff4031806209a20cec50b0939066e285819e81ab14cc06a4197833a03520cac19701a9064e26980d4832311fc06a418f883203520c6c4df01a9061e27180d4830b066c06a4183891a03520c0c4e101a905f624580d482f7122406a417981120b5c47f417383ae01020b4c3fb07fa0fdc3278b4680971ebc02541378e761a54222861b026d059e00088ea82cb11d4567416188c628ba09bc3f907fa158a097c28f051a0202001c643000504261ef83770212105a06bc5a114ed02ee4aa809a81330e442bc85cd0c9e29042f689fd0f362d0413d82850d2a02ec2058098818f035c0638bf4812b1a542f6857707222df404a40a181a604ba002c005014100a6002802881d300141ff4081800a020200bc005023e1e141e683d507ae005c0748136823f0b7400d40e98a161234074811e812b0e442be85ed170a037c2398094808329e40204127824e010206bc0d7008104ee09d80408087010c020415d920a01020adc5950081056653a804082af18dc020415583f201020a6c1f50081052e0fd80408283165c020413d8b36010201dc63f008100de2af81fe804b15ac020400f8abe00ea006c55f0b49001600d864312661f24007863b0fd2001400b800c800b1fa4007813d000a003616e8024800b003c002800d091a00dc0698c5681330264565413d801e0014006813780021e62020c04101fa221209ac1cb139904c624883e6814b07cc052412f890210e2020c01b00820b3c44f41298ca612cc3304041808202244958129123e04bc405848d006a0b6c425412f81120b744954129811224ac285801705ba202a093c0530b36085a082c1051015048e31486251105047e1ed80150016004c1b1843682131c3c396407d80fa1fc2082c01b059e18fc3fa40f7937203da07fc6a7045903f616b801a81f3136446d40898c86022204cc5e9013103de0a382ac81d7160c07c40e58c4a))) (q (q (ReplayFast.packedGroup 6 0x7b2006c01b00560034436802910b6000400d886110a2034c157800f00d2004a00ec0670305003e327801b10c22144069864110c6118c15781b101f602a4156862310ae14fc2c4809b0d3e1e243c589850eba1d9c04980db001e018442a833315fa2ac42808070801f14fc00d80fb0152034c157864f00390036428800110c200a442d801b00761904431802b0036034c01182ad055e28e400781c9014a0032014c01b00022184014802b85ba1fc2014c851092200d4011c01b00270b6c418401189b210da007c62518060c8c433400d830601f40c08029087d002600d80f100f60024006800f055d0026004800f81a60004560400982e2002407880fb055e042c089811500921244000801f03a21e62006c2c5002600ea004c0f1017e004403d81fd015605dc1624005804603ec00f8023000a0094220800901a203043bd803d007e03c406e802b0076006c0228643008e220c2b881230a6a003c4288183001a17241db83670a861d7c3bb8252808f063c00640458046048c01284410076003c015803d00120344060877b007e03c406e885103e6109c44180050432011413b887708c6020c567402b807600140128023110600f400480d101821dec01f80f101ba214406680650102006c023802b111206040f98183058210dc1b389e50ada06c40d5820f139609d43af85e70eee02c201fc03d00120344060877b03e600140c180231106044408c82c50076065404b863b01ba06bc443885103620a0c072403d80120344060877b0342008c4418873004a0ad4102803d00a621dc01d85350ae60e4400d812308c6026c0a787890f26140434a871b140e158c1d585f30be20dac0f686df00dd002600480050306008c0a24009800a060c0118883004a045c0b7811b01da06140cb808100121dec06e885100ca006c023802b1112060421c402b8036081405d8877028604f2004c0050306045c0768009005600a421d402b800a060c0b7811b032e02040c280231106009401f885100ca0f2c0c0818d111201ac31d802b110e0e0405d887680470014011800110fa060c48040238046037c00d8025000221f405688770076118c1c880950f122b3c30786110cd2028a011c01b0a7e0014012844101f6081401d800f000221f403c8463072202543c48acf0c1a183c59f80a300fa1b2c3bd87af141d001605e8005015a00942208bd10075001600280f1009e02040368023007501b601284fd0112221c091845f000a037c036404f804a13f44418089110e048c22f800501e2037c027806d8ada19143c4873b130a111c30b8b430bda00ea027c025008e014c43b804d814a00ea023c1f7042e08640d88277025e2144072803a8047220c04488870246009422f80bd000a03b4220800f0ae219143c487910d2a1c940228877139e079c011840f10a1011602684910e3a0ef43bd81f30121008e07880ed009a011406e877a800b008c4e182c503ee011c40a804f000a02dc0364047808e02f2036c0250882045408980530c760672023c025004605744e180470ef60304055863b110e13f403685d7021e05b4438805715fa048443b406d809a02e4089404783160094011815d058a079c02380d10226045c2298491092621dc443857d00da1d4c012894b02ba1f0c43980b909fa13942eb807f031217cc2f8815f0041013e40a80f502022624040804f0ef501b6365897f016a183c013402380da07dc05e8103003601b40a581f303ee1dec071804701a20d14011811280db009422080fb040a01b41a18871017a2bf421384fd00361ebc22f897f0076003c0908abf00f101b603680e90ef602f4081c0c1015605dc040834701720e52074c32f004a004401d863b110e02f427e80e3068a020402680b90232124443b80a50242183451440e3804a13f4438834715fa05c4090810700a626c2036c103008e0cbc012806d017a221c068811301d205c405c8213043202040ee856d0686048c0718870822301340cb8118804b190401240f5902a02dc2b040d7818202aa063c62502ca1e342074025803631140128825003603ec06380cb14aa007c48a891b14ce00d4327845314d5009600d80fb01fa21fc063801f122a034c4bc80350c4a0abc17b84530922060c0d881d3057e237c0c5886301da02ac2c480250076047432288b10f121e543c5865b06661bdc384875d05d20d6411e89d0818f28e40698110804b288c06380d713860d14040804d017204640128182818f288c07a8183022e045402680c681eb03d40128117022a0134087819b08f604b2012c0f5104a006c17184530922237c07e887f0076034c131891b14ce193c01240f5944603d406685610202020423d8778825b1de406b899482230004483410f815604cc5118080821b041c2bb80fb021a0b5c43b805511c6007c3128641006a237c2298111030619141ca8789160a22a2086c10701f6043400f810701da03040558113022e05b40c182d710ee1a9c0a480b90335043602a8a34807f0a3401f410780022374083874301a2303c51a41078002237416b887701a6072415740e388a603540c140d7818203443bc40d58c8a2b6c57840cf832e031e0ca8080815b1904098800f007501f60c1818112c9018e3fb87ed00fa018a042c83710220214421407990fa1fcc41988770262220a02bc0530922046a013c4750c89) (ReplayFast.packedGroup 6 0x1894013400785b6001a00fc0010015006616b8036801b0c5c01e400b8016006c32f86430d120062005c05d1086002c457891100360b5c16e887d003e0c645f5400b8036190c01581630036244408f82db003e006c32182e30056002c42182d7059e21f403a889700aa029c2c7800d1472005c336855b005e07cc0d785a100620f3c1c4402b8032243a014c03310dd008e1b381b101d5002606c803c800f190c11180c5000e008c01e8a55109e00244248a53108a0004421808509220bfc01580bb107900263218223018a008c01e80cb000e0b5c1578009090201d2004c6430446008c06284f9007a032c157800705ae211403a8a55109e188c0044023800e190c27c8223018a0b74011860d0c26188c3138625109e210c424819901e6034c0c18481106e012442280ed01ae047427e8b1506660112011c64309f20144003864309f203144228001108600262488183009a20f2003c643044613e4062804b0012001c05f80ed022a00a400082af055a02ac421814908722fd4255802d004604e2028c44105e9012e025864309f2088c0628641108a000442180d312f210ec21c8049055e0bdc1b388490362073431285710a6a272c028875d109e1e2c5618180809f117c06a404b8c8600ec27c404986f60aba022cadf0f69010e066803c8083061c01e40278b12009a01ec0411052010c044882d008a00f42b887910e4a094a023c49100690116044882d008220a4312803d0ae2000441182cf0c8a0b5c16e82db102e114c40a87ed006a2042021c0430002208c044882d05ba0b6c3f688110043034c01082ae8087022462f4041808220540008823011220b416e82db0fda0b244084041811209e201fc0d3023e051a01ec03b102e022432440398002242a018c23b008500b611d81e4801b256c006402b92620032011c315001900860e9800c802b0c8c00640118036031400880fd0fe603dc02d4011805603f43f98011101e002c19287ed00c200c440440118036197c00580150189002e015801b0016203c327862300220b5c06282cf0fea008419981e90075008600687f30166254a008c00b101e0c3c00d86230c9e00ac02d82d7018a0b3c3f987f5002229ac40440118f6e1fe40ed805f0ffa00ec32080991009002e00d8a1d00b60044404801b0072183401085b70baa17742ed800d00160a0c01187fd0b16019432f8b2d066600b2010c0390c26183402d81810022202400d87b70ff200fc04582f706460c943fb800d0fda0ccc14182db00921fbc3da87b103b61c2437d872500820d6411f82e705ca17b42bb817f024a089410f8609160e0f8c010403980b6060400888090056006c01c808b0fee196c19982db03d2011a01cc03900b6060400888090056006c2db85dd001a0a0c4a187fd0b1619143c887250c0a17b4082403980b6197c015801b02f61ff42c586450f1226140828b13005b00b43fb401180220412016c319053e006c321805b018a03fc01e401180361894015805b084e14d42b886450f121e2c3c88695130a1d7439285ed162602c43fb800d00ce00440bd8045151a1ff2015c10500b6006c015880f0096202416b87f3005a081401c81428097006c062805b003601643fa80fd00961fca015c10500b600ac3fb833315de1ec4392804f101200c402b404b813a012a027c01b0aee17b4058800d05ae030c062402b820a006c027880900b21fd4033802b00c5019e18c831d0fe60954006406380c6041400d804f101201643fa845300b6019c1418287001a1fbc4ad8a1c80cf00fc2db85350c4a15dc2f68605165a1dd4197875d05de0bc4559801116b205d2027c01b00b600c402c87f50302114c0274011830200fc4a485b70bb2002c2a183670021018e32d87f70c9e203c00d864300b60b5c062803d01921fca02cc2cf00350056102805b0036203c00a880905ae1fcc01c8143020900e618782ff06220034031813f0fed00c600a802d818a006a00ac01b0f6e1fe402c880f005a193c311803900ce1e243c58791006226143b387250ee2290410585b7001a05cc2f6857703d22c3c19c850d002a1822033c01b0c462b3c03240398036188c02d810508ea17b42bb87fd00720dfc2d0800d03ae15742db8bbc80b3006c321816300b6016433b897101f1016600d80590fda0c9450e4059803628740c5801b06460c6400687f705060164032c03b13fd018600d8625155a006c16b87f306321fdc1998323001a062c17b82fa80af0604229805b00360b3c3fa804f9286012e32087d08093006c34085ed05b6011e02587ee807f060433c40378112221c16e87f30112221c1678ae1000a21ba019c089127100c63c987550f161d9c3c4898509662bdc094402b8c82251a007c4630a6a18942c4800f005600fa007c4630a6a18942c4800f0a9200ae3ae89e0801f0e4423185350b1206dc0d98031001e1d0437582cf05ba00aa018c4630c4a1a54039400f8722118c3128589001e021c38d87930c89003e4e785890a6a06cc0db82cf0722158c12f803308c6003c01886dd06be02bc01b816b145d01164018191100900fe3128589011d00f61aa87f280630e442b1825f0066003c01886dd084a00dc224816b02c100ae007896f0d5a1b72014c115011a045a006c01b001a0b3c429402382f601da009c0d300ad003600d82d70019003e2b1856704be)) (q (ReplayFast.packedGroup 4 0xc36187a10ebe18ac2e485ed0a6a15bc33383311682150c0df82850211003606981448013000c17b89df0f4225fc013879b130a0034004801511522bf401240098012004a002c0050051004e0098491005e10e200cc5830005005e02182ac802b0b3c44840038066006c01c8003001e188c1678007006e227401a802508a60072001c01b006e00e4018801700060ab4016801b18060054023802500760294471400384ca03ec0014017801200e200ac2cf1139003e00d8019003e006c01e8007059e0b7400b80110632034c007849100a6011c21c81170676222c44e81810c4a05440778899127a013a007c01f0036001c00b802d002a0c6417b82dd0022190c00784af0302062c01f803501ce0cec23a86a0807f007c00d8007002e00b418c8015001e06040c584af05ba00442298481007e009427e85150e9e00ec4c2810d018e3072007c01b000e007c16e801101a6028421e843906ce060c01f802509fa00ec086800f0242307201fc01b059e190c073888b11322274572809a802f26e4353803f17ca005a01ec01b000e006c601801f0c860cfc297803d008200940c1804d11d1010e4dc803e8083190c19f8491007b14bc01a8006806f0b7440440338032006a018c1830086010421c402f82a600f2016c325007900ae31180e0804f) (ReplayFast.packedGroup 3 0x10016006c16d80050066034c00380090092000a004c0550007007c00a8003000a008401940058022006a001c01b002a000c008801f074200240028183013d0016002801a8007006c0088033002a0024007864f0036190c001801f084e060c069800d006a046c018843b019e0c4c1b386c300261e840aa875f01d606c409380e6800b0b5c0024015800e006a004c01b0012004616e80108013003c00d80030066172400c864f0256002c00b80030b92003c00d80190c9e04ac005803301a60bdc00486c300561e84229875f0876008c15740138c9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h56 h63 h89 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3950,(R u1 Z15 1),(R u1 Z15 1)⟩,Z968,(R u101 (R u71 Z1997 71) 101),(R u56 Z2875 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4027,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u32 Z1196 32),Z2253,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u28 Z554 28),Z4127,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1507,(R u63 Z2394 63),Z3615⟩,⟨(R u32 Z764 32),Z1753,Z2657,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3970,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1028,(R u57 Z2074 57),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u1 Z398 1),Z4047,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1300 28),(R u37 Z2278 37),Z3333⟩,⟨⟨Z605,Z4150,Z605,Z605⟩,Z1543,Z2475,Z3665⟩,⟨Z811,Z1818,Z2689,Z3876⟩⟩,⟨⟨⟨Z162,Z3989,Z162,Z162⟩,Z1097,Z2170,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z470,Z4086,Z470,Z470⟩,(R u123 Z1386 123),Z2342,Z3434⟩,⟨Z665,(R u63 Z1572 63),Z2557,Z3721⟩,⟨Z884,(R u37 Z1873 37),Z2760,Z3902⟩⟩,⟨⟨⟨Z267,Z4008,Z267,Z267⟩,(R u7 Z1149 7),Z2230,(R Z3179 u64 64)⟩,⟨⟨Z500,Z4107,Z500,Z500⟩,(R u28 Z1418 28),Z2367,Z3519⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),Z2600,Z3780⟩,⟨Z908,(R u37 Z1907 37),Z2799,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,Z999,Z2022,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4032,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 Z1201 56),Z2260,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z576,Z4133,Z576,Z576⟩,(R u32 Z1512 32),(R Z2434 u127 127),Z3619⟩,⟨Z773,Z1760,Z2661,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1050,Z2138,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z424 65),Z4053,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1331,(R u101 Z2304 101),Z3351⟩,⟨⟨(R Z625 u5 5),Z4156,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1547 u96 96),Z2482,Z3675⟩,⟨(R u65 Z840 65),Z1841,Z2700,Z3880⟩⟩,⟨⟨⟨Z182,Z3993,Z182,Z182⟩,Z1104,(R Z2194 u59 59),(R u123 Z3084 123)⟩,⟨⟨Z477,Z4091,Z477,Z477⟩,(R u28 Z1397 28),Z2347,Z3449⟩,⟨Z681,(R (R Z1604 u96 96) u127 127),Z2565,Z3746⟩,⟨Z892,(R u37 (R Z1888 u5 5) 37),(R u56 Z2766 56),Z3906⟩⟩,⟨⟨⟨Z293,Z4012,Z293,Z293⟩,(R u71 Z1163 71),Z2234,(R Z3184 u64 64)⟩,⟨⟨Z514,Z4112,Z514,Z514⟩,Z1471,Z2371,Z3534⟩,⟨(R u7 Z722 7),Z1723,(R Z2619 u59 59),Z3786⟩,⟨Z924,(R u37 Z1913 37),(R u56 Z2807 56),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1012,Z2029,(R u57 Z2917 57)⟩,⟨⟨(R u71 Z367 71),Z4038,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1232 u96 96) u120 120),Z2264,Z3319⟩,⟨⟨Z590,Z4138,Z590,Z590⟩,(R u32 Z1516 32),Z2442,Z3645⟩,⟨(R u32 Z778 32),Z1773,Z2667,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1060,Z2142,(R u57 Z2954 57)⟩,⟨⟨Z450,Z4057,Z450,Z450⟩,(R (R Z1339 u89 89) u122 122),Z2330,Z3384⟩,⟨Z635,(R u32 Z1554 32),Z2486,Z3708⟩,⟨Z864,Z1848,(R u101 Z2729 101),Z3884⟩⟩,⟨⟨⟨Z186,Z3999,Z186,Z186⟩,Z1123,(R Z2218 u105 105),(R u57 Z3110 57)⟩,⟨⟨Z481,Z4097,Z481,Z481⟩,(R u28 Z1404 28),Z2353,Z3470⟩,⟨Z690,(R u32 (R u28 Z1612 28) 32),Z2580,Z3759⟩,⟨Z899,(R u101 Z1895 101),Z2771,Z3916⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4018,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1172 71),Z2238,Z3204⟩,⟨⟨Z525,Z4117,Z525,Z525⟩,(R (R Z1496 u89 89) u125 125),Z2375,Z3579⟩,⟨(R u71 Z739 71),Z1728,Z2649,Z3823⟩,⟨Z944,(R u101 Z1936 101),(R u63 Z2817 63),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3964,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1021 u92 92),Z2055,(R u57 Z2925 57)⟩,⟨⟨Z386,Z4042,Z386,Z386⟩,(R u57 Z1248 57),Z2268,Z3325⟩,⟨⟨(R Z597 u92 92),Z4144,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1533,(R Z2460 u64 64),Z3656⟩,⟨Z795,Z1799,Z2682,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3985,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1073 u69 69),(R (R Z2166 u105 105) u122 122),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z460,Z4062,Z460,Z460⟩,(R u28 Z1349 28),Z2336,Z3390⟩,⟨(R Z649 u69 69),(R u63 (R u32 Z1563 32) 63),(R u57 Z2497 57),Z3715⟩,⟨Z879,Z1867,(R u56 Z2754 56),Z3896⟩⟩,⟨⟨⟨Z190,Z4004,Z190,Z190⟩,Z1129,Z2226,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z485,Z4103,Z485,Z485⟩,(R u32 (R u28 Z1411 28) 32),Z2361,Z3501⟩,⟨Z701,(R (R u32 Z1630 32) u64 64),(R (R Z2591 u113 113) u122 122),Z3764⟩,⟨Z904,(R u101 Z1901 101),Z2788,Z3924⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4023,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u32 Z1184 32),Z2242,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z545,Z4121,Z545,Z545⟩,(R u32 Z1501 32),Z2383,Z3591⟩,⟨(R u71 Z748 71),Z1735,(R u56 Z2653 56),Z3829⟩,⟨Z950,(R u37 (R u7 Z1971 7) 37),(R u56 Z2862 56),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3951,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,(R u101 (R u71 Z1999 71) 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z334,Z4028,Z334,Z334⟩,(R u56 (R u32 Z1197 32) 56),Z2256,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z568,Z4128,Z568,Z568⟩,Z1508,(R u63 Z2401 63),Z3616⟩,⟨(R u32 Z768 32),Z1754,(R u56 Z2658 56),Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3971,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1030,(R u57 Z2076 57),(R u57 Z2947 57)⟩,⟨⟨(R u1 Z404 1),Z4048,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u28 Z1302 28),(R u37 Z2291 37),Z3337⟩,⟨⟨Z606,Z4151,Z606,Z606⟩,Z1544,Z2476,Z3666⟩,⟨(R u1 Z814 1),Z1819,Z2693,Z3877⟩⟩,⟨⟨⟨Z164,Z3990,Z164,Z164⟩,Z1098,Z2175,Z3052⟩,⟨⟨Z472,Z4087,Z472,Z472⟩,(R u123 Z1387 123),Z2343,Z3439⟩,⟨Z675,Z1590,Z2562,Z3722⟩,⟨Z885,(R u37 Z1876 37),Z2762,Z3903⟩⟩,⟨⟨⟨Z285,Z4009,Z285,Z285⟩,Z1151,Z2231,(R Z3180 u64 64)⟩,⟨⟨Z503,Z4108,Z503,Z503⟩,Z1447,Z2368,Z3527⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1692 65) 101),(R Z2615 u59 59),Z3782⟩,⟨Z910,(R u37 Z1908 37),(R Z2802 u120 120),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1000,(R u56 Z2023 56),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4034,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 (R u32 Z1202 32) 56),Z2261,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z579,Z4134,Z579,Z579⟩,(R u32 Z1513 32),Z2435,Z3620⟩,⟨(R u32 Z774 32),Z1761,(R u56 Z2664 56),Z3859⟩⟩,⟨⟨⟨Z87,Z3975,Z87,Z87⟩,Z1051,Z2139,(R u57 Z2951 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4054,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u101 Z2311 101),Z3353⟩,⟨⟨Z626,Z4159,Z626,Z626⟩,(R Z1550 u96 96),Z2483,Z3689⟩,⟨(R u65 Z843 65),Z1842,(R u37 Z2710 37),Z3881⟩⟩,⟨⟨⟨Z183,Z3994,Z183,Z183⟩,Z1115,(R Z2195 u59 59),(R u123 Z3086 123)⟩,⟨⟨Z478,Z4092,Z478,Z478⟩,(R u32 (R u28 Z1399 28) 32),Z2348,Z3451⟩,⟨Z682,(R u32 (R u28 Z1607 28) 32),Z2566,Z3756⟩,⟨Z894,(R u101 Z1889 101),(R u56 Z2767 56),Z3907⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4014,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u71 Z1165 71),Z2235,Z3198⟩,⟨⟨Z520,Z4114,Z520,Z520⟩,Z1475,Z2372,Z3543⟩,⟨(R u7 Z723 7),Z1724,(R Z2643 u113 113),Z3787⟩,⟨Z926,Z1931,(R u63 (R u56 Z2808 56) 63),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3961,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1017 u92 92),(R u56 Z2030 56),(R u57 Z2918 57)⟩,⟨⟨(R u71 Z368 71),Z4039,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1242 57),Z2265,Z3321⟩,⟨⟨(R Z593 u92 92),Z4140,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1520,(R Z2456 u64 64),Z3651⟩,⟨Z780,Z1787,Z2675,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3981,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1064,Z2143,(R u57 Z2955 57)⟩,⟨⟨Z453,Z4058,Z453,Z453⟩,(R (R Z1340 u92 92) u122 122),Z2332,Z3385⟩,⟨Z637,(R u63 (R u32 Z1557 32) 63),Z2487,Z3710⟩,⟨Z871,Z1861,(R u101 Z2736 101),Z3885⟩⟩,⟨⟨⟨Z187,Z4000,Z187,Z187⟩,Z1126,Z2223,(R u57 Z3111 57)⟩,⟨⟨Z482,Z4098,Z482,Z482⟩,(R u32 (R u28 Z1405 28) 32),Z2356,Z3495⟩,⟨Z694,(R u32 (R u28 Z1617 28) 32),Z2586,Z3760⟩,⟨Z901,(R u101 Z1896 101),Z2773,Z3920⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4020,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1175 71),Z2239,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z529,Z4118,Z529,Z529⟩,(R (R Z1498 u89 89) u125 125),Z2379,Z3585⟩,⟨(R u71 Z740 71),Z1729,Z2650,Z3826⟩,⟨Z945,(R u101 Z1937 101),(R u63 Z2824 63),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3967,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1022 u92 92),(R Z2061 u120 120),(R u57 Z2926 57)⟩,⟨⟨Z387,Z4043,Z387,Z387⟩,(R u57 Z1253 57),Z2269,Z3327⟩,⟨⟨(R Z598 u92 92),Z4145,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1534,(R Z2461 u64 64),Z3658⟩,⟨Z797,Z1813,Z2683,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3986,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1076,(R (R Z2167 u105 105) u122 122),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z464,Z4063,Z464,Z464⟩,(R Z1367 u59 59),Z2339,Z3420⟩,⟨Z652,(R u63 Z1566 63),(R u57 Z2499 57),Z3716⟩,⟨Z881,Z1868,(R u56 Z2755 56),Z3898⟩⟩,⟨⟨⟨Z247,Z4005,Z247,Z247⟩,(R u7 Z1139 7),Z2227,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z486,Z4104,Z486,Z486⟩,(R u32 (R u28 Z1412 28) 32),Z2362,Z3503⟩,⟨Z702,(R u37 (R u1 Z1666 1) 37),(R (R Z2592 u113 113) u122 122),Z3775⟩,⟨Z905,(R u101 (R Z1904 u69 69) 101),Z2796,Z3925⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4024,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u56 Z1186 56),Z2243,(R u63 Z3225 63)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R u32 Z1502 32),(R u63 Z2385 63),Z3596⟩,⟨(R u71 Z751 71),Z1749,(R u56 Z2654 56),Z3830⟩,⟨Z952,(R u37 (R u7 Z1973 7) 37),(R u56 Z2863 56),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3952,(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,(R u101 (R u71 Z2000 71) 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4029,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 Z1198 56),Z2258,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z573,Z4129,Z573,Z573⟩,Z1510,Z2404,Z3617⟩,⟨(R u32 Z770 32),Z1755,(R u56 Z2659 56),Z3840⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3972,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1032,(R u57 Z2080 57),(R u57 Z2948 57)⟩,⟨⟨(R u65 Z415 65),Z4051,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u28 Z1304 28),(R u37 Z2294 37),Z3339⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,Z1545,Z2477,Z3668⟩,⟨(R u1 Z823 1),Z1830,(R Z2694 u120 120),Z3878⟩⟩,⟨⟨⟨Z179,Z3991,Z179,Z179⟩,Z1100,(R Z2191 u59 59),(R (R Z3073 u59 59) u64 64)⟩,⟨⟨Z473,Z4088,Z473,Z473⟩,(R (R Z1388 u89 89) u92 92),Z2344,Z3443⟩,⟨Z676,Z1591,Z2563,Z3727⟩,⟨Z887,(R u37 Z1879 37),(R u56 Z2764 56),Z3904⟩⟩,⟨⟨⟨Z287,Z4010,Z287,Z287⟩,(R u71 Z1158 71),Z2232,(R Z3181 u64 64)⟩,⟨⟨Z509,Z4109,Z509,Z509⟩,Z1469,Z2369,Z3528⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1698 65) 101),(R Z2616 u59 59),Z3783⟩,⟨Z913,(R u37 Z1910 37),(R Z2803 u120 120),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1006,(R u56 Z2025 56),(R u57 Z2915 57)⟩,⟨⟨(R u71 Z365 71),Z4036,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1209,Z2262,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z583,Z4135,Z583,Z583⟩,(R u32 Z1514 32),Z2437,Z3632⟩,⟨(R u32 Z775 32),Z1763,(R u56 Z2665 56),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3977,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1054,Z2140,(R u57 Z2952 57)⟩,⟨⟨Z440,Z4055,Z440,Z440⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2325 u105 105) u125 125),Z3357⟩,⟨⟨Z628,Z4160,Z628,Z628⟩,(R Z1552 u96 96),Z2484,Z3691⟩,⟨(R u65 Z849 65),Z1843,(R u37 Z2712 37),Z3882⟩⟩,⟨⟨⟨Z184,Z3996,Z184,Z184⟩,Z1117,(R Z2196 u59 59),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z479,Z4093,Z479,Z479⟩,(R u32 (R u28 Z1400 28) 32),Z2349,Z3452⟩,⟨Z684,(R u32 Z1609 32),Z2567,Z3757⟩,⟨Z895,(R u101 Z1890 101),(R u56 Z2768 56),Z3908⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4015,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1167 71),Z2236,Z3199⟩,⟨⟨Z522,Z4115,Z522,Z522⟩,(R Z1494 u89 89),Z2373,Z3563⟩,⟨(R u71 Z733 71),Z1726,Z2647,Z3789⟩,⟨Z938,(R u101 Z1932 101),(R u63 (R u56 Z2811 56) 63),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3962,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1018 u92 92),(R u56 Z2031 56),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z369 71),Z4040,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1244 57),Z2266,Z3322⟩,⟨⟨(R Z595 u92 92),Z4141,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1531,(R Z2458 u64 64),Z3652⟩,⟨Z785,Z1788,Z2676,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3982,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1067,Z2158,(R u57 Z2956 57)⟩,⟨⟨Z458,Z4059,Z458,Z458⟩,Z1341,Z2333,Z3386⟩,⟨Z644,(R u63 (R u32 Z1560 32) 63),(R u57 Z2490 57),Z3712⟩,⟨Z875,Z1865,(R (R Z2748 u113 113) u125 125),Z3886⟩⟩,⟨⟨⟨Z188,Z4001,Z188,Z188⟩,Z1127,Z2224,(R u57 Z3112 57)⟩,⟨⟨Z483,Z4099,Z483,Z483⟩,(R u32 (R u28 Z1406 28) 32),Z2358,Z3496⟩,⟨Z697,(R u32 (R u28 Z1618 28) 32),(R (R Z2588 u113 113) u122 122),Z3762⟩,⟨Z902,(R u101 Z1898 101),Z2784,Z3922⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4021,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1177,Z2240,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z531,Z4119,Z531,Z531⟩,(R (R Z1499 u89 89) u125 125),Z2380,Z3586⟩,⟨(R u71 Z742 71),Z1732,Z2651,Z3827⟩,⟨Z947,(R u101 Z1939 101),(R (R Z2856 u120 120) u127 127),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3968,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z389 1),Z4044,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1254 57),Z2270,Z3328⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,Z1535,Z2469,Z3661⟩,⟨Z802,Z1814,Z2687,Z3874⟩⟩,⟨⟨⟨Z141,Z3987,Z141,Z141⟩,Z1080,(R (R Z2168 u105 105) u122 122),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z467,Z4080,Z467,Z467⟩,Z1384,Z2340,Z3424⟩,⟨Z656,(R u63 Z1568 63),(R u57 Z2503 57),Z3718⟩,⟨Z882,Z1869,(R u56 Z2757 56),Z3899⟩⟩,⟨⟨⟨Z261,Z4006,Z261,Z261⟩,(R u7 Z1141 7),Z2228,(R u57 Z3123 57)⟩,⟨⟨Z491,Z4105,Z491,Z491⟩,(R u32 (R u28 Z1413 28) 32),Z2365,Z3505⟩,⟨Z704,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3776⟩,⟨Z906,Z1905,Z2797,Z3926⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4025,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u56 (R u32 Z1191 32) 56),Z2249,(R u63 Z3231 63)⟩,⟨⟨Z548,Z4123,Z548,Z548⟩,(R u32 Z1503 32),(R u63 Z2388 63),Z3613⟩,⟨Z758,Z1750,Z2655,Z3831⟩,⟨Z964,(R u37 (R u7 Z1974 7) 37),(R u56 Z2865 56),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3953,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 Z978 28),Z2011,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4031,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 (R u32 Z1200 32) 56),Z2259,Z3302⟩,⟨⟨Z574,Z4132,Z574,Z574⟩,(R u32 Z1511 32),(R Z2432 u127 127),Z3618⟩,⟨(R u32 Z772 32),Z1758,(R u56 Z2660 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3973,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1049 u5 5),Z2117,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z418 65),Z4052,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1313,Z2299,Z3341⟩,⟨⟨(R Z621 u5 5),Z4155,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1546,Z2481,Z3670⟩,⟨(R u1 Z828 1),Z1839,(R Z2698 u120 120),Z3879⟩⟩,⟨⟨⟨Z181,Z3992,Z181,Z181⟩,Z1102,(R Z2193 u59 59),(R u123 Z3083 123)⟩,⟨⟨Z476,Z4090,Z476,Z476⟩,(R u32 (R u28 Z1395 28) 32),Z2345,Z3446⟩,⟨Z678,(R (R Z1603 u96 96) u127 127),Z2564,Z3733⟩,⟨Z891,(R u37 Z1880 37),(R u56 Z2765 56),Z3905⟩⟩,⟨⟨⟨Z290,Z4011,Z290,Z290⟩,(R u71 Z1161 71),Z2233,(R Z3182 u64 64)⟩,⟨⟨Z512,Z4111,Z512,Z512⟩,Z1470,Z2370,Z3531⟩,⟨(R u7 Z720 7),Z1712,(R Z2618 u59 59),Z3784⟩,⟨Z917,(R u37 Z1911 37),Z2806,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1009,(R u56 Z2028 56),(R u57 Z2916 57)⟩,⟨⟨(R u71 Z366 71),Z4037,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1220,Z2263,Z3318⟩,⟨⟨Z587,Z4137,Z587,Z587⟩,(R u32 Z1515 32),Z2440,Z3635⟩,⟨(R u32 Z777 32),Z1765,(R u56 Z2666 56),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3978,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1058,Z2141,(R u57 Z2953 57)⟩,⟨⟨Z447,Z4056,Z447,Z447⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2329,Z3382⟩,⟨⟨Z631,Z4165,Z631,Z631⟩,Z1553,Z2485,Z3707⟩,⟨(R (R Z859 u89 89) u113 113),Z1844,(R u37 Z2719 37),Z3883⟩⟩,⟨⟨⟨Z185,Z3997,Z185,Z185⟩,Z1121,(R u123 Z2216 123),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z480,Z4094,Z480,Z480⟩,(R u32 (R u28 Z1401 28) 32),Z2351,Z3458⟩,⟨Z685,(R u32 (R u28 Z1611 28) 32),Z2579,Z3758⟩,⟨Z897,(R u101 Z1892 101),(R u56 Z2769 56),Z3914⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4017,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1169 71),Z2237,Z3200⟩,⟨⟨Z523,Z4116,Z523,Z523⟩,(R (R Z1495 u89 89) u125 125),Z2374,Z3570⟩,⟨(R u71 Z736 71),Z1727,(R u56 Z2648 56),Z3791⟩,⟨Z940,(R u101 Z1934 101),(R u63 (R u56 Z2815 56) 63),Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3963,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1020 u92 92),Z2033,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z370 71),Z4041,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1245 57),Z2267,Z3324⟩,⟨⟨(R Z596 u92 92),Z4142,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1532,(R Z2459 u64 64),Z3654⟩,⟨Z791,Z1791,Z2677,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3983,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1072 u69 69),(R (R Z2164 u105 105) u122 122),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,(R u28 Z1343 28),Z2335,Z3388⟩,⟨(R Z647 u69 69),(R u63 (R u32 Z1562 32) 63),(R u57 Z2493 57),Z3713⟩,⟨Z877,Z1866,Z2753,Z3895⟩⟩,⟨⟨⟨Z189,Z4003,Z189,Z189⟩,Z1128,Z2225,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z484,Z4100,Z484,Z484⟩,(R u32 (R u28 Z1407 28) 32),Z2359,Z3500⟩,⟨Z699,(R u32 (R u28 Z1623 28) 32),(R (R Z2589 u113 113) u122 122),Z3763⟩,⟨Z903,(R u101 Z1899 101),Z2786,Z3923⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4022,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,Z2241,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z541,Z4120,Z541,Z541⟩,Z1500,Z2382,Z3589⟩,⟨(R u71 Z745 71),Z1734,(R u56 Z2652 56),Z3828⟩,⟨Z948,(R u37 (R u7 Z1962 7) 37),(R (R Z2857 u120 120) u127 127),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1025,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z392 1),Z4045,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1288,Z2274,Z3331⟩,⟨⟨Z602,Z4148,Z602,Z602⟩,Z1536,Z2473,Z3663⟩,⟨(R Z808 u96 96),Z1817,Z2688,Z3875⟩⟩,⟨⟨⟨Z160,Z3988,Z160,Z160⟩,Z1089,(R Z2169 u122 122),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z469,Z4084,Z469,Z469⟩,(R u123 Z1385 123),Z2341,Z3427⟩,⟨Z659,(R u63 Z1571 63),Z2541,Z3719⟩,⟨Z883,Z1870,Z2758,Z3900⟩⟩,⟨⟨⟨Z264,Z4007,Z264,Z264⟩,(R u7 Z1148 7),Z2229,Z3158⟩,⟨⟨Z493,Z4106,Z493,Z493⟩,(R u28 Z1414 28),Z2366,Z3506⟩,⟨Z705,(R u37 (R u1 Z1677 1) 37),Z2594,Z3778⟩,⟨Z907,(R u37 Z1906 37),Z2798,Z3927⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4026,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u32 Z1193 32),Z2250,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u28 Z549 28),Z4126,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u32 Z1504 32),(R u63 Z2392 63),Z3614⟩,⟨(R u32 Z761 32),Z1752,Z2656,Z3833⟩,⟨Z966,(R u101 (R u71 Z1988 71) 101),(R u56 Z2869 56),Z3949⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
