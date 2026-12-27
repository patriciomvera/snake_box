import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12482723847) (lf 57349) (lf 57349)) (lf 67624193466427) (lf 68725987057741) (lf 2072701)) (node (node (lf 5436219409) (lf 131951865233436) (lf 5436219409) (lf 5436219409)) (lf 46734412161093) (lf 141302345441441) (lf 3195149)) (node (node (lf 85837127663781805736280084) (lf 16912449600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 5436448837) (lf 16040943787) (lf 3277119)) (node (node (lf 10847144907794593103878) (lf 139652339056726) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 51132995625029) (lf 141303419347153) (lf 3440993))) (node (node (node (lf 73735) (lf 14362402902) (lf 73735) (lf 73735)) (lf 68723570860077) (lf 123709890928845) (lf 69827243532351)) (node (node (lf 115459056910483) (lf 15435874348) (lf 115459056910483) (lf 115459056910483)) (lf 98531217821735768159698950) (lf 13134568226422340206660) (lf 3326231)) (node (node (lf 6375596059) (lf 16107044931) (lf 6375596059) (lf 6375596059)) (lf 13758931085) (lf 68726792429645) (lf 3260743)) (node (node (lf 33538393350157) (lf 16107110512) (lf 33538393350157) (lf 33538393350157)) (lf 47834326425623) (lf 679987) (lf 3359083))) (node (node (node (lf 42334217805837) (lf 360472) (lf 42334217805837) (lf 42334217805837)) (lf 69823350956063) (lf 69825498701911) (lf 9445881521099733975230)) (node (node (lf 84023517438318590189256710) (lf 15435874358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12101532526851584983048) (lf 1108016365720846534) (lf 3424547)) (node (node (lf 18144022470681) (lf 138551887888456) (lf 18144022470681) (lf 18144022470681)) (lf 62128917192781) (lf 69826572574823) (lf 3178833)) (node (lf 7449468971) (lf 123709622509769) (lf 8523800631) (lf 3506547))) (node (node (node (lf 1302673) (lf 16912449560) (lf 1302673) (lf 1302673)) (lf 11806208975238779502624) (lf 9371954918371161129118) (lf 3285391)) (node (node (lf 10404368998033204142098) (lf 131953878499386) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 745551) (lf 13282160193960349040712) (lf 3326257)) (node (node (lf 87046200935750735069642768) (lf 17046683727) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8265082710607389065360) (lf 140203773485287) (lf 3539287)) (node (lf 3959873587) (lf 14832853203) (lf 8389615707) (lf 3473789)))) (node (node (node (node (lf 286739) (lf 548871) (lf 286739) (lf 286739)) (lf 94905178115550791936065562) (lf 51132995575837) (lf 1711436586065559612)) (node (node (lf 14027071633) (lf 442412) (lf 14027071633) (lf 14027071633)) (lf 55530236715013) (lf 9445746397716005126304) (lf 3244303)) (node (node (lf 87971467575436) (lf 1695811) (lf 87971467575436) (lf 87971467575436)) (lf 6241755205) (lf 62129722712165) (lf 3408193)) (node (node (lf 32438613270563) (lf 15033368672) (lf 32438613270563) (lf 32438613270563)) (lf 1531274456545771588) (lf 1153054011731837136) (lf 3539297))) (node (node (node (lf 1237127) (lf 1106020) (lf 1237127) (lf 1237127)) (lf 68723839311901) (lf 123709890863261) (lf 14093884496544902398014)) (node (node (lf 15944596496389) (lf 17046683692) (lf 15944596496389) (lf 15944596496389)) (lf 8486466157489704943750) (lf 1603340847951945796) (lf 3490073)) (node (node (lf 86441664369572614550798358) (lf 16912449603) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1695823) (lf 110016382146554406048989228) (lf 3408201)) (node (node (lf 11068532865974057410602) (lf 17046683768) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 12618104422856248573974) (lf 2023635) (lf 3211631))) (node (node (node (lf 13691388045) (lf 548888) (lf 13691388045) (lf 13691388045)) (lf 69823216672815) (lf 52232909938719) (lf 141304359002353)) (node (node (lf 18143619768341) (lf 17046683702) (lf 18143619768341) (lf 18143619768341)) (lf 119310502125765) (lf 135255904018630) (lf 3227943)) (node (node (lf 53330676293663) (lf 15033172047) (lf 53330676293663) (lf 53330676293663)) (lf 62128917192721) (lf 69826438324271) (lf 3227987)) (node (lf 12819226795) (lf 123159866687688) (lf 17114783975) (lf 3408249))) (node (node (node (lf 1433759) (lf 102265050841116) (lf 1433759) (lf 1433759)) (lf 1441187619047604256) (lf 53332555735073) (lf 3416479)) (node (node (lf 120409073885339) (lf 548928) (lf 120409073885339) (lf 120409073885339)) (lf 12175328519692063703106) (lf 8255283307) (lf 3473719)) (node (node (lf 88521290514576) (lf 14227898452) (lf 88521290514576) (lf 88521290514576)) (lf 6107603027) (lf 62129856946225) (lf 3490139)) (node (lf 3959840787) (lf 14967070875) (lf 8523833403) (lf 3383707)))) (node (node (node (node (lf 13020315782) (lf 13422362631) (lf 13020315782) (lf 13020315782)) (lf 137451705688234) (lf 105181121531399715726917660) (lf 1153060609606910172)) (node (node (lf 1812111379) (lf 1597484) (lf 1812111379) (lf 1812111379)) (lf 97926681079912863791333380) (lf 6913040483) (lf 3490065)) (node (node (lf 120957017759884) (lf 14362001475) (lf 120957017759884) (lf 120957017759884)) (lf 6241755149) (lf 59930565189677) (lf 3522881)) (node (node (lf 10994520702001000833058) (lf 16107044964) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1531274456545656852) (lf 974947) (lf 3457381))) (node (node (node (lf 40133852209157) (lf 16107233392) (lf 40133852209157) (lf 40133852209157)) (lf 35738356244535) (lf 139103053717661) (lf 141304358953151)) (node (node (lf 10182981046450943836164) (lf 1597494) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 44535120453641) (lf 57731273252903) (lf 3326235)) (node (node (lf 14966595743) (lf 13422420040) (lf 14966595743) (lf 14966595743)) (lf 909391) (lf 138554573168874) (lf 3162443)) (node (lf 11068532865974057410572) (lf 9076798002144061571270) (lf 137455464104146) (lf 3342703))) (node (node (node (lf 385041) (lf 1695768) (lf 385041) (lf 385041)) (lf 140200551866543) (lf 105785658228184424664121374) (lf 141304291885280)) (node (node (lf 1261021641035644936) (lf 109963645616186) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 114362699792580) (lf 57731273498697) (lf 3195179)) (node (node (lf 35736342732817) (lf 15435874383) (lf 35736342732817) (lf 35736342732817)) (lf 123709085556937) (lf 110621361578709332299202606) (lf 3473749)) (node (lf 62125695688749) (lf 8255152219) (lf 206716307161192) (lf 3506553))) (node (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (lf 581699) (lf 12986944728738600452128) (lf 3522821)) (node (node (lf 1286173) (lf 1695808) (lf 1286173) (lf 1286173)) (lf 1925325) (lf 7449960491) (lf 3391803)) (node (node (lf 2886000675) (lf 138552693194836) (lf 2886000675) (lf 2886000675)) (lf 102157552558725185994768402) (lf 13577312605488510992464) (lf 3211615)) (node (lf 34638307581975) (lf 68725987057755) (lf 16980599019) (lf 196615)))) (node (node (node (node (lf 4630618117) (lf 1695879) (lf 4630618117) (lf 4630618117)) (lf 35738222026797) (lf 123709890977949) (lf 140754468831452)) (node (node (lf 3422740499) (lf 14227767340) (lf 3422740499) (lf 3422740499)) (lf 1630279) (lf 6913024035) (lf 3277077)) (node (node (lf 4228128799) (lf 819267) (lf 4228128799) (lf 4228128799)) (lf 15906513101) (lf 62129722662957) (lf 3227973)) (node (node (lf 15704899755) (lf 131956831289446) (lf 15704899755) (lf 15704899755)) (lf 120960574963908) (lf 1007699) (lf 3457383))) (node (node (node (lf 1155085) (lf 16912539772) (lf 1155085) (lf 1155085)) (lf 35738356211759) (lf 1826911) (lf 140204578824383)) (node (node (lf 30238650343447) (lf 14227767350) (lf 30238650343447) (lf 30238650343447)) (lf 57729259970569) (lf 108203214782563847118798886) (lf 3359007)) (node (node (lf 12819095703) (lf 13422592072) (lf 12819095703) (lf 12819095703)) (lf 1958095) (lf 1957999) (lf 3293515)) (node (lf 4228259887) (lf 9076798002144061472918) (lf 8121147479) (lf 3457393))) (node (node (node (lf 647199) (lf 819224) (lf 647199) (lf 647199)) (lf 35738356260913) (lf 140202833862871) (lf 3195139)) (node (node (lf 32437673631771) (lf 117660227125306) (lf 32437673631771) (lf 32437673631771)) (lf 647245) (lf 66528037642341) (lf 3391789)) (node (node (lf 53328528744465) (lf 983119) (lf 53328528744465) (lf 53328528744465)) (lf 132506252353737) (lf 132507192090799) (lf 3408215)) (node (lf 62125695672337) (lf 6376087579) (lf 25233924200) (lf 3375485))) (node (node (node (lf 3288473609) (lf 117658213859356) (lf 3288473609) (lf 3288473609)) (lf 1630403) (lf 123710025212113) (lf 3211529)) (node (node (lf 51131384602653) (lf 819264) (lf 51131384602653) (lf 51131384602653)) (lf 1925315) (lf 15906726115) (lf 3277117)) (node (node (lf 10699552943005631823907) (lf 126458199326806) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 14698602707) (lf 13577312604388730732592) (lf 3318163)) (node (lf 11437512780695877238806) (lf 68725718605853) (lf 17114816731) (lf 360455))))) (node (node (node (node (node (lf 155653) (lf 12483354682) (lf 155653) (lf 155653)) (lf 94905178124558541550665770) (lf 53332555702301) (lf 68727732019293)) (node (node (lf 82209907429036952849055752) (lf 10469965852) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 55530505183301) (lf 9445746397716005191888) (lf 3326221)) (node (node (lf 85837127663781805736280076) (lf 17046683712) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 6241787981) (lf 15772442795) (lf 3326271)) (node (node (lf 10847144912193109417990) (lf 15033204832) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 51132995624981) (lf 1153054011731837136) (lf 3473761))) (node (node (node (lf 188423) (lf 15033171975) (lf 188423) (lf 188423)) (lf 68723570860061) (lf 139103322218709) (lf 69826438225983)) (node (node (lf 15944596496403) (lf 16107044908) (lf 15944596496403) (lf 15944596496403)) (lf 127008023060679) (lf 1603340847951945826) (lf 3375385)) (node (node (lf 4228112407) (lf 16107724912) (lf 4228112407) (lf 4228112407)) (lf 15906611405) (lf 68726792429613) (lf 3293511)) (node (node (lf 59927477755949) (lf 138554572243056) (lf 59927477755949) (lf 59927477755949)) (lf 12618104422856248672326) (lf 13651140118577370775602) (lf 3391851))) (node (node (node (lf 9887797112474236461060) (lf 442392) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 34638576148511) (lf 53332690001951) (lf 9445881521099197104318)) (node (node (lf 84023517546408279781031942) (lf 16107044918) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12101532530700077023240) (lf 135255904018658) (lf 3457315)) (node (node (lf 35736342749213) (lf 14227767375) (lf 35736342749213) (lf 35736342749213)) (lf 53331750395921) (lf 62129856897071) (lf 3211601)) (node (lf 4228243495) (lf 123709622493385) (lf 7986798679) (lf 3539315))) (node (node (node (lf 1433745) (lf 17046683672) (lf 1433745) (lf 1433745)) (lf 1441187619047702576) (lf 1843297) (lf 3293443)) (node (node (lf 10404369013426501148690) (lf 12483231802) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 876623) (lf 13282196226605860028488) (lf 3359031)) (node (node (lf 87046201075363972919820304) (lf 17047347326) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 8855378520966094717072) (lf 8855513644349823500462) (lf 3359067)) (node (lf 3691405347) (lf 16846135515) (lf 8389615675) (lf 3506557)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597447) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 94905178124557991190806554) (lf 68725718556701) (lf 14020088513050138345532)) (node (node (lf 114359947894924) (lf 12482723884) (lf 114359947894924) (lf 114359947894924)) (lf 55531042086981) (lf 9445746397715736690848) (lf 3260687)) (node (node (lf 120957017759898) (lf 1597519) (lf 120957017759898) (lf 120957017759898)) (lf 7315497029) (lf 68727060930667) (lf 3440961)) (node (node (lf 58826892337187) (lf 138553498501216) (lf 58826892337187) (lf 58826892337187)) (lf 1531274456545771540) (lf 140753663541456) (lf 3375461))) (node (node (node (lf 1630343) (lf 15435874311) (lf 1630343) (lf 1630343)) (lf 68723570745373) (lf 139103322218653) (lf 14093884496544365527102)) (node (node (lf 46731190542357) (lf 12482723894) (lf 46731190542357) (lf 46731190542357)) (lf 1646665) (lf 1892455) (lf 3522841)) (node (node (lf 10805829787) (lf 16913031292) (lf 10805829787) (lf 10805829787)) (lf 663631) (lf 110016824881924623630434348) (lf 3424585)) (node (node (lf 11068532859376786292748) (lf 139654889193596) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 122610110881991) (lf 2056419) (lf 3244399))) (node (node (node (lf 13691486349) (lf 1597464) (lf 13691486349) (lf 13691486349)) (lf 69823216672799) (lf 69825364451359) (lf 141304359002337)) (node (node (lf 18143619751945) (lf 12482773050) (lf 18143619751945) (lf 18143619751945)) (lf 119311039013063) (lf 1108016365720846534) (lf 3260711)) (node (node (lf 18143888220177) (lf 15034081376) (lf 18143888220177) (lf 18143888220177)) (lf 101553310987325458780586000) (lf 69826438291503) (lf 3375445)) (node (lf 16040452267) (lf 123159866671304) (lf 17114783959) (lf 3424633))) (node (node (node (lf 1695903) (lf 10469507100) (lf 1695903) (lf 1695903)) (lf 1441187618913386528) (lf 1585320401457348688) (lf 3449251)) (node (node (lf 102815008776339) (lf 1597504) (lf 102815008776339) (lf 102815008776339)) (lf 1695949) (lf 7315742763) (lf 3506487)) (node (node (lf 123156108132508) (lf 126458065109076) (lf 123156108132508) (lf 123156108132508)) (lf 5704933395) (lf 62129856716849) (lf 3178845)) (node (lf 34638307680295) (lf 9224371956933029675162) (lf 8255266875) (lf 3441023)))) (node (node (node (node (lf 872488965) (lf 13422878792) (lf 872488965) (lf 872488965)) (lf 137451705688218) (lf 105181121517887267174711324) (lf 140754468946156)) (node (node (lf 3422724115) (lf 13422362668) (lf 3422724115) (lf 3422724115)) (lf 117111747322053) (lf 7181475939) (lf 3391763)) (node (node (lf 1302559) (lf 14362894422) (lf 1302559) (lf 1302559)) (lf 100344827939109294114897932) (lf 68726792478765) (lf 3547567)) (node (node (lf 10994736874783114616866) (lf 983140) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 990910679573217476) (lf 974931) (lf 3539301))) (node (node (node (lf 40133852274697) (lf 983047) (lf 40133852274697) (lf 40133852274697)) (lf 35738356244527) (lf 139103053652125) (lf 141304358887647)) (node (node (lf 1237015) (lf 13422362678) (lf 1237015) (lf 1237015)) (lf 57729259986953) (lf 61029808365639) (lf 3391773)) (node (node (lf 10671579287) (lf 116561655005256) (lf 10671579287) (lf 10671579287)) (lf 1712335) (lf 131957302051020) (lf 3195211)) (node (lf 1433647) (lf 8191327264458147414166) (lf 2023543) (lf 3375473))) (node (node (node (lf 647185) (lf 14227767320) (lf 647185) (lf 647185)) (lf 140200551866527) (lf 105785658223678075989245982) (lf 141304291786976)) (node (node (lf 1261025489527685128) (lf 12482895930) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 118760746303684) (lf 66528037642343) (lf 3260715)) (node (node (lf 53328528777233) (lf 15436734566) (lf 53328528777233) (lf 53328528777233)) (lf 132505178579145) (lf 110621361574202983892762670) (lf 3490133)) (node (lf 62126769446959) (lf 6241869851) (lf 206716307161192) (lf 3539321))) (node (node (node (lf 1140957193) (lf 10469629980) (lf 1140957193) (lf 1140957193)) (lf 680003) (lf 1585320401457250336) (lf 3547567)) (node (node (lf 18143888236565) (lf 14227767360) (lf 18143888236565) (lf 18143888236565)) (lf 1794255) (lf 7181459499) (lf 3522875)) (node (node (lf 3422871587) (lf 139652204838996) (lf 3422871587) (lf 3422871587)) (lf 14430150867) (lf 13577312605488510992432) (lf 3244383)) (node (lf 11437260579116744491030) (lf 53332555816989) (lf 16980599003) (lf 1105944)))) (node (node (node (node (lf 4630683653) (lf 14227767303) (lf 4630683653) (lf 4630683653)) (lf 35738222026781) (lf 139103053766869) (lf 2089087)) (node (node (lf 82814444134824463330082835) (lf 14362001452) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 56630687899719) (lf 7181459491) (lf 3211543)) (node (node (lf 6375612447) (lf 1597540) (lf 6375612447) (lf 6375612447)) (lf 14027432077) (lf 68727060930637) (lf 3162439)) (node (node (lf 33538393350187) (lf 15436021862) (lf 33538393350187) (lf 33538393350187)) (lf 120960776315076) (lf 1007667) (lf 3506535))) (node (node (node (lf 24740152582149) (lf 17046683655) (lf 24740152582149) (lf 24740152582149)) (lf 35738356211743) (lf 53332690034775) (lf 140204578693311)) (node (node (lf 47830836387863) (lf 14362001462) (lf 47830836387863) (lf 47830836387863)) (lf 57729796874249) (lf 108203214755541699262988326) (lf 3522847)) (node (node (lf 14966579351) (lf 126457259802696) (lf 14966579351) (lf 14966579351)) (lf 1712209) (lf 62129856929895) (lf 3342667)) (node (lf 7449485359) (lf 9076798001593970114710) (lf 8121147447) (lf 3482023))) (node (node (node (lf 647215) (lf 15435874328) (lf 647215) (lf 647215)) (lf 35738356260897) (lf 140202833862815) (lf 3227907)) (node (node (lf 32437539397651) (lf 123157785346106) (lf 32437539397651) (lf 32437539397651)) (lf 630851) (lf 62129454227529) (lf 3522861)) (node (node (lf 53330676293657) (lf 1695864) (lf 53330676293657) (lf 53330676293657)) (lf 123709085524113) (lf 140203907735783) (lf 3424599)) (node (lf 62126769446929) (lf 6107586587) (lf 2056315) (lf 3391869))) (node (node (node (lf 5435957257) (lf 123155772080156) (lf 5435957257) (lf 5435957257)) (lf 1728707) (lf 141302345490653) (lf 3227913)) (node (node (lf 51131384569877) (lf 15435874368) (lf 51131384569877) (lf 51131384569877)) (lf 1925339) (lf 16846266603) (lf 3326269)) (node (node (lf 56628540137507) (lf 131955757547606) (lf 56628540137507) (lf 56628540137507)) (lf 14430134419) (lf 141303419363565) (lf 3342687)) (node (lf 11437512784544503480342) (lf 53332555767885) (lf 17114816699) (lf 1105964))))) (node (node (node (node (node (lf 286725) (lf 524295) (lf 286725) (lf 286725)) (lf 94905178124558541550665754) (lf 68725987057693) (lf 1711436586065690716)) (node (node (lf 10805715085) (lf 138548935098396) (lf 10805715085) (lf 10805715085)) (lf 55531042054213) (lf 8302034753247350751392) (lf 3162383)) (node (node (lf 85837127663780156267462668) (lf 13422362691) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 7315529805) (lf 9224444023324234498218) (lf 3350935)) (node (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (lf 46734814781461) (lf 140753663541484) (lf 3490145))) (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (lf 35738221912093) (lf 123709890928797) (lf 14093884496544902529118)) (node (node (lf 46730922074131) (lf 983084) (lf 46730922074131) (lf 46730922074131)) (lf 7896134315035445444742) (lf 1603338648727339076) (lf 3408153)) (node (node (lf 6375596055) (lf 983107) (lf 6375596055) (lf 6375596055)) (lf 14832738445) (lf 59930162339885) (lf 3342663)) (node (node (lf 59926672416781) (lf 139654083887216) (lf 59926672416781) (lf 59926672416781)) (lf 12618104422856248672278) (lf 2056439) (lf 3309933))) (node (node (node (lf 9887797121270329483268) (lf 12482723864) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 69823216705591) (lf 69825498701855) (lf 9445881518900173848766)) (node (node (lf 86871553228934) (lf 983094) (lf 86871553228934) (lf 86871553228934)) (lf 12101532530700077006856) (lf 130857387704518) (lf 3522851)) (node (node (lf 35736342749209) (lf 14228774996) (lf 35736342749209) (lf 35736342749209)) (lf 62128917192777) (lf 69826572574767) (lf 3244369)) (node (lf 7449468967) (lf 123159866687700) (lf 7986798647) (lf 3252619))) (node (node (node (lf 1302663) (lf 10469343260) (lf 1302663) (lf 1302663)) (lf 1441187619047702560) (lf 53332690051153) (lf 3326211)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 745539) (lf 1925227) (lf 3408183)) (node (node (lf 123705863954589) (lf 117661971955796) (lf 123705863954589) (lf 123705863954589)) (lf 1728595) (lf 1974385) (lf 3391835)) (node (lf 3691405331) (lf 14832853147) (lf 8523833451) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 1105987) (lf 1204359) (lf 1204359)) (lf 105015911211163) (lf 68725718491165) (lf 1711436585126035516)) (node (node (lf 1204243) (lf 524332) (lf 1204243) (lf 1204243)) (lf 55531042021381) (lf 9445746396616225063072) (lf 3293455)) (node (node (lf 990879889489084556) (lf 14227767363) (lf 990879889489084556) (lf 990879889489084556)) (lf 5167947789) (lf 62129722712109) (lf 3473729)) (node (node (lf 58827831877675) (lf 139653010145376) (lf 58827831877675) (lf 58827831877675)) (lf 1531270608053633044) (lf 140753663525072) (lf 3391845))) (node (node (node (lf 13745036271621) (lf 15436144742) (lf 13745036271621) (lf 13745036271621)) (lf 11658900734477227884572) (lf 139103053717709) (lf 14093884494345342271550)) (node (node (lf 46730922074117) (lf 524342) (lf 46730922074117) (lf 46730922074117)) (lf 44535120453701) (lf 61029942616135) (lf 3195163)) (node (node (lf 10805829783) (lf 17046683715) (lf 10805829783) (lf 10805829783)) (lf 647239) (lf 139104396091627) (lf 3457353)) (node (lf 90673421238059478307651596) (lf 122610110881943) (lf 2056403) (lf 3285391))) (node (node (node (lf 139271) (lf 13422362648) (lf 139271) (lf 139271)) (lf 96114251527134608856825886) (lf 69825364418591) (lf 141304358904033)) (node (node (lf 10330320810210796666888) (lf 12482797626) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 972891882211819716) (lf 62129454243941) (lf 3309863)) (node (node (lf 35736342732825) (lf 819279) (lf 35736342732825) (lf 35736342732825)) (lf 101553901283135817486237712) (lf 110620845065368920025317422) (lf 3391829)) (node (lf 16040583343) (lf 6376104027) (lf 16577781975) (lf 3449251))) (node (node (node (lf 1695919) (lf 10469531676) (lf 1695919) (lf 1695919)) (lf 1597507) (lf 12986944728738600452128) (lf 3482023)) (node (node (lf 120409073868947) (lf 13422362688) (lf 120409073868947) (lf 120409073868947)) (lf 1679555) (lf 7449960547) (lf 3522871)) (node (node (lf 123156108132496) (lf 131955623329876) (lf 123156108132496) (lf 123156108132496)) (lf 6107619411) (lf 62129722695729) (lf 3195229)) (node (lf 34638307680279) (lf 1810525) (lf 8255135803) (lf 3506559)))) (node (node (node (node (lf 1409359877) (lf 1695751) (lf 1409359877) (lf 1409359877)) (lf 137451504222362) (lf 123709890978005) (lf 140754468946140)) (node (node (lf 5570207763) (lf 647212) (lf 5570207763) (lf 5570207763)) (lf 112163609419970) (lf 6778806307) (lf 3195157)) (node (node (lf 2214846491) (lf 15033172035) (lf 2214846491) (lf 2214846491)) (lf 14027432133) (lf 68727060930661) (lf 3178821)) (node (node (lf 10994736881380318609451) (lf 16912449636) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 120960776315090) (lf 974899) (lf 3359079))) (node (node (node (lf 9739988966106397196292) (lf 1106040) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 35738356244511) (lf 9298167940976811344076) (lf 141304358887615)) (node (node (lf 30238247673875) (lf 647222) (lf 30238247673875) (lf 30238247673875)) (lf 57729796874309) (lf 61029808136231) (lf 3440925)) (node (node (lf 12819095707) (lf 117661166649416) (lf 12819095707) (lf 12819095707)) (lf 1695943) (lf 138554371817676) (lf 3244363)) (node (lf 3288719403) (lf 9076798002144061571222) (lf 8523817079) (lf 3408241))) (node (node (node (lf 253959) (lf 14362001432) (lf 253959) (lf 253959)) (lf 105015844126878) (lf 123710025195735) (lf 141304157569248)) (node (node (lf 1261025489527668744) (lf 13893058618) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 118761216090310) (lf 62129454243913) (lf 3309867)) (node (node (lf 53330676293661) (lf 16107044943) (lf 53330676293661) (lf 53330676293661)) (lf 114912724066449) (lf 132507192090855) (lf 3539285)) (node (lf 35737416605713) (lf 6376087635) (lf 25233924214) (lf 3187075))) (node (node (node (lf 5435957261) (lf 13892812828) (lf 5435957261) (lf 5435957261)) (lf 811075) (lf 1585320401323032608) (lf 3383707)) (node (node (lf 33537319477275) (lf 14362001472) (lf 33537319477275) (lf 33537319477275)) (lf 1925327) (lf 109412288176133265261609002) (lf 3195197)) (node (node (lf 6644097059) (lf 123159664394326) (lf 6644097059) (lf 6644097059)) (lf 14698586323) (lf 13577312605488510795824) (lf 3277151)) (node (lf 11437512784544503578662) (lf 68725718605909) (lf 16980598971) (lf 10469212167)))) (node (node (node (node (lf 9592613174099549683717) (lf 14228185172) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 68723839311931) (lf 121510733455517) (lf 69827243663455)) (node (node (lf 10403111059) (lf 15033172012) (lf 10403111059) (lf 10403111059)) (lf 98530627489893313900199942) (lf 15772475619) (lf 3227927)) (node (node (lf 2080595991) (lf 15435874371) (lf 2080595991) (lf 2080595991)) (lf 14832738501) (lf 68727060930605) (lf 3211591)) (node (node (lf 26941055131661) (lf 138553901154406) (lf 26941055131661) (lf 26941055131661)) (lf 1761367) (lf 811091) (lf 3228009))) (node (node (node (lf 24740957921293) (lf 17046757502) (lf 24740957921293) (lf 24740957921293)) (lf 69823350956087) (lf 69825498701915) (lf 9445881521099734106334)) (node (node (lf 47832447000599) (lf 15033172022) (lf 47832447000599) (lf 47832447000599)) (lf 12101532530700077023300) (lf 108203214782563297027211302) (lf 3178785)) (node (node (lf 14966841503) (lf 131954818023496) (lf 14966841503) (lf 14966841503)) (lf 53331750395977) (lf 69826572574827) (lf 3391821)) (node (lf 3154468903) (lf 123709622509781) (lf 8523800679) (lf 3359091))) (node (node (node (lf 9961593105864873607174) (lf 16107044888) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35738356162593) (lf 140202699612375) (lf 3252619)) (node (node (lf 50031738724379) (lf 12483067962) (lf 50031738724379) (lf 50031738724379)) (lf 745549) (lf 66527500738633) (lf 3178801)) (node (node (lf 53330676293649) (lf 16912449615) (lf 53330676293649) (lf 53330676293649)) (lf 132505178546321) (lf 132507192058031) (lf 3473751)) (node (lf 11215908654132681342992) (lf 104576584825608357357961242) (lf 8523849851) (lf 3416479))) (node (node (node (lf 3288604689) (lf 10469802012) (lf 3288604689) (lf 3288604689)) (lf 1859779) (lf 141302345474265) (lf 3326217)) (node (node (lf 85835946946058649289785356) (lf 16107044928) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1053962173398220994) (lf 15906726059) (lf 3211583)) (node (node (lf 56628540203047) (lf 14362280022) (lf 56628540203047) (lf 56628540203047)) (lf 8043744303020015894674) (lf 132507192107217) (lf 3375457)) (node (lf 1531963) (lf 68725987057749) (lf 16846250171) (lf 442375))))) (node (node (node (node (node (lf 286727) (lf 1105984) (lf 286727) (lf 286727)) (lf 94905178124558541550600218) (lf 68725718556749) (lf 1711436586065690684)) (node (node (lf 14026940557) (lf 139648446742556) (lf 14026940557) (lf 14026940557)) (lf 46734143692805) (lf 9445746397716005191840) (lf 3211535)) (node (node (lf 85837127663781805736230924) (lf 13423370312) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 5436448781) (lf 1941613) (lf 3375425)) (node (node (lf 25841543503907) (lf 131956428636256) (lf 25841543503907) (lf 25841543503907)) (lf 51132995510293) (lf 132507124990160) (lf 3514795))) (node (node (node (lf 581639) (lf 819207) (lf 581639) (lf 581639)) (lf 68723839311917) (lf 139103322218701) (lf 14093884496544902529086)) (node (node (lf 46731190509587) (lf 16912449580) (lf 46731190509587) (lf 46731190509587)) (lf 8486430125394151096454) (lf 1603340847750594628) (lf 3424537)) (node (node (lf 6375858207) (lf 1597560) (lf 6375858207) (lf 6375858207)) (lf 15906480269) (lf 68726792233005) (lf 3375433)) (node (node (lf 11068316686594672508940) (lf 16912449656) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 12618104419007622332438) (lf 2023651) (lf 3162479))) (node (node (node (lf 112710479126669) (lf 524312) (lf 112710479126669) (lf 112710479126669)) (lf 69823216705583) (lf 69825364451415) (lf 9408965512754617893054)) (node (node (lf 117658348609670) (lf 16912449590) (lf 117658348609670) (lf 117658348609670)) (lf 114912455614661) (lf 135255434215622) (lf 3211559)) (node (node (lf 53328528793625) (lf 14362001487) (lf 53328528793625) (lf 53328528793625)) (lf 53331750363153) (lf 69826438324327) (lf 3342673)) (node (lf 7449600047) (lf 119311374647496) (lf 7986667575) (lf 3375481))) (node (node (node (lf 1433735) (lf 10469425180) (lf 1433735) (lf 1433735)) (lf 11806208975238779502624) (lf 53332690051105) (lf 3350935)) (node (node (lf 102814874558611) (lf 139650460008506) (lf 102814874558611) (lf 102814874558611)) (lf 876635) (lf 7449976939) (lf 3424567)) (node (node (lf 123705863938193) (lf 123159530176596) (lf 123705863938193) (lf 123705863938193)) (lf 5839167571) (lf 62129856946257) (lf 3440987)) (node (lf 3959840803) (lf 14967070931) (lf 8523833435) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 1597575) (lf 1597587) (lf 1597587)) (lf 104466155389082) (lf 105180088500219139439820828) (lf 141304224653533)) (node (node (lf 1543675923) (lf 548908) (lf 1543675923) (lf 1543675923)) (lf 97926090784102505085681668) (lf 1859683) (lf 3326223)) (node (node (lf 120956816408716) (lf 14228676692) (lf 120956816408716) (lf 120956816408716)) (lf 7315628109) (lf 68726792478821) (lf 3506497)) (node (node (lf 58827831861283) (lf 15435874404) (lf 58827831861283) (lf 58827831861283)) (lf 12544200348022960848916) (lf 1007735) (lf 3424613))) (node (node (node (lf 40133315338245) (lf 16107044871) (lf 40133315338245) (lf 40133315338245)) (lf 1564735) (lf 121510330736797) (lf 141304358985967)) (node (node (lf 10182728842672787832836) (lf 548918) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 40136939708425) (lf 61029942616103) (lf 3277083)) (node (node (lf 12819112095) (lf 17047249022) (lf 12819112095) (lf 12819112095)) (lf 778319) (lf 139104396091597) (lf 3490121)) (node (lf 11068532865973856059404) (lf 122609976631495) (lf 1859795) (lf 3309935))) (node (node (node (lf 253969) (lf 647192) (lf 253969) (lf 253969)) (lf 96114251522628260181950494) (lf 105784551419033653416149022) (lf 141304224686305)) (node (node (lf 1261025489527685140) (lf 13087752250) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 972891882211819716) (lf 66527500755045) (lf 3326247)) (node (node (lf 53328528777241) (lf 1695844) (lf 53328528777241) (lf 53328528777241)) (lf 101553901350691461298487312) (lf 110621361578709332567638062) (lf 3424597)) (node (lf 35737416622125) (lf 6241869907) (lf 139654554501334) (lf 3473785))) (node (node (node (lf 927837191354318982) (lf 13087506460) (lf 927837191354318982) (lf 927837191354318982)) (lf 565315) (lf 1585320401457348640) (lf 3514795)) (node (node (lf 981871590655615122) (lf 647232) (lf 981871590655615122) (lf 981871590655615122)) (lf 1794253) (lf 8255299691) (lf 3359035)) (node (node (lf 123156108116112) (lf 14228062292) (lf 123156108116112) (lf 123156108116112)) (lf 5839151123) (lf 62129722499121) (lf 3277149)) (node (lf 30239992635415) (lf 53332555817045) (lf 17114833147) (lf 3539327)))) (node (node (node (node (lf 4630585349) (lf 1105999) (lf 4630585349) (lf 4630585349)) (lf 1126004372998013082) (lf 139103322218715) (lf 139105000063196)) (node (node (lf 1812127763) (lf 1695788) (lf 1812127763) (lf 1812127763)) (lf 116561924366530) (lf 7181492323) (lf 3227925)) (node (node (lf 2214846487) (lf 15033983072) (lf 2214846487) (lf 2214846487)) (lf 14832771277) (lf 62129722662989) (lf 3195205)) (node (node (lf 10994736881380318601250) (lf 17046683748) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 118761551708356) (lf 1007715) (lf 3424615))) (node (node (node (lf 9740205138888510980100) (lf 16912449543) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 69823350956091) (lf 8265136760400524181660) (lf 141304358756543)) (node (node (lf 47830433718291) (lf 1695798) (lf 47830433718291) (lf 47830433718291)) (lf 44535120437257) (lf 108203214782563847118798918) (lf 3522845)) (node (node (lf 14966579355) (lf 123158724870216) (lf 14966579355) (lf 14966579355)) (lf 1827023) (lf 138554573168844) (lf 3260747)) (node (lf 3288719399) (lf 9076770979996205891734) (lf 8121147495) (lf 3441009))) (node (node (node (lf 385055) (lf 15033171992) (lf 385055) (lf 385055)) (lf 139650795946142) (lf 140202833862875) (lf 3187075)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (lf 118761216090308) (lf 66527500755017) (lf 3326251)) (node (node (lf 35736342700049) (lf 16107823216) (lf 35736342700049) (lf 35736342700049)) (lf 132506252353741) (lf 140203907735787) (lf 3359063)) (node (lf 62126769446957) (lf 8255168603) (lf 206716307161192) (lf 3219847))) (node (node (node (lf 2214731785) (lf 116558702215196) (lf 2214731785) (lf 2214731785)) (lf 1614019) (lf 123710025212121) (lf 3178761)) (node (node (lf 33537319477269) (lf 15033172032) (lf 33537319477269) (lf 33537319477269)) (lf 1794243) (lf 16040960235) (lf 3244349)) (node (node (lf 3422904355) (lf 14362116182) (lf 3422904355) (lf 3422904355)) (lf 14295916691) (lf 13577312605488242360368) (lf 3293535)) (node (lf 11437512784544503578646) (lf 51133398294557) (lf 17114816747) (lf 10470088732)))) (node (node (node (node (lf 1105927) (lf 14362001415) (lf 1105927) (lf 1105927)) (lf 33539064438813) (lf 139103053766813) (lf 69827243663423)) (node (node (lf 14161240211) (lf 819244) (lf 14161240211) (lf 14161240211)) (lf 98531217785703672605851654) (lf 128658297348290) (lf 3277079)) (node (node (lf 4228112411) (lf 15436636262) (lf 4228112411) (lf 4228112411)) (lf 15906480325) (lf 62129722466349) (lf 3227975)) (node (node (lf 59926672416811) (lf 139653412798566) (lf 59926672416811) (lf 59926672416811)) (lf 52232641470535) (lf 811059) (lf 3309929))) (node (node (node (lf 24740957888517) (lf 10469212184) (lf 24740957888517) (lf 24740957888517)) (lf 69823350956079) (lf 53332690034719) (lf 9445881521099734106302)) (node (node (lf 47832447049751) (lf 819254) (lf 47832447049751) (lf 47832447049751)) (lf 12101424440460528091144) (lf 131407143526599) (lf 3359011)) (node (node (lf 1318945) (lf 13422755912) (lf 1318945) (lf 1318945)) (lf 62127843418185) (lf 62129856929839) (lf 3457357)) (node (lf 4228243499) (lf 119311441764553) (lf 8523800663) (lf 3391859))) (node (node (node (lf 1187975) (lf 983064) (lf 1187975) (lf 1187975)) (lf 35738221944865) (lf 8265145767599913156766) (lf 3260675)) (node (node (lf 10404224882845128286226) (lf 126456320278586) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 876621) (lf 66528037642313) (lf 3309873)) (node (node (lf 87045020344130017658339344) (lf 16913129596) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 132506252353681) (lf 140203907735727) (lf 3490135)) (node (lf 11216124826914795126800) (lf 14967087323) (lf 8389615723) (lf 3441021))) (node (node (node (lf 5436088337) (lf 126454307012636) (lf 5436088337) (lf 5436088337)) (lf 1613893) (lf 141302345474257) (lf 3178765)) (node (node (lf 85837127537679366701088780) (lf 983104) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1679437) (lf 16040943843) (lf 3244351)) (node (node (lf 10846928735012479320070) (lf 138552827412566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1744981) (lf 141303419363537) (lf 3408225)) (node (lf 34638710399027) (lf 53332555767837) (lf 16846119099) (lf 1105974))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x287e50f874c969f12442504b4d88ce033a5a5c28509b612a25a4c15b019d2d1e1ff8b42968b29c42524b43850a0e425a0c1d704d52cfe2dd88c8967b035c09f810c967716dc59cc4d70bad1cde3b7866185d2198439b4b378b5a0a4c1df8392966b14640d54b338bb2033c598c7d1165f1e1c35440db81b61a9a596c60b1657165c25149ed8c32184c2f889ec9653075c28e8b268f671ecc3034b278bc608c43038b259416098a591c023004a07e2590c4a30b2e181a58fc15b148e181a58ac41b16291d5e3f48756963b01741278b1b8d161eb43804b1989b214544ea4b1793a2181a58ac37507312c4e2ab852d0b052c462da85d4961f155424e84c090df08f413147f790de1fdc0084b0d86ea0e4a585c4d910f92c262ea85bb10cd2c1e2d5863e955717bc55547318b6a174a32bc6570e620ba2582c1db16070d242bc4b0184260fa43234aff8bba181a0b7c1cb042105ae0b5806102dd2bf603c807704d12bee27384ed09412be609b83e908c12bde1b383a48c5b0b0403d82bc8c5718b42c7862a95eb17a41014af38b2a166c3144af192da193c4b34aef8abe162a576c7df0e9f1f343a74aeb8b8209140fb4ae986ca0ed2016c59b0c1100060168001108d2b9e1f6839895c70da41fa838e909715042b8465d85460eea000c02d15c6000443082d3844e2102000c02d01662b8c3f9884b0002214c573884104320044422802f81ce297a000c02d002a01dc03c802f109a005c03d885f15c6014c027800300020dfc57388430b76210410c88450bea21641698ae910ae0f142ea839d0f921f2c06086690cd61a743a6870b0f0219741c8826908e61dcc1f7823d08a50b4e2dd837f0baa1f24334874d0f1a29f4169885495d316ec21586150c96193c431885d047a29da573cab3107d2b9639982e885a7212c42c82d315260a8c42d4ae3805a01dc03c885f15b6210a570c21911c92b7e4428add844e219256dc5bb153922c6458801095b30944129806e95af192c56ac4590b961902569c5ad07692b46117823d1596084a567c431159b0dcc1ca4acb8bea17ec4d54ac9888218a2563c12b1573084c10a812f15712b1624784a49587069c0d884eb032d2b062d78394957f1fcc4258010957b17c42f982fc957716ec2ea47b38c521f9c3ec47958f661e5255cc1c900dd1ace3ee86b2956f141c55ac3ed0c212ace11288408263120c246813102d12ac63db866b0f961742557c31f063a1842556c5ef0c212aae2ad863e95531244336c66d09491c863d687208cdb1e442e9866d0f9d2a9e15185cd076d2a964fc826a95471774550c5230c0d2a7e36c87c8953b09ac54dc70b153319ac3e585d48e231c441354a978b32182254ac7bb0fc12a4e24884cf09492a463c887bb0ea12a3e3c387e28d6f19cc35b4a8d939e1e32545c7b515131f743c64a6d94da29d2543c5f3086d2a1653485d49507061410a431586ea0e52169c2d505a60c5414b4a8188ea29fe335878094fb0d9c1c64a7b88b229e62e583b494ef13642e98a1393f209a2388c7111426174a53ac3ff07211ab63eb86ac94e71c2436cc7dd0db129c62ce838c94df11d451fca3f0e9929b653485d694d729a41c846d18fae1b42534c9ef0f91299e26785d2921f243c0084a6586b20b52531c4d30ba5298640e894500dd297e1bb80a08f1f1f343c74a5d919e200c00846d38d5e1eb436946cb8f5a1b2a52dc7e70ef9296609b80ee8f671fa43d94a57848a18a2371c1f7019e150e37187e90d4514ee2a1853b14ab0174174868714a71f5c39949079026241c0084a5186e6293e13f8396949b10941ca4a4b88621852524c4230729291e505826a948b11bc521c70f0f0b1e1c3c24a4188de1f6c51fc7dd0efd28f61b983b6947728243da47978f9a1e5a376c6730dd928e61ff815508dd1f9e3f487e6946f17d42d84a358f9a1f2a519c133013a0312518c44108dd28be21c8624945b0dcc1da4a2b8862185a514c7eb0dcf1f343734a278fd61f343ad4a258852106417e46758baa1f1c3e486750f95288e11388ec94430dcc1d84a1f8fba1a923dec5a30c121ef43f487d8943b102c3044a1b8f7a168a50cc05d006e1a143ea8676942f171425c859f03f11a3e392866780ba199c3474a15880a11ba509c6730fa519d633a86690cd61bbc3ed870b1423080c303819f04c519be3378752941b056c5064a0f94160992506c2650c12282e3848a098fba1f6a503c35f091128164ff87c694071fa43ca4a018e0e27fe3f486e293fb175c4fdc26513f31f2c06dc7cd0e1503660838101007e036c06c89f78016017432c87d70d0d196e005865d0cb527d63dd879093e70de41dd49f18ce61c424f7c7dd0e9927b620b842705f927ae267893893d30184031825493cf124425149e580160ba432d87c50e69278e211861093c3178c30349df86be162a4eec49113b7133c4ecc5d313af1f24334878d0945275630389d38ba627463ed89cf8fba1f224e6c07d139701740ef86850faa1b724e4c16702ca01ba4e3c285071127160cc82f985f200424e1c4b90b3e07d24e0c5c7137f02f41d349bd82fa150c25c40bf817e110c11d89bb874a16840fb49b98682100c23a49b787e610ec23749b59182134c46149b39366263c2698990936713642678998936322fc26c88c2935f238c45289a1135b086411881d704c5) (ReplayFast.packedGroup 6 0x1c14341467d8e0a19f2174c77905d101763bc805c80171de400547658ef21dda391c7790e45197e3d6865e86e31f141b847638f8a1e72364c7c50d911a763e2869c8d2f1f1434b471f8f8a1c7a3afc7d715c919663eb86588e931f5c3b647178fae1c5a37ac7d70de91a563eb86948d031f5c34046718faa19c238dc7d50f4d1c4e3ea871a82f31c4c0bc41298e2604a200ec71300391b6e38986da8d1b1f34346472b8f9a1caa361c7dd0d851b063ee86c08d731f7435c46938fba1a4a04dc7dd01351bc63ee86f08d771e1c35d40838f0e020a39fc7870ebd1cbe3c3872e86271eec18946898f761a2239ec7bb0f711ce63dd87988e5b1eec39644f58fd213d235fc7e90d7d1a463f486908d0b1fa434245a38f82168a362c7c30b451b0e3df85a289eb1e8427a46c18f4613d21eec76707b91afe3b183dc8d771da41ee46b98eca0f721b8c74906e10c4e39f83128d271cf418942e98e720ba20bcc6c502f11a4635f81788d1b1b040bc46898d8605e2094c6bb02511a1635c812881371a4c04d40838d22020a02ec68d00b919c6342805c8cc71a2402e401d8ce20072005c6630015197e32f800a8ccb199400540d9843e03623e5c7cb14492df60118b7c817f171c05f473386621cca24cc27509312dae26f8b86965308945b54b018bfe2c02563c227165101ae0358ac69433008450c4b138b721752533c5b714cd26f62e289bc919f23544674aeb8c922c4a4f3c4cf13cd158e0f08aea8aa30cc42a8417f804a05fa0c0c0250301060e012818286e309cc1b8454f8662153a1a6c32b06990a4613782908a9b0cc42a645538662154a229c32f08a5113e197844e88a30cbc228428f84de0a3a01bc021006d00d601080348543009c150429f804e0a7a14ec02705390d2e195834a869f0cac1a740c38046030a060c02301810d8e199836286c30ccc1b040c580520312063c029018d118619c8562866f0cdc230437d84f60df214ac2770529127e13e849e88bf0cdc22f42a984f20aa2152c27905490a9e13c82a69763072c5d84af9866e2be2519c029146530065bf860897ff22cc26f88c297fb11642434bfb8b9a0a8c2604bf986ce02f41d2468b8d1601725fbc44f14a70ba452987708cb3196400542c1850a0b025fac4390c8d2fb61fe8bec97e71f3c4fa84a88de71c4c37946ef8fd21bba5f8c5ab09852fbe2ee85b517db1f6c3024beb88b20d641e0848294371fa450d473385d2153439987d70f512fa63f387c687c70f8c1ef864096ef2ddc3044bb391aa2eca5f3c5dd0e622f964e88604862f0c5c191858897c716dc5314be18bfa13f41084bdf89ba175a5eec0ef04252f6e26c84a297b311342238a5497af0e141c446bd8d7a01725eac5cb0c8d057e02e815f0d7b1a143ea86bc8773158431f43b3876616a41dc4bd38bba18225e8c5cd05460ee258dc24d16360172345c7ad0d1529fe2ad8b0714fd2cfe2da8b3e979f0f8c1f28212978b16e42dd88ba951f236c473844111b128965478bc4852f09dc14b48cf919e28944344bcd8ab6162a569c5cb08b20f04569864097970a8c1d84bc986ce2e942ea43858b3a0e142524bc786ce0e2a5e2c58b0b1a0c8c27b82fc978714e431343e187c20f7c1d84a2f8a7228ba547c27704f20b32322c7570f8d190e32285a50c851f2e19c83330b151d4e3a98a8f0c191d363e587c90f9a1f743ef874d178318245dfc59907112ef61b383a69777148c28e8990886b0bec21a4bb9868a15e25dbc5dd0b6a2ed63ed86089767200c0374bb18a0206625d7c0e702152eb61b6843b07452eae2ee86288e331f1438c4ba98b722e9e26c85d096571f2c3e687b68cf71f1433d478d8ba21f2c3e487cd0fba1f7c3c68b2b0c092e96534838894ff17242ad84c08eb711bc53f875a97471694297861097430e641cd837307912e7e2f18b9d880a18225cdc88717330894454473b8e760ba25cbcb75140209925cac4f70b152e4e50f838a9723034c06d826a971f141c30b4b8d86ee24ba5c5c3bf159d273e1b983bf07291f6e3ed89cf0ba92e262808586962f136428a8b170bb12e1e1a285d915032a043e54499892e12644f24b8587fa0e2a5c1c23103c209845c0ca0116e92dfe2cc838a96fb02e405a89f6964f08745934b7b844e22a25a7c285169d2de63058b7795da0e2a497c83d125e004251dca3b0af12dd605e85c703ed2dce291899696e30a6c25d4a9589421e4654a87908d532a3c3544b6f8a2a181a353c7cd0d4d1aae18f83988ce719cc3554b6d83ae2d8a343c68700b92dae0eb8b6496d30a6c5b3c491096d2d7e2d68398957b01743a087d50d091b8e0a680ab0dc519ae2f789a90bde19ac4cb49ed8f8e175a335c5ef120624bc4b18abd0bea239c5af84d9134a14bc5ae866b13da2632335c5ef120617d447388a904322cfc2ea87cb0cd61c2c132815b10c52d960aa8b63954a17625afc5ef120617d44738b5f134a22a410c892f12c62af4297886313da26342ec87cb0cd61c2c0ad8b5d04c927b632789ec96c306244f24b5f8bb21f2c335870b0bde240c2fa88e7115208640eb826316bb08c44644b5b8ba22a344f34b598b720d9c2eb8a690715290e521847496a30d1423a466996a219a43e485d70b22164c2528a9107192d5e10d8b5296ab16dc2e847358e6a0ba25a9c14d04c92d463a6878d1689)) (q (ReplayFast.packedGroup 6 0x106c6904d27829e033a3cdc73f0f3534961ca831d05292abe55782949a4702cc21c87c49a4310b448d4d1f9156178c4634d1d8476346e0a4826499eb087467a4d198e7a1c3268bc8cb0442223268ac0e70425339e5ba8ce70f59344e2f488e49a23075c4534d0f844a229a686c101020e047c685c0450d021a1a684c29d1a0f1c7c39a4a6f94de2d0a682c7390dd11f063e0831d1031340e2cd86269a030db41b789e499ff1cd4224866299fb078c0f2865899f711645104cf98b5e0e5a3adc75b0f5933de523860c99eb089c4454cf38b7e11043124cf18756190a677c4a10b3a0e22676c205012e33ae101820509d60384674c6b10e75339e39f86ea8a7715e42b98349068214ea672c24503c230645148b74941b0ff45064ce388162eda670c3fd176932f64a48cbc99bf2fa43144cdd822e04942374cdb8d421dea08ac235022a099266cc1e7092a1b0a0f4c1e906d61b0a66bc5e30446287208ac115040933560dd873299a7124c250424383c202e41214cd18aae17dc31e4ccf815a196a666c735092a196a665c7f510da2952650c459194133263af8c83188e2952663c0b9019d331612286268a5314a43d2c2e90f49330e2a48626998320ec4968a54997f20bc4908a54997b208c48a8a549977055c1354cb99322260c32689968e6f051c05c80d2881f1cdc2074cb7823a081265ac4070a361812659c07f0af132c6195832f08d532be139826f071132b659187fc99570cac19885709953309c62d8a54994f22543fc888f14a932964a68919104e2952651c9f904c532861e08486993f05345b6465d8b9a197264ec1570cc5326e10c8b6c993316642f585ed18c21cea64bc9f9162132560a282649927279c61d85528487090c0fb4c459876311428b875e992302944f24abd8ae615e40e28abd0695323e4af800f0f3925160ad82648f7725143dd4c8d829a2d8a645cb870a5e23f2644c3570911321e4ab800f0021300e4c8894f0a5e300a57bc5b915ed32161ac84889907092c12486869903051c0918b32923f21442f885f3123d31fe10d815504c931f6628838b18bf318462f4c7b8376189a625cc4b03c222ba63cc3ef08dd31de011802101a531d663989a50c9e2632639c64b0c92261a638c32b066215da637c30306020e42636c7af0aa531ae38c829098d31e142394c6784f609f42d84c6586560cbc2394c6386820fec2354c6187160c241c64c5f8cc21dbc208476b98a219c4345876b0eea113c1b38a7d07160c2420840f981f20e2a62ecc51089d316e139826f071931660a2823504c9315e4a4864f12a93156481864911f9314e0a28125019d31461b483cd07151afe1b483ef087a1afa627c119023618a20b1c6bd02c53136198832f0c49312e1398275143531262f48247188f15143134c45987612a4145875e988714e42614c418bd2170411881e104ca1c1c4ff86ef0fce158c0fa8af5040a305c3148627016a02e40e2817107b203840c086cb0d5d30fe28b8734982f08dc60b4c3d88e615ac3154c3b8a1230e624984a2986f0da41f7838a986b256c30c86150a5a14bc2f9890a9867123c2514c318b7e25f2617c185035930b611b8b56985710e41d24c2990ca2274614889a970f23c45c34c2986ce306a613c02300420342612c23f0482198a611c34d0cae1d02394ca890e511e4e3c984a49843056c0a6887a983f22dc00787a6983b1d5c3514a8b951615ca60dc0ab07fe0e2a60cc5e91591305e2f48c0c982b09fc2524c1387de0fec39d4c1186761222607c347067a301a564c5bf159130362de85410c4d302e331871f053d302624884ba980f10f42228a54980b225c451852f124d300e007876c97f30dac1c54b87801e1e1a369c3d901c1064e07086d303252b9628c8b4a944b01743d7854c92570d0452a4927801e1da2491c5af0761247e0078abe9237003c52e4917801e1fda489c18d0e65243e21c86409217003c3cc468f865a1a3c15048eb83ae15e2458c89110ca08644344891843608944454083807a0d1c04148258b8207d240ec5c90ac2130240cc5ad0729203e48a8949104627da405c1d30a1629523f4c5dd0f8e1f4c3e487e713e228245d5826504c6182408d83cd089e01f43eec6670ef51f5e2b0849d0a091f56136876713ed18de246863709091f362ff83ea8f8b0ecc1da85cd054d1f0e19083988d570c8c35547bf8bfe1efc10947c18b5a0e5a262c4c50b4e13223dfc0ed05ed1eee00787a28f7309dc1cc406b80ca01aa3d6c5c717f1004641880108f4320943d0479d90721e723ccc8350f311e9e3ff88b08f0f201c3c347a3903a243a3bcc8210ef11dde41687768edb20a43b647698ff61da217ec81905f91d9e40b87668e0b007c3824279805609e2136c80d04d90aa619a82a8854b0cd415242a7866a0a9a150c32d05410a7e196829e853b0cb414e42a184e20a8214fc271053d0a76138829c85fb203c17e400f801e0bf2008c92300211e8648b80108f3b24ac0084799924e00423c3c8eb00211de648980108eef247c008476d923600423b4c89100211d9e48580108e0b202c00842f785ee004213cc279002109b6136801084f709ec00842ed85da004213bc277002109f613e80108ccb1c1433247038e0a1c0a37dc7050df51b8638286e08daf1c1436b46cf8e0a1b3a358c7050d611a8638286a08d07) (ReplayFast.packedGroup 6 0x330265fc955197d332e4398cca8107054c0414b9f84462e7a5b4c4cd16d138562dd85d294ff172453f40ed8bfe03b25a7c4d1169d366e2e58d9a8d7f179c35f468f804e1a3a035c06100d51f5e2fb87d6903b127440e4927912e249a48dc8d51235242e4ad890a9b7b17f46de42a980560aa2153c02b054d169e2d285a70392073428246c596ea1bb43624a1f8816287a143c2870cc9349e05e8d2681b7036c0674e138b32181a6e6c6670ef611424b1c963001e24ba2b7c56f1b9938464b7837312f9383e24884d109451efe0cc821481db03b417d87bf1bab375410a4d478eae280c6a383a69a13110421e8d089c1b176c30b41d18a3207442b942a580560a925a3c0ab168d30262688c089c170a541cc4e09893e16c2703c2f1052937161148dc49c0b0d1c0ae84749c070d1c2394b7189a212445b84e018a4621026ffc283051227926fec285094937ee2208ac90b320e8a6fccaf907751cfe2ee86248b470e9c39f85a29bef14646e7479b8b8a0a6c05e879b096d1e563ca85709beb0ddc13d4bc193de28245e04df3941237c61f6860c9a4b34941cb4def8a3a2bfa517c2a317f628bc1d84ded8b7a08fc2a586269a5305541ff8d289bd72ec432347538156102c3a9838a9bd3373c4c14de78bea084a6f2c3ed0c29378e1138aa29bc30b4418f82969bbf075c44e4ddd91ea075c44d4ddb91e6075c44c4dd991f6075c4504dd791f2075c44f4dd5839206626e9c5dd0882053c202822b1481374627e8198990717046418687088a18a26e7c491099a128a694cd2908dd3736495856b09e929261de8a489b97115c2fc86409b930ff43044dc788162f1a6e2c4051481370e2ee8b9c9b830ab4252491790ea245a66fc5b5162208f466f4dbf92b614bc296890a8993173415184c89b7b17d42ff8c8e818b0bf4007827b04f21de422c85cb018a0eea6ddcb7f0c0936e62ef850f0c0d36de1c68db58b3a12826d9c5950b3e27626d8c3f3087a11ba6d7c34508d533362498ccc9aeb0fe46ba4dad8b36181a6d5c0f701f611d2334c2850cd136a64e88afe9b4f16542ea4da5837211d42378081024e198a6d1c5d911c5367636486629b2711642e583b0955719242e48aaa9a5f10cc696c52f0c2d33d62aa849d17f52a3e2aa8713893a130a2c0c8e30b0216ec455458191c6368c3e387c90fa227bc544878519ea239446588dd09b2137426788df11a223843f3875711aa1c4c283852f0a5a22c448d8a870be6185432786490af61604455884511b6239c6968bfb11b22a3c6c94d2d891e129c13f8b15098a0b5c690c2a307891c4e46f87130b56127430b88b1150f235420f8d9c8e27237c47087130c32185c32485a50bb6239c45584c3047a2f0a389c713086622c2389c8e10e26348469686131a5e2a1a389c8e10c92193c1f6871311ae10c4458471391b6237c4688da707120a2c6d288d9151e11bc23583a302ba0d3414f87130e81369e1b388d91b4b173415184c69b271d5c05e8d930b320e92192c10b02120c940244da38baa238a6d0c8e309b223726cfc07900f615e26cec433123535be6b786069b371164326863c9b33156c2e4863d027a18fa405c07b00ee11ca36ec2390476199c33886dd10160fc42008d670e76077c6cbc5df0a26181a405c6710dba182430685df0bc2202c52a852703bd36560ad826a9b2717044ff87570fce0e941d48cf30b420a6429c81f9096a131446f4a97941227bc1fe8a97170936460ed880b8a36202a6c7c29b075136363b884509b170fc4200875e9a0b0fb46b2475d8b8a02f414d875d074e16842ce81f91a0a12ea3aec5c50ec21d74376873903f2167c25d4d8988b20ec41d985ad06f6031409c86409b0f056c6c14d85891e12826c1c3fd08dd36062d083a694b718a452d846e9aff189c51481fa9afb171405e829b177935ee05280ad0cb135e61808a548e53128439482bc9aef16a41cb4d758bc218226b9c26304d6347411c815d14a933d667a88ca9ae3110c21d8a549adf165c2504a3b880a28ea6b6c29b074d35ae1f68394947728ec3064d69847e090452a4d6584fe0e62285c50b1ac9359e0e9880b14aa35962ef86069ac7151429e8a549483290430444d5868a13544254d61829e28526afc70914121832694cd290efd357626685bd0a822d9a5b4c5bf0a822da26adc5910b2e2f965f285d09ab32bfc11e8a0e9aaf089c1314b078b92156c3268b0709951e6e3cd83a89a730d1423946eb8ad624ac2f286268dcf1bac373873f0fd634e26aac6710cfe010a631c3fb0502318c51fca3f071135262f28d489aa71c9438f8667184a15143154d5186ce0e8a6a7caf303e91c9e15e84b714061c9a61fc23f03a609a2284c509187d35361b983929a971504606862b0bca301a6a4c5e714a9351e2ce84b69a8b12742d84d4388360e526a0c5e70c4924ae1a4892a9a7f02f45ba85a1074934f62ce84a69a77280c25b4d39874a16645644d378f2a15da69ac5190ae534ce2f98d2b88361852694c9ef07151e563ca84b69a432354694852d0a5e3484695891a9a5b235430c8613083e10cc6964a6f868a02ac0a783ff14dd34c62f88612952312845488388943f05341c58a1f019d34be46a86130c3217cc2f88427123534b62f8891a9a5717cc30a4d298c2618642f88d20993f22c464f4c1d874a30740674d2191aa))) (q (q (ReplayFast.packedGroup 6 0x3b8620f810a9b8b05546e24edf843a178c6704e03946a2ea20a9c1531c051c8e39186cc9dbb11bc19483ef0ebd346e1208d1a9db711046a84c0b865a302a76cc7e70eae09c46b889109a0f008c0138bbd103d2f5e3e887850f8e1f9c3ab8441159235c45e4846b0bca179c14f83011a0d2d0e1428a8913de2f5c5a14ed7829211ba76ac5dd19c13b4e11388a49da31aac2994ecf8b5a0de4676cdbf0c2d32de65b8cec9d9b17c46a24c31986226a2765c0e701413b262168ebe877317dc1dc4ec78bf211743234ec58bf63452761c5f908ba18f2760c22f04c93afe0078abe9d7b08e40e982629d77003c3b6400b80161eba6e4c58f1b9127de0c489f69d7310844854eb78a7210e43214eb589ce33526c4c3c11b113ace2f7864b0c792fc62ad8bf09d4310547504bf197e2366a491c3c10546248c2634eb1967e26a272ec4df1cb93abe20f8433183d3ab620f843312150b261ca82c907313aae32486149d5310b474c493d9d4e264426e893c9d4f137c26c893891ab0ec440e845d11aa0e52752c10b021e04b4042816c9c9b0dcc1df8e4c9d4710b420d89629d4310841de800f04f2288274fc37907d53a761e0848a9b130a8c6c44e9b801e1de274cc00f0f413a5e17e800f04ed3a5600787769d271854725841b12153a462ad8d9a9d1f192c32689a2991723f42968c8a9d1b00a401583b6949719ac5254e8b92ce10ac43b4e89931a10ac4434e698246034a5cec1d71b292b660de8a54957310b45c34aaf8ef6114a4e4c58f173903160738c6680db01b4062400f80da003a4afc06d15b1256e0368ab880df01b4037494b80da2722484c06d179e003c17e8c6691e3106c46ac42d121522de5578392912f10643e6c3790f991b9e4b788830862269a194c46f060611ca17ac971110a10bc20e8c8e85e710c420d842d122d01b64ad8e6912b601b448485d085d71104373406d8fa627c417988f100da22dc17588d5135a225a175c32912be0bac6de82f50c2d21d600b8a1880db0bcc47887d313e201b446a889703ae086445b88518462098a036c7d313e223c444b82f303ae0ca44af82eb1b7a01b4117826304d2089443a842b1296056c428490992120bca743c15b16d939ae0aa8b6a996705740ed826a85eb0bcc2b282f505d614ca4a7c2af096d0ca619488f0921313644a7481589221334250432992b639ac45b894f05e614544848815065213642dd8e8513aa1f4c3e487cf0b36165c2ef85e113e22a24504873d09423a1c3068309047208ec6b38a55196609aa743c2f30a2a22dc48488150652136474287c70fa61f244ff89f1151228240fb826304ca35bc306811703b6074c1848a549d0b136470a4e8385360e8a740c51b0c1939fe28d8e7d881a18325fbc3ed171d2bb628381aa92af17942f3830517ed03e66bd876a81ef03dc07c433995da1812199c3cd0c110bce179895706660ce42c34e7b846231fa73cc08114a901b603682f51cef06641084e759246132a739c5231bc639c63ef878f1c1d39be09f84889cdb05743334e6b844e225a412c1e110490e861d084ba9cd316ec45b4e67850a2fcc2eb4d898b963622732c1d50db939860ea8a5492a7053454e42f385ea0bac1798534866b1d7c0e781d50d0d0bce19a895305e60bd47308c029cc71f2454489e69cc3141c4ad89db892216dc4ed4e5f8c36095a72ec3450ae1396e1138d5714162a8a545c123019d11de5458dce83f711dc23e863c83e707ec2ca81f2937f0d9c4df4e598b3e16440fa4da99b521cc272bc993134214544d34e558bea292a729c425090939462ee8ac89c9f14542544e4d852610bc1c94e4b8c260c8c30a4e498b1e181a723c9a9131219344d04e458216043c0428048904b0914412443585e210d25fcc0a517f12d7e5af8616951715045454e438856390633586149c7f342425b4e3d8b160c642c24e3b854e0eea71cc9d1154538de1fe8be49c6b0a146db410d81d20432719c52d0c3138c62ab86429c5f18a40e386249c5b01743d74e2b8a4622fa714c049021136ee4f78a091b75389e68a87a69c4b17fc07482129c47184c697841f1c4314b460f4e1f8a5a184a59bc23d046e22ac2fa88c70bfa17fc60f85ad166e0fb41fe88b905260e6259bc23d046e22ac2fa88c7166e11040ad85db1c42290259bc23d117e08f411b88ab0bfa17fc60f85f5118e186c70f8b3702b60bfc45a87fd115e090411f88c50b6a17545f787d30fa2143c339878508de11d421e8c070ebe01ec34d80d301aa023c0614e21844e222259bc3ed07fa2cdc45c4e1f930208f445d46bd8a42100430641618d7a058270ec5fb11c5150e069854303f5386e3e08dbc8f9b03a43e64e1988361842375c32b0dd533262e08cc8957b009455e4c7d98b631f250fc0ab143d34261388d08979316e45e440ed801a03b270bc373149137fe2fd85f70bf2246a29bc02b09890cd619a8339098914c629882f10a6d359e0ed8d6699933134664456f865615ba36ec2590db92af66388abc8ed70cbc3b54a2f8b9a28ba29dcc710a7531f61978c7c9b4b31946d24c9f81e2327a6fdc26f1bfd303e1978c0e9ae316fc6fd4d638662358a495c32b125534fe1978d709377171c4dd4cff8b8e34fa5ecc32f19fd1f561978bd88e0b1c143ea4c07865e301a6a3c5c31a8d34261978d089a0309cc6804cc192c2) (ReplayFast.packedGroup 6 0x1c2c37789ef114a271c47185e90432264c5fc8285071234f42d08cea938f11044be8925087217d40578d2f12163e0c777899b0b9a3b344e389929f0716641c4828513253df60ad846f088225f44928475067a10e47a880f10c0225141348f7d0432073c4718c0f0bea02bc2728d2f12153dfe23a833d08de110421c8e0518c63d442b280f10c023d342ea87d30f9227c44f780c104d232bc7bf8219039e303c2728f8192ee23742fa80af1a5e3aea7bfcf7b18f731ec4e54f7d98c6077c3138f7b8bd217942f3822d0df61cea103c93f124a15946fc8439088225f47678f1b0c2e36fc45280af07d6238c06b85e90432081c313818d0382301a78dc44112fa24942d585db0c4e3bbc29c8bfb133537e663284730c520d342f28edd0e85330e1a687430e821d7c33885e519852cc64198c771662175261ec241047a056c58887d313e230fc3e887850f9227bc339846f08ea2fe45b584410692309434e80c301a6033c00a8a1893bb09a40ed8c3c8f9b29d406a867d802e19f23d2c52d171114ae7a68c7913ba1e940d184730c56139c29540af883e1f32047c85f1ef2215c3f88849109e023c1f683ff107e2164706885b157e215c2ea87c70fce27fc3e48849109e210c0578f1b10aa21342e682a31bf23b5e5198ea49c1b17543e48a890f8e1f9c30089e70f4a141c7068628811f17543e489ef0fa627c43f8884910b2210455f8f4b011a210c76b808e9ef308f44214f77838612e233ec39108ea035403d8c6f056e0d3401b867d0e8d3dd6219841f170d3dce2fa86149ecb189c7b286289cc3365c7304f719016034a7b7ceef15e53cd62fa8f349edb0da41b580e09ed718547258f68821b107c0864f69979e10da7b3c3fb068211d261ecc3f04d23cfc2228c3c9ecb11146b14f638cb219e401b4f6183be189a7afc5990bca31f26b9c5e7087a18a219acd1d066a35ca7aecd1d1b2e39846b94f5b84623d6654d8c7e9eaf0bfc1a64f539ea62ef27aac1d515b53d4e38e829e9e87148c6ac4d4386ea350a79dc4dd15f53ce60e28d489e57220c4fd8b089e470a546a64d3d8f1e1d3c69e83889db7089c44d4ed589ba22fa6a7c2271da923ae26d8519068a23aa512ca351621023e11e8b110f8e1f9c7a889ff1e521f443c287c913de1f4c4f88d4f195e318c5a1808f1e9628926a7c0af04de2f22512c23d1686318c0fa808f02aa36c41348a2508e902be58887c70fce27fc11e8441015e353a047c1f5011e07da76bc5a103c60e2c1c4828d1e45318e2228ed683bf09a423a81bb03bd28960db81de815f08f458887c70fce3d444ff8f290eae11047a180af017e3b6c315815d053607146318a2497af0fec3158f5118261ccc7368f3a96870574134808108e91a5626e85d116861f22060c4dd168502be58887c70fce1d5c4ff823d08822f5c76d862b15e612d40fa408f9ea2023c1c585991e72189c34f81c50d15023e7a8808f01821a6c34f86950d1602bc0e2801b1e553d46198832f0c553c6e14284dd15123c6a7a7c1d711113d364fd8b109e9705547a4c22504c91ae61b686b89a47348c3144f47952623ea79bc2111e6e08527a2c155045209927a1c441047a2c4c66f87c70fa2166c2cc85e50bce27fc3ab87e70f0a07d405f83a30c5611cc0e284b5125724ac2a687330f620d0c3334e75954e0a8c73a4f41914e0874445452b860a14aa4e3c365138d3cfe6b18d490c4d3cf631586290bce358a631c62b0c5215142cc8c631a913cee61e82689e730d9c1b580c0947f296c2378599147d3cde09a80ee9e6b18547258613083e3c9629687ba9c7f14b460246eb999a129236fc1b70376340c0fa41df8102017437586df03bd38a612b8f2500c238a23d2c491099e10f42ea87c915121f4c4f887c70fce280c5498285051638fc3138c0d1dde151c3d28f3382ba07541344e3f8bca187471f4f318c0217543e887850f922a242a089dd0f4a141c29286170e760fb4736846e9a2708f45d58d1319bd39d60598e749e5f07140fa4e758b9a07dc2cd8af30c4e10e429c8e749e5b01ec23a47a593ba2a4c145852b8f4a14aa754c41b1d5139b60a48e6c9e572efc3134f29804600940f94f278b2e275a78dca931e353c9609782569e47197c34c80ae9e430c041c44ee181d23b8278fc07f02c12b165628a36920f003c4834f0580fa3c1278ecc0f05793c6e1428a8909522d0c252830f07de165c24984951cb21cd431381c50d92060278cc32700913b6629c84c497af0e7458887c70eae1f9c76c8edb15920cb414f85e50bce2f5c38e83fb0ebd289666f8af30c561794656833114493c5e44f828511253c56361861f09713c4e0738d150b5a0282788c8c511723b544634f0f847a08dc4554df986f637e40504ecb86f63b2a6c5cd970c12362c3434f0d83ae2a72396c72d0f9d3c2e30a861317c23ab2784c3650745338e1148ce29573106c55c4f0782460e92782c08108e53c0e574838a98f310f463c4f019b7a256a6fec49109a237f277fc9d30c113bf63d4854e9df70dbc04783a69df30994131807d039e058277bc7850fa13bd64f5893b09ba263a4f5c4d713d53bce13d87b89de32bdc322c6450ba93bbe3138ded0a8e301a776c19f09453bae30986151c96261c296841f1d313ba61388273122211041d14ee78046009c1d44ee597d22c42771c69d1849)) (q (ReplayFast.packedGroup 6 0x56c2ea87d10f0a11bc22084750f9227bc5fc87d30ce6090411b823d013a01ec04080d3153a030c11686f50d3502760ad85d50fa21e14632823f048208dc34586f9045a2a7461e89ca807700ec04e888307fe023c0558833124a25640ad80af044a3d2c38387090e161c3c3f386b313de1a9c3c2810707222dfc06a8c7918c611d4186803d056e3d9466142bf96a221d20c3c67313de1e1406a867d072102be452809d8076023c0ad86011e9a175459887c70fa61f443f389f10f0a09a40578187013a08940eb8880830f31e47a883ff07f621b44ee8880813b056c2ea87d10f0a31e43e387e71ea21f244f787d313e232bc23a809d06822772057c08f02b617543e8878518f21f4c4f882690f8e1f9c7a887c9151219cc5988f4d007602bc11281a3039e0754436818707da21f470681a18342179424986290946111426e876283430fec6038bd6830f15942ea87c70fce1f443c287d313e21f240cd80c110f902be2b2808f02b62cc401d8601013a0ffc432409d82b617543e8878518f21f1c3f38f510f9227bc3e9867313e232bc0d08c6308ea2d0c0558a7518de035415b8cc28077023c04e8653015e25644928833134222940eb80f102b609a438387090e161c3c3f386d90d4e1e1463c8f67030e0fb430a8f730c32176c47185071eca086401d418782b61c3c3c28f6718f21c244f786d90e0e1f9c0eb8c6308ea0d2479f8f650bb616642f28bf90c260e2c39d8507015a1a0c3328043030e06aa057c65302b63d342ea8b310f8e1f4c3e887e713e21e141348c79015e0fb41fd86151ee618642f985f1057e075c10c88e0857f3d44602888f13b902be0ad85d50fa627c413487d10f0a1f244f787c70fce3d340788601195e11bc23a8439088206840eb8219039e25ec0cd88e1181e03042fa80af09ca300c30941a18baa1f443c2815b08ea318c3e489ef195e1f4c4f88c790f8e1f9c7a88f4d1ec232bc2cc8f211ef5027604781a107da0afc452809d0fde27c44a2821911c6081e2fa83530c2d02760d083ed057e13b44528993124a25641f783fb011e056c598856501e2027449f86291592189c21c844512fa0f2c38387090e161c3c37786d90d4e1e14103805103aa1a4c47182190076139c60987350e661a8424881e919d607840f380c30cb602b45a4403b836206a401d8073031a062464880d4879710e44a28f3304323c6c30e88e2813b0fb441a82ab079613b43148ac9087225f4767809d0f891a4e2fa861d815e33b204ec3ed1d4a02743cc44ed8bb617a430b88e306a736fc0768798857f06841fd808f02b62cc42b280f11e9a17543e387d30f921f443f389f10ce62a243c28f5104d20afc1a98f330432068c0e7861d0872111422086930c4e13b439b8c0689db13942768f810ec7129c1c3828d1432035230ec6291bf2165c30e435382b609a47a883ed07de0fec598856503be18a431384450a7206ec4e58afd01aa02b4052838706a61ca644784e286a715942f985f1180a224c49383530b0d138e30b889f0a0e333425342bf811e056c2ea87d313e209a43e387e71ea21f245448f4d03420fbc1fd8b310aca03c415583cb057e3ccc10c81a3039e138c22284650d261ca439bc2750c391ca63138441088a10e47a88eef14aa1a3c27284ed1f020a1426e87288d27165c30e8d4889c717543e387e71ea21f2454483ed07de0fec2b2862b0c52176c2cb85e51a5e185c296861d0e66138c79888dc8c3b09bc253891889c717543e387e70c5217942ed862b1ea20fbc1fd873314aa3cc40898ebb01d2379c10a81c904ad0afe0ad85d50fa627c413487c70fce3d443e8872f0ce63d341fd8b3103be18a456486270872111423281bb13962bf406a80d3070e02cc16282bf09ba0a641d9897683bf18044478f7a8343023c0ad81a10fde1fb43f589f10f0a28d44a2846f08ea2c4421c8441067625f4452821911c617d469781de8343023c0ad8b310aca3d443c189c70efa1e243bf8781140627c433989ef146a25141348b11127e229479982190342068c0e788e30bea34bc39b8a3f08721114220866312fa1c7c3b180af053a36fc4858cf51336138c31385390b0e0cec4fb869289c7165c2cc861d071212dc14584e2947f28fc4fbc28b13251cde4928f5102b62cc439b8a5b159210e4603897d09ca02bc4854737924a16642f285e71a920e2c39a80ad0cf600dc39b88c4938f3d440ad8b310aca31e4631846f08ea10e4220833b138e1c2438586d913de1a9c51a8b11124a25f44528b6105fe0d0c183830518de02b405281df11c617a410c8627036206bc0dd89f696c324947a8815b1662330c03d808100ea035406980ad014a02cc7be88e30bd2086431381b1034e139c5b04f7d9d961e624e3c15b08ea0cec23784410872318c63c8f51166215944a28b43033624944be8cc305fe229410c88e303bf17d4057890b0f4a0854073879883372d0c0ad8269128a11bc220847518c631e47a885d50f8e1f4c3e4867313de2fe46578cc305be0c046378389015a16842cc859d0c4e06ec0ef8663125628640cd869d0cb6034c348817b01851e0e047815b16623df43c4877f0f021e0c4f889ef146a25141348b11114a06840d18f330432238c7c18a5b138e0cf414083129efb3d44047815b166203c463c8c6308de11d4702833d1efe24947be87070e12) (ReplayFast.packedGroup 6 0x36e06d89a10baa1f2450488a3044e2a8c4c840db8e6e304406d8b25113e13642ea87d30ce61f244f785dd0f8e1f9c6268bab141232d4313853d0a8a27c463c8c7d015a029454489ff0e4232447948be7123227741fa844b0c0a1a1c2b48cfd04d203240fb4be79e52151428a878917ce0fd44ee4c91915e1ff445f851517ce0fd41c38ccd094131f66298c51195131e60ab81db04d1304660880db81b6310a375ca9d02ae35a206dc5d50f92282437580da98bf17543e48a090a161fe44478ca71ace055c54e4c43847a2312609c1d711492c9611381d7164a1baa39bc7371822304c61ec4d910b1304e60885d30f92282437588409823264c45281d71cb51cde11e885f0baa1f24504873683bf17942f381de97bb189c31485450ed5077e2cc81de97af0fb46084521880e148430249c7938e305a047c14d0156023a5b0c7790a5a105c00744e38a46138c0a28d5895db0a1426d8db7094202940568ccc95cb128466984951cb229d63af86c70301277629e8d630ebe02e436389dd03ed150e0a2854294b7282c521c87d044a227a51fca0b10ce28a6112888887cb08bc78785f51bce084430a86131c960f9427e8c1e944f17d430986151c9614b420b8ebe943b105c48b4a0b88563dca271c0bd047a177472d8de309c607543ec89f78cc627fc3648b7513bb07cc0f18180938f28a42b1487582ce256a354c14d01561aa4365416182360582405c14519391fb6101879382e206023c8cf290ff91e26137827509411aa635480ce8f07282c3654477899a11da00ec03f006200743c9477d9a2a1e623b2c4270c211d8e61a8427082e242c6df8d308e6f1bac444438f9b6a0e3a394c1d71a691c866068be917c51bee28c89e68dd7089c6f746cb84522872350c3671d051a7e26c869d8ba21f245448ae48d370a14554469387ea1822075c0eb00dd19f617d85fd17b9187655185230f22279a24dc52313cd0f6e1ed836b01c5036e11e88888003036c30d837f093600044c5454990f630847a4449b8936152406d8857122a208c4a48227131217545db87d30f92101c1fa89f11412355c13281cf028a398224dc0db0935152606d889c8a87055c343452b8fce310c31340db8c360dfc06d44e3836e06ec6bf419b944e2bca06dc0010ca2036c11e819b118e089c788419b9082056c59888a7033622920d0c6b30d49066e1fe85dd0baa2fb43e387d10fce1e146268c3d02b611d419d85070b1a228a06dc0db0a86056c2718b31125225744d38b111e9a1f1c3e987c90fa21f9c4f8867315121e14799826918f2075c0e781a30336265429581a08337066c06089948a8721846a7885e81b721040ad8b31114e17741fe80db1622229206dca5b087a0cbc3e387d30f921f443f389f113de1e1465780da89c717741138a0c81b7318c7b040af889e1d94366408f81b609a2000c0011312023c58887d313e202bc0a6889d044a099424dc23d117902be0008989011e2c443e489ef0f8e1f9c4ff8823122a252430080af117a08f424d8157028a138c27686270c521dac0e2854903ea168463e44ed8b3616647af81f518c23ce431544e3815a029406481f703e6166c0f18627038a203a24dc8bd047a21ec58887d313e209a413281d70432261c46d85f51a5e1e841e5c0e71a2a08540e48e2883bf317c5bf40af8002227204ec70b0e1e1a9c3c28f2d01a902660ed8349148609a201dc5030331008e0118021004a150a000c03b047a023c0ad8b310002026446283fb07fe0fb411f8241045e056c2ea87d30fa219cc36d878518ca027412c81d50ce219fc0ef80d5068602ba0efc22f015a010c057cf0f0bea084430b81850a0e06ba04ec5d507fe0fb4057823d045e3c3c03887d30db617d404e82110c2e00e45f0819900d205b40888866815f056c2ea87d10f0a31943e986db0ce60fec1ff83ed047e090411781df01aa02bc1a1c0131aa9077e120823f0ce219fc1f6822f015a010c057cf0f013b17d41088617030a2bb204cc001011e00ec11e88c502b62cc411f8241046e08f411785d50f8e1f4c3e487d10f9e280c33986db13de1e146578bf918ca31e423784750882188c19d80991c0a0d0c0ea807b00ea2a7406a80d3015a030c34d869f0e2e1d7c6bd86cb0e42062c24d829d0356141c288829107121684344809d096e060a04ec5810bea184c10886531762161a04cc15b0baa1f443c2846f0c46110423a8c650f9227bc5fc8caf0fa619cc3e38a030f9e08fc120823d184a1a1c34e86c901862d2406980ad1af6286415b8c0f05620aec1c4818b093612dc2d081830d110006452803b046e02741f683530ca615941f783fb07fe023c0ad8b31047e090430085d50fa61f243e8867315121e1463283cb000201e406a80ad014a0e1c447888b0bea138a000c601011e056c01d8237048208fc598809d07fe0fb41a986530aca17543e8878518ca0f2c3e48a8913de1f4c33983fb047a2a7411681df0dee1bec38c869d015e316c06780d5182600cc40580010882030c04c836b0d860e342498290815f0fb463283fb07de2cc405680a5070e02bc2c085f50e510f2e34589cb0df208b454e43538c2a17d444540af911e1bac44f409d811e056c598803b0c022294120823d02b617543e987c90fa219cc4f7878517f2319423784750882027405580cf01aa030c03d8ee2813b)))) (q (q (q (ReplayFast.packedGroup 6 0x3d4409f80c908f613b60fb8cfd0b36311c2a1447b8f4e219c073842b0215036e2da81170baa1f244f787d30ce6309c62d81170b6a17543e989f118f21f1c3f38f510f9227bc339800108c60cfc30081df01b50a8606e833f0bea08bc11e8e2710cd037604785b5022e17543e489ef0fa619cc4f887c70fce05340558c7718b603747a8826909da3d3a06ec117011e16d42ea87d3029a27c419f822f047a379c06b88b505420374514826a88ef0f045e842a1847a0cfc08b808f0b6a17543e98673045e22d46f380d704821f244f780ab029a31dc4f88c3f0d6e11dc0ed825903ae1a1c34082a088ef28a460841ad81ce1dda082c503093d037612085b5022e17543e489ef0156316c3e98673029a31dc4f88c3f0d6e1f1c3f3800108c628d40ed82590209023e2b2833f118a170400089c7011e03743f78117067e23142e08001138e11dc04780dd11c612ac62488a511c608f44ac88330aca08644d78c410e0e202c4ff86ef0d92145a06ec883106a17d406e816712b628cc7be40dd885602be5d78798811f11dc25589c7073a23142e0800108c608f408b808f11c607842f48b5704361c1c4ff86ef0fce090c1028c490c5203740578516811f045c0a688c5047a304c13487070fce264c19f85f5022e02ac0a689c708ee173446285c1000208f4047826901661c244f781ad0c26185c1f6847b08fa3c0a0d6c507114a045c462814d015608f4134870b0d4e03543848a8913de1b64359808f01720cfc4e3839d0b8200042318959124a20cc11281ad007a010401f8f3d18a231745768a538ee627de33d803688ef23144cd856508ee238c60b87ef8fde27c44d74477867e23142e0800113ee220c215899b0bea185c45281d70a0e11dc4c949f7938e0e74462899b12b224946098117015605342a085c10002118c11e808f04d202e438387090fce27bc606862b0b3217942f38c5d18c2294a4e3c8c50b82000408b895910660cfc2b2897d017a271c25589f7110610ac61788e30ac630f64ff8707135d30be44185f50c2e1e640738d15156708540e48dd093ef045c05e83670b8208f40a680ab011e277460e81db03a61a8c22689f6938f231408b897d017a266c55989c711c52ace19f88c50b82000408b80bd047a266c2a08a750d462774441842b0f1617d430b85071b9e264a53ac5c113fe1f9c6818b748fdb0f04153433f8aca032c2da82df8b82231208bc1170b82210a08bc1170e1628d442f833f05bd045e7bc81171082075c13182191089045e421885f022e1c2c51a833f9d0a216208bc8410aca032c19f883f000210ac3f888431ef2217c2fa846303ae09a430b8507187a1cc43e387cf0e7a15cc3f385450e621f1c3e789ff0e7a045c6058578822f045c627859b03ed145e0f085e90fda209219fcab30e1628d42ea885e85bf159419f411d8fce27fc090811d15e607da0d6c5f5020e03f41f680d70c2e08542838c2e832f0b7c28f8041032e06b2225c125089607dc28b828b0b3e1282225cf51089604940fb81f30b36078c3138c0d0a7a29d2559cab319851aee1b486ba871f0a2c28b838e99873de413181d710810586132826300fa058265ac1cf19690076054801c8133057404c434389ba399a010c021068532d61138e60993b089c7ae4c919ea23cfa0efc5dd03bd1b162e386c4803b0a2400e492b866224aa63ecc651db902760ac809c98a717d47854c118b72254a605c32b1e3d289e3278a26868701cc1a14bf184ea33323b1c64f0ec52f9e72a8f3497bb172c5f846a18b861a825b8c027181529f62e18b70939317bc75549c3845227224abc4231d51248e2e58ec68fd3172c76143b98b920ee21eec32105290cfe4d885d285430d9c53e8c6101fa006402241058d161dd41508c5d0c4a0cfc6b18409020a0e4219fc36907ee0f72160c15104d5041618681048543166415040db8c52314c5ee40cb81b6269c3f485d50f9227bc3e9867313e21f1c3f3875713fe268c4ae8929106e273463c88c709da0cfc05680cb017a2dd44dd859b19fa113431385450d0d032e41b892912ba269c2ea87c713fe1f4c4f889cd0fce19cc3e489ef09da0cfc056892318f2000423180cb017203241348c3f03ae1a1c5be868b0dea33f43ba822d03ea07f42f481751a26286c1b4844e819720dc494895d134e17543e989f118f20b044ce897f0b9a1f1c3f386730f9227bc276833f015a27fc0f981f703c633f406586c703a60602491c2651d7a150c064872199fa07da276cc790002118c0a680ab13ba30fc05e80b90d161dd462e86291e7a10245bf433f8baa1f4c4f88c790ce60004231833f028a331a19fc5d50f9227bc3e387e713fe13b45ee42c18baa1f244f787c7140627fc2a084d30e42270c2cd859902fa05ec0fb8b7d017202b4150cc611a91032e4d385d50fa627c41348145133a31e43e7873d0fa21cbc3e489ef0f8e1f9c4ae8929106e00044bf82c10c5218ac79e8d530b3214e463082a10992032c4a08ea7067e0b0a160c97f133a257449484630872248c4a084df0582189c2b989570aed0b0626f88370a8a1a3c3b5899501960b024eec14d0156033a4e6c23d118d1fa606d88608e6f17743e387e70c4e1f2450487d313e20004231873704c606ec3f4473797a60fd420385dd0baa1f1c3e987e713e22eac313826304ca11340dd8e611399) (ReplayFast.packedGroup 6 0x256c2ed88c7047a2f0c2c3435f809236f4647835f17120852107c20f15c214d419380eb0b6a00041138a7295c317f4623420f844e03ac2da8001041e29ce0878109083210a40b389270bfa256c0068768841f089c07585b5019617742ea87c70fce00042da861b0ed203b4107822f0c4e14e45708a7300912b86031806104ad083e1078213176217f44938a7386ae161a524cf411453089c570480990121d7a513c02710a5287607585b509b2075c65185d2804f21647bc8026889f325c075427595321faa013c08f089e210c42e80270c9e287441f842b0c2a09d430c4a1d889e03ac2da808f10ba009c2ea87c915121f4c4f887c70dde289c4228891108217a40f080dd15ea12442678eed04c5009e43080eb0b6a1fc4424884f011e009c43acb1101d521be07388748f7b184c72586150f6714b450e4763801a2afa1f2c8c30c9e08f41f245bd97e21292227c0eb0b6a0004429433f8bba148c26e89d4832f34ec3e340eb932622942de80eb10be23142e0823d067e065c2118989033625f41df837f1c2210c461086010dce0fb41128f4b0e0e1c244ff87e70d662a243d9899b0ec6040c06b839704fe12443cc80a10166113c252476381d616f41bf88c510be08f42e0833f084626240cd897d077e18043738f4b0e0e27fc3f387b3133625644198925007a00fc020872b0b363dba395c1f503ee05f40bd8b7c832f16f4075885f118a170411e81971312066c4be83bf06fe38441ca444f8b8207dc0f9859b095e113a0cbc5bd01d60f0c0cb872b0a8f151c441472b949a0ddc3cc4197914a0cfc2de80eb0ec626841e188c5047a217c1bf81d710de1c1c38689ff0fce1cf4395899b15821ecc53a81970a72220c26185a914991ece2e0897d1c2239d2395c4cd0365065e42f814d118a075c43787090db21c1c3f389ff047a256449280bd170629d45ba81f30a7a15142a081e315e6060422386c70da2065c3af45bf8bea185a2dec96f118a023c4d085c100021d8c19f454d87821b8c05e897c8a8f089445244e3815634a219fc993134e217c5768993067e2292227c61b0c4e18ac2d985bd0b7e30c421c899b1c222f2a19fc9a701d6113c1e1885f044e2a8c3ec87e7118a08f42e0833f164a2eac09f814d134210e444183591ca5113e4b78993134e138c1ce8c43118a22942e0885f011e17744ac8833124a089c19f8aa31cb6073c0a281570a861f643f287df0cce1f9c4f8874f0f62189c22782e707ea0da42a684910f7a078c67e8d7b051a2b8a271c9a70c3625f461888c5114a217c05e823d12b220cc1138aa309c61f644ff8a750d0a12d40f9419b817a11040cd42eb9b2a29cc0d442df8726081e1498e968367150439440eb9326229407588e30bd20b7c46285c1047a0bac1b98a49131224fc4ac8833124a217c10c87b30e0e1c2c38687e70e561cf431488eb087a151a075c2df149228a41758601036603ac45241b386fe220c3738ed71ef903ae16f8a290bea231411e885f127e29244c4815b106a20cc49280f11e9605ac386870f0e7a1e1447589a1040e0fb421688f108de11d4272833b181e06cc3cc804b0f4a022c0758214840f081c51442df949225bc16f80008a8f17a43f386270c5227fc06e88250ac613446f684b50a8e05ec05a8c48949328a4175839d0ec62684047896f1c2229224e3c3bd07290bae4be861b1862271c4c4844110be231411e80bd03370bac5ba819b19fd271e5148763138e238c11b897d10be23140f08c3d16e9304e3b189a0938f28a442f87631342271c4b78423114a075c609813f029a02bc4414c1392fa217c462823d127e0a941348c130e0d31266078dfb0579311e27e821498831d5c7844c3f83c22dd2617c3bb14660faa3d9c85f128a09944c4814d185d113e2ee8a0d04ca098c0a28157039e1a2c333877516ee113c3d94bd395fe2f4c18783cd1d6930be4418c17877a2932609c5c10d0a0b4c14d899a981b10bc1cc4bd1861e103a5bbc5270a261cea5a0c3f506d22dda514c9a710be264c5148aed9312056c462833f114928a649f88c508c6269c4c988a50b8208f442f85dd12b220cc1138de3067e2c9472d87d9028a055c0e787e700ba1a2c5d586270f5e1dd473984e30a9a0b9c22749af87ba0e623f7c6710e820d3a342c0bd0d0914ae2e0852a8d0b27fc3ab86848e6f1f9c4ff85e91a46158a342cd8116e9145e1bb801089db2934440444b86da0e9219fc2271e850b4e76c8a748543105475c42758a5e247a08bcaa310b1009e1698736804b009c01284ba81bb07844ff86ef0fce209457a8627038a13c428b854d0d9e1ec206dc4950945023e04785b50baa1f1c4ff80dd1e1e1e4404785b5022e17543e380dd04ea3c3c06d87d313e2112c0568c790fce27fc15081d303ae0cfc7a7444b919a17a4625433f8b6a17543e387e71ea227fc3e480ad151216d4445889f0bd2158c26c838519b22df2150cf0f04d2098c06482a10432158c44442a19ea2233427688aa84eb037404785b5022e17543e989f1029a30b444588911681037604785b50baa1f2454487c713fe0a8413a879101b909d613782751232136425240dd867e023c06e82a101b6045c05685b50baa1f4c4f88c790f8e1f9c7a881fd0f922a244ff80010c021fbc61f826904ca075c6eb822d1112136437c868b023a112c05c86848fdf)) (q (ReplayFast.packedGroup 6 0x191c2e5897c80ab16440ba81f880a317ec4d4404f924a20cc65a4043809a08bc023804300a206e411c826b153a2d8c384870b0b1e164c2dc89ef14121a9c30386091b92147429385231b2e032c14386bb03ce03541c68735002e0ae46354043809a011c021826b15b62a74384870b0b1e16e450486a70c0e18246e4851d019607f4117828703ce2ddc381824f009e048c35d80ce808701340fe822f008e075c0ea830b00aa1f643f287df0fc619cc36d874f146a1e1463b85d5163a16542c785910b2616dc2dc811f0246049c20880d3019e361c00a80a50da6079c02184070a4e0e2418686a880871b4c10881850086144c5bb89e50d1a1b3c0c140438da608440c2867f09ea15443d48681008501560fe80cb1b2e026c304860d0b1e165c2938523033e175434987c70fa61f243a680550246280c33989ef04de034c0678bf905d21cd400a83830d9a1ebc38c82910306153c15c894e81370a1c6cb80cb03fa08bc203869300aa047c09181270dae026a143c5db0bf62dcc303409b880e0ff46cb80cb03ce0844174873b030a1b343cf86bb019e2ccc35186a5165e27bc3e885d50b2a16442c985b71c92026c1c681830a461a4414384e08d77101c1fe80cb015a1aea36bc5b91de11b4e2fd88c88d77365c10881e717621aec3038523132e148c5dd89831b3622ea35dc58f0c06175454f867e83cf2454496891103ce248233fc6570cfe010e02186a9842206140d74693849e2c7440486fc861708bc2dd823b0baa1f1c3e987c90eae19cc4f78a0918ee032c6cb86930e9a32bc306830b19691a4e0ea86670ef6075c02383fd080e32f42288cc1196a32fc3d685fb03ce2442332c26b0e1227bc5048b7f0d9515b63548599143d11ee20580ab049e1c0416d86a518ee035403c868a809b013411c8888809b013445244118bc20fd435d43f79682318452a404d809a08bc02383f70246049c0678b330d461a943538b2f0eae282454b870b0fa22bdc13585d51c9215b410743f7809a22242dd8adb0baa1f4c3e4867313de282463b80d518b6032c03c89cb032a359a026c04d11490e0e065802d0d22279216dca09019627bc304860d178232bc2ef830b0cc10136026823b1111083e454889d1146226c2fd81e78c9a2b52026c1fd008e01340f385bb0ff22c720f3c04d153a17543e9867318ee17543e48a090196272c0efcc5f032b101c740404d809a05e62dd8888809b011c54e85d503b601e43e987c90ce62824069804d01971784349404d819628244f78179178232bc306830b009905e60658407111e0132065ca0908210136504804d015a02940fe875f0e761bf436b8665049e06540f881e3019605e430440cb809a1cec3328a090706032c30381798b2e05e2065c5290c062fc4361404787ee083c07585b50baa1f4c4f880cb04ca05140a6826300fa011c3e387e705b610243e489ef0dde0004231883711ca24a42f486270c5206ec0ef880b0a860294056865b0d5a079c369820487ef083c07585b50baa1f4c4f8847b0197011c07585b50baa1f1c3f382db0812083c11b8801119a23945db83f5080e032c12080eb0b6a17543e48a091b2e32d437540cb808e08dc445404785b6083c07585b50baa1f4c4f883f704ca05343c8888510721f1c3f380010f3a039c53980cb008d1e4610780eb0b6a17543e989f107ee11ee132814504c601f43e387e70f9228242ee8bb715fe189c1fa84070376139c6538de319490fde11e82db118e0fdc07585b50baa08fc120820f0f9228243e989f1176e365c6f183f5080e11ec0ab8ca488f7365c13581d519490fde07585b50baa0b6c11f8241041e1f2450483f702ae229c5db83f5080e329c208cdb9113d0fde1fb80eb0b6a17543e387e705b6102411f8241045e083c3e9867313e2023c1358c77139601e406980b310ca3c4c3b44409989a17744ae43f785b6083c07585b50baa1f4c4f8814d19c6273413243e5881231841ed810085cb19c433f868b0d5e343402283f701fa025c07142db88f603ac2da85d50f8e27fc7878791041e03ac2da85d50fa627c423d83e51e1e098c04780010f8e1f9c132807d028a118c3de81cf1ea218043e489ef0dde27fc2a1874903be032444882db05ca10446574891815a35ec39088ab03ce062457a41df9ea2316c0ef47bd9ea2222c3fc85e918f511ee300820f01d616d42ea87c913de1f4c4f887c70fce27fc0008463011e0f943d98921105e255445187bd04c609940e7807d027e05142a181df019235ec23d81e303ed077e2da81df0ed618a23dec23d11850f9610780eb0b6a17543e989f10002023c0a68265047a0f923d9c64f0bea184c30a8e4b14161eca107c0eb0b6a0004047820f044a1ef444885f51146193c30a8613082e38fa3dec20f0452343a107c20f1162083c07585b50002023c3de8ab311c208644514ab38856193c30a86191c6617cc2978c050432246a3deca49041f03ac2da8001011e083c2fa8ab31102193c3de4ab3841e03ac2da8001011e282c3278ab301ce0042559c42b0b7e17d45598de6841f2b7c10780e715c61e72576c0e70ed12b8e073835f844e1da2107c0eb0b6a0004107883906be29ce08781090852059c780435f841e032c07585b50baa1f1c3f3804681972b841938534808f03ac2da80010f3a03b441c80cb06be10a41ab80470216) (ReplayFast.packedGroup 6 0x172c32382110a02072c2308477134e010c4a0822f0d86053438146c389be010c5b688a68d270ffc080467f89c2239432486410c7e11742ab8e4b12350aee11780430ada19fc4d188c311c208e411d8de7130e230c4d082bb01562204346cec500210aee2dd85d50fa21e143e489ef0fa619cc0ad8adb12aa2484417804701aa30dc03c868b0d0e1dd42298a3908de31f444083ed09ca03a42df82bb180519fe11780430d26172c270868d11ca234c40086490cfe18fc055855710d22a1c30a468d845e010c349856d09c20dfc34686cb0dd619fc05585cb008608bc38186490c7e185472586c28e07221437ecec50f391bae4ac89490b761b4e0ad868118c91b2e41988230b76056c598469389c225fc46c86491392392c3098bcf0a5a3a6a33fc22f008615b427085cb0cfe22ac46d88e511c6056c32485bb0c8218fc2ea843908ba155c3e8891b0f0a14bc55a846e8cff010c117837f0d1a19fc49285bb150a316a346c5cb118e1924320863f1392392c22e85571d5e10da33fc23b0472010c117837f0cfe1a4c34682bb134e192461a8c531ed10aee2dd82bb0baa0fec1458a6a8d1b0bfc15d868d134d0aee0ad80470b762b6c2ea87d30f921f4433989ef15121e1406a8c3700f21a2c3388a5513961dd43a0851108a611cc1a682bb1c691a4e11780430b961a4c4ca86490c7e2724361c55712111a4e4ca868d8c92392a33fc5cb13161924322c6410c7e392c22e85571d3115b62708e8f15aa25fc4bd8e4b0c262d844e444f5882e3a6a270c5ef0bf6239223dc55b0c8d0fde2fb85f9134225f444186d312150c3608c8a8a856b048c09386d6856712f425c82b3053908d62f085df09c101566bd8cfd00aa1b0a0c6c9470619010e02380430d1a08d40c6847b0bb60ad410e823109e90ad611a818d00860fda11ac0430cfe15b40c6847b0b56010c349821d046608d411888b5115e1ff445e8edf02b60ff432285930b6e37242ec88c10fbe1f8c2ad874f0f0a0e2423a82b5178a2fec45946938bb6180445588db0b762924670456d808615b433fc8e10462230a2b6c18d08f617dc2fc8043045e1b2c10e8233046a08c460f88b5115e1ff417f856d178a17543e987c913e22824065867e8adb17dc2fc8c1f0c9a1164369864310ce156c2b680b30d251b2e32685db115637fc2dd85d50f8e1f243ab8a090d9621a436988d90f5a10e440186ba8da7193422c86430d76156c01486928d770d5c21486430912157c4a546a9929610a4503469388b216942d68ad31c751a465ce888888f7010c023847b0d1b2d74473468195321e0223dc18d0c0208bc23d8681043a178c11888bd1dbe056c1fe85b30b6e290446084390c82191c2ad86548d0311ec0c680430c02200446988cd1156236c11c823b0b7617545248644859f0cec1bf83c511b20d9c5e489c104fe0ab414c82cf11a119160ad83fd0fa21e1423a87c914121f4c4f88d95019618243a680810bbe35e223dc18d0c8a2f142ea87c70fa61f243ab89f11412341c23d821d0bc608cc11a82310196182462588b5080e19fe44486659b2e32d465d8a5488f706343228bc50baa1f1c3ab8043045e22ac46c80bd0ada11ec43487ad0872193432086430b92157c2ab88df119e35f44688c8502ca059c5d94645831a08bc56a864d08f608742f182310aa3230c27acb17117d138652a8d67197511ee02188e107ef22ac11c823b0b7617543e48a09119a234c40086011492222c065850b032a075c52a815715b5063602188e3046223120c4c5e3031a06246bd83f68087010c4ac804305c60b8416c805b00b2014c11783831292056c632877f0f02282451a85d51b92089c6534383808e2584196832f023e251c2fd82e305c20b6402d805900a60cc41958ad50c9a255465382e9844e075c28e85750f6a1edc15cca09146a39242ea411f8b7219146a8405187d22962026c0f100a1010e0218227008e047c021822704522194117804d008506fe34586630d0e1dd432d8cfd08a201542f086c2809b34541af4043845e011c021814d037e0134433811f1a2a1da2026c1bf009a010c0ad8157028a08bc02382390b7617543e387c90eae282406581df073a1eb46838dcc83bf056c0a285d50f922824065804703be083a0dfc04d0086055c0a28047037e17ec2fe85ff107624b44b182ff119208e42dd86870baa1f2450480cb1b2e1d7a0dfc04d008609740ad8157028a07f402382e9073a16e42ea87c70f921d5c5048d070196365c18582b9163a06fc2dc85d50fa61b6c71581a885d30e0c02388c9045e08440c28383009a010c12e815b029a0ba4610887916122b543e9864d0db622041edc51d03510ba61178d150ef208bc17488bc834b06941084383809a010c0ad8157028a08bc02382390b7617543e48a090196365c1858cbd19820c34174c2e904210c36488881f14a90c2e203817485d3172c0d2c4591bd5047e2fd88a8809f17ec31f8bb1042101361178043008e053402840438086102c0558665008601340fe80470372013c185856d024611ea027c04d03aa010c20581fd1066047c02781230ad9047e0dc840b01561f9435b8101020e047c0d286870d5a0f6c3a942b9808e08ec3d680bd08a22ef43b882710ebd0a1e7238ad512f9010e0218047045e014602881838efa220a027c0cb009e05d6293860c8137))) (q (q (ReplayFast.packedGroup 6 0x1b0c023804309ea0c9c2a3853b0bb21f4c3e487d10ce627bc3c282bf117a219c05583ff13ba28e46408c3717f2030c66d8452857f05bc3618047045e010c27a832704b2151c6f3853b04b6035c1bf866b1ed619242ec87d30ce61adc3e489ef0fa21e1415f84770f9e1cf46388c77047208ec44e84e90d0e199c37a877b045a02ac51c8c3708a511de2ec87cf0e7a0964638825b0fa619cc63b87d10f0a1f2454480470cd60894433887b047208ec27486670f6221f428c8c930e510afe63b80470cd608bc15f84771102255411c823b183602ac1ff8a3906d2035407f880388a601cc3ee453b86fe08bc023866b1ed6192429d84d9148514ee440822511450c9e0b78327099708641188888864f08bc19385cb11b23b143bc4327845e010c0b786c3064e23642c0867f09962382274c349160a2fdc23a44cb91c622ac2dd85d50f922a24023866b14ba222c46e837b075f146461985b0864f011c117804302de1b0c27a8ec510061e9c13ec6c3045e011c3358de701ca05bc712821104b6096411c823b0d961bac5d8864708be3b143d08211176216ec2ea87d10f0a13a432482111bce03947128ec50c8e10e423783ed0c2e141c5f0856f064e09f41d7807102da044213ec19900ce09f21d7c6870b7617543e88785087211bc1f787cf0e7a1f245448a37075e132c4d9853b0f1230e463e453b9232264429d898e900708bc6f38a331efa25f227ac66b0c962b5c72184f510f2086c46c476b8bf6292237ec7dd08a51b0e0b780430322010c11788c704621bf447242bb8462231a0c8cd0f110905be0c8816f05751a46297843315591a361b3864918e6200c44043e38c7e18541f181a19c96068430944ef9a7e31f2274c63f0c2a392c309841f034313dc2b7416f834216e40b7864b0baa1f4c3e489f113de138c34880f10d1a16e4404839d0baa1f1c3ab8d070f9e1cf43e887850fa619cc4ff87c9056a0d9c0218047047202f437587ad177a1a1c33382710ef61b0c0ad8f671692034c69f80ad00aa286427484ef1cb91b0e05e89ef0b720d9c3b58451015a0f5c02a46918b7217543e489ef073a308454e81d718511a3634888bc89c719241b3822f18e6230c60d823111021a34470416f8342011c335839d045e1b0c27185c9121208c405e8a850c2a29ac7258613083e159436b84390c8613dc230816f12352a16023866b06ce0dfc7b588db100621a2535c6150c2629ac470852d150d29ae30a841f1bce0844072845f1762190a484c0470cd60d9c45e815b162637943e487d113de1e1460d846f10ce10e4484864289c7011c3358367045e190431f843909c61b5605e86d689c7011c33588bd1212138c43346c38342011c335822f1c861b542e48a6b0aca2c4c3e387d30eae19cc3618231017a1eb44ee843910d2190c1088a738a02072c23046c38aca219c4da814d0d8529ae36a80470cd608bc3408a0b14d3105c30a4a0b8462011c335822f141623841088e4b0c2613f42994a0b817a08c40238e4306ce08bc5348a6b1416246c21c8e3094d71ecc4e480ab13ba0fb45c94681873a1724154837f118629a4340841708ae1844321857d090637841e3468191861a043218c1f0a5a2ab423c8aea94d3109c5d1494f9c96388430946d5808e390c0d0866b045e190431f8dcb0872253c50588670d02053436a4a0b846202f43d688690ec219cc4ee46819186155c3408c1e8e07392c30984f71215068611787031416192c46289890462238c6f380d70342220c52ccec50f3106860ad80ab13ba06843494a418422379c71280e508be37aa505c0470cd608bc462823111c6084472586150c262f3c27e890a929f379c10883e91c9614042b7c2fd0add242630a861309ee3aba448c6491392184c20f8dbe8e0702f446242bb83221c0c15d480982ae076c54e4803962629a460d47bd85362502381c043118e08c447280bd045e2c4c3e9867313ba1c0a3dac23111ca08bc37e42bb8086269a0c8c19104620aec45d47918c96390a340c52f084e2ab215dc2bb032208c446287910d011e7e1b4838a8f2308bc023866b15ae22f40ad86d58aca26c4361cb6d11111a061178231057e2312322cad70b96392c1f184368adf003c633447795ae172c6398645130d0afe023866b15ae172c46188bd0c922aac0ad86411bca230421c85b70d0211ba15dc1910462010c46341918576010c270822f057e239446c88e315ae236c0ad8da116da222a002c05d0daa1a2c3ba86630cf6035461b838d08a6064469c8005006d0afe15d8477057e25d44be815b1176377456d42bf857611dc11782bf07cb056c3a68c20857f0aec361822f1bce035c23b82bf0ade02ac1f286930d6a1d3c51a86af9836164c2ea43e58156252441188bd047208ec2dd8adb0baa075c0ed87d30f921a2c33986b713de1abc4ee80d501fa0f9400982e48adf08bc6f38a330ade1df64338ec50f4d15be56d81d70ed23b2c432438d8d161dd461b80d518b6114c2398d391432005c1c685990b3a15ba3a6cec50f410afe1178de71466035c4c488c512b208e411d874d01560ffc34986b50d661a9c3a787090efe03541c88cb3057d1d367be88828d8711dc021898b02b6231c4d38d1115b511de02184e1045e11dc27ac97f0c96392c3098615042213f427a4477845e010c2708ad50c9611641098a330aca) (ReplayFast.packedGroup 6 0x1c244ff86d91412392406581950a16181c2cd81f703ea06a405c8ad883bf0944129802103be231c46287ff12be0b6c07ec0fd11790b6e45d85cb10ce1ffc4a584590c7a03fc29c88c31112075c28e82e904c60cec3848df30911077e0ef802115761f1c3e987c913fe27c45048f2904ca098c0a282db110a21b4439823310c90b6e01081df15761f4c4f8826304ca056c128825305b620e44bf898b12be172c22c863d01fe34444d142db8042077c55d87d313e2098c132815b028a1f1c4ff8f290f92282416d86eb122a0e0e119889c85b700843e989f104c609940a287c713fe3ca43e48a0905b6251c488823311350b6e3e48a09019600843e989f104c609940ab8145027e172c22c889705b60b9617288a3032a3af42858ca685cb032c0eb830b1b2e073c65f42db8c7a155c2b782bf885232220efc25104a6269c41a895f12b2008402381df1312083e0ad83fd141a09942cd858f0bc21c1c384870f13fe0b6c3c281f70eea361c05c845283bf25f42e58883106a11644a5863d0a7203fc4d088a503ae147413187090e1a282439e860d17ae15d207fc94b140e1064354855700d900b60168021110a219c44188790fea21cc58485bb1e561f4c3e4814502ae056c61089f114122b543268263057e22040e981de805b00b471340fd82b62834132858f153500b61098e2501ae0844010804701fa00b41328263028a055c0ad80ff15761f1c3e489ff14123ca415f88a7111e083c44a82cf832a032c6b342bf808e073c0eb81e7057e15b44c542bf8616032c6cb8cbd0706199207fc8a503ae391a016c021008e1c1c384870b0e1e27fc36c8a09146a1e1455d89a712b22494452830b0196365c3af877101fe0ff46c38dc9005a114c66e81f681ff061472381d707b503f601080fd02b603fc44d8ad5113903fe01080fd02b6051407f897f103e251c488897d15761f4c3e489f11412098c119c30b019632d207fc0210b962b54320863f0d961bac4c4898b122a10e42808abb0ade1f4c3e487d105fe27c45048411196a098a07ec2650e161c3c51a87851576269c4be85cb15aa19044c484391b05010e4d38a971311008607e804700422e6c0108047008626ac335822f119208c415f88e681fb08cc07f80ab029a008402389a9008626ac4b0883b045e23247588231047208ec56d85d511ce1f4c6f386730d6e035c4ee80d501fa040434980790622004c63a8f0d05c903fe0108047008626ac07f866b110e26a4283822f11923ac411885d511ce1f4c71286db04222f840c289630a5e22a44d281d7035103fe0238021008626ac33582cf07c6118c30b8021008e26a41f6825b008626ac3358961107608bc1bf88c91d6208c411c823b0baa239c3e98de7179e19cc35b80d7057e221c21b80ab044a03fc17f80d500e6004c68543e397323a2430b42cf8042011c4d48043135619ac11788c91d6208c42ea88e70fa6379c2df86b701ae0fb40808887057f34544974101829a02ac08042b5843222a213ec4dd0bae2a3471a4233808e0084464823111ce010c4d5866b045e0dfc13e8de71ed603a472582330c2509f60238021119208c44738043135619ac11786151c96184c20b823397c2258a0ffc079143105be05583ff16b1030e46d82311179008636180c302de07fc15f822f04b609f41b382330a8e16e42ea87c913de306c3e887851ece31943e986db0ce60ad4231825910d2011c335822f042206141ce8867047202f4069802118522cd443e427d8a8e16e42ea87c913de09f415fc1fd116109f6023866b04fa21ec112889c84fb192c30a86131c960fb420b8bc7015621a45f089168467011c335822f06fe08cc231827d0d1a0afc542427d9106268410d86491ed6238a119c0470cd608bc639861507c60afc1008a85082e282c3404201982626220ffc04702de1b0c33580c306ce0e7412d853b0b720ad42ea87c70fa21f3c3ab87850e7a341c3228c6509c615947b3827d0b920b3c10081ff046608c46258a1b118226d424b84e909de1a1a167c27d0b9205bc36180c3008e19ac29d84e30b7217543e8878504b61914632839d0f8e1d5c68387cf0e7a1f4c33982b5059e160445588df09d208e405e8d7d0ce2033c0698677015a00da167c16f04b614ec06185b90baa1f443c286c3045e19142718f6718ca1f4c36d8673056a03c412c8ec50f4e011c335822f0422061411c80bd01a600843b48b350ed909f60b786c30186011c117866b0a76138c3228791073a29040b784cb1156030c0b785b90baa1f3c39e87d10f0a1f1c3ab80470d861e441ce866b04b60964117827d0f5a160423b8465059d138e2dc85d50f9227bc0238791045e1bd411884e312111bd60238791073a19ac11784e314d519160238791045e191433fc8db04322272322c0470f221d3229dc16f0a76238c10c88a48a7708bc52c44f58c8a185223bc57708e614e45fa432786ca306a061c32702de030c15fc21b0462219a061c327008e08bc021816f0d8613d4335825b0a8e030c46c88db10d2234c40088ab0b02172c05582390476176433f87c90fa21f3c47089ef0f0a1cf461b8a3909d21bf2061c22f02de1b0c023804309ea0c9c2a3825b1bce035c061881f128e25d445d8bc510f208e411d85d501560ffc3e987c90fa219cc35b89ef0f0a035407f8c37100628e2061c22f02de)) (q (ReplayFast.packedGroup 6 0x841b285a1077602cc371412f8f06099207cc5cb15ae116407c812f1d66073412a40f98b962b5c22c8ca113d23acc244857d01f10c6e4fd85d486330de422e8c2e81f30c641b1402d804203e40168c211e5500b607c831b005a008420884770996056c132870b146a176455d84d9117d132e010802d082211dc45e8abb0fa627c46ef826288ef19240108c730996230a208c0470cd6008430a8613083e104423b84d90bb21f4c4f8826304ca075c0ad889c88ef011c3358e4b0c26008423284770997056c24cc265092f27e455d4477929e230a232ce990a5a261a208c41f07ee22fc4c185bb02b63c3444f43f7980614b44c8431b804203e4016898902b6099438787850e122a2438380470cd622444d088c513260c6c49f83db0c2e22941f1c99306fe26840108df713360f8c29984f9103a0a641c184f717f625f21f1c319063e0b5c69082d087b73ab445280211bee266c40e8299054625f41c1c5c70d090c6e0ad80470cd62d441f68b8f16950686097825481f3011c016864b1c86220c023802d0c96390c43987f510da19ac300886701f2185443c84170b9611640d08eb285d313741428e35156e0e42172c499097213c434442db8c9a2faa167c64d06b2116474e420f8eea1142018c03300621caa0e5c071006d064e0eb851d04c61c1c38489ff141236b45ba4189962e227a07eca0f0c0d00b601680fd106e257449489a7118e03e605e802115761b5c3e387d30f9227fc4f889ef16ea07cc132826303c606dc0a2815702b603e42a141138a46264a07ec02d073a008402380fd0b7217543e387d30f921d5c4f88a091a0e099413180cb028a055c0ad8113115e22d41198888826b32141e3848682270e743ab8d0713fe02f434287ad03e60cb422881b70fb903f60168367004225644928833118a03f42f181e116ea1b1437289ff0de22824383820301961824132826318b206d4279840702ae295207ec189131220cc49289590042011c471811301fa1eb4723864d1cae04d42cd8b750dca27fc504870704ca098c0a282ce826b181c0c480210fca04d44f88c78831300840ad8a0d04ca166c5c040fd910620cc4928959106a008408987ad087203f4128895f129622940c4859b16ea1b944ff8a090e0e0994131814504650626038843908c620cc4928959026a181c304851d07da281c4d04135817a008402387d90fca27fc4f88b7503e6099413181e3028a06dc2a186671af61dec5a0845081fb17ec10982111c4a039407e4113906624944ac80210ec21d644f88a0904ca098c0a28233114903f641a86410c86172428081cb12161184354806e805b00b408980fd005a00842f18a0d026a062445e864d0aa106262f1802103c2064a09ac021005a178c50680fd008e23140c48e4681fb00b407e8113906e257449489a7118e07842dd802115761f1c3e987c913fe1bbc4f889ef03ee07d4121826504c602d406481b702ae150c33386ad193208140708f6d07a60e2a07ec02d0042178c5068113117a262448a894903c216ec07e8aba822700b42f18021022617e42fb820f0c7218ec17288c510ce307c09a86070a0e0b6c2a841358fbe04d451a8da685cb07842f18021032607842f18883121604d430385071cae0b6e1ab8588826b10a43f2813513e20c6c7378264841f044c2fb85f9005a178c10788bb118a1ffc4338c1f08b21aec2a8420f805a07842f1802103260fdc0c4cac7114904d63ec87e50dde27c41028b3d04c9044e01685e303fa008409a81891176231445787fd116a1ffc43385cb08b218f40e682551296044c09c81df0fa61f244f88a0904c6182416783ed118632847488557057e0a9c4f98c1e83bf17642ea85b711823a446c48bfe831307842f180210312064e2dd8abb0f8e1f4c3e489ff0dde27c4504824303ee07d4102820304c6032c30380b5036e05c4275819f032506260fe897d0b96116431e81cd04aa044c09c8883106a252c419892512b2078401081df02ae06240f085e304c62c9c383870913fe1bbc504820301961824275840714aa32dc0dec1bd03e506262e584590c7a220c419892512b2178c01081890c120b3c1f689a119423a442ab82bf054e27cc4854189906624944ac85e30fb21f7c377874f040a080c0da86870d5a3db40c488a483bf178c01082650e0e1c2438586ef14121a9c06586070c120c3c6758cb7014a033a09ac5e300422b544a3891112fa22ec5e28abb03c203f63e387c913fe1bbc50481f70196181c304830f196d00b6010802d0bb617ec2708dff141a238c46c88cd1002234c455886905fe236c55d84590fa61f244f88a0904ca098c065813f028a359c470864d057d00b6016802111ca238c46c88cd1002234c4558abb041e1f4c3e488db13e228241328263027e051416788e10c9a366c07e8ad5039a04d44f48bb281fb172c22c863d10d2155c15f88cf1d3e246a016c02d0042077c07e89a7118e2aec3e989f104ca098c0ad898b1a223a3a07ec2db05ca008407e88c485cb008436586eb041e262448a8abb0fa61f244f88a0904ca098c0a28382841f0084023820e85b7193401082db118a230c44482b983ae1474131870905721c2a16dc64d00420b6c55d87d30f9227c4504826504c6032c0a2815705c90b6e2318021008e20d44ac89251066391c4af8071114a075c28e82630e0e) (ReplayFast.packedGroup 6 0x3860ad802104d2011c5a18afd1e0a0fec1f780d508a602b43b987710cb61ab43af817101c217ac10541cb8bae28145ba40318e3e16ec3e389ff03ee02d40fa8b750f9227bc3e98673140635ec32d818101aa00c42698017053a29c425b410195761f3c39e85790f922a244f787c713fe16ec13e8db718de04020d2c1a30945040655e828d069607d467e8742809f013c009819506fe01cc0738d15042a09444af80c5086a0662062c10f010a042a027c013009e16a42e5810100e70d7c3ce404f813a004c1bf804f0c9a065406283ed0852106423e847f0ade0a5c17c82d701ce345449e82150c6a176428184c30f9216c44f7836506f60e241008f17044e01ca062c01306fe06540d280c5039501ce04e85b9118e26544ce828d00e5072e0ca8d15042238941be85b10a060bb42b741a5834a0316128894b018a042a027c0130396077c20c84290ade0fb404e804f032a0804128894b12be16e45e485d504fe1f1c3ab82f901ce042410a80870a0218f40fd843905ae1eb41748f1683bf1064214856f08b218f427f85b106f6065413d41cb8026077c04e801306fe013c0ca82511296257c5e285d50f8e1d5c0e583c706b6122421c82010f5a0c5e44482e9844e231a100cedb12fd072e4af82511296072c31b41df95aa094422c81951296257c24481cb810e04420cac00d06be20e2097cc050a5a228a04ec0130a8e2294023809d00261e444c4866b112226840ad88c5025e008410c81d711c609a438387091512264c1f183db0b7d04be0098547013a24fc023866b00421e4444888a5131226840eb815b04d21c3439e811391d6264a080c0e71a2a028407cc253018d03661bc845d076902764d38ed30025010e26e85d70f9227bc54482e88027011c00980d91356027401088c91d622aec02182010fa626340a689f1110e098c7218c7503ae22a206cc013008e02744968961107600844648eb1157608043e987c9028a27c45048263046622a204ec047002626a2039c0bd107224a44ae88370042133c2eb87c70fa627fc3ab867316ea07cc3908d7d03c205f433c88e50a86257c0e580d28087056c100402d8e0e1c244ff8a0903ee166c5b740198156371a009c02d029a0084009801901f2080413285bb0096231c32588bc8033004c01680ab029a008402388c504ca1c24385870f0d6627bc353878500862684080864b1312277406a8a3907fe349c04e8693024a041c5a8839107b2114c00c8a5280871924326804280db0d742c64013805a0534010806d00260994100804b0b7622f2025c70b146a1c244f786ae802700b4036811313120ffc055814d0042011c0ca839d0096268404c82650e121c2c38786b30d4e1e14349810713ba03545a8846f19ba004c1ec8a5308a5012e016806d02260654023866b01e20dfc30a804b0ab61fa418b843680972314016806d13120ffc492895901560534010899b0b8a012c13087070e121c2c4ff86b313de1a9c08380d5002601cc39585a11835012e016806d022606542e5899b025e33440ef890b06f2011c335863d0abe14e432088c50b8a26241ff892512b220cc055814d0042012c471825502720eec1da8299054e0b2c2c68507114a264c0e781d509220d8c37286e90d661ce406c817b09790d8e0f085c5015607d4395817b051a036469e86b4809700b40368113032a172c09781df008e19ac31e864101e220d40b5895f06c615f4025808a86c700b40368113008e19ac30941df805a01b408980470cd6392a097c02d00da10e44c483ff029a29140a6802104c9044e4c480ab0042269c02187091e8903e60a680210402163c097406d805a05340368101022603e40cac0470cd602ac462897d017a277435289ef1bca2f1a089c047005a01b4080866b029a0084089826504021c2c2dd8a3503bd044e016806d0202172c22c8eb3008e19ac53487028203053401081010402163c2dd812f118d04060a68021118a256449289a70816099409787070e12166c2c785df0bc2178c4ff86b3141207dc0808195017202d467480e280db00b40a6811300da03e65e2820080db044c01680470b961164208866b15ae3acc0e6847700da095409c83630ac203e42138417190d03e607c8aac86c7011c3358477118616ec56b84590b963acc0e680ab08c20d8c27b861107da0e2c4f787c91366175a036cad708b2172c759839d04a6132c5348e4b00d9132e27b861288ef2b5c22c85cb1d6607346688e9108ee132c0d08255059e04e415383bb06f215ba265c4770b9611646688ad7073a094c534806c88ef14bc3b24411822600b40a684770822230a23bc02d029a00842658477118e347c09744cb805a05342fd8e91099623042db8200899700b423bc14d082316ec10040318b762cec3e387d313fe19cc018436386ca0d8c3f683b48403008418d411388c608044d3802d029a008408988e30bc604ba159c55b1c7900c601880d482272314016811312fa0d9c05e8a1e822717ec20589a1124a256441a883301560534010839d15aa366c748895f0a72266c03885c50822287c1c580b90e961d544ff8a0313e219cc35b826101aa041c08989cb002605f43958e59056633f438e4113881602ac1c5874b13fe1714038892512b2044c5bc859b007e1caa208c99b0b8a11642e5802106ca16841b186e3054e02cc2a68a7886c7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144b789a10c9200b670f8e928047004c45288c51106269c4c9809b0a4608940a6892512b220cc00281d704d633dc3848405081a0fe436c8a09131236e472480230e7600b411c823b0cce00f40d8409b934e264c45285230026220c11288c5134202d4202860d0fca1f8c4f887851e8a08bc11888e30bf6026c4cd85c90ab6191c064c4391ac1026e4628013114a269c4c980b51106148c20282250c1a1f944f88f450462238c0a68cf7039e075441989591a3a19c43a0822f0fc61e1433980050956032404d80bd1a4e034c05481fe813717ec4d0897d1c22172c2d881010226026c2ab849e822710e4319847106760d342c382ff09f214d2080c5cb1342190431f843908ba155c2388f57121503262918405044a39c430640b593422314002896f106a186c4c48e47016a266c2ad89df01920404152835907862bbc098806f054217dc6cc41018ab61312064c55b0b9211643f48cd10566242a05ac8830c36391c4c489a1000a25bc25580b5127e0f0c06482a914c903262e5845905b6334415040b5892212ac00289890a460aac26882a7003a032408082311c3a02d2080c29b0b8a1a143c58e0e81c316a41cc40c992de25f470883bd1b2502d62e280051312008c30d8e47029a24944ac8833045e08e411d828705361d740f5817b016a00cc06986a30eae351c75b83a8816b1a2c33187750cb6028c1b785a3183a178422840af92e2148c4b4406b973a3464475403185620d32010c303081d004e01085ef0c0203c400288a50dce02d4018821911c602bc3cc806b002605b2018c0b51312056c002896f01e2180437388c50bde185432486171342141c5ce81d70e121c3436c873d0062238c5c1897d159e0efc089893e816b001407886010dce17bc3258614813b365465986dc813309443df40218042229446289a7044e00144b7815b08c6026447182310bc609943848a091542264a04cc22701e217ec3cc818301ce297c4c9822f1d4a148c13283ed1abd013e28e860d0c0e08d418881b0804323144c489a7114a008447181e1046200140118ac7134201340fb8b750b8a25f45ee899a809b178c11386e513fe1bc4504870714210086002898912de1094010813f015d011e1de8cfa804300844718a49000a25bc46289890462078421282650e0e27fc5ba897d1c22271a018c7990352039c541402392de02cc05e897d1c220ef453d4021800a25bc30d8989084a20d4026879912be004e07380c4800b0014009804700420ad44734021800a004c0238b9b000a011c0118eb1006226ac56580211152013c4c6815b0baa1f4c4f8826903ae269469783cb125d013e00280471152232401889ab00460084231842b1c8631d455d81d70fa627c4134813f0097042c073892e8063011c0028b7b0025008e02389a9000b004c00288b1000a011c02780130f22008c0ad867e8047011c0278791000a027401180210026012c0238889113a1fe44478895111616ec55d81e10f8e1f4c3e489ff13e2090c0fa826918f206dc01886871af6227c54484d9188a0e142f68cd8809708640eb858104d227e46d14023808e013c009879101e20014335809d004206440fd85bb0046175437587c70fa61f444ff86ef13e219cc3c2826900962384490821903c2090c5ba81f703ea02d40db80e11395012e32489c90c26107c296812f04322a1a002c047009e19ac04e80130042077c002814d028a055c0ad825f1842219c325887d16121f1c4ff85bb0fea21b43d986131102141c26c8101019236cc0fb400583be07f404e81db030e00840098201008e1fe444e8865112a22241ff804b01562aec04c82690f8e1f4c3e487d103a619cc4f7878513ba349c05c8004840308940eb820a830f076c0ef804f013a004c0108187044a0804105ca131611061e44e886511120ffc0558abb0fa61f240c387d0840308940d18b09110221ec3e487d10c922724544878507da21f423a89e706762f3443f41db809e077c023866b013a004c010864b14b618543098e4b147e0fb420b85bb0402136453b8e8503ae074c0ed87d30f9219cc4f78a8910ca249c05589dd09ca0e3c1c580b906d2329a100c12f044a1ecc44041df808e013c04e80130042077c0a2815702b6097c335879103f622f455d87c713fe16ec09f889d040203240fb898309b214646d94201913a3b840fd8abb0f922a244f787c713fe16ec10583ed08662f1c1c58e9912ea0d942d085cb03ea0804766817d1309082e4118915171e260c080c4d9020108064118949122a0fb4219838b1d320d941b484e51d9a29544c2851f1bd107ee6398eea83bf077c023804f0f2203c40fe8601013a00842b281fb04d21c2c51a8abb136217620fdc0130042075c0e981db113a1fe44478895045a222437b86f90b762aec34587c70fa602e44ff867303ee2d240f281e3199d077e02780470cd60274010819115761f4c4f88269013a2aec3e48a89009e011c335801303be228c00889910346039c68a89e7042a09444cc8bb10332172438941df93921924348841f0c26141c2968c030ade003c4f385c90eed064646189c90c92388a027c0130ed6004c0278191002608a456e404f8026013c524418f99b20a42018cabb0fa21e147b385bb03c21f1c4ff81f5036e090c02e86cd0cc61a1c5ba87c913de1f4c3398c37071a29540c784f10061) (ReplayFast.packedGroup 6 0x14545ed41df802616ec2ea87d313e2082c11881df0402056c46d420b844e251415c89868403004c11783e503bf089c2dd85d50f9228243e986731e1a31dc56d892112aa39944c341878046061a0edc3730b9617ec2d889830a4618341f68ac0830f01341b985cb030e22740c48a49037f08a42fd88650b6201cc0738ec5042a094401d4189912a223c3fc80130b7617543e887850f9228243e989f1128a365411782310dba222c78285fb121d061e00985bb0baa1f245048227031204fc0ad8c210217061c46d87a11306039c2918df10215062600985bb0baa1f4c4f882270ce631dc132822f0462062404d41bd930a24744a881308313172c2fd81458c7e155c2ad83731c11026e46d88cd11a604c2011c09b118e229c41c804d0046051452482250bf62214212807301ce042c062c0c512b50516009897f017a16ec41b895d0baa1f1c3e989ff0eae27c40a2813f029a221421287b504c60e0c5ba81f31376073c0f184391016121c36483c30f7a06020a2c97f0b7617543e9867313e21f1c3ab89ff017a20dc494895d1e1a09ac06980cf04ca268c0ea81cf002a08bc11d86630d0e07fc67e82ab03f20a94583899d053605ec1d3836f0cb504d60de832d065e0ea207fc27104e60e9a04dc013009a008c5e284630c36077c07f80471112228c44d80bd101217543e389ff040217543e989f11d7a1f1c3ab88950ff2099411d868b0eea06440c44047978a118c30d81bf029a026c46188670a3a0ae42ea822f0f92011c5048d1f0c0d026e0ab8145029a04fc231861b030e04d42ea87c70fa61f243ab89f1141204b40ed809a837f2f140df8f0d118506fe2ea87c70fa61f243ab89f1141204b4135826503ae075411d882f124225540df897a826b236447088cd1002234c0eb813483bf29240ca8227045217ec432842500e621bc0ef40ff8aca004c5e280ff0ff22254444889b017a17543e387d313fe27c43398183040304fc0a68865084a077c44581fb83c208c45ba41df975e1da20c1c0d315b6099403c82390476272a07fc013178a03fc2f18183030f178c0f082310ce9060e2ea87c91412061a07fc013178a03fc09f814d028a055c0c188ab10ce10945d787a683071f6c231861b030617543e387d30eae27c409681db11b2233440088d3037d076e2ea87c70eae27fc21284630c36011c117810b1e52039c13687670ef206fe05e81bd8d16199c3ba81910c12181c5bb819386da0f341d241918b32178422883a483072c243e387d30eae27c404d812d8472073c6ab409b8fea365c09682dd0a4e384c04d40ff80262f143ed861b030603fc3fe88b51176175454e87c70fa607540e7875713e2099458e8123024e0e942cc81879c56181a0c1c22f063503fe0098bc50fb600140c188d9119a200446980bd15b617540ea81cf0f8e1f4c4ff875713e219cc13280cf01a608ec07f80150cc61a1c0788a1919fa1a5c36481f9016200241b78d6d0301060e5e280471eaa0c6c07fc2390476365c5e284630c3603fc29185270baa1f1c3ab812d1aea3292096c879199602f42f0836d06660e9207fcbc50c0e18342cd85990bc217543e387c90eae1f4c5e286730dda32b404d840d031a02f41d380cf01a60e94138832d002a028c0df409b90f221cc05e868b041e0e92023c5fb084a08447628bb104f21db477984c50a46276c416402381fe0ef422c837314f2172c7468047149a060c0118ea10bee2b5431e89e9027207340374023877a11641b98a790136120c0968022830711642e585fb15aa18f42d8825109fe12fc23040ff88b2172c0238cd11d420b6c5ee82a6809b00144b8804d1172004c0028899121a206c4a1813112ce19344b68ddb026a03fc4b241358b76089c0c985d5047208ec0c140ff800a2b1c46b85fb0a3a089c2e58459026a03fc3234135800a243440d89430a7204d43e987c90f9e27c4504873d1d7a09ac303860d0aea05141818234826b00147428968815f31646c5404d802600144b88899044e243440d8943117216ec0988967009a376c56388d7015e051409a89650326175411c81838fa61f244f886db1412013a09ac5fb044e2b5407fc22f057102be00288b90b763c32026c00512ce22e42dd89711132089c4b680af11ae0784118804d16ea25942e5845917ba334454d8b5704ca21dc09f82bf059e1eec15385f908320c62057c00512da259c45c85bb12e2226411380ff12ca02f42ea87c70f921d5c5048d97030604fc057860d0c0e0fb42cc8c2b0269060e2dd800512ca17543e9867313e21f1c05e896d1036250c30d8adb04ca033c06981d5039e08bc11d80150cce07fc3d882ab0a9e0a94583896b0536135c6a341318b76089c0ad8adb0baa07543e987c913e2282436e894481ff0e742fd8005117216ec22c8ad51b3608bc128825314c2017c07f8877029a0c6a080cd911cf9026e1de8bfc804702240b440138046004c4528883013608940808989173a1c3439e870b0d4e1c2436c87070eae27fc0eb814d118a25642f7813112fa02f46938b83017e2e4405488e31326146447582eb0362061401e8211143208bc0de4131820226241128b9d0e1a1cf43848a89000a25bc1b989930a3223ac49f83bf0306266c266813083070efc2e5837305462352098c397022709fc2544101800a25bc2f780b58c96108c30a409b8bde)) (q (ReplayFast.packedGroup 6 0x6265248d171201060e6dc8d97113d05163bb84cf0ed904d67a388f8821717dc6a24101843a178c2e989d50f8e1f243778a090406081430484eb07a62f42061c5e30f8e1f4c3e486ef13e22824101811504c6030c30340d98bc6174c4ea87c70fa61bbc4f88203022a098c061c1b5033e272a057c5b90536135c25d409b823239a2027c013118e02bc3ce800512e20ddc4ca88a70b7617543e987c913e22a240278e8f09b214644d684a309c2123c2d8404f809e2674057879d000a25c44ca88a70caa15942ad809b149208942fd888501ce3b145478098809f26544538005009e25c2057c995114e00144b885c9118e2674027c0d913b61464747898b009e056c057404f9316056c06c87d313e2099433987c713fe229c2db8a9d039e075441b892912ba082c3da804f0d0e198c061888481f30dcc60b40d98b6e1752061c97f017a349c05180a919fa196c0bd81f8809f231c2dd898b0baa056c027899d114e265405788c706e6172c4ca86550aca026c31785571c1102be3e48a890fa627c44538225110a1ed4134809d8346279a027c3730b9616ec4538005009e19542b2855b132a026c52482250bf622142d8849d00e60bd40738ea51d95026e2dd898b0baa1f443c287c915121f4c4f8815b106e24a44ae8a9d0312073c04d83ed04160994338822f04621ed43a084e1110a191c1f9840308720cd42398511069a0aac26e8ba104fe334a04dc7d30fa227c43c2826508de08bc118843909c2191a027c373077a29347478885029a0894786404780460134009804f11120c5c02385b30b6e2f144608373013622cc04e864d077a2934461886703ae137c646409d917a02bc76a85d881370dcc1df82a3103a0ec422e8397072a0c7460f4047862e222404d864d008e230c1b983bd03ae29344a98866813708b445e404f80460134027809b01f2004c2dd889b0baa1f2450487d313e21f1c3ab80bd112a1fe430d809d0416118c32688a310123af4285868b0eea064430386090a36064c653409b809e004c011804d0c36089c09a864d008d013e02685cb06e6013c5248227037d013e02683730b96004c2dd8023009e1fe444788950136195444e856502b6175454e87d30f921f444f8867314121e144a28183045e08c436e80b311163c142fd843914f20eec1df81f081370dcc32683bd114616ec2ea87d313e2082c75e809b149a219204dc5d50f9228242858809112a223c3fc814d1aea2a740808ca6809f01340098023009e1954009804f0b7617543e987c913e2282404d89450a92099409f810a8137004c027822f0136056c610874d0185026e118822f002616ec2ea87c91412365c3e989f1041604b433981890aca013c1b985cb0c3631dc04d85fb0b62061c06c83bf03b605140f881bd14660eb410b86470a06157c0cc41f18b960eac23d82a6837b004c11885bb0baa1f4c3398c77013627c409687d10f0a1f1c50183730b960eec21c8633037a35840f88c65026107c64368ecb04d906f62e58013046231dc04d85fb06e616c424785bb03e213140de41f1897207c40bd80d3019e0054407808d0f41076e49b81af920a24c4098414589ba260c48c894d026103662e585fb06e616c406c8a33042e140c1ca8cf917620c74491856e81b3186c2b28013031216ec2ea87d313e204b410587c91412365c3398c77030e172c2fd83730b62123c3e38a03147a036414c81bd028a12da0c3c3311c5a153a0a2c0130b7617543e9867318ee1f443c287c91412076c2678c65123204c206cc5cb01b20dcc2fd85b1151e2b042b7831d19f1013e32683bd06e6116453c80b30b7617543e989f1041604b43e48a090db629340a2814d110221cc43687f503ae013a0a2c5bb0baa1f4c4f8820b025a1f2450486db0ce61f1c4ff818918ee3c3406980cf12422554276801501461a1c3338d7519fa19643328b7703f205c402081ae804701340098023030e229c463898b028a292411285fb110a01cc1bb80e71d8a297c10a825304a2031c0cc85cb0a0616c20a2c15b028a25fc05e85bb1e1a268c41b892912ba06242ea8a9d0f8e1f4c0e789ff0eae27c433980bf04ca034c0678687045e1ed400a888519fa07fc05181f905561964152817b14fe26720a2c5bb1e1a268c18d85cb045e08c42708144830f004c011804d030e222418b88bd04022f14116c5d5015f1f4c4f880af1289080610788c304022514384870b141228d42ea8e2b1c91083e0ad81d70a3a3c342c78b1e840308bc1b982010e121c2c5048a350baa163c2db860911820fb42ad8a7f19e20e52100c22f015e17542db88c10ab60ee43f48e3d183d02be6ca81cf03aa056c45a87fd115e1f243e88a090f0a08044558d1f015d080611788b50ffa186c0fe8b1d024e28543be41878026008c026861b030e03e404ec5bb0baa1f2450487d313e204d410087f9111e225444e809d128903e652482270452219403980e71d8a03e452f42018b7617543e9867313e204d43fc88951136227405e815b030504d62dd85d50fa627c410587c914121f1c3ab812d0312080409a420b84763252100c5bb0baa1f443c287d30ce61f1c3ab815b18ca31dc098827104e6077e4e08910826b24544118975017a04d20c4c1571ea9061e0118187009a0dcc2e580130b7617543e48a8903be22744518189149217ec2d8848f113e) (ReplayFast.packedGroup 6 0xbec5d982e917562bcc314862b107207d42cb85bf095e141c250882885d31694033822f0332085a167c3ed0fa619cc3e387570ffe16ec033806500be02f416780cf14c2119c1d2836507290b3e3d680bd1699093e0338a2b04222f840cc41ad89be174206ec23b1815008e12280dc800323ec19981ad0002008c4ce88fb11820b3c7b9824f130a192c32788a1133e266411e8a1d131d093e47d824f02b6216a127c0010046267416785bf035a23ec4cd88c1049e14bc4cc898f1bb22a94742424f8046267400082cf0b7e0ba474a83750b7e3dcc2fa824f162a14cc24f82950c9228dc1df85ce863b08f40f842cf8002008c4ce85f511f6108c20d842d0862261474a887f02aa0ba4167861285d30004011899d1182266c2dd88fb17c214b44c7822f1332376453b42cf80462674211898511f610c443f8155133606b446085bb1142175478687d3133227c43248265047a267a0d6c023133a23ec17481ad08620b3a0d6c2e90002008c4ce882d0b7e06b4175cdf50d5506b600082eb10fe06b4722430585de03a472242eb85d623ea174c33311f50b3e175887e857f148c1a1402391f6266c30088c10b76216c4508227004617544c782cf133d08063e48a090fa627c4114820082270ff405ac2bf0ba900064cd88fb1182237c2dd82e9133a02d42838113060a0c744b58001133e19ac1afc6490c250c76182856511f6261428388c105d226742dd823103c22474415831d06ba267c2f48cdf10b6175421e844502b61f1c3e889ff0fce1e140fa8627038a139c399892b061e11d21aec64915590c7647d898511820ba44ce85bb046210c47ac887e860b263c4cc85191141044e46f811313320c744c74113816a141c47d88c111be0ba44ce864f10b600144b589e3060a0d5c2c640b591f6237c0898985016a0cce4b5800510b50c7647d88c11d0a1f4c4f8831c84672c4c4fc89ac816b263c47d88c105d226742dd823103c2385c4bc885b16ea27fc3e38bdf162202d449d411391f6230446f85bb04623d6447d84631182237c174899d0b7608c40f0887f022625ac00085d50cd6267c3e387d30f921f444ff89f114121e140fb833307da107c2198cdd1d2a228410c89ad10a226641198e1e866723ec46088df05d226744e48999063b26b4450411391f62304174887f133a10c4089899f1392216c4cc88fb02b622844d98c9a822723ec46082e9133a10c44c7885b19ca2c444bc87c9159e0dcc54483bf07323bd408943178bc20fc430243118bd2295a0d5c03903550c1e05c87d30ce61f1c3ab89ff019e0c3408d89ba828302e40a080ce860b17cc2f88e948607148c4ea4179844e148c6b74027800a009a04cc17901323d12175c225114108ce4a8891d1056075c11989990c922672174c95110562aec08ac5e3043a1f4c11881e10b7627c437686f310a209940fa8203022a06dc03e8d9d0f250b6e2ea89f912890b3e3e48a0915462282010c5d30f9e1cf43e48a090a3a142c4ea860d0af21784234802085832a245048b2c857f274430642b9895234145f742b38b92042a062c0e701890ac66ad84a28543137447f42979b2e0c2c065873485230c8414b4031880a00c2016cc35005a17c447842019d7a39fc13e823b040109f62858d751cfe29546b382c0816b19ac05a827c850f227c0ed88a084fb0f0c2118b8d072909ce0eb85d9165615e2127cd43072a16a42b74013802626a20dac3990d560a520cdc2450e6d06262f48cc48243072428240e3881618143f180ab0cde0e42066c4391b1d025e435852d1ee901561fe85c10bba11041b3819b017a1d6c3d6824b049205643b087590d0e1bb44f78b85015a015203ac1890369011613f8e4e80631474115860c8007053c20580ab11de23a412787590d4a1dfc23a8a1504e61d543a786b70fbe1a4c0838cd71b86032c3068609024201d4183858f0b32177c39d875f0d061ac43a1877101c6114c0018097008a03341d3851d006109ce055840b049e306c2c987c90baa23fa136c7190e89093e4f78a091801091e1ae858a846b17f42d8422d8bba03ac2da87c70fa61f243f389f114122eac313826315fe15a45e9420988820ea20e0c0eb0b6a17742ea81c110b1081620d8ec8840335d413182650286359a0ffc155044a09aa0f8c0eb192e3d2a0edc4cf155107063e48a091c02181a0dfc51913b506f626e88ec8373091c10181c10c4d067617782fb0a65025617782fb0a69024e06780d3002a02c404a8093143503fe3e8878502b611bc0938c650fa619cc63b868b0e021dd433186970cf611d43e48a090f8e1d5c0bc800508a616e407f821d049e02f406780d3002a02c41b789c1056200da07fc68b0e02183430483050bbe178c52a824f017a03fa0bcc229013236540dc8405176e056c0bc81d5037a175458985950b1e16ec4e18dc50fb21f9419781270dde19cc35b8c770d162c743ba845307b208240ce8102837b08a404c8d9502f207540dc8405176e18043e487d114121e146ba860d1b2e35842938127008e33020bcc229013236540dc840502b61fe4447889502f21f243e88a090f0a35d430686091ac211d418285df024e39e20bcc1790ba90266384870b141228d44e185d4809f17ec68a80e70131008e023804f004506d647c8901111a232c29189e0833f148c59041938bde185a0c8cf2713a9))) (q (q (ReplayFast.packedGroup 6 0xb462da80ea820b12ac08242b3895629ca000c2b3000104d625581348217042c000428789560a1a167c52b00010aa65878000854f0b4c00042a39d9a0002127c4c30001093632e8000841328bc00041eb899200020f2cbfb000106de67a8000832b2a3c00041598fae00020a2cbcd000103fe553800081f70a8c00040f98aba0002070c561000102fe2aa800081631724000409b8b9a000203cc4c50001019e263800080cb1304000405f895626ca028c55b0001012624e8000805712ac154402989560a9a00fc4ab0b9d00363f9801f00be019c03282cf14c2201c3ff85bb0baa00a441087c713fe07ec5d9800d0f92282441c87fb032a011c41e8aa3105100360338065001a108c2fa8f730c96095c127867d1ced00a6403801f00be019c03282cf14c20ef41b98e8d0b9620f400680f9005600a41d9805108721ffc66f82570bba17a441c8de71765007e006876306c601e4024806500be05b400f882101620efc40983730ffe16ec3b185d50fa21e143e989f1001a1e840158029017e026c1dd8439066e34e441889c9107235843fb811107ba2e8205fc00d0f0e0dcc3b187ff005600a41f6846f08720eec2e5883d0ff608f44a280731e9610c43fb409b801a16942e680010ed220a44ed85070a46185c41c40498ec600343d08049083a106c3fb88390132201a024c01f104201e43ff85bb0baa1f4c4f8800d0f42019402f878702da026c13282ef00ce019402f800d0ed201cc7a5821900921fdc0868bb281370bbc3ff802b001a08f4118892f1bfe172c18c4079801a1e8407f8762803f00343ff85bb0f421d8c2ea87d30ce602f400f80ff01a5007e00687a10ffe16ec3b185d50f8e1d5c05e80b1073a0f241e2809b074a10ec22189c113fe1f9c3e981b7125e0dfc15589f1003e2dd40f9859f03c6079403c8093028a0bf43828afd100d024e14f8723030101e615587ff005607140be882d053e172438e871f098a1c5c03c401f801a1e843ff85bb0ec617543e38757017a02c41ce83c9078a026c1d2843b087227044ff87e70f92282405f81b7125e0dfc155822f003e20b414f85c90e3a1c7c32387170a7201e62ad883105561ffc2dd85d50f9e1cf43e48a890056203440b84c71052123c26c850905fa12842b88301051d007e00687a10ffe16ec3b185d50f8e1d5c05e80b1073a0f241e2809b074a110c21c89c113fe1f9c3e48a09017e1f4c33981b7125e0dfc3e7873d0fa21e145448a03101a205c00f81451052124417e80e103f2285c2cd81e303ca078467e81c70e0a197c126854300f201ec34c8adb019e11d407d809281c3124411782ab0ffe205c0e181eb096a286450d815900f201ec23a857707da20c4070827f0942141c301835d1071038601582d101c219042bf8646828b12ac006814481371ffc2dd800d0f4217543e389ff0eae1f9c3e98673036e24bc15580bd0f9e1cf43e887850b422dd40fc809b08860e7c1048159019e034c00a807900f611d4174800102f605141f6859d06ca1f2454487c7102e007c6a3839904fe20a457d84a1061e3402174c5370a72156c414883109b215da104c1c30ffe16ec2ea87d30ce6205c00f86710cee03fc06780d3002a00da04dc7ff0b7617543e389ff0b422dd405e81f903860db41b7859d001a1e843ab87e70f921f4c33981b7125e0aac3e8878515120ea410484b102f60a4c04d870505fa034400d82e885fb1ffc2dd85d50f922a2400b82e9894a20a204dc80d003e0c3404d80151ec50a4e0ac8f7084130aac3ff85bb0baa1f24544880d102e20b414f871f0a6e156c418882909b2142425141b78ffe02f42208209074a16842cc81f919e612d429c8537105902fe3ff80bd0b5616942ed81b7017e20f46798441041214e41d284c30b42000425a81f8817f16b400685ef0bf617e441c8a5d05fa2e7c1498c0d0fed02c600687a10ffe16ec3b185d50f8e1f243ab8a09016202fc2ed8375125e19ac2fd883905d229721bac02b0b5a00a42d283b7104206dc3ff806700ca017c2208ce50f5a2ecc53085ff0f820bf20dbc7ff001a17dc2fe883d19ca297205fc0bf104200343d087630ffe16ec2ea87d10f0a02c40158029076610e423780ff82b6201a05fc0b10ffe16ec3b185d50fa21e143e9867313e21f1c3ab89ff001a1e84033806500be203440b801f017a0b3c530880702b602fc51880cf01a611bc23a8015087601ec07f81f30e4209a40db868681ff1ffc033806500be08bc1188239176603fc41c8d43049e0e12126c80d102e007c58d824d02b21bfc06780d3002a196a199c15908e90ba630482210ed10b3e199876281631ffc2dd87630baa1f4c33989f10f8e1d5c4ff800d0f420ba441082cf06f20dd400687a110421ffc05e880d003e2dd467f81e303ca119c06980150cbe1a6419980b101f60994403437987da1ffc00688190f460ff43d68839088219aa1bac00d0ec60fb41ba831506c50dd611783ed00be0dd41bc837d070a044478c8616870b019400680ef81de379a1bec00d0f421ffc2dd85d50f9228243e989f1101a205c00f883908020fc43c38239193a1da21bcc7ff001a2974118880686eb019402f816c85d30fb400682e906c71e8c199c005100d0ba60158029076610e43e48a890f8e1f9c4ff87ff00ce019402f8a3d1a9a17342e5827f000220f419b8af90622) (ReplayFast.packedGroup 6 0x10462dc8bde88031f1c5ef43e3929a2564172895d12aa14541f283e3128e0cc419585711c061eda1f2c94d09b225621f1c95505c60b8416c805b00b2014c4ac83e30b66026c269840087c725544ac83bd05c60b8416c805b00b2014c51083e307ca16dc200cca505ca2574198832d065610da1f2c95512b20f8c1de837301f624c41cb827f08c90ba607d82e887c7134c26f80fb12610226243808909050b964ac88ef07ca10441f1895518ae0b9421184af08e225842e5845919a10b961f288ef082210d422c896108e20f94208843508aa0f8c62b895508020b941b98d4d04fe12c449884d708c912c616f84670a5a1842232c32d065611942ec44358802104456683e507c6255462b840109060d6449882e50b6e0b8c17082d900b601640298434880323bc1f28411077a1002257c3e5084e12ba1f1c2e50b6e23bc17182e105b2016c02c805306620cb419584d3112a075c1f18d3689570dcc21183bd07290f96477895909561f443c283e5109d12ae17282e305c20b6402d805900a6299c652441192b2251c17285c3095610443e385d109570b9417182e105b2016c02c8053099e329221ac943086a3292208c5c3065e0cb4208446186b216321f1c49119490ede22c818c85cb256425e83e312c217bc1db893109560b9472586130c2a141c20d84690a5a11844aa42e587c625842f783b71262192423b895509be11842e885070fa20b9430b44ab876e24c417182e105b2016c02c805312863294196832b09ba0a1415e872d0ba10f8e4ac83b712620f8c2da8bdf0f8e1f9c7a888b5047a23ba1f1c2e305c20b6402d805900a632921dbc3b711de25642d980b112c222d413a83e2876f256447784ab0982250c25883b7128e213c2da832f065a1b4c58884230f8e31041ca43b791de256425584c1128612c430d80fb06e60edc510813b1a860e5419b8422898323bc1bf8026895723bc2558400897f001442744ab92c2213c25f8477095512fe477895907ca1e0451a85d5097b16ec45a44b1877e0f0c42789470b721b4a257c41708d112ae233841d88461852172c78507da32c2004c00905c9036610e80d8875b14541d643038bba0c0a0dcc5e90371083e113820e860b1074182411d8b82047216fc3c305bd127e2e18e82893b170c59c41898b820622188c5c10621119e1e18466891b108c745446388c619420b6c46302d90f2623183c88917118c329436188c60d820b5c46302d50cde231833688bf118c22f400d89160032242c48500191226244800c890f121c006448389060032240c48d001905960b2800c88ab115400644198832003220bc4170019105620a800c877b0ef4006447f890200321e0c3c100190d6e1ad800c86b30d64006447988f2003222dc45b0019115e22b800c88b31164006435786ae0032210c421001910a6214800c884f109c006435186a2003223ec64d00191096212800c82cf059c006442b88560032211c423001911ee327800c88ef192c00643c387860032238c027128511a6007876688cf16b42f885f305bd1006200884e88cb1cb415e446189be2ac4655445192c21f9c20444378a2a12443ca443586620cb4195849109a20a1439344118eae280c1d1859d07b51006002894287cb056c63243e3847a3d421edc32d066212da1eccddb12d90f4e23a846f010234fa167c245059d0f2e311846e878b087442843b98c02011a006c85711ee003430083b9008e26321dcc3b913050eee29189da8773003444e88f713120ec66f18a250fbd0d2e1d8864300520142136c301051e09b41a543b58b1e165c4ec43b38a7201921d6c4d90322174a1d5c2fd072905d62068174873f274c3064339838e153a00cc40b06720062006c00d13110e463098e4b0a6503de3e489ef0fa627c413480f704c50de6028863c801b22741bc898309b223dc42b839113060de447b8857000a259c4c58431117a3a143e989f1135a236c2df87a1001a039c722439190f630841bec22516d9074e0e9823904d10de642b88bd06f225d447b800512ce262c1be80bd0b7608f458887c713fe1a141c7ca7503e60a6429c838d896a01e21c2c3bf01fd0de642b837910f623dc610800512ce22f44c5889d044a0e141bec66b06f90e1611e8f4c86fb261c4c5898d18ea27243098e4b083611921bcc8f710ae00144b38373117a261c4c58431171627241cc8937131a09fc1ee898309ba176411e81110fa61f2409f89f115120994134889d06eb068c25440238b7617a461687070e16008c51a84cf1c290b7e4ab82de86df17c402480bf0a090d8e164827f1b0a019a18cc50713b50bae216841b190d003600682ea818b0034062419b801a066a186c00d0f710bf60068df484ef003413b427b801a09ea17cc00d0f890bde006895e85df00344ad406f801a01ba05ac40501690bb62228c4f08dd0ba61df83b081df2afc034c79900d20ba4588406980d224bc023879c80d324bc00680050f4617bc17682f705f23bcc21882ef12363cdc4e2806904a203ba177c00d0bde0bbc3bc85cb18cd0bbe00682f9000a1e8c4ab82f316261f4c3d389f11cf50ba617482ef05fa00340028ef30f450bf600680050f460be417982250ed10bbe00682e9000a1e8c3e989f105f23bcc4ab8945047a1e9a174c00d0f3a00143d18ef307da01cc5db42d395362d5a006c00d1069)) (q (ReplayFast.packedGroup 6 0x2ef453e84b7169e18b415e8125038a2bec2b3818685af0d6416b44d793de2a24677449d876e3bf2204ca9b10a10f86211861084db1cf44fa84a904da15e20cbc4d7093a0a6c0cb43c58ba61f4c4f880211aad0de60b3806e864b0fb4244431988ae0de2030c89900c218044798087021b25cc06cc04d10a5021e4b783b112d10186429897100c2159408688f302b625bc44c806112e20364084808712e62c443e989f104ca088e11e88b8810f17bc4e483790c260f7c043410991e6088c30d885312de25a426785b700c22264026866b01b204242eb815b0fa61f444f8878504ca08bc18c833b08ea11cc1f684390c2215f4321431992de01844b483190b190426111861b10a6013433580610aca042206cc219044a036446b422390a625bc03088b912e6226440d890d04462c443e989f111e604c40ad823d12e207c4132887704322f9c46b422392e623cc4b78969099e16dc03085651132174c3e48a091bc625c4086c10d09e617c4084422184422782030c96f12d222644b6822311ae22e42dd806112e623cc1ec823d144e396c50e8a7712e208940ad85f50a0901864b685fb1172136444c851911e60f6470a87d30f9e27c439e8573064a08bc17b8263044a018443b43258a72226428c863f13b602c212bc5191cc5088e111896912da23cc12b885311320c944b9804d0cd61412192c219046e287212bc9691132214c0fe84d9193d088e4b6896909b2226442988f3041b08647434203846216ec0f085e30e0e1c2438586ef141228d4101820d0c12298c70a84eb061e133c204420d844635d20e4c115157501f610e807c8357026c07d83e0833308a45a9418d97d218920acc18d0bb1014e0298e84821b25c430a89710be61864043c52f1e4902160748e250bfe021404382ef021904264b68af10c261854725852d09e10186031806104ae17ec0d580879132089c44c821500c60664031897100c22b84309896904ae25c407881590211021644c821911ae089c4b885f5010e021417740879132086446b822712e217d410a81c901e2083457085010c2625a41928061010e095c2c38109821206fc4b6420d9132086446b822712e217d46ea41ab8f46039c46b8219113105663248be6821325c4324810907b217d430b896f12da0f145f08969045e22e42dd8a7702b6214a084c96f12e219244b685f510ee183c20f84330f7605644b4889907b2042468a87a2821314640c2822f041a22e42dd8e8514ee1f4c09f86db035604221e2c4770a0906462dd81911c2903665f3887680fb07842dd85d304621f4c4f883c504ca01f406c45098b9611643204505891a1852279c417084e07ba278c4170f7513be7518d2d12c50de6058837885d339143e1810e84fb10e4100c09b06e60ba208cc28f0e320b92010c22704d6046428e87c90f9e282439e8e490ae600840e3827c82c716cc0ed80b080ef01dc0b1405380a6080208ac05302290086029802080ab014c02a429780a60a5a276c0530a110406029810089d3014c61140d980a60362061c053018509f6029827c8013014c004413180a604c2271c05316ed138602989e48997014c3f744c980a616f2263c0531ad113160298ae48987014c405416180a60582260c053196912fe02989ca866b014c19a44bd80a63be2258c05317e112be0298e6c82bf014c0af446980a637ea232c053190511560298d4a88a3014c6aa443780a61b720b1c05302c510d60298c24881f014c52a440980a614a2200c053081d0f9e0298c4487cb014c65443e380a6195a1edc0530cc10ede029875e8663014c39d432f80a6199a196c0530d0d0176029805c8657014c33842e580a61cd2171c0530cc50b860298b7c85b3014c58e41ef970e03be00780ee815f167c0f780ae81ef0d9c07b8b12859b2104002888c831b3bdc237414581f60f04166405380a6250c25f88ee80a7256425e8053109e1b4c477405b877e2b0402cc09b01f606dc1f0820680a7256425e8145031a258423e895507ca25642e98145031a258423e895512b20b8c17082d900b6016402987cf0e7a3294172895d06620cac28a84d90ae1063617289590b6a3b94204414592b225340a283e509ba133c4aa893106b2063405f858a831b0d641e1818d05ae081c1ef83e7072905160c683b7028a11641f18960828b06341db894d065e0cb44a381450786213c21a8930828b251c0c683b7129a051422a8930828b10044aa818d076e25341ac85d307c61f1c4b08a03028a12441ed4401831a0edc172895d129a0cc41958515156215c21f1c2e508122fa439843b785c60b8416c805b00b2014c2da85b9076e25820c6c959129a06341f18931099e12442db83db140610021f1c2e5031a16dc4a684cf09220f6c3cb87eb081225841f1843708e20d64241841508d2155c2c5418d87c610dc0c68359090610543e5418d87c610dc23882e305c20b6402d805900a6256422885b30b6a16e44b0818d19a201443f4846888a324c44a6843707c6256426e82e508e20b8c17082d900b601640298465031a026c7918415095e11a43e38cd108a112be1f1843708e210542348cd10e622582238c3570842120a232c43712b2137422acbdf065e0cb419587c70fa21d5c39783a3057a0d945274437865e0cb41de83c312b2251c42789310b72253421ac4110f8e1d5c1d480bd1169) (ReplayFast.packedGroup 6 0xe8e2508cd30922154a1d0cc1507310cce2ef85e105c90c3e05284c885d336ec3e485d4850f153c0e381bb04c508d625b84bb038a05fa116c30f0941042e13f80e585fa0e62034c423009f0f0c1d5402f81ca00bc4498305113e042c1b983bd1082013c45480690136058c493842f15da0ba20b1c049046901a64528b110fa21e143e387e70b6a223c3fc81db13b609fc141839907da10c445385dd1756189c28782ed087a152c2078c0f0665013e42083730bf6172c02785b1020a085444680e700d1042e0178893114a227c26e889b0b72175c3e382fd02c622a4444804f05360e0c420404f860a02c4085804f124e09dc60641639126229444f84dd113616e42eb87c915121f1c4ff83a1073209fc252859f10822dd444440e5805e0bf4692402f914a00bc2d9822d1aee227c13f828702c6026c07288a8845b00bc1d188a901621694452889f13b6141c515822c87470efc072c3c7113500be45280e507860efc44d83a3077e0f0c182802f1151039607283eb11520eac218822d845a229a1f5c89f114a16dc1f5839b04fe076a1f5c8a50b6e0e8444d8a51050d039618280e511520f1c44d83bf06e603ec07f8a21075604ec19b8424878f22941d083ab07860e8e00f8888874322942da8431084a229c2ea8be91ca108b644683b91081039618283a1045a0f0c017c02f0bf6084c10880e508be37aa116c305074200bc762822c87430dcc726810b124d08b62fd802f04260844072827717620e6c323822d084900be12980c7005e1da21cecb470ea227d46fe438f88362c321c6c423116d04ce09983ea812b2c5404a42b788ee185215ac5bb11023d6c470429598c23144149c3b71b1909d65f18b2b11d508b61ef845e843b00141bf8a270cd500361ad800c83db0a645b341c983aa073c171415f8912121c1ac83c682a70f0c1ac848081eb21ac41f80bd16121f1c4ff823d071e0e0a04fc23d045901561ac8582803f11040e4823d003e015448085bb0baa1f1c3e987c90fa21f9c33987850e7e211c3ab8441017a0a4c1d484410eae07b450189ff0492092c5b8809f095a12d410e405580aa007c0e48249049608f42dd8901088217543e387571dce0e7477487c90fa21f9c3c280f50e7d01560e4827502be0aac00f823d08820e7430d85bb100a23a448084630baa211c1e487c70fa202f402a87570f0a01841d2815306ca35aa13ac5bb04e9057e0e4823d003e11042dd873f1201054e0e48249049608f422085bb17de11bc03f846b09ce057c19e80bd0896103a07aca090bba11042028a151b86054c5f7846b01ea139c19e86b9081d07e62fa821080ff01fc237401f8392007c11e8846803f110405e85bb16221f1c3ab83a90532007c3f383a50b3233cc29c8078803f072422085bb003e02f42ea87c713fe1d5c3f381ed074a0ea40fc8599096a33ca0f6c5a103da0e9210ec21d03f1027e3f387570882167404f83a2843b0e8478a409f8b2e12cc679401f8392091430d839d003e08bc42285f51bce084408285b1013e09ea0e4c5bb0a1611042dd89ff0eae1f9c564862b15e6166429c81f507460a641c6407f80fe11aa068c4411e0901de067807701a1045626e8efe82030e541cc83c305290056481821d022a005430089a908c62cfc27889731192109408081c911cd087610e801484db148c306404b846207845cb4015935604542778c7509e225cc21182b51302218c48188c9002a04fc0a688870096239c0fd8a010a3500564cb89ab09e225cc277842310c6232408a890313520ad44c08c750956146c47385bf0a0e02f475885d509b21f4c3e487cf166619cc544873d01a6367c00a88a903ae09cc25482b704d9146e4d688a889df0ad44c08eb11352218c48188c909de239c0fd89ff0a171f1c2ea44ef89e225cc4d5890310c6056c25581151352122c7588acb0baa1f443c2892f01da13bc29686170a160fb4117847504220cec3d244ab93523ac454d42b589e225cc4d582b509550c361de8acc856b218c08a89ab09e225cc48189a91d6217543e8878502b6122c15a88e715960c3411782110a3616fc1f68ea308ea140419d85868a3713c44b9852d09de03b4497430d822a13c44b989a91d6217543e989f109160dcc285860f0a5a13bc076830c8a1713c44b989031456221c7a588a8856b2324481886313523ac42ea87d313e2056c11882b504c914163ed8220822b3ac427888c91206142c08a88e71ee607244d5421d9152141444341c989e225cc0e48887125e0ddc07382e88393240c28288a8822b218c4d48973020226ac525888704620b4a080c1e10462218c496883b043a0b6c0e481010baa08740f082310fa604544f884d304ca055c06141c9843a0722285c903119226a475884f112e6146c47382310a1626ac10e823110c625cc16d84250392221a285c8631496142a28dc9a909e225cc43188a90a3626ac5658e551d46108c309888702b614b44cb89a509b20df228dc9a909e225cc4648863125a20ec0988505084a221a285c2d3110d080e21283aa8393178c1188863125a20ec0a68b5701fa07245b982028a0b26a47588a9b1192218c4d48225029a3ac4135820b025a07543ed883b065e24b46cb8d7509c639f466044f190c6001448144eb951227bc26c85151b6d049614d8491050a1f1c3e487d10eae280c544872f0d42)))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc1a983da82bb148c1138b20829316dc26e85d1059e1f1c501849102ee12dc156828304de00943e8878502fe1b24367825b066209740a4815d05c5097616f847484b716dc1e3417f8b6e13742e887d10f0a12443e38a03004a0b3c137828505060bfc0bb84b7055a096c25c82890f922a240bf8a1b04ba0d4c1db425b8e92096c1db85df0bca104c23a846b029212bc557425d87aa0f3c235417f82e633f40bf425b87ae0f442354183887a35020bbc2750b6e13742e882cf05060a2424887c7140600943e887850fa61b6c3f3818305ce0bc40a4815d0712061c22886d1087a179c314825b04ba08dc50184911586069c0bb8171143630241e782ad08d50bc616785b709ba17443e48a890fa627c413a823504d2027413242358b6e13742e887d10f0a0bc417384910f8e280c01283170d920d1c0c386230c3e08f42378473079e0ab450d8c0902e608d21a3c5b709ba17443e887850f8e280c248843f072211bc23983d1079e0ab450d817318110c5e3d584350a9d0bc6702834705bf0f34239418384ea16dc26e85d10f922824167826f0506060c14284910f8e280c01287d10f0a2a243e989f105e2027418b83b707b61ea41c4876f0a9e09a420982de878f17443e48a8906a50e46093823b08e60ab411a4389829205741964379865e2aba178c2750b6e13742e887c914120b3c137828303060a1424887c7140600943e887850fa627c417883178a2216dc26e8b5a85e30edc1ed82f10f521dbc0ea854f0826318c20741838a46378c11383170306127217fc4dd0b6e17443e48a89093616dc26e85d10f922a2413a87c70eae1f9c3e887850922280c01282cf04de0a14141829b096e2eb453e81c505fe0d4e28889e685ff0edc1ed83310f521dbc257854f08260f2c6b842f1876e0f6c19887a90ede12bc2a7841304ce0b7e70284c6859f124426e85b70cd90b361f78388838f071c7bb41c3838605fa162c3f30b6e13742e887d10f0a381424887c714061f24544827502aa11d423782c504de1292162c5250a22124426e85b71b8212440128c09096e0714603854f030e1ea421f83b683370ef40cd427b82ca0de2125c1d91605090e2d685f10be6081c1cc421d8a820a74392871f043a212c2b9808106820cbc1258454843b143428f8d091a820b920fec39903fa0e6a101c5e9059d00be017888c83fb0dcc1e441478b5601241c840b9828e092c05c41ed86f609ea09bc14f16d504be1f48129826e117a03ec5e107e22ed2019c5e108d100be03e88a7111204a41668899025e00cc017888a825f222445285bb1536219403e88a7025e0664420412f911201f44538129847a22a40238840823b08e4797408f8b76052411d8a7680fb0b3444c807d011e228c23d80331116222432488a9047a00bc4328155114a16ec3fc88410baa1f1c3e987d113fe1f9c4f886730f0a09a436f80b9097e0554134826515fa02046d580d4817302e408e84450251023e44c807d011e183c09785650a660c7c0724017851e006c00b80d4825f023c03e85650066222c27c82f10c1e2f8417e8a370c62122c080408f9112229444f8e850fa21e143e989f10f8e280c26c856500fa00cc44585f50b76223c3fc8a2b10ca16fc1f6841b084610b42458155124e074c5b584e51126023c1348475137211bc2b583d30872226c1b985cb077e00040f68a20811f00cc44587f9111e2224452889f1d0a1f4c2fa8a2b10ca16fc20d842d124e13944f8842302aa074c03e856509160fb43e88785045e08442808475137211bc1a48d3f08722f5444d407d8066222c2fa8613011e224c03e80331116395443285f5114a3dcc20e83ed1cd5023e283807d0066222c72a88650bea2224452888f0ff2023c44f8e850fa61f444f887851ee6107472583ed02aa249c0e984e517c213dc117826913720f4c4ed81eb1135023e03e8565033901f6019888b0bea01f4695812e80fb00cc44585f50c2500ce4528889092e227c01988a70bc607f45248889114a1fe4047889309ba2c5c03e408f914a22240198243046207f452485bb10820b6c5ab83c304062192019c889011e39ec4328243114a222442085bb0baa1f1c01989ff078e226a019c43117160dcc44983991c0e00ca047c08f0846090a047c08f0b5a08742f885f3113200cc16f8892811f0b14454808f004e2262047c08f11460b4e23d841c811f0b14454808f11320b4c449808f11320f0c4528889159a227c44d8e850f8e27fc1e38840858b090c23b85ef08390ade2d68467135d090e1668898832710ac15b40338066229444485bb113e2f7c3e9888b06a617d430b89f10f8e0aac0c9889b048622a44e484770a660f2418f839a8487222442080bd0fce1d5c4ff88a50b76223c3fc801f08f622344518533047a31e417f89bb14ea07cc223844d038a32420c9c033111617d430b82ab06e606d2019c889114a21042dd889f17be1f4439787c915121f1c3f389ff0556223c3fc8243078e226c1b98193115220940c4831103360ef46b281c509ba3cec60782c5057a00cc1f542d39082222445285bb113e2f7c3e389ff078e226c1b982ab03360ef441287e703120714188824504861f4439787c91512137444787f9111a0b4c432839904fe0f7479d8111021e303c095816d057a01c41f5c4b50d1d064e0c989c91da10f1e44481fb1119) (ReplayFast.packedGroup 6 0x230a011c9a111fa031444088e1043606344d2885d0046230a0c6c1611346011c42e41618bde11dc20e896d000a2172011c0231321037e02f89fc818b21744d08921105e23f446180df018a268c098802e818b23f442e800512da10c40b085f5002203145d7416190ba23f406f815b134216ec4708231005e086418d40df93422174002896d084a0c344bd80df134601a407988e103f627fc3e3893d0bb103ce2df82fd0369037e42e89a10b7617543e48a09005e0ee411389a517762bfa048c161024e0a4a03fc369087a179c16e85b5031a17442a287c70f921f443f386bf13de1e14176819b186e0b346d7807f08de0b8c38b86ad003603cc048865b031e037a10ec32f0e8d077651b8105042904a6109821105662c040948646830712442a085c10f8e1f3c50187e70e7a35744de8183053a0874392871f0dc213b42b8857306920772102c7e70766189a0c9c095108d045e0eb84d90e2103de0178287022e19ac431827710ba184c30a841d03260814429883f09ee211c0eb8233045e03da119c27710ba217c143811710c619ac01786130c2a10740c98205108e13d45f08855108a08cc42140f790be0ab431e845901ed0ab642f85cb01ef03dc42a428788ee0a1a13bc277050f218c08bc117108d09de23d8277040a14b42ab858484ef17bc23d8614840b105c2138ebe838328244f7828b177e148204aca27022e07044308287012a211411b8875040a1f1c3e9883f0fce27c42188c1904ca215409f8373171626bc0884205812a211411b8117089e31fa04ac02f0382218408b8a2704ee02547b98e55040a20fc5f0822f03e109de0e088610bea045c5138a2b107e0c7442140958c36045c24581c110c2289c296852f03de03b413b8094850f07044308117144e186c0178219044a211441f85f51caa0c14515848b04f314b429781ee838309e40e04117805e03ac1438861044e2c443e48a09022d030e0ea80c2850f289c15685ad123e1aac15685f5108a0b440758859144e119c42684dd0ba208dc2ed87c70fce189c29c87c91512247c211802f055e217428c8286855f11ec1ab8588855b216451382ad05a62172156c02f0a320b4407584d90ba21f245448a2708460a1e55f84a906ee359213cc227005d09d61e184231c15099e2118616837715e40dd8570831b06342e8425b817a35ec7a9400f801e09e212bc00510b108d642a800512c908861158752835b137c0d68b2b1771071e2218f068387355c0ea82271b2e12f41978d7509c639f419841a7844e16ec08985d50a4e144c3e9807d13e20cd20cfc1e1048a2bd20cdce2f00fe0cb2052c0ad014a12c20bfc3a30ae505c6202815519ed05161ac81448213146401740bb86e6066a026c50704fe2d7a01ac2cf009a0a24141826f039e075c14d84910b6e13745ef87c70fa61f243e88757140627c4544872f004a12dc4f3809d05861444084803501761f5414381870f5211240a440bb8536127c1d4836d0176103a084c511050609bc33c867b02922f641b6849e809b00f40eb8283069e1d0438d874304de073c14d84910b6e13745ef87c70f92280c3f38a89004a12dc4f384cb0a2205242a784490bce090431440298b6e13740148bdf0f8e280c3e48a89009a0424248829b096e00f44f383bb1526141c13f8171034e05fa0b8c0290b6e2f7c3e38a0309ba0134084803d02e2108c072417f8a7216241ab88c707c217c42f981ee82e316dc5ef87c9151213745048f0d033e268a092c5b704ae2f7a084c4dd0b6e1244012803d121a04944b9810908ee11f44b8896d07b20f12092c03d0b6e2da419f896d12e211ec084404d89221f1c501802506fe009c09240298b6e137434d803d0b6e13741558b550f92282438889fd03ae05c4014897b12ca01344c08303046e25fc46c847b0bea1072026c03d08fa013420e804712fd01362fd85ef11b225fc2918220805308bc0eb803d055600a40bf85cb08b2070c4b6804d08fa17bc28441c3877a28820bfc1d702ee005401e85b709ba0aac1818237117222ac46183bd1c3605fc0d3c47b118d05fe1b983bd071a231a0bbc23d002905c6117884310a621540b8885d047a0dcc43185cb08b211f41a5417190a60ef442a41498a2214941db4083892213742db8025010500f62db84dd0ba21f4c4f881491e9600f40e78149044a05542db84dd0ba21f4c4f882cf050609bc3e887850f922a243e38a0304ea12440bb81711a36049c23982ad096e279c28883b70f520ce20bbc5b709ba17443e887850f8e280c248825d046a05da0b8c49109ba16dc2e887c714060094167826f007a073c0ea82830f922a24041c353081d00f60a4822502aa16dc26e85d10fa627c416784910f8e280c01287d10f0a09d413381c7007a302453e84b9055a0abc11a84730106049c3118378807b13742db84910ba21f1c5018149044a05543e989f104ce071c56d82cf050609bc01287d10f0a1f2454486db04ea279c28882c5076e1b1c3d481c302e2069c01e840f098e049c19c847302ef0ab425b41498b6e13742e887d313e20b3c13f82850292073c24887c71406071c134815b02ee2184429883f086203920bbc5b709ba05762e887c914122a240ae4149859e0a0c142826f092213742db85d10f8e280c01287d10f0a1f245048a8902ee12dc1568149071211d412e815d0826)) (q (ReplayFast.packedGroup 6 0x52167c45d00290b363188014858b157c00a42958aae0052028c051002909ee3248014816302c400a426f8bf2005212dc5f7002908de2e58014844717ec00a4009877e28b2003c00700110466137811883bb171c12d41db98b60a5203bcc2700ed02ee2e080ba83a717d40ee41c184921b7a0b8c22902e106ce20381c0806b075401a41978b86065a0c0c14d06f9000e002800282030ddc0804059877e01620bfc5b703b5004e075801280bb16d45d34027804e0172086c05d11e5036e06d89008213075c6518e8481b707ec00040d984f60082043c4570029021623b801481030bdc00a405d92de020400a80d900ba000404080850029017602e808102190176429802f12d214640eb84d90102005440d806108ee056c2ec827311721f4c1a283490682023c4f8867303a60cac02e87150f5e005c0bf40858c920182040c02f010e25a44b88095044602040fd802f07b203ac00085b51036136428c8a770ba61f1c3e487cf13fe2a2439e85730366151445c84c30d92021406d8180810b39642514081846e235c4b882c502120cec2fa80eb0b6a186c40d80610446122c04a85651a5e056c45c896916221f1c3e987c913fe1f9c4f880b9151209a44a280810dbe021425f827903de02743d2836e858b0084017822303e1042611b88d712e203ac0848a2707b207ec0ad8b110fa21e1423a83ed0b7e09e407687a2821325c4075810912d2289c26c800103f6056c1628b108213042407585b5144e174c0ad82c58fa627c41118268821303ac4b881fb000225a42da85d30f9e1cf40848578846f08dc161c219005d08de07582370586289c64b8944858725c40308af1046e25a450e802e856b11f400a42af877e080407d843908e60cec16a42ad88b2005203fc3ef00fd0a7655d82a70f8d04460888020852703e403c421d843a0d32143c41f004108162d485af0bd2081213bc18d120109d62b281951c8d09ae1228c3e83f707ec2f9847b082e1852119c3590b1507ee23d81fb03de14bc279861883f711ec2968d308243156409041c389261444251419b882e109c5c3419581d623fa0bac7d30f9206544f88a09047609ac6ba81750981030e563823103c216ec20480c30ba9065611487d30f9227c4504812d04ca06640a181c282af0c6400a411b884a0082041c86112fe30fc472402190d621f40ca8887005e220c0fd87c91412378c44282330042133c3e7873d0366220423d82770f8e1f9c2db819b10ee020c31485db0839020e0108195110e0a1c2a5823304ea04fc435887d005e220c0fd87c91412378c44284cf0f9e1cf40d9888108f6066c246887702a621c454487c7140621b421c811b090e0ef443c883f059e111c0ab828301050a1e1198275027e21ac43e8195110e00bc44181fb0f9228246f188850042133c3e7873d0366220423d819b091a21dc0a9887104ee1f1c3f384910b6e18ac0cb843910f20ef4243427590d607ec3e989f104ea09a413bc195110e21ac11e886684eb066c435887d032a221c017888303f61f245048de3110a08cc2468a890042133c2db809d03ae27f4440823708f63dcc4344233910607ec3e48a8910fa008424884cf094621ac41f815b110600bc43e8021007a07ec3e48a890fa619cc0cd85250466005c549423390fa00bc2888525110621ac0ca888710da1c541f185e7087a337c4334195805e21f4435819503f61f24504826d110a17bc11985070a320d7c440411988ea11bc180843b023109b6113826c832b0fb40ca8233910621f40108491099e275c0fd4195805e21f428c8195110107ee5848882832b00bc43e85070a460d7444241778612100207ac5b709a6011e0eb83c4804300bc435802110ce07ec41f819b10ee220c58487c91412065417e887d01ea22140238de3110d03d60cd887711062c243e989f105e627241ca888702ee03d443c89cf077a06d44a285bf116100864418b090f922a240cd887710d62204017827510d2008444285f50466219c17e887d03f60eba010c1d711062c243e989f1033621b43fa8d570466008213ac88316121f4c4f889ad10cd05fe3e7873d0f922a240bf425786e60e12119cb0b1105086e1c38e4e83f7220c058809b110e03d443c41cb80ba31b20cdc86b000a20fa05bc0b70146033a0c6c861000a25c20b0c84d000a24ca062c5bb0395029e1b580a7071502b645688b9000a210a011c02312d1027e14680ad1689008e12b88f880232a24158400191fa230c42e89a10002268c06288810452004449085bb008e269404f85d4800323f401185f510ba00144b6800104ce145c094c423072a1aac13a400180022174011800512da004424580b10a2e0a8c1758ed10b7d0006011885d000a25b42fa8011018a22047b9841d0c260bac0178be105fa08bc00081f113490046008885c81bf17745f240119322268400889a3077600ba008c0c5110223f40a68011045e037a008c18d134a008c47e80c511020534002896d134205842fa85b7124220bc10881290b7e0fb417584e50a0600bc112801106ee264402f8a370baa276c5b285cb0fa214944bd8785039e0f4a094c18d004623f44d28161000a25b45f081290b523b42094c5f5042204a41b98105146d063e112802e831b23f40628881029a230c11e80df934216dc0628881005e089406f402391fa031401189a1056a) (ReplayFast.packedGroup 6 0x27ac4bb809b06e622fc10185ab034706d430b418f858625120b9cafb065e0cc46078f1d06821a3c259822c812b009c17980eb0b6a237446684dd17be1f1c3e987c90fa21d5c3f389f115121e1404a894502b609a40b988d906e60e6413f8375005d05ce0ad80eb0b6a35cc2208ac91ae20ca469c833f0bca0a6c66a4149806601cc01780eb0b6a2a6c068c2251e96098c0fd81d7000101ce11e822f006601cc78781a31bcd01ce11e8025006603ac2da88b3117e1ff4457884309ba2f7c0a687c90fa22a243c2802f044a0604388800103aa07ec6d88241047e0cb40a480eb09ba070c2548283098d0096019807301a203ac0b98a670922133c3e989f1004a02540c781a5005d063e117823d1e1e09646f381a303fe00ba012c0eb099e16d42488a670f8e280c01287d10f0a1f2454487d313e2346c0c7822f047e08f47878de7115e210c0ad8b63034636c401781d5065a05244f341a381ce1e9a0c7c945032505ce06880eb004e22fc00f897701d222fc11e8095089e063c4a240e985e6273a039c0d100e6009a057c3bf05d501ce0c982ab01d6056c58887d30fa227c4339878518ee05cc117823d166e3c3c6f38073005e22ec2208a3108e60ca41f686150c2e0bb413c8565015e03a20b9c0eb16221f4c4f8815b04d20bf401781f103ae0bcc000824305920ce430b857b00f103460348026815f07fc7a580d1039e090410e4073877e2b340d5825680c30efc157839704fe05fa019c03301d6009c2da85d30fa627c40308073118e08f4134813f10c2056c0574073939a009c4ca80eb00660184039825f027e16d42e987d313e221844a280af829a046c0b9839907ba0442039c94101d616d42e987c915121f1c3f389ff125227f44638861038200bc0ea81a30952128c6d98289092a0b840fb406181d616d401985d30f922a243e989f1132a009c05788c7047a018413482ab00e603ac04e802e802f05fc4ed8525002d05ce1bb879c815f03ac2da89cd13fa01860308172806703ac4ca8027099e13744a080af00e600cc0b9c86102b6024e1e1811b075501ce4a080af01d627342da88c710c22c443e389ff0fce00bc514807305fa039c05080b303ee07cc2cd817315e6189c21c820112fe07140498382815f01840c7803280c30534430400f83f6003c005802f1202009c08d822503260534019c8c7047a27ec43a400b801e002c28383ed17dd003e1a3800f06b20ad42c5401d844e0e7a007c34706460184032803312d224e40fd83ed0a0e002c163800f0016246441382b50a0e0fb40be89770b722d641b382750bae006c14087c70f9227fc3ab8a0314120074350829b08720e9c77d82d3045e22fc05781f502f6196c1998604801f0ad4005832313d6003a030c2b500160c8c03089eb00a2003e00782ca80c307ec0198323005e002c03082b505f60d1c0be89350b72175c3e483ed0a0e0b1c51182c085f709bc12d890680c300cc15a800b0a0e0fb417d85d70f920cdc1428060866f2a2419b42fb8b22164c030828515210b1e4a0899512e2137414284d70f92175c2c88593152109d62dc8367174a175a0bec2ad046e0b9a019c02f0236002c0fd82b50646141c1f6853509f613dc019899504560b2c2db89eb073d00ce0fd83230a6a13dc27d800b056a141c4ed82ca803b0ad4165400b86461594492883304ea0b1c452890b09ca13ec27b84f91326065447f88c506a624fc01982e708720ab44be85c705f6046c2d8836505961344248885f029a007405e875d0f3630740bd817d0a9e028c00542fb869a25ba019c353127e0c8c163890b09f6065417d88c503f6269c45288ff044e264c27e84e51066141c1f680b1046e1344248897d042208bc019896f050a0d9c54840338536124426883ed0236217c0a6875d070605ec351878b0fb202dc25080330c150bee47182fb06a70d641638323121613dc13a858a85f7141c1f681fb134e0b1c4c988a511fe089c2f1860b0fbe1e3c0ca8323121613dc27d8275127e383c16542c785f60b1a1a7cec105bd0d260c9800506910d3642f800511fd0d2e013834997de24021a3c4f7058d0b2e05882e708f2162a163c1fb064614d2032c26f04b63aea007c0b10b5609bc12d800f00c904ee16382cb071d04ce09d8132868316d4178433f96222fa431542f19502175212bc25705e2080219ccd3303f600b471986190c2a081c29785ad07260efc74d801f183d0c4e292840300820a0c18943378a0e12a20d2c15b01d616d42e987c915121f4c4f88945034a09a2195c4d90e510c7647f85d10b7622b218dc8f9050a23fc28a84dd17e6176218cc05100f10be628a84d91b660312004c373077a08dc156800905f10c5e21c80b304990c5608d83948613105418a412f86e604ba182c2a315710bae12b82010276350c17542f182760baa14cc2f10531000e115800285330a1c5c340fb853203ec4df88f4860714e40288491032d0b16162806e82d70d642418087172a081a0b4c789098903c60788168821f03c40b54021821e00820b2c1650041059e0b38020860310ac01042ff8852008217bc41900410bce218802085e310cc01040e981d20082073c0e700410bb630d848a85d7186c19b40158c8e0052173c63d00290b7e320801485bb18fc00a42d38c860052168c45b00290386070801484a3094400a425384a6))) (q (q (ReplayFast.packedGroup 6 0x217a005c3c3001500ae01582d48017002c0b5405382ae02c402882a91c7a15ba019c00d021a001407b8032809f05ec2704033801a04340028023005e05fc03c806d02c2017c15683c1000a05fc3f888491086013c00082b50065013e2dd82270a46001426c810900a6013c08b405f801a008c086802f00f208d4002817f00da089c3f8884900be210a03cc00510bd01b6113852309ba0a140368591152a392202fcb1300be1f4c3e489f1141206cc09680cb1b720a5c048871f023e0eec14f406d89ba0a140a885d0809f09cc11c80dc808701442c5403386b204bc2304011845608842058593073d00364468023115a00440068085056a24040218000801b00cc335841d001900ce008800d115a211c44680231202010c47e800900660f0c1ac804f02a6120c16880f101e601b2027c421082a0312021c22b11fe16ec1d640118086021415a80110001010e006811b1c82003408d88ad108e008c00888fd061a013c019c8f5017a23fc2dd88ed054a2f7c18187c70eae00cc169822f07060a6c03c40338872021c1d4829b038100460118901001a046c47f88ad0b76211c5d387c9141201d4186822311ea0be411780330f0d00360868011010a07ec000808900190046011888d108e23fc45685bb021a240429180110156102c174401180462234291884711fe22b42dd810d008623b4402800d056a175428280010fa61f243e788cb09b219cc4f78a89002206cc39e83ed07ea086c0528381010223d405e86d5060e076c0a180768103088c15683c1010212140b382ef01ce1e1a044c0850046211c05588ff09b222b42dd85d70f9227bc4468519151236dc146828b0fa619cc0a087c70eae07ec335804311da038447a80bd06ce1eb45ac80cf0872076c1f6813f09ca1844044848881c319ac4568237055a0f040be82df039a03847b981a1090d03861568237015623fc2dd84d90bae1f4c33981410f9227bc3e38a03100a0fb40cd8bf90f3e060427280e10962052c4de83e4828714fc0e84081855a08dc111833b06b615c429c8081002901965448523056100360f88023111a211c47f88ad0b76043402188ed1202148c00688f500ca23f41ac814302b2057c0b28167058a162a0acc2f705fe03160078b87052a160a032c52311fe16ec2b284d9174e141436a87c9119610e45048065045e094412980c500de166c0b3835b064a18120a1c8ff0b7610e43d68757035627b2006c8ff055a0f0400681430a0a232a006c1670019010e47f82bf120219ac0428043015605620f8c66b02b1050e1568237044605f40a182de838302c402882a91c7a2e1a0d5c2b511fe133c1508051046623b2052ca8909b2145427580a5094103be1e1830901de081c210839a834b02c40b1413384460522044c3510a650026156800906e60ef423881a503de09bc20a8133090e022407841a584b60a540be41818fa61f2433989ef019e0e2c0598ae882ff03dc4304159860218520a8c7c9151228240bc4143839a094c03741318e161f7c0ff8f4503aa10da097c00b090503ce0b582d6818717cc70c4023804623e2032c22305a6084416f82b30161012603b8c4f1665008e4c980490045017e2dd81a70816089458980f3176a1f240ba812d0bc2177c504815102860c2c2074049805e030c1128859029a01944bb85b91e1a01944bb85b9018621640a6805f009200bc1128919104e264445f804b11ba03d44ca85d5013205d207ac27b1ee5019642c805f0092030c0178065055a0b3c04c8995139e03d4753818081eb19ac4c883f704f61842032c05f046e030c42c814d009200bc11289cf061a02644ca866b00ca17645b687d3132227c413d834e80cb19ac4f581311279017e42c8025005e030c1128919104e017c4bb8c11176e2c4420683f90fa61f244f88a0903320904260405f8186009404c830d0093017c20a84211d76108c4ca802f0186089448c882710b205340ac817f00ca01244bb85b9025d01261bf8919104e0dcc2d8804901ea13fc65c817c82ff030c02f8423132a00bc1f68225176d05662d98859029a089448c8827025f22fc0ba85d480bf00bc061822502aa216404c8995004a19ac20d842d1d7622fc09780b100be09ec70f405f9322017c0c0412f804a26543358499045e08c446e81f915a214042818015025e16c2098c27b0349030e0118859005e1db417e899301862654012866b05e6185c30a8399063e06d4094827b0a660b244c884f709fa13e403c85b100be0b34106821111b9030e42c88bf004600bc48c8827044e04c4061811b11ba0e6408080e70642008208cc05101620052082c14f02b1006e1178861031a231c0a4823d044600bc00d879d06ee16c408282108037056c00285a9046e25fc05e8995099e299c4ed817f16661f44288827f00361e145738118834b0144173418f867a0c4a007c00f0a61052615d88e481e71c243858a09146a17542c785bb0c12231a075c93d0002264c26d893e812b0a540f7408380a20b72039c08311ca08c4480403381ce084a012c033004a01cc0a4802705e603cc01380eb0b6a069404a88d10baa1f4c4f8818e834b0bcc0d581c1083a0bf41cc839507ba06920e0c5ad036906ae17982670c32206415b81a588fe044204ac02705e602540d2818f831e064a0d2c02701d616d4383870b0fce28d460c85d917be) (ReplayFast.packedGroup 6 0x1594075893f134e0d1451d402b844a0554000893f118a269c29180850fca1f7c3f189f10f1e1e1442f81991ac2025c117843911c6088c7078118805300740068009005e008c014851903ae05c44d34029855608940aa8001124a20cc42f834d118a269c2918085080a05c404b81310fca1f843f181cf03aa238c3c789f10d6e1e141118199041608bc171832d005202c4028802a80531c6424880290206041c06b80a90146085c67e865b030a05ec3444029807e010414784a6803b003401782250012008c00e802910be01ac49f4029805e0024006801d03ae008c28c810f0cd6089442f8005173a0434384870d0db21cf401488e30f3206a40d882fd01da061401c821104a60944037808b06760d542bc890b099a0692014c85f118a08945ce8709151200140eb851902aa2e0c708897d046e0efc4e7839711e209fc40a82a2803b0004023834d005a0432006c02f0046003400e80290066146426c8035021a0bcc4568089157500d600680290066211c00e802f004606fc05888ad15761f2454487c70eae16ec26c85190d3e128c476848f01f6019a014c023003a00340178009005200040058519006a0bcc01d85d904e61f241a289db05fa2a2445980b1012100ee0eb85191d0a023c3e7873d06562c144ed8e850f922a243e389ff0b7636cc61d8cad010100d601480010a32043400288431d0a1f243e78a890e7a0cac29c8dcf0162128c247824e805319ac13d86151c96184c143852d03dd0076006866b005e002447f805f0aca217c002815b021a0bcc30a8617118a067417e83ab073206d41df820712fa13f427c85b1059a0844471821900950036017800900460304006800100520074430818d006a231a00dc01b13f900d60ad8abb006a1f4c3e489f1151209941348a29013a02c43ce82fd007500d60a48ad101ce1e7200ec523003a00d405683bb00a2016c4218bc502b6089c16d85050baa2a743e387c9039e07543ab8a090ffa22ec30382d90b32071a01ac8b3006a13740628a89141209b40bc83ed04fe07f201ac10d00da058200ec2270a4616ec089810d006a019403c8373077e273c1cb83ed00b2133c00e40798b76089c29185d500fa1f1c3e987c913fe1d5c4f88a090d7a36e4303859b0b322c8c19a827103be212202dc373077e079402d839680cb213440881ae806b089c29180788053003400080c1005e00240118901005222b429185bb0a0a232c3c389db06ee02c401d4029821a240442388ad07fa16ec55d82bf0f8e1f24476875700ca133c07d8318801b008c060802f0012146426c800d006a21840c6820d0bb223943e48a8905fa373c014403589b214642b280c7044e00d40ad8842818f089c0c8407590921fc40d380ac801b030401184d9001200bc28c8901018e17643e48a89141201d411182fd0019031e01184d9021a0ff403280c58f921762060c02f0012008c47f89a7118a148c113834d10be04340ad809711c6088c3cc82fd01ce297c01d8213046e094c06340978462178c07e403b8446039c2d88213042a094401d4013802623fa048c3630731021e14584d6810b1014114860c810708940aa85d916ca1f4c3e487d1039e07544f880c109ae1e14068828b147211d4093821c810304740e540738c2634cc645405f8cd6011c30a8613050e36fc00040538162020a023c27b1341003600684a2806719ac47e8c550c2a025c309402b81920052014c22301620dfc0b1800d05ea0e82006c48f092202c42d8400b8046136400040098066002433580850839002601588c7001a017c04080230066002c114814d005e00d415a8009178a002c04080330046003402f8229029a00ac0178035056a002401483bb012100a615a8523029a08a41528a9d0baa14140e781d50f8e1f4c3e4875713e219cc504819918ee181c16c85db0b32049c0918053074a00a449a40358a46000406581d7148e3922005c02b00be00cc1bf800d0046046c017830d006a00040058bc5008d002e15a811b0786054c07783150736206456080d9052a16a4005812105b9011e2ea87c9010e137445940358046136404387c9178a1752015c00d00be020401180330b76011c01780c5044a053406582b5001200d41e183590056024201ac97f017a16ec06582b512820a945ef83030f8e1f4c4ff875713e201cc111803504c208bc16e82d3019a02c201ac2b5006a014a065c117000103160178033001a011c02f80230236031400082b5019625041e180ef06b20e6c14a816b0b05032e011803300be011c017811b061a031400082b512fe0c0c3ce8e3d0201031628c84d91d0a02263e48a89021612a2023c05f0b7600340408023006600bc2918227008e053408b8001056a00240448091099e0572048c359056a010a044c001056a053411385bb054a175456d87d30f92073c0ea89f10ce628240cc820b18ee365c303822f02ea061c2ed8597120a079c0cb8052808f00cc0498033001a008c02f802f02360c3411385230b760dfc15285d50f8e1f244ff8a891412181c2cd8cad008e021c2678318810f089c2918a090c0e17841368d9715121e240bb8178808f008c291800101d61e24023408190862184011805f00660034017837f10921fc42dd804700020ad4040835901de0a542c54081844e148c426807989ba0642023c4d9008d017e00680138026)) (q (ReplayFast.packedGroup 6 0xa7c12486230e3a01dc1db81dd0926062c360402b832a0fb41a4401d801a002400d801c804300141bf8003032a02b436a88f5028a0a44088401d800a000c0ca837f06b216d42ea80ad0f8e1d5c07d82d4801f006c0048003001a00141ac8195003a003c2408489078210e447a86d51159003e00d8009000a0054300800d001e0bfc17b8055017e2e1a00ec35901b203e42c5401b8006008c0ca83bb0029005e1a188ec802b0034001802501b500360008013001a005c00a8003021a064c011822b0006370c3f18785080a16d42ee81150132374c476861d1ac209f447a4015800600944568003004a24044748017021a003400e814f002616d4011801f162223d43e387d10f9e0dcc37787e70f0a005404d82af11da063c00d88cb0bea058c55c81a28037087c00d40158006053c0118b110fa21e146d887c915121f1c4ff87cf003e23d440288e9021a16d424884cf004223b40c78787026a070c00a808d08d20b941f681e302f60dc42378a1b0c4207d2010c37300c100760018025108d006e18881e1033e062421e81b91225005e001800d0012004c055814f07fe2c443e987c90fa219cc4f787850f99003600b800d021a004c00180230a462c445f787c907da2a2450480e51bc609fc456801f11ea273c0de84a8802f000c00685dd0046148c00985b517d9005601189db009a04d2006c003004a24040098009115a000c0118b110fa21cbc3e48a890fa61f1c05c87e713fe007c47a880511d216d4006810d05e603a41b980e511da09fc1ee84dd00420444095813f02da01c409a809b158a232c1228311031220946b981c502e50036006800300462c443e48a8913de1f1c00f88f5100a16d400a88ed09ba1a541428007013e19a41f7830e802b1d5c07d81b70532005446585bf1ee615ec0f540158fce27fc12283110ac6081418b400d8046000c58887c9099e001c2488a8913de1f1c3f389ff003e23d440288e90b6a276c0e1809f0a0e003446585bf05321e1c1bd80e71bce02840e985a70272397a006c5e9048a07a44128d73009d00260c98002800f0fec292808680070024011802f001a005c00188ed000e006c00e87c91512282400a80311201007647f84dd0639005633588ff108e29bc086814f01620d1428c84dd115a04dc55d83ed07e6100c3e387d10f9e27fc3c2873d08e615c40dd84390a720054117810b02d1006e47688ff024a008a003c009002e23fc00188ed00461374006802f000e006c48085230456101430687df0f1e0ac200dc00100a202c4335827b00a60b9c09e80430b0a38f41b08c8b00c60f7c07a8254800f005c011802f001a000c476800911fe13742db801b1202211c1ce810d000209ec33580728007005c47f800d005e0024011800309b2001c48080310fbe28d418e4007800e02c447f84d90a322014423814f003a043401588f517521f4c3e487d10ce62a243c289b9136e22b405b8d27094602a4258402b86e60efc1828acc803b23fc423800709b202ac1ff814f11fe05bc08285d9166623d421c87c9016609344f78326800f06fc47f40038046005c47f800d005e0024423814f000e007448085230456101430680030fbe1f8c0868a350f0a2c4c15788f4803b000402880b10cd609ec029824705ce08bc09e843900de162c2c282510526322c45688cb03d604ec0f088f519ce0432003c01711fe0024011800d005e133c2db801d002e0004335827b000e01cc0864007802e008c00682ab108e002405583ff100a23fc2db84cf029e23a42eb816f14da22b43e387d30f921f443e7828b051a280c33989ef0f0a03540a080a7071630dc2d0802b0cb20edc0bd8006805719e43b8803708a601ec236401d9202006e29184050f19005e006802f0012008c00e802b0036002400e800d005e08940aa80230002005c01684dd007a014401985070a4a148c2888837125217645b287d30fa2073c0ea89f10f0a161c7a5833b08e60974093840e806700f405884dd044a05542ec87d30f921f443e789f1151228243c2818f1e961e24042822f106e05244638223002a10e423783f303860cd2016c9410132213200bc0010036002400e8023001a00bc11281550cd609ec016803d099e16dc53389db10220584426871113fa1f4c3e8850706fe19cc3c28611002e0fb438c8da4805b000413d866b001200340aa802f0162014402982e7045e10e4068870f00861e1419d84728037002400e8023001a00bc00d802b89b22ca2014c1bf0045006e1558009003a008c006802f044a05540008029005614942918511106e24a4430818d0036014402d897f0066304458983f3039e07543e88d3f09d231a200dc4cf003500ae155822502aa00ac086802d00a2016c01a8405106e21844bf8c11162607543e989f10ce63d2c463823b017a349c0e480d3015227da01ac2250066026442a85b9016900ce058815512fe2c4c3e987d113e21e147a5846f045e10e40998014805b08940aa84cf0b6e006c202839e803716dc155801a80570dfc002807504ed00a6000866b04f600a4086802b13b6141c06186110b0a10b404a402b84f619ac058805100a60b9c123813d00de016c2c582930276117a014c27b0cd608940aa837f000a0ffc3f880ad0b761264178822f0676014c2c684cf0a0e020a00ec00d005e08940048023003a00a4015851903ae) (ReplayFast.packedGroup 5 0x5e000c00280010026159400585b500461464003800901be17441f687c9151201140724009800a0004001810d004e0c6a003c00d0006001400085650026002c2da80230a32001c00488ed01be0f0c1f683aa8013089c6d440078006064c00680050bba00040098565001616d40118519021a009c008805d100a23b43e387d30f921f3c06f87e70ce62a240d9873d07ea003c0528387000e064c2da80ad009202cc05e88f5078200242d780fe801b000c00285dd0002004c2b2800b0b6a008c28c8e37021a00340d68bdf01be2c643e483ed1512039413f8374801b001400980230002146400185b50aca002c2ee8e37021a064c10788ed01be0fb44e788f5003e22b2002c003002616d4000856500160014012800d120205fc2e88015021a1f1c15588ad002e0062007c0010006004c2b2800b001e008a00cc423119616fc09483770f0d005e4ff826b017623d200ac003002616d401180010aca002c34e8004801b000c0c980251202004c000856505da008c28c80050b6a2f7c3e7873d09aa051c00583450ae214f40dd857904961f4439787c70fce2014474800d021a1f4c456801f01723774347837301360af451b82831196301c18840058006009400288ac800f000400986fb004500160018025120223b4002800700d20432003c0230026000400185b50aca002c2e987cf0e7a1f1c3ab800502fe00944768519000e03ec00a88f50daa02f414e844d0c462ef4124857303b22dc200ac0130002000c2da85650016174c3e48a890f8e1f9c00080030026159400585b50046146425183b5091e0022002c00500060094456400f8a8a0742002c0030026007c01280010aca002c011890111d2201447688f51622060c05780050219003600080030aca004c00580230a3216d47334009878207b41044007802600a400040058026008c00085190aca002c00185b50ba21f24544878900fe1f3c39e824b000e1f1c3f383b518760f9c664805708c900060008023002a000c0ca85b5001e001400488ed09ba00342e8822b1c71003601180150a46000c26e8009021a003408d830d11ea10443e48a8905fa0ae2004c0030762008a002c003032a003c00480150b6a008c2918005002d003e00a80030046003c1158aa30fbe28d45888194801f003400780930219003e00a8003001217740118523001a001400d800f0032038c47a827f0289003e0048005001a00741e088f506ce003c23f8003002a1804011852306fe006c015880511d2065415585b50bba02b401085d5069602f4223844d0f8e1f4c3e484070eae19cc07d83a7054e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  intro h44 h58 h64 h82 h84 h90 h92
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u83 := (R u92 (R u84 (R u82 Z998 82) 84) 92)
  have u88 := (R u92 (R u84 (R u82 Z1007 82) 84) 92)
  have u68 := (R u92 (R u84 (R u82 Z1010 82) 84) 92)
  have u116 := (R u92 (R u84 (R u82 Z1011 82) 84) 92)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u82 Z1316 82) 90) 92)
  have u94 := (R u92 (R u90 (R u82 Z1325 82) 90) 92)
  have u74 := (R u92 (R u90 (R u82 Z1328 82) 90) 92)
  have u122 := (R u92 (R u90 (R u82 Z1329 82) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3907,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1451,Z2343,Z3158⟩,⟨⟨(R u7 Z344 7),Z3976,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1723,Z2480,Z3373⟩,⟨⟨Z675,(R Z4077 u96 96),Z675,Z675⟩,(R u37 Z1906 37),(R u101 Z2742 101),Z3610⟩,⟨⟨(R Z940 u20 20),Z4146,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2122,Z2899,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3924,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1509,Z2366,Z3227⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R Z4012 u86 86),(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,Z1791,(R Z2562 u58 58),Z3430⟩,⟨⟨(R u7 Z720 7),Z4095,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 Z1938 101),Z2770,Z3647⟩,⟨⟨Z1090,(R Z4162 u124 124),Z1090,Z1090⟩,Z2185,(R u57 Z2928 57),Z3801⟩⟩,⟨⟨⟨Z267,(R (R Z3941 u76 76) u86 86),Z267,Z267⟩,Z1563,Z2388,Z3260⟩,⟨⟨Z515,(R Z4045 u91 91),Z515,Z515⟩,(R Z1842 u44 44),(R Z2641 u116 116),Z3481⟩,⟨⟨Z759,Z4112,Z759,Z759⟩,Z2025,Z2811,Z3689⟩,⟨(R u7 Z1145 7),Z2254,(R u57 Z3012 57),Z3840⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3958 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1627 u28 28),Z2432,Z3324⟩,⟨⟨(R Z621 u5 5),Z4061,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u37 Z1879 37),(R Z2670 u20 20),Z3551⟩,⟨⟨Z780,Z4130,Z780,Z780⟩,Z2059,Z2843,Z3724⟩,⟨(R u57 Z1248 57),(R u101 Z2307 101),(R u57 Z3111 57),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3911,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1472,Z2347,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z4000 u86 86) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1728,Z2485,Z3385⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4082,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R u37 Z1910 37),Z2754,Z3615⟩,⟨⟨Z1028,(R Z4150 u124 124),Z1028,Z1028⟩,(R (R Z2138 u44 44) u58 58),(R Z2909 u88 88),Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3928 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1516,Z2370,(R Z3234 u64 64)⟩,⟨⟨Z451,(R Z4016 u86 86),Z451,Z451⟩,Z1817,(R (R Z2567 u18 18) u58 58),Z3437⟩,⟨⟨Z728,Z4099,Z728,Z728⟩,Z1958,Z2776,Z3653⟩,⟨⟨(R Z1098 u18 18),(R Z4166 u124 124),(R Z1098 u18 18),(R Z1098 u18 18)⟩,(R Z2195 u44 44),(R u121 Z2937 121),Z3820⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R Z3946 u76 76),(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1571,Z2395,Z3292⟩,⟨⟨Z547,(R Z4049 u91 91),Z547,Z547⟩,Z1846,(R (R Z2645 u83 83) u116 116),Z3501⟩,⟨⟨Z768,Z4118,Z768,Z768⟩,Z2031,Z2821,Z3701⟩,⟨(R u71 Z1169 71),(R (R Z2274 u76 76) u124 124),(R u121 Z3036 121),Z3859⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3964,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1631 u28 28) u64 64),Z2450,Z3331⟩,⟨⟨Z635,(R Z4065 u96 96),Z635,Z635⟩,(R u37 (R Z1888 u5 5) 37),(R u37 Z2708 37),Z3577⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4134 u114 114),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,(R u57 Z2070 57),Z2863,Z3739⟩,⟨(R u57 Z1254 57),(R u101 Z2317 101),(R u57 Z3118 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3915,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R (R Z1495 u89 89) u94 94),Z2353,(R Z3205 u122 122)⟩,⟨⟨(R u1 Z392 1),(R Z4004 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1735,(R u57 Z2490 57),Z3397⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4087,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,(R u37 Z1914 37),Z2760,Z3619⟩,⟨⟨(R Z1044 u5 5),(R Z4154 u114 114),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R (R Z2143 u44 44) u58 58),(R u57 Z2920 57),Z3780⟩⟩,⟨⟨⟨Z156,Z3932,Z156,Z156⟩,Z1554,Z2374,Z3244⟩,⟨⟨(R Z465 u26 26),(R Z4037 u91 91),(R Z465 u26 26),(R Z465 u26 26)⟩,Z1825,Z2604,Z3449⟩,⟨⟨(R u71 Z740 71),Z4103,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u7 Z1974 7) 37),(R (R Z2801 u86 86) u114 114),Z3661⟩,⟨(R Z1102 u18 18),Z2217,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3825⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3950 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1594,Z2406,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4053,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R Z1867 u68 68) u116 116),Z2650,Z3519⟩,⟨⟨Z772,Z4122,Z772,Z772⟩,Z2048,Z2831,Z3712⟩,⟨Z1186,(R u37 Z2284 37),(R (R (R Z3073 u44 44) u58 58) u64 64),Z3863⟩⟩,⟨⟨⟨Z334,Z3968,Z334,Z334⟩,(R u37 (R u1 Z1672 1) 37),(R Z2459 u64 64),Z3338⟩,⟨⟨Z652,(R Z4069 u96 96),Z652,Z652⟩,(R u101 Z1892 101),(R u37 Z2716 37),Z3591⟩,⟨⟨(R u1 Z823 1),Z4138,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2086,(R Z2880 u64 64),Z3752⟩,⟨Z1358,Z2332,(R u121 Z3136 121),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3920,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1502,Z2359,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u1 Z401 1),(R Z4008 u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1765,(R u57 Z2503 57),Z3417⟩,⟨⟨(R u7 Z713 7),(R Z4091 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 Z1934 101),Z2766,Z3635⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z4158,(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,(R (R Z2168 u74 74) u122 122),(R u57 Z2924 57),Z3789⟩⟩,⟨⟨⟨Z247,Z3936,Z247,Z247⟩,Z1558,Z2382,Z3252⟩,⟨⟨Z499,(R Z4041 u91 91),Z499,Z499⟩,Z1834,Z2616,Z3460⟩,⟨⟨(R u71 Z748 71),(R Z4108 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 (R u71 Z2000 71) 101),Z2806,Z3668⟩,⟨(R u7 Z1137 7),Z2221,(R u57 Z3002 57),Z3829⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z3954 u76 76) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1608,Z2414,Z3319⟩,⟨⟨Z602,Z4057,Z602,Z602⟩,(R u37 Z1873 37),Z2658,Z3528⟩,⟨⟨Z776,(R Z4126 u124 124),Z776,Z776⟩,Z2054,Z2836,Z3718⟩,⟨Z1198,(R u37 Z2291 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3873⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3972,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2463,Z3352⟩,⟨⟨Z668,(R (R Z4073 u96 96) u114 114),Z668,Z668⟩,(R u101 Z1899 101),(R u101 Z2732 101),Z3602⟩,⟨⟨(R Z833 u18 18),Z4142,(R Z833 u18 18),(R Z833 u18 18)⟩,(R u121 Z2102 121),(R Z2885 u64 64),Z3756⟩,⟨(R Z1365 u28 28),Z2339,(R u121 Z3143 121),(R Z3901 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3908,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1469,Z2344,Z3166⟩,⟨⟨Z360,(R Z3977 u124 124),Z360,Z360⟩,Z1724,Z2482,Z3380⟩,⟨⟨Z676,(R Z4078 u96 96),Z676,Z676⟩,(R u37 Z1907 37),(R u101 Z2745 101),Z3612⟩,⟨⟨(R Z942 u20 20),(R Z4147 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2124,(R Z2906 u116 116),Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3925,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1510,Z2367,Z3231⟩,⟨⟨Z441,(R Z4013 u86 86),Z441,Z441⟩,Z1799,(R (R Z2563 u18 18) u58 58),Z3432⟩,⟨⟨(R u7 Z722 7),Z4096,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 Z1939 101),Z2771,Z3649⟩,⟨⟨Z1091,Z4163,Z1091,Z1091⟩,(R Z2191 u44 44),(R (R u57 Z2929 57) u58 58),Z3803⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z3943 u76 76) u91 91),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1565,Z2389,Z3261⟩,⟨⟨Z519,(R Z4046 u91 91),Z519,Z519⟩,(R Z1843 u44 44),(R (R Z2642 u83 83) u116 116),Z3483⟩,⟨⟨Z761,Z4114,Z761,Z761⟩,Z2026,Z2813,Z3690⟩,⟨(R u7 Z1146 7),Z2260,(R u57 Z3013 57),Z3841⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3959 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1628 u28 28) u64 64),Z2435,Z3325⟩,⟨⟨(R Z625 u5 5),(R Z4062 u124 124),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u37 Z1880 37),(R Z2673 u20 20),Z3572⟩,⟨⟨Z782,Z4131,Z782,Z782⟩,Z2060,Z2855,Z3733⟩,⟨(R u57 Z1250 57),(R u101 Z2310 101),(R u57 Z3112 57),Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1473,Z2348,(R Z3183 u58 58)⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R Z4001 u86 86),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,Z1729,Z2486,Z3386⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4083,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,(R u37 Z1911 37),Z2755,Z3616⟩,⟨⟨Z1030,Z4151,Z1030,Z1030⟩,(R (R Z2140 u44 44) u58 58),(R (R Z2910 u88 88) u116 116),Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3929,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1520,Z2371,(R Z3235 u64 64)⟩,⟨⟨Z453,(R Z4034 u91 91),Z453,Z453⟩,Z1818,Z2594,Z3439⟩,⟨⟨(R u71 Z733 71),Z4100,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u37 (R u7 Z1962 7) 37),Z2777,Z3654⟩,⟨⟨(R Z1099 u18 18),Z4167,(R Z1099 u18 18),(R Z1099 u18 18)⟩,Z2201,(R u121 Z2939 121),Z3821⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R Z3947 u76 76),(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,Z1572,Z2398,Z3293⟩,⟨⟨Z557,(R Z4050 u96 96),Z557,Z557⟩,Z1849,(R Z2646 u83 83),Z3503⟩,⟨⟨Z769,Z4119,Z769,Z769⟩,Z2033,Z2824,Z3707⟩,⟨(R u71 Z1171 71),(R (R Z2275 u76 76) u124 124),(R u121 Z3037 121),Z3860⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3965 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3333⟩,⟨⟨Z637,(R Z4066 u96 96),Z637,Z637⟩,(R u101 Z1889 101),(R u37 Z2710 37),Z3578⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4135,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,(R u57 Z2074 57),Z2869,Z3742⟩,⟨Z1352,Z2325,(R u57 Z3123 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3916,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1496 u89 89) u94 94),Z2354,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u1 Z395 1),(R Z4005 u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1749,(R u57 Z2493 57),Z3403⟩,⟨⟨Z705,Z4088,Z705,Z705⟩,Z1931,Z2762,Z3620⟩,⟨⟨(R Z1046 u5 5),(R (R Z4155 u114 114) u124 124),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R Z2164 u122 122),(R u57 Z2921 57),Z3783⟩⟩,⟨⟨⟨Z159,(R Z3933 u124 124),Z159,Z159⟩,Z1555,Z2375,Z3245⟩,⟨⟨Z493,(R Z4038 u91 91),Z493,Z493⟩,Z1828,Z2606,Z3452⟩,⟨⟨(R u71 Z742 71),Z4105,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 (R u71 Z1988 71) 101),(R (R Z2802 u86 86) u114 114),Z3663⟩,⟨Z1129,Z2218,Z2999,Z3826⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3951 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1595,Z2408,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4054,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1868 u68 68) u116 116),Z2652,Z3522⟩,⟨⟨Z773,Z4123,Z773,Z773⟩,Z2049,Z2832,Z3713⟩,⟨Z1191,(R u37 Z2285 37),(R (R (R Z3074 u28 28) u58 58) u64 64),Z3864⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3969,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2460 u44 44) u64 64),Z3339⟩,⟨⟨Z653,(R Z4070 u96 96),Z653,Z653⟩,(R u101 Z1895 101),(R u37 Z2719 37),Z3596⟩,⟨⟨(R u1 Z825 1),Z4139,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u121 Z2093 121),(R Z2881 u64 64),Z3753⟩,⟨(R Z1362 u28 28),Z2333,(R u121 Z3137 121),(R Z3896 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3921,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1503,Z2361,Z3211⟩,⟨⟨Z410,(R Z4009 u86 86),Z410,Z410⟩,Z1773,(R u57 Z2506 57),Z3424⟩,⟨⟨(R u7 Z714 7),(R Z4092 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u101 Z1935 101),Z2767,Z3642⟩,⟨⟨Z1078,(R Z4159 u124 124),Z1078,Z1078⟩,(R (R Z2169 u74 74) u122 122),(R u57 Z2925 57),Z3791⟩⟩,⟨⟨⟨Z259,Z3937,Z259,Z259⟩,Z1559,Z2383,Z3253⟩,⟨⟨Z500,(R Z4042 u91 91),Z500,Z500⟩,Z1837,Z2618,Z3467⟩,⟨⟨(R u71 Z749 71),Z4109,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2011,Z2807,Z3670⟩,⟨(R u7 Z1139 7),Z2222,(R u57 Z3003 57),Z3830⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3955 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1609,Z2418,Z3321⟩,⟨⟨Z605,Z4058,Z605,Z605⟩,(R u37 Z1874 37),Z2659,Z3534⟩,⟨⟨Z777,(R Z4127 u124 124),Z777,Z777⟩,Z2055,Z2837,Z3719⟩,⟨Z1202,(R u37 Z2294 37),Z3105,Z3874⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3973,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2464,Z3353⟩,⟨⟨Z671,(R Z4074 u96 96),Z671,Z671⟩,(R u101 Z1901 101),(R u101 Z2734 101),Z3604⟩,⟨⟨Z932,Z4143,Z932,Z932⟩,(R u121 Z2106 121),Z2887,Z3757⟩,⟨(R Z1366 u28 28),Z2340,(R u121 Z3144 121),(R Z3902 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3909 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1470,Z2345,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),Z3978,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1726,Z2483,Z3382⟩,⟨⟨Z677,Z4079,Z677,Z677⟩,(R u37 Z1908 37),Z2748,Z3613⟩,⟨⟨Z1023,Z4148,Z1023,Z1023⟩,Z2126,(R (R Z2907 u88 88) u116 116),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3926,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1514,Z2368,(R Z3232 u64 64)⟩,⟨⟨Z444,(R (R Z4014 u86 86) u124 124),Z444,Z444⟩,Z1813,(R (R Z2565 u18 18) u58 58),Z3433⟩,⟨⟨(R u7 Z723 7),(R Z4097 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 Z1940 101),Z2772,Z3651⟩,⟨⟨Z1092,Z4164,Z1092,Z1092⟩,(R Z2193 u44 44),(R u121 Z2935 121),Z3816⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3944 u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1566,Z2392,Z3262⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4047 u91 91) u124 124),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R Z1844 u44 44),(R (R Z2643 u83 83) u116 116),Z3486⟩,⟨⟨Z764,Z4115,Z764,Z764⟩,Z2028,Z2815,Z3691⟩,⟨(R u7 Z1148 7),(R (R Z2272 u76 76) u124 124),(R u57 Z3014 57),Z3854⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3961 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1629 u28 28) u64 64),Z2437,Z3327⟩,⟨⟨Z628,Z4063,Z628,Z628⟩,(R u37 Z1882 37),Z2700,Z3574⟩,⟨⟨Z788,Z4132,Z788,Z788⟩,Z2064,Z2859,Z3735⟩,⟨(R u57 Z1251 57),(R u101 Z2311 101),(R u57 Z3116 57),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1487,Z2349,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z387,(R (R Z4002 u86 86) u96 96),Z387,Z387⟩,Z1732,Z2487,Z3388⟩,⟨⟨(R Z702 u94 94),Z4085,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u37 Z1912 37),Z2757,Z3617⟩,⟨⟨Z1032,Z4152,Z1032,Z1032⟩,(R (R Z2141 u44 44) u58 58),(R (R Z2911 u88 88) u116 116),Z3776⟩⟩,⟨⟨⟨Z152,Z3930,Z152,Z152⟩,(R Z1525 u26 26),Z2372,(R Z3236 u64 64)⟩,⟨⟨Z455,(R (R Z4035 u91 91) u96 96),Z455,Z455⟩,Z1819,Z2600,Z3443⟩,⟨⟨(R u71 Z736 71),Z4101,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u7 Z1971 7) 37),Z2781,Z3656⟩,⟨Z1100,Z2203,(R u121 Z2940 121),Z3823⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z3948 u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1577,Z2401,Z3298⟩,⟨⟨(R Z568 u44 44),Z4051,(R Z568 u44 44),(R Z568 u44 44)⟩,(R Z1865 u116 116),Z2648,Z3505⟩,⟨⟨Z770,(R Z4120 u114 114),Z770,Z770⟩,Z2034,Z2829,Z3708⟩,⟨(R u71 Z1175 71),(R u37 Z2278 37),(R u121 Z3039 121),Z3861⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3966,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1659,(R Z2457 u44 44),Z3335⟩,⟨⟨Z644,(R Z4067 u96 96),Z644,Z644⟩,(R u101 Z1890 101),(R u37 Z2712 37),Z3579⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4136,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R u57 Z2076 57),Z2872,Z3743⟩,⟨Z1353,Z2329,(R u57 Z3124 57),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3918,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1498 u89 89) u94 94),Z2356,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u1 Z396 1),(R Z4006 u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1761 u66 66) u114 114),(R u57 Z2497 57),Z3413⟩,⟨⟨(R u7 Z707 7),Z4089,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u101 Z1932 101),Z2764,Z3632⟩,⟨⟨(R Z1047 u5 5),(R Z4156 u114 114),(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R (R Z2166 u74 74) u122 122),(R u57 Z2922 57),Z3784⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3934 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1556,Z2376,Z3246⟩,⟨⟨Z496,(R Z4039 u91 91),Z496,Z496⟩,Z1830,Z2613,Z3454⟩,⟨⟨(R u71 Z745 71),Z4106,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 (R u71 Z1997 71) 101),(R (R Z2804 u86 86) u114 114),Z3665⟩,⟨(R u7 Z1132 7),Z2219,(R u57 Z3000 57),Z3827⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z3952 u76 76),(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R Z1600 u91 91) u96 96),Z2409,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4055,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R Z1869 u68 68) u116 116),Z2653,Z3524⟩,⟨⟨Z774,Z4124,Z774,Z774⟩,Z2050,Z2833,Z3715⟩,⟨Z1196,(R u37 Z2287 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3866⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3970,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2461 u44 44) u64 64),Z3341⟩,⟨⟨Z655,(R Z4071 u96 96),Z655,Z655⟩,(R u101 Z1896 101),Z2722,Z3599⟩,⟨⟨(R u1 Z827 1),Z4140,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u121 Z2096 121),(R Z2883 u64 64),Z3754⟩,⟨(R Z1363 u28 28),Z2335,(R u121 Z3138 121),Z3897⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3922,(R Z61 u18 18),(R Z61 u18 18)⟩,Z1504,Z2362,Z3225⟩,⟨⟨(R u65 Z424 65),(R Z4010 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1787,(R u121 Z2525 121),Z3425⟩,⟨⟨(R u7 Z716 7),Z4093,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 Z1936 101),Z2768,Z3644⟩,⟨⟨Z1079,Z4160,Z1079,Z1079⟩,Z2170,(R u57 Z2926 57),Z3795⟩⟩,⟨⟨⟨Z261,Z3938,Z261,Z261⟩,Z1560,Z2385,Z3258⟩,⟨⟨Z503,(R Z4043 u91 91),Z503,Z503⟩,(R Z1839 u44 44),Z2620,Z3469⟩,⟨⟨(R u71 Z751 71),Z4110,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2022,Z2808,Z3672⟩,⟨(R u7 Z1141 7),Z2250,(R u57 Z3010 57),Z3833⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3956 u76 76),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1614,Z2420,Z3322⟩,⟨⟨Z609,(R Z4059 u114 114),Z609,Z609⟩,(R u37 Z1875 37),Z2661,Z3545⟩,⟨⟨Z778,Z4128,Z778,Z778⟩,Z2056,Z2839,Z3721⟩,⟨(R Z1203 u20 20),Z2299,(R u57 Z3106 57),Z3875⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z3974 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2473,Z3359⟩,⟨⟨Z673,(R Z4075 u96 96),Z673,Z673⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2736 101),Z3608⟩,⟨⟨Z935,(R Z4144 u124 124),Z935,Z935⟩,Z2112,Z2888,Z3758⟩,⟨Z1447,Z2341,(R u121 Z3149 121),(R Z3905 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3910 u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1471,Z2346,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),Z3979,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1727,Z2484,Z3384⟩,⟨⟨Z678,Z4080,Z678,Z678⟩,(R u37 Z1909 37),Z2753,Z3614⟩,⟨⟨Z1024,Z4149,Z1024,Z1024⟩,Z2135,(R (R Z2908 u88 88) u116 116),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3927 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1515,Z2369,(R Z3233 u64 64)⟩,⟨⟨Z447,(R Z4015 u86 86),Z447,Z447⟩,Z1814,(R (R Z2566 u18 18) u58 58),Z3434⟩,⟨⟨(R u7 Z725 7),(R Z4098 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u101 Z1941 101),Z2773,Z3652⟩,⟨⟨(R Z1097 u18 18),(R Z4165 u124 124),(R Z1097 u18 18),(R Z1097 u18 18)⟩,(R Z2194 u44 44),(R u121 Z2936 121),Z3818⟩⟩,⟨⟨⟨Z288,(R (R Z3945 u76 76) u96 96),Z288,Z288⟩,Z1568,Z2394,Z3263⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4048 u91 91),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,Z1845,(R (R Z2644 u83 83) u116 116),Z3500⟩,⟨⟨Z765,Z4116,Z765,Z765⟩,Z2029,Z2817,Z3696⟩,⟨(R u7 Z1149 7),(R (R Z2273 u76 76) u124 124),(R u57 Z3015 57),Z3858⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3963 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1630 u64 64),Z2439,Z3328⟩,⟨⟨Z631,Z4064,Z631,Z631⟩,(R u37 Z1885 37),(R u37 Z2703 37),Z3575⟩,⟨⟨Z799,Z4133,Z799,Z799⟩,(R u57 Z2067 57),Z2862,Z3737⟩,⟨(R u57 Z1253 57),(R u101 Z2313 101),(R u57 Z3117 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1494 u89 89) u94 94),Z2351,Z3198⟩,⟨⟨(R u1 Z389 1),(R Z4003 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1734,Z2488,Z3390⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4086,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,(R u37 Z1913 37),Z2758,Z3618⟩,⟨⟨Z1041,(R Z4153 u114 114),Z1041,Z1041⟩,(R Z2142 u58 58),(R u57 Z2919 57),Z3778⟩⟩,⟨⟨⟨Z154,Z3931,Z154,Z154⟩,Z1553,Z2373,Z3239⟩,⟨⟨(R Z461 u26 26),(R Z4036 u91 91),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1822,Z2601,Z3446⟩,⟨⟨(R u71 Z739 71),Z4102,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u7 Z1973 7) 37),Z2793,Z3658⟩,⟨(R Z1101 u18 18),Z2207,(R u121 Z2942 121),Z3824⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3949 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1579,Z2404,Z3304⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4052,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1866 u68 68),Z2649,Z3506⟩,⟨⟨Z771,(R Z4121 u114 114),Z771,Z771⟩,Z2035,Z2830,Z3710⟩,⟨Z1184,(R u37 Z2281 37),(R (R Z3050 u91 91) u124 124),Z3862⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3967,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2458 u44 44) u64 64),Z3337⟩,⟨⟨(R Z647 u69 69),(R Z4068 u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u101 Z1891 101),(R u37 Z2714 37),Z3589⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4137 u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R u57 Z2080 57),Z2875,Z3746⟩,⟨Z1355,Z2330,(R u121 Z3132 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3919,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1499 u89 89),Z2358,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u1 Z398 1),(R Z4007 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1763 u66 66) u114 114),(R u57 Z2499 57),Z3415⟩,⟨⟨(R u7 Z710 7),Z4090,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u101 Z1933 101),Z2765,Z3633⟩,⟨⟨(R Z1049 u5 5),(R Z4157 u114 114),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R (R Z2167 u74 74) u122 122),(R u57 Z2923 57),Z3787⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3935,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1557,Z2377,Z3247⟩,⟨⟨Z497,(R Z4040 u91 91),Z497,Z497⟩,Z1831,Z2615,Z3458⟩,⟨⟨(R u71 Z746 71),Z4107,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 (R u71 Z1999 71) 101),(R (R Z2805 u86 86) u114 114),Z3666⟩,⟨(R u7 Z1135 7),Z2220,(R u57 Z3001 57),Z3828⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3953 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1604 u91 91) u96 96),Z2411,Z3318⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,(R (R Z1870 u68 68) u116 116),Z2655,Z3525⟩,⟨⟨Z775,Z4125,Z775,Z775⟩,Z2051,Z2834,Z3716⟩,⟨Z1197,(R u37 Z2290 37),(R (R (R Z3076 u28 28) u44 44) u58 58),Z3868⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3971,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2462,Z3351⟩,⟨⟨Z664,(R Z4072 u96 96),Z664,Z664⟩,(R u101 Z1898 101),(R u101 Z2729 101),Z3601⟩,⟨⟨(R u1 Z828 1),(R Z4141 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u121 Z2100 121),(R Z2884 u64 64),Z3755⟩,⟨(R Z1364 u28 28),Z2336,(R u121 Z3142 121),Z3898⟩⟩⟩,⟨⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z1508,Z2365,Z3226⟩,⟨⟨(R u65 Z431 65),(R (R Z4011 u86 86) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1788,(R (R Z2537 u81 81) u114 114),Z3427⟩,⟨⟨(R u7 Z719 7),Z4094,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u101 Z1937 101),Z2769,Z3645⟩,⟨⟨Z1080,Z4161,Z1080,Z1080⟩,Z2181,(R u57 Z2927 57),Z3799⟩⟩,⟨⟨⟨Z264,(R Z3939 u76 76),Z264,Z264⟩,Z1562,Z2386,Z3259⟩,⟨⟨Z512,(R (R Z4044 u91 91) u114 114),Z512,Z512⟩,(R Z1840 u44 44),Z2632,Z3477⟩,⟨⟨Z758,(R Z4111 u124 124),Z758,Z758⟩,Z2023,Z2810,Z3675⟩,⟨(R u7 Z1143 7),Z2251,(R u57 Z3011 57),Z3835⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z3957 u76 76) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1620,Z2430,Z3323⟩,⟨⟨(R Z620 u5 5),Z4060,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u37 Z1876 37),Z2664,Z3550⟩,⟨⟨Z779,Z4129,Z779,Z779⟩,Z2057,Z2841,Z3722⟩,⟨(R Z1205 u20 20),(R u101 Z2304 101),(R u57 Z3110 57),Z3876⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3975,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1712,Z2475,Z3372⟩,⟨⟨Z674,(R (R Z4076 u96 96) u124 124),Z674,Z674⟩,Z1905,(R u101 Z2738 101),Z3609⟩,⟨⟨(R Z938 u20 20),Z4145,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2117,Z2893,Z3759⟩,⟨Z1448,Z2342,(R u121 Z3150 121),(R Z3906 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
