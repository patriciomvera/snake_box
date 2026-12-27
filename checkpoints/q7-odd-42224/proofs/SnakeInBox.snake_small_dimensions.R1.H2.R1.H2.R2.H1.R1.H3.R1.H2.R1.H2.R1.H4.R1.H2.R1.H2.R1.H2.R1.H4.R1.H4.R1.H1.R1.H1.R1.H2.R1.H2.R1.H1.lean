import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13422878792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 15906513101) (lf 110621361578709332567638062)) (node (node (lf 112711552966797) (lf 125355600674856) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 103367511432038939215151174) (lf 2105473)) (node (node (lf 100615985504407) (lf 13893107776) (lf 100615985504407) (lf 100615985504407)) (lf 532533) (lf 69825498701915) (lf 3326257)) (node (node (lf 14966579351) (lf 131956831289446) (lf 14966579351) (lf 14966579351)) (lf 55530505183301) (lf 1071984270166769830) (lf 3457381))) (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 1958095) (lf 9445818464107210014928)) (node (node (lf 2214731785) (lf 131952938975276) (lf 2214731785) (lf 2214731785)) (lf 91882494649641645491159056) (lf 6510288983) (lf 3187075)) (node (node (lf 119307280507029) (lf 15033983072) (lf 119307280507029) (lf 119307280507029)) (lf 33539064438813) (lf 106390194929471084095537184) (lf 3178821)) (node (lf 88521223381137) (lf 125908377247941) (lf 7047258153) (lf 3285391))) (node (node (node (lf 1237127) (lf 126454038577176) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 132506252353737) (lf 958517)) (node (node (lf 1812111379) (lf 1032244) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 119311441666201) (lf 3178765)) (node (node (lf 10404224882845128286226) (lf 13422805064) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823216672799) (lf 7181459491) (lf 3342667)) (node (lf 11476967587) (lf 1646665) (lf 1080992019110461640) (lf 3473785))) (node (node (node (lf 110512261177481) (lf 126454307012636) (lf 110512261177481) (lf 110512261177481)) (lf 6936768500368374268044) (lf 102762974726248130400632900) (lf 13872528069060857757784)) (node (node (lf 46732801187861) (lf 548922) (lf 46732801187861) (lf 46732801187861)) (lf 93696104730988573316399126) (lf 53332555767885) (lf 3522851)) (node (node (lf 8117288054694580748428) (lf 125358553464916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 141300197728433) (lf 1062977070777794724) (lf 3424599)) (node (lf 55528357404677) (lf 647245) (lf 132507057823949) (lf 11274616839)))) (node (node (node (node (lf 1597573) (lf 14227767303) (lf 1597573) (lf 1597573)) (lf 96218610196643) (lf 13758931085) (lf 1974385)) (node (node (lf 918828892453707908) (lf 11543150636) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 122610110881991) (lf 70927023743073)) (node (node (lf 118209782145171) (lf 125357211287616) (lf 118209782145171) (lf 118209782145171)) (lf 532505) (lf 69825364451415) (lf 3506485)) (node (lf 53328528793625) (lf 55531042086981) (lf 7047274597) (lf 3408231))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (lf 92919941079177) (lf 62128917192781) (lf 9445818464106941382832)) (node (node (lf 5436088337) (lf 12885426228) (lf 5436088337) (lf 5436088337)) (lf 106114751783081) (lf 6510288981) (lf 3285391)) (node (node (lf 88520954912905) (lf 16107044931) (lf 88520954912905) (lf 88520954912905)) (lf 106115557073053) (lf 123709622460577) (lf 3211591)) (node (lf 123708011454621) (lf 7822338331541218279556) (lf 62129453998121) (lf 3408241))) (node (node (node (lf 40133852209157) (lf 10469408796) (lf 40133852209157) (lf 40133852209157)) (lf 10994736881380318601250) (lf 8265082710607389065360) (lf 1040503)) (node (node (lf 84672462880915) (lf 13087719478) (lf 84672462880915) (lf 84672462880915)) (lf 3959873587) (lf 123709622395033) (lf 3260687)) (node (node (lf 1286173) (lf 14362992726) (lf 1286173) (lf 1286173)) (lf 106115691372703) (lf 55531981545509) (lf 3244369)) (node (lf 24741763391523) (lf 99135754527527676485877768) (lf 7449960491) (lf 3219847))) (node (node (node (lf 7379454313395251101828) (lf 11274715176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707709976289488437388) (lf 102762974726246480931749908) (lf 1941725)) (node (node (lf 117108525670547) (lf 1695802) (lf 117108525670547) (lf 117108525670547)) (lf 12752183446) (lf 12839366271999406604316) (lf 3227943)) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9445602264933595480224) (lf 61029942616135) (lf 3359067)) (node (lf 125905424130211) (lf 1679555) (lf 15906676909) (lf 425991)))) (node (node (node (node (lf 1597587) (lf 15033491552) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 8707854109071898083468) (lf 70926084202577)) (node (node (lf 1433745) (lf 13087637548) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 122060287959190) (lf 8657969217)) (node (node (lf 7896026205551422750854) (lf 13422362691) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11584834534455804051482) (lf 123160269275294) (lf 3359035)) (node (lf 53328528744465) (lf 97926090784102505085681668) (lf 62129454243913) (lf 3539303))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (lf 128104984289445) (lf 62128917192721) (lf 974931)) (node (node (lf 10805715081) (lf 647220) (lf 10805715081) (lf 10805715081)) (lf 97318390276241) (lf 53332287234073) (lf 3391749)) (node (node (lf 972865490711134356) (lf 13422420040) (lf 972865490711134356) (lf 972865490711134356)) (lf 105565801250972) (lf 9445746397716005126304) (lf 3424585)) (node (lf 123708011454609) (lf 56630687899719) (lf 128108608659625) (lf 3359091))) (node (node (node (lf 40134926082057) (lf 13087506460) (lf 40134926082057) (lf 40134926082057)) (lf 59926672416805) (lf 6107603027) (lf 8523800679)) (node (node (lf 46731190509587) (lf 116560447045686) (lf 46731190509587) (lf 46731190509587)) (lf 29140480991253) (lf 1008925627771322520) (lf 3227927)) (node (node (lf 51131384602653) (lf 15435874383) (lf 51131384602653) (lf 51131384602653)) (lf 35738356162593) (lf 107598678058756990325784612) (lf 3375445)) (node (lf 55528894275619) (lf 119310502109321) (lf 62129722712109) (lf 3408255))) (node (node (node (lf 42334217805837) (lf 11274838056) (lf 42334217805837) (lf 42334217805837)) (lf 7449485359) (lf 121510330671253) (lf 140753327849660)) (node (node (lf 117108525670533) (lf 15301640250) (lf 117108525670533) (lf 117108525670533)) (lf 3691421721) (lf 15101305037) (lf 3522857)) (node (node (lf 6375596059) (lf 14362329174) (lf 6375596059) (lf 6375596059)) (lf 565315) (lf 108203214755541699262988326) (lf 3375457)) (node (lf 125905424130181) (lf 6241787981) (lf 62129856929895) (lf 475143)))) (node (node (node (node (lf 2483200005) (lf 16107044871) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 909391) (lf 111225898279995991730552880)) (node (node (lf 1695903) (lf 116559775957036) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 53332287348821) (lf 17248952513)) (node (node (lf 1677893641) (lf 14227767363) (lf 1677893641) (lf 1677893641)) (lf 35738222026805) (lf 53332690051105) (lf 3277119)) (node (lf 106113677910173) (lf 112713432342661) (lf 7584161893) (lf 3195245))) (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (lf 1044931881915957384) (lf 123709085556937) (lf 679987)) (node (node (lf 14027071633) (lf 15033172020) (lf 14027071633) (lf 14027071633)) (lf 106114751733905) (lf 119311441764553) (lf 3522821)) (node (node (lf 1269787) (lf 123158724870216) (lf 1269787) (lf 1269787)) (lf 69823216705591) (lf 7181475939) (lf 3195211)) (node (lf 1335331) (lf 127008023060679) (lf 132506789388489) (lf 3375481))) (node (node (node (lf 110511187370117) (lf 116558702215196) (lf 110511187370117) (lf 110511187370117)) (lf 90673421238059478307651620) (lf 102157552558725185994768402) (lf 7986798647)) (node (node (lf 46731190542357) (lf 126456051843126) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 1810525) (lf 3522845)) (node (node (lf 85837127663781805736230924) (lf 1032271) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 141300197744829) (lf 129757943210180) (lf 3490133)) (node (lf 55528894308389) (lf 8560226109437932765320) (lf 62129722466349) (lf 3539327))) (node (node (node (lf 95118293082253) (lf 13892911144) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 118761551593620) (lf 14093889002893308969022)) (node (node (lf 47830433718291) (lf 12885450816) (lf 47830433718291) (lf 47830433718291)) (lf 450601) (lf 14832803997) (lf 3522861)) (node (node (lf 14966595743) (lf 15033417824) (lf 14966595743) (lf 14966595743)) (lf 1614019) (lf 130857454854342) (lf 3514795)) (node (lf 1368103) (lf 7315628109) (lf 69826572574767) (lf 1597447))))) (node (node (node (node (node (lf 1106053) (lf 647175) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 14027432077) (lf 132507192058031)) (node (node (lf 774704907479523460) (lf 126455112319016) (lf 774704907479523460) (lf 774704907479523460)) (lf 11745452199) (lf 103367511432038939215151126) (lf 8658083953)) (node (node (lf 118208171548823) (lf 116561118134336) (lf 118208171548823) (lf 118208171548823)) (lf 434217) (lf 69825498701911) (lf 3375413)) (node (node (lf 14966841503) (lf 15436071014) (lf 14966841503) (lf 14966841503)) (lf 55531042054213) (lf 130857387475110) (lf 3506533))) (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (lf 2751782921) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 3288473609) (lf 11543756844) (lf 3288473609) (lf 3288473609)) (lf 97318524526761) (lf 5973401673) (lf 3195139)) (node (node (lf 88520954929289) (lf 15302418532) (lf 88520954929289) (lf 88520954929289)) (lf 35738221977645) (lf 106390194929471083827036192) (lf 3195205)) (node (lf 106113677893785) (lf 117111747289221) (lf 57731139051561) (lf 3309935))) (node (node (node (lf 1368199) (lf 131951596797976) (lf 1368199) (lf 1368199)) (lf 58827831877675) (lf 123709085524113) (lf 7852564565)) (node (node (lf 5570207763) (lf 12214288438) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 123709622493385) (lf 3162383)) (node (node (lf 10404368998033204142098) (lf 14227767375) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 96111964126363120197550110) (lf 1876069) (lf 3457357)) (node (lf 11476983971) (lf 44535120453701) (lf 1049465172316979368) (lf 3506553))) (node (node (node (lf 110512261243017) (lf 131951865233436) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486564) (lf 102762089264516544363790356) (lf 2105581)) (node (node (lf 46732801122309) (lf 1597498) (lf 46732801122309) (lf 46732801122309)) (lf 105015642742935) (lf 53332555767837) (lf 3178789)) (node (node (lf 8117414157133615939732) (lf 126458065109076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 869299194305052832) (lf 1892455) (lf 3473751)) (node (lf 55528894275589) (lf 745549) (lf 16175177933) (lf 11275395112)))) (node (node (node (node (lf 1204359) (lf 14228185172) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 15906611405) (lf 70926084202605)) (node (node (lf 647215) (lf 100067101294636) (lf 647215) (lf 647215)) (lf 16040452263) (lf 122609976533143) (lf 70927023743041)) (node (node (lf 118209782210711) (lf 126456722931776) (lf 118209782210711) (lf 118209782210711)) (lf 335897) (lf 69825364418591) (lf 3522869)) (node (lf 53328528777241) (lf 46734412128261) (lf 57731273498697) (lf 3424615))) (node (node (node (lf 13221601413) (lf 10201022488) (lf 13221601413) (lf 13221601413)) (lf 128104447402149) (lf 62128917192777) (lf 9445818463007429755056)) (node (node (lf 5436219409) (lf 548916) (lf 5436219409) (lf 5436219409)) (lf 132503030849705) (lf 5973385289) (lf 3293443)) (node (node (lf 119307280490633) (lf 16107724912) (lf 119307280490633) (lf 119307280490633)) (lf 12953559213) (lf 9445746397716005191888) (lf 3227975)) (node (lf 106113677861009) (lf 8412634141899923931268) (lf 7047028777) (lf 3441009))) (node (node (node (lf 40134925950981) (lf 100066027552796) (lf 40134925950981) (lf 40134925950981)) (lf 11678351531) (lf 8855378520966094717072) (lf 974951)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 1008925627905638600) (lf 3293455)) (node (node (lf 18143888236565) (lf 15034081376) (lf 18143888236565) (lf 18143888236565)) (lf 105565935485086) (lf 107598678076773038304280644) (lf 3342673)) (node (lf 55528088969251) (lf 99135754527527676485861384) (lf 13355938164705535475754) (lf 3416479))) (node (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 102762974726248130400518164) (lf 1941693)) (node (node (lf 86321931657349) (lf 14227767354) (lf 86321931657349) (lf 86321931657349)) (lf 12282282134) (lf 123709890928845) (lf 3309863)) (node (node (lf 4228128799) (lf 125358687682646) (lf 4228128799) (lf 4228128799)) (lf 1153027620231053472) (lf 61029808365639) (lf 3277149)) (node (lf 125905692565667) (lf 13826097346) (lf 15906480301) (lf 1105972)))) (node (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (lf 127005875314855) (lf 663631) (lf 62129856716849)) (node (node (lf 1302663) (lf 109962706092076) (lf 1302663) (lf 1302663)) (lf 26941189365801) (lf 118761685827734) (lf 8657838145)) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (lf 11584825526706189451290) (lf 122609909481630) (lf 3440955)) (node (lf 87045020344130017658339344) (lf 97926681079912863791333380) (lf 62129454243881) (lf 3359083))) (node (node (node (lf 7231862348606289805445) (lf 109961363914776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 792726454291169416) (lf 101553310987325458780586000) (lf 974899)) (node (node (lf 11879456905) (lf 1695796) (lf 11879456905) (lf 11879456905)) (lf 132503030833321) (lf 6510288921) (lf 3416479)) (node (node (lf 972861642219094152) (lf 13893173320) (lf 972861642219094152) (lf 972861642219094152)) (lf 1564735) (lf 9445746397715736690848) (lf 3457353)) (node (lf 7084274890716363292816) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3391859))) (node (node (node (lf 79790579942186610048679940) (lf 109961632350236) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 59927477755949) (lf 5704933395) (lf 8523800663)) (node (node (lf 46732801122323) (lf 117659958689846) (lf 46732801122323) (lf 46732801122323)) (lf 3557072917) (lf 6376104027) (lf 3195163)) (node (node (lf 51131384569877) (lf 15436734566) (lf 51131384569877) (lf 51131384569877)) (lf 96718788228421268288176160) (lf 107598678076773038304034852) (lf 3391829)) (node (lf 29140078370853) (lf 128107668971721) (lf 59930565189677) (lf 3441023))) (node (node (node (lf 9887797112474236461060) (lf 13087604776) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468971) (lf 120960776315076) (lf 70927023726687)) (node (node (lf 702645114753925252) (lf 15435874362) (lf 702645114753925252) (lf 702645114753925252)) (lf 450613) (lf 15101304989) (lf 3195179)) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (lf 581699) (lf 108203214782563847118569510) (lf 3408225)) (node (lf 125905692565637) (lf 6241755205) (lf 69826572574827) (lf 1105978)))) (node (node (node (node (lf 4630683653) (lf 16107233392) (lf 4630683653) (lf 4630683653)) (lf 6715398561535624495238) (lf 1712335) (lf 111225898279994892218925104)) (node (node (lf 1695919) (lf 117659287601196) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 48934106603593) (lf 17248821441)) (node (node (lf 2214797321) (lf 14228676692) (lf 2214797321) (lf 2214797321)) (lf 35738222026781) (lf 53332690018385) (lf 3350935)) (node (lf 106113677910169) (lf 125908377215173) (lf 62129454227529) (lf 3309933))) (node (node (node (lf 319495) (lf 117657945423896) (lf 319495) (lf 319495)) (lf 1044931881915941000) (lf 132505178579145) (lf 13651122103079349665842)) (node (node (lf 14027202705) (lf 15301640244) (lf 14027202705) (lf 14027202705)) (lf 132504104607913) (lf 119311441764505) (lf 3547567)) (node (node (lf 32437673631771) (lf 125357748158536) (lf 32437673631771) (lf 32437673631771)) (lf 69823216705583) (lf 6778806307) (lf 3244363)) (node (lf 2617548835) (lf 7896134315035445444742) (lf 132506789388457) (lf 3408249))) (node (node (node (lf 110512261111941) (lf 117658213859356) (lf 110512261111941) (lf 110512261111941)) (lf 90673421184014633310388236) (lf 1744981) (lf 958569)) (node (node (lf 46732801155093) (lf 131953610063926) (lf 46732801155093) (lf 46732801155093)) (lf 3691405335) (lf 53332555817045) (lf 3178785)) (node (node (lf 103914654638229) (lf 1695870) (lf 103914654638229) (lf 103914654638229)) (lf 141300197744817) (lf 129757943210148) (lf 3539285)) (node (lf 55528088969221) (lf 8560262138234951729288) (lf 59930162339885) (lf 10200743943))) (node (node (node (lf 112710479126669) (lf 116559507521576) (lf 112710479126669) (lf 112710479126669)) (lf 91277957943850287122169894) (lf 120960574849172) (lf 14093889002893308837950)) (node (node (lf 84022336846697872777953286) (lf 13087801408) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 450585) (lf 14832738461) (lf 3522863)) (node (node (lf 10671579287) (lf 126459138850916) (lf 10671579287) (lf 10671579287)) (lf 1630403) (lf 130857454854310) (lf 3375461)) (node (lf 56627600613411) (lf 100344827939109294114897932) (lf 69826438324327) (lf 1105987))))) (node (node (node (node (node (lf 1204357) (lf 1105999) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 14832738501) (lf 131957436039342)) (node (node (lf 918820095555379332) (lf 131952670539816) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226795) (lf 103367511405016791359471638) (lf 8658083937)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 434201) (lf 53332690001951) (lf 3391797)) (node (node (lf 1318945) (lf 16107159664) (lf 1318945) (lf 1318945)) (lf 46734143692805) (lf 1908841) (lf 3539301))) (node (node (node (lf 13221568645) (lf 94568200896536) (lf 13221568645) (lf 13221568645)) (lf 89464347790445215167578120) (lf 53331750395977) (lf 8892402629997261095088)) (node (node (lf 5435957257) (lf 12214255668) (lf 5435957257) (lf 5435957257)) (lf 106114751783085) (lf 5973401625) (lf 3227907)) (node (node (lf 119307817394327) (lf 15435874371) (lf 119307817394327) (lf 119307817394327)) (lf 35738221977629) (lf 106390194929469984315408416) (lf 3227973)) (node (lf 123705863938201) (lf 125907840311429) (lf 7584161865) (lf 3342703))) (node (node (node (lf 1630343) (lf 10201579544) (lf 1630343) (lf 1630343)) (lf 58827831861283) (lf 132505178546321) (lf 7852564533)) (node (node (lf 10134659219) (lf 105565330604086) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 123709622493337) (lf 3211535)) (node (node (lf 10604478619) (lf 14228774996) (lf 10604478619) (lf 10604478619)) (lf 96114251527134608588390430) (lf 57731139264581) (lf 3178833)) (node (lf 93469629776035) (lf 99135754527527676485877828) (lf 1080992019110232232) (lf 3539321))) (node (node (node (lf 6198790635083801870468) (lf 10470015004) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709976289488486540) (lf 102762974726248130400632852) (lf 2105565)) (node (node (lf 86321931657363) (lf 13422362682) (lf 86321931657363) (lf 86321931657363)) (lf 104465886920854) (lf 53332555702301) (lf 3309861)) (node (node (lf 8117414157133615939724) (lf 131955623329876) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1153027620231151792) (lf 61029942616163) (lf 3490135)) (node (lf 88253503491431971867082756) (lf 876623) (lf 16175177901) (lf 11543085063)))) (node (node (node (node (lf 1335431) (lf 14362001415) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 14832738445) (lf 62129856946257)) (node (node (lf 9961593105864873607174) (lf 11543199788) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 122060287959238) (lf 70927023611969)) (node (node (lf 6715326495144419672198) (lf 131954281152576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11511056562061215858712) (lf 105785658223678075989245982) (lf 3359031)) (node (lf 53328528777233) (lf 55530505150469) (lf 57731273498665) (lf 3457383))) (node (node (node (lf 11074183301) (lf 105563317338136) (lf 11074183301) (lf 11074183301)) (lf 97318121824393) (lf 53331750363153) (lf 958563)) (node (node (lf 82209907429036952849055752) (lf 1597492) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607919) (lf 5973385241) (lf 3326211)) (node (node (lf 720660063086346376) (lf 1032259) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953559197) (lf 8302034753247350751392) (lf 3293511)) (node (lf 123705863905425) (lf 8412670172895966150788) (lf 132506789404901) (lf 3457393))) (node (node (node (lf 40133852274697) (lf 10469457948) (lf 40133852274697) (lf 40133852274697)) (lf 11678343330) (lf 8855446076609906966672) (lf 974935)) (node (node (lf 46730922074131) (lf 12214460470) (lf 46730922074131) (lf 46730922074131)) (lf 3959840803) (lf 1008925627905638552) (lf 3326223)) (node (node (lf 51129505521691) (lf 15301640271) (lf 51129505521691) (lf 51129505521691)) (lf 105015575691422) (lf 107598678076773038304280612) (lf 3227987)) (node (lf 29140078338083) (lf 128107668906183) (lf 1941613) (lf 3359103))) (node (node (node (lf 24740957921293) (lf 11274764328) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 121510599237829) (lf 1810621)) (node (node (lf 117108525703317) (lf 14362001466) (lf 117108525703317) (lf 117108525703317)) (lf 104465886920854) (lf 15101305045) (lf 3326247)) (node (node (lf 6375612447) (lf 126458199326806) (lf 6375612447) (lf 6375612447)) (lf 1153027620096835744) (lf 108203214782563847118798918) (lf 3318163)) (node (lf 95119098552453) (lf 1679437) (lf 1080994217999302828) (lf 12214255623)))) (node (node (node (node (lf 873787397950718084) (lf 15435874311) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059360931) (lf 647239) (lf 111225898279995991999184976)) (node (node (lf 1433735) (lf 11543371820) (lf 1433735) (lf 1433735)) (lf 62125695688749) (lf 122060220711062) (lf 70926084087873)) (node (node (lf 2214797335) (lf 647235) (lf 2214797335) (lf 2214797335)) (lf 11584834533905444192282) (lf 1843297) (lf 3522875)) (node (lf 87046201075363972919787536) (lf 117111747322053) (lf 7047274569) (lf 3441003))) (node (node (node (lf 1105927) (lf 10201194520) (lf 1105927) (lf 1105927)) (lf 1044931881915957412) (lf 101553901283135817486237712) (lf 811091)) (node (node (lf 14026940553) (lf 14227767348) (lf 14026940553) (lf 14026940553)) (lf 106114751766673) (lf 5973286937) (lf 3482023)) (node (node (lf 972865490711134344) (lf 116561655005256) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823350956091) (lf 9445746396616225063072) (lf 3490121)) (node (lf 8264866511433774596240) (lf 98531217785703672605851654) (lf 132506789404841) (lf 3506547))) (node (node (node (lf 92918464454789) (lf 10469629980) (lf 92918464454789) (lf 92918464454789)) (lf 59927477723173) (lf 6107619411) (lf 8523800631)) (node (node (lf 15944596496389) (lf 123157516910646) (lf 15944596496389) (lf 15944596496389)) (lf 33538661720085) (lf 6376087579) (lf 3244315)) (node (node (lf 85835946946058649289785356) (lf 16107044943) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115691421873) (lf 130307766132901) (lf 3424597)) (node (lf 24741763391493) (lf 8560262142083443769540) (lf 62129722662989) (lf 3473791))) (node (node (node (lf 86321394720901) (lf 109962437656616) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 990910679573102740) (lf 70927023726655)) (node (node (lf 954848892909928580) (lf 16107044922) (lf 954848892909928580) (lf 954848892909928580)) (lf 4362526745) (lf 14832804045) (lf 3309867)) (node (node (lf 10805829783) (lf 126458870415456) (lf 10805829783) (lf 10805829783)) (lf 680003) (lf 128108608413863) (lf 3440993)) (node (lf 774711505958748292) (lf 7315497029) (lf 69826572574823) (lf 12885426183)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1032199) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8486285992611741450374) (lf 1695943) (lf 141303419363561)) (node (node (lf 927837191354318982) (lf 123156845821996) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672337) (lf 5973401685) (lf 141303419248833)) (node (node (lf 88520954929301) (lf 14362001475) (lf 88520954929301) (lf 88520954929301)) (lf 33539064504365) (lf 53332689952801) (lf 3440961)) (node (lf 123705863954585) (lf 117111478853765) (lf 62129454227497) (lf 3211631))) (node (node (node (lf 581639) (lf 123155503644696) (lf 581639) (lf 581639)) (lf 1400875) (lf 132506252353741) (lf 958565)) (node (node (lf 7674638256168252833928) (lf 15435874356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 123709622509769) (lf 3383707)) (node (node (lf 32437539397651) (lf 126457259802696) (lf 32437539397651) (lf 32437539397651)) (lf 69823216705567) (lf 7181492323) (lf 3260747)) (node (lf 87650737709102135901454371) (lf 8486430125394151096454) (lf 128108474212521) (lf 3424633))) (node (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 90673421238059478307602444) (lf 46734814781461) (lf 1056873)) (node (node (lf 29139004465157) (lf 12214845494) (lf 29139004465157) (lf 29139004465157)) (lf 4228309031) (lf 53332555816989) (lf 3277089)) (node (node (lf 103914386137229) (lf 117661971955796) (lf 103914386137229) (lf 103914386137229)) (lf 141300197744801) (lf 127558718357668) (lf 3359063)) (node (lf 29140078338053) (lf 8560262142083443769480) (lf 13429720636300764741676) (lf 10201653272))) (node (node (node (lf 112711552868493) (lf 117659019165736) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 1761367) (lf 14093889002892771967038)) (node (node (lf 100615582834835) (lf 109964048269376) (lf 100615582834835) (lf 100615582834835)) (lf 4362510377) (lf 1826911) (lf 3178801)) (node (node (lf 14966579355) (lf 131956697071716) (lf 14966579355) (lf 14966579355)) (lf 1613893) (lf 1071984270166769830) (lf 3391845)) (node (lf 56628003282983) (lf 14027432133) (lf 69826438291503) (lf 1597575))))) (node (node (node (node (node (lf 1335429) (lf 1695879) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 15906480325) (lf 131407076245678)) (node (node (lf 918828891648401540) (lf 11275321384) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452267) (lf 103367511432038939215052822) (lf 8658083905)) (node (node (lf 100615985488019) (lf 123158187999296) (lf 100615985488019) (lf 100615985488019)) (lf 532521) (lf 69825498701855) (lf 3473717)) (node (lf 53328528793629) (lf 55530236715013) (lf 62129454243941) (lf 3359079))) (node (node (node (lf 10000375941) (lf 10200973336) (lf 10000375941) (lf 10000375941)) (lf 97318121824421) (lf 62127843418185) (lf 9445818464107209818288)) (node (node (lf 3288604689) (lf 475188) (lf 3288604689) (lf 3288604689)) (lf 132503030849709) (lf 53332287332425) (lf 3252619)) (node (node (lf 119307280507017) (lf 15436636262) (lf 119307280507017) (lf 119307280507017)) (lf 33538661785629) (lf 141302345441489) (lf 3162439)) (node (lf 106113677893777) (lf 125908377182341) (lf 7584161833) (lf 3375473))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 132506252353681) (lf 7852433461)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 119311307448473) (lf 3244303)) (node (node (lf 10604470418) (lf 14362001487) (lf 10604470418) (lf 10604470418)) (lf 106115691372719) (lf 57731139264549) (lf 3211601)) (node (lf 1351717) (lf 99135754527523827993837576) (lf 7449976939) (lf 3187075))) (node (node (node (lf 7379382255801213173892) (lf 94569274638376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709974640019669132) (lf 102762974708232082422267924) (lf 2105533)) (node (node (lf 117108257235091) (lf 647226) (lf 117108257235091) (lf 117108257235091)) (lf 12752183462) (lf 51132995575837) (lf 3211559)) (node (node (lf 8117414155484147122316) (lf 14228111444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1153027620231151776) (lf 57731273482311) (lf 3539287)) (node (lf 95119098552483) (lf 12175328519692063703106) (lf 15906676941) (lf 11543830572)))) (node (node (node (node (lf 1335443) (lf 14362402902) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 15906480269) (lf 62129856913489)) (node (node (lf 1302673) (lf 105564659515436) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 999917878962077846) (lf 8657969249)) (node (node (lf 7895918115861830975622) (lf 12885934144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11584834534455804051498) (lf 123710025162911) (lf 3227961)) (node (lf 53330676293661) (lf 55531042021381) (lf 7584161895) (lf 3506535))) (node (node (node (lf 13221666949) (lf 10201096216) (lf 13221666949) (lf 13221666949)) (lf 128104984289447) (lf 62127843385361) (lf 958547)) (node (node (lf 14026940557) (lf 13422362676) (lf 14026940557) (lf 14026940557)) (lf 106114751766697) (lf 6510288969) (lf 3350935)) (node (node (lf 7969714099905612644488) (lf 1597566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12684992669) (lf 9445746397716005191840) (lf 3342663)) (node (lf 123708011454617) (lf 1630279) (lf 128108608659657) (lf 3482023))) (node (node (node (lf 40134926016521) (lf 105563585773596) (lf 40134926016521) (lf 40134926016521)) (lf 1417261) (lf 5839167571) (lf 974903)) (node (node (lf 29139004465171) (lf 13893025846) (lf 29139004465171) (lf 29139004465171)) (lf 3959840787) (lf 1008925627905540248) (lf 3490065)) (node (node (lf 33537319477269) (lf 15302516836) (lf 33537319477269) (lf 33537319477269)) (lf 1581121) (lf 107598382910851810972958756) (lf 3277139)) (node (lf 55528357404707) (lf 128107132035269) (lf 62129722712165) (lf 3383707))) (node (node (node (lf 24740957888517) (lf 105564391079976) (lf 24740957888517) (lf 24740957888517)) (lf 4228259887) (lf 121510599237781) (lf 17248919741)) (node (node (lf 117108257235077) (lf 15033172026) (lf 117108257235077) (lf 117108257235077)) (lf 4362526773) (lf 123709890928797) (lf 3375401)) (node (node (lf 4228112411) (lf 131955757547606) (lf 4228112411) (lf 4228112411)) (lf 1597507) (lf 108203214782563847118798886) (lf 3342687)) (node (lf 125905692598437) (lf 5436448837) (lf 1957999) (lf 12214919222)))) (node (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 778319) (lf 111225898279995991999184944)) (node (node (lf 1433759) (lf 13892943916) (lf 1433759) (lf 1433759)) (lf 26941055115281) (lf 1777753) (lf 17248952545)) (node (node (lf 2214797333) (lf 1597519) (lf 2214797333) (lf 2214797333)) (lf 1548349) (lf 53332690051153) (lf 3244351)) (node (lf 88521357631641) (lf 125907840344261) (lf 7047274537) (lf 3457387))) (node (node (node (lf 73735) (lf 13892780056) (lf 73735) (lf 73735)) (lf 1044928033423917192) (lf 101553901350691461298487312) (lf 811059)) (node (node (lf 11879587985) (lf 14362001460) (lf 11879587985) (lf 11879587985)) (lf 132504104607917) (lf 123709622509781) (lf 3514795)) (node (node (lf 972865490711117960) (lf 117661166649416) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823350956063) (lf 6913040483) (lf 3162443)) (node (lf 8265006124671624773776) (lf 98531217821735768159698950) (lf 128108608430249) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 13892812828) (lf 92919001325701) (lf 92919001325701)) (lf 59926403915789) (lf 5839151123) (lf 7986798679)) (node (node (lf 29139004497941) (lf 125356540198966) (lf 29139004497941) (lf 29139004497941)) (lf 93091568025196665124454420) (lf 12765570287955625000986) (lf 3440925)) (node (node (lf 85837127663781805736280084) (lf 16107823216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691421857) (lf 128108474179749) (lf 3473749)) (node (lf 55528357437477) (lf 7969930299079227113608) (lf 62129722662957) (lf 3506559))) (node (node (node (lf 112709673787525) (lf 11274936360) (lf 112709673787525) (lf 112709673787525)) (lf 7449468967) (lf 120960776315028) (lf 14093889002893308969054)) (node (node (lf 1237015) (lf 1032250) (lf 1237015) (lf 1237015)) (lf 532535) (lf 121510330736797) (lf 3391789)) (node (node (lf 12819112095) (lf 131956428636256) (lf 12819112095) (lf 12819112095)) (lf 811075) (lf 131407143297191) (lf 3490145)) (node (lf 1026915284114751620) (lf 5167947789) (lf 62129856897071) (lf 12886007872)))) (node (node (node (node (lf 9463472261) (lf 1106046) (lf 9463472261) (lf 9463472261)) (lf 8486322024707295297670) (lf 1827023) (lf 141303419314385)) (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (lf 91880723694654925561987088) (lf 53332287348809) (lf 141303352131776)) (node (node (lf 84122774184073) (lf 14362894422) (lf 84122774184073) (lf 84122774184073)) (lf 33539064504349) (lf 106390194929471084095537232) (lf 3547567)) (node (lf 123708011454623) (lf 125907571875973) (lf 7047258185) (lf 3244399))) (node (node (node (lf 1122439) (lf 125354526933016) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 123709085556881) (lf 958549)) (node (node (lf 1204243) (lf 16107044916) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 123709622509721) (lf 3227913)) (node (node (lf 50031738724379) (lf 131954818023496) (lf 50031738724379) (lf 50031738724379)) (lf 69823216672815) (lf 6913024035) (lf 3293515)) (node (lf 11208532131) (lf 8486466157489704943750) (lf 132506789159081) (lf 3449251))) (node (node (node (lf 110511187435657) (lf 125354795368476) (lf 110511187435657) (lf 110511187435657)) (lf 103915460010125) (lf 51132995510293) (lf 1056857)) (node (node (lf 46731190509573) (lf 12885426234) (lf 46731190509573) (lf 46731190509573)) (lf 4228309015) (lf 51133398294557) (lf 3359011)) (node (node (lf 121508719730837) (lf 123159530176596) (lf 121508719730837) (lf 121508719730837)) (lf 106115557105825) (lf 129757741613220) (lf 3408215)) (node (lf 55528894341157) (lf 8560262142083443753096) (lf 16175177957) (lf 10470088732))) (node (node (node (lf 95118293049477) (lf 123156577386536) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 52232775721031) (lf 14093884494345342271550)) (node (node (lf 118207768879251) (lf 12885549120) (lf 118207768879251) (lf 118207768879251)) (lf 4362510361) (lf 53332690034775) (lf 3309873)) (node (node (lf 12819095703) (lf 15301853284) (lf 12819095703) (lf 12819095703)) (lf 46734412161093) (lf 127558852591782) (lf 3424613)) (node (lf 56628540153895) (lf 14832771277) (lf 110620845065368920025317422) (lf 13422362631))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199c47b892f12b60fac35b8319063a243c451808102d2068c37bc30510891ade21c86650cce198c47b892f12b60fac35b86990ea51ade340849d0c9a191c161881f125e2614180890f06060bcc182888711ba21140d1816902c601ac204808102722abc451897f03be16642eb86610f721eec35e86b30e221bdc188825d06660a441b14439925e256c1f584390196038406d8865108a264c3a986b5865a068c338840f02d110e647b892f12b60fac556849d0c9a191c16186b70b9a178c33485e70bd626144bf88a30b32077c16b87050e0e1acc35a87bb0f0219842a986910d1e0c141c1890f12f2211421c89408d6f24bc4ad83eb06060c04443890f0d6e25fc4cf85850b32167c4c2894108761d6615d862a8d6f23dc161892f12b60fac5568301121e0c1442282f311ba0c0c443844f093a1934323881f155e0df41cb83fd080a119c4a087510eb2151c35e86b70eba1c2416b81c70ab616ec2d8898513061a3c1d88979090206bc27e8530933f23dc161892f12b60fac5568301121e0c1442282f311ba0c0c443844f093a1934323899f08ce1d443ac86bd0d6e1ec4384863b05ae14dc0e381df1306228c109832b055e0bac1b68aa9824608ca4cfc8f7058624bc4ad83eb155a0c044878305108a0c0c443844f093a19343238aa90cc20e0c4a0899f12f21a3c4c2843b05762ac62df862a933f267c21cc1af08712abe2af855903d208ac0f882eb01fa005221cc4c908712ab64ad892f062e0c7c18e88651146264c555c5eb0ce12aa61be87b90f761af435987b10e0a18ec16b81c70a92157c4bf4aa78d361d4e180890e891724bc4ad848b07d5151e32088f7058624bc4ad83eb0ea21d4c3ac86bd0d661adc3d887bb0e1218ec33082d70b0a151c0e3897f0bce156a552c399004e104239ec20b05cd1aa61f386a90e792a8e0408268849b0e5425c847283870a0c0e1824c954305ec0a34a918b622a4254fca9503e208dc2ad855d080e00941d44a7d820a0baa39bc5b104691b0653e840507d501ce214843107ce01cc39b87c70d812a763e7875c953706ac15c836a8e331b243d08718953307c411b4a978b5e27da54ac1f1074e1572549c10101392a460f4855a90af215c42883ea85570aac04e4a8f81de11e2546c059073a0f6a245c9a3151904be013802b025e122c1eb4a8d872a11ca545c2bf055a0272544c4470a652a1e05b828101391a86350873707cd2a160828a40950718f429b854c950310c430d4a7f877e16dc1dd4a7d8ce2178c1f54a7b82fa144253cc44f090529de29b86510add18ce319867a94eb0a2c14082388eab1efc3aa4a63855e298a51dc1af147529ce144823894e317d430a4a6f8e720f9a536c8c3063a222a535c2f311a529a638582d694cf223c18e88de94cb24242cc890c94c7079c1194a618a0619ea52fc3011091297619982e8887310e429a4a5b8882132429a4a598632213252bc239037e08ea52ac20f0139294e155823894a303b4527c4f908ed27064e082d69487290c45a8643117529360f4823694970bcc4354a0d86562832524c5e50ce1291e17b8828940f0acc5034a45842608da521c6450c8e258218dc31b114d29061dc8492947f0bdc4524a3d8bbe156a51dc69b06d928e617988c4946f082c1194a358a6e16242a84a3385e6232a518c2f311ad28be00a8a2d86f20dec1ed4a2b85e62342514c9a70aa1289e18f88ee944b0bcc4614a2385e6235250cc20f1431288610582e4943f09fc50ec1770139286e10582ea94330d1c17246d98552083c11c46bb8d761b624cdc99b0ef9285e154809c942b1ea4509c7cb0ef9284611d8239037e07da507c3dd07b60ff41d64a0d934619c2505c49d089e119a504c6851089281e2f2862a940b0ee42bf446b89c612a42354a03898e04d2500c1ef13e91b4e3e486d293af275c3a949ff93fe0abc159890c93ff223c15d88a093fb136423949fb8d3619c24fcc4c701ce04ca4fbc39b0ab91bce3e486f293eb17a42ad49f393421eea48dc91b002927c622786430c7527be22083dc93db131c1ed477f8f7e1dfa471c8e30fe600524f5c39b13d316f42ac49e78d3614d24f2c2bb0c45278e15d862893c319dc4efc7cd0ee1277619c867a93b702341f386c50f921ce24ecc2e705d605fc08747778ef21dda4ebc7cb0ee5275630b867713a71f343d349d18c8222ba3c5c7bf0f151f363e787cc939f1efc3e949cd8f7e1ef24e5c5b10af527264d787b8938f120c4e2c7d30ec31efc3b049c38bbe0e842ac44a5894a24da385c6bb0e1527064d98708937f039c23b49bd8f6218ea4ddc19b013926e615d819b06d51b3639786af811a1abc36649b78386087a4dac37d08cd26ce35b8758936309a413281c1049926be3e787868e1b1f3c38649ad802a087406282ea8e3b1ef43df871c935705640ab806f027a04ec4d4c001011a1a8c3e486c48d4f0004352c6a70d49269e38389a58f5e1e024d1c4f507d526863e58752933f13c41f5499d80020f9c35287b70e75266e3e587ba93331eec4cbc7cb0e091bf636187c70df926562da82130471118e231862f08d5264e27d83ea9323080c2fb856e931f137427f8520931b263425084af126d26364b484a31271262e25084b3107526264ae84a112bd261e1cd847285eb0bd44bd858f12f90bd62cc858913010bbe17782f5104d) (q (ReplayFast.packedGroup 6 0x1b2e3cb85ca89af1da426b44598e9a1162363c74f08b10fee3a183fa87cf1cfc1f3427b8df609ea0dec6e103791b0e36f81bc815b1b3c056408d8d96023235cc6c301191ac6363808c803b1ae400e46ab8d620072000c6ab00011ab6356800093570c844d54af3893e2cca559c041161926b600889ac8f63190c3d84073882601ca097c01f025d2a7e0048a9e945b190c559473988321ce2360c3790d81283e5168a0e88bb18bc22e4ab98c862ae2577c63d15dd1ad627d86b488d718fc23549918cb22642546c5bf15e51c660d78718950f131c5464a838b122a0a53fc37b14fd282e31f8a0a946b18f451a42058076081207dc03901f5081e01d820688b30dd422c46018832180221ac41308690e4e1b883928bff10642ff450d882e14321c8c3710721014e01b8052876f00f41db43b5807a0ed21d9c03d076510ce2098432886f104c21b49b788422a1a1d4c379075101a601f806880cb00fc0324067807e019a225c41b0895112620d8448889b106c226410f8082043a088c04102210436020810c85070a0c4db421d8086087210dc0430435087e021821e93132c9c4c44511883e14421d5c3790755181621086048a27107c28943bf86f60efa1ddc37b0775181e2108606877b0dec1de4a7b883e29ea5a8c5f50a6e15ba5a7c05d16152b4e1dc857894b70ee456946c98d92023238cc69d14b50d0e38c83428d471a8c0004b4d80aa08ca4e7c383078d1ef63de89cf0cf12d2e2d085a712f91c5638f87148e231f3c3884a1f816e287a4dec6370a991e7608482e88dab165433046a58f9e26f20a1c14300021a9436a473987ce17fc39c87c90f392d263e687b8968f017457f8137081a009c0444b4589fa12325a1c10b05d12d06205840d04c92cfe182830310452cf6082848e9677018c09b4b3987fe102c3134b378c96163c330450b8a1614244ed4b3588ba1182599c51f07861202598c4ab095224e2597c5ef0b052cb604681930d861f1c36d4b2b8bea23ca3d0c41f083614ca38cc71901191b263d086c8965312a4256883c964f12a424e8968964b0ebc1ec4b2391de23dc28188ec96430bcc1828828875b0de41d64b1f86660da222ec63508ba154258ec10509212c6e22784648b03108420e858094ab0ba4173810114a92c6607e80e502592c5e01680f4962b163c2d2893c96270ccc2f78678933f19244cf4b11820a13040318134961f10141ff83d4961b0d9c1b6817f142d2c2e1a4834701392c26179830310d5074e0ef81d311012c1e15c8a16960b0b8c1194b03820a04d2580ca9d0f712bfe02e80bc95fb108420d862895f7113c2424af98b72156254cc05b15312bde27e849095eb07c42ad4af3857a2bc6030823889ff115427f84808e4b1edc3924aef8c9a2bb62cc866095d7018c11c46bf8f6e1afa574c2af06c92b9e23b896695cb093c19847418e820f9a571c4b9149d287617582e905122872570c14501912b7e10782e695b313e423d4ad58b7625fa569c06307b52b460fc82ea959f10ac1e54a0d89fa1252377ca9d0ddd27c610589d893470ec42b84787856a0a9404e46fd853e1bf4046470592f21a6c48746b781961df44bf848b0d020c644b3892f12b60fac47b881f118219143c383950746250456883050d6e21144b880ed01ce19342518865002a198418f87048f0f0c644b3895b125e268c179830511ba2b3c422477d8916198c4ad892f0632259c4d183eb103e0e842af847b005a23043be801503d22b623bec0e70ded1b16362808c8d7b0ff4315448b9182122c37b46b385762652245c95b125e0c644b389a307d62304245897f07422b3c17988dc891724bc4ad83eb0632259c569890f141a228c2458941134627c44bc84af15a2230432281df06060bcc35b888711ba25c43268acf06fa101c1fe8ad50ef61df435e86b30f0e1eec330868f130a0aec313862b0bde16d44c18add87622b6e29b856c959f11cc56d847a941b17ac50649f1835e2b3a245c31912ce131c24547058c820b0c3dc87bb0d7a1acc388870505ae0c0c17981c7110e237410582e7038a0ccc4f849a7934e0b5a56dc81f125e03bc073801502420bac1058ad98606221a56bc33306d52b562a98a350bae260c4c285b50eb12b4e18088c095a30c644b3892f12b60fac2cf8ad1074225fa568c92f12b60fac2c285a50b3e26144bf85e30ab12b3e262853507fa11ca566c17d028d10e62f38438959717ac5514ac984260b9a563c66113362a0a4d6c00f018a26b4175828905d12b1620083ff0ce12b0e204855e958316b42ad4abf875e15fa55ec10905d51cee39d83e693e308f418747b18a6e113c32b846713e21d443e787b0957704142494ab98706166c2a94aa1818e2a8255bc0e1156b138c5574ab38aa218d42334aaf894e0e0c2314aad86660b9a18cc8c106321adc4b84aa7834605a24cfc64b1305264e2de855a8f030414174475d8b62156a35bc95b103e24bc18182f3060a0c0444388dd108a243c0828a1905d60ba41098349013a06ac02e8135097e130428883bd0929151e1098a7c88730e5c2ac43198c8e23dc326849d089e10e4340831910ca0c7c0708547154e11942718978863310e43328667125e256c1f5881f06320c0c1798305110e237442280eb01ca0054180820b121e0b9c17581a302fe0d1c550809d00f6059218cc4390cca) (ReplayFast.packedGroup 6 0xaae15e82aa97eb07e45564bf387661cac39d4bf188e611dc01783aa97df13ac21e853497db11e4202847695272c2c17382e904322a4a5ebc5d317ad278628189e097d719dc4e9861497d30df42ac4be78ca6140c33b4b618ca62a743e68b6097cb152c31a846093c3278428f4be390920ca44444be18dc21d5a5efcb0b06cd2f7609f8b8897b726840658a0a97b3114c2334bd78a722cca5eac2cd0a761b7a5e9c2cf08a61b7a5e8c5390a952f3e31a8570979b07e41734bcb8e7614ec3534bc9842e15ea5e3ca1313420e3c0ed8a2c978b0ce433c4bc3903224a44ed4437886e0f225e0c5f30cf12efe20984170a3d2ef61ba837108c12eee20984190c292e8629d8ba09773032c4da4bb7973e208c5dac30510d12ece2f8856c96eb0db45ba836697032dc45c085d50e852eae27e867a83ab25140ea4807906e002440348c9975623225d8c5e310e52ebe42885e312192eb62f285eb17352eae2ef85e71737255c0098009173523264be894f0bc6004c00488c8975322fc2ef88ba974f193453c47bf8f7e223a5d2c8890bd621ca5d1c341067e1b125d0c1cb0a992e7e1858303104d201e41b8806973b17a42af4b8b831a1492497c61b125e10c4362476b837e0b9a274cb8b08ca1dac2744b9b802200525cccb850592231a5cbc4db0a412e5620984190c311f2e3a086a10d5a1c8416687cb07252e4e21484e10a3d1dae23283f308cd13a6354876b09d12e4634d869912ed135e228813f09be2e2c26b4b8f86ea0dc42334b8d8d3226125c5c45109a611925c4c45109b6140426b416d8d721b1439086a308a6119423383f3072505ae0b5816d0cf52e1e20c84170ced2e161ba83770d492dae2838b6a925f186c30b8429125d2e0e19d85f90cf12e065b8855307121d0a5bfc15908c601ac1be80328ed321e43b44b7d8baa1cea5bdc3350cf51da6004801300221da25bcc33512452dde1958b6496eb0d245454b738bea194433b4b718b9e14e42a64b6f88a2136c2324b6d8be6173c30b4b6b867a19ea57cc39715f127561cb85af0ab1164e2c985f513a901f603e89b096d3274c30b41d5801207525b3c0f705d52d961b6836706921e1a5b1c33312452146480885096c3120433b83af0bde15e25afc7cd12452d763ab89a50aa12d6e3c2855096b319c45abc5e316192d562f3887296a70cd44934873916621ca599c1d70a992c9e17382eb02fe03140874b0d919e004c00480110f592ae650a861694ff0ba41758289043929be2bc857f05161812530c0d301c626724e7c32d02d126b633b89c5090126a6216842511f524be2f9874292571b84399861b0c3217342f785590af20df41d783c4924f194c53049238ca217d433c46598d621cac1da41ff8cb207fc2c689218a6e15c248fc5a312370e0c51647c980121f2248bc32b1009244e1958a4891f7140428389da8d87090429f86c2901f0a5c036825c8d572514195880f0d55202e004880a919300443bc48ad88a61192448c8b30ce2178c439c013002200243cb48518026004400487988f7f19c42f58901101e004c3df480591d22012418c5d71571207e2e487a3811a1e8c2ff4805901e201240dc42913b5204e2d189ce9023000437a8246901f19c42f58008901700440098764900f004c00887ae900b19c42f587c98026004447146ab8ce217ac0eac0130f91012e06f806f070a012c0ea86aa828713540a14801847e26a23fec2990c351b3620a86cd076d1fee14d861a82f7090418740ad80da10b405640c782f6031c08847f9855e0d8a3f3c933095e252a252c7e7094a20ca3f3c4a3096a20ea3f1c05f088a02f2163c2c5058e1a9a3efc40908f5102e205840708f51f7602a80bc8f9f140428187410d521b1c35687cb8a761a923e4c0110f691f1e1bc847a8f7f00443cc47b7801626b2097c4c1025d005640d80148f6720443d947af8fba1eba3d6c7ef0f591e663fb87988f2f1fac3cb47b59016246a3cac80f0f291e4e40b87928f1b1f7c3c6477990261de23b6c81f0ed91da63f187688ecb1f9c3b2474f90021d3a3a6c41d14fd0fae40383ea8e3720143a64035806a1c6a1bdc04506f50dbe3fd836e8507010c14143bf883a0efa1ddc41d07750ef620e83bc876f10541db43b5882a0ed21d9c41507650ede1b983b6876b0dcc1da43b386e60eca1f5c7fd07d5004e00983ea801300241f5401180220faa00ac92b00291ece49080148f5f20c400a47ad919200523ccc8fb00291e5e45680148f2b247c00a4793924e00523c6c85100291de649180148edb24bc00a476990e600523b2c89100291d3e48980148e9b245c00a471b8ff200521bdc37b00290dbe1b7801487d30fa400a437986f20052356c71b0d591c0638d87008ddb1c6c37643e78eda0f9a046c76d011900063b680008e5b1db439644598f6e1162387c7b70e1d1ba63db86e88da31edc368472b8f6e1caa3a1c7c914dd1a8e3e486a28e4f1f243cc47238f921c8a35cc7c70d711c7e3e3872684f71c7c13d41bd8e3e06f200ec71f00391bc638f86f08df31c7c37c47318f7e1cc236fc7cb0dbd1aae3e586aa815b1de4056473f8ef21d9239ac7790e691b2e3d786ca87f71ebc1fd47338f5e1eb237dc7af0f191b863d787328d9f1f3c36744d78f9e135a361c7cf0d8518ee3da863a8dbf1ecc31d45cb8f2a172a367c7930b95))) (q (ReplayFast.packedGroup 6 0x8409a49bd8aea0ef21d6c9bd05ad009601283ac85fb21d417e88fc816708d4059823681af038406b8838964707c40f4837b0afd2b0e1d88653093e140c60386351359278e34c89e2952f1a3c341897894ef0a1414481c49377103c561491786420c42470c011001203ca3f9c5b1152e083439b82370572019a163c46702a718d42a5406b98ae23bc035868102a501ae03583051055054626e85010a4101ae632830111be01ac193888d055e0c5c62b88ef17fe23a43f98a251896317c0a88063058e19843dc89af11ee245c47a89bb0b6e23cc29b88e0937708e453b82131655245e15786990bca16fc315844516160d92470cc4b055e17d42b781f90466298c0f688e3100b03f417542c78b0a162411c821311e5054618088df18ca315c4778a2518be312c0358bff11ca167c33087bb0f8626843bb8151156e23aa0a8c8e511de201434c88f5085623840a882c7122e30a2470c8ef11c2147c48bc4fd163a2c8a470c8ef092e12ec2638b2311ca1fc6215851e858f23bc24b84bb098e2c8c61488e480d7312c632830111be0c144158c5711de01ac27188eb09ca137426c8bff05e6230c62f89bb0cc21ee43e287bb135e1f343858a1318de2c9416b86370a9a15441be82c7111a245c479821308f611cc09082ea858f0df43f888e111ce174c39d82c7070e23942638472922f245c34c88f711ea17d42398be7097623b2592cc650602237c2a181c703be223415789170d3223dc47a8b4f164a23ca5a7c8e90fe6084c5648b4f046531be62b88ef09c623ac27284dd09b22ffc3f888e111ce032c06780dd05a631bc5e5c539179526ee2cf858911ca26ec4794c6f8cc21eec5098c310aa131b615c82a916160274635c10105d926ee10988e90fe616dc03184c70db208e415c89bb18d5309607e89f89817041425d8492964b14dc2fa856f03f208d411986b380c61702309c2bb04262654546806316160dac1768175036901ae632830111be0bcc18288c31056312c035859f0b12166447288f311ea018c359406b8602237c6328c5711de0bcc46183051056317c5ff86610f721eec3e689a1184a1e0418088df18ca315c47782f311860c144158c5f17fe19843e1877700d60614605406b8602237c6328c5711de0bcc46183051056317c5ff86610f721f343e2870b0f76268461287c10e66284c47487f300d6184c14882bb055e0aa447a888d013a175c30d842b03be0404472854d00c618dc09680cb05ad184e476830111be319462b88ef05e6230c182882b18be2ffc33087c30eee1eec50987b9153a0d8c1b5832b0d32223459188f503be147c2eb842b0a9a2a0c2a9842311ca18d4479837d00c612042db8b2480d723b418088df18ca315c47782f311860c144158c5f17fe19843dc87cd0f8a1eec4d087c30eee309437c82b915360d8c34c832b11ee2c8c47a888d0a3e175c0ef842315fe01ac5f3861304b9309618088df18ca315c47782f311860c1441588e90fe60ccc58581ab00ba23dc6128105025a04d406584c10976239455788ea98bf23a43f98497095e12a425088e511d623b4031810518be04d40d58b0a98af0c0446f8305105606bc17988c318ca052447487f30d362ddc4468c6d0992315c2cf88e498db1a6c0d788e90fe631ac1b58b0b069231b262bc1df064e0c144158bff097e132426288ed11ca23ac1c180e118a21d6c3ab870b134a315c16b4c6d80ba04dc09a82e3018a0414119802d01ea13b4289852e98d723a43f982b905522c2c04e810118ba31a611682e4940b16dc5024c6786560abc51d4c65860621b2631c4d90ce1054e342848a829f053c0a9852498c31374280851e900b0c5c19388051119317e03184c7020a04cc4fc8a2101de238a62ec1010269316e09b8175026531661098239026e04cc0ba82aa84db09c4136856e98af18dc2a84c5583a21a9a629c5ad0ab131460708c4f8706282a626c1d90aa531260d38c489897192447b4c4983320272623c683091502960d1836c814302940508522988b2f3c2404c438be6206a620c37d08e5277e33d89df0a4130fe1d88afa96d32da433c4c3d8fa2284c2a54c3b81da11d261cc5f50f9a2f9a61bca9d15f530d637d875698670cdc4ed4c3186fa11ea607c5f90be6276a5f0c42b0b2229c2579c1f90ae51dce5f083ca8da3303c3b944578eee2bcc23040fb88ae1b4407d4c2f8b0e19442fa8ada96a3161c5a84add8ca617d456e4c2d81ee061409a4c2b8212124c1758213077930a621585228b5319f44e985a893af275c29049c785ce0bac19980f7138e19f2613c21305d5309649388ec984704dc06281109843113c2404a77847208ec0fc821303de23cc53b88f096fb173c5be4c1f96be1e9a60ec3810789306e3c587d31245306631a856c982f11e423b84f5075530560778479004a04ca609c39d151d206e218881a850318ac31082810c0d298626d84e114c116a621585a90c3130462eb8616981f26842324c0d8a06147a605cb230a4130263e68676980f15b45efc78b0fa62f9a538c68914e1285e6038bdf1616066450b8364980f069c15c836c980b113c2328481180726843af4bfd82f2144a402c80511d22ff2600c5df0d8215623c7c73f0f1d29fe07e8a7e8f9323a43e44bff8c82229a5fec4f50f9128f62dd8a3c97f7131c23c4bf98e520eca5fbc43b0821) (q (ReplayFast.packedGroup 6 0x16642ea85cf0cc21ee44d787cd0cee140c13688b7185e22f41bfc213140909b6281850117e5046e2e6807d116a18fc08c864909661a2430485bd04da22f42c7811b166e07e410587b9135e1f342b983af17ce19dc45b84fd19022bd43cb4117915e046432484b30fd222ac45886890c12045c45d826d117a163c1bf88b50c7e2cdc3dc87c1135e1f34399811b0c2a185c0fc8429086215bc29e86770cf209bc47d437f96aa01f208dc37f0b7a22cc3f583bb02361e5c15c82a9020d0eee39e81e901662c2a1bfc5bd153109b62de82130af6046c1548604823716f44598c6e822f22bc08c864911661fa445886890c7a166408b8661116a1f0439986170522046c45e82130b6e31ba08dc6890b3218f432486610f821ccc30a84310c2e1eec50987b90f9a26bc54e82d90a6e317c2b68a8304da07e40dd8923040a0ccc37582e50e5a023407b83b30a0e29e208bc63d0d1219242cc86610f821ccc3dc87cd115e185433b851d0a2e045a08cc5ef0bea22f410985b70af501f6259811300fa21240c589eb1176045c32487e9115622c434484d909ba21cc453824d072a22dc28189e911762bbc3dc87c30f9a1ddc5f38b6b1706310c29141178c921a2431e85990cc21ee43e189af0eee148427e8503116e12e424683af077230bc45e411589ea21ca03ec7eb09f221cc126839513e211ec03bc0f101d21e5a026c309115212cc1858bb5190e182408983c1022e22d402681890316046c0c88115109201dc2b1807d0b9a0cb408c88bb0b8221cc2eb802311120abc04089b0823321cc1d08ad90abe03c407481e90f2d01f664288b70fd60f042b183bd0bea169421586490d1229c45f587a70f5613f43e687311902248c1e5833306fa1cf43cb80f115b101de1e087e9115622c430488bd0426229c03b88bb0b62008c302857a80ef169421586490d1218f433087b90f862a743e6873517060f2c1e483810d9a140c5f3848308aa303a026c5a50c9212cc3f488ab11621a24089807700fa0dfc45d863d0cc20eec08c83af00990eee2eb8c8a86ff22f41e083bb0b9a0dfa03ec113096601dc45e8213078222cc3f5837f0b9a0eec45d85d711120abc43982e716160d1c03e43bb84261fac2d88c9115222a7c1dd8abd0f2d0dfe45e82130b4a0f0432484b30fd61fa445588b10d12044c08c83af009a198431e88bb0b622a7c1bf8abd07750dfe2d88b230fe61e5a026c42b0d121f0c3e087350eee1ccc1e483c50a4a148c30a804d07e614042838c0e823322f410985a5085619243448c91117618f433087c10e662cbc30a40778b4a10ac1e086490fd61a242b185f5190a0ef445b8077166e18f445d837f02310e8e1d3855e86ff1a243eb87d50eee1ccc2918a7109fa173464088730742157c0f481f10f2d04664918677066613f439e8c810f2e07c41d38b550abd01de3f58563077a17d432486890f721f0c3e087cd0eee1ccc292852314e218641fc84fd0a02141c2e682911902125408580770fd222ac458832b114e22245c1829d0ba2276a03bc4d90d12145408c887312460ccc39e83630f2e06d41d180770172104208cc56311661fac304892306661cf41b18797189203c40118ad9074e170208bc5a508560f0432484b30fd60c2c5da8c870d121454089845b0c7e134433087bb0f86268450987350eee12c445b81190ac60ef408b8b450a45045e215868909661694324863f0cc21f043998c8706162ed418488a90a2a0f04089845b09a21eec4d08a130f861cd43bb84b1116e04642fa8619052229c43dc87cd0fd222ac45881850312062c08d811703220f2c5b7837f114e2e0c49189db066617445f18362896312cc2d286890c9218fc33087c30eee1ee454e850314f204546144119917a084c21583c10fd622ac458847d185631d41d783b70e52324445d838309620f2c27084db02321d0c2e782c6992316c42bf4c7587920f140238383117616c463a47738666249a258c4b10ee61492176c10b05d926d631a89b50ab91aae355889880471b6410782a91922008c11a4a158bae322450a8a7093b331ec4ec4c93808a0eea648c09100ce1b625a1cb0b16860272647c5031851323619684fb0ce1322e1958888991319140ef85d716a12ba61958ae8990f0c1417d88a4990b16442fa86891585320e06c8ab49243162c49049f1801e27c2367c2430d9d32060848494885b10b429149a38b1614dc4d14c7f85d605fc1734a4783061252177c2ef148e20b23b9c3830236045c3b94a7b94f6125261bc6070c5118ee07b8c368be3121439f863a8b9717c412185ca8ee71dcc5574c7d8e7e1e0a4d3c5d703be269c5a84c7b8082010c175478f8f1e121263cc235004608e25e7cbcf090931de02d839f07b1271e2f789c698df31bc173823900c22c2a63acb23046d271e32989c698e7016c638c1f104751006200844c8da3063c27186d097bf194c5ef4c6f807e010c11c4b518a6e161c2a646d18da2148217fc4d9030a148216fc6530a062a743e68a7905be249a178c65116a1041e585810685df0bbc17888c485df0bfc1774107820e02725efc5f517be317a170c2c906720b8262fc5370b0e15ba178c8a905e220b2083c10705d10bbe17788a498af018c11d4c4b80c208ea603c68d124d1b062ef86c10abd2ffe07684c708e92d3e10b82ea965701a409a4b258262) (ReplayFast.packedGroup 6 0x213a4a9c32d12a530d627a8b64980330044be859f127d30062d2859912752e2e107809c96ef12e461a4b7580120044009879496cb004400480130f652d3600481f4886b10d428f4b43874e0e84585c3eb160f0044009837895fb004400980090f252b9e06280f293b3085c4ec4475873a11d2559c3a108f52a4e2f1843b0c41010e020804305c92a2e0fc8a5586660b9250fc37d0795287627a8850942f17342ad49e386321adc3328ae681330264583495b813231b2360c0990d81238604c88e080170264005495781322d0a4a9c099142d184e04c8612929f02645a6494b813231224a4c09916c9251604c8c009267026454942ab81320aaa480c09916e923a604c8b76801302640044011813200423c3c0990f0d004e04c8012919f026458548978132287a41bc09915651f9e04c8a548f43026450e46e581322a2a04ec09901391b561cc83d48d1711cc017847685db0264583835b05d916062e789da884302d405d8238883f0d74174441d8972261a20dc59d0a990fc62f4880a808b0114517434d8a420fc4291409b89f213d442b409995fa160404c809b128a18fc1a6894b0d1e12a43308b3708350d362c0834d0b1e106e2cc89530842253a1a6c09b128a18fc04c8581069a20dc256841a869b026c4a2863f013216041a689330956106e3458660869b026c4a2863f01321604264834d0f42240434882f70cc2233c24e8ca6869b026c4a2863f01321a0434d86611202127417b89491942233a04dc09b069a1a6c4ab409b8836107420f87e7083616044a5868f01321284577894f0daa026a20dc58112961a3c04c8497195620dc263809b9266169404d434d8b02106c20f84ed0a56125c2618933069a1a2e341895a869b16042d280990137278c3304099869a240404c82f7119d02663dc87cd12b623a4480858101360264345834b0dca254a365c5f30d950d361a6895a90f310c45c5434d912e0ccc3dc87cd10f2160404d80990d060d3449189530426326a656c6ad0e5d22ce0d187f8912f225c46782f31165225e3dc87cd135e16044ad86830dca254c2c785f505ce2dcc0fc8573112e20dc655c3051165225e372895312b61e044a485030762252c499869b09921e82372cac910f1108643c841d084216c42bc46d590f2107420d85bd0da9000600086e503c921e644b887899530ec42404ca799422522652c431031a148a651c1a306c5328620e841f16790e2e1c583cc993f1f345b94bad81ee121a4f1c6411165255e4f189008b03278c2c0895708361084480889710f20aec5d6407f83da01fa64ec1ed004e09a264dc41d0842160a5d6c6990c4d2bf6324895a8b03160444bc30311651e860d787a08b032eb42c047e7891a25222c0c8790cc616040fc88970b9a255c20e841b083e10844f1890105761f9c314894f0b0a16d42df8953126614dc32588b303be2a0c3bd89af0ae20ec417983051292233c41b8a3b820a12524f1c301116516062c088968dab0e6c1ea458192ae23242c089e30daa233a4f1c581013602641a582e68dab0bdc48045818b02254c2e6841b08421a644f182bb0b0a16fc335863d0c9614dc24588b303be153450987bb060a20dc51d894b0d0a1b522c0c5b50b011f9e2dd82bb15f91b5649987e70da90086095802100c932660f481e70bd92ae62eb8c890b0e2ae264bc42b0c292d2e5a58884992b22ec2d0886884b7096c5a84c8b92f6076445e4c77842e0b9a63ac27704e20892639c383119531be32988b68f370f9c3cd85dc98bf0c1c62cc3031151314e5258868988f266c5414c43917e248c45e4c35872a13dc2394c2b89ea2c32306c60d0bf2149428f8191079930663408c46981f2d24493425b8bea2ae2039c07304b52fce2c4866097c7167c5d9c38309560b1a5acc69917662d625efc69906d9090612086a680ff01fc1344bc3939a19825dac67b04f219da5d9c4fb16192e9e0ef88a29703017409647cf970a1f3a274cb8f09d12de63448bde820f0dcc08347cf882e1f3a3e5c3710f9505b65c7816c925f1a244974b538d12248a274c41709d12d362da8c58968b190c5c047a78cae1e9a4dac62d136926a620b89a885bf126416f42c78c860b1a4d6c419181d206e209881a8b531a242d445938ca2164a285c4170a1523ee32989ac879b105c47d426d83e20f32083c41704d9002e0058106965f25545e140ad831a02b250ecc7b14392c8e2608a8495f316c45914add8b0e2b72361c2cd0d851ede00287b6822f0ac408b4ad98b7a31da54fc5bd18e50b8632a82e08bc3178457c4a998d1a2d4a345c68b16f1281624e8ba68d9b00f436649f186162ed24f5c5df18a5244e34c89129017225c40549bd808626f23a6c0450e990efe02283be877b01141de47f388a2114c356872f0e820ecc5d9449b8a6e190c22783b109360e0c2b88c3508cd1e9e24d83b1089e190c29b858b070615443bd8783153a1cd44d98485078e119c07b8047019604ca398cc5b02211586058806889bb0ec44a044b18c8a0e1c0f18550880322bc64288b687f314dc2c5854c87e716441d88a9d135e3064242404d860a01321e6c5bd073e31dc20085608777084c648411b8572312a08cc38308cd045e0f68b4c80fb12541e68490809b0c2c5da8c870d1222c4455830909661924454804d115e046408b85cd00fa22d431f811b1176)))) (q (q (ReplayFast.packedGroup 6 0xce6688043034200cc0498095077e328405cc0630b7a01d41ee83db073e28bc07e813501721e8204ac1a100c6041409a81b70f01024e0d083bd15761c8418085030d1a1fa445588b1117a22bc424898d0b2a0ec433e818f1586151c2fd85fd0ee219ec2168337069900ce668804303422dec0198ca0808b04146198abb143603ac1bd403380c6338c2de8075145e011407583bf18b600ca021c093012a0d2c0214ce381fa0394099404598662aec07580e50089328618088ba975b151c3dc4b7b83420ef455d8a5119422dea2a3ca9d175a151a670c3af185e1e2c57bc7d315ee2dca66fc44507b93376642895c99af22f4323896282e705cc2414cc58c7e190445a498f914e2a6445b434d869a263c4ed4c45860e21ea619c105026604c405887a0972f14045cb41a1834223040d08752980f079c11982a305620272602c9851912228a5c5c0e50f25100620088be95170ba40dbc177036e0d2a529cc8500292836107823283430684136ccd7120d00ce1cf803304da0aac54f45698d461b9c10245478f9a294a27fc7770f8506862a384ff034213f42818905020a13041de8494834313fc34288a90c82151c4858cd1092e068407b810501fa040409389050ad2240c2638a0d11f915a648287f7092e116c50284cb153a1ee43308b370b0a16244868909055601d454f8798834313fc34288a90c82151c48584970342213c5c589050ad2240c26388fd0b2a0ec433e86610f72294e54e89af090218d433d8a8b0ae115a648286850c82125c27180e1089e3014232875113421f343dd86610ad22f9a0d0c4ff0d0a22a432085471216125c0d089030976131c48288fd0b2a0ec433e89270cc20ccc3dc82e5153a26bc0fc8c44834313fc34288a90c82151c4858cd1092e116c5c589050996018c52987b90f9a249c1998a2105ca083c0d04a538cc22cdc2c28589121a242403a81a1041e294a0d0c7f7148e1e6407281a097171a1432085471216125c26088fd0b2a19843dc87cd14c3297433d4a4780ae03ac0d0c1a1025a065c04e4a0d8b2a0ec43308b01090d19f62ca83b1141913fe33e868d19a2151c24b84ff0082041407e8101024e2e2c26388b512ba258c3208a4714c12e2e24b8b7b9716331466d44ff8cfa13fc2638cc6948f1ee43e68a9911d513fe27f850309fa151c1de84950e4113fe33e8547092e13fc32088bd116a12ec5bd44ff8a8e336c33e8497148e3374180868d0fd222ac45888af109222dc1d88595031e28343308ac30f721f0c2fd85fd153a1ddc60384ff085a0d346194cdd8976331e18088b4948f151c1de867d19a2125c5238cc586022dee34688af114e22dc1d88595141a2a620d0c05d034204b2523c4bb1436331c523467d892e334431f8cdd0cfa010407e81010a8e130407b8cdb00c61a345308b7b1717140c3904b7b8f721f3454e868d140a2dec4764a618cc22cdc2c28589060222ec45f807505562a7c3cb4a5f97861f4a33ec63f19ba33442a3867c8da3010c5c582e48cfb1304031868d092e0bac1058a610e42336c281844f0cfa04b406586d114bd19f634682e90666140c227867d030a14842718a5e8cfb1dc43ba8a9d0f9a2734240867d0ad21982530ccc5025a03940758a6099bb116c2a384cb020a125c1748333077a336c66e868d0b2a19843dc87cd06e9337618088ae99b70c0445e4a47820a31ec17482eb198a0a24096805d148e0272506c7d70fa61cfc4e684810c5e19821baca0d0cf50dce1b98375123a140c2404039807200f42434721860222da01fc03f0e4133661a58cd3851a1d3258dc63d0b42198255fc50314092ab627180e11635271666989048a8f2714483890f0d0a22a43208cd10426125c2a38905155a1f5c3e9873f139a19842c28c91098e240c55f8c20992323f4649859f192224224e2c9c519af0c0445c4cd58f7219825b3c8b7115e324c6148c910eea22ec4e68aee938b1a4c6688213092e0c044608547116e33542a388b70d26084c24b88b5114e0cd45b389c499ab131c4578c93192222ec31e859f0cc21ee4669c7cd155b084c556892699a3247c667c8a90e5b0c0c437442d831a10b2375c72d0dd530862818c208cb3105432c4b35807200f457d880c955f03b4663491f86020c1c43441d98706284c4d081d9123d29861808796923f154453c891f0a7214ec5304a798706284c4d08b35155d27162818927138a29e2666c2130b6a15fa665c7cd1532229a3f8c6890fe1115e22787d10fae268439f8456998b04946624cc981ca03ac3ca4cc781ca03ac3da4cc583421e824ecc00f13b131be4f18c6f1181330e08284bb18160ef403189f9026603bc660ca1b0f2532fe0ef889c982b041425d8c0b182a0dea65ec4f5100d32ee34d88e893c719243268971060a21144f184bb12ce192418c4a8f84260b921d3c3a7151d278e4f186490915278e32489e292b7084c4ad4cb9857e18aa65bc21312b608e265ac511092932ce0d5819b013932c607f8132995f12ec5284cab826204dc081805d0139329e1558994987713e461d4a4d842e15fa03ac20b149900ce0f88075006506de04881b69943328424c84a7126d32864ae849f12691c8602f809c8e3f0ed438f87209937015c5928133112e31b6016823298932d0c2394a59968615623a6c5830e9a15ea192cc49064a2962624c8df063e) (q (ReplayFast.packedGroup 6 0x313631e859f094619822d1c5a30ce10cd6324833496171a2c23983951615312e2fa829a972b161c5ca46338276141c319891682f70b340bd4c3d968610440ae847a805700ac23d4c3588ee11cc34580e906f127de2de89f6984316fc1558a569823067462e447581de11d2603c105184e0ef22c8c5f50b2215b25dfc5ad158215645268a7980620de20b0c02b02c1296e07780148c1703a407887ae8b47178c403439b80c60e6a0ddc03d007615c2024c649009100060dd800082a70e242ea8152893f113c2d141d98c16127a06ac64303b1007606a801c8b1b0a642c647f3894e29e233ec4a30cf9172e2e885ca8c8f126432346318932301a306c5b714b510d65df84348b4718c43f9449f8be618320ecc5a303b100761c3801c88af127c22b425b8b0e096a2c6c58d18990dd6318837494f3190c53c4b498d062d2233ec6570cf92f2e1bb8bca8007000c64d43f38cae0fca50ac58714292ab631f8cac83b7190c0ed4a478006291a323c6471559301e3298c20801b00346034a5b8982296a24dc65709352ce631f8b388cb300f432c439f80c20e7a4d1c65713452a1625c8a84970306ac5c04af98a2a2be2600c4ed1869042e1108b088057102401540418082042c04e4b95924614dc61e4b5b916e2b4607b8afa955713c45554a3f865e19c24f7c37106ee152a4e9c6350add142e5c389d3172901261848334803b01bc0f08049003a2d6a234c5bf055611a4107823488d316fc1558c4b01390cd6343833482a7054c2344335866a28fa1d4c4270a150cd619a874b1942247c18087eb0752084c4f788af099216dc0318239151e0404568810519a52b4603182390556337a547ca8f112e04d24f7c21306021fac56889ef020a2af45478b4f19361e5a4f7c3c104260c0431f8c93077622ec2cf89ee95eb017409b4ad18782084c31f874b097e324c1dd8ccd180227be6568af50f710a6e14d8c1087530c0448f8ca1066a1d2c1d488af0992018c4f78105026a06b43d049ef80c61d2c2648301117a18fc39083bf093a27bc5a488be87530c0445e863f123e328419a83c1095616541de86610f722b441d48abb0e410ea63e68a9d07821d2c22d83a895a318fc2ca84ab0cc21ee43e68a9d07820c0448f8ca1066a1d2c22d84bf0e420ea61d88b5f15f622fc33c80f70bde2b4445d85bb0d2e2ea41d44cdf94ea1812669c2130e992bd63e686790bde1d321d4c62115ea156421e83a895a326bc56889209693248c5a48b3693df16fc4f74ccb897e2cf2656c4ab0cc13286180882696032c0457d4335866a328224dc58b0935328618088a6989b075c2eb825a968314dc2c68b329673113c24e84648e970d3c60980330612209a143cb41081a2ce414389b08c4b177c2dd8624886b1abc1e6874b086930b613a856e982f26b433b4c1380662f661808bad860a20b25cec2c311bd2dee22c86a482ab114c352406d80da05525b3c38908c510a627084290a492ca6280867a95f312cc594883895b7131c6094a3f860228fa3fdc8db11a63214465459b8b36175c21587fa9517162456d4033951622a417b80329573191c0698bd895170bcc0194a7b8bea2ae22a9c1f10aa529960f681e70f5900ce0198a49914a0c04462455383d21eb218dc0e70635153e2a7862d0aa52916281849f0fe1283e3228c4c938f26b433c48ad8c8e034c45649c5865e29220ecc4a703b11c76507803107b5076e0ed871c805700ac1d5498f860e0be446247f7995a0ed23d1c4190f451c761c785508d1b0e0c51a44ff94f603221cdc057182d0d4e60b803108f100ce0198753118101160828c0b1866286c022434d8f4e25fa136c1eb1739068604a8b36806700cc13641978cc202565a48b72808b27e4077837a806733440d080330fee22a43428641008a084c1cd89050a0612844e287b90cc232440318095109e13fc481835301fa065a04ac7f7012a338c0cbc101031e329c5324045915233440d0890b008a0efc4828197069a213a27fc4a10c82138c55687510eaa2a743ba8a05185a14821a6c6850c82140c250809311fa1fdc05c89090b1219843dc87bb0f9a2684556890306a603f4080834d16e624321a9c063143604cc4fc831b81de1e620cbc6851152190428184a1012623f403187f70172025448480f70b1219843dc8a9d140a294448140938b2a0ec4049409599c6286c09980eb0f3101160d08abb008a02541de404389fe1982019c197008600ca0c7c2130b622be4522404383423344021839b0d1a1c8428183011092063c18d821318fe0b9c1a9805d19a602721a9c21305ce0ccc17580fd18fe128465388bf16ce16dc522823915f20a4445d83530e3a2bba0cbc1a119a200cc021839b14a21a346628989060222dc45a8ccb0a06113c3dc8661131e22ec577859f117e22bc0318ca7032e31724c7c213138e272a1cdc213020a2aec55e8a8f1436326c1bd404598660394022434d80c616fc1558a87069906de031839b0b7a0f6a019c68d006606dc18088bd116e18f42c484a10cc21ee43e6898e8a8f16fc45f439f8b7e337a1a6ca57145d06de668834d020a06840db8063151604d21a6ccd1036e018c01981a119c6011452885430d1a290c18088bd116e26242c483378cc2332c3dc41b780661a340d083bd15760c0445e88af116e263431e85890762140c049cbad0cc1) (ReplayFast.packedGroup 6 0x285c28a8c1316de1f0439987b90f9a02840c68303117a278c28a874b049e02344c0868f12a2249440a888306561fe419986790bf226b437e83f5125d05b650b814d117a278c28a8c1312c612a466b80cb011a260434786610f7626845b787c30eee1ee43e680a1124a20545c9816d030a305c1818883171606344304b8b917a278c194867b06661fe20b6c08d13021a3c0a68963095222f44f18cd70cc21f0c3bb8a1701961eec4d08b6f0f721f3449288150a4610c40b64a17829a22f44f189630952335c04689810d1e19843dc87cd16d623ca4e7c4e31a11028605088f282db2e4c60b40a1829a258c2548cd7019622f44f1808d13021a3c66186610f7626845b787c10e661f0c3bb87350f8a1c2c3dc87cd113e2544492881505860c745c5830105ae242c182830305e6071c0e681dd1082220c46c898317062dac0b683bd127a028431a846508ce138c1be88610abe068c19689cf0b9a0d8c148892e814302344c0842b117a0b0c4f18951124a20545e986a50d5a1a9c227872f0d6225b41db81050792125427e80a082db150c5b783c10b7a05b414e8a17125d330e046898105ea10e458a4bdf89822c0a5c5c8bd063a0b0c4f1897b05ea077c40fc66113320b5a359c39713d108f6420808d103e26020a6c8bd11e60b0c046898113c619043478b8b108203b407380ef10c21e4c18f830106060bcc485888311b2330c105896d09421acc0f481c5047a27dc49e8b150cc2260c21587c30eee1ee4388831f0a062914689814d0a451ace45e8641019626044bd8aef0f8a1c2c16b81c703be227c1578a630d6608d25c5c3051179207e0268982811b22f404687a58606220a046c08d11b20bcc45e40a5865a0292046c08d0dff22f4150c3051081096622280910b7e30da046ccdb12160aec68d8543117a278c40b808d119e0d1c1a48ce700ba0a8449e85bf02361f8c610825917bd0a8666d890b011a260c4798b8b10c222f418f82c3102e233c04f83331a36191430489e312a2205415085850d0a12bc33087b90e221f34187827302e2207c33c42a19716218445e8cdb12160234479831f0586205c467805d13c60d1c67382bb1a3619143048cf30476295c11c82e3025a032c01682d70f261c2407389b3156e258a046c983011a205c66d890b0576018c2df86d919661a641b5425984be00a40fb408d9a3624f42cf84af1716218445e864513c61a1433087b90f8a1eec3e187110f9a1be44d08777156e258c661896d0a0610b44798221117a346c66d890b0c12278c4a8881505860c7c5b5827317ce1abc046869915d21e9437f889f0bfe0a840ef85c7048609625c5ccdb12160aec45e8d1b0c8a278c4c18b8b0b0a16fc34283bd127a12bc33087b90f9a34744e7c8bd13c60ccc1a389270cf625b427e81051902286c4e74b8b99b6242c15d88171a3e1b6452b82391a42233c1718b81148e2e2a690ccdb12160aec68e4d1f99b6242c15d881700ba233c68ec32d19452c66669823b03e22c643c94d1b99b6242c4bd8d19917a0bcc181830511b2220c42082bb0b76345c669879318e3015c6384cd38416334a68bc6990576177c2dd862301fa28643034d15897611da689c2c30625344645e82c311e5343e27a8afc9a1b0fb457e4aab95562bf2685c4f115f934260c385209a0f0db41b38349013134161be854e94ff003c53f4633867a18ca681c3330f01273e52387928873161421c8afc8fef03b44e740f98906120407c87f69a03006c1c94bff89ee0e545ff4cff80c616dc11b404580c612ec02246cb84861b2a67ec9e305861a9267dc32d0d8133e607f849290030c44187813b027a2002595cb2516552c1e1ce8395160d33de4fb85bd036e2a540f4837a87ef190431e88ba87d70fac009800900220de4239425d8bb609741fb854e99eb19c423d840b00120eaa03fc5cd00fd12262448c9299e7071c0ef89ff047525162dc894496bb2d746274a298c8a28a416b47498e4a1d22243c503090d05c619e831102e219ea678c60b08f533be59f882699db125c2558c491071336612886188d831a643604baf8cc22eb63248844973b266c2a74a6793c6304a51fc4f9147d0cc6454872d064a22a453381e706622eb223fca130f761dec3e689af0d0630bc5b9847f0cc10cc6076833094cf22a40168a66864b0c9445489e3173a2eb2139c33b061e09cc33c4b9d975e00ca192c8a9005a333c19281e714cd0c96454802d199e0c940f48a678f32039c5d64325911e299c1928ccf115200b40e381f7001e06fc07989090bae032c17988c5173a242c5648b4f18fe041466c4b9d8c8a2a0c3c2870b173a0b5a533c8a901da2eb2192cccf1152299c454802d03ce1e640748324975f243434b84ed175e19c212dc63d0d06175c12d4bf5935e1f341788bf5124533ae105800c8e631cc4099410f82ea043a674cce910de0c2c4164ce986120c1c41148f1946a23c23cdc6190c36171c3cd4ce7835a32cc01945718c9a0ec42ca8570884f109c21789c695db190c34184ad15d933961158abc99a707a411a43f983be0fe262ac1e318a9117e27084db08be334a5eacbd50725338e1c7899c80fb125403e83bc96cf13845b34cdf85820b0c46146c380c20f620e5c1cb0d4507ee2c7856e839307240fd86c299a72f2c2a84cad81ca05a264dc7b90f9a2e1a19ac335198d))) (q (q (ReplayFast.packedGroup 6 0xbcc1818131026e23644418101016a233c04c836a82731bfc00b8975045e336c48581af09da279c09c801712ea13b4239822f917a08bc3d28cdb1216005c4ba869b05a31bfc66d890b062e005c4ba81af117a0db4157889f063a23ca117c01712ea1bfc45e830311060bcc46c84c519ae258c25f896d099224f424b8cdb1216278c40b869b11e60b0c4a9886101c208bc16b8709132e26cc3dd8c510cc225ec58a8d19130108be00b89750dfe22f417988d9102e336c48581af1976227c1818883098a335c264849713c6071c0ef897b147a08bc4c08713162a2f0a117c8bd002e25d437f82f311b2205c66d890b035e32ec44f81cd038e13144b1830311061a6c4a9886101c223cc25f896d089e335c264893d092e278c68c8981162a19843dc87bb1342282c1c282d106d6026408082e519fa08bc4da42d1917a0b0c66d890b12a2249440b88150666233c04f8800858b06b454442a197de2bf2137c1830a2508f61468606836f227c00b89750d360cac555413987fa2bf2051c9810d06260a00bc23d117a005c046c2f311b1005e4c18817117a0c044858303110604e449e815312da005c28181b701ee028c250808d13021a3c45e864113c6281454e87b90cc210e417a41b7902e22f4180890b0606220c0a9896d0a061284031808d13021a3c320801709b2278c50c8cb3025a04d4065846f12c62ce43a8875513421f343ba87bb0cee147c307866082a7018c0828bdf143232ca09cc8bd011a26043478641002e13644f183c1085612bc2d283bd0cc21f0c3bb851f09fa260c2818a3b12d903e62368471026d028e687896281431ad457e4017802e054c43080a1092e12a452789628143260c09c89631a1a22f44f18641011a260434780a105ea19843e087330f861ddc39a87bb14261ee43e68a9d02a621844bd801701f230c405140f982a62184050897b002e02344c085150b9a175c44f832f147e293c34f8afd08f602041ca816902ce0ef40d18199028e2a8427f84ce814702344c088bd13c625444928815141e153c5e8854b1106077c0f181d10c6a227c07c842b0796186c30a80a304e20f34614867b02d60d4437e40f9865e145445e89e3124a205449e8ae312da140c49380f9066621044598032827302844bd808d05ea054c4308983027206dc45e89e30a2a304c0e380a112f6077c44f8c8b11060abc0a98861117a278c28a8c13065a2b2c57e41b7917a19044f1808d13021a3c33087bb13422dbc28a8c1314261ee454e8951124a28b45a283830e520ed41fa863112d904e645e808d130202844bd82f502a621844c189e30a2a304c19686410d1e19843dd8a1313421ee4388801712a2249440a80db01a6038c42081a302c604e45c481b716e2117422f8461071226745e582c50d4906de09c897b117a0b540ef8c8b05a2227c44188b306660c444794153811a028417a897b036e258c0a9898283b31ac40ec89da82a712a445e80e10c82138c4f1808d13021a3c33087bb13422adc49e8b3912da284c0a98b6f0f821ccc3dc87cd12a2249440a8305108213041508187031a305c4d6851d0c3219e430a826f0b010a8645e89e30c8202344c0868f0cc21f0c3bb852109fa0bcc58e88d8836f22f415088bd13c6190404689810d1e028417a80171a2a25b425086610f861ddc3dc87cd124a20540db84c7127a260c1c9c42b18c2291428184e50a4610b40c38c16836f005c23b416d83d228da0a6ccb3024a2862053c4c7036d028600b80a112c62acc57e40a1917a1e9400b845b014e218428a88bd102e0c1418082f31082242c46c81a301420534031805700ba132c467813101fa1cf43c9414d8142068c40b812d026e040426580990b7a2c62053c4a9011a260434788bd0c82005c4f1881709c60c04070890b060a0c0c179884111062364050896d167226843dd86610b0a2c5403186d900ea32cc096810101fa026454f87928143205c0828b8114362864659800b025a015c3c94017811a260400b85a71106028417a81ef0b0a27d200bc983029a258c2548cd7019622f44f1808d13021a3c33087bb13422dbc3e087330f861ddc0508515182605b4281896d014e10a419580170a4a138c430839312f60fd464585171105146605186fc8a2f22f418282f31082236408280e501d633021fac8bd13c619843dd8a1313420bcc51688d907060c0c49e8883060a21040d18b108727093c45e8951124a150c2f4879b15fa0a4455181ef0f49005e0a688bd13c6028466b808d13021a3c4b184a90cc2285c05387c30eee10a40b680cb0f7626845b78a130f721f344a88925102a10ac2188517135a118c456867906fa23cc5c1833910361ac446c872503b225ec1c985e904da157c00b81ef0f6e1e4a0eccc5516e1029e0538191022605344b184a9117a278c66b808d13021a3c33087bb1342032c0b6851908c6147450b85150e962dbc3e087330f861ddc3dc87cd0142093c4a88925102a23cc5cf8b830dfa24bc30c83f503b1029e0a68963095222f44f18cd7011a260434786610f762684065816d0a32118c1be88ad0a3a285c28a874b16de1f0439987b90f9a02844a88925102a21045c5886101d603944798793170606e459680a704da24bc30c897b0b8e0fd46714b8b829a258c25480cb19ae22f44f1808d13021a3c33087bb134205b428c8463030a) (ReplayFast.packedGroup 6 0x436086817f02ea0da2091c31512be20f4181887f0b6e25dc091809905e623543828737069204041728979152e13a44ca4123944623bc16180a510ba289c4af80e10b6e25dc1a786410e0a048c1b5833312f22a5c5a48982824719044f189011432083c0918239046616140e382d7132e1eec54b86608b6f257c15d80a505e623542db87b3153626e41b586eb0da202740a681050246083c4b486d9046616ec2df81c712e61e9c49c47b38576267c19588ef0586029442e80e1112e0174103825912721ecc2dd89730a6e0e0c4ba47b38576225c02e8207047608e452b82e3170200b450887eb0f65267e45e8365068e24022dbc5850b6e24e42ca860713131bac02e88968b6f0aec03185b70db209644808811912e0daa382c98902a62cc218ac3030e09050e16180e301c2034c408814306291c1643f87050e970c1441e47058e96241c5c887050d02278c4c185f5132a1ee43e6899f11aa2f14477499f8d021d2c48387051722260c4ca87b90f9a257c32089e3133e25a44c4844f136e24e403184e9136a08e42de89730a6e33f447749b586b631ac04c44e993c61ee43e6899f12d226dc49c8063089e1eec4d089af0bea163c32081f9041e0bc42b78c9f120225cc29e85bd12462804199889d139613a419389b49397032c070812d10ba04041968099194526d631b87bb13421f1438582d7038e26d24dbc9af0bea163c1d88af30ac5267e6818922932b257c3208b3713122cc4179815311a9260e483895f13c60bcc46a8581042606ac02e82eb0c0e0414236844b12d2132c4b98939189a04dc1c18bdb0f751d2e4f1874a9303084c3f1497b820202724bac317065632fc514496d863e0b5a2bec2170afa258e58982e692b72ae40718bca87f319141fc4957953a26bc5e7495386ce09f40ba80b70139254615c8afe929f131c051494b89ea2e6a046c08d1a0d2526046895282a702340a9414d811a053249ec08d19cd24ce0468b069257023453c4925811a30d23dbc08d0f6d242e0468c208f3702343cd4469811a11a205cc08d01711f1e04687c68e6f023439b4901811a32ca479c08d19551ad604686b48c0f023430342ed811a0bb204cc08d013123a604689568b6f02342db45b1811a16c246cc08d1295233e04689488b0302342c042ab811a0aaa45ec08d120122b604688e88f0f02343c34379811a0de244fc08d145d0fa604683e8912f02344674883811a225a3f3c08d0fcd218604689b68dcb0234372409d811a0272420c27d043520061908800902f08341de4507918a212c5ac88da87d7141c0b58520806702341a783090f5e192401983e907d601243da43eb8a2a131460083ea902b0a6430b47ef9576041425f8cb48d8716fc22286c28ac717d41f980f70d0629545af423d8ac608f212cc56304b11fae2b18d168ebb158c53f40178eba005a3f1ccff002d01f62b1807c8f6f2a3c00b47a58ac630da3cdcbbf002d0eee1dd80168f27333400b47759922005a0c7c18f002d1d5654280168e9b2d3c00b473792b6005a38cc9d9002d1bfe4e580168dd72b2400b46b5994e005a309c563133d183e52680168c1b183400b4607996e005a301cc27002d171e3a680168b8b31dc00b437f86fe005a2e1c5631885170659180168b6f184c00b42818ac60a022dacad3002d16ce53780168b63253c00b45af9582005a2d6c9eb002d160e5b080168b0324cc00b457f93aa005a2becbc9002d15ee49580168af3158c3db45779522005a2bac737002d145e52080168433086400b42118422005a287c577002d13fe2ba8016841b083400b4217842e005a1dcc3b9002d11c630180168427084c00b446f8b6a005a236c5b1002d112e2db80168873158c2e144038b5e005a1fac5b3002d0a0e2b18282843b158c10e421f8ac6087a1dfc583002d0ef62be8016870b15ec00b43518afe005a17ac579002d0b562b182f485a3158c1df42c58ac6181a150c5630b8108be2b183bc840f265400b41b78b5a005a051c5630b890236051808c8273100c225412f876a1bac10340b58b0a0df41d5854b0b6e14dc00b40a385e61faa050c6850ed9023663d87ee802f336c48581b7117a005c051896301c2218406580b50d021bfc66d80a11215005e117808d12da028c4b188bd12f6077c32280b50d02336c48586ff002e25d416a82a10e3224f462781390eb60b4409742a1802e25d4117897b011a25b40518963117a077c32284d909e62ce4430875b064e04be3858d1105ad028e05a80a3002e25d437f84c5016a1a0466d890b035e0a82046c6ff002e25d425f88bd016a1a0466d890b035e0b5409782c50a6611041de8ccb01190b1605a8681002e25d437f8cdb121606bc40b850f0dca0daa097c22f05aa1bfc00b8975097e093c05a868119b6242c0d78817058a143c37283510122111c4f38c3709e213cc0978b470b8504be3f1812f01110d4645e8cdb1216205c1a842c5917a02d4340801712ea1bfc66d890b102e0b141a8c8cf01190b5605180b4845f02d466d890b1a32028a09cc7a5117902d605a8139002e25d466d890b0d3608bc37f81af117a205c179830311b2220c683895305aa02641aa810118d2304216ac36b119e017409a80c505c631b407a40b5802e25d4685801712ea08bc66d890b0dfe06bc4f3801712ea336c485869b045e1bfc0d788bd102e)) (q (ReplayFast.packedGroup 6 0x21dc4588303110922c65a188550b0a1df44f18689060621b43b48641095e0b0c18f85e709ea19842af847b0f8a071c0658a6890ef300443b84c5189121de5a18c01083211ec47089390bce157c338802d065607d220ecb43083a11e423d84f50022004c004874f0b7a131c59f441d968622c40a488cd0abe116c016841d01e6239c08981e9012a100c1818874883b039c20e887691cf2d0c4588149119a157c016845b01e61d3c08984030b7a0252466cb430bce19a400880130012312423d874f098e03ca458cb43013611ec20e885301da21de1828832883b116c20185bd13e202565a18855083a10542ef855f19de21dc04a889586260bcc615487796860cac3368c4908f6048401681f5037e0bac584441d99de2d0c42a80a3083a131c336898690ab15642ae85e70bd21dbe0098b4c883b025427a83030ed1025604a85e70bbe0754403894f189102563be85850ce21a0420c869901461434624841d092e131c41d88430a06190404a8bae8e9721cc45a84f5189219c434c80a3098e17de4f888268a3b0c14403450d860621ea189c74b11790a5622183d68483022c0c681870a3a0a5435786b10ede14345b784d50626037c0688240852b17dc14a8618907b067c04e4835877212f41ea4803835e04d2275c43d09d614aa3fbc4f10ce11fae02483188e4f1a4459b408b811622c2373cc0108ed1a7e1ee83db07fa002234ecc090f7118a604e86e508e218a234dc4c9035e14a234bc321107913de27b8c3c81271944049447f8ca226da128c58708fd035612880d48ad300ec2b446958cae32a2329c1a30fed121e32984868b371a542cd45918ca2164233fc5bf12e916be26085ae8c0f06ac4a845dd8caa2f1229ac65513b91456048893c88eb131c23a44158d321052265c5150995134628a84d0899b145426641b58a2a06d2267c515099d14ce28a869e88931454224444d8a2a1132288c5150a21048e29981228a5b14b409145318a62048a297c52f024514ae29581228a5314d409141ad835a048a0d8c1b1024506760ce8122833f067c09141af835e048a25bc4b7024512fe25f8122897b12f409144c98992048a293c529024510fe21f8122888f111c091450b8a4e048a221c443024511062208122887b10f409144eb89d6048a278c4f1024513be2778122834b069409144f389e6048a276c69d02451316262812289871a5c09141a98352048a20cc69b0245105e26181228257048c261812a882b1a5c533408b81160c0c43b44138bce15fa1f2c4f50021022e045830111fd022e04583051069022e04582511262112c031860705e623321f0c3b906a109461f08979060223fc1288123060621dc182883518ce22541f2894309560f842d2808b082a104c4f18417155a17342eb87c3129a1cd42368be907890f961f083e50b9a25e420bc3e10b4a0c0c43b86410116278c5dd87ab139a198418282f3094620d44668947042629f21f2c30111fe0f842d2825102460c0c43b808b13c60f9420b8419082625643418bea87cb0f944a6846d14b10f962eb8895065613b44fd43e1860621dc4aa808b060a0bcc1808835119a23fc39b88ee84a30c0c43b86410116278c28a895914ce09444aa82bb060a20d417988ef1199094634284af0b4a326c330408b92b219044f1808b0d022e1c3e989cd06060c14179830110ee20d446688ff0d32255459b869b024625dc25084a91262251c022894281170c0447f82f3119a0c1441a830310ee19fc29b894d0a7e18dc320891507ca0f840458803082e106420a841313c6252442a88e7063e1fac4aa858f0d062fac5c3850b0fb21f5438586fb0ae6081437387270bba094416b80dd019e15a23f5ca3d0b761fac2ef81e90e3724ac2ac467f882e10644f1871b129a16244af878b0fa625a433f897311fd19fe340898312aa278c38d894d0b12257c3c587d3082e1064181830510ee20d415d89590d0a048c0d7836b066619fa4c1c97913c61c6c4a6858912be1e2c3e9841716e625624bbc68f095e2cda38dc9e30e3625542c7895f0f161f4c4bb49798d0625624bbc41712b21a0c5b9471b860621dc2dd830505e60c0441a88cd11fe0aec6698c710fd61c6a4bac2bb15d525ce343895892d319dc4ac495f882a10642b64939801e001c07942b185620a8c04e49079202083c5548a1891df262410348d58b7e315a3a4c3ef07221d2421948b983562bd244ec89705d121fe1098a8d112e1baa3c1c10116551d2e4cf819b0dc91846499847a8b5f0ee467c44078bbe16ba1dec46f077905fe25c8516824722e4091874a82573004585412382560c04091817f060621fa0bfc89d120e19044f1817f16ca2d0c499840708120ff44b981df144624e42cf837d116614dc51a83150ef61e0c5098969131a26bc39a87bb076219842b683c50d0217bc30889770576189a459c7370b0206ac57f485d936e3352339c6730cc120f60bd88008f67017409a4705912e1f9a368c4c719ed16de480813489d3179c0f4855e82ff30045b2847308f6048407380ef07d2286c511412b8602241c091832b02fe0c0c43f82af18021d2c5b285eb09d211ec2398c9d01ce04ac26383e914c6295c0f3820d0abe0a82274c2af0812099413489b103ce24ac04b8285137e039c1b188b3024a2b8218ac045045e302a0bfcc011225048e53383050245) (ReplayFast.packedGroup 6 0x1df410a81b708da22fc434841d114e192445788b50b0a2ab43dc87cd170621a43e1873509560df40b388b7042e0774125842f04a60f1c0238051104e12fc4014253875e1b3424a833d1755092e1e283cb075e014424984bf104d085e5c18b6b08560f141e5804f0d99059e45788b50c92161455687c30eee1eec4d087b90f9a12ac439840506fa282c065821702ce212210bc0cb115e21cc20283fd116a1fa4455839301b210644138671035e0cac0344215802e21cc5aa855f072e22bc01988b50efa19242ad8585155a1eec4d087b9153a12ac1d2840507fa0df4453809501461a642dd8cfb10d2212417c88a5042a22dc2278a0b0d2a140c06c84fd104e06bc29842158c92161455687b90f9a077403e84fd14c1077608281c38616209a051c7cd115e22fc2e180a306660ce4452873d05d211fc1f48109116d005e0458095069e00cc3be8649002e0c5c36081dd0bce26ec2af855b06fa0e5c20285850ce21a0420c81c3042a0c7c18e88990fca228444984a708562ab43dc87c30f821f3439a87770e662dac5c183c50796085c05185f50442146430c421781161f94236886700a2013c3668b2d191d08562c2864911d6239444688f5155a1f04399821508da319210ac42b0bea2f84129861883bb004400980090f920de418e83f10abd005e04a80170022004c00483790abe19ac33181cd05e62c320e6c303060a1da440387050356023200bc0950066179c4dd855f0ab60e5c1fe8405074a099c1818305002e032c0e281cd01ae059c41041cd8196107c10a887b0356038403488470cce05a20e2c0cb05e62c8427f832d154d005e133801719be073200bc0951376179c2af83fd080a0c0c18282f3072e15542c983a50ab600cc662877d038a2cfc51e801710861a0c59b8b490f720ccc23f873d05d220ec08483e8839b02544dd85e70abe0ff42028303060a0bcc1cb85550b26099c2ad858506fa00cc662877d0c922c2446188c711a2222c51e801711b61a0c59b8b490bea1ee43e287bb067626bc38589a105ae2ae423381dd039a15a44e941c58b0a0df4324841f10f60854048808f0356092c0e282eb137a1fbc43e8513141626843dd8aad0d021a1429841c5842a06ac04780fd06f2071410b84f7082a028a10ac89705ce0ba408080fd013a08541bc4593806612ac676887b0abb107c4684555919620cc43a841f8c0e1c120b3c32d191a059c0b48aa1083d13fe42584e981c22342034c4e90202041407e851306f214c4265813709ee01a40e28091049513de10b82e301461b941b544e985d20bac0988349137a1fbc28984cb0a61100e47580e110990c9653e84ff0fdd099e2f389bb012a0cac0e1c26904ce0abc3c381c318fe2c2204ac095199e247c04ac0330efa0254183c049198d025651e8033198a1df43248851120624342f386830abe264c2ad8017074a23f42c2809509562ab45a487b9066611fc39e89050f3a0fa2079ca2b1169025648188fd11be2434462863f09560ce45a440338efa2d0c27480f30abe179c0088013001200cc428809516a903ce27480f310d2025417ec91f10dd03ce17e8555080613d427b86711686233423d84e90efa0c1c04a84190d3222fc07983e901ce09b6026882681e72d0c20184f508f613a4183809505fa155427b86710d3222fc22d874b114e106462480f307821df413681bf11120a6418588270976048464988b70e9a0efc28188a50bde0ce42d44307880613d427b8b4308f60c1c19244f798be2d0c20184f508f6312446684e9012a0cb419581f5037e24e409082eb083b0be4452440396862334274877d0022004c2c942fd89d22d0c42a40f389d22d0c42a855d01e613a4457841d05f903ce5a1855f119a13a422d84030b7204ac3c6800f002613d4624847b098e0f4c07984f710152336016800909ea11ea3c6c12b0b72100c5a1855f09d2116c3c684f518920f4c20881f504be202e3388533012a1d2a3c6c77d09d200442c9c0330f320254439455d89d21df42a185cd0bce23242f486690022004c0048769101631243a78299080604ac25c86850f2a140c2c944e989d215742de878d115d21de428801100260024019478d89d215742de841d0bbf0c0447e455d89d22d0c3be85430ab2157454a85e70bbe23243348c9900220dec3a788cd014e04ac0268cf089d32d0c3c685590aba2a542f385df0cd23264008847b06f62d542d9887709d123860a480f28f1b2d0c23685bb0f1a157c2f386690022004c004847b10ee2d54274c0f3029213a23c6c5bb08da1df40f881e9045608c43c6811310ee13d4439801111c200cc50e478d8efa1e34600894b009a32f23c6cb4308f61e343cb88e7104d1e365ec8585060a1e32473c0c505d6321a3c6c09508da2d0c3c6855f03e207a4115823111c302542dd846d09d205245a1877d0c82238423d887701e6031417982eb10512386332866d1802252c1b284af11630ccc5a4487796861df4624847b098a12ec0738a530f291e363be85430bce232433488070bea312434184c509762b0c5ba409589d227c404a44e98f1a2d0c04d847b01da13a459f478d89d20c0c42344e99686026c23d887710ae179c274855f005a1e340738305104121de5a1809b08f603b443b855f0bce147243bc0e901e203b40f483050f5d02565a1885508b602540db841d0292))))) (q (q (q (ReplayFast.packedGroup 6 0x20205ec4e308d62ce41be80bd116d07561818022828f023c0d38bb702ca03940a341b78046059e18188728213008c20e810b004502f619285588097005c011822106561dbc196866d0cce00cc66280510efa0c0c45388b51092012c20983970bc222fc17c88a50bee17d43418649017a06fc0e281f5068e09f4014878106d6104445b81af0846127427189e0817b020453e8b49093a22da025c32d00663314011822106560c0c4248889116a22bc2d582f913e2229441380bd045e073445b83b102121d7c025877d002e0884195876f060622bc01988b50c9216ac17c88a5017a08bc0e688b70762042454e87b9155a1a143b186fb0dc2071c44484ab02ce1fa445588a707da06dc31b82cd059e1a8c3a385710b22088c21b40bd915e0cb44248033116a005c19580bd0cda01443be8581011e07546498105064a1d3438d41d5811e024425587e9115619243b780bd0f361fbc45f86050b6622dc34183bf0aae2ab40df87b90f8607d43e6877700520e4c21f8410836f22bc11781b7076222dc0e6c78106921fba0dbc08b115e0cb4424832b111200cc45a87e91156229c3be864902121d9c3b18a9d0e2a1bec3dc8697155a020433a8af2821308bc01988b5115e12ac453877d0c92005c19580bd00a206dc0e2808102122d2445f41c5837e08720dbc097068e1fbc5ad82e882cf027c0278297112e16043c082e705d222dc0fc80f7076208943778afa821322bc1758a7d01ee324c0b388b681030ccc19c82e7114901f621e8528804700cc6628051002e071c3be807d00460c5c333866d065a0204434886d10f6211c4f182c301c20b5c38189970f9a1eec0848413072e17842ac88850b0a1a0c3308b73167e125c25484fd035e14ba084c017065602f4434886d0586071c18b803310f60cb442380e105ae265c3dd8703153a19b4028877d10ea04245848017037e21d43338051036e16142d28559110a0ff431583550ed506de019887b10ea12ac4f180510efa0c145568cef0d0629f444282eb192621f407b8167987e1e6a084c0bd10d2278c0fa892b005215642088585155a1a14341843d110902f6002800f03e9020603e80230066331402886b30efa192433380bd002e07c40f483e906560c5c1f680330102229c45a8889117e22bc25586830b4a2ab43dc87c10e221f340b388a5067204242e1846c82cf1f3445f8683115e028c2e1847f06661e7445b4109917e1fa445582c9067214d42ee81710b860c4426a89ad084e0a742bd40bd80a216ec15d86bd0ab102061968317002e071c019877d010228cc05e85a5039902f666f8649039a1a0c5158aad05e61f1427f8a6881031df4324801703e207a41f4832d062e01440e38033010224fc4b288f510c612ac16180e105ae265c3dd80a30b2a19841828685036e210c0d785590e0a017420483fd057202f2051c3bb04262af464940818efa1924196831700a2005c0e380330d06020431c82c311d6100c47284ab0b4a2ab43dd89a1060a119c0db8be881030204199889706920d1c0a286050146036e10986fe81471a0c5a48923092e1f6438582d70196032445c81090949020634186490dd61e74174858f0bea03dc07e84a50cc20c143dc883307e620ea03ec033198a014400b877d03aa004400980090ed221cc495855913d211b42dd822b0e9e2e6c2558b4905e60ccc1738552804700cc6628081002e07c40f483e900a20254019877d004622d403e855908120ff418282f30aba20e203ec46d0b7a16ec11580f3126a259455e8cdc8047014404a877d0d0a192400b81f103d20fa42548023114e01f42c2846d0b7a16ec33080a30f7101f64538051012a1df434286490ab20df420283970ce222bc34c88bf0b4a10ac33087b90f861f3439a83c5075e16cc2e1840116e60ce427e8c811149008e028809509521df4342864900460c1433082f30b0a15642048405072e0ff43388555082a16942ca88431166236a011c051012a12a43be801703e207a41f480330f721f340b380cb01b6038403e8559081210141cb83fd038a107c011882111b205a203ec46d0b7a16ec0db807d039b0bcc46d407d8d0a2dcc17984fd0ff620a407f807c82cf1eec4d08051012a12a400b877d02ce18e41618cdf08ce0df42ac846d0b7608ac47a88b105cd059e00b81c70f8a1c2c17987bb1342014404a84a903e207a41f481ef0efa0b5c1828a6d02ce10540db855908120ff420f8825063a20aa0dbc46d04560bac17380fd06662d244214167802e07c40f483e900a219c456284d9080a103459c8559083e339441d408180a202540198cc5002e071c3be886910da21ec4f182c30d0a12a40408671191a1014423855901c20c7c2c2881e81031df400b81c700a20254019887b10da0b0c59f84a90d0a278c3328415110a02040db87c50e160b5c0b38b08836f2cdc330857f0b4a21d2040c31f063a211c43381a303d607cc0408cad07d1059e06580e1108e068c0b4816300f62a8444e409588321fda034c1b1112d01465aa866b002e179c008800900261df401981d500921e642f4866303ea07341798552802f00cc3be8095002e2d54439855f0ab60e5c20283a500a21a0434286830ce2323445f832b080e16ec43482f9114a21cc20283fd13e2209c0d780690af203d2028c033002e21cc5aa855f072e156c1d289bb012a) (q (ReplayFast.packedGroup 6 0xd842cb816d0b86049c11d86990541170e1ac82e887471e543a783c30ed905b61ac82e90cde0d643c08361029a03f4093812102da0e8c265841887470e8c07c855e87470e8c3e345ab8b56217a2dcc55509920a822d9c06b109916b618e89a68b57054c264864712d516a63de86608b2f084c53e858101221cdc47786050b8d164e19581f68aff071c065802d05ae1e5a2bdc68f0d0a26122bcc233120e017440845778c8222fa2bac4af094224fc0a9896e874707c41d140a7835a067404e404580c6011405382d1031d048e0d68443024515ae22185288ad308341f0456781ce296a2aec5130a6109be21e826f0a61156e27784c501da26fc2978acd02c515662628c01137d15162dd886288af132459d4449898a1b9a204c7b9153a121a1f7c72b01010dce1548900815302a429040398a061ee454e803908fa0dcc3e187770f9a0e4c1118c2887cb1f3454e85030c6a12042b58be6874321b441588df11ea213415d869901490b6e28184a10d0a0682092c2f3024a0ce445341258a061a1423e82f305f20bec09282d105b60e8431e89270cfa0b7a1d0c2db08fa049416882fb05f20bcc28184a10d0a193c49387d30cfa2734330858905bf22d44138869115e029c45d42db8c7e193c34284a1089e049428182df0f72198449387d10fae1cfc502863105b6159c36f42df8d0a0b7a092c2f30d0a193c1f288af024a1ee41d041258d0a0b7c09243e585f20bcc17d83c10c9e1a1425082f708920494455844f0a06249c16f87d10fae1d443b887b90e7e1984502863105b60ed436f872907ca136c27081b70a72155a1f2c44f08ae1c7c23284610a3e15141f78d00824b193c17b82f305f20bec22484a10d0a0b6445a882710d222a409283e5115e10243308c4d0b0a169445d88bf152a0aec3cb820d03d215d2204c685181d0f96250868508fa018c263873101de1e5c106867f0da222fc45d8c0f15dd0e866268556824b0bcc17d882701ce0bdc45482f910d2193c3428409024a120c45783e508f621cc1d088bb181e3132241c063098e04da204c0e7000a13e4528865308f6131c2048017075504960cd80e710e605145f681250191112628184a10d0a18bc31e863f0cb6249c3eb87d50e6a1cfc3bb87330906120407b83af117622d44138869115211b40538a95115e15643cb80e7115e22ec2368b810ab622fc5d489c30d320aec224862a8ab7140c6148a450856061426c812d08f6011c50f4559917611b42bb88170b9a2ea42f78c968aaf005c45d40a98152147a2aac4ed035e0daa217cbcd05e1067e20c808d085e067c04c83648aa70aec2a984ed06c9154e276842e8a8312bc33045338962014a28cc3030a32221a293c441034a1324294451991820c04179890f1292237228ac4150a6513fe031894089ef225c56f88e8874b13b41d244df86661f9a26ac5bf08820f7a25ecbdf020a14543d044a7842631fc35a44a58956167c1c186430a962ecc2a78bd10c6a14ec00c80d108c21ab426f84e7029d127e32189a114261184231845108a6037c22e81cf0489119e4d08a1317c9117e07580e50ed9063e30180fd031d0e361c681f2886f0af412c43c389461a142818092870f07841c38550832b1a2460f8a70816714dc325809f0b3218f42eb87b90f761f044d78a130e662a0c2a5861b038e07843a483c30782248415081f90165012e0ca804a885f225c0d8808c884f04f409f8244883f1284209ca5f124d101e1598ab088070604297428582ee0a121f9c19f036202721f8c44107b90f9e2238122874b111c2938810850b0a1404e43978f3e17fa1c8c4f110ed028e047878280a304140d781350067017c44b8780804b11041fa84bd077200cc41a852907ba2c3c012403389da06c40cf862880470e443928080802f005c019877d0046028c02881e90687333c0248c448147008c00b81f119a101463be802310ee0fa41a18397199e008c028877d10ee15fc45482f3014623121cbc023068600cc481863f0efa21dc1f48051002e0e5c43786b3115223f425582f3060a231441680fd05d60ba4113822b066608f42ac8b4907fa1894486439780461df443b83e90442008c4c7875d19d10d0e3be8033060d0c9602488b48117022c34b427d8116256a0ecc08b03b1099e0458b7c84a7022c400424b8116117a122c08b1339089604583428447022c596421d8116127a10bc08b0df90856045892e83eb022c5d141f38116276a0f5c08b0f9507760458b4483ab022c1f341c581161a820dec08b0d5106de0458742829f022c3a0414781161aba084c08b0d9102f604586c4812b022c35c408181161cea03dc08b0d61012e04589aa8047008c0b381d500a2012c04a877d00f6194401182210066331400b88b50d0a165c254866105f21ee44528a9d010202f407b8105157e22da05ec2eb05d20d1c0e240818386008a03dc04b004608840198cc500a204240db83ed012a15fc0ea88af0102212427d85f70b02068c03d814702d1020604588a70efa19243428033116a16ac55687b90f9a2dac3e187770f76268438887c509521fa44558051002e071c271830b17ba209c2c0809f011e06ac05e80d101be053c0408639059a1184351837d0d8a16b45c188be829f053c190842b111222fc34c88ac8103022c3f488ab04e61b144ed86a3048a150418781bd03f2) (ReplayFast.packedGroup 6 0x125c2bc820b0172023418b8971103a24b4460898508be21940a98315097e33142c7894112ce23dc215868f12ee138c16187b90f761f0c3e0871113421ddc39988ad0a3e149412088a2804f012c0b685e7045a04b406580b9011a0c5c2cb82bb11aa08ec2c285bb004e25c44a088c111ee25fc18a82c30a6e259c1c18a29115a2e9a013c597017205b404685790416179c1168135025a0aec46a836b047616142dd8613045e0ccc0658497004e170c3428247099624d431f8661065a1ee43dd825910a5009e05c816d011a15e410585e7045a04d4096804b05760dac44b84bf074a332457f802709cd091e309822f0196125c2e186850996091c4b0863f155a0cb43dc87bb10be09663e689a109c60dd423242478a6e18f433087b90f761f344d08375023223ac67e88b4809705b42f3822d025a032c2bc81f9017202342cb8259073e0ba41aa823b06320f940258941130a126c56a404b848e0c640b685e704b20e7c1bb88f5009624fa273c571065602221bbc5ff048f0c6405c816d011a15e42f3822d025a04d412c82e906aa225c105820f148e05740728607074a0052025c57903f20f942cb816d0bce08b409680cb09360c6405c808d05d20d5411d804b0a8a217a025c5970af207e42f3816d045a04d424b80b9011a04b412c82e906aa08ec2c283e5089e18fc2b986d70e26032c18c8897013e0ccc18b834f0226155c31b83770a7e14f42ff830f062204fc09d804b047e0cac450404b903202f404a8b2f0de61b6c273804b048d15ce1d886570ec21e2c4e686950ce615ca2ffc22d017205b404685e7025a04d412c82e906aa225c23e83a515fe009c4568577811215c6206826e8acf22fc2dd88ba8aaf126c31f844f0cae15c43c486df0586155a1f2c319045a02e40b6808d0b2e15e42f3812d026a09641cf84c505d20d5411d8585112e027c199820b03f20c5c49a89651232202455788eb0b7622d442c8961058614dc4d187910f1222b438a8a13113212c40bd8252863308b40b685970bce04d424b8259098a0ba4199831912ce0e8e6628b48863305b42f3822d0b2e04d424b82e9066618fc5a48318845b15e40b680b900ba08b4408439f80c6132409a42598b2e195c2f380b902da02341cf83a300c604d424b84c704b20dac15d89850af615dc4b2844f065a218c45f88f507ca191a12cc6570666225c1aa8259023626142bd85770b0a104a1d1c47d0bce05b41d18567112e017426581348acf179c17443a3873e179c2bc85670745179e2bc820f0172179a2b3c579041605b405c85ff06d6225c02e8b81047616ec2b345ff857608b42b3812c8af302e40b6808d0af202641aa8c6a874702e40b68597041e082c2e183a300ae04b42f3c10105c62a6c04e43a387ee11f41cf85e702da02e42cb83c3074624fc07e82bb170220422f3c16d0172165c4c282bb0af20dac105889705c601745c08135047616ec26585c387ee03bc2f3439f82da02e42cb839f0af20dac105889705c601745c0813509420dcc26380ef01ce13fe2f386410f2d0e7e05c816d011a0ae41aa87e686e7163c304857b0cae0dcc3dc87bb134230e42e14373998a19820b6c373120d049e1b58c5d013102e609385ff041e24040b6839f017225c20b6c1050f6613da05cc39f0c3e250409385ff041e1894480839f0c3e13fc08f8101013208ec2c282e306c6027407e859708fa0b4410581f90172235423e82d10eda03bc017896707ae12740b6844289ff13fc09a461f8b2e049c2ff820f120207e4340855f01ee187a2afc4a3076216543258638873f165c32581270bfe083c31281f90d020e7c2af80f70202047c04c823b0b0a18a41d884a30c73255c3dc86610c5a18bc3c785708c5317fc107855f020202740938625023e03f41cf820b03f2165c31c80ef0c5118e623e82d106f20fa43a786c307ae2e6c05c844316f21de2314c1270bfe083c312855f023e040404c823b0b0a24041718363013a03f42cb839f08fa0b4410581f9198a18a449a87b50172235401783d7088612840b6462981ee192c340849d0cc21ee454e8abf0831157e09385ff041e240430f439f8abe049c2ff820f0c4a240410581f90b2e18a409a8c5d01fa04141718099013a0b4449b879506c6315c1cf80b901de00bc2c2895d07ae110c254816c8c53018c02e84f7126d157e09385ff041e24042af861f8bd204d22afc5970782049c2ff820f0c4a240410580fd02020414171811f013202743ca8363047600bc01387dd0c3e0a84337855e8c4b240445c897b026117fe4da82330bd3017438243618d020d844e88699083224fc0d0c4a10a0606821b0c6990832100432083c2824f049c20c435b92de248c4b84127824e0ae41ad87e6824f1a642cb8361024e05341b1889700ba08ec00b82a08bcf08bc60580e707450d861b082bb11a90d861b085e185721c121f2c2c30ea20f943524361898e054c03181270b2e192c0a684970d020d8c62b82330666225c17185850b7a07e41058b8107ee19843dc87bb135e1f344d08361124e170e460896708be17821b0c96f0b8625c2093c597092e0d841ac8781024e018c26384c918ae23542de82330b0a07e40b6c64b0d020cb41fb86610f721eec4d0816d118225c44b385e18c8e21920b6c9af02da25bc2e1c2f112d505b62818c9f12ca218c32388be824f))) (q (ReplayFast.packedGroup 6 0x27c1998497004e18fc0e3859702a607bc0b78b490d32106443188f5063e03e20b7c681092e18fc01381c70b2e1a6409d41538d02009c31f81c70b2e1a6409d86810b2e1a6420c82d51692104a05fc333092e18fc2cb88c1169202fa09fc2e906b2083c48088ad045a009c01682270456005c508413b930a219447b83ff166d03e631f80f9169223d207cc63f0c960b0c16b8b490e061c2440c892910c6228438887cd1366022c18782730cf611ac121838a817f1a6445f403181f21b6448081bf02a600c43da80bf01fa331445a822d026a032c0728859027605bc172413b92ce125c40485970c96009c0e38333112e027c47582c304520c7c381899716921c443e687bb12ca0c4409f813b04621a14493867904e619842b28b7b00f508c625f804a82df009c11384970b2e1e041b5895d08320dcc34c8964806303e40a986d91202009c2cb81f1006200b4014822d0c4a04040828099013a0b4411c87dd05c62a6c28584cb0d86094a0a9c1bf0db224040138597062a054c0b781f1005a00a40f6822d06ea03dc0808099013a08e43ee81f905c6108c54d8231116e25c44b5889b142a1a644b742318d02157c1b08940837f009c0df8a57013206561a48c6a82df17840a9816f098a08e40fc83550b2e0c543ca874f0142157c07b84ff045905be0a983550b2e0c5436c8901048e317407b8099013a295c11c874f0f2a07e4171855f0d022a6a0a9c597062a0b441aa86d91202131c5438c5d113e026452b40f98b2e192c0138585045605bc0a985bf0b7a0b441298231098e30941fb80f907ae108c1c6857b074606543ca80150eda12840cbc503032d065645c80ed019615ec1fb8027038e165c0f3873d06660c640ca83cf0826175c1f388a28827165c3258027038e15d445f88f510c619841ffc99904510f9e32585d70bea226c25085a8879f25fc4b5897d09422d220caca8312fe06544be43198af6192c3bd8a130f9a1eec18c835a8747225c226873d07d10e362cb815305a2131c1eb844302bb225c17340f9984a131c2de85bf02a6009c2c2837d12560f3c0f380f902ba15ec1fb81530b2e192c01381c70906032c07682590cc215d425088b712d6226c4768377858616b212cc3f70f8a1eec3858a13146a23c445d822910bd03e60d78c5d01f20d12118c597004e05bc0a985bf0b7a094c115895d12ca258412c8230868b144c2964259804e071c2cb868f04b21ee43dd87cd14262a0c2eb889903ce1ed407e89670ee60b92118c597004e05bc0a985bf0b7a094c0d7839f01fa1ed40f3823112cd094e1688031005a07b4129895d12ca258445a88991912284c3dd825904ef06bc22b425989421a3c5774253898e11d41ba88b907ae0ffc226423187ee192c4ae896512c222d444c8251191105be013822b0462165c129816f04b2331413b81f1005a00a4150822d020a259c4ae83c3035e155409b8897074a2bfa13bc027198a08ac11885970f6a079c0f48a7d054225744b383c3035e155427688971292111c2bb860684b3165c07e8abd198a2864172895d12020ccc4b384a3026a0f0c0258b4912c905be129835504b20e343b68597045e302c4b88585004e06e40f381e907ee0a84304881d125a228c4bf88c1171a0c4c18b88f702de1464432416f8b2e14dc25183b10c96009c0e3834f05b20884161816f0e061dec16b8a35150612c406580cf0702174c116824501ee0dda0b7c2c30a6e0ec438889af134615b413b82050dd21c5c3cf860104860c3c689816f06890e3612c83550b2e08bc60582530b0a192c01381c7071a203448e8795116e06e40f381e90c82226c150896b0a6e1a644a488ed10b60b0c18e83a3095e1a1433087b90f8a1eec3e187110f9a1c2c509877704e618cc16b8a35150612c406783810ba61f3c353842d00f50e8e26283a2871b0d542cb822f1816009c115823109460e340d784c506ea317407683a30f2e144c32083e5002a158c34187b9166d0f960d7855509da0f9c44b43a3835e009c118859703ce07a4150855509da225c2238b470a510e362cb8c85078618f4320856686ef11542f84375835e131409b4253804e24d41aa83750e9e07c41294375804e07a4129c253115d0d5607e80e704590c66250866084a7165c1508941127614dc320822f181624dc48887ff004e08ac2c2864b038e2394161880504b21d3c0dc81e70e7a224c1998897063a027c34c894910a6097c45c80cb14520b5c381871119fa0c3c48b825308aa090c11f813b0719097e24b84c50d0a104a12cc02700622332123ca190b6d090631288b9068e1f9a116ca19120204b2114c2c312d905b61d88afb18fa1a320aec1ab0e0902e620c836a8097225c15c802714322404025812d005a154c27683a515fe097c0ae85768097009c114805d112e0b92013c0270bce05b41168135092e165c12080b90096054c18a8781127e24d4199863f1691012e1208597004e012c0b685e7045a04b409a84970af2082c12340b98482165c013804b0bce05b41168135092e04b42bc820b0172091e4b7824712ba18fc52e8b48848f039c07787948173165c120802702da179c116812d019604d424b80b9011a0c5425f878106660964196824684b30e8c4b242478d0a0f0411785950c9618fc5568b490f721eec12c88628483165c013804b02da179c116812d026a) (q (ReplayFast.packedGroup 6 0x273462688af0886112c3f183df038e3412049c049020200c407780e70f2e082c052847d013a024c2e2828d0b8d024e00180a5004e22ec022803101de039c3cb8049020203b423e8c6f1182027405f8c010d0e082c06584c50fce09fc11981c718820fdc45d8a3504b2094462681208093011400184c501f21e8409a4045806203bc07387970372009c45d88ab014a11f416c8221008e018c08f88af0e9a31bc46085370b160ec434383f70946313404987b90f8614244d78735124215b41e385fd0bf60e0410286ed029d00c60018448804f000c0138031116a13141d34031809201140528691093a00c2024c02700ae000c09384c501de04ca022c027000a150c00188bf0ace045c080819d164a131409340278a86009c07e8101008a22fc2b38116808b009c07b88c10c92029423e8049116a011464988af0776128c1d8847f0f721c9c316862f0f1e1642013c8c10d0e150c00180a508fa044c110860305a2009c02488b505be128c1d8847f0f721c9c31685910ab21e2c3cb87d316c62882013c8c10a86000c45f8567004e1e5c19284c501ce032409881a5033a0512044c06309920fc2001c0a508fa000c07e8101024e02240228c93077604ec2dd81288277029423e8c930776045c094c4011181045e155802718e21e5a044c0a509421a4c001810101ee22ec4608117013a0174094808904261ad445f835115de0ebc2044129814a23041fb84a10d2619340944117814a230445d83f709421a4c3268003020203f408b81298b0a0cda090c547115d045e052847d017e018c02b8c93115e1e5c1e1860e817f083c052847d14ea08dc11c81c705220aac15888bf1112096c2e3408980ba22ec1fb80a509421a4c3268127000603f423e82d10b1219843dc87c1135e1ccc05d88af134607e4044823911120af42cd88be817701742638a8707ba1e5c10584208113040407e805d022e33ac3cb4075866a2302018c10101fa03dc052847d0112018c2de818f00ea0b443cb81f1017600c411b40898c9a11f464988af077616541d88b011559000e17481270006084c10780a51182140c3498015114e0d2c54c81770cfa02240318a028007000c4028a1b0f2d000e00180570666029423e8c6f024e2304077812d110608cc11c81f10b0a0fdc12f40a5814a04842608c07017d049e45a8049118102fe05f80a5020a12540c18511024d04860528abb014a29f41098121186604a4117864b0979048605f80a5020a04d4031805d14fa083c10981210139049e05f80a5020a12fc53e820f042603e43d0809d073e04860c1822f167903e602e81ad026902fe3c080a481772a7c05d8ad8814b0054390890481430a8c5064089915e00542ef4031841e0272013c20b19a631fc15540158bd202fc53e80bf032a026411c8585006218fc2cb864b004e005412380f701fa022425480a501f200b405087950cc21ee454e815281f3005412040a5817e065404c8239014a16fc01381e903ce00c404484a9002a091c07b85850c7e165c32581c70e7a0ccc18c83cf0af62a0c07c866107ce1ee44b78a9d157d029601381e9038200c404484a9002a091c07b80bf032a026411c85850c7e165c32581c705420294340861d0cc21ee43dd8a9d1342284c09081370196049c57d8abf09b9049e4b5891b126d0486480835d051d029605f8195013208e401381e90b2e00c40448015048e03f407b85850c7e192c0e380a5026e068c09088b712e2216c4b589370d0a03841c182590a81048631f812107860d32090c8af1282214c55f8c030c8d029622d80a5162d022600a80bf032a026411c80270b2e02240f481210542144c1f24121804e00540d78137048e03f4018845b162e10640d78137024e023444b815f0ad502260138015035e04dc016824701fa165c16880bf032a026401881c712561e5404487790f4e1d3c1eb8443112e164c1b1408980621274013802d01fa03dc05f8195013208e431f85970c9607bc2de87970eca1d3c1d888e315f60b0c18e87670e1615fa00ac0bf0112201400a4089829a02fc0ca8099047200c422d80270b2e001c0f381e9024219fc26585b9074a13b444b8aff0ae202940444121804e07a40f38497017e065404c82390b0a00c431f85970c960a84264873d06660f3c18c857b0cc21ee43e6835b124e03e660288c0802b053424b80bf032a026411c8585006218fc22d85970c96009c0e3813f002a07c401681ed045a03dc07c88970b720dac1b184cb0d0216fc33087b90f762a744d08a1302420cb409d85ab157e322444d413b8d0218fc196886501c204ea090c96f157e2e3207cc1f101f20f4c265804b888e0a8200ac14d017e065404c8239004e012c340876d115a1a0c0fb85bb0029012e3ca814d092e02fc0ca809904721614018863f0b2e192c33087b9153a1f3402580f702422bec1d8874f08ae054e55f876c80971e542cb82e506661db449389230096005209fc797029a125c05f80310c7e165c3258027038e07c401681ed116e22ec116888901ee04040b68099115e08e42df8457117e1a3c59b85d7188d02fe05f82e3004e089c107890106c6199c1b540f980521f7205fc20f1202082c018863f08b6009c2cb822d026a032c016849705d20ccc44b813f011a02fc07c80e508be24ac1bd83e9169207345cd82310d86132a07cc681112e) (ReplayFast.packedGroup 6 0x1eec0788a130196035c61881c080ab0cac064805500621bac1ab8897087e14a2044cca11059015606586e701ad003e4138b3f194220b415d84c3002e0d144138b21001e0dac02a80b30095003e650882d068a130c19b8913001d01564198ca1105a0cdc48984c3002e209c59080930576032441f81df0c820d14415832d10420c5c3ed882f0a6214a41b58333112e0d2404f81b101121224103821308de183c02a81f704690226650882d066e209c48980c9002e20fc0ef868d011220e20d8c2c30ef61e14388870b0116037416b400f857606c41ab800f07e5024e15d84c3088e225c049800f841e13dc007434589860cdc2d143419642067c59f433789e2201a19ac3f50b6909364038cbd04990c962f18876863329ac45b42718c3609c430a42f78c962a2a001c309104e0bdc48f800311490c5634e86608623140c22788fa861f110434d42ed80260024008837a85c7275c323421f94ae087a16fc4f109e6215a16ac68f10361852165c53d0b95036e06d821312c50af62d2854082e714140b942b19176167c45742ab85920ce418742a3896612b445a84b5025622ba14dcbb5015202f214ac8ad01910a3e15b80c884ff12642304279918a2414092890e84eb0cac064421d8a6e0e0c1c4821c84bf0c141798821002a212a03fc34f044203240a282af00fd096e395826684b321dc24542538ba6176c0db42518c7a167c1c34247814a302c43e42438a0219da120c4db08c108c6230845308a20912116c0a510d908ae13c8c2c840b09d410242278bb6174c4d0863d0b3e0e0c5de849e84230c8448b817b084d07c60988561026503c63e287bb0e16284c1d64077807201dc078832d11fa0cb445484f90c2203b45ec40f1807203c447e88af03df0c141798303106606fe465801510e903c603b84f901e206fc00b86710c2217b400980ed11220c1430541bf80ee04ac0df81e98a2a22a20dfc0f100ee13e40df8610839b0a7454041c18b3203a20dfc69901da06fc403804d0d6d06fe07688bf03730c1442141ad83d227da0cec2f910f903c603b839517fe2ddc27c80f102cb2c84643882681e311ec59380f104162cfc0dc4161824a2292096c699116a0bcc18288d1062620e2063c5f507661cbc0638a710c2e02ac0a3834116a5031e2e885d9020e19da05dc95d024a234201cc03900ef01dc043c87b060622d203bc90300ee20e418288b480ef0054079405785e622d201cc161065a01dc0ce89e3065a0f0402b89f1167e32bc07681650d021a643208303095e2c24442888710fa1694642886d0cc21ee43e68b8316d600e404f858080af278c27c80c900ae12bc59089490d021a6432083051086211421585a50cc21ee43e287c3010e1f34385873510560c741618b6b017611ec67880cb04161cf416b82ed0666071c0ef8235124611b441f40bb93c621144a486810d32210c4158b8308fa0cb41be83c509ee027c0d382b90d9a2d8c1b140878782133c41d80bb1249015e19684f9195e194c0d180ed002a058c0638b81025a015c3ef8086833b0cb403b819d035a230445f804d104e005465788a5024a22da0dcc0ed0bed06b64f881ad104d058645484f902c206e45ec80ed08f506e65ec837d0192005c657890513c60f0448481b914261eec62686810d1e02e20b0c3c1121a105400b864118be0bcc5ec886f118a32bc0528c9301721e4c1e1890e817303b427c80b9034a13142ac8acd02c230ea0dcc59f0bae03a20d6c017078203b427c802b0ca5067627c86991121063e108823282cb13e400b8cf481d3077c2a7407789f210640d4855b01d2004c00880090f8e201c182807681d313e43388ac50816103c29880e9159a05920b6c21115d50326064816d111505de30489ff0b7e188a0b7c4b708ed05b6179888882bf132426a41558b3e15043f987ba828b185c0a2861482a70b2c0aa403f807e2f7a013c44f0992024402f8027177204da091c1af099201441b38349112e144c091414d92a60d9209dc1750139032606488888097084c225804a8193032409d41178972045a0a2c0ab042d04fe21786ea82772224180888e825313f42818c01082e130c220852a824f112c2b441218a022e5c5da80a907d6088a064c303060a032443341178772145c24681810a2103c607480f107d1043e2398bf107fa14a207cc44f0932140c2c140c9802a209205fc1050976302c11784910f0229f425e8289030600fa05dc47d190a1c6205cc1a5098a13bc29740b3912e0d6421b40938832024c41e836a812706c405c4089896e144a033c68b15ce11da007c2e506d6043c0d88175000a003c0fb823308d2019a03ac21308961bac025c349112e026457840498c8e03844e040458b7e0222018c64506ed009e04e803f035a0a5409a83af15a1000e0898075004e000c052847d006203bc07380ed0f2e01140248101023a33ac04980bf0166012c45d858907ee14dc1688889098a02ec15e88bf0542175c34883d706fa152c3bf87ab1896230205dcb470689012e221804a8167009c1fb80a508fa02fc1688093008a00c407780e70f2e01240808ceb1112082c22d88bb000608e405d8291057a22bc45f84a30d2202cc39340bf8126011401880ef01ce1e5c024810119d622241058003098a009c45d80a508fa1ad42e388bf0bde19342cc85d70d220a6c3d487ab1426)))) (q (q (ReplayFast.packedGroup 6 0x97c42440278f7626843dc8a9d004e027212fc30304be211a15ac275052a24041a3820906c908965da82248567141c196884a80730d3c423809b0072096a157c4730d160eac21e84eb17fa14a20a6c14d05d1087e10f8238854f1f6c3f687f5002a1f82061c0c30d8d0a960a5888481a3114c0688464843b0e3c10e428d8c862dc42a78a2d0aa21754125853b0461093e14683be8193190c1c18b5c80c301840644077849e01da01cc24f0071028605080c8850f0a1c06442a3880e0322150cceb01910a7e4e280c885372994064426995d20322132c8cf0191098e3fc80c884c31e1c064425b92260322126ca630191090e1278a6c8467281c064407980f20322113c2a70191082615280c883ef0cbc06441ed855e0322041c24f0105079e13280c8837317ac06441b584c603220d8c2690191066e2f280c8832f07b4064419383ce03220bac2b30191057615a80c8829f0ca4064414b917e06e40a5890d002a236c17988be82970c0445f414798360bc20a2c097033623ca0a0c4bb08e626fc34583788267138c28182e281ff08cc11a8063054102d62d783b900c6112c09380b4801b128425784a9092e278c1798303028202fc46988d111962c24031800d0772112c09385af016b2a1c44f400d93c612a425784a10606050417980bf1196234456d89e3092e12a425784a1060605041798301018202fc46988d111962c24031865f0c8204cc08180ff11ba232c04c87ad14ae16f446b890b11b6125c0a280c914ca00340fc828305e21e241958a1304c2098c615840f0b9a02d423941458bea278c6448a150ef6146c604413380c604cc09a89f9019624040cd87ad055208244858a57001a236c2de80c911ae00c446140bf814a21ec43e8875017e1d520a0c2f3096600b441440c1918a029443740a988a218fc28083e30c921a2418a86610bf21ee43dd87c30f9a2e244d0877707d60a6c5b78241028a02a4290807b0e461b4c00d814b01821a9c5ea8140828b12bc3f8413f8546209a062c135018a04da084c0a700f9036e1118428818f1a3c40a40b18a6e17d432a87b90f8226bc3e68733185e264412183b3018e1cbc395870104ce185430b8431053d024e12d83b680ff190c2cf8aad07061eec24f8a13044e2f4203ac02d1642209a030c5eb06561a6415b8287122500b600787db105e2eb4650882d005a20e457c863f00c2210c3478cef1056024c03f80750cc21ee43dd87cd142621145c18b6b01b620fc3758333112e2ca404f81dd017901fe42280611086003c347802d15f220e431f8b370f821ccc3e2870b0f721f344e6858f012632844168cef10562eb43ed882f17062dac2fa804112462dcc121883b06661e7439e87af00fe0b2c40d82d50c32176414e83cc80ff20ac3ed80c90656209c03f882101c208a2049cca1105a33bc4158221001e0184421868f005a20e431f8af9175a1f6c41781c7104e024c2c78b370f721f143dd87c1139a1f3435d89a10e6621145c18b6b0bea0104491824310760ccc3ce873d0f5e02c4064814506560abc2e6807f06c632741348821030a007c27180e1063e2dfa058c58f0d1e0b2c40d8cd905a9024e413800f108a024c03ac5a500e9024e10981c70d1e18fc5d686610f721f0c3e6873501b620fc0ef80c9055e08d4119844b008e20cc1c18ace80c333bc00b883f194220b434c802d107218fc0078af9175a0aec4a4882109c601840468365030a211419988970d0a042405889df1066134410384fd0a060554117883b038e2c142474061994220b434c8949104220ac00b883f005a20e431f800f15f22eb41958827019203840ef82290e12265c4d987bb156e20cc43f858914121982021c5d70ff900b64138b3f002e00b2020c58f0d1e065a016cca1105a2eb4007883f0c7a211434280931066018444b873d0dd616240ae81f9041e002c3d7805b073a010442182bb0d3216fc1b587a504760614211802d08f611e426c849700861492020c685027e0bc424b898b0f16010457b4061812620cc650882d057201840a38213089608e20a3cca1105a024c419810910862114007883f027e09344c5413f8b321a1431e8bad0cc22d243dc8333135e04fa084c699086e21fa049cca1105a20ac422800f0d0a20fc31e8bad05b212bc2cf86610f721eec3e187110f9a284c39a87770126210c15d869912922084084809f028e084c2378cbd18f208d42be891303ed051e0078b6b044220b43ed882f0a6e051c1998b290cf619e42fe85fb135201ec0f986bf0e1e0e0418685330795051e0078b6b0fb620bc574836506d6032418b8185104e054416183f904a609cc05e410985760f0444b836b0dd606d411783c302ea05e424a883a81272eb4422800f0d0a3284416882b107e167c31e84af0cc21ee43e68b6b0f821ccc3e187770e6a26bc22d87db105e2e0c049814f0baa173c0a3842b02120f340f986dd185231840c9414f8856088430d8217028f027c44b813e8127003c21587db105e093c2eb807717c2185430d88210be60a741c98c610d9a051c60e814e80eb01d4419400f8126003a06bc89706c902ce2cc883113362ab2049c4190111003e007882680ab169432089e30d062172007c08906820cac0648b3f164220ac4a48821062e0cdc32089e3001e210c00b848b100e20fc34185990bae077c02a84970cc2) (q (ReplayFast.packedGroup 6 0x3ac072879882931a241c940f5829203d2042c1490109020e0a4808282c7058c12f41f783ee097a0ccc19904bd01e603c825e81d703ac12f41a7834e097a0d1c1a304bd08f6196825e81cb039412f423389f6097a113c671080a0044004801306f1076632281d883a7190c0e9407f895601fa112c6430495086632483148083194402041558c86055207ec00501f9019e3268066818f169c06340f18c8a03c2088c4e3022107ee32581fa83e3169415c41c18c7a0b2a011c3710045010e2ce804283671a3c15e418188a209020bac5d7038105a62e886ca82b7192457641598d56057a0a6c0030299055e34182b6829712ec67c412d825a057a028c4c900a104e60a58b4a815f02bc09c414d9152317c17980c0827719243418add1392313207ec0e701f901be0ab815900de109a08ec14d05cd044606c818b02b1000e180800282130c1c17140b5898e02d2054c4db015102e60f880b7816e0bcc46b8303002a220205bc305107d025e0b4825e8123174c367408f888a32e202fc08f0886017c1ee8135018a0ee4088407d808a243203bc045117d019e342841e80930bcc18181be804b0384012401d8c6e0b3c166801d0d4d0116024806705de01f403b82e300920c942618045180219c409580170172029c572822680cf01dc03e80b71106019c17382e9043204ea03ec049098601146008259087a14a429884c5096e144c007826f03020ba4184823c80ef130c1718049064a01146008259087a019c315862708de11c467484c502110116024815f0092005c17183071152130c43b843d03e2019c304807710de11bc022823280ef012462f4067802e019c22082e30092130c43b85e3050216fc095834305c5019e1718049098608bc43b83910bc619c4112815f00ce0abc262800f00fa0a7c184807680fb130c117804905c621dc1c885e30ce208940af8067087a0a0421c8ae502ea189c1628091012e06ca033c4b702de124c03e815b023a019a0d9c04909860abc26281b30ab90896261804905c621dc2f1843d050210e4110845b060e07c447e8225115108f617d88c4844b1824022822504be0384255838305e6237c18282c3001e1ec40604225898613cc14f4045808a2f620f8c307121107ae0d7836c83a70e0c1c4838f03d503a629c85d30a99012602481d301d2130c278843d035e01f429884bf0a2609bc0c082e90217042c20e41d382ce0122074c30b001d01260f884c3044a10f40248869057618ac313846f047a0b141458555001e0b9c643404989860894278801703e2323412f825b087a03a4440886d03a60b0c13c849716122cfc18784c510f603840244279898613c403e81af04630c1400740e989860aec315862708de08f41628097060a03a400742258ed221cc18282f3001e005458641f183e2003c2f1830510e507c62f18873030f178c179830316ae00543b4415f998e240a099c9e30caa229207ec0fd03e1049e117874c81d31b942aa40c981921fac43740c9967e0c9c07081df0c8a278c06482a50b3203c460c8660819303840a484150192009417140c9858616ca012c32703be19144f182d701921c244cb89b30f76009400a80e90d0a191c330887d0b121702074c01509920c3c02884d9167221f2012c64505ae1c244d9845b0a8603a42c48127061e009426c8b390631049e323846b06fa0bcc58481198c1a234a074c64505ae265c3dd8707134a1c244d989e3161228b4330806306fa1a140af4049802a0c4c43a83170b3e0122064c1df064e03a443a859f05e6012443586370586032411640e9864e077c00a82f31196167c66f80498706191416b8a290e1218d44d98118808b077c171845b060e243407480e1064e08c40228497095212742208905060621bc06085bf00c6049c16083df0b1214dc1be8a28808b0c0c22d830701c20c9c11881df0c8a21bc0a487f508b6278c17988c5018211f402286850c8e140c02481330ea20b0c0c3818d0f9a0894493404580c6132402282d1042626042d88805162d08c60ef88fd0b3e0bcc462830310de030423e80c9192608c2074c2e30652116c183890d04be03a425484ab11fa13cc29340e985c6116c1838329065e1a1407488fd06561cb4486853707ea18d41718127120a09e4281823104260ebc1c285ef11f50cae171845b060e0ca4197868501d223f418182f30655049e26080630b7e0ee434f81268657116c18388c5121a21bc060806308fa0cac16884a68657044c19585890f250cae227868508b60c1c32289e30cc20cac3dc432f84be116c183890d03be191408984f30a4e23f42cf8383060621bc17988c5018211f42278c93046215443bd832b99fa0e82118c5370f2503a61c1859f08b60c1c3fa88f903be19144f186610f721eec3e689a114262ae434680e9145a15442e985db01c609f429d823109a61a9c18a8bb5072d0ca620a8303054906e60dc8768806700cc25e41a5834a097a191c1ed04ea0db2076c0ed04bd053e0a7825e861b0c8c186431f8982049a186c32700ee097a171c2e305e62302171c2e3110e2374460830d002a1d4a186c6f71181009e264806318ba009a02ec0a7026e04c402e897a85c70c0c46042d58c8212a40708b6e835306a412f42cb8b3e150212fc25f10920c0442742b9885612bc1e542b78c922e0a093c44b00c6049c2d7889e84bf) (ReplayFast.packedGroup 6 0x192431e84a90cc21ee417980c1089e33f446f410d81ce03bc3cb41038896315a05cc14f03da02e2075c4bb06a60e6c0a281370132063c48040db80c6112c06d8136803f112c24189010552007a072c87b002a234206dcc5b0132007a06bc53719060e0c3ad87570d762694346854b04ae095408840bb898e018c22585990bae077c19382f301e2231406582130906316c1c28861047102de00680ad8c7a16243258ac6814f29cc10f4019934212a432183830302284c23384e1003102962678bf0813f039408f8a1a813b084c40280eb1301023e25485990c7a0e0c6278ab9032e038c169822481170e24233408585e613a4018408380ca166409c407f80d6229a038c4430d3501be03184c918460e7a013c0a7004e029200cc4ab0706167c5f1854f0a962f4400c853b04fa071437181e480cb0194001890880970ccc491804a80d30d3c1998897013e036c4e34065816e22ea01cc26500d200e202cc2650332069c13080d680730d941b3820907e500d60a68bd88053079c0da80290109008e34284a11819006e45d81d707ee1a1432587e9115606b43dc87c50f761f0c38887cd03921aec50987770c662d0451a85db0036063421a823f03fa0cec2fe829304f5006e0a8806f0036008a010c42500e1007e0b689008027026c3084011800628e2003c2e3000b1a6401a83f5000a001c549866b13ca007a004cb09083a21a2003c007006a10ec0048007006a10ec0088035000e10ec00f8873002621fc17987ac800f0014335869900fe001c00fc1670ed1001e34c803507ea001413a823d00b2023c03f80210c560d7c238809d008a00e4003801f01062fdc03283dd09822eda032c3d100ca33e408180f50261007e1cc8411003e0f62003c0070b02002c30784cd0daa0fa201cc3b90a1e00e2010c611126611cc01083d905da1044552808280b319b4002404f90d20094440403998fe001e18c8b0902c1001601a83f50d32001c02c80050072004421d85e31526023c338807f08e210141ec80650626086c1a84039800e016401a83f50d32004421d85e3011e01fc0278620800f001c01a8699128a00e452183f5008a004c21d85e3011e089c03f862b0c420ab42f7804f0c1e0f541ec849700ca24041b3833302661a1433c87d3139a19845848c94809f17bc01c80350d3201141d783b9009d016601c80350d320fd4022808b00b202b4004843b0bc6023c03f86210bde0d441d7804f809e02ec34284a90622067446940ad815a10ec00440ad87ea011434c80090bc60e6403f862b0c4221042878313099a0f5202cc0350d320fd41dc80090876178c1cc862107b201fc238805907c2086c4f8802c811700d434c83f506f60de41f4808b066a0f8423880ad04361b0c15d831f013a043424a818302f20da2056c69906261e4c403830b0ed1022e01c803507ea011434c8b75024a2c341898793099a0f541ed844500c900e634c8035007213d41fa80450cd20bb400880090026023c1a882f50516022c615821b024a0aec3ca817f016a0432045c699009f225c08e4039808a1a141fa86090ce224cc2f188c908e60bb431e82f5092e12e42f78b750252049410c8b0d0b421e4c3b440358d3200d401c804f00c30454448404f808a00d401c86850c921a6400b860904ea08f445388af05621fa445588bb07ee15043dc87c50f761f0c3e087cd0de2284c5d88b6b00c221a420e8bd70116061c2818501116e07bc33c833b135201c40f9804f052e02b20f7c1d71156011434c86090bde189c21180710e720c2c1358c75104e011c48084bb160501c62ed84e500e20e041fd41878c921a142a087c30eee1ee43e684af04322ed421687a281170afc1858581104d018623782bb0c4617bc2ee8679114a0ccc37540398d3200d401c825b04ea01841828895100d00e61818035011600e40f7408b802e220400b8305107e0054518403980720114320868513c607040ef82f30f721f14388870b030e01ac18282c304522e1406580dd01161a6433680750cd611ec00a807f07fa2c32045c34f054e1a6443588230b02027c15f81ab15ae022a0c3c699030e21ac18283130059061e0c38281860a01d20c3c699002a30ac0c386708073116c34c823d00720c1403a827f857602e213ccab513e6070206ac2370fe502e60d1836c80ff11bc3ac4035802e01fc0f7801700fe00d4179830511a200b400a850c806b005c52180b913c60114304834f04f20bb4009801100121a1401a836f03821eec4d080d5156e1da411e879305e6141a13cc061008a1a642f18233156e1d5c4d2875b0e16038411b838313c6077c19382d70c6e154432e8154846708f41198670846f1364271823d0ce101fe02287e9115622d443988af11762ec4324868507da06c413a823d09c601fa0d8c3ed008a1a6433884d9081a08cc0aa807f038e0a3c0d841ad91760fdc5f940558636082c02a811f05d5015618d820b0662015447e8063046e16fc0d6890c80ab0c6c10582d90442030423e88a906620f0464982e300aa1bac1df879314ee18120d6c8a906360cc406581ad1302242401888de80ab190416c82210182128c1e1805500f9047e080811f054109be31e866113c622a212fc30511510966342864916d616842eb8299170602a410a424b813611da120c0ed1a29065e227827e81d7064c0cb879881cb))) (q (q (ReplayFast.packedGroup 6 0x116c00582e30d061824041864900ca18f406089810992018c24e871d047219841d787b70c761ee201dc06503be002c17186830bae02b4256849d001e00d4028801510f900be22d806500160b8c3418609010619242eb8a4910d600ec590844b0832116c0ef863d099206bc031805f073e115c0628243106e032c11e80f101ea1984017849d023100ee20c806500160b8c3418a7b05222c840f5823d010a230a00fc00b05c61a0c032863d003e163418187e9115622bc01d88b5008a045c45b404580ca18f400582e30d0616340eb8609010619242eb850309422bbc3dc87bb0f82086454e87cd14261ccc2fc892700ee106a01dc00b053201940eb82e30d06182404186490c7a175c25480a916361ee43e287bb0f861f043e686f91426022c3bb873304b22e845eb854f03aa031c0e68043071e1bd42fc89ad079a09244e78072803f00ec022801f115e21d4465801500dd007e022803b00160b8c00f8869114a0054136406d80160b8c032853902d1007e00582e30d061824041864900ca175c0ef80b700da024400f806f11a2045c469401f817e007a048c0650016175c171868303be02dc30480830c9218f428184a115de1ee43dd87c104322a743e68a130e6617e4493854d00ef073431a848102e6196200fc0e503be02dc31e800d10d61984186801f019603c2036c00300da0a02037c305005901b6032800b0c12020c0ef85d70c7a0b8c3248683095219843dd8a130a9a14ec0ba838f06fa2dc44f7808b0f722a7405b8113054e02a40ee82450e52034c1da80f10c620c741168057823221aa022c04505e622ba022c2e3024a0b6401d800300da015c1798869116e045c02281c702ca229c171800b0bea1a0c30480830c9201942eb8339028e2da40fc829101fd011600582e300ca18f42eb804516a101b6171812505b2002c341860901061924032863d0bae12a433087bb142627bc17987e910d222dc058816500b71834260831f005e036a01dc003115223f439680650016175c171868303be02dc00186090106112c17988c5042600ec0af800d04de2f6426380550176092a01dc00b05c61a0c30480830c92019431e84a90cc21ee407c83e112090096032864300160b8c19c814700760092027c1af016a0e7c201806e806300c40b280cb04ed01163bd89af0f9a0bc416e8b52807f19543868711153a0b84155817b090a08fc097402580ca002c2c3853705920b8c32a85d71246051c5ca87d10faa080436f86fb043900761c18b9d1559002e005807700160c0c02282a48037028c29785131816041409381408017009445f88ab0fd20b8c34281110c92019431e80031152001c29b85890036209c09f8165031627c433087b90f8a1f0c3e0807f0f9a1aec3bb8b6b02a2002c06b83c30042013c19082e30f9a1c440328081037a0074352827308b2030c0f9813d00d9002e00382bb0d3222bc2df803f038e08d408d823b0416083c02d800b0f2d00fe171864900ca18f42c486850cc21f0c3bb87bb14261ee44d780ad01d217342ed862b0c46108c2f781070a45006e032802505c6000c45488bf000e162434c86850c9218f404888690012075c00d83c1095e07041e1822f015a1eec45b85cd1816035445a401b80ca044401282e3000622a445f869901220024189807f062e21a40eb80070b1214dc45587e90d0a192431e88af007e2c6c05687b90f76176c2e981c91342284c51a837d019e22d400d84c713f9033e171806509c62f740ed80d1048900fe25088b714fa1e04144834906ae00fa048c065004a0b8c00188a9117e001c29b88ab0fd21a140888649002a229c452832106720b2404888af03821ee43dd87c10e221f3450980210556177412885c90421024615d8015000e1a642df80630cfe087c1458bb10c45013e2fd8090804b04441818305054a01d41718101000a0b8c32480650c7a00343428101023a19843dd8a130f8a1c2c179830303be28d41be8025002a1a6403f82c30452013c06580e517f6012411783c3048d009603281df05c6192431e800d0d0a040408e86610f76284c51a837106fa02b42ed80e90f861ddc3e2870b0f721c44181800305e60c1415380090d320aec03f8cdf0452009406580dd019e039410887cf066611ec17f836a8203003418182e3000601940ef86850c9218f40a68011022a21bc080847d0786198416888fd0f7616fc03189a11426191c51a815f06fa27b208ec2e300ca1624002411580ca16242d081008223044445f8003023a21a42fb88a90d32011411e8061116a019431e80070b1214dc17186490d0a12a433087bb14262ccc2e6823703ae1a343e187770f721f344d788ab0fd2044c08a8121114a094c0928bf903fd04760888003115222fc34c823d057609fc4138c8706ca0db40d38896811713842ed808a820f041c17b41118606047408882a505c600145ec411d854a01140328111054a0b8c0ef868517b2047405b85cd047a1a64338809b025904760ef84a9015a173434c82330a390446152804502220a94171800502030b8c00180650c7a21bc17988c50182084c23e81010eea1bac19980668203018c35a81010c05044615280030222045417982b2822b068c11e869911790446171800300ca18f4022811102be026c0768241120a049446283c30c2223f2088c2e3008a1a1403285890a6e) (ReplayFast.packedGroup 6 0x106416f81588013008c62f800880470024181800b001e0be4452814f00710026171802102120024454886f001e1924032863d001601f434182df03ee2f640088035034a11f4227849d15de237c3dc87cd19fa14dc109809f0b8e025c2f7807909be19e2004c00f0352002c0a7803900520022007c00b004600ec0078c8713e209d40cf403b80760884011800b0086002201dc023001600fc005802300860bcc01d4043835e106414a403f835e00a4434403b835e00a4435402783da040a011cc5f00420424437807d05c61a0c011802102be1924032863d0212002c4548011029a038424e8aef0f8a1eec38589a1189e23f403180270142071c11488de806301940e882e318aa1a8c12282670be62f045b68615015607d2017c0df178d008e0108109006100860118c5f001600bc0104039883200e2017c3030047008c17e8023001609d420c8c01037219c2011c023005e000c454801100063004262803a805f008c00581af0053106419140238006008c4548bd90047002c118802184ea10646008ba50ce10016152800b000a057c13a812c80370a3c00d40058212008443482a5004622a417186490d0a01940e087bb13421ee44d7859f095218f400582750336096c00284d90a6e06ec5de81b110e5008e00589ff09520a9401488a905c61a14324800b00ca09d40cd825b0d32001426c85370b121fa441381ad115e1ee43e18177054626bc3bb85ef08460bdc2b780230a4a0ecc0c2819103121cac046807b04062292014c8a9003709d40cd801a80430a940848021167e21bc0058699056a292a010c2a505c61a1432480650212002c179802f03821eec4d08ab7004200a4018c25f0111008603282e30c921a140e087bb13422adc1c182a50c7a002c08982a7004217340188015056500c6060841503ee318c0cb402f85e6002c08489ff09520a9401282808053053c159841500b1009600582e3004a00544658699000a09a403185bf014d0096171868500ca18f400588fd118a03040cd841500c6140c0bb82070bde162410c402180ca167c509863d001627bc00c401f9572002c032814316ce28b40f18244803b0834126401b84b61a6414380b904d20c8c0d582850051002e171800300161a0c3248065003e0f0401288a9003a1064010886903ae0c2c0598827116a0be40d784c51802006c452402185c6000c00f80251152007445587e900161a0c30480830c92019431e85d7004222d460088a7005e229400a819f027e08f433087b90f821f34399806d170600c445b813b0426171c2f786170c2a086414e83a88063002c171868300ca12dc5fa816f04261a2c55e88e0805f007c012800311520b640b287e91156007401080311169008620c83c100160b8c341860901061924032863d0bae12ac55683830f721eec23387cd1342284c26c82c7094a032c11e81a9012e058c057853109fa05f433d8099163d007645587e90782002c17186830c12020c32480650bae12bc0e0842b0f721f0c3e087cd0e6a1ddc3998be1039a010c138861b0c2a21a414885f3003a22d401788a5002a229c5b5803f07da00841c0809b078a029423e86cc807f0f340f9867b0a4631841998185047a0d8a017c2e305b2049445b81650fd222ac00e88b500ca002c2eb82e30c921a0c0e087c10e662f84215804310d218240418615039a1f0c3bb87b90f9a1c4425783c101d603b46308021135a18cc453401d80160b8c3048083085601942eb86830c9207043e087330c2a17cc02181cd0f861cd43dd8a13134212bc31e801d0152022c1c18be3039e0784040824507961afc0668052804b0c0c0128231004a0bcc032800b05c61a0c32481df016600bc0728031898a06bc1e084191802043a017c3c105c6000c005806510de057c46280550182131402e847d0276083c649824f0dd50096032800b05c61a0c32481df00061824041863d0bae12bc0e0842b0f721eec3e187c10f9a284c3bb873313de05d45b881cd04e20e04179830508560a9c1e68c2902d6088c63081f2803f0b8c001800b0d06019431e801f005e22bc4548419004a163417c88a5006222d41858c01104e01c42c040318fd20be4452800b053201940eb8419115e0b8c34186090106192431e85d70616209c0288123116e0c5c11e849d114e2c6c3dc87c50f761f0438887cd0df2284c3998b8304ba203c20d8043086618dc3a281710129009601788af003e009409588b4804b00bc43482e3000622a445788ab003e002c341860901061924032863d0bae00944528015033e229c007813f047a056c06c87b90f761f0454e89af0f9a2684509806d0096135c163838901021cac374803106fe084c1da88b715a20b92018c00b05c61a0c03285d7015a248c17881cf040900960178003003e0b640b282d910d222a420c88af1156002c17186830c12020c32480650c7a018c26481af026a229c07b8339004a112c02d805f116e20dc227849d062e198401f87b8805f0c0c00f800305e600bc01888fd10ea232c00a8230806301940058031008a08c409580e4808b000c437815f1802105c5ec803b80aa11da018ca4910d6234420c8c01082e230c018804f164100be00f82f300060c14007802f037e23f2017c0650016175c182800f000600bc01d804500a2005443e8419093a048c064823c808b2f64437844b0426)) (q (ReplayFast.packedGroup 6 0x24344ff8024800b001c00f800d11521fd416c800905c61a1432480650c7a0014005830310de0304109809d08fa128428188fd19261dd433082190f721f0c2f787cd0eee0ef40a4890c800f003400f800905c61a14032863d001600540098007001e0ad4181841510fa0684152400f85c61924000847d181608bc18183c1017d001e00f800d0026005416c811300120b8c342864900ca18f4002830300d60a9c003800f01060a9443e84a10a06019c577833b067a1ee43e18a9d0f9a1ddc0a480108027002c00482e30d0a019431e8275002622fc00c801b05b622da00dc2e300ca12ec0828ce1181500660058275002622fc00280210fd2019400482e30d0a192400788b709422bbc3dc87c3153a1f343bb8019029222ba00cc00905c61a143248b6b05b2044c00283c10fd222fc45b81570942140c008cca505c60024281865900f6121c07d8480801f005425d8755020a03f43a68c14801b003c008800f0606003c00f800905c61a1432480650c7a002c0068b0905e607b400d8083054a19843dc87bb135e284c00c82f1185e07e41d780ff038e0a6c0118a3480330b8c32480650c7a0024342800b0036020c33087c30eee1cd43dc87cd0fda001400c88cb0292234c25d80eb01de039c3d6801d008e30ac62081f08047039c1be8bfb02961fea00cc4c7004e036c073829a801f22a4085801f05c61924032863d0012002c4528869005204940f688b704ea004c152800f003206cc457806315b6008c0c9824d05062e940da4023897600aa00cc2e3054a17d40048685000a01943dc87cd0031003e005801f05c60024092827500260a9445b88690d0a19240028065004602d407584af038210ac08687b90f8600743e687350eee01fc0238c6106722f04007402b821a32c43cb402980ca167c2c4800905c60584011401f80ea0c1400088b51152002400582e3104e09d4185804d00260a9200cc5dd00fd004e34c8060800b0004002815f0012002c0fb809b000607a43df400580260c2c00982e300120134004800b000a0a9404d825a8027000400c802d002a004c0434019803201d4009c09b0016053c0d180ed012e00ac076801280330004079400f801210ac2578065079207c41db838107dd0006004845b021200040028c590012116c00080050016003c18188bf04ea1a6418981c2801f116c000800902160012000c2e3001201340078827001e116c08488a900320004007801510d10066000802d001e116c08488a90002007c171864900ca190c00484a90d0a166433087c30e6a1ee454e8021003200f401b8b35102600cc3ff401985c619240328643001212a434285990cc21ee43e68b6b17061eec01787c30eee138c43c89a1177a034450980a9003202f2010c07f00c900660e581dc800301d4007845b021222a400787e902160b8c32480650c86002425486850b3219843e18777003e138c43c87bb13422ef43e087330f721f3422d8109001602a40008b8316d6085c05e8b6d042a17540db4001801e042c171864900ca190c00484a90d0a166433087bb1342007c2718bbd11860494014800909520b8c32480650c861a142cc86610f76268400f84e3177a02a400780d10f7226bc005842b04f200640aa80df0a6e17d400081fa801f0b8c32480650c86002425486850b3219843e18777003e138c43c87bb13422ef40688a130f721f3422d810905aa03845b383eb0606003c16c82a703b22e0c035400f80ca166400f830300120b8c34286490c8612a433087b90f9a138c3e187770f76268407083eb08c60df4232863516ce191c55b82d510f22ef40688a13135e116c084800f135a076433c822b067e20a402b88ca803f00c422d8109115200c441380310fd222ac171864900ca190c00484a90d0a166433087b90f9a002c018801f0346229c5b58b83029e1f0c3bb89af01520082018c01f05b20b8c32480650c86002425486850b3219843dd8a131342116c084800b06060a9c018886f0112030404788fd00820272018c01f005a002c0a7801f05b20b8c22d810906060a9c32480650c86002425486850b3219843e187770f721f344d781a3002a21c443680a917062dac010c06906c60574130819503f20bc42c0401f88b6042400f88a900420b8c004801f114a1924032864309521a142cc86610f721f340188b8316d62e642ee853506722d242f9850100ea0b8c00481250fd200a440d801985c619240328643001212a434285990cc21f0c39a87bb00160e0c00c8093078900c600f88a680530b8c00481250c92019432184a90d0a1664330845b021202c4011c869116e016c4574021883a007e00882e308b6042432480650c86002425486850b3219843dc8303001e002c0fb87bb142626843e68711144a2e0c5b58b990152008c01481c703a20084414886b0346098c1998923178219ec0138c73003d00a6171845b021219240328643001212a434285990cc21ee4181800f144a2e64011800b03ee1eec50989a10f9a314c1798a2d10520df41c181a304c60124199892300ce0462011c009095201942cc82e30152192432186850cc21eec50989a10f72034c07182d316e211740e9828c804301940f18643001212a417186490d0a166433087bb13422dbc5b38b8f0f821ccc3dc87cd00622ae42a48152801f0bcc1534009801e0084004815f0016) (ReplayFast.packedGroup 2 0xb8003000223e400288ab000e20bc00a830310e1001e0018001060a22aa002c0030002231c17988aa8003000400f800502be00240728303000d002600282f3000f000445a4005803e002417180650c7a002c00682d9000e22a4002830310de030425083c30082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  intro h28 h60 h90 h125 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3916,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,(R u101 Z1934 101),Z2830⟩,⟨⟨Z293,Z3993,Z293,Z293⟩,(R u71 Z1165 71),Z2191,Z3264⟩,⟨⟨Z525,Z4069,Z525,Z525⟩,(R u60 (R u28 Z1407 28) 60),Z2385,Z3551⟩,⟨⟨(R u71 Z749 71),Z4158,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1724,(R Z2645 u123 123),Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3939,(R u65 Z63 65),(R u65 Z63 65)⟩,Z970,(R u101 (R u71 Z2000 71) 101),Z2906⟩,⟨⟨(R u7 Z339 7),Z4013,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1207,(R u60 Z2229 60),Z3318⟩,⟨⟨Z576,Z4090,Z576,Z576⟩,Z1508,Z2458,Z3632⟩,⟨Z795,Z1755,(R u60 Z2662 60),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3955,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,Z2054,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u1 Z392 1),(R (R Z4033 u90 90) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1239 57),Z2258,Z3372⟩,⟨⟨(R Z620 u5 5),(R Z4113 u127 127),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1572,(R u57 Z2506 57),Z3670⟩,⟨(R u65 Z843 65),Z1818,(R Z2694 u124 124),Z3862⟩⟩,⟨⟨⟨Z186,Z3975,Z186,Z186⟩,Z1123,Z2138,(R u60 Z3073 60)⟩,⟨⟨Z459,(R Z4051 u93 93),Z459,Z459⟩,Z1367,Z2340,Z3486⟩,⟨⟨Z700,Z4134,Z700,Z700⟩,Z1647,(R Z2593 u122 122),Z3719⟩,⟨Z883,(R u37 Z1873 37),Z2791,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3921,(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,(R u101 Z1938 101),Z2859⟩,⟨⟨(R Z298 u69 69),(R Z3999 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1172 71),Z2201,Z3272⟩,⟨⟨Z535,Z4073,Z535,Z535⟩,(R u60 (R u28 Z1413 28) 60),Z2394,Z3569⟩,⟨Z765,Z1729,(R u60 Z2649 60),Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3943,(R u65 Z67 65),(R u65 Z67 65)⟩,Z999,Z2025,Z2910⟩,⟨⟨(R u7 Z343 7),(R Z4019 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1213,(R u60 Z2235 60),Z3324⟩,⟨⟨Z583,Z4095,Z583,Z583⟩,Z1540,Z2479,Z3644⟩,⟨Z800,Z1760,Z2666,Z3827⟩⟩,⟨⟨⟨Z156,(R Z3962 u90 90),Z156,Z156⟩,(R Z1049 u5 5),Z2059,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4037,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 Z1248 57),Z2267,Z3386⟩,⟨⟨Z652,Z4117,Z652,Z652⟩,Z1585,Z2551,Z3691⟩,⟨Z865,Z1843,(R u37 Z2716 37),Z3868⟩⟩,⟨⟨⟨Z190,(R Z3981 u90 90),Z190,Z190⟩,Z1128,Z2142,(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨Z473,(R Z4055 u93 93),Z473,Z473⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2353 u62 62),Z3501⟩,⟨⟨Z704,Z4140,Z704,Z704⟩,Z1656,Z2600,Z3733⟩,⟨Z894,(R u101 Z1890 101),(R u126 Z2797 126),(R Z3903 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3926,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,Z1957,Z2867⟩,⟨⟨(R u71 Z321 71),Z4004,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1182,(R (R Z2219 u105 105) u123 123),(R u60 Z3282 60)⟩,⟨⟨Z545,Z4079,Z545,Z545⟩,(R Z1470 u61 61),(R (R Z2432 u109 109) u127 127),Z3589⟩,⟨Z776,Z1734,Z2653,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1009,Z2031,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z365 71),(R Z4023 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1220,Z2241,Z3330⟩,⟨⟨(R Z595 u92 92),Z4103,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1547 u90 90) u93 93),Z2485,Z3654⟩,⟨Z804,Z1773,Z2677,Z3833⟩⟩,⟨⟨⟨Z161,Z3967,Z161,Z161⟩,Z1089,(R u57 Z2070 57),(R u57 Z3010 57)⟩,⟨⟨Z447,Z4041,Z447,Z447⟩,Z1296,(R Z2275 u124 124),Z3425⟩,⟨⟨Z668,Z4122,Z668,Z668⟩,Z1614,Z2565,Z3707⟩,⟨Z873,Z1859,Z2757,Z3882⟩⟩,⟨⟨⟨Z267,Z3985,Z267,Z267⟩,(R u7 Z1139 7),Z2161,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z484,(R Z4059 u93 93),Z484,Z484⟩,(R u28 Z1397 28),(R u126 Z2369 126),Z3515⟩,⟨⟨(R u7 Z720 7),(R Z4146 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2618,Z3758⟩,⟨Z906,(R u37 Z1907 37),Z2807,(R Z3907 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3931,(R u1 Z43 1),(R u1 Z43 1)⟩,Z961,(R u37 (R u7 Z1974 7) 37),Z2884⟩,⟨⟨(R u71 Z331 71),Z4008,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1195,Z2224,(R u126 Z3305 126)⟩,⟨⟨(R u28 Z560 28),Z4085,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1501,Z2439,Z3610⟩,⟨Z787,Z1751,(R u60 Z2658 60),Z3811⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3951,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1021 u92 92),Z2048,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z369 71),(R Z4027 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1225,Z2251,Z3338⟩,⟨⟨Z599,Z4107,Z599,Z599⟩,Z1566,(R u57 Z2493 57),Z3663⟩,⟨Z811,Z1799,Z2685,Z3858⟩⟩,⟨⟨⟨Z182,Z3971,Z182,Z182⟩,Z1098,Z2086,(R u57 Z3014 57)⟩,⟨⟨Z453,Z4045,Z453,Z453⟩,Z1341,Z2329,Z3458⟩,⟨⟨Z678,(R Z4130 u127 127),Z678,Z678⟩,Z1636,(R (R Z2588 u113 113) u122 122),Z3713⟩,⟨Z879,Z1867,Z2769,Z3886⟩⟩,⟨⟨⟨Z287,Z3989,Z287,Z287⟩,(R u7 Z1149 7),(R (R Z2167 u105 105) u122 122),(R Z3233 u61 61)⟩,⟨⟨Z497,Z4065,Z497,Z497⟩,(R u60 (R u28 Z1403 28) 60),(R u126 Z2374 126),Z3534⟩,⟨⟨(R u71 Z740 71),(R Z4152 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2641 u113 113) u123 123),Z3763⟩,⟨Z917,(R u37 Z1913 37),Z2815,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3917,(R u65 Z19 65),(R u65 Z19 65)⟩,Z935,(R u101 Z1935 101),Z2839⟩,⟨⟨(R Z294 u69 69),Z3994,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u71 Z1167 71),Z2193,(R u60 Z3269 60)⟩,⟨⟨Z526,Z4070,Z526,Z526⟩,(R u60 (R u28 Z1409 28) 60),Z2388,Z3563⟩,⟨⟨(R u71 Z751 71),(R Z4161 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1726,(R (R Z2646 u113 113) u123 123),Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3940,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z978 28),Z2011,Z2907⟩,⟨⟨(R u7 Z340 7),(R Z4016 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1209,(R u60 Z2231 60),Z3319⟩,⟨⟨Z577,Z4092,Z577,Z577⟩,Z1511,Z2460,Z3633⟩,⟨Z796,Z1756,Z2663,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3956,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,Z2055,(R u57 Z2954 57)⟩,⟨⟨(R u1 Z396 1),(R Z4034 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1242 57),Z2260,Z3382⟩,⟨⟨(R Z621 u5 5),Z4114,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1574,Z2541,Z3675⟩,⟨(R u65 Z849 65),Z1819,(R Z2697 u124 124),Z3863⟩⟩,⟨⟨⟨Z187,Z3976,Z187,Z187⟩,Z1124,Z2139,(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨Z460,(R Z4052 u93 93),Z460,Z460⟩,Z1384,Z2342,Z3488⟩,⟨⟨Z701,Z4135,Z701,Z701⟩,(R Z1653 u92 92),Z2594,Z3721⟩,⟨Z884,(R u37 Z1875 37),(R u126 Z2793 126),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R u101 Z1939 101),Z2861⟩,⟨⟨(R u7 Z316 7),Z4000,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1174 71),Z2214,Z3273⟩,⟨⟨Z538,Z4074,Z538,Z538⟩,(R u60 (R u28 Z1414 28) 60),Z2401,Z3570⟩,⟨Z771,Z1730,Z2650,Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3944 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1000,Z2028,Z2911⟩,⟨⟨(R u7 Z344 7),(R Z4020 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1215,(R u60 Z2237 60),Z3325⟩,⟨⟨Z587,Z4096,Z587,Z587⟩,(R u126 Z1541 126),Z2482,Z3645⟩,⟨Z801,Z1761,(R u60 Z2667 60),Z3828⟩⟩,⟨⟨⟨Z157,Z3963,Z157,Z157⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),Z2060,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z440,Z4038,Z440,Z440⟩,(R u57 Z1251 57),(R Z2270 u124 124),Z3388⟩,⟨⟨Z653,Z4119,Z653,Z653⟩,(R (R Z1603 u93 93) u127 127),Z2562,Z3696⟩,⟨Z868,Z1844,(R Z2722 u61 61),Z3875⟩⟩,⟨⟨⟨Z247,Z3982,Z247,Z247⟩,Z1129,Z2143,(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨Z477,(R Z4056 u93 93),Z477,Z477⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2366,Z3505⟩,⟨⟨(R u7 Z713 7),Z4141,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1657 u92 92),Z2606,Z3746⟩,⟨Z897,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u126 Z2799 126),(R Z3904 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3928,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,(R u37 (R u7 Z1962 7) 37),Z2869⟩,⟨⟨(R u71 Z327 71),Z4005,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1183,(R (R Z2220 u105 105) u123 123),(R u60 Z3283 60)⟩,⟨⟨Z546,Z4080,Z546,Z546⟩,(R Z1472 u61 61),(R (R Z2434 u109 109) u127 127),Z3593⟩,⟨Z779,Z1735,Z2654,Z3801⟩⟩,⟨⟨⟨Z87,Z3948,Z87,Z87⟩,(R Z1017 u92 92),Z2033,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z366 71),(R Z4024 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1221,(R u60 Z2242 60),Z3331⟩,⟨⟨(R Z596 u92 92),Z4104,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1553,Z2486,Z3656⟩,⟨Z805,Z1787,Z2679,Z3835⟩⟩,⟨⟨⟨Z162,Z3968,Z162,Z162⟩,Z1091,(R u57 Z2074 57),(R u57 Z3011 57)⟩,⟨⟨Z450,Z4042,Z450,Z450⟩,(R u28 Z1302 28),(R u37 Z2278 37),Z3443⟩,⟨⟨Z671,Z4123,Z671,Z671⟩,Z1630,Z2567,Z3708⟩,⟨Z875,Z1861,Z2760,Z3883⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3986,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1145 7),(R (R Z2164 u105 105) u122 122),Z3219⟩,⟨⟨(R Z487 u90 90),(R Z4060 u93 93),(R Z487 u90 90),(R Z487 u90 90)⟩,(R u60 (R u28 Z1398 28) 60),(R u126 Z2371 126),Z3519⟩,⟨⟨(R u7 Z722 7),Z4147,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2619,Z3759⟩,⟨Z909,(R u37 Z1910 37),Z2808,(R Z3908 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3932,(R u1 Z44 1),(R u1 Z44 1)⟩,Z964,(R u101 (R u71 Z1988 71) 101),Z2885⟩,⟨⟨(R u71 Z332 71),Z4009,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1197,Z2225,(R u126 Z3306 126)⟩,⟨⟨(R u28 Z563 28),Z4086,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1503,Z2440,Z3613⟩,⟨Z790,Z1752,Z2659,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3952,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1022 u92 92),Z2049,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R u71 Z370 71),(R Z4028 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1226,Z2253,Z3339⟩,⟨⟨Z602,Z4108,Z602,Z602⟩,Z1568,(R u57 Z2497 57),Z3665⟩,⟨(R u1 Z814 1),Z1813,Z2686,Z3859⟩⟩,⟨⟨⟨Z183,Z3972,Z183,Z183⟩,Z1099,Z2117,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z456,Z4046,Z456,Z456⟩,(R u28 Z1344 28),Z2330,Z3469⟩,⟨⟨Z690,(R Z4131 u127 127),Z690,Z690⟩,Z1641,(R (R Z2589 u113 113) u122 122),Z3715⟩,⟨Z880,Z1868,Z2772,Z3895⟩⟩,⟨⟨⟨Z288,Z3990,Z288,Z288⟩,Z1151,(R (R Z2168 u105 105) u122 122),(R Z3234 u61 61)⟩,⟨⟨Z514,Z4066,Z514,Z514⟩,(R u60 (R u28 Z1404 28) 60),(R u126 Z2375 126),Z3543⟩,⟨⟨(R u71 Z742 71),Z4153,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2642 u113 113) u123 123),Z3775⟩,⟨Z921,Z1931,Z2817,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3919,(R u65 Z21 65),(R u65 Z21 65)⟩,Z938,(R u101 Z1936 101),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R Z295 u69 69),Z3995,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1169 71),Z2194,(R u60 Z3270 60)⟩,⟨⟨Z529,Z4071,Z529,Z529⟩,(R u60 (R u28 Z1410 28) 60),Z2389,Z3564⟩,⟨⟨Z758,(R Z4164 u127 127),Z758,Z758⟩,Z1727,Z2647,Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3941,(R u65 Z65 65),(R u65 Z65 65)⟩,Z993,Z2022,Z2908⟩,⟨⟨(R u7 Z341 7),(R Z4017 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1210,(R u60 Z2233 60),Z3321⟩,⟨⟨Z579,Z4093,Z579,Z579⟩,Z1512,Z2461,Z3635⟩,⟨Z797,Z1757,(R u60 Z2664 60),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3959 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1041,Z2056,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z415 65),Z4035,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1244 57),Z2262,Z3384⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z4115,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,Z1578,Z2544,Z3689⟩,⟨(R (R Z859 u89 89) u113 113),Z1839,(R Z2698 u124 124),Z3864⟩⟩,⟨⟨⟨Z188,(R Z3979 u127 127),Z188,Z188⟩,Z1126,Z2140,(R u126 (R u125 Z3187 125) 126)⟩,⟨⟨Z467,(R Z4053 u93 93),Z467,Z467⟩,(R (R Z1388 u89 89) u92 92),Z2344,Z3495⟩,⟨⟨Z702,Z4136,Z702,Z702⟩,(R Z1654 u92 92),Z2595,Z3722⟩,⟨Z885,(R u37 Z1880 37),(R u126 Z2794 126),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,(R u101 Z1940 101),Z2862⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4001 u93 93),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1175 71),(R (R Z2217 u105 105) u123 123),Z3274⟩,⟨⟨Z540,Z4075,Z540,Z540⟩,(R u28 Z1415 28),Z2408,Z3572⟩,⟨Z773,Z1731,Z2651,Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3945,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1002,Z2029,(R u57 Z2916 57)⟩,⟨⟨Z360,(R Z4021 u90 90),Z360,Z360⟩,Z1217,(R u60 Z2239 60),Z3327⟩,⟨⟨(R Z593 u92 92),(R Z4101 u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u126 Z1542 126),Z2483,Z3649⟩,⟨Z802,Z1763,Z2674,Z3829⟩⟩,⟨⟨⟨Z159,(R Z3964 u93 93),Z159,Z159⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2061,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z444,Z4039,Z444,Z444⟩,(R u57 Z1253 57),(R Z2272 u124 124),Z3390⟩,⟨⟨Z656,Z4120,Z656,Z656⟩,(R (R Z1605 u93 93) u127 127),Z2563,Z3701⟩,⟨Z869,Z1852,Z2753,Z3880⟩⟩,⟨⟨⟨Z261,(R Z3983 u93 93),Z261,Z261⟩,(R u7 Z1135 7),Z2154,(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨Z479,(R Z4057 u93 93),Z479,Z479⟩,(R (R Z1392 u92 92) u123 123),(R u126 Z2367 126),Z3506⟩,⟨⟨(R u7 Z714 7),Z4142,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1658 u92 92),Z2615,Z3756⟩,⟨Z902,Z1905,(R Z2802 u117 117),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3929,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,(R u37 (R u7 Z1971 7) 37),Z2880⟩,⟨⟨(R u71 Z328 71),Z4006,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1186,(R (R Z2222 u105 105) u123 123),Z3284⟩,⟨⟨(R u28 Z552 28),Z4081,(R u28 Z552 28),(R u28 Z552 28)⟩,(R Z1473 u61 61),Z2435,Z3596⟩,⟨Z783,Z1749,(R u60 Z2655 60),Z3805⟩⟩,⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R Z1018 u92 92),Z2034,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z367 71),(R Z4025 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1222,(R u60 Z2243 60),Z3335⟩,⟨⟨(R Z597 u92 92),Z4105,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1557,Z2487,Z3658⟩,⟨Z806,Z1788,Z2680,Z3840⟩⟩,⟨⟨⟨Z179,Z3969,Z179,Z179⟩,Z1094,(R u57 Z2076 57),(R u57 Z3012 57)⟩,⟨⟨Z451,Z4043,Z451,Z451⟩,Z1305,(R u37 Z2291 37),Z3445⟩,⟨⟨Z673,Z4124,Z673,Z673⟩,Z1634,Z2580,Z3710⟩,⟨Z876,Z1865,Z2765,Z3884⟩⟩,⟨⟨⟨Z284,Z3987,Z284,Z284⟩,(R u7 Z1146 7),(R Z2165 u105 105),Z3220⟩,⟨⟨(R Z491 u90 90),(R Z4061 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u28 Z1400 28),(R u126 Z2372 126),Z3524⟩,⟨⟨(R u71 Z736 71),Z4148,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2630,Z3760⟩,⟨(R Z911 u90 90),(R u37 Z1911 37),Z2811,Z3909⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3937 u127 127),Z61,Z61⟩,Z966,(R u101 (R u71 Z1997 71) 101),Z2890⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4010,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1198,(R u60 Z2226 60),Z3310⟩,⟨⟨Z573,Z4087,Z573,Z573⟩,Z1505,Z2444,Z3616⟩,⟨Z791,Z1753,Z2660,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3953,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,Z2051,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z386,(R Z4029 u90 90),Z386,Z386⟩,Z1227,Z2254,Z3341⟩,⟨⟨Z605,Z4109,Z605,Z605⟩,Z1569,(R u57 Z2499 57),Z3666⟩,⟨Z833,Z1814,Z2689,Z3860⟩⟩,⟨⟨⟨Z184,Z3973,Z184,Z184⟩,Z1102,Z2126,(R u60 (R u28 Z3070 28) 60)⟩,⟨⟨Z457,(R Z4049 u127 127),Z457,Z457⟩,(R u28 Z1346 28),Z2333,Z3472⟩,⟨⟨Z695,Z4132,Z695,Z695⟩,Z1642,(R (R Z2591 u113 113) u122 122),Z3716⟩,⟨Z881,Z1869,(R Z2778 u62 62),Z3896⟩⟩,⟨⟨⟨Z289,Z3991,Z289,Z289⟩,(R u71 Z1161 71),Z2170,(R Z3235 u61 61)⟩,⟨⟨Z522,Z4067,Z522,Z522⟩,(R u28 Z1405 28),Z2382,Z3545⟩,⟨⟨(R u71 Z746 71),Z4154,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1712,(R Z2643 u113 113),Z3776⟩,⟨Z924,(R u101 Z1932 101),Z2824,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3920,(R u65 Z22 65),(R u65 Z22 65)⟩,Z940,(R u101 Z1937 101),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R Z296 u69 69),(R Z3998 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1171 71),Z2195,(R u60 Z3271 60)⟩,⟨⟨Z531,Z4072,Z531,Z531⟩,(R u60 (R u28 Z1412 28) 60),Z2392,Z3568⟩,⟨Z762,Z1728,Z2648,Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3942 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z997,Z2023,Z2909⟩,⟨⟨(R u7 Z342 7),(R (R Z4018 u90 90) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1212,Z2234,Z3322⟩,⟨⟨Z581,Z4094,Z581,Z581⟩,Z1517,Z2478,Z3642⟩,⟨Z798,Z1758,(R u60 Z2665 60),Z3826⟩⟩,⟨⟨⟨Z141,Z3960,Z141,Z141⟩,(R Z1046 u5 5),Z2057,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z424 65),Z4036,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1245 57),Z2264,Z3385⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z4116,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,Z1584,Z2545,Z3690⟩,⟨Z864,Z1842,(R u37 Z2703 37),Z3866⟩⟩,⟨⟨⟨Z189,Z3980,Z189,Z189⟩,Z1127,Z2141,(R u126 (R u125 Z3188 125) 126)⟩,⟨⟨Z470,(R Z4054 u93 93),Z470,Z470⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2347,Z3500⟩,⟨⟨Z703,(R Z4139 u127 127),Z703,Z703⟩,(R Z1655 u92 92),Z2597,Z3724⟩,⟨Z891,(R u37 (R Z1888 u5 5) 37),(R u126 Z2796 126),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3924,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R u101 Z1941 101),Z2865⟩,⟨⟨(R u71 Z320 71),Z4002,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1177,(R Z2218 u105 105),(R u60 Z3281 60)⟩,⟨⟨Z541,(R Z4078 u127 127),Z541,Z541⟩,(R Z1469 u61 61),Z2415,Z3583⟩,⟨Z774,Z1732,(R u60 Z2652 60),Z3791⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3946,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1003,Z2030,(R u57 Z2917 57)⟩,⟨⟨(R u71 Z364 71),(R Z4022 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1219,(R u60 Z2240 60),Z3328⟩,⟨⟨Z594,(R Z4102 u127 127),Z594,Z594⟩,(R u126 Z1546 126),Z2484,Z3651⟩,⟨Z803,Z1765,Z2676,Z3830⟩⟩,⟨⟨⟨Z160,Z3965,Z160,Z160⟩,Z1076,(R u57 Z2067 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z446,Z4040,Z446,Z446⟩,(R u57 Z1254 57),(R Z2274 u124 124),Z3397⟩,⟨⟨Z664,Z4121,Z664,Z664⟩,Z1606,Z2564,Z3703⟩,⟨Z871,Z1856,Z2754,Z3881⟩⟩,⟨⟨⟨Z264,Z3984,Z264,Z264⟩,(R u7 Z1137 7),Z2156,(R u126 Z3199 126)⟩,⟨⟨Z481,(R Z4058 u93 93),Z481,Z481⟩,(R u28 Z1395 28),Z2368,Z3508⟩,⟨⟨(R u7 Z719 7),Z4143,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1659,Z2616,Z3757⟩,⟨Z903,(R u37 Z1906 37),Z2806,Z3906⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,Z958,(R u37 (R u7 Z1973 7) 37),Z2881⟩,⟨⟨(R u71 Z330 71),Z4007,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1194,Z2223,(R u126 Z3304 126)⟩,⟨⟨(R u28 Z558 28),Z4083,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1500,Z2437,Z3609⟩,⟨Z785,Z1750,(R u60 Z2656 60),Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3950,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1020 u92 92),Z2035,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z368 71),(R Z4026 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1223,Z2250,Z3337⟩,⟨⟨(R Z598 u92 92),Z4106,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1563,(R u57 Z2490 57),Z3661⟩,⟨Z808,Z1791,Z2683,Z3854⟩⟩,⟨⟨⟨Z181,Z3970,Z181,Z181⟩,Z1095,(R u57 Z2080 57),(R u57 Z3013 57)⟩,⟨⟨Z452,Z4044,Z452,Z452⟩,Z1313,(R Z2299 u61 61),Z3454⟩,⟨⟨Z675,Z4125,Z675,Z675⟩,Z1635,Z2583,Z3712⟩,⟨Z877,Z1866,Z2766,Z3885⟩⟩,⟨⟨⟨Z286,Z3988,Z286,Z286⟩,(R u7 Z1148 7),(R (R Z2166 u105 105) u122 122),(R Z3232 u61 61)⟩,⟨⟨Z493,(R (R Z4064 u93 93) u127 127),Z493,Z493⟩,(R u60 (R u28 Z1401 28) 60),Z2373,Z3528⟩,⟨⟨(R u71 Z739 71),Z4149,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2639,Z3762⟩,⟨(R Z915 u90 90),(R u37 Z1912 37),Z2813,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3938 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,Z969,(R u101 (R u71 Z1999 71) 101),Z2902⟩,⟨⟨Z334,Z4012,Z334,Z334⟩,Z1203,Z2228,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z574,Z4088,Z574,Z574⟩,Z1506,Z2456,Z3620⟩,⟨Z794,Z1754,(R u60 Z2661 60),Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3954,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,Z2052,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z387,(R Z4030 u90 90),Z387,Z387⟩,Z1228,Z2256,Z3353⟩,⟨⟨Z609,Z4110,Z609,Z609⟩,Z1571,(R u57 Z2503 57),Z3668⟩,⟨(R u65 Z840 65),Z1817,Z2692,Z3861⟩⟩,⟨⟨⟨Z185,Z3974,Z185,Z185⟩,Z1119,Z2135,(R u60 (R u28 Z3071 28) 60)⟩,⟨⟨Z458,(R Z4050 u93 93),Z458,Z458⟩,(R u28 Z1347 28),Z2336,Z3477⟩,⟨⟨Z697,Z4133,Z697,Z697⟩,Z1646,(R (R Z2592 u113 113) u122 122),Z3718⟩,⟨Z882,Z1870,(R u126 Z2790 126),Z3898⟩⟩,⟨⟨⟨Z290,Z3992,Z290,Z290⟩,(R u71 Z1163 71),Z2175,(R Z3237 u61 61)⟩,⟨⟨Z523,Z4068,Z523,Z523⟩,(R u28 Z1406 28),Z2383,Z3550⟩,⟨⟨(R u71 Z748 71),(R Z4157 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1723,(R (R Z2644 u113 113) u123 123),Z3778⟩,⟨Z926,(R u101 Z1933 101),Z2829,Z3915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
