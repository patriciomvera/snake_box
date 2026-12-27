import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 14698586323) (lf 13503516619794991923246)) (node (node (lf 1695889) (lf 17046683672) (lf 1695889) (lf 1695889)) (lf 1466517) (lf 53332555817045) (lf 17114833147)) (node (node (lf 10330573015638421438472) (lf 14227767360) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 139650795946142) (lf 123710025212121) (lf 3244303)) (node (node (lf 123705863938193) (lf 139653412798566) (lf 123705863938193) (lf 123705863938193)) (lf 8560262142083443769480) (lf 57731273498665) (lf 3457353))) (node (node (node (lf 4630683653) (lf 1105944) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488486564) (lf 119311307530437) (lf 132507192074417)) (node (node (lf 11879456905) (lf 139648446742556) (lf 11879456905) (lf 11879456905)) (lf 138001394393243) (lf 139103322218715) (lf 114852675792889672121417788)) (node (node (lf 51129237069845) (lf 15435874371) (lf 51129237069845) (lf 51129237069845)) (lf 811075) (lf 15504023779) (lf 3375389)) (node (lf 15235113123) (lf 1925315) (lf 7315742763) (lf 3490133))) (node (node (node (lf 1122439) (lf 1105999) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 1540282755513466902) (lf 679987)) (node (node (lf 46730922074131) (lf 102266124582956) (lf 46730922074131) (lf 46730922074131)) (lf 68723839311917) (lf 8265136760400524181660) (lf 1148555360443678910)) (node (node (lf 6375612447) (lf 139651399532616) (lf 6375612447) (lf 6375612447)) (lf 125907840344261) (lf 107598678076771388835266596) (lf 3309867)) (node (lf 1026915284114751620) (lf 15906480325) (lf 59930565189677) (lf 3490145))) (node (node (node (lf 24740957921293) (lf 10469212184) (lf 24740957921293) (lf 24740957921293)) (lf 132503030833297) (lf 14564368585) (lf 2089207)) (node (node (lf 1677910035) (lf 13087752250) (lf 1677910035) (lf 1677910035)) (lf 4362592315) (lf 123710025195679) (lf 3326211)) (node (node (lf 35736342749213) (lf 125358553464916) (lf 35736342749213) (lf 35736342749213)) (lf 1646665) (lf 13208364209916567371846) (lf 3277117)) (node (lf 57727649128457) (lf 12396576851988690042896) (lf 139104396091565) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 59926403964941) (lf 1744981) (lf 140203907735783)) (node (node (lf 1187857) (lf 10469507100) (lf 1187857) (lf 1187857)) (lf 1351829) (lf 53332555767885) (lf 17114816747)) (node (node (lf 50031738724379) (lf 1966144) (lf 50031738724379) (lf 50031738724379)) (lf 70922862583857) (lf 123709622460577) (lf 3490065)) (node (lf 123156108116112) (lf 745549) (lf 15638257893) (lf 3195211))) (node (node (node (lf 13221568645) (lf 1105960) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488437388) (lf 121510599237829) (lf 1085498367919390896)) (node (node (lf 14027202705) (lf 548904) (lf 14027202705) (lf 14027202705)) (lf 9224227824150620029082) (lf 139103053766813) (lf 139105000063196)) (node (node (lf 88521223397525) (lf 16912449603) (lf 88521223397525) (lf 88521223397525)) (lf 1859779) (lf 15504007331) (lf 3522847)) (node (lf 55528088969251) (lf 5436448837) (lf 109412288176133265261609002) (lf 3424599))) (node (node (node (lf 1122313) (lf 15033171975) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 1777753) (lf 2023635)) (node (node (lf 46730922074117) (lf 109962706092076) (lf 46730922074117) (lf 46730922074117)) (lf 12685107373) (lf 1826911) (lf 9408965512754617893054)) (node (node (lf 4228112407) (lf 15034081376) (lf 4228112407) (lf 4228112407)) (lf 125908377247941) (lf 125909316706469) (lf 3522861)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 68726792233005) (lf 3391845))) (node (node (node (lf 95118293082253) (lf 524312) (lf 95118293082253) (lf 95118293082253)) (lf 483379) (lf 6376104027) (lf 2023641)) (node (node (lf 188435) (lf 116560715481146) (lf 188435) (lf 188435)) (lf 4362592287) (lf 1144036915530023070) (lf 3449251)) (node (node (lf 18143888220177) (lf 139652204838996) (lf 18143888220177) (lf 18143888220177)) (lf 44535120437257) (lf 13208364209366475784230) (lf 3440961)) (node (lf 10920940892388331929608) (lf 132505178579089) (lf 130307497500845) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (lf 90673421238059478307651596) (lf 64327672045589) (lf 140203773452463)) (node (node (lf 3288604689) (lf 10469629980) (lf 3288604689) (lf 3288604689)) (lf 170428463464486) (lf 53332555702301) (lf 16846119099)) (node (node (lf 120407194837147) (lf 13423370312) (lf 120407194837147) (lf 120407194837147)) (lf 11806492703664705601584) (lf 1013431976446263456) (lf 3408153)) (node (lf 6644097059) (lf 876635) (lf 15638257865) (lf 3342667))) (node (node (node (lf 13221666949) (lf 12483354682) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 990910679573217476) (lf 958563)) (node (node (lf 1812111379) (lf 1695784) (lf 1812111379) (lf 1812111379)) (lf 1548349) (lf 139103322218701) (lf 139104060407996)) (node (node (lf 6936696433977169445004) (lf 13422420040) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 55531042054213) (lf 59930430972003) (lf 3227943)) (node (lf 55528357404677) (lf 6241755205) (lf 15906726059) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 15435874311) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622125) (lf 6510288969) (lf 2056371)) (node (node (lf 117108525670547) (lf 123156845821996) (lf 117108525670547) (lf 117108525670547)) (lf 139100906021037) (lf 8523620447) (lf 70926889394241)) (node (node (lf 10805829783) (lf 15436734566) (lf 10805829783) (lf 10805829783)) (lf 8412670170696942895236) (lf 130307497435301) (lf 3408183)) (node (lf 88859811084653856798556166) (lf 909391) (lf 132507057873069) (lf 3539301))) (node (node (node (lf 774704907479523460) (lf 647192) (lf 774704907479523460) (lf 774704907479523460)) (lf 3959840787) (lf 14832853203) (lf 8523849851)) (node (node (lf 13745439023113) (lf 16107651130) (lf 13745439023113) (lf 13745439023113)) (lf 4228341791) (lf 70925010329681) (lf 3547567)) (node (node (lf 53328528777233) (lf 138553498501216) (lf 53328528777233) (lf 53328528777233)) (lf 99135754527527676485877768) (lf 9076870068535266394310) (lf 3178821)) (node (lf 32438613270563) (lf 8265082710607389065360) (lf 9298240007368015970476) (lf 3359091)))) (node (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (lf 95119232770189) (lf 102762974708232082422267924) (lf 132507192107241)) (node (node (lf 10805715085) (lf 125354795368476) (lf 10805715085) (lf 10805715085)) (lf 1531963) (lf 68725718491165) (lf 68726792364093)) (node (node (lf 120409073868947) (lf 15033172035) (lf 120409073868947) (lf 120409073868947)) (lf 1597507) (lf 7181475939) (lf 3522841)) (node (lf 11476967587) (lf 1794253) (lf 16175145161) (lf 3375445))) (node (node (node (lf 73735) (lf 1105987) (lf 73735) (lf 73735)) (lf 7449600047) (lf 990910679573102740) (lf 1007699)) (node (node (lf 14161240211) (lf 15435874344) (lf 14161240211) (lf 14161240211)) (lf 33539064438813) (lf 121510330736797) (lf 14093889002893577273406)) (node (node (lf 8117414157133615890572) (lf 125357748158536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 55531042021381) (lf 107598678076773038304280644) (lf 3457321)) (node (lf 15369281699) (lf 14027432133) (lf 15772442795) (lf 3342687))) (node (node (node (lf 79791760605864921497911300) (lf 16912449543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416605713) (lf 53332287332377) (lf 1126035161941164210)) (node (node (lf 14295474325) (lf 138550008840236) (lf 14295474325) (lf 14295474325)) (lf 16980091037) (lf 6376087583) (lf 3227907)) (node (node (lf 14966579355) (lf 16913129596) (lf 14966579355) (lf 14966579355)) (lf 98531217785703672605851654) (lf 1062975421309026468) (lf 3522871)) (node (lf 26940786663461) (lf 1958095) (lf 139104396091621) (lf 3457383))) (node (node (node (lf 647215) (lf 15301640216) (lf 647215) (lf 647215)) (lf 12550824099) (lf 14967070875) (lf 8523833451)) (node (node (lf 10330320810210796666888) (lf 1597504) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8523341855) (lf 106390194929471084095537184) (lf 3195149)) (node (node (lf 53330676293657) (lf 138553766936676) (lf 53330676293657) (lf 53330676293657)) (lf 8560262142083443769540) (lf 9076870068535266164902) (lf 3342663)) (node (lf 10994736881380318601250) (lf 6107603027) (lf 69826438324327) (lf 3506547))))) (node (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 1053937981860438178) (lf 14295916691) (lf 13503584176538449985582)) (node (node (lf 1695903) (lf 10469310492) (lf 1695903) (lf 1695903)) (lf 12685041813) (lf 68725987057755) (lf 16980599019)) (node (node (lf 1269787) (lf 15033172032) (lf 1269787) (lf 1269787)) (lf 35738356260897) (lf 123710025179345) (lf 3260687)) (node (node (lf 88521290514576) (lf 16913399932) (lf 88521290514576) (lf 88521290514576)) (lf 8560262142083443753096) (lf 57731273269289) (lf 3490121))) (node (node (node (lf 78582687194285503361908741) (lf 10469212167) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8707655931444491223180) (lf 119311307530389) (lf 132507057856721)) (node (node (lf 14026940553) (lf 11543085096) (lf 14026940553) (lf 14026940553)) (lf 105015911211163) (lf 123709890977949) (lf 114852565098911132447113276)) (node (node (lf 85837127663781805736280084) (lf 15436636262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1614019) (lf 15772459235) (lf 3391773)) (node (lf 8338730055520019054755) (lf 1925339) (lf 7449960547) (lf 3539285))) (node (node (node (lf 1237127) (lf 1695879) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 1540279456575832086) (lf 13651140117477859147826)) (node (node (lf 46731190509587) (lf 11543248940) (lf 46731190509587) (lf 46731190509587)) (lf 68723839311901) (lf 9298167940976811344028) (lf 1148555360443547838)) (node (node (lf 2080595991) (lf 14227767375) (lf 2080595991) (lf 2080595991)) (lf 125908377215173) (lf 107598678076773038304034852) (lf 3326251)) (node (lf 1368103) (lf 13758931085) (lf 68726792478765) (lf 3514795))) (node (node (node (lf 24740957888517) (lf 327704) (lf 24740957888517) (lf 24740957888517)) (lf 97318457409680) (lf 15101272265) (lf 2023655)) (node (node (lf 2080579607) (lf 109963645616186) (lf 2080579607) (lf 2080579607)) (lf 35738356244511) (lf 140202833862815) (lf 3350935)) (node (node (lf 35736342749209) (lf 126458065109076) (lf 35736342749209) (lf 35736342749209)) (lf 44535120453701) (lf 13208364209916567371814) (lf 3350935)) (node (lf 10920688686960707141640) (lf 12396644407632502292496) (lf 132507057627309) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 26941055082509) (lf 51132995624981) (lf 132507192058031)) (node (node (lf 5435957261) (lf 10469531676) (lf 5435957261) (lf 5435957261)) (lf 12684927125) (lf 68725987057749) (lf 17114816731)) (node (node (lf 10404368998033204142098) (lf 16912449600) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 70922862583841) (lf 1013431976714764496) (lf 3358995)) (node (lf 1335331) (lf 745551) (lf 128108608659657) (lf 3244363))) (node (node (node (lf 11074117765) (lf 11543085063) (lf 11074117765) (lf 11074117765)) (lf 3288719403) (lf 121510599237781) (lf 1085498367650955440)) (node (node (lf 7674638256168252833928) (lf 1597480) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9224227824150619963546) (lf 123709890928845) (lf 139105000063164)) (node (node (lf 88521223397517) (lf 16913031292) (lf 88521223397517) (lf 88521223397517)) (lf 1613893) (lf 15772442787) (lf 3178785)) (node (lf 24741763391493) (lf 6241787981) (lf 16040960235) (lf 3473751))) (node (node (node (lf 22541666164741) (lf 15033491552) (lf 22541666164741) (lf 22541666164741)) (lf 16040452263) (lf 6510288981) (lf 2023603)) (node (node (lf 46731190509573) (lf 11543371820) (lf 46731190509573) (lf 46731190509573)) (lf 12685107357) (lf 6510338139) (lf 70927023841377)) (node (node (lf 6375596055) (lf 15301640271) (lf 6375596055) (lf 6375596055)) (lf 125908377182341) (lf 130307766132933) (lf 3178801)) (node (lf 6912548903) (lf 663631) (lf 13429720636300764741676) (lf 3424613))) (node (node (node (lf 112711552868493) (lf 548888) (lf 112711552868493) (lf 112711552868493)) (lf 417827) (lf 6376087635) (lf 1908953)) (node (node (lf 253975) (lf 123157785346106) (lf 253975) (lf 253975)) (lf 8523358271) (lf 1843297) (lf 3482023)) (node (node (lf 35736342732825) (lf 125359358771296) (lf 35736342732825) (lf 35736342732825)) (lf 99135754527527676485877828) (lf 131407277777123) (lf 3506497)) (node (lf 10920940892388331913224) (lf 132506252353737) (lf 139104127393965) (lf 3309935)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (lf 90673421238059478307602444) (lf 102762974726248130400632900) (lf 8855513644349823500462)) (node (node (lf 5436088337) (lf 13892812828) (lf 5436088337) (lf 5436088337)) (lf 170428463464470) (lf 68725987057693) (lf 9372081034554964132026)) (node (node (lf 102814874558611) (lf 1597519) (lf 102814874558611) (lf 102814874558611)) (lf 11806492703664705601568) (lf 1013430876934635680) (lf 3424537)) (node (lf 6644129827) (lf 12175328519692063703106) (lf 16175145189) (lf 3178833))) (node (node (node (lf 13221798021) (lf 524295) (lf 13221798021) (lf 13221798021)) (lf 4228243499) (lf 990910679573217428) (lf 958547)) (node (node (lf 1812127763) (lf 14227767336) (lf 1812127763) (lf 1812127763)) (lf 35738222026797) (lf 123709890863261) (lf 2089087)) (node (node (lf 8117414157133615939732) (lf 13893173320) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 46734143692805) (lf 59930162520133) (lf 3375401)) (node (lf 10773348923200854310916) (lf 7315497029) (lf 16040943843) (lf 3211615))) (node (node (node (lf 40133852274697) (lf 15436144742) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622121) (lf 6510288921) (lf 1859795)) (node (node (lf 14295408787) (lf 125355869110316) (lf 14295408787) (lf 14295408787)) (lf 139100906021021) (lf 6510338079) (lf 3162371)) (node (node (lf 12819112095) (lf 1966159) (lf 12819112095) (lf 12819112095)) (lf 8412670172895966150788) (lf 1062977070778040516) (lf 3424567)) (node (lf 127005338427555) (lf 1712335) (lf 139104127639781) (lf 3359079))) (node (node (node (lf 918828891648401540) (lf 1695768) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532083) (lf 16846135515) (lf 8389615723)) (node (node (lf 18143619768329) (lf 138550948364346) (lf 18143619768329) (lf 18143619768329)) (lf 8523341883) (lf 70925010329633) (lf 3383707)) (node (node (lf 53330676293661) (lf 139653010145376) (lf 53330676293661) (lf 53330676293661)) (lf 99135754527527676485861384) (lf 9076870068535266394278) (lf 3227973)) (node (lf 58827831877675) (lf 8855378520966094717072) (lf 9298226494919463764140) (lf 3391859)))) (node (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (lf 130303739125925) (lf 102762974726246480931749908) (lf 132507192107217)) (node (node (lf 11879456909) (lf 126454307012636) (lf 11879456909) (lf 11879456909)) (lf 94905178124558541550665770) (lf 105180088500219139439820828) (lf 114852675792889672658419804)) (node (node (lf 981871590655615122) (lf 15033983072) (lf 981871590655615122) (lf 981871590655615122)) (lf 565315) (lf 6778806307) (lf 3244315)) (node (lf 15235063971) (lf 1925325) (lf 1080992019110461640) (lf 3391829))) (node (node (node (lf 188423) (lf 1597575) (lf 188423) (lf 188423)) (lf 11879702699) (lf 6376071191) (lf 1007667)) (node (node (lf 7748434236364146507923) (lf 1966120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570860077) (lf 139103053717661) (lf 14093889002892771967038)) (node (node (lf 1302559) (lf 126457259802696) (lf 1302559) (lf 1302559)) (lf 97926090784102505085681668) (lf 107598678076773038304280612) (lf 3506473)) (node (lf 11611185285) (lf 14832771277) (lf 9224444023324234498218) (lf 3375457))) (node (node (node (lf 79174032212100) (lf 16912539772) (lf 79174032212100) (lf 79174032212100)) (lf 35737416572945) (lf 48933972287513) (lf 8389566565)) (node (node (lf 14295408773) (lf 139649520484396) (lf 14295408773) (lf 14295408773)) (lf 139100905906333) (lf 8523603999) (lf 3252619)) (node (node (lf 12819095703) (lf 17046683727) (lf 12819095703) (lf 12819095703)) (lf 927851487757353094) (lf 1062977070777794724) (lf 3359035)) (node (lf 22542605918217) (lf 1712209) (lf 132507057823949) (lf 3506535))) (node (node (node (lf 9961593105864873607174) (lf 15435874328) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550824083) (lf 14698569883) (lf 8523833435)) (node (node (lf 10330573015638421454868) (lf 13422362688) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 140200551866543) (lf 106390194929471084095471648) (lf 3326221)) (node (node (lf 53330676293649) (lf 139653278580836) (lf 53330676293649) (lf 53330676293649)) (lf 7969930299079227113608) (lf 9076870067985174806694) (lf 3375433)) (node (lf 102816082665643) (lf 5704933395) (lf 61030076833839) (lf 3539315))))) (node (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 1053944579064422562) (lf 14698569875) (lf 132507192090855)) (node (node (lf 1695919) (lf 94568469331996) (lf 1695919) (lf 1695919)) (lf 1548453) (lf 68725718605909) (lf 16980599003)) (node (node (lf 32437673631771) (lf 15301640256) (lf 32437673631771) (lf 32437673631771)) (lf 70922862583869) (lf 123710025179297) (lf 3293455)) (node (node (lf 123156108132508) (lf 17047617662) (lf 123156108132508) (lf 123156108132508)) (lf 647245) (lf 57731139051561) (lf 3539273))) (node (node (node (lf 10000343173) (lf 10470088732) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488486540) (lf 121510330785941) (lf 1085498367919587536)) (node (node (lf 11879587985) (lf 12482723880) (lf 11879587985) (lf 11879587985)) (lf 7010609527555859234970) (lf 139103053766869) (lf 114852675792886373586534460)) (node (node (lf 85837127663781805736280076) (lf 1966147) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1630403) (lf 15369789603) (lf 3440925)) (node (lf 1351717) (lf 1053962173398220994) (lf 7449960491) (lf 3359063))) (node (node (node (lf 1368199) (lf 14227767303) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 1540282755513368598) (lf 2056439)) (node (node (lf 15944596496389) (lf 11543273516) (lf 15944596496389) (lf 15944596496389)) (lf 68723570745373) (lf 9298167940976811278492) (lf 1148555359906676926)) (node (node (lf 4228112411) (lf 14228774996) (lf 4228112411) (lf 4228112411)) (lf 117111478853765) (lf 130307766132963) (lf 3391789)) (node (lf 2751782947) (lf 15906611405) (lf 68726792429645) (lf 3539297))) (node (node (node (lf 9887797112474236461060) (lf 11543085080) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 131953275027600) (lf 123159866671304) (lf 17114783975)) (node (node (lf 2080579607) (lf 12482895930) (lf 2080579607) (lf 2080579607)) (lf 69823350956091) (lf 140202699612319) (lf 3391749)) (node (node (lf 53328528793625) (lf 16107864148) (lf 53328528793625) (lf 53328528793625)) (lf 40136939708425) (lf 13208337187768711561254) (lf 3375425)) (node (lf 10920940892388331929636) (lf 132505178579145) (lf 139104127590605) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 90671650296583557193433100) (lf 46734814781461) (lf 140203907735727)) (node (node (lf 3288473609) (lf 13087506460) (lf 3288473609) (lf 3288473609)) (lf 103366039732372) (lf 53332555767837) (lf 17114816699)) (node (node (lf 87421711769747) (lf 17046683712) (lf 87421711769747) (lf 87421711769747)) (lf 35738221944865) (lf 1013431976714764448) (lf 3277077)) (node (lf 2617548835) (lf 876623) (lf 16175145191) (lf 3260747))) (node (node (node (lf 13221601413) (lf 11543830572) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 119311307415701) (lf 1085497268139327664)) (node (node (lf 1204243) (lf 13422362664) (lf 1204243) (lf 1204243)) (lf 9224218816401005428890) (lf 139103322218709) (lf 139104999932092)) (node (node (lf 121506572230805) (lf 17046683715) (lf 121506572230805) (lf 121506572230805)) (lf 46734412161093) (lf 8634112179769926238370) (lf 3457315)) (node (lf 55528357437477) (lf 7315529805) (lf 15906726115) (lf 3490135))) (node (node (node (lf 40133852209157) (lf 15301640199) (lf 40133852209157) (lf 40133852209157)) (lf 16040583343) (lf 5973385289) (lf 2056419)) (node (node (lf 10182728842672787832836) (lf 13892943916) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16980091067) (lf 69825498701915) (lf 70927023841345)) (node (node (lf 86441664369572614550798358) (lf 15302516836) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7822338331541218279556) (lf 130307766132901) (lf 3211569)) (node (lf 6912532515) (lf 647239) (lf 132507057873125) (lf 3457381))) (node (node (node (lf 95118293049477) (lf 1597464) (lf 95118293049477) (lf 95118293049477)) (lf 417811) (lf 6376087579) (lf 16510681304)) (node (node (lf 10604437638) (lf 125356808634426) (lf 10604437638) (lf 10604437638)) (lf 69823350956079) (lf 53332690051153) (lf 3514795)) (node (node (lf 53328528777241) (lf 126458870415456) (lf 53328528777241) (lf 53328528777241)) (lf 99135164195684672269221896) (lf 131407143526567) (lf 3522881)) (node (lf 1400875) (lf 132505178546321) (lf 9298240007368016167084) (lf 3342703)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390292645) (lf 102762089264516544363790356) (lf 9372026984762365821102)) (node (node (lf 5436219409) (lf 116558702215196) (lf 5436219409) (lf 5436219409)) (lf 170427658059798) (lf 68725718556749) (lf 2072701)) (node (node (lf 120407060603027) (lf 14227767363) (lf 120407060603027) (lf 120407060603027)) (lf 11806492703664705503264) (lf 1859683) (lf 3473689)) (node (lf 87650737709102135901454371) (lf 1695949) (lf 132506789388489) (lf 3211601))) (node (node (node (lf 7231862348606289805445) (lf 1105984) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468971) (lf 972894631594852500) (lf 958515)) (node (node (lf 82814444134824463330082835) (lf 15033172008) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35738222026781) (lf 139103322218653) (lf 14093889002893577404510)) (node (node (lf 8117414157133615939724) (lf 116561655005256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 55530236715013) (lf 59930430971973) (lf 3408169)) (node (lf 11611185315) (lf 5167947789) (lf 16846282987) (lf 3277151))) (node (node (node (lf 40134926016521) (lf 1966087) (lf 40134926016521) (lf 40134926016521)) (lf 35737416605737) (lf 5973286937) (lf 1859763)) (node (node (lf 10537312389) (lf 126455380754476) (lf 10537312389) (lf 10537312389)) (lf 12684992669) (lf 69825498701855) (lf 3187075)) (node (node (lf 14966595743) (lf 1966287) (lf 14966595743) (lf 14966595743)) (lf 1630279) (lf 1062977070778040484) (lf 3473719)) (node (lf 95668720124038) (lf 1695943) (lf 130307900350637) (lf 3408231))) (node (node (node (lf 647185) (lf 14227767320) (lf 647185) (lf 647185)) (lf 1466531) (lf 14832853147) (lf 8389615707)) (node (node (lf 48930482233367) (lf 139650460008506) (lf 48930482233367) (lf 48930482233367)) (lf 69823216705567) (lf 106390194929471084095537232) (lf 3178761)) (node (node (lf 35736342700049) (lf 126459138850916) (lf 35736342700049) (lf 35736342700049)) (lf 119310502125765) (lf 8781695141208057757862) (lf 3211591)) (node (lf 10994736874783114616866) (lf 1728595) (lf 9298240007367613317292) (lf 3424627)))) (node (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (lf 130303739076749) (lf 102762974726248130400518164) (lf 132507192107185)) (node (node (lf 14026940557) (lf 16107405340) (lf 14026940557) (lf 14026940557)) (lf 94905178124558541550665754) (lf 105181121531399715726917660) (lf 114852675792889672658419772)) (node (node (lf 981886983952621714) (lf 15301640259) (lf 981886983952621714) (lf 981886983952621714)) (lf 581699) (lf 7181492323) (lf 3277083)) (node (lf 11476983971) (lf 1794255) (lf 1925227) (lf 3424597))) (node (node (node (lf 319495) (lf 13422362631) (lf 319495) (lf 319495)) (lf 11879702695) (lf 6375923735) (lf 811091)) (node (node (lf 1220629) (lf 16912449576) (lf 1220629) (lf 1220629)) (lf 68723570860061) (lf 139103053652125) (lf 140203773386943)) (node (node (lf 2214846491) (lf 16107765832) (lf 2214846491) (lf 2214846491)) (lf 97926681079912863791333380) (lf 107598382910851810972958756) (lf 3522857)) (node (lf 15369347237) (lf 15906513101) (lf 1941613) (lf 3408225))) (node (node (node (lf 109960357789828) (lf 17046683655) (lf 109960357789828) (lf 109960357789828)) (lf 11215841098488869093392) (lf 53332287234073) (lf 8389566549)) (node (node (lf 954848892909928580) (lf 12482773050) (lf 954848892909928580) (lf 954848892909928580)) (lf 1135011022429847708) (lf 105785658228184424664121374) (lf 3260675)) (node (node (lf 14966841503) (lf 17047347326) (lf 14966841503) (lf 14966841503)) (lf 8486430125394151096454) (lf 1892455) (lf 3391803)) (node (lf 26940786663433) (lf 53331750395977) (lf 132507057823917) (lf 3539303))) (node (node (node (lf 1302673) (lf 1966104) (lf 1302673) (lf 1302673)) (lf 1548467) (lf 9224371956933029675162) (lf 8523833403)) (node (node (lf 10330573011789929414664) (lf 647232) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 140200551866527) (lf 106390194929471083827036192) (lf 3162383)) (node (node (lf 87046200935750735069642768) (lf 16108011622) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8560226109437932765320) (lf 1908841) (lf 3408201)) (node (lf 102815948431523) (lf 745555) (lf 69826438324271) (lf 3252619))))) (node (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 981901281160872082) (lf 140203907735787)) (node (node (lf 927837191354318982) (lf 102265050841116) (lf 927837191354318982) (lf 927837191354318982)) (lf 1548437) (lf 68725718605853) (lf 16980598971)) (node (node (lf 32437539397651) (lf 15435874368) (lf 32437539397651) (lf 32437539397651)) (lf 35738356162593) (lf 123709890961617) (lf 3326223)) (node (node (lf 123156108132496) (lf 139654889193596) (lf 123156108132496) (lf 123156108132496)) (lf 630851) (lf 132506789404901) (lf 3162443))) (node (node (node (lf 11074084997) (lf 327687) (lf 11074084997) (lf 11074084997)) (lf 8707709974640019669132) (lf 117112149942421) (lf 1085498367919587504)) (node (node (lf 14027071633) (lf 524328) (lf 14027071633) (lf 14027071633)) (lf 9224227824150620029098) (lf 121510733455517) (lf 139104127525053)) (node (node (lf 85837127663781805736230924) (lf 1966275) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1728707) (lf 15772475619) (lf 3522845)) (node (lf 24741763391523) (lf 1679437) (lf 7181459499) (lf 3408215))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 1540282755110715414) (lf 2023651)) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (lf 11658900734477227884572) (lf 9298167940976408625308) (lf 1148553160883421374)) (node (node (lf 6375596059) (lf 15033172047) (lf 6375596059) (lf 6375596059)) (lf 125907571875973) (lf 130307497681061) (lf 3440941)) (node (lf 3154452519) (lf 14832738445) (lf 68726792429613) (lf 3375461))) (node (node (node (lf 9887797121270329483268) (lf 12482723864) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1466419) (lf 1794139) (lf 2023657)) (node (node (lf 204823) (lf 13893058618) (lf 204823) (lf 204823)) (lf 4362592303) (lf 1008928926708908190) (lf 3416479)) (node (node (lf 53330676293663) (lf 138552693194836) (lf 53330676293663) (lf 53330676293663)) (lf 57729796874309) (lf 13208364209916567142438) (lf 3408193)) (node (lf 10920940888539839889416) (lf 132506252353741) (lf 139104127590573) (lf 3260783)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (lf 90673421238059478307651620) (lf 51132995510293) (lf 140203773485287)) (node (node (lf 5435957257) (lf 109961632350236) (lf 5435957257) (lf 5435957257)) (lf 4228177943) (lf 68725987057741) (lf 16846250171)) (node (node (lf 102815008792731) (lf 13422362691) (lf 102815008792731) (lf 102815008792731)) (lf 11806208975238779502624) (lf 1013431976714698912) (lf 3375385)) (node (lf 2886000675) (lf 876611) (lf 132506789404873) (lf 3293515))) (node (node (node (lf 11074183301) (lf 12482723847) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 121510330671253) (lf 1007733)) (node (node (lf 1543675923) (lf 647208) (lf 1543675923) (lf 1543675923)) (lf 9224227823600260169882) (lf 123709890928797) (lf 1139548160517701820)) (node (node (lf 121506572181645) (lf 17047249022) (lf 121506572181645) (lf 121506572181645)) (lf 55530505183301) (lf 1876069) (lf 3178789)) (node (lf 55528088969221) (lf 5436448781) (lf 16846266603) (lf 3539287))) (node (node (node (lf 40134925950981) (lf 15301927012) (lf 40134925950981) (lf 40134925950981)) (lf 1450033) (lf 5973385241) (lf 2056403)) (node (node (lf 10537312403) (lf 116559775957036) (lf 10537312403) (lf 10537312403)) (lf 103916399599773) (lf 53332690034719) (lf 70927023611969)) (node (node (lf 10805829787) (lf 15435874383) (lf 10805829787) (lf 10805829787)) (lf 8412634141899923931268) (lf 128108474179749) (lf 3359031)) (node (lf 6912598055) (lf 778319) (lf 139104396091627) (lf 3506533))) (node (node (node (lf 112711552966797) (lf 13422362648) (lf 112711552966797) (lf 112711552966797)) (lf 3959840803) (lf 14967087323) (lf 2056315)) (node (node (lf 18143619768341) (lf 126456320278586) (lf 18143619768341) (lf 18143619768341)) (lf 4228341807) (lf 70925010329693) (lf 3522821)) (node (node (lf 35736342732817) (lf 16107962464) (lf 35736342732817) (lf 35736342732817)) (lf 99135754527523827993837576) (lf 127008828350631) (lf 3547567)) (node (lf 58827026571307) (lf 132506252353681) (lf 8855504637150434525356) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 97318390292621) (lf 102762974726248130400632852) (lf 9372022478413690945710)) (node (node (lf 82209907429036952849055752) (lf 123155772080156) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 170428463366166) (lf 68725718556701) (lf 70926889492541)) (node (node (lf 120409073885339) (lf 14228676692) (lf 120409073885339) (lf 120409073885339)) (lf 11806492703664571285536) (lf 6913040483) (lf 3490073)) (node (lf 11208532131) (lf 1679555) (lf 15638241481) (lf 3342673))) (node (node (node (lf 1105927) (lf 1597447) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 990909030104334484) (lf 1007715)) (node (node (lf 10403094675) (lf 15301640232) (lf 10403094675) (lf 10403094675)) (lf 68723839311931) (lf 139103053717709) (lf 14093889002893577404478)) (node (node (lf 8117414155484147122316) (lf 123158724870216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 55531042086981) (lf 59930162274341) (lf 3424553)) (node (lf 125905692565667) (lf 7315496973) (lf 16040943787) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 1966215) (lf 40134926082057) (lf 40134926082057)) (lf 26941055115281) (lf 53332287332425) (lf 1728691)) (node (node (lf 117108525670533) (lf 16107536428) (lf 117108525670533) (lf 117108525670533)) (lf 16980091053) (lf 8523604059) (lf 3195139)) (node (node (lf 12819095707) (lf 16912449615) (lf 12819095707) (lf 12819095707)) (lf 6912811079) (lf 1044961022799544484) (lf 3506487)) (node (lf 126455515504774) (lf 1827023) (lf 139104127639725) (lf 3424615))) (node (node (node (lf 647199) (lf 15033171992) (lf 647199) (lf 647199)) (lf 1466515) (lf 14967070931) (lf 8389615675)) (node (node (lf 18143619751945) (lf 548928) (lf 18143619751945) (lf 18143619751945)) (lf 8523341871) (lf 106389051217826615441096736) (lf 3178765)) (node (node (lf 53328528744465) (lf 16107995236) (lf 53328528744465) (lf 53328528744465)) (lf 119311039013063) (lf 9076843046387410583718) (lf 3227975)) (node (lf 10994736881380318609451) (lf 696403) (lf 1957999) (lf 3473779)))) (node (node (node (node (lf 4630618117) (lf 196615) (lf 4630618117) (lf 4630618117)) (lf 6936768500368374268044) (lf 121510599237843) (lf 132507192074449)) (node (node (lf 10805715081) (lf 138548935098396) (lf 10805715081) (lf 10805715081)) (lf 94905178124557991190806554) (lf 123709890978005) (lf 114852675792889672658288700)) (node (node (lf 1286173) (lf 15302418532) (lf 1286173) (lf 1286173)) (lf 680003) (lf 6913024035) (lf 3326235)) (node (lf 12013854883) (lf 1794243) (lf 7449976939) (lf 3473749))) (node (node (node (lf 581639) (lf 13422878792) (lf 581639) (lf 581639)) (lf 12819243183) (lf 1540282755513466950) (lf 811059)) (node (node (lf 15944596496403) (lf 17046683688) (lf 15944596496403) (lf 15944596496403)) (lf 35738221912093) (lf 9298167940976811344076) (lf 1148555360443678942)) (node (node (lf 2214846487) (lf 138551887888456) (lf 2214846487) (lf 2214846487)) (lf 117111747322053) (lf 107598678058756990325784612) (lf 3195179)) (node (lf 15369281669) (lf 14832738501) (lf 68726792478821) (lf 3440993))) (node (node (node (lf 1155085) (lf 17046757502) (lf 1155085) (lf 1155085)) (lf 132503030849709) (lf 15101272277) (lf 7852564565)) (node (node (lf 1237015) (lf 12482797626) (lf 1237015) (lf 1237015)) (lf 1564735) (lf 140202833862875) (lf 3285391)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (lf 1035941177349128326) (lf 57731273482311) (lf 3440955)) (node (lf 26940786647049) (lf 53331750363153) (lf 139104396091597) (lf 3441003))) (node (node (node (lf 1433745) (lf 16912449560) (lf 1433745) (lf 1433745)) (lf 1466533) (lf 1810525) (lf 8255266875)) (node (node (lf 10330573015638421454856) (lf 1695808) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 105015844126878) (lf 106390194929469984315408416) (lf 3211535)) (node (node (lf 123705863954589) (lf 138553901154406) (lf 123705863954589) (lf 123705863954589)) (lf 8560262138234951729288) (lf 57731273498697) (lf 3424585)) (node (lf 129204227498147) (lf 679955) (lf 69826438291503) (lf 3449251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4a4c4c3430861 0xba44c5c4410c82 0xe924c6c0eb09a6 0x10724c7c4a9097a) (w 0x110a20ac4150c66 0xa4220ec0e708a6 0x72c2b189918c7e 0x6040bf80869327)) (q (w 0x1a2434583a482ff 0x1bf4400874a932b 0xfc425083a48e97 0x24cc48886a90776) (w 0x26663a78292932f 0x1aa24cdc6770d39 0x1ff43c5499d895a 0x267e00083930db2))) (q (q (w 0xbfa4d0c0bd0519 0x1afa4d1c07d00fe 0x12c41d249a58cc2 0x20243cd49a78942) (w 0xe924d5c7671353 0x1db24d6c4a5096e 0x1604456476d8de2 0x11924d8c939135f)) (q (w 0x244435489a7135a 0x26ce2be866d1266 0x19844d985d91361 0x2694304893b0c0e) (w 0x26ce3f787cc9363 0x436cc6db0db1 0x1b5c40186fe8db7 0x4144dac00100f6)))) (q (q (q (w 0x49c0918063020e 0x82431c829a936f 0x1d7409384170a76 0x1b9c39087990f8e) (w 0x197c3e987d50de6 0x1c863ff87688413 0x7024dcc19b0a59 0x18b24ddc005001e)) (q (w 0x158a4dec59304c6 0x116406385170412 0x21bc49c81ad0396 0x5cc46489bd115a) (w 0x1d3a104c26911f6 0x26fe3b289bd902a 0x72c18789c18522 0x265c10449c384aa))) (q (q (w 0xb3447182ff00fa 0x18342fb86ab05ae 0x11fc16f86091276 0x269c49b898f111e) (w 0x24cc30389ad126a 0x20543e942099222 0x158c4e2c7c7132f 0x145c0d681cb0a76)) (q (w 0x272632f88ad138f 0x24e4304893b0bee 0x16f42f085d91192 0x181c4d689350412) (w 0x23ea104c9111266 0x1aac2f088c9057e 0x263c44782090562 0x82630389331222))))) (q (q (q (q (w 0x11f420089c91269 0x24e41d282ff02ae 0x17642ef82cd1192 0x1aa435685bd0bc2) (w 0x18342fb86c30412 0x24ec49989110c0e 0x8264d889a50c12 0x8224d8c2e111c5)) (q (w 0xfbc28742098cc2 0x24dc447817f1393 0x20fc499848b092e 0x202440349cb88fe) (w 0x1a7c4e7c767139b 0x273c18949d18626 0x27460bc89d093a7 0x275624f84ab0749))) (q (q (w 0x8a411281990409 0x27661fb841693af 0x1bb43d049db8892 0x27760bc83128f43) (w 0x27724efc5dd0aa9 0x1f4c4c949e18da2 0x39c14b47d38e9e 0x15524f1c2df1327)) (q (w 0x10624f2c5dd037a 0x155c49a89e78656 0x24dc0d280f708be 0x270c4f081e503d2) (w 0x279446482c104aa 0x18f431f85171272 0x1f642b185150c62 0x11244f187550dd6)))) (q (q (q (w 0x1d9439981cb0cda 0x22b43e986f30f32 0x1f4e16f866110de 0x1f6437587551325) (w 0x164c49c85170ac6 0x21bc45681cb0fa6 0x164c4ef47d385be 0x1b0c3e988fa93bf)) (q (w 0x182449d85f70cc2 0x1f4e104893f134a 0x1c1a4f1c49309f1 0x8a2371c07b0dc6) (w 0x364146470780d2 0x1bf440086f493d3 0x190a02cc07b00b2 0x125c34f46f58fe2))) (q (q (w 0x1fc440a880493d7 0x1c424f6c6430d3e 0xb0447d49ef9012 0x223c16188fa93e3) (w 0xa340188015019e 0x27942ad86550a4a 0x27c446485dd037a 0x244415889af1272)) (q (w 0x2694304893b107e 0x1f4c2be8209127e 0x190c2af844293e3 0x117c49a83f701ce) (w 0x1fcc3d689e1126e 0x1bcc37386ed0eca 0xa443a787510eae 0x157e224867704d2)))))) (q (q (q (q (q (w 0x1d94379874f1325 0x5ac12a830f0dcf 0xb2c164888f1192 0x22b40e5855f11c6) (w 0x24ec16f857d0cda 0x27c44378209127e 0x18243e986c311f6 0x1b9c1884993934a)) (q (w 0x6f4373c8c904aa 0x8a404e862c93e7 0x1b9c4fac5dd04c2 0x44c15646e793e6) (w 0x6e40df8203002a 0x31c146888f037a 0x1bcc3cc89db017a 0x39c4e582970e9e))) (q (q (w 0x1b4449b845f126a 0x9cc17e80870dce 0x22b40e5855f11c6 0x24e447d89930cda) (w 0x183436189af05be 0x20fc49989110c0e 0x24fc4d286091276 0x21bc3e9857d0412)) (q (w 0x1d922afc66113e2 0x26fc4f046e7902a 0x23ec49b80e70526 0x27c4361845f05be) (w 0x197449a86610cda 0x15f4437855f0c6a 0x826104893f0fa6 0x158a2afc1790629)))) (q (q (q (w 0x264e31887d38396 0x1962104c2091279 0xd242a949a58802 0x272e3ff87a8935f) (w 0x26ac20a49db9032 0x1ffc3a949ab861e 0xa4c4f8c8190ea7 0x27ce17580e70d72)) (q (w 0x27de0dc81bf0029 0x11024fcc4d109f1 0x27ee26886f30f4a 0xbac4fec0e70525) (w 0x19624ffc74f0c6a 0x18bc4f94a018d0e 0x205440949f38c6a 0x12340b984f89407))) (q (q (w 0x1d663788758940b 0x1f5a4d8c2731361 0x1b9c40947d78ffe 0x281e26889f29027) (w 0x16bc1e284730749 0x223a504c6590862 0xac4161828d01b2 0x28362d585709417)) (q (w 0xf04200835b074a 0x14842aa85570cb2 0x283e41f89331222 0x13e440388090f79) (w 0x28462a78434900f 0x1dac3e0c7c30f81 0xbac4e083109427 0x19844a086cd0396))))) (q (q (q (q (w 0x273c18b49c18c6a 0x198c4e0893a942b 0x285e25684329383 0x24e250cc16b10dd) (w 0x6f450dc93f0cb6 0x37c05d4a1d85ae 0x1a343614a1f8206 0xb7c17084c911c6)) (q (w 0x27fc14984411282 0x1d94379874f0f4a 0x39c31a8633062e 0x176434086aa9443) (w 0x1b3c49e893f1282 0x12ec3564a238da2 0x223c513c687144b 0xacc15f893f11c6))) (q (q (w 0x151c3554a298582 0x27fc4a086810cb2 0x1aac2a884348a8f 0x151a4ffc6450cd2) (w 0x285a2a3c3170dce 0x288c2a346e788be 0x27fc373893702f2 0x27fe508866c8a8f)) (q (w 0x28464ff84491441 0x198450bca071281 0x5e45118a111457 0x117c4e089fe9423) (w 0x151c49f8a11126e 0x6f446482551452 0x23ec20180d304ee 0x151e14288ad10de)))) (q (q (q (w 0x1aac35685d71359 0x10dc1e086b09383 0x1a0c34289ad074a 0x70432d893f1382) (w 0x244414285471272 0x34c00780051266 0x287c14e45478806 0x1d3c3ad89ff8526)) (q (w 0xb8418787650de6 0x223c47182551432 0xb5c16c82cd1192 0x23ec20186350c5e) (w 0x151c14682b1115a 0x27fa508c0d304ee 0x1d3c31a862f05c2 0xa8405d49ff8eb6))) (q (q (w 0x37c3318589141e 0x18d44e182931276 0xac44ff88e30e9e 0x39c14a40df8806) (w 0x24ec507c1cb0543 0x198434686590a42 0x238c06f82eb1282 0x100c31a874f13fe)) (q (w 0x164c33640df8562 0x24f4330845f1433 0x1b4450fc941126e 0x1d94187831705d6) (w 0x24e415880df0de6 0x10ca06fc2550cb6 0x24dc22f8a2d895e 0x28be0b58179111e))))))) (q (q (q (q (q (q (w 0x287a518c6610cd9 0x1d9418986d10d9a 0x238c17089ff0de6 0x28bc06f88c90592) (w 0x284449f865b1272 0x22b42a3828d0562 0x34c20188fb10de 0x164c49e40df84ee)) (q (w 0x175429185550a8f 0x24cc488843313aa 0x19b24eac65b1272 0x19624ffc6490a8e) (w 0x1b4423985251456 0xd2c49b84c5002a 0x10cc21a89d5077e 0x24e441f891113fe))) (q (q (w 0xa4a4eac93f0cb6 0x39c1898a11937e 0x117c49b86d1143f 0xb84437816b13aa) (w 0x287449f888f11c6 0x18d416b82d50592 0x155a4eac2b101be 0x2882210c6530842)) (q (w 0x117c49b84490da2 0xb84508830e943b 0x287449f82cd11c6 0xac431a866901ce) (w 0x163449e4a1190de 0x270c49d86630cda 0x151c49c4a1d8c6a 0x24fc33685478cb6)))) (q (q (q (w 0x250416686611443 0x287417082eb11c6 0xac445682551422 0x28824eac9d51192) (w 0x24dc32482d908be 0x5ac0bc8a2f111e 0x23ec13e89d510de 0x1bfc401878893ab)) (q (w 0x1c3a508c07b0726 0x3ec510c74f102a 0xa1c4ea4a2b8526 0x28ce12a88c893ab) (w 0x3ec4a089fb0e1d 0x24dc356816d0d02 0x18cc224845f0856 0xcc1a749fb817a))) (q (q (w 0x10cc21a89f7077e 0x28d641f8911051a 0x10bc25685571435 0x282c36683129437) (w 0x24dc50d86ad127e 0x223c0b580fb08a6 0x28d405e828901b2 0x1d3c379870f0eca)) (q (w 0x250417580e70526 0x192c33086670cd2 0x18d432286470c92 0x21bc47d89d501be) (w 0x1a141e083a49417 0x24fc35686b10d06 0x24cc48884310a8e 0x56408d45478cda))))) (q (q (q (q (w 0x196c4ff89389437 0x151c32786ad127e 0x15622a3ca0b13aa 0x19624ffc5251412) (w 0x24fc4d686830a56 0x10bc4ff89390cb6 0x282c4998547084a 0x36c00a82810512)) (q (w 0x109648880df107e 0x24e42a3c5250aad 0x39c4fd893f0cb6 0x54212866b085a) (w 0xa2406c80db111e 0x275406f883f1222 0x26f4399442590de 0x16040f2829513f7))) (q (q (w 0x232449d82550396 0x65c0da89390aee 0xa340d289f70336 0x18d441f891104ea) (w 0x72c2bb893a93ff 0x16b44d64a098386 0x28de32686ad0d56 0x13444a086810411)) (q (w 0x1bb43d684410992 0x28dc50482950eae 0x18d431989331222 0x19542ab420981ce) (w 0x24e44fb834b051a 0x54104893f0cb6 0x24dc1ad80e713fe 0x2444224866b08be)))) (q (q (q (w 0x275406f883f1266 0x282c456886f11f6 0xa9c4714209884a 0x5ac50e82df05c2) (w 0x23242d8888f1452 0x270435589ad0976 0x24e432d893f0d5a 0xa3451a89f70c9e)) (q (w 0x37c41f89331222 0x22b443788fb13aa 0x2872376c209084a 0x24fc4e088c91452) (w 0x541a589390cb6 0x9d44d88a2f086a 0x82437686510cae 0x23ec43788ad084a))) (q (q (w 0x24cc48880df13aa 0x5e44e140df907e 0x269c46489370566 0x174c2f382e11276) (w 0x23ec43788ad0b12 0x19b435686ab11c6 0xa34325865104e6 0x24fc31a89331222)) (q (w 0x24d432f89390cba 0x288c50b420981be 0x269c33689370cc2 0x1ab435585d30a9a) (w 0x197449f89331222 0x24da212c65f1272 0x1ac44e189a702f2 0x153417582b31276)))))) (q (q (q (q (q (w 0x19b44a088e30b12 0x191434086830d0e 0x22b447d886f084a 0x244410481bd1192) (w 0x197449f86351266 0x37c49a865f1272 0x15641df86b08413 0x1a141d282890bca)) (q (w 0x1962212c64d0d06 0x153633682810a8a 0x24dc5118a0710dd 0x15343308941134e) (w 0x174c1e283a508e2 0x24fc21286ab0d5a 0x82448889330cba 0x37c49a865f1272))) (q (q (w 0x280c3dd420991f6 0x1aac2ec893c884b 0x1ac41df85528a9b 0x1a0c34283a50bca) (w 0x824335854d0c9a 0x197449f89331222 0x37c49a865f1272 0x1bcc3a789fc8413)) (q (w 0xc3c376c7650a9b 0x5ac12a82e10de7 0xac431a886f115a 0x223c47d82d71192) (w 0x82416688e305b2 0x37c49a865d127e 0x82617089c281bf 0x1d3e33185890cd9)))) (q (q (q (w 0x26c647088310029 0x1d1c3e5c7ff0f95 0x270620180ba8e8f 0x27561fb865f0c85) (w 0x1cfa48bc9170029 0x179c355473f9006 0x27fe06989c093ef 0x10623a2c8090e89)) (q (w 0x1a0c4d64a0787ee 0x144a504c6ab0d62 0x1ba43df4a0b885e 0xdfc1dc8352942f) (w 0x10042194a1d8702 0x28a63b3830e9447 0x150a517c5e10d55 0x1d1e2e382130e8e))) (q (q (w 0x1c9a3e4c8090f91 0xf541c047278de2 0x54c0434a3587a6 0x1f0c4074a37847e) (w 0x1f343f7879e9473 0xc8c192837e9477 0x28fe1a18556947b 0xd7a520c7ef1019)) (q (w 0x18e434f4a438cc6 0x291e33b869e948b 0x1a72524c9c50ac9 0xc3a525c6710b8e) (w 0x1a043544a4d85c2 0xf041df86a8949f 0x1c8e404872294a3 0x294e0de85e70aa9))))) (q (q (q (q (w 0xb5c52ac1b50519 0x2966290855294af 0xe9252dc245010d 0x297e3418a5d8d0a) (w 0x19b2530c6530865 0xb4c3564a638b32 0xab40a98a5a94cb 0x134435c4a5b8552)) (q (w 0x1a1c346898694cf 0x29ae0fe82ac94d3 0x2414536c5d91211 0xbec17e808694df) (w 0x25c416088d094e3 0x29d615988f294e7 0xe4a53bc2c90551 0x14942aa4a798f12))) (q (q (w 0x29f61a1855294f7 0x1a7a53fc3eb0a21 0xbcc1494a818c76 0x1e763ff879c9507) (w 0x18ec35c4a859016 0x2a2633e829a950f 0x2a2e1b7808f06d5 0x622546c3f70881)) (q (w 0x29720c2c18500fa 0x1ac435685cf0bbe 0x2976338869c8313 0x2a3e15484790d91) (w 0x1b5636a87870725 0x1b023c3c3ed010d 0x148c2a94a918c9a 0x26f44024a938b9a)))) (q (q (q (w 0x2a5e2008430952b 0x1afa54cc2eb0621 0x149c2b84a9b89be 0x173c3124a9d8c0a) (w 0x2a863028624953f 0x155a551c607153d 0x162e29083430b16 0x21a552c401086d)) (q (w 0x11d408d4aa7814a 0x20543d24aa9816e 0x12b422f84388f4b 0x2a962528aa49557) (w 0x1b440bc8a150d39 0x1aac1df8a5e955b 0x160c0f34aaf8312 0x72c0f24ab18396))) (q (q (w 0x196c5254ab38b02 0x14ec31b869c9497 0xec01e8294956b 0x1a744e78310956f) (w 0xa4255cc67705c2 0x18dc29d4abb8396 0x1c843894abd8d46 0x1aa2560c30f157f)) (q (w 0x269e3268523134e 0x8a2561c7c30e2d 0x1b7c3c64ac580de 0x1e363d886df8726) (w 0x7aa563c2b30621 0x15c0804ac98356 0x19b2566c45b1597 0x2b462318acf8b2e)))))))) (q (q (q (q (q (q (q (w 0x5b45654ad38c8a 0x2b5619884149597 0x2b5256bc331140d 0x18f420c4ad588ae) (w 0x5e407d4ad98a7e 0x20543f84adb88b2 0xfdc20c89d50f32 0x177c4c247f18a2e)) (q (w 0x2b7628b853893ab 0x150c56fc7c90e69 0x1e6e4f7879a95c3 0x1fbc38a49ef8202) (w 0x5ac1894ae38e72 0x1e2e3c5839295cb 0x1cda573c2b515c9 0x27ec0f447218e42))) (q (q (w 0x9a417081cb1576 0x2bae0638aca95d3 0x1cda576c1bd0519 0x1c840f54aef8ffe) (w 0xef41dd86b095e3 0x31c2278a2a95e7 0x9a417080e702d6 0x200437e4af59102)) (q (w 0x82257bc07b0f26 0x2aca57cc98104d2 0x1ce257dc6e90e6e 0x164433646eb8dd6) (w 0xb6457a88a08e73 0x1a04486868711ea 0x23d457a890c95fb 0x47257ac6870d02)))) (q (q (q (w 0x6244c24aff82b2 0x2bf457a88a1131e 0x1a04497895d0d06 0x263e0b5890c8313) (w 0x10dc4c780d91141 0x297c3278a090782 0x24bc0c48969135a 0x2bd6340895d0d06)) (q (w 0x2bd416c898f1141 0x263e34088810d02 0x16144bd85e5135d 0x19b42308941117e) (w 0x297c32686450afa 0x6244b4892f12ba 0xa1c21b49af8d02 0x282434189ad0c9e))) (q (q (w 0x24bc4ae818912d2 0x1da452649ad8d02 0x6b40f587370dd2 0xb5c48688db04aa) (w 0xd244a0897b00ae 0x282415889ad067e 0x257452f868711ea 0x263c0c48969125e)) (q (w 0x27544d786811102 0x1a044ae892f14be 0x1bfe37f807a8dd3 0x1ba634086e9117d) (w 0x1c6239bc2870dcd 0x1ffc38946f18de2 0x1c5e51c87168e27 0x1f3238cc45d1595))))) (q (q (q (q (w 0x1d2c03d47cd9482 0x263e1ab85648e97 0x105a4d6ca85082d 0xcc456e49af8c82) (w 0x282615b8ab893ab 0x28e607180e11369 0x1bca520c639082d 0x105a379c2e104d2)) (q (w 0x267a526c65d0916 0x14e252fc51d0a3e 0x113419884191476 0x1efc27f4a3b87ee) (w 0x2ae632b828c950b 0x198c4c04acb886a 0x2bd63318af895bb 0x16045598adf0a75))) (q (q (w 0x2afc18b4af98a2e 0x2c063688afd81fe 0x2c0e13982c90519 0xe4a540c6351501) (w 0x124c34f47918f22 0x1cca583c677160b 0x2c2e2b28b09932e 0x16a586ca2101fd)) (q (w 0x1ea2587c09f004a 0x285e27c87a9942e 0x2c46073816d0882 0xdac21f87a50ef5) (w 0x199429486589627 0x19943048570962b 0x1dce3fe8772962f 0x1b4e40086d30001)))) (q (q (q (w 0x2c6633886cb0d71 0x2c6e1fe84cb087d 0x265258ec5b70405 0x2c5a470c68d11c2) (w 0xe6426149958a42 0x16542a944c3898e 0x2c7e1d184be898f 0x110a590c5c712ed)) (q (w 0x18e42094b2387ee 0xf4c3154b258d3e 0x19143624b2787b2 0xc941bc46c58d8e) (w 0xcac1bc46c78646 0x2cae2fb86b69653 0x18b41e285ab0749 0x103429f4b2d8c56))) (q (q (w 0x1744314440d8c7a 0x1f642b14b2f8c0e 0x2cc63aa85f70fde 0x2cce2c786090c55) (w 0x2cb21a9c32306a5 0x19c435c46c78d8e 0x2cd62f18628965b 0x23d259bc0690261)) (q (w 0xaa259cc8eb09a2 0xdf259dc47308ea 0xf1425f4b3d86aa 0x2d062de869a967f) (w 0xa9615586510549 0xaae3048a91162d 0x1a7a381c7e90e05 0xf4c2884a918ce2)))))) (q (q (q (q (q (w 0x20544cc4b4387ae 0x2d1630786c09333 0x1cae37e88010e55 0xd8e27a8363087d) (w 0x104a395c72b00f5 0x135c5084b47881a 0x17742ad4b4989b6 0xeec1e286289697)) (q (w 0x2d3e30386c0969b 0x2d463478201054d 0x2d4e329864f0b75 0x8924d6c9ad0d3d) (w 0x1b0a5aac3c5078e 0x1f8a5abc47308de 0xe4c30087891006 0x436c871a8f13))) (q (q (w 0x101405d46d98216 0x2d6e34782a696b3 0x21a5aec1fd054d 0x1bd25afc26104be) (w 0x14940d146f5902a 0x28de0528a3696c3 0x8823adc8150eb5 0xcc41b74b6383fe)) (q (w 0x1b5e36b800096cb 0x1102381c70300f5 0x2da61fb8b6781ce 0x158a5b5ca410d3d) (w 0x4b45544b6d8a2e 0x2aa60208b0e825b 0x172587c2471639 0xc941ae405d8082)))) (q (q (q (w 0x185e1ec861686bb 0xd7a1adc32506b5 0xf5c273435f864a 0x13a61eb84e889cf) (w 0x26e2296c3290a59 0xf6430a49b98652 0xd4619183508c2b 0x101a1a7c323069d)) (q (w 0x1140ea4407864e 0x184e1ec861283ab 0x3b20ebc04503ad 0xf4c1f840438086) (w 0xfc61e983f281db 0xd3202dc04100b5 0xc94521434d8646 0xf8e1e583e287e7))) (q (q (w 0xcea1acc03f06b1 0xf3c26e433b8636 0x18061e8860089bb 0xf8219ec31b0679) (w 0xf4430143e18796 0x74601e81d08c07 0x295a521c2691505 0xca44d34a5784ea)) (q (w 0x1036319840c934f 0x162541c44f16d1 0x16044e340598072 0x287651e8a1c938f) (w 0x2a3a104c2b30411 0xc8c5574a3d8d22 0x28ee32f8a3a951f 0x297a557c45715d5))))) (q (q (q (q (w 0xf443c44a5f8642 0x1d1e32d87468f13 0x1fc256cc65f15b1 0xec51c47f18cbe) (w 0x2bae3308af49473 0xd8a363cb270d8d 0xae44db436388a2 0x1b863708000936f)) (q (w 0x8a000c6dd0001 0x1bbc01146dd8dca 0x1b96380807a8047 0x1ea377c6fd00f5) (w 0x1c2404b407b8e0a 0x2d638580b4812f 0x6520a6c7290299 0x1e3c1c941958e5a))) (q (q (w 0x16a63ef85a88727 0x190a37ec7f30c85 0x1fec32147018fea 0x1c263fc86428e0b) (w 0x2d2321c7f70c85 0x1fbc3c040b5902a 0x1ca63f787d88e17 0x1e0a0cac7ef0329)) (q (w 0x1f0c3d6472d8f86 0x25e3e180968f03 0x1b723aec8090eb9 0x202437e46dd9012) (w 0x1dfe3ff877e8dfb 0x1d22380c7ff0e01 0x1dbc39e47498ede 0x8e3b780228e7b)))) (q (q (q (w 0x1bba0a6c76f0299 0x200c37c46ef9002 0x1b5e40186d68df3 0x1dda3b7c80314f1) (w 0x1ff439847778ffa 0x1e0e3f487e68e63 0x1ea000c7e90001 0x1edc1c9407b8f6e)) (q (w 0x1bee3b186fa8727 0x1d0a38fc7630e3d 0x1d8c37047438ec6 0xca619480148dc3) (w 0x52191c3230029 0xc9c00a4397872e 0xe861d08014864f 0x5218cc3190029))) (q (q (w 0xe7c00a4325864a 0x1d8e41b8014873f 0x523c7c9130029 0x231c00a47ad9222) (w 0x1f0e45580148f6f 0x523ecc92f0029 0x223400a47df923e 0x1fa649180148fcf)) (q (w 0x523f7c8f90029 0x24ac00a47f390da 0x1fde48d80148feb 0xe9200ac9270029) (w 0x241d240118022 0x4e00983a48013 0xd621d2c83b0749 0xd721acc3cd063a))))))) (q (q (q (q (q (q (w 0xf541ad435d87aa 0xd7e1ea835e86b7 0xc621f9c3d507e5 0x11c19243199072) (w 0xde01b8762864b 0xe923b1c8410f1d 0x20fc3d643a59086 0x1eb641687b68f1f)) (q (w 0x1f623dbc8290f85 0x213c3ef47c390be 0x1f7e41287e68fb3 0x245a3f3c8530fd1) (w 0x20d43f747e9908e 0x1fce41087f28fdf 0x1fda3fac85b0fe9 0x215c00a47f79096))) (q (q (w 0x8261348208802b 0x1fba3fcc2b315d5 0x4c3ec47fb8022 0x10da3fec5dd0ba2) (w 0x443f447ff8646 0x200e08c839e9003 0x15d62ba86470af1 0xe7c401827b0559)) (q (w 0x195c21b48098d22 0x20de13c82ac902b 0x202623a86911012 0xaa241cc27b1381) (w 0x10da401c6911006 0xe7a41dc3c50782 0x1962421c27b04f2 0x1a4423e48478a46)))) (q (q (q (w 0x4434782a890db 0x9ec59d84b90226 0x9ec5a88010911b 0x7f45ad80129157) (w 0x1c1e1678706918f 0x24644a388491369 0x2446327843291f3 0x244e45788a91369)) (q (w 0x245e24981730245 0x246e13481c70521 0x25a48fc1ad03d5 0x1bca04bc06107be) (w 0x249e0b5892384aa 0x233c480892b8572 0x23a443a88b3112a 0x27062c6887c925f))) (q (q (w 0x19b253cc6630cda 0x21ea575c6630b1a 0x1d944de8abb14f2 0x29e613482e10622) (w 0x2bd6432886704aa 0x9a451c81c50521 0x243c49888e31236 0x404025805700a2)) (q (w 0x1da44de871301f6 0x40258ec3130eca 0x95402b8317157e 0x2c7417088c111c6) (w 0x2b9a58ec0c702d6 0x9a41708b518dda 0x22945b7c86316d3 0xad415f88c096e3))))) (q (q (q (q (w 0x2dd61e0834c96e7 0x14845bbc5570aaa 0x39c07d4b798b12 0xc5c3b4871316f7) (w 0x2df60b580c704aa 0x2bd45be8b691181 0x1bb41884b7196e2 0x9545bfc26905c2)) (q (w 0x221444388611106 0xacc4434b7196e2 0x219a5b9cb73110a 0x29e612a844f14f2) (w 0x29e653c844f10c9 0x2e0633685991175 0x2dc453c844f10c5 0x79a5b8c92f16e6))) (q (q (w 0x2a125c1c1c5034e 0x1b0c4864a858e26 0x2b763308adc970b 0x6240e584c9170a) (w 0x290c14a8a8305be 0x9a44de87a513fa 0x15c47d4b8581ce 0x39c5c2870f01fa)) (q (w 0x110a5c4c0c7170f 0x39c5c5c7570f02 0xbcc55d835707ee 0x1984331898712fe) (w 0x2e244854b8d84d2 0x290a5c7c8dd1112 0x24225c8c0fd1442 0x28725c9c66d0b32)))) (q (q (q (w 0x3f4024866714da 0x1aa40738b850e1e 0x31c5c9864507e6 0x28e2536c8891216) (w 0x29b446e4b85838a 0x71403089b694db 0xa4448d8b95824e 0x1c3c38889bd0e46)) (q (w 0x29b45c74b9784d2 0x2e6615c888894db 0x21a4453844f14d9 0x1b62536c92f16e2) (w 0xa7435c81f108da 0x7c6134867d1512 0x112458e8b7f110d 0x1bca36cc25516e6))) (q (q (w 0x221c44b8b7182f2 0x112436c846316fa 0x246a36cc25516e6 0x2e0c4db8b7f85de) (w 0x105427f806106ce 0x26a437587bf024e 0x1c5438989bd0e46 0x15c38c870f0e22)) (q (w 0x20cc47b88fd11f6 0x1c660b6848d018e 0x2a0c16f84c90d85 0x11245c349b793fa) (w 0x1b0a5c1c90b018e 0x243416f8b878cc2 0x13242688b970312 0x12340b68b1101f6)))))) (q (q (q (q (q (w 0x20cc47b88fd1206 0x118c07383f7018e 0x237422488891706 0xbbc5ca82949623) (w 0x1c445cb89bd0e46 0x5b407380fb0e1e 0x2e0c2318971091a 0x21644948957018e)) (q (w 0x23741348449113e 0xbbe46e8b991622 0xbba391c1c71709 0x21e2588c92f0db2) (w 0x145429086f50cbe 0x19f435b85f70af6 0x176443c4b839406 0x18410981ad10fa))) (q (q (w 0x6ac36e4b858b7a 0x32c0318333009e 0x1b6c5c286e48dbb 0x2e0c0c486a90dba) (w 0x3ac07481c3038a 0xd6c1fb82930522 0x21c440f886b10de 0x198c48d87670e8a)) (q (w 0x1d944de8abb10f6 0x9a415c82550622 0x182443e46dd85c2 0x134444081890d7e) (w 0x12340b984f90992 0x112436e846310ee 0x21ec331876b0f82 0xc443b289bd1576)))) (q (q (q (w 0xb8413482b904aa 0x219c43088690dbb 0x29b44978b1110fe 0x1c4c0738ada9237) (w 0x2b9c231876911a2 0x11245b982e1163a 0x230c44280c71182 0x29b4497891b10ca)) (q (w 0x220c5b788a69237 0x200248dc91b114a 0x2bac4b248018026 0x2c46391829094db) (w 0x2c4258ec919128e 0x13fc20a83cb0636 0x12c0288b1d091a 0x2c76063810101f6))) (q (q (w 0x2dbe00980110fbd 0x1ac434186850bd6 0x2da444f82d70d5a 0x4c00889b096d3) (w 0x1a0c34285eb1707 0xb5c5c2c6ad0d62 0x1fca5b4cb6911e6 0x17ac5cac0130022)) (q (w 0x1ab435886830d0a 0x2da65b4887f05ae 0x26a438987c11639 0x1d9c3b4876b137a) (w 0x9a40b58ae70eca 0xb8450f4b1d85c2 0x2c445214a1f84d2 0x2df2588c2f304d2))))) (q (q (q (q (w 0x20b44128821089e 0x2086497891b16e6 0x2b1a412ca030d6d 0x6944d0482d84aa) (w 0x24be4de8aba9237 0xc4414e875d0ecd 0x84a4d0c2550566 0x1d9c09a874500be)) (q (w 0xacc4d083110206 0x2b7c0f5405f84aa 0x2e5e41688d6958f 0x42c38e87830c01) (w 0x2684544846d03e6 0x1ae433e811f0566 0x1d943ad8a030d6e 0x16342b94783905a))) (q (q (w 0x280c35b85f711ae 0x4c1924b998eca 0x16342ef85770022 0x2e6c5cc8b969737) (w 0x70c0e3878311aa 0x290c14880e101c6 0x1e0e17082691576 0x2e6600880130f59)) (q (w 0x20b45cc85df172d 0x1ba43c189bd0eca 0x191433786830d0a 0xb8435686b10c9a) (w 0x6ac0f8478385b2 0x290c02f80b30286 0x19bc37485bd1342 0x9a408f86ad0d62)))) (q (q (q (w 0x280c3ad89bd0566 0xb64170882d0eca 0x1e0c432886b103e 0x7c62ef88f080bf) (w 0x1ac434186851706 0x2a1a3c1c2d90d5a 0x1e0a4d0c9fd1672 0x33c08e405f80be)) (q (w 0x1cc16c8139026a 0xe540408083073a 0x20b202fc82100be 0x47617082690dda) (w 0x9a408e8b511109 0x198c39c478385c2 0x218436e8af49043 0xc3c1886510ea))) (q (q (w 0x2df236ecb7300be 0x23a443386d914f2 0x2dcc36e88871182 0xa3432886ac8db3) (w 0xb6406a81390056 0x2c72015c05f0db2 0x224c5a1894908b2 0x17ac004405f928a)) (q (w 0x1ab435886830d0a 0x1b765b482d70db3 0x2c7202fc02b00be 0xf4c4a288930a1e) (w 0x17c22486dd07ae 0x21cc36e405f8056 0x1b7202fc02b00be 0x17e015805f11ce))))))))) (q (q (q (q (q (q (q (q (w 0x255400880130029 0x17844aa86d90dbb 0x1ac434186850bd6 0x16145b247838d5a) (w 0x2bd606a813894f3 0xb6c3c14b1d80da 0x239c36c8b848f07 0xac3c1805e96cb)) (q (w 0x17e33e8a668057 0x1d4c40c878385c2 0x2df6385871496d3 0x1ae44b884c90a19) (w 0x2064170867d16d2 0x145c4c74b698ea6 0x24fc4bc81cb170b 0x16342cc859312fe))) (q (q (w 0x2a0a5cbc57d1306 0x2e5c3364b9b8992 0x1ca45b489870cc2 0x9a443f89fd0eaa) (w 0x206402f4b6985c2 0x1674301405f8ea6 0x147c2b181150022 0x1bc0c583590fea)) (q (w 0x4e436d87eb0ef2 0x1ec37186e50266 0x30406481dd03c2 0x3fc2698361017a) (w 0x2a0c20e846515b6 0x94c02f83f701ce 0x13ac0bc831504b6 0x255c494885912ce)))) (q (q (q (w 0x1124170887f12b2 0x1e0456187550e52 0x17e4de87650eae 0x169403d87eb0c01) (w 0x19f435b829f046a 0x182432686be846b 0xfc411a8987162e 0x40c034806f0cd6)) (q (w 0x5d44bf81330272 0xd5c05e850f02c6 0x110c07e84c901fe 0x39c5418057171a) (w 0x118c49f835b07ee 0x1e0440c805f12e2 0x1d5c3a9875d1586 0x255c42c89670ea2))) (q (q (w 0xb84134885b10fe 0x2da44fe844905aa 0x2c74170826910fe 0x2d4444f405f85aa) (w 0xb84134887f00be 0x236408e887e80bf 0xae01588f300be 0x23fc36c80130ff5)) (q (w 0x1a1435885eb0bae 0x1fba02fc2d70d5a 0x47600980110012 0x27f43a9881914cd) (w 0x1c6211ac2690cfa 0xb6444482ef1726 0x62433086ad0562 0x240422c8235121a))))) (q (q (q (q (w 0x16142a143f19186 0x24140d6865f0662 0x23ec35885bd0bb2 0x1434177846305b2) (w 0x1f2440c86b90992 0x27f446187510ea6 0x2404134867d1212 0x2e3a1f8c3f11206)) (q (w 0xbbc5c988fb08b6 0x62433086ad05b2 0x240446183f1121a 0x116c5c443f180be) (w 0x22241778b9311f6 0x230c48682d90cc2 0xbcc37486ad1202 0x105a02fc05f07e2))) (q (q (w 0x443ec42ef87f6 0x1c660048b9887e3 0x1fee46688d70bbe 0x18612b80610425) (w 0x2d61fd80e10169 0x17e015805f10d1 0x2c7602881770201 0x2da626684d51421)) (q (w 0x1c740fa810b053d 0x2e2603d87030e82 0x15ca5c6c5e10d61 0x245c14b8f8b22) (w 0xac02f88dc9707 0x16141988ad880bf 0x2e5e28b85649727 0x16045cb4b998396)))) (q (q (q (w 0x1ddc1ac4b9d8396 0x17c4854b9f8dca 0x12243c8402b8056 0x92c30a405f8902) (w 0x15525d0c5710aee 0x105a5d1c5210b12 0x2e9622c80c7091a 0x1c3a5d3c9a90829)) (q (w 0x2eae2208ba98f4a 0x2eb61fb845915b6 0x2ebe3b389a91749 0x2ec60bc816b112d) (w 0x2b525d9c1ad0a75 0x14fa5dac7111352 0x2ed45574bb78fa2 0x15c2557c0c7091a))) (q (q (w 0x2ee61aa8bb58bee 0x2eee01d803901f9 0x2e4a5b7c00916dd 0x23fc08e4b9388b6) (w 0x2ef616c86ac823b 0x20025dfc2e515cd 0x174c35748018012 0xd042634bc18d06)) (q (w 0xbd617a86b8898f 0x2400980110f6d 0x2f162248a069787 0x2f0a5e3c5f70ae5) (w 0x177c45d4bc39162 0x1ab434186851786 0x2d4444182d90d62 0x229c170826910c6)))))) (q (q (q (q (q (w 0xae01588a5117a 0x6a428d840d0de9 0x19f426a82f496a3 0xc7c19086f485eb) (w 0xfe423484169793 0x58c0a580fa9797 0x96c0ba8314979b 0x58c1718312979f)) (q (w 0xc7c18d841897a3 0x1b7c3d8849c97a7 0x105c1d88418893b 0x13f23d8c76f0763) (w 0x19621e5c3cb079e 0x25da5eac3270652 0xb644424bd78bce 0xea420a4bd985ae))) (q (q (w 0xb6444443ab8756 0xec01c80fe97b7 0x2f7e24084f897bb 0x20b25e4c2691791) (w 0x3543f94be185ca 0xec424e4be3819e 0xc4a1d8cbcb082e 0x2e5224ec2b502e6)) (q (w 0x2e5643986830d0a 0x2f9602881750201 0x2f9e06780d51361 0x2fa617c82f70dfd) (w 0x22625f5c2df0d81 0x234a5f6c89d0bb2 0x2f5a5f7c8d70bb2 0x241f84bd78bc2)))) (q (q (q (w 0x25dc4a685df0026 0x24008801487e3 0x17945f8c9550026 0x17ac5f84bf38bb2) (w 0x5a40804bf58bc2 0xf9c287416980a2 0x4742ef890897ef 0xfc65f983f097f3)) (q (w 0x2fee34186850239 0x2e525fec5d90d51 0x1a1434188730012 0x20064a28800972b) (w 0x443fa4bff8d0a 0x25664ac80130012 0xa4a138c2710db5 0x1bc1e44c0185e2))) (q (q (w 0x7ac0c681e89807 0x301e2928328980b 0xa4a604c1750dc9 0x2b22605c2910e46) (w 0x1a145e14ac98096 0x303635885df0b9e 0x252c48e884d1421 0x20ac4628a10981f)) (q (w 0x2f4c5084c119196 0xc6c2094bbb9776 0x64c14f4c13863e 0x3543fb429f8dea) (w 0xa7237ac897019e 0x1e3424d41438286 0x1e362db86c88937 0x305644b82d511a1))))) (q (q (q (q (w 0x305e44e82d511ad 0xc5a60cc2d51141 0x284260dc25b02ea 0x284260ec8491232) (w 0x284260fc855124a 0x1ada610c85d125a 0xfe420945fd8bfa 0x172c1c987e09847)) (q (w 0x172e1348aba8727 0x2b62138c2710535 0x1f244d48339035e 0x94c17683108fc3) (w 0x309614781e895b3 0x309e411888b1421 0x30a63c5851b0db5 0x30ae06780d50ec5))) (q (q (w 0x30b630386890d7d 0x300613480e31801 0xa72617c2310f11 0x8c40f2413d827a) (w 0x33c3f44c31846e 0x4f41894c3381aa 0x52c27c413d85c6 0x14645d9413f827e)) (q (w 0x104c1d483e08297 0xb8e0bc848b09fe 0x1f9a61ac52113c9 0x2ab261bc89b019e) (w 0x251c60e4c3984aa 0x202c3ce8412983b 0x197424589d09877 0x30f622c8a4c93a3)))) (q (q (q (w 0x13e211ac2f30469 0x1344526844101de 0x276261fc48b07ee 0x1c2c3cf49d9889e) (w 0xb54067828c9883 0x31163308ad09887 0x30da503c44f140d 0x155a61bc89b01aa)) (q (w 0x1c0cb8ba316ea 0x15dc2b8861103aa 0x1d5a308c6630a42 0x2e2c14a4b758f02) (w 0xfdc1ab80e7188f 0x30ec34f4c4988b6 0x312e32e83f9090a 0x3136063816b1599))) (q (q (w 0x1684085871f0f21 0x2cc2d0c29b053a 0x118c2894c4f853a 0x2792629c3eb18a3) (w 0x18f42094c558a4a 0x315e19885850a72 0x3f262cc1bd1695 0x75262dc4190f36)) (q (w 0x15dc2b88c5d8496 0x171c5d94c5f8cc6 0x2d440d786e098c3 0x19041fd840d0f22) (w 0x312c20985c50b7e 0xcc42c28ad518ae 0x202c3e5879d100a 0x115c245865d0d3e))))))) (q (q (q (q (q (q (w 0x10360d281e287f7 0x280c21f8bb90d69 0x134435a4b518f4a 0x26cc406869c9773) (w 0x1582406cc610b8e 0x189428a8c578bee 0xdc419583db0aa6 0x318e2c1835706de)) (q (w 0x1bfa632c7130f7d 0xa42633c2e905ce 0x72c2b185f717d6 0x285650a86a498d3) (w 0x285e22c8a171505 0x155c635c6530869 0xfa459a4c6d8686 0x190421f4b3584c2))) (q (q (w 0x1f6c3ac87811576 0x31be0e585650fba 0x18f455d8b75087d 0x31be2c18c6f0c7e) (w 0x2be43998635125d 0x1b5a497c1ad1566 0x1b92638c26b04da 0x1b6c26cc78b09b2)) (q (w 0x31ce221844507fe 0x1ada0a5c5c10295 0x31408045c18c76 0x137c2864c758096) (w 0x67c0ea4c77893e 0x12ac1f3851298f3 0x31f6018834e98f7 0x159c63fc7290ea9)))) (q (q (q (w 0xe0a640c1cb1576 0x1be437f4c8387d6 0x48c093814500ce 0x51636789dc80cf) (w 0x19b42c6859906b9 0x27f45ba8a8286bb 0x9ec08982a88df3 0x2d7613c8b5c93bb)) (q (w 0xf22642c9dd0fea 0x92c36043c987ca 0x59c1894c878492 0xbac35c4c8985d2) (w 0x18bc33088f51672 0x10dc2a886ae9917 0x18cc59c8b66991b 0x323e25b8b8296cf))) (q (q (w 0x10dc34283491705 0x2ff2646cbc1191a 0x148c5c14c918dd2 0x239c35384b70ab2) (w 0x32364738c8c9927 0x2e0c34185d30d55 0x239c64684a5096e 0x6fc0dc89b10806)) (q (w 0x2bc418b4c8d850a 0x5e402b858315e3 0x3256230886711c6 0x15c558874f11dd) (w 0xbac51888f4992f 0x325c5778769061e 0x153c44388e302d6 0x117c21a8a2d0686))))) (q (q (q (q (w 0x23845b3454f834a 0x1524471865908ba 0x239c21a83430692 0x148462f454991d6) (w 0x19ac64a835b11de 0x280c645854908c2 0x5e418b87650f4a 0x9542a788eb0da2)) (q (w 0x23cc46e88670582 0x26c413b8403191a 0x6f40dc88a51182 0x152641881a5037e) (w 0x72c47785210aed 0x1c3c4de82950386 0x19ac452805701fe 0x5e422486350cd2))) (q (q (w 0x1184418835b11c6 0x153e46e886701ce 0x9d421a834b1361 0xa52645c65704ee) (w 0x1b440e586a1152a 0x16f407388f311de 0x155c2ac8c930b12 0x10d4635847f08e2)) (q (w 0x237431a862f0872 0xa341588867114a 0x32362a4854f1916 0x70c264878d0345) (w 0xa545b3844105be 0x1c3c4de87a513fa 0x100400980e701fe 0x18cc47386490c9e)))) (q (q (q (w 0x238458a478d8c6a 0xbac0e588f511de 0x1c3c4de8293052a 0x324e31a88e701fe) (w 0x5e4292878d01ce 0x11741a48c8b11ba 0x32341a188e300ae 0x23ac2a78867114a)) (q (w 0x148432c478d8a92 0x23d4477866111c2 0xa4c14a82eb0396 0x39c07f870f137a) (w 0x15c3c689b10806 0xd2c1a488e308ba 0x5e46458c8d0686 0x153c46e88a510ce))) (q (q (w 0x153e31a88e711d6 0x15543c6c59311e1 0xb745c185d50a46 0x10cc3738a2d093e) (w 0x23861a4845f11ce 0x18cc0e58357188d 0x28345d14c478c6a 0x115462388ef0b12)) (q (w 0x10041ad8b8301ce 0x238c47086530c92 0xa3447383430692 0x117c43388a51916) (w 0x238641885490a9e 0x156416e85d51705 0x31ac257849f0956 0xa344708aab0872)))))) (q (q (q (q (q (w 0x15242a7845f1916 0x17945c142dd91ce 0x1afa2a4c8e70ba6 0xba44da454f98ae) (w 0x73407d89fd017e 0x15844438179046e 0xb6446e8a8b0aca 0x1bc43ac870b0e52)) (q (w 0x10743d787ab0d5a 0x1124433835701ce 0x1a141a78433002e 0x237c4728399094a) (w 0x18d43198631105e 0x196c47986e711d6 0xb74476857f0656 0x2c2c559401791c6))) (q (q (w 0x22940d681cb04aa 0x1aac16b88dd1182 0x23c45288b830b9e 0x23cc31888e706ae) (w 0xb74476857f0cb6 0x15c45248e191c6 0x1eac385886706de 0x23843408b39087e)) (q (w 0x15fc00b845106ae 0x1b9c475863311de 0xb74476865b11e6 0x27ca00bc8e30656) (w 0x238659c88dd0d9e 0x23ac52886810dd2 0x23b432d88f30dce 0x23c24f9c86705ba)))) (q (q (q (w 0x1a0c3548a0d8b9e 0x23cc47389f31706 0x10a416e88ed0cb6 0x15c563853c93e7) (w 0x22940d6858504aa 0xb5c2de88dd1182 0x27cc34286ad0d52 0x23cc318842910ce)) (q (w 0xcac16e88ed0cb6 0x2bac47849f391c6 0x1aaa00bc01713e6 0x16cc2d5865904fa) (w 0xbac47a86610d82 0x23024f9c68305be 0x1aac15882d71386 0x18d457585cf11de))) (q (q (w 0x27cc563c8f10d06 0x229446e88eb02e6 0x129425d8b83110e 0x5c230833f0866) (w 0x196c47986e711ce 0x2d1200bc2dd11da 0x1e944fe8b6705be 0x3fc477870f137a)) (q (w 0x112431a80e7188e 0x23ac25d888702da 0x12dc5c186830dce 0x23cc4738aa5086e) (w 0x15c16e88ed0cb6 0x10d4433846111c6 0x238447a4017802e 0x23cc37388eb0cc2))))) (q (q (q (q (w 0x219c16e88ed0cb6 0x3fa00bc8a5002e 0x1cec56188e181ce 0x161402b89f383d6) (w 0x5cc43388e3154b 0x10e4475844908c2 0x2b8c07f4aab9556 0x161402b8b0b83d6)) (q (w 0x28365068b8298af 0x239c55586a914a2 0xb6444384010c9e 0xb5c4608255035a) (w 0x196c479801711ba 0x2aae16e88ed114a 0x322e471859911e1 0x114c2be8b0b00ae))) (q (q (w 0x12b420f88eb0cda 0x6b412a816b1556 0xb5c16c88c1110e 0x196c47988dd0c92) (w 0x219c00b80e7114a 0x1aaa555c2dd11da 0xbac47a86c10b56 0x2b1e0bc8ac705be)) (q (w 0x2e0c25b833f0871 0x19244738461158e 0x5c46e84010c9e 0x219c452865b11e6) (w 0x2b1e55582dd11da 0x1e942c68b1716cd 0x23bc07f870f11e2 0x238c1ad8c4700ae)))) (q (q (q (w 0x13ac0bc8453158e 0x229446e86531062 0x2b1e00b886701ce 0x23ac646c4ad0d59) (w 0x5c3278aab158e 0xb74476865b11e6 0x1aac2508548802f 0x12c435842dd8d5a)) (q (w 0x1a0c2a48b831557 0xb7647382dd0d0a 0x2b022a4c769061d 0x9541758c4d02d6) (w 0x2b4c4718867114a 0x230446e82b10312 0xb7416c888705ae 0x13245c388f4958f))) (q (q (w 0x27f454182df05d6 0x3ec38789bd0f4a 0x31c31a844f01ce 0xb6444388dd02d6) (w 0x23cc32f88ed05ba 0x19744798ac70cba 0x5c474865f11da 0x1e344764ac790ce)) (q (w 0x5c474865f0f1b 0x32563c087da970f 0xa1426083bf0ab5 0x2ff43558b5705b2) (w 0xbac47a81890cc2 0x325e2ec88e905be 0x23045d189c311dd 0x18d415882d7050a)))))))) (q (q (q (q (q (q (q (w 0x1764475886702f2 0x23745c388f1192e 0x23cc32f88ed158e 0x2b1e00b88e90cba) (w 0x1aac547864d0aa5 0x23c45638c998bb2 0x23cc32f88ed11ce 0x2e1c00b88e90cba)) (q (w 0x2b1e1ab8c6e802f 0x3ea00bc0171149 0x1a0432c4b8782da 0x12946474c6f8cc2) (w 0x2aa45054c8f91ce 0x23ac1f5838106f2 0x23c433683f308a6 0x1154471844f11d2))) (q (q (w 0x282e00b88310892 0x2d9c0af84c914fd 0x2b0c3c080fb0882 0xa54623875711c6) (w 0x198c47781cb01ce 0x2f431a86330cc2 0x282c33688a5002e 0x14940dc855694ff)) (q (w 0x196c47488ed085a 0x324a554c0170cba 0x1ac45d880e70bbe 0x9d414380d911ba) (w 0x238c02b88a5002e 0x108c22f842b08c2 0x23cc50588a5002e 0x23b2211ca7f1552)))) (q (q (q (w 0x23a432f82871932 0x23cc00b88e70846 0x19b2211ca7f1552 0x2ea407d4a0b88c6) (w 0x108c4784a7f8882 0x1a0c647442390ce 0x1ab2554c6ab0d62 0x323c0098b678d0a)) (q (w 0x239c55485df0b9e 0x23b432f88e9050e 0x23c421180170b26 0x23cc32d878c9753) (w 0x26c2211c4231752 0x108c00b80d301b6 0x164c1438c988847 0x197432f88f311da))) (q (q (w 0x5c473842311d2 0x108e3418b82802f 0xb7200bc01711e1 0x23c42c98555050a) (w 0x2e0a16ec8e7134e 0x1ac434286830962 0x322a3c6c8e70d56 0x5c28b853f0662)) (q (w 0x2ea63cf89b30afa 0x1e8c3788c4d1149 0xb6444380c7140e 0x219c623c331002e) (w 0x324e3cd80fa9917 0x31c64dc16b082e 0x221c433844f01ce 0x1914354847f096a))))) (q (q (q (q (w 0x322c47184630cda 0x23b41fb878d002e 0x5560aa84e89917 0x238a64ec58d11e1) (w 0x1cd42cc87c91726 0x23bc5d48ab311e2 0x6b412a80c7193a 0x2294460888710ce)) (q (w 0x237464582d705b2 0xb763c682dd11da 0x12b435482871221 0x1e3416e88e908be) (w 0x10c41e08b8285bb 0x239c32786850d06 0x12c42508a0c8f1b 0x2ea616e8a0d91ce))) (q (q (w 0x1a1434181f11705 0x2ea416e88e70d5a 0x2ea664e88ee83e3 0x22940d6825515f2) (w 0x16f446e80171182 0x7c416b88ed05ba 0x322e2ec88f083e3 0x219a0f8c2dd03e2)) (q (w 0x1cb4221836f01e2 0x14e43e387cf0f4a 0x5c28b83311476 0x28ee226835707ee) (w 0x230464ec255125d 0x328616b88a5193f 0x3284645cc8b11d9 0xb742de8a0d0d5a)))) (q (q (q (w 0x23d446e82eb0c8a 0x28360f8866d0cc2 0x16f4645857f1475 0x283423188e305ba) (w 0x92c3088614941b 0x174c29085710aee 0xd6c20482dd0bb2 0x198c336883108c6)) (q (w 0x92e0f88a0d11de 0x15dc62f81970519 0x12d4356864d0ca2 0x316c05e80c7110e) (w 0xfdc00b88a500ae 0xd6c47188670892 0x20c4331866d08c6 0x1e863d087568c2b))) (q (q (w 0x23b462383310c29 0x219c46e80e70496 0x198c336846311c6 0x92e0f88a0d11de) (w 0x1e3432487370d59 0x23a422f84ad0cda 0x7c616e81f10496 0x10fc125c9a90f4d)) (q (w 0x108a16ec3f7082e 0x1ac435584a9097a 0x17dc35f442391ce 0xdbc0ed85648c2b) (w 0x1f2438587290a7e 0x2e0a39bc7a70f56 0x173c2ef8c8f16ce 0x105a3c6c8e71552)))))) (q (q (q (q (q (w 0x2d944604a0d9352 0x1e6e3cd8ada9477 0x219c07380c7174a 0x1ce2554c01707ee) (w 0x1afa39cc66308c2 0x284c18a4b658992 0x15fc28b87369427 0x325c06389aa8e6f)) (q (w 0x112423f8c8f11d2 0x148c195866d17fa 0x156c12a86470c9a 0xa1446088870aaa) (w 0x326415882d705b2 0x23c447385930bb2 0x7c4475886702f2 0x190460549ab91ba))) (q (q (w 0x31c5d2816916cf 0x23bc2938c8f11d2 0x1c4c5778c751566 0x1d9c3b489bd1352) (w 0x237c472830f0eca 0x7c44758179002e 0x2c242b1416991ba 0x23bc0e585811566)) (q (w 0x23d436085f70c12 0x6b40b482df05d6 0xb64460888704aa 0x193435486ab05ae) (w 0x219c47888dd0a2a 0x221c55488e882d3 0x1aac30382d9191e 0x23d437486c10d52)))) (q (q (q (w 0x7c447582df05d6 0x23a2554c8f111ba 0xfd420f830f175e 0x2304443865904aa) (w 0x1aac16b82d904fa 0x219c0bc80170d52 0x107e46e81f111d6 0x5143b28a0314cd)) (q (w 0x107c33786e90d9e 0x7c447581691552 0x26ac476886711ba 0x26820b4c66d0892) (w 0x280c47586b30d9e 0xbac0a28765137a 0xd54222441f91d6 0x321c07387a50aea))) (q (q (w 0x132418782ff0eca 0x1b0435f82df02ba 0x23bc20f88f50c12 0x1a1412a81ad15f2) (w 0x177c2f08b831182 0x239c0b485bd0b9e 0x219c0bc88f1002e 0x23b446e81f111d6)) (q (w 0x5a633684491356 0x17845c184a916e5 0x1aac35685cf0bbe 0xac447888dd11ce) (w 0x1adc409855e883f 0x189431685f7049e 0x1b3c17585df15e6 0x1a1434186e91706))))) (q (q (q (q (w 0x5a4158841f0cde 0x23740f888eb11ce 0x221a0b4c86711e2 0x1e3421188e9155e) (w 0x219c47881f111d6 0x6b457781e48847 0x514460876904aa 0x7c447582b105ae)) (q (w 0x178464f478d91ba 0xbac3c684230b7a 0x238c2be886711ba 0x163447781cb0b32) (w 0xb7c64e478d91e2 0x18642f086c11182 0x6b44f949a18b7a 0x108c16b88c104aa))) (q (q (w 0x1e3447a86e91342 0x238c477845d00ae 0x5a42be85990b1a 0x23ac433817911e2) (w 0x26ac47688dd03e2 0xc4c4df829682d3 0x1b3c17581cb01ce 0x198c20f88f511de)) (q (w 0x5e40b486450cc2 0x23740f888eb10ce 0x18e45334169914a 0x1e9450181f18882) (w 0x114c36781450eca 0x18941208616883f 0x154c1dc84238c5a 0x954187478d8b26)))) (q (q (q (w 0x27f432084409343 0x27ce07389ab88a6 0x2842554c4a50865 0x7c2579c6790cf6) (w 0x1d5c3a987811032 0x2ebe5018b2a83e3 0x10e2623cc950889 0x23a422f80d9095e)) (q (w 0xa32643c32b0662 0xb041884c8b834a 0x297417589d2991f 0x151e2c98546992f) (w 0x111264fc5991415 0x1a6c4794ca193b6 0x158450881690b3e 0x134c27683dd07be))) (q (q (w 0xdc431c863d09e2 0x1c2c58d8443088a 0x1c543d28997139a 0x5e407f870f0e22) (w 0x5c41788df11ca 0x15c2c1835708a2 0x13c66508b2c89db 0x1ef258dc7c10f9d)) (q (w 0x31041b94a0d941a 0x32860b689e29883 0x328e1898abf01fd 0x1a7a58cca031631) (w 0x2a140804807900e 0x32962308a62950b 0x3fa653c4ed11dd 0x13242a74ca988aa))))))) (q (q (q (q (q (w 0x32ae394879e8a9f 0x32b626984cb1421 0x32be12d817b062d 0x30ea658c6750d3d) (w 0xa52659c6a50656 0x28e437f8cb598e2 0x7a40d781a904b6 0xb9c3ac873d03ce)) (q (w 0x1f744c74cb785d2 0x237c4728cb7131f 0x219c02b81cb105e 0x72c4c74cb98a2e) (w 0x238c2c988ed0a2e 0x263e2be88f10b32 0x38c0d782531369 0x79c0f4826b04da))) (q (q (w 0x1cf45e78291052e 0x32e44c7876d0eb2 0x164c47188ed00ae 0x23940e588f10b32) (w 0x15f4433882f11be 0x36455c8a2c931f 0x3fa65dc2d51573 0x3096378873d184a)) (q (w 0x1b5a4c7c98f1751 0x3f45d4c0c10192 0x30140ba828f0dfe 0x1bc439e8c2503d2) (w 0xa5a65ec2e905ce 0x28b265fc1e913f6 0xac448d4cc181b2 0x1cf418880fd03d6)))) (q (q (q (w 0x1adc40e876d0de2 0x182432a88f50ce2 0x198c2bc85770bee 0x32fc0e181cb11de) (w 0x20c41ad80e708aa 0xd844c7816911e6 0x330e478886700ae 0x23bc1b783550555)) (q (w 0xb7c02b8cb90662 0x263c433866d0892 0x32e617588f50cc2 0x2c8a308c35b0c21) (w 0x23bc662c0e706ae 0x1ebc65c88ed0c22 0x23944748cbd0f0a 0xd84418882f11be))) (q (q (w 0x23c4336844900ae 0x23d4330898f10ce 0x329a308ccc305d6 0xd6c47580e70556) (w 0x1984336861108be 0xb7c17382eb11ea 0x219c41888f11986 0xa5a308c361131e)) (q (w 0xbac653c6b713e2 0x23d40e185f70ce2 0x39c4ca85770ae2 0x5a4479883106b6) (w 0x32e6290866310ce 0x161447888ef11da 0xd844c786110b06 0x16fc0d4899e8c23))))) (q (q (w 0x1ae421284f8997b 0x330e3208442884b 0x23bc0e58357052a 0x1c3c15589bd0f4a) (w 0xc1c47a80ff0cc2 0x23c402b82df05d6 0x331e433845501ce 0x117c3c08cc511d1)) (q (w 0x13b414b88eb0eae 0x219c22a80e70396 0x332612481d489db 0xaac58b85790a52) (w 0x13b447782ab8c12 0x665c6610cda 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(8,1053962173398220947),(9,1053962173398220963),(10,131952268165252),(11,12483207226),(17,130868728892618215167950853),(21,8117522257818525106300),(27,89070240825351),(33,1294487),(44,193140408490553001469529890820),(45,9664798852),(46,13422895236),(47,123314344747336099095494722),(48,742796666782169733297973993489),(51,212522434585259103273066868442397856799337966311882756),(61,14942214005766452543494),(75,8701393902398855273724337151156232),(90,124824727046897269609758739),(111,13422731336),(118,1008921229187940496),(142,128657491853376),(150,121506639339669),(158,6491148538203333280464840870477855),(159,106390194929469984315006999),(161,777463219196383572383053897751),(162,96718751479049958346686489),(165,107598678072269438676475945),(166,130869688240410236721250326),(170,139652943790241),(180,16980066362),(191,8301962670360853979270),(194,15033704604),(196,139105066270805),(202,128451984121095870547787811),(232,10847144907794660253730),(234,11678310562),(235,15436464295),(248,770037394747644094689879506966),(260,3800322045598559969312),(282,576530577801830425),(293,2810197),(312,540420573343902236399103891997682659540996),(335,68627764261104260023119053949541572634),(336,170427658059801),(338,855787295844155546),(341,9408947495606926762182),(366,35062317171089653396717588),(369,263428731742817367913901365705749763154853930673053712),(375,102762974726248130400124947),(378,14093889002891899265055),(396,89070240825411),(401,887298196832829572),(402,109412279795844),(403,950348591616016516),(404,1022406185653944452),(413,11953868503918762827780),(414,11953940561512800755716),(422,954875284611965060),(423,1026932878649892996),(424,1026937276696404100),(425,1026937276964839556),(428,179227241021511),(429,13423403142),(430,1108018013981433990),(431,15436669062),(433,7140254970161464508744844708487237),(457,269902968788186869195566759980),(459,923326993851793540),(463,986377388634980484),(464,1058434982672908420),(466,128657491853447),(469,12544182333624384331796),(472,31058292597392628380069232249604641961585353654292),(484,72846488485888830138253452),(485,12987084341976047935520),(496,1513254010118275088),(497,1513262256791060496),(504,1139541013557887076),(505,16577519750),(509,1427417854162196049566013710300546121934905350),(515,119860996235410),(518,10921215611965601529864),(522,12544200349672429617172),(526,1540284404378157081),(527,314466089897892898503926161430),(528,8560320693827207323812),(529,76775681939150651088748752),(530,2596462902913208890840510437507104),(589,2150173130585465956269840052797468),(590,96718788372538105765781533),(609,1135030266232471708),(611,8892393618949312979145),(620,8032096675049256238734190363934726),(622,12913288357932669026334),(627,123160269373598),(628,139652943790238),(630,4401743428819560015938343378731049),(632,316951038063939520026043203606),(662,1053968771944571042),(675,1085493417432350883),(676,15495557789980689825824),(678,227053312294937),(679,7261734063094273548142895705088070),(687,96718788372538105765691417),(698,1071984270166769830),(709,1040457422299799716),(720,234973840395912376422046390803157348393671558875545618),(724,126941712560545388294848554),(736,14093889002892771704883),(741,1396172513494917161),(766,115457138711704185896157231),(768,1648378493627318318),(769,1648386740300103726),(776,56219773307361637087707177),(777,1080995317913796782),(778,1148555360443547759),(779,1144045712696983726),(801,15643388477438490722354),(866,140203706269886),(867,596757224787533725053115506864),(873,14351864145614343290884),(874,14352044320389790793794),(875,14499438098204019703812),(876,9335043406477370171525),(877,14647012050793696116740),(878,1080992568060772484),(879,14794766178158820032578),(880,15089733908562725355524),(881,15089787958356128956422),(882,14610172612439680614406),(883,1139534415078768788),(884,16980598910),(885,3481897),(886,176475777417241),(887,14351918195407746891782),(888,3547417),(889,2398346977998698446873),(890,1008895386972848156),(892,423385098378166297),(893,3350797),(894,15385134060406556999730),(895,14462598659850004201478),(896,15532708012996233412658),(897,14794640053176776130566),(898,15938536382617843548210),(899,71333523232275341860118673),(900,15790962430028167135282),(901,3481929),(905,3449113),(907,3121433),(908,8634058124478226202668),(911,3350811),(912,2629929),(913,193138594917351632440735694852),(915,3547421),(916,3481959),(917,10662569380665836568582),(918,3514697),(920,3252519),(923,6957153727275203657374178447228969),(924,15503892681),(926,3547433),(927,3219755),(929,3350827),(930,3416365),(931,2535558722512516134796365530431500),(932,3547437),(933,11252865191024542220294),(935,15504023768),(937,3449143),(940,3547447),(941,3383611),(942,3416379),(945,89070240825423),(950,3547457),(951,14499618272979467206722),(953,3252549),(955,3252551),(959,3449161),(960,3514711),(961,14093889002891899314235),(963,72845492298656254203773062),(964,33551602663466231138893870),(965,14610298737421724516418),(966,628946386445522132619451187405),(967,900808995714924616),(968,15053020595190753755202),(973,103064505173339140929011732),(974,3449173),(976,2793783),(978,3383639),(980,2892119),(982,774708206148550700),(984,534980375342558108005023515616144156803092),(987,89070240825384),(992,3514721),(993,1144003375592931454),(996,3416421),(997,3449189),(998,3121509),(1001,13208364209916567371817),(1003,3449191),(1004,1026909785281298532),(1007,729668911339962396),(1008,1032473428561955796012945801221),(1011,1035916984536039526),(1012,954852191243370580),(1015,89070240825408),(1016,302088503152126530166981017620),(1017,89070240825368),(1018,1134996176338190460),(1019,1008895386771816544),(1020,74655818233476340737450016),(1021,9335119983066211516460),(1022,4888647563952731988806689639923812),(1023,544758000333823975430472908932),(1024,1053962173800874068),(1025,542275168120246298004132249732),(1027,21270183535851542438757256940415844384),(1028,66801232054392092378579076),(1030,21270183535851542697043202466396872745),(1033,3137857),(1034,990909029164671124),(1040,15503917257),(1042,15237587135463569604670),(1046,96718788228421268221042729),(1051,9224218816400468500634),(1052,7859155233203050152083),(1053,1067470223769706644),(1057,986391134744920196),(1059,9224480051571094864050),(1078,8191345281055680061594),(1094,547233880264946906173145325715),(1109,539804124335263322627856769171),(1123,4422075386554477138967402988806307),(1136,1261056276323049480),(1148,554626153516774707917492453380),(1160,1130524467246309524),(1161,113902574126964846480215556100),(1163,703187724824920070567139426324),(1165,103366038691861),(1167,89464348029139844178714632),(1169,19647258443763689013379097),(1171,19647258443763689013354521),(1173,2398342466702019895321),(1175,32644797613771822331174953),(1196,1135035763589218428),(1220,8449599696438547857609),(1221,12618969113984770752534),(1222,12618969115634038218783),(1223,8597020478252448694313),(1224,170430946590758),(1225,13208395738412560998441),(1226,9408924972660920459462),(1227,3383655),(1228,227053312294934),(1229,114852675792886373586272315),(1230,1139548160517742805),(1231,2150158270771006118228631549427716),(1232,96716463925156081484242976),(1233,12819316881),(1234,9224480046622621474994),(1235,9335115476718409490638),(1236,3416405),(1237,103374594995277339421777942),(1238,21270183535851542254262790756862754836),(1239,102762974726248130400378900),(1240,837758600931737658),(1241,3481957),(1242,1582191371073917402547305542893572),(1243,846844688031185754536389525529),(1244,1053968771944571045),(1245,125355869642899),(1246,3383607),(1247,2629943),(1248,15638257688),(1249,255035295425023582961746124832),(1250,2941285),(1251,35062907538965853551042601),(1252,8892344075504718184593),(1253,3449175),(1254,3416445),(1255,3121473),(1256,2596457951153051708772169042853913),(1257,14056995480657270898720),(1258,881448370804924730888380129353),(1259,584378427639960483573290868876),(1260,12544308438262509412372),(1261,3137879),(1262,9224227824150619857043),(1263,1085493419445690532),(1264,96718677692073663508480025),(1265,871548477895258300936769241117),(1266,1085495068914892973),(1267,102765963206874462404886548),(1268,959370086669648029),(1269,940873120095352198416231268381),(1270,2596457951153752743608609910784050),(1271,12581075792630986735624),(1272,3137847),(1273,12618969115634440847385),(1274,72846340952459289380028561),(1275,1139548160047677613),(1276,106390195064580722184093728),(1277,2548009),(1278,170428463464473),(1279,959364587500781715),(1280,9335160511064274591922),(1281,3383679),(1282,871548476862227118711416299549),(1283,12544308434413077864468),(1284,38690238436163495743938608),(1285,135255501316297),(1286,106691983639995675218427924),(1287,1396172512689463321),(1288,2150158270771006118235229424582662),(1289,13023977812529535909920),(1290,2596457949340068839245044148207648),(1291,38689205319407381455831065),(1292,135256105328856),(1293,1004422574141300882),(1294,574473094970082794893887996036),(1295,4722659249834732814361),(1296,2547993),(1297,990912329042010260),(1298,1139548158973935773),(1299,1139527816331092125),(1300,15347983837391013412896),(1301,26598655652984557060407316),(1302,8302007727800892760212),(1303,1139548160852983981),(1304,17114661080),(1305,7379472288206509449257),(1306,1044953874698936456),(1307,927846538478362758),(1308,193138595101796555179694358532),(1309,9335043396581630361644),(1310,631423777755086811763161129138),(1311,8560320698775009566884),(1312,102763233088753752615854100),(1313,170432825614358),(1314,114852675792886372512718908),(1315,114852675792886372512530491),(1316,13171443699621292458022),(1317,114852675801898520173576237),(1318,102763306790159455309414420),(1319,140204713017564),(1320,139104999809221),(1321,1139538264443338925),(1322,846774598091694228),(1323,139099832082580),(1324,1062977070912282820),(1325,5071112489035516588560464538108038),(1326,114852675801898521180602428),(1327,255045572327589054522597621764),(1328,1022438076189417620),(1329,135256105222345),(1330,1139548159443689629),(1331,14093889002893577297982),(1332,138001259675772),(1333,75564800543957036674867354),(1334,127008090259540),(1335,139104126533696),(1336,9408767324131020636294),(1337,9298167914030587977789),(1338,9297996750854388424749),(1339,9224227823600260194458),(1340,812119194395164532798566768648),(1341,1062977070777532579),(1342,8707908163813708046537),(1343,28413003757213521795006484),(1344,14020102025497213894707),(1345,188022797279257),(1346,2596388617443576016437586547605512),(1347,14093889002891697963059),(1348,94905362591999278646181930),(1349,99135754527523827993837585),(1350,1540282755513491478),(1351,9335137998563427524796),(1352,114852675801898521180471356),(1353,1085496718383685828),(1354,3121463),(1355,990912329042010308),(1356,11806492737749767389232),(1357,9408965512754617917659),(1358,9076883580983483097286),(1359,9335137999664885596368),(1360,8892393622248250728656),(1361,9408979020804519690448),(1362,250090486997119167457579499545),(1363,7600855791170697281670),(1364,9335038908376978964628),(1365,1139540463197987004),(1366,2535603292888878138209551136456729),(1367,30528955996465789566951449),(1368,10920936402532599889928),(1369,10920936417926232481828),(1370,63145550654552837226653139162414678052),(1371,20804157447),(1372,8302007727799416422557),(1373,1396172513494843433),(1374,63145550647122476612680803369643114532),(1375,2629913),(1376,10367362937489434476576),(1377,3514649),(1378,71334187369106840803901597),(1379,3800452665932551536681),(1380,89464347790447414392070149),(1381,7969952814327913545876),(1382,84627943648301887787311124),(1383,135255299915977),(1384,135255299989705),(1385,138004079059145),(1386,102762421346446116274118676),(1387,102762974766780527046893588),(1388,96718788507646094452580393),(1389,84628386424216046014742548),(1390,16576921702),(1391,2924841),(1392,89767022237457257977118756),(1393,2433305),(1394,96718788228421268288020505),(1395,96718788228421268220911641),(1396,31435871632025957303656456),(1397,16175128792),(1398,1031427680707649684),(1399,3449129),(1400,2596405940442843567584320935952392),(1401,2576170576490284032236265043787782),(1402,8117414157133615825029),(1403,12433456811741953523718),(1404,35062833729470457507553316),(1405,15532622436353620385828),(1406,2596366326361586435410575623372808),(1407,1004422576154566802),(1408,20771155045767958898774253527713890312),(1409,102815948374164),(1410,940873120095352198417036574749),(1411,940873120095325166371428851741),(1412,2941225),(1413,2109588490735310581555671108599816),(1414,11474271148208413655048),(1415,131403183644834),(1416,6287861437478485036451390524882948),(1417,257519941175116337092313530436),(1418,9408965504506401276067),(1419,9408924972660920434886),(1420,15237582630762752753726),(1421,2924897),(1422,84628386437713650757304337),(1423,9298217482222181187788),(1424,1080989263283986477),(1425,1540279456777158678),(1426,63145226135999178799854289615189475388),(1427,132506722099376),(1428,8560262142083443769413),(1429,14094388903002306986046),(1430,14093889002893778599998),(1431,9408924974308643963053),(1432,11474951231339800313894),(1433,9408924972109620912304),(1434,1085498365838729361),(1435,56825896815999337094086801),(1436,1144037463137443898),(1437,8154447273364238590130),(1438,8560226109437798056007),(1439,9298226489421435977940),(1440,114856697196610189892943964),(1441,123709555335328),(1442,9408965512754416640190),(1443,484618585038254266976980523600410250084373),(1444,2576128491666956894692379767996422),(1445,8892375604548789969060),(1446,1085498366912733360),(1447,9408965512754819326142),(1448,562187348620351752458955774320797610082386),(1449,1071986469458567338),(1450,8154384221869138354346),(1451,1148553159742546110),(1452,8080475629690918437011),(1453,8670825501939333480618),(1454,9224227824150619988131),(1455,8892258482369632387206),(1456,8449410519962276364451),(1457,71335294173751263376998563),(1458,1148555360443678815),(1459,6287752498755027936497998284062724),(1460,21103644608692609047026881621257224198),(1461,63145226135999178799854289615189409812),(1462,13208364209916567396390),(1463,8634058124478226071580),(1464,3578961117264740745241),(1465,837764099160416317),(1466,2810167),(1467,70126147164364328548991108),(1468,8523427202930136350852),(1469,1261056276323049492),(1470,2695449),(1471,170428262113321),(1472,135254427377704),(1473,8634058124478226317370),(1474,13208337187768912912422),(1475,84628386437707053687554068),(1476,15768827496442123310264593983873584913044992463107832351424518),(1477,1400667868127346710),(1478,1139543211641372845),(1479,9076870067985174831270),(1480,38386641665447572564770824),(1481,7221379648655221950059385349939220),(1482,139105066909720),(1483,13208337187768912887846),(1484,13208337187768912887849),(1485,188031454322713),(1486,1612345298226036777),(1487,252563344724350988826827685894),(1488,628947897750370604595241828550),(1489,129757876101284),(1490,102762974748764479068282905),(1491,15384998937023700566036),(1492,118780098020886115820675078),(1493,1265563178243866646),(1494,29319919496382319014625300),(1495,15238087035572299186238),(1496,1008892082800304153),(1497,881448370804924729788666847273),(1498,9076843046387410583663),(1499,130568268631434944645201956),(1500,14093889002893577404513),(1501,254443782598804386995916655380211666936254822057410576),(1502,139104999932061),(1503,96718788507646094385324057),(1504,1139539913710731452),(1505,128657491853352),(1506,12544763315019013718036),(1507,9076843046387410321519),(1508,1860053724098486331),(1509,102762974739760578751537172),(1510,84628312650750550461325332),(1511,96718788228421267012919313),(1512,96718788228420168709300249),(1513,12544308436063486500884),(1514,75566940325728392431321220),(1515,139104127131748),(1516,139100904849436),(1517,139100905013276),(1518,1261056276323049479),(1519,871548476862227120360885231648),(1520,96718788507646094385455145),(1521,89070979162136),(1522,84628054292737532555853841),(1523,837758601670074426),(1524,14462819353826145992710),(1525,1148555360443678783),(1526,1139541008322428956),(1527,1139541009396170796),(1528,131957100593356),(1529,1139541013557977306),(1530,1139541013557887149),(1531,8892344075504718553248),(1532,1139541013557887040),(1533,139105066909760),(1534,1139548160853319900),(1535,9335183033460592312404),(1536,170428261982233),(1537,71334740861516989100040349),(1538,10920940892388331905032),(1539,1031449119036588164),(1540,980472087565787576298069237766),(1541,6287740115727709995855576563843076),(1542,9335183037309419749416),(1543,564532698138107373520033136656),(1544,425883413369146834369548369936),(1545,12544308438262711230531),(1546,1008910226822627356),(1547,131954079268892),(1548,1144018220811796508),(1549,96718788228420167501291537),(1550,554629177676250378731163729936),(1551,594243258711967575447892639760),(1552,5152044032257279188555372718964752),(1553,102762974726249779869425732),(1554,8782540876508037190136792321564680),(1555,3164318368661698062457567396986896),(1556,17614319712659435622169271163013873668),(1557,89070979162191),(1558,1148553161084854494),(1559,33551602663466231138893873),(1560,10920972448372451778596),(1561,954852191981707348),(1562,1085495069049135277),(1563,1035916984737120284),(1564,20771662175345689708212642909652328473),(1565,115154464377298079441371204),(1566,102763306790157805840179220),(1567,58492969240458664305374753685137694745),(1568,103064763441275221303656456),(1569,801735852434890899),(1570,140203102314697),(1571,1616843949178667030),(1572,3800412125288024293401),(1573,316950433490335737471323111484),(1574,84627943648315082530856985),(1575,234973840395912376422046390803157348393671558875545623),(1576,1013430876397707424),(1577,1085491220020011168),(1578,1085495068914458787),(1579,2048741269480400219812491260272662),(1580,1085495068914647213),(1581,2352977417163207235203741757112328),(1582,16040386722),(1583,1044962122311188642),(1584,881451091183166767883662762025),(1585,487338852667256153535083375946199657160712),(1586,2892057),(1587,14462598670297579257862),(1588,59489240989777104305813159375188410409),(1589,1022435876964696212),(1590,70126147119328882098208916),(1591,1148557008368713906),(1592,1769950940862922756),(1593,31240779557235926670395968193247856532248187682820),(1594,84628054184646193965113349),(1595,9408852907919050186912),(1596,12013912231),(1597,8892344072205713907872),(1598,1026932878649893013),(1599,2941239),(1600,33249297426078882578448425),(1601,72846340934460285912645768),(1602,5111786247570776886707006087397500),(1603,68008940249238982764306490),(1604,11806492721257092972575),(1605,103366039601189),(1606,1139548159779446972),(1607,96718788498638895332065325),(1608,1139543212245614718),(1609,12581075792630986752020),(1610,2941271),(1611,316951038064038610212626071584),(1612,9335137996365947846844),(1613,19275672138467955724236722782133731348),(1614,32644797613773472538140713),(1615,135256105296073),(1616,871548477895258300936769216537),(1617,2596366326361660276430065990025224),(1618,135256105197769),(1619,38690312250162487656497174),(1620,10330505461644010897416),(1621,2941269),(1622,2150175607069564678944539306754054),(1623,96718788372538105631416337),(1624,114852675792886372512784444),(1625,32734835854152893439095506549613412412),(1626,118788399055721483940708356),(1627,4828252909729604658704664050282049678558167046),(1628,4888635188482196580971623213441082),(1629,8302007727798409789597),(1630,1393944954803470532306562123364968728857985028),(1631,31434358922440823179231240),(1632,1013428677710069917),(1633,1540279455770370070),(1634,12618036865563168940057),(1635,4706009308520488678428254857994281),(1636,12819161250),(1637,347128061958739561843802005195799623221289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b0c52e830d01fd 0x1d443ab85bd139a 0x70c2b682970c4e 0x321c29f456d849e) (w 0x5ac0ec8b39110e 0x1e0407f82971316 0x206c37887590f92 0x17dc35b881d102e)) (q (w 0x5c28a856d0af2 0x19c422a80e700ae 0x5a44798ccb11ea 0x23bc65c88ed0b0a) (w 0xd6c663866d09da 0x184447882531062 0x15b6433898f06c2 0x15dc2fb81c3194d))) (q (q (w 0x13b4477856d0ae2 0x19c443380e70cda 0xd6c6638ccb11ea 0x94c47883611062) (w 0x5a4479898f0c22 0x3fc378881c89db 0x23b22b6c17914ce 0x1d544f28729172e)) (q (w 0x72c2c18357052e 0x13b4323866311de 0x23041ad80e7198e 0xd84308825511e2) (w 0x13b64c788671062 0x206c3ac87811355 0x23ac59c8a67103a 0x19c4359886701ce)))) (q (q (q (w 0x1b1a308c16911e6 0x284629851108de 0xe04014805b013e 0xfae23183eb06f2) (w 0x238c4c7861111e2 0x31c437f451189da 0x15e430488f08d8f 0xa5c0e181cb11de)) (q (w 0x198443380e7131e 0x282a2bcc51111ea 0x134c57b49ab8cc2 0x23a41fb8a8305c6) (w 0x157c12988f1194a 0x2f3c4d588eb08a6 0x26a43c087c10eca 0x15e43a88757137a))) (q (q (w 0x239428888f50cc2 0x5a44798017105e 0x13b4471898f10ce 0x116424584f88a23) (w 0x157c3b687ae8af3 0x2ce6230866c95ef 0xfcc27688e3131e 0x2c8a5e7c8310a22)) (q (w 0x2ccc073824f15ee 0x19b422c835f06ee 0x263c43389ab11d6 0xfcc1aa84ed11c6) (w 0x2f3c47488310a22 0x27bc61e4af791e2 0x9ac6388ba90096 0x18424f7c4590c82))))) (q (q (q (q (w 0xfcc57b88f51416 0x238c4c788310a22 0xeb434d451189da 0x26a417183e10c72) (w 0x1f0427f8751139a 0x5e422c848b0eae 0x2382171c6e30f2e 0x1d5c56182e300a2)) (q (w 0x23cc00b882f11ca 0x5e417482e702d2 0x23d44d588eb08b2 0x13b4471851105d6) (w 0xa32171c867131e 0xac40e5840d881a 0x276460d88ef017a 0x1bac3b486510c12))) (q (q (w 0x1c4c36186c51352 0x3fc26487110e2a 0xb7c00b80e7142e 0x122c22c81790cc2) (w 0xbac47a89ab11d6 0x263c27688e30a22 0x14412d816911e6 0x2762308c8f110ce)) (q (w 0xd645d48b230496 0x39c14a81cb038a 0xb8c2458459002e 0x23ac0bc86ff13de) (w 0x238c17588f51356 0x23cc433898f09da 0x1b8c3bc88df02d2 0x144417482e70c22)))) (q (q (q (w 0x26c2125c82f11ca 0x23a2171c27504ee 0x23d4330824b1672 0x13b4471851105d6) (w 0x32dc14b424b931e 0xd5c2b287dd0eb2 0x23bc0e5851701ce 0x164c2c6805711da)) (q (w 0x329433688e30afa 0x20bc46f88e508be 0x23c436888eb10ce 0x92c36688f50cc2) (w 0x3312276c16911e6 0xcc422d83570e6e 0x163447188ed11de 0x5c33685990b26))) (q (q (w 0x23d433088f110ce 0x5a4479824b0d9a 0xaaa00bc4ed11d2 0x1592288c6610b1a) (w 0x31243d5863f0e52 0x72c2c18357198a 0x238c1ad851111de 0x23a400b844908c6)) (q (w 0x23d447588f109da 0x20c412586cd0da2 0x5e433816911e6 0x1ca414a863f0ac9) (w 0x5a63d787ab0eb2 0x18f414a8c7f0ac9 0xd5c0b484430c82 0x10620b4c0e708aa)))))) (q (q (q (q (q (w 0x1e8414a424b8666 0x76e0ed80fc89db 0x26d2308cc6501fd 0x13723bcc1c7038a) (w 0x5c46e47a18f66 0x134c5d580fe802f 0x204c0a2416582ca 0x20c65408294905f)) (q (w 0x122c3688a451879 0x2a6246fc9cd1352 0xd9402c48e18d9a 0x5e4368831680b3) (w 0x19cc2e1869c86cb 0xd341cd878c91c7 0x5e00b88a491db 0x26f44d489af0525))) (q (q (w 0x263e31d89fc91e3 0x26be35f815d0d81 0x26524d8c6090cca 0x26c43c349958b0e) (w 0xf0c1a647879666 0x4c41e38072936b 0x174410249ef8266 0x1aba505c229043e)) (q (w 0x30d2522c4bd0bbe 0x161c52c4a998b0e 0x1d3636b874c95ef 0x30a259cc4871961) (w 0x18f429c4bab8a32 0x16fc34e4bcf8832 0xb544f44c298ce6 0x3126520869a986b)))) (q (q (q (w 0x38413681db0529 0x2d8e2e88b6283b7 0x314e55d89fd10f5 0x92612282490345) (w 0x2dba553c14f154d 0x18ec35148939126 0x29de1398a7696df 0x260a403c493100d)) (q (w 0xa41a94c658da2 0x2aec54a869e990f 0x1b0a54ac269056e 0xa72658c4df0d16) (w 0x1c74508810b0cfe 0x1b3c533467f8e06 0xf5464383789973 0x21da1cac39507a6))) (q (q (w 0x257a643c8750896 0x321e643844f08a6 0x1afa30bc5ab0c2d 0x2762663c3d907ae) (w 0x283427c4ccb9352 0x333630686c0941b 0xc8a667c2450405 0x3346219843101a6)) (q (w 0x334e2df85c50f21 0x26b266ac3c106a5 0xb0452549ad8cba 0x336623f86ac99af) (w 0x1a1c13982cd0551 0x1f64067889899b7 0x31c24b89ac99bb 0x338658786c899bf))))) (q (q (q (q (w 0x5a671c3a30981 0x5cc4304ce58cee 0x5cc2468a0c99cf 0xbb42ff86b6941b) (w 0x1a9431786a085db 0x1a862d986588bff 0x10d421983bf069d 0x14e43e685fe8d4b)) (q (w 0x10d4219832b08fe 0x3396672869c99d3 0x2c964d489cd1649 0x1afc675c15d09cd) (w 0x2752677c6c119db 0x311c2b049d58cbe 0x2d92623c35701ce 0x1e043e74b658bee))) (q (q (w 0x141428180aa99e3 0x14161cd8ce28a07 0x1c2622187810e11 0x338e15882cb19c9) (w 0x339644c80d519b9 0x185e31686170c55 0x1ad633886cb0d69 0x134465c8639087d)) (q (w 0x33d632f853e99e7 0x33c429f4cf78662 0x15fc198865f198a 0x15fc5c24cf18a2e) (w 0x1ea63d48444970b 0x33e61678113026d 0x13fa27ec3df09f9 0x196267dc3df02f6)))) (q (q (q (w 0x15fc5cb4cfd9372 0x14540e18576972f 0x3106620841299ff 0x15521adc04706b5) (w 0x333c1564d018c8e 0x3c00283a31006 0x1be208cc11904f6 0x175c358480389a2)) (q (w 0x15fc29d4ccf85b6 0x1da418a4d038a2e 0x4c00887c29a0b 0x1ee426e4d0792ba) (w 0x160c0b447b98dc6 0x342e1f589849a13 0x343624f84ab0025 0x3422687c5bd0bfd))) (q (q (w 0x342c4a04d098396 0x199c45f88811a12 0x217c1f986631302 0x55c0964d0b8cc2) (w 0x7f415682a714ae 0x261c00b88db0d5a 0x243416182b5057e 0xac433086450c96)) (q (w 0x12942eb8010825b 0xafc4c388db0d56 0x10cc48683bf0586 0x1f0c0698669086a) (w 0x191432482b1025a 0xa32096c66112ba 0x6b457d4d118382 0x2bee18b88bf0ed2))))))) (q (q (q (q (q (q (w 0x129468385cf1309 0x191435686ab078a 0x15441bf4d138cc2 0x1244bd8a3f14fa) (w 0x342457e8afb1282 0x5cc12a80e708a6 0x243445f88810da2 0x260432386670cd2)) (q (w 0x25cc42f83f30cc6 0x261c450812d1a16 0x28fa2a8c6611a26 0x20c253ec647037a) (w 0x1c3c38889bd139a 0x14fc58d84fe9063 0xe0419581a507b6 0x2f40248435051a))) (q (q (w 0x160441880fb01fe 0x29f44bd85170cb6 0x39c2298d091282 0x220436881730396) (w 0x199c334890d117e 0x198c4c086490c96 0x124c330885f07e6 0x344c4c3855111b6)) (q (w 0x22840968d0b12e6 0x2afc07d45518cc2 0x2504684888094fb 0x23d258dc46115f7) (w 0xb5c16688db0412 0x34564de8c529a27 0x23d413587bb05c2 0xf6c16486e109fe)))) (q (q (q (w 0x108c05f88db0f22 0x16f42e385c50b7e 0x33a44c280fb18ea 0x196c1d184671062) (w 0x344c4c384c50da2 0x28fc4bd85170b02 0x342423f83bf1282 0x5cc0e580e708a6)) (q (w 0x22fc44084350866 0x19a41438285121a 0x192432385510cce 0x26044ad885d125a) (w 0x4b468589730cc6 0x2a52096c6611142 0x2e1a2a8c67705c2 0x2432418c0e708a6))) (q (q (w 0x196c2e38af904aa 0x2c6c21984bb130e 0x22fc33189810c92 0x2a5609680d90cc2) (w 0x198446d81a512f6 0xdfc051805a970f 0x25042cb834306f2 0x2e1c4408d091636)) (q (w 0x217c1f986631302 0x6f45c3c661117e 0x342e10082ac99d3 0x1b442a880170226) (w 0x261c683890d0cb6 0x12ec25384b912e6 0x334451687c308fe 0x2c6c06c81b505aa))))) (q (q (q (q (w 0x192c5c38ce912f6 0x4b442f86450c92 0x19843318981117e 0x236c0d68a949637) (w 0x22fc096864b186a 0x2502096cb1b0cc2 0x28fc57d4a959a12 0x198c4c086470cce)) (q (w 0x4b44bd8b1b117e 0xd1454a412d8cc2 0x19a445f84351102 0x198c4c0864901b6) (w 0x2e5a096c12d0cc2 0x2df407f4a95932e 0x6fc476855295f7 0x2c6e39e81e491db))) (q (q (w 0x10625bec64716ed 0x113419885651956 0x145c32f83f706ae 0x32ae3308880970f) (w 0x2ca264dc4971935 0x12402d8c5b0146 0x2ca632f852f143a 0x192c06a82d50519)) (q (w 0x1aac2f0898499d3 0x326c689c98705ae 0x24345948ce91142 0xfdc42f83f30c8a) (w 0x199c0d2844f01ce 0x197c6558d091282 0x198c4c0812d12d2 0x19a433081ad11b6)))) (q (q (q (w 0x31c60c828c9653 0x6b446d8b29017a 0x32ac09689690c96 0x25ca594c661034a) (w 0x2ab460cc98507d6 0x23d432e82550cee 0xb2c486898711b6 0x228415882d905aa)) (q (w 0x192c05e80c7051a 0x4b44b4885f07e6 0x26046558d091282 0x25ec2aa85bd0cc6) (w 0x199c32386611652 0x13b420c4aad834a 0x261c47a865d04d2 0x319a276c2d90596))) (q (q (w 0x1bc40ed82970dae 0x1443cc87a3137a 0x69c0d58c5b0832 0x2ef42548d0698cf) (w 0x76c3694ce98ba6 0x6cc4de86f10e5e 0x319c02587990f46 0x261c32e8c5b0832)) (q (w 0x1f0c4868ce90316 0x192c276828d019e 0x256c42e892d0c8a 0x25a422780e707ee) (w 0xcac2aa81cb025a 0x199c2ab83470682 0x2ca44bd8647034a 0x26046558d091282)))))) (q (q (q (q (q (w 0x6ce55686610cc6 0xfdc32e8c9b1219 0x4b44b4844f01ce 0x6cc4508aad1956) (w 0x17644c241b38cc2 0x25ec2aa81b3130e 0x19840d286471652 0xb8451541b38cce)) (q (w 0x6cc45f41db84d2 0x1d6438241b38cc2 0x22fa333c9fd09db 0x118c28646d38cc2) (w 0x11fc0af89730992 0x276407d8adb1506 0x1d5c4d48ac30f02 0x25a422780e70ea2))) (q (q (w 0x1b4c6848941025a 0x198433189811956 0x1b1e02586c68e5f 0x1b1a515c0fd17ca) (w 0x279446d46c780a2 0x160412a898512f6 0x1b1c0f381e30afa 0xba451587150dd6)) (q (w 0x1cbc14a829705ce 0x256c42e892d0c8e 0x260436981cb089e 0x32ac07381b30cc6) (w 0x1cbe330812d12d2 0x5d407f8ae303c5 0xba437f86c704b6 0xa5414b8c7105ce)))) (q (q (q (w 0x5e42be8c189457 0x1d5437580ff03ce 0x4ca556c7571586 0xd041f684bf14b6) (w 0xe0464c81190226 0x6fc33487c306fe 0x5c165828d0372 0x191c4f288db0ff2)) (q (w 0x2f44ae86450c96 0x3dc02480c71142 0x256c0648a2b155a 0x6cc0e5892d10ba) (w 0x39c0968969089e 0x2604684894107d6 0xfcc3698cab0cc6 0x30823fcc66110be))) (q (q (w 0x158c12983370b3e 0x1604559853f0a76 0x132c3fc897b0a2e 0x1f241f5897309a6) (w 0x1d5439486eb0ea2 0x1443ab87811506 0x1cbc0648a2b155a 0x2504496885d12b6)) (q (w 0x113c0d981cb1a12 0xfcc073812d12d2 0x1984331898110be 0x26142cc86d31956) (w 0x32ac3698d091282 0x6ce33086631302 0x1fe41f58adb12e5 0x1d5c2cb8ac3130a))))) (q (q (q (q (w 0x18d432f829512f6 0x72c68489410366 0xfcc33189810da6 0x39c096896910be) (w 0x198448686611956 0x25740048d06825b 0x1b408987c28367 0x158e16781390266)) (q (w 0xfca1afc04706bd 0x9cc17143f3808e 0x1b4e4738b8285c7 0x2fba38cc8cd0e31) (w 0x174c5f9472f97ae 0x239e2eb8bf48ff3 0x2bda515c0d91865 0x239c3fd4aad8bb2))) (q (q (w 0x1e0e36787828ff7 0x310a263c5db098d 0x16345184ae384ee 0xe561ca8a3495ef) (w 0x30a24eac57f13a9 0x1a4408c4b298cb6 0x245e16189168233 0x312a05ac26d0169)) (q (w 0x196c6304b838cea 0xd76023835c97af 0x33121f5c59907d5 0xaf45834bef889a) (w 0x231e13c88c6960f 0x1ff2489c8271225 0x5c404b47fd8bc6 0x2fce4488c26812f)))) (q (q (q (w 0x30825fac953183d 0xb3c6424c1992b6 0x237e32e88de983f 0x2c92155c6650555) (w 0x11546784b258cba 0x2da61e78b689843 0x2d22406c65b1019 0xf3c26c4b49879e)) (q (w 0x274636889d089b3 0x1de218fc31f16cd 0x1b3464b4779807a 0x309e1e78cac96cf) (w 0x2f3a614c65d1891 0x11546234bcf8cbe 0x1b1e01c86c69867 0x107a61fc44b187d))) (q (q (w 0x197464d441f89a2 0xec61e783b09887 0x17b62f6839b0be9 0xea4377879307c1) (w 0xec27c84f50126 0x8e4546814907a2 0x203c3e0836314ce 0x1344405879d0826)) (q (w 0x2ee422587a507ee 0x19c434f88051406 0x24e245865d0d96 0x5261ea83d90ae9) (w 0x11602280470ae9 0x1a34344868b0da5 0x466005811886c7 0xd7205ac0c10169)))))))) (q (q (q (q (q (q (q (w 0x1b2c61f435d87e6 0x1b4e2ed878c8beb 0xec23c6c0c71885 0x129435443b197a6) (w 0x4b4336480f8dd2 0x21b608b886c9773 0x8042e886050b75 0x178c2e8895897a7)) (q (w 0x2f1e0e18bc6987f 0x1f4420c891b0a7d 0x28e2621c65f0f46 0x9ac0d7825b04a6) (w 0x2aec14b8ab103d2 0x72c02b87590e7a 0x31263068626988f 0x311a625c7590fa1))) (q (q (w 0x311e0e58057196e 0x318607f8a21052d 0x2aea48fc585123d 0x1d6440c8c67950e) (w 0x16042b287dd0fae 0x5a642c5170396 0xb843618c978d1a 0x2bbc2a44c9b85be)) (q (w 0x32ae51082928a93 0x25620bec72b02f9 0x26b2395c5db0b9a 0x32b624b83f7089a) (w 0x1a7c2e284831421 0x120e3388b2914ba 0x2c660a28b190ec9 0x262265bc2eb12f5)))) (q (q (q (w 0x173c355498988c2 0x2d6e2d88b5a998b 0x33a634881170551 0x20da2e6c5cd0aa9) (w 0x273461448378d1e 0x1a245a74c299352 0x1fae03d87ea969f 0x33c60bb805101fd)) (q (w 0x4d2683c5cf0d61 0x15c48f4d17822e 0x18ac1de86269a33 0x34761dc84389a37) (w 0x347e25a81890d59 0x1f82177c0c105dd 0x210c53547e18192 0x210e16781170d22))) (q (q (w 0x1e3a535c39b163d 0xa4258fc003001a 0x2640394d2185e6 0x1aac1e286ac80e7) (w 0x24f2692c6811a47 0xc02693c9770b0a 0x25f2694c2790492 0x34ae45d89770b02)) (q (w 0x30d2696c5e90025 0x39c2784d2f836a 0x218c26883570d96 0x22d445688bd1172) (w 0x17ac2eb801289e3 0x93410e85ba9a63 0x1a3c0ab83010492 0x4c538852b106e))))) (q (q (q (q (w 0xb3c13c806f00d2 0x7f400680071086 0x34b62ea8d2c849b 0x89a699c67114cd) (w 0xd7a0dbc1b71a5a 0xdee1c1837b0b22 0xb3c037824d118d 0x93600680071086)) (q (w 0x89a696c2791a5d 0x34c461f4d35836a 0x7f41268d349a6f 0x34c44c14d39859e) (w 0x1c00688431a72 0x34f60da821e9a77 0xb3c69d8d371a69 0x7f400680071086))) (q (q (w 0x2d5425f4d37849a 0x2e3e3318b8e9a77 0xe0e23185910705 0x6d411387fd12ed) (w 0x7f412681b7001e 0xb3c00680071086 0x26a43e48bce8ffb 0x116c19881e90e6a)) (q (w 0x8f41324bcf80ae 0x1d9a69fc21f0346 0x35062af84591852 0x2c52280c5010d7d) (w 0x92469481d7080e 0x9e400781b50346 0x231c347852b1a5a 0x210c0098837021e)))) (q (q (q (w 0xb3c0fe800d000e 0x20de4fd8ab28493 0x35020ebc23d03ad 0x342449c48c78916) (w 0x1a5463288c6962b 0x34a6684893c918f 0x2f4463896f18a2 0x2594484897d10fa)) (q (w 0xf142f183bd0272 0x93c16f82cf0b7a 0x7f41268d35146e 0x92469b8d2d059e) (w 0x93469e48c7801a 0x68a628c2cf03fa 0x231c5ae864d036a 0xb3c13c8c5103ae))) (q (q (w 0x178c69a48c783fa 0x9244638c519176 0x231e167824d03fa 0x242269ac8250f8d) (w 0x258269ec9850d9a 0x1c426a0c65d0cb6 0x31942458adb1852 0xe0c643896f01ce)) (q (w 0xe0e43e89650d2a 0xe0c6938bcf1279 0x16f469b896510fa 0x210c0db8d2d19aa) (w 0x93c1de8007001a 0x34fc05081a30386 0x9243fe8d390bc6 0x93410f88c70a52)))))) (q (q (q (q (q (w 0x2f413c82cf03fa 0x178c48481b51606 0x92462882491a72 0x6de16781fd049a) (w 0xb0464789cf1495 0x19742458a148493 0x118c1ad424d8582 0xef622f8bb88707)) (q (w 0x4a3fec4b50d59 0x2972421c4bd0952 0x2c9a525c8e1139e 0x2c9e042808104c6) (w 0x25725e7c16b0de5 0x9645084c518d8a 0x21404182fe99ab 0x1a341eb83d90d8a))) (q (q (w 0x25764ae812d198e 0x15c22d835706dd 0xcc43e7872d10e6 0x60a396c58113aa) (w 0x117c2858b43095e 0x20c04083d307ae 0x13441758c848107 0x25141ab80831292)) (q (w 0x257447f86cd0e5a 0x28d41a2805a8107 0x2041e9846106f2 0x134450b408187aa) (w 0x5e404089450916 0x166464f88731292 0x23fc36680831266 0x19a41ca408392ba)))) (q (q (q (w 0x29244ea43958b32 0x24ca396c51706ae 0x16f44a2872d072a 0x166404043958a5e) (w 0x24cc68488728103 0x20c0e583950102 0x752040c5bd0b02 0x198c2b881490a52)) (q (w 0x30fc04089510b1a 0xe7404283d911ce 0x206458895507aa 0x24bc16f82eb18a1) (w 0x23341eb83d911fe 0x20c12a88fe8107 0x2c9c2c68951119a 0x22c42de89550102))) (q (q (w 0x17742c98b268103 0x2064aa8081129a 0xa5a041c2691a41 0x86415640858396) (w 0xd920a4c11319f2 0x6f4581439584aa 0xf5612a8ab2873b 0x2c621ebc2e10939)) (q (w 0xb0440648cd85d6 0xfdc39b843e901b 0x2544684893291ff 0x18942c685991162) (w 0x2044aa83d307b2 0x6740ea408190e6 0x26f43d289f287a7 0xa321ecc55f0eca))))) (q (q (q (q (w 0x100c19348738436 0xa52458c1b9037e 0x1b409b49338ef2 0x63414a494581aa) (w 0x10fe1ab843e831b 0xd3a4a4c46118d9 0x13440f8494d8066 0x129425b889283e3)) (q (w 0x129c4ac49518976 0x25564b3889f0972 0x14fa4acc1dd01fd 0x60409c495d95be) (w 0x28d62de8ba28303 0x2926293868f17a5 0x2c9e22c845b126d 0x10c42198a5118f9))) (q (q (w 0x10c401884329687 0x289e1698a2697a7 0x2f5224dc5c50935 0x2cec0088009074a) (w 0x175c0d94c3f8102 0x2040bf4c518952 0x21e040808682ff 0x269a52dc08114b5)) (q (w 0x20454749a78102 0x2d7e0408b5e951f 0x28da538c08114e1 0x2040094a378102) (w 0x22ae04088aa8027 0x1b62446c0811119 0x20400846d98102 0x2604080088023)))) (q (q (q (w 0x1e1a63ec0811931 0x20455347878102 0x32660408d0c954f 0x231a663c0811a61) (w 0x2040db48c78102 0x2060408842836f 0x152e21c854b0d51 0x2f52421c4011785)) (q (w 0x148c00883a50012 0x156c2a9819b0caa 0x160449d45538852 0x15fc45c4d0d8b0a) (w 0x24ea686cd0d115a 0x18242b94d2188aa 0x7560cb81d48ae7 0x34b649f8a2f1191))) (q (q (w 0x34c64af84b51129 0x139a69bc6e91449 0x173c5fc4d39821e 0x4c3c74bf99212) (w 0x350e1a284389a7f 0x3516304858f0c49 0x293a6a3c5250cb1 0x1f9a6a4c4b70bca)) (q (w 0x352e00880130012 0x353600880130645 0xd2c1a48d4f874a 0x2400987f69aa3) (w 0x34742894d538022 0x355625281b29a3b 0x4dc0a88099030d 0x35442ab4d578266))))))) (q (q (q (q (q (q (w 0x12dc6a94d598d16 0x357634488469ab7 0x357e00580030fcd 0x149e30785270af5) (w 0x1aac4508c5111b5 0x2a22628c6ad1a46 0x12a40d94d618eb6 0x189405486269ac7)) (q (w 0x359634086c08153 0x1f62168c2d10d55 0x359e00480110026 0x1fca6b4c5931771) (w 0xefc25f4d6b8022 0x35be34689dc9adb 0x2cca5a2c6891689 0x1a2c0094d7187da))) (q (q (w 0x4c6b54d738d12 0x36c5ea4d6b8012 0x50c6274d7581a6 0x127440987828287) (w 0x2b643908c309027 0x1f342a147218f12 0x59e0b384f88f9b 0x1f244d48b4715a9)) (q (w 0x6a436d4ad58662 0xec01f8b22968f 0x1e9418e8cf29863 0xf345cf4c4f9406) (w 0x5c60b884fc973f 0x201a27ec2c31609 0x1fba403c1730586 0xc42582c1b9037e)))) (q (q (q (w 0x16542aa4cf384aa 0x2cdc0434d778bb2 0x6ca6bcc00b0226 0xc0c27c4d7b897a) (w 0x96c0be4d7d965a 0xb426bfc3110626 0x173c6b142d18d0e 0x36065af82289ac7)) (q (w 0x35f239bc3310e6d 0x354a6bec0930916 0x12f46a94d838952 0x178434186850d62) (w 0x1cda6c2c2db145e 0x145c37e47378cbe 0x1ffe19387fe9b0f 0x35f626886cf1af9))) (q (q (w 0x110a321c7290c85 0x2f7a6c4c3ff015e 0x16045eb4bdf899a 0x11ec2034d8b8a2e) (w 0x36362258a0488f7 0x152a6c7c0090699 0xd5c49a454b9222 0x2b5a6c8ca8d088a)) (q (w 0xcc21a4ad78cbe 0x2c141464d938d4a 0x365616b8aec960b 0x365e0df81b90f6d) (w 0x319e4de8a0318cd 0x44c4ee864f0175 0x366e0e387889b33 0x4c401a84751ad9))))) (q (q (q (q (w 0x14fa6b6c06d0272 0x70c2ba4d9d8672 0x3a43bc4d9f8bee 0x2de2074c2910526) (w 0x317c2bb8007032e 0x243c74b798a42 0x2f0a6d0c5d70022 0x348c35584a90b9e)) (q (w 0x9cc5004da38d5a 0xac46798c149403 0x15c40cb8c5c99e7 0x33fc37e41978aee) (w 0x3176134867d0106 0x33267fc255191d 0xc02000c0010e1a 0x16245bc40cd82a6))) (q (q (w 0x1a64209470d8cc6 0x3696016834e96f3 0x369e16189d31521 0xf746cd4da98cba) (w 0x13d433c867b0522 0x1ae46338a870d76 0x31f26d5ca03137a 0x36be4b78dad8b26)) (q (w 0xa4411b849115e5 0x2a1c35d8dab01d6 0x1e944de898b14ce 0x5c626881711406) (w 0x2aca248c1cb1709 0x12946ad4a67834a 0x23e04784fe95e7 0x36726adc1bb0519)))) (q (q (q (w 0x13446c64d9d835e 0x104c19b87889b1b 0x280c63389a90d76 0x1ef431c86790cf6) (w 0x5cc50284250f76 0x284c129848d05d6 0x72c041467b9b1a 0x284e0e58b6c940b)) (q (w 0x42066c2450199 0x363613d81131a16 0x234a6d5c35b0e19 0x25f26d8c977145e) (w 0x20026d9c8d5145e 0x1aac2548db58b9e 0x1ae26dbc6ad1a46 0x27c633e808313e2))) (q (q (w 0x46a6dcc51709d9 0x174c5d1415782ae 0x148433181971742 0xb3400b4dbb8b12) (w 0x36fe13687789b7b 0x230646c82b71181 0x2f8667f8be111e5 0x5cc36784931b4d)) (q (w 0x204e36788129b4f 0x37060b982c30625 0x55e15381570559 0x150a241c65b0905) (w 0x2aea29ec53d0c62 0x202425f46319502 0x4c4099806f0432 0x37163e4853e9b87)))))) (q (q (q (q (q (w 0x371e0b982bf0625 0x1aee1e883cf0d75 0x20b3c4d502cd 0x9ac20b84130672) (w 0x93c18840018c82 0x2aa62008aa8882f 0x190a662ccc512dd 0x348c6c146438a2e)) (q (w 0x331616986ad198a 0x1ada6c1c9bd18b9 0x171c5b34dc99b3e 0x20de41b8aba9b97) (w 0x2b2c458c8b10869 0x22c42c54acb8686 0xd1c60348b18686 0xd1e2cb855b0aaa))) (q (q (w 0x1552603c5cf1ad5 0x12a46034dcd8a46 0x301e52286ad0d56 0x9726e7cba310f5) (w 0x2cec260474b8e96 0x33163438cc49ba3 0x37463568d231ba1 0xb4e34382d31b6d)) (q (w 0x36a26dbc04b0201 0x225c5d88da9892e 0x238c66a4dd38d9a 0x29963438a6499ab) (w 0x375625e84a90239 0x4726ebc0e10dc1 0x12c0114dd98bd6 0x1a9e3538dce9bb7)))) (q (q (q (w 0xa3432a827518bd 0xc4412a88649b9f 0x1ac26eec2b105ae 0x2e5425e8ddf8bbe) (w 0x134433d4c07980e 0x197c603886102e6 0x1b3c4358dad10f2 0x5a33dc2eb10ee)) (q (w 0xb3443088139026 0xbac43b867b05b2 0x378616c8c068cf7 0x21f44318c870cf5) (w 0x378e12a891e8cf7 0x1dbc37786790bf9 0x17f61f087950f26 0x290233cc58515a9))) (q (q (w 0xda42fe462f8c5e 0x1d2c02b83e08bfb 0x28ea520c6e30f2e 0x302a51dc6ad0d0e) (w 0x197c48e4de598e2 0x36564628c131b2a 0x71c0f180f1052d 0x228c51788ba81e3)) (q (w 0x1bfc6f4cde51bcf 0xeac18d85fc9bd7 0x2f7435d8101082a 0x1aec6f545fd88b2) (w 0x1f0422c89f89bd7 0x5e436783150ed6 0x26a46ca8de89bdb 0xc4c3b28767137a))))) (q (q (q (q (w 0x1c0c37f8761058e 0x324063869504a6 0x1b3c4fc4d95817a 0x379a6f7c17908b2) (w 0x1eec50186bb1b2a 0x5e422c86cf1bde 0x365613986870532 0x10943dd863b1331)) (q (w 0x1b3c26a816701c6 0xf4630499982f2 0x379a01cc03b0072 0x266401c8d9504b6) (w 0x3656343817908b2 0x280c4d487130bf9 0x2f7c3b287670ed2 0x235a2fec45909fe))) (q (q (w 0x37a26f7cdad037a 0x1e643d18ddb137a 0xe1c1d583a9075e 0x37bc6d88aaf07c2) (w 0x1bfc3cb8761058e 0x1a5412986e30e06 0x8c46f54de988b2 0x36ca00dc01b0d6e)) (q (w 0x1cbc3758ba31562 0x40455787151b62 0x1e5c22c8a4107c2 0x26f46f2472f8dc6) (w 0xebc3cc87a31bb6 0x1cbc1c383ab0752 0x1c0c37f8761058e 0x116434a82531bd2)))) (q (q (q (w 0x17f40a28de702f2 0x116436783cb09fe 0xc6c00d42c782f2 0x26a408084150c5e) (w 0x1ef44de8a030de2 0x1b3c16387bb0f8a 0x1a1c14c817908b2 0x18ba00dcded1b2a)) (q (w 0x10943de82c79352 0xeae36784d502ce 0x1a1c4158a2f10a9 0x2540468a84875f) (w 0x36541d583af0036 0x5e422c86cf1bda 0x19f426884248037 0x11640bc86cf002e))) (q (q (w 0x23c080401b8036 0x1da43b587130f82 0x1a0c3fd86b0811f 0x6c23f86ad0d0a) (w 0x3543db401b8cf6 0x220c45181b7019e 0x135606a8014875f 0x222c06780d50631)) (q (w 0x1d8636782348e5f 0x1c7c137810b053d 0x2f2402f878b0db6 0x324060840b0822) (w 0x1d6c2408489091a 0xa7e3898d0484df 0x102e0bc8b1d04b6 0x6a208c0cf09a9))))))))) (q (q (q (q (q (q (q (q (w 0x197c607401b85d6 0xe3c4928c131b5a 0x2f7c37f8de5070e 0x2bbc3e086bb01e2) (w 0x1dac4de8a031352 0xc543b287670ed2 0xe406486cf04aa 0xe622c899902f2)) (q (w 0xe3e45d8da31105 0x1c4c01c80e719e1 0x116412a83150ed2 0x336401cc1790d9e) (w 0x17f2240c687071e 0x1f0407d80e319b2 0xc543b4876b0e26 0x12041c782550816))) (q (q (w 0x1a1c0bc84590d9e 0x1b3c1d585fc871f 0x1dac3e0817908b2 0xe445486da8757) (w 0x304085826f0e36 0x2f7417a86bb0192 0x1f045ef87690e26 0x280c14e84590ed6)) (q (w 0x26f4041818f0cfa 0x1d6c1348a8903e6 0x1b3c15983130eca 0x22a402f403982f2) (w 0x1c7c381808f0816 0xe4070810b0e3a 0x2a2414e823703e6 0x26f41348a430106)))) (q (q (q (w 0x1adc17a86bb0eb6 0x2f7433e87651406 0x1f045ef87690e26 0x116415983130ed6) (w 0xe3c00b81790d9e 0x9be04783aa8073 0xe4063848d1b8e 0xbac0bc84590d9e)) (q (w 0x23a00dc67b0036 0x1b6c381805f0192 0x42c38d871d0e3e 0xa7411b818f03e6) (w 0x290c04180e11512 0xbd435b8bdf04d2 0x26f43ad8a030f82 0x1b3c18987650ed6))) (q (q (w 0x19f4158817908b2 0x2f64166801705ca 0xb64411888b1122 0x1b3c1378ae68073) (w 0x31c172817908b2 0xb3400b8039091a 0x78a00dc67b0036 0x3bc3bc829713f6)) (q (w 0xe606480c101ee 0x225c4688d8512dd 0x23e53e831480bf 0x1cd44de87e11bc9) (w 0x39c5c8410b8e66 0x7cc1d8418f8892 0x26a454483f70df2 0x3cc52187510eba))))) (q (q (q (q (w 0x5d40b18039031e 0x25b457584490de6 0xacc134865f106e 0x33146d788eb12d6) (w 0x1a5402f825512de 0xb6448c89470cf6 0xbac00d88b5112e 0x2d3412389d680bf)) (q (w 0x1ac42608b55078e 0x178434386850d06 0x3ce127896f145e 0x1a1c47582b50de5) (w 0xb5c079896f145e 0x2dea0c7c16b023e 0xc3c3b48713190e 0x63c46882bf04aa))) (q (q (w 0xbac45a80c702d6 0x6e33d801b00be 0x17e33882c113a1 0x1fd20c7c1b717c5) (w 0x202469d41f381aa 0x3a4000887884df 0x2f8c01080af073a 0x6dc2098a4d1316)) (q (w 0x5c3ac89a90f02 0x205c40d817b10ca 0x13e416082b7103a 0x13441fb80931afa) (w 0x21ac43886cf02ce 0x369c430848b103e 0x643f8c870cba 0x43dd8a031a65)))) (q (q (q (w 0xbac00d887f0d9e 0x3246db402190c6 0x354067832882cf 0x5ee0db839d13ca) (w 0xbd6576865513c9 0x2a1a1c7c65f0cf1 0x200c54183b193b6 0x84240c6cf09a2)) (q (w 0x8b41188ca68043 0x234c0db8cdc845b 0xbac01042319132 0xeac2af40218812) (w 0x1164367840b03be 0x6dc5f18b028757 0x2a4443282b7002e 0x1ef43b689cd19fe))) (q (q (w 0x369c00088610f8a 0x1b3c204886305d6 0x197434a8021034a 0xea41c940018916) (w 0x105427f859f0a6e 0x30a43df86b71826 0x1c443898a031352 0xebc1d581010e1e)) (q (w 0x5c139828d017a 0xac415b83cf099a 0x369c4e8805f084a 0x19740d286cf05d6) (w 0x11640bc848b0ce2 0xd32000c0210002 0x156c5628229005a 0x219202fc5dd0b26)))))) (q (q (q (q (q (w 0x227a1a6c879035a 0x36b41a641f383e6 0x84343887d145e 0x204c431800110fe) (w 0x7fc113434d85d6 0x4bc2548081198e 0x2184603887c8103 0x7fe000887f069a)) (q (w 0xac55d86a710f1 0x61413489bd035a 0xb6400b876510ca 0x7fc1668ddd05ae) (w 0x1b3c204887f10c6 0xbac0008021034a 0x417584808003 0x865d387108003))) (q (q (w 0x31c428d81950ea9 0x1bfc3bc88f91bca 0xae48c8849128e 0x1d443888959052d) (w 0x5460a88042832b 0xa9410c81ff8262 0x6ec3fb81131b32 0x9cc08f86f5051a)) (q (w 0x6c4b88dd3036e 0x443b82eb0812 0x379407186fe869b 0x7da1c9c751032a) (w 0x251c37f802b0e7e 0x9bc099402b9092 0xc0403f8245030e 0x1a6c2df802b0276)))) (q (q (q (w 0x94c12d8393139a 0x21244258947049e 0xa644b888771232 0x6dc3fb8113015a) (w 0x146c380402b91a2 0x1f8c23586db18e2 0x171430087890fca 0x1a6c0788ab30b7e)) (q (w 0x27345778b2d0d6e 0x1d9c3b489bd1406 0xd3401583150eca 0x1b3432e89191092) (w 0x2b41ce896b0ce2 0x1bd414681bb0fee 0x23440db8273023e 0x102400d89711ba6))) (q (q (w 0x443b80c905d6 0x370c0af8c870d66 0xa340dd87f70226 0x47c0db86f504e6) (w 0xbac4b88dd311a2 0x4425801b10ee 0x23c4387402b8812 0x3c604780fb032a)) (q (w 0x36320fbc409190d 0x2ec037864f080a 0x9be0898d5719f2 0x9bc23f802b01e1) (w 0x370c0af80e703ee 0xa340dd87f70226 0x212c46881b70dea 0x374c08f86cd0cba))))) (q (q (q (q (w 0x21dc175801b12e2 0xae204800104e6 0x1802078c1b914f5 0x39c0428297038e) (w 0x1254242876f0fc6 0x273435b8a9111c6 0x1d943b389bd1406 0x251c0158cff0582)) (q (w 0x19c4366865d1232 0xbac204801b12e2 0x2e22015c00110ee 0x306c05985a508da) (w 0x2a2414e8b2d0d6e 0x1db45218b7f1802 0x20444de875b1406 0xadc33886cd100a))) (q (q (w 0x277c4b540b384d2 0x284411085bf0342 0x2b6460d824f12de 0x21244a3831117a2) (w 0x16f415b86cd1232 0x50e0a18a4283ef 0xc563b289bd0eb6 0x1a7424a848503ee)) (q (w 0x9a405981f79522 0x21244a3818b036a 0x19c4366865d1232 0x21dc1758dd3023e) (w 0x25c40158017056e 0x446884090036 0x26f40e280828317 0xbd2059c8050166)))) (q (q (q (w 0x28442df896b0b26 0x2f4456c8c1b12de 0x1b3448c8849128e 0x12542428315056e) (w 0x9a40598a910d3a 0x251c468818b0dea 0x1b3432e89191092 0xbac6e9811f0ce2)) (q (w 0xac00b82b710ee 0x4204801b12e2 0x121413481428317 0x2734548869d092a) (w 0x1d943b389bd0eb6 0x5c15b818b17c2 0x19c46e9811f0056 0x6c4b8865d0d9a))) (q (q (w 0xbac43b8919128e 0x7da00dc4090002 0x5c15b82690166 0x24644248947036e) (w 0x1974468801b034a 0x374c08f86710d9a 0xae000887705d6 0x89c114823b154d)) (q (w 0x11fc2de89450272 0xadc0598a910d3a 0x1fdc581806d002e 0x47c571802b0dea) (w 0x197436686711ba6 0x21dc424884b128e 0x234400d81a505d6 0x7b46b0402b8002))))))) (q (q (q (q (q (q (w 0xf1c18782270eca 0x5c2608269056a 0x3cc16886b10d0a 0x178451788971762) (w 0xac4b8896f1b0a 0x694175887711a2 0xae00084090036 0x11a40428dd70f21)) (q (w 0x2e8c5968a9112da 0x17244de8a03139a 0x1d943b385bd0b86 0x19741608c8f1496) (w 0x21dc48c8849128e 0x3ce12a82eb0002 0x280c0418bc70d6d 0x36bc4b84143937a))) (q (q (w 0x6ac0d280f30317 0xac0d6896b034e 0x62a079c0010036 0x6b44b580f30d9a) (w 0x6e000801b0056 0xb5c16a8dd312e1 0x2e8c502896c8057 0x62e0ba86fe81e7)) (q (w 0x338c2de828501e5 0x25ac00b89bd139a 0x92416587650ece 0x19743668dd3191e) (w 0x6c01588d104aa 0x3ce000887705d6 0xb6400b8bcf112d 0xac40798971059a)))) (q (q (q (w 0x6c01588d104aa 0x6e000887705d6 0x22d2015c3c10069 0x1eda000c0010036) (w 0x6e45181bb036a 0xd643382c910c9 0x3ce28b85811765 0x22940fbc2cb1105)) (q (w 0x2c8c64a85668477 0x2e1a18ac44d06ae 0x121434f434d8afe 0xea65bc89d48727) (w 0xeae1fb844d087d 0x10fe32e82c313d5 0x32b2234c5c51691 0x30ec21f446b8586))) (q (q (w 0x1f32240c65d092e 0x122666b85c7035a 0x275226ac4951691 0x335c2e3880b0f96) (w 0xfdc22684808abf 0x143c34284e88903 0x1b344c144e98d52 0x17e426b87908a1f)) (q (w 0x8c5db45f98dc2 0x8e03181b1009a 0x4e20d8ca5106a5 0x10fa2fec0090966) (w 0x145c4064679939e 0x1a9e0b58da88cf7 0x1aee0ba805315f9 0x2e62380c71701f5))))) (q (q (q (q (w 0x265c6338085087a 0x10f61758765137a 0x2b6418981411afd 0x297409e85a08e2f) (w 0x1a3c008413d8ce2 0x128c259871b9b1a 0x296c348871a8e3b 0x4cc38fc06f00d2)) (q (w 0x1cfe089871d19f2 0x30dc58181bb0fce 0x2123cbc8c71abe 0x1f964de87cd81ce) (w 0x3bc4d648038eca 0x20144de808501ea 0x197424283f90d3e 0x20743ac87cc81df))) (q (q (w 0x1254508859f0d6e 0x1f944028a5d0d3e 0xc4c60d816301de 0x19c432e880315b2) (w 0x2c39f40ef85d6 0x2c0c0dd801501eb 0x9cc463873f8822 0xb0415b88d7002e)) (q (w 0x1a9c44e80ef0562 0x2154000887d05d6 0x143c4be892512a6 0x15c0f447cd9176) (w 0x1f363e68982901b 0x204e089871d0265 0x4cc0dd81130631 0x1cbe0db872f1606)))) (q (q (q (w 0x2c0c0dd80f50fb1 0x226446981b719ca 0xebc58148c784e6 0x3d400d48eb9146) (w 0x3d613983af11d6 0x1f2c04181d90a85 0x2824402880b137a 0x1e22478c6710d3a)) (q (w 0xa7435b8b2d08da 0x26f43ad8a0316fe 0x2cb247cc2690ce2 0x2044501876d0e2e) (w 0x168c2a04959900a 0x1fb419c81af0c02 0x1b8c37f8de50d6e 0x94c4de8a030f96))) (q (q (w 0x2014405816302ea 0x197434e8b671496 0x1cfa2d1c2eb0ce2 0x180613982cb036e) (w 0x2b6460d8bd117e9 0x23e434f8765090a 0x235c30080170166 0x168c59085c50b7e)) (q (w 0x19c432e800112ee 0x2274492895310aa 0x5a39fc2eb0d4e 0x235c05989998c02) (w 0x19c434e8a4b04aa 0x2274175895310aa 0x4cc1e1807293d7 0x1a7c089847f026e)))))) (q (q (q (q (q (w 0x1d9c47c89cd002e 0x33fc2e485c30eca 0x6fc14288d7002a 0x296407881bd0512) (w 0x16244f585bd1746 0xbac353889d0e7e 0x19c432e855d0002 0x180444e4073924a)) (q (w 0xb0c46b801701e3 0x1cc39fc2c1056e 0x143c45d887d0002 0x33c0f940738f9a) (w 0x1cc4c141f3913e 0x1f360b18c0880e7 0x321412d814102f9 0xc441898ad90902))) (q (q (w 0x160421e833106ae 0x207c438887910de 0x1b3400084eb10f6 0x2e120bec2eb0ce2) (w 0x69429f87c7132e 0xcc40db8be3051a 0x219443085170396 0x9cc32e887b10de)) (q (w 0xb0c00b88c71a1a 0x5f415882c1056e 0xfcc1f5417d8002 0x40be89eb993e) (w 0x1c8469a417d80e6 0xa3428a81a50a7e 0x9cc0db8be318be 0xdca502c2d50aba)))) (q (q (q (w 0x96c4f883e303ba 0x1d943bd83110e2e 0x1e4c502886711f2 0x297459485c50daa) (w 0x42758b8312b2 0x21ac40f855d0ce2 0x1224432886110e2 0x1b342c2865d0662)) (q (w 0x1fcc38e814891f3 0x317c581864d0376 0x5c13981b717c6 0x219416a88f9056e) (w 0xcc4240848910c2 0x21bc1ad84490b0a 0x464f866d10f2 0x198c33886cd0cba))) (q (q (w 0x1cc175817d0b1a 0x265c52f85648293 0x2014199832d0186 0xd5c21f848108d6) (w 0x265c4c885648187 0x1c5c0bec765137a 0x113456384d70186 0x21bc0e5858306ae)) (q (w 0x13ac43d881f10e2 0x30e33886cd0002 0x21841ce8c5517c5 0xadc1618865002e) (w 0x30a196c5930582 0xd7c175832d07d6 0x30e03981490002 0x30c3318ad11b55))))) (q (q (q (q (w 0x30e00084090292 0x5ac0638701087d 0x26a43e483a88293 0xfdc1ab836f0efa) (w 0x1c12196c3310cba 0x9ac0d481e70e7a 0x1e2c5d586db038a 0x17142df80c10192)) (q (w 0x248407385a318b6 0x2e0c6848851129e 0x1b3432e80570662 0xea622783f70ce2) (w 0x24c4487883d01dd 0x1b341d4893b01df 0x226c3cb88d48753 0x15c196446b84e6))) (q (q (w 0xcdc2fc448188b6 0x9ac1368a131b22 0x1bf439487811886 0x1d543ab87590fc2) (w 0xfdc22782970ea2 0x243c41e81cb01ce 0x11ac28b84811262 0xb0415b801704e6)) (q (w 0x102468683a90562 0x1a9c338865d0002 0x2c544ba43a98d9a 0x1c6a1d4c3a90903) (w 0x122638e8cf900de 0x3542fcc1bb1605 0x30c17583a88e03 0x6f416a805e8753)))) (q (q (q (w 0x1b3468480ee80bf 0x195461b8aec81df 0x226c4f282d518aa 0x262c0e38b488efb) (w 0x170c4de87a5052e 0x292c35d87650b92 0x1df446a825519fe 0x2144490893b01ce)) (q (w 0x113c66f82eb01de 0x19c4366865d07ee 0x2b8c58f40ef8b26 0x1aee46481bd02f6) (w 0x5c2358d09111e 0xac416082b70586 0xea4000859301de 0x1cc4f580c300e6))) (q (q (w 0x8dc3c440ef8002 0x238c2e4829709ae 0x292c073898b0d6e 0x26f43d28a03139a) (w 0x9243b28767123a 0x19c4366825519fe 0x9ac27682968753 0x3243708bab038a)) (q (w 0x1df662d87910182 0xcc42e285bf1706 0xfdc07385a300ae 0x208c448888b1132) (w 0x1a9c338865d111e 0x16fc3be47898d9a 0x168c1fb80e70b8a 0x1974465882b118a)))))))) (q (q (q (q (q (q (w 0xcc45c180570ce2 0x2ebc3e3477d8d9a 0x7640e1853f0aea 0x1db43ac8311052e) (w 0x6dc62f85151886 0x19c4366865d04e6 0xc842d0457585aa 0xf3c26d875d0dfa)) (q (w 0x290c37c85c50ea2 0x15d400b826911e2 0xfdc0738c5b0182 0x15c1988b830efa) (w 0x1a9c2ae86710cba 0x1b1c38445a18d9a 0xc4c56c8163173e 0x1c223bec05101ce))) (q (q (w 0x58c5cf86ff18e2 0x39c60d831315b2 0x1adc26b87208f2f 0x1d943d28a031506) (w 0xce429985370f2e 0x17141fb86710cba 0x14ce36685a30b7e 0x1ddc52183591715)) (q (w 0x2e0c2ba878b002e 0x39c2e285bf0a66 0x20f446485a307ee 0x1b342d08931121e) (w 0x1e2432e83a906b6 0x15742048dab05d6 0x1d9424a813c8a67 0x2a4406084d70eba)))) (q (q (q (w 0x2e4437c8751137a 0x5c1348a430166 0x15c07382d5118e 0x213448e893911a6) (w 0x1a9c32e80011296 0x32407e40b38d9a 0x1db437886e10efa 0x1c243d7826b04da)) (q (w 0x1e443bb83590886 0x14c429a8b830f16 0xfdc07385c50b7e 0x24c4487883d0b46) (w 0x1e2405985330b0a 0x1b3432e82eb0752 0x10246d5855d0ce2 0x3fc18681ea8167))) (q (q (w 0x145462186f10e7a 0x2c0c09ec1a5032e 0x16141988c5b017a 0x22141fb80e700ae) (w 0x9cc158835b111e 0x2f409e828c861b 0xac41fb80e718b6 0x4f6198858500ae)) (q (w 0x30ba1d4c6e119a5 0x4f2298c5c50b7e 0x5c13986630cba 0x372414b413d856e) (w 0x1ebc4e587591032 0x12c19c8c5a8a67 0xd643ba8c711752 0x199c13585331646))))) (q (q (q (q (w 0x39c0db8c5f0a2a 0x243c41e88c907ee 0x231c175830d027a 0xb0415b82c3002e) (w 0x36ac22480b30562 0x102464f866d06b6 0x19c4366865d0002 0x3bc2c686630aba)) (q (w 0x5a059c0730186 0x199c0d2826911d6 0x30e28b83f71842 0x23ac1d784890035) (w 0x3be44188a305aa 0x22e445b855f0185 0x1a9c32e858d0b26 0x19c443188ad05d6))) (q (q (w 0x167c26a40c38d9a 0x2cb435b82ed0122 0xc441898a5d1522 0x272c3b689cd1032) (w 0x19745f787af0f4e 0x4f617586710d9a 0x27f414b826b03a1 0x201437289bd0e62)) (q (w 0x92466b822d04b2 0x39c17586710d9a 0x128c202886c83a3 0x220c47580ef0036) (w 0x20645958570845b 0x290c33387530a2a 0x744116801704d2 0x22dc54184c909b6)))) (q (q (q (w 0x22e43318dab0a66 0xd6c1fb80e7027a 0x22b417586a70186 0x22a4413865d0812) (w 0x1b343388863115e 0x10c05d40c38002 0x11dc270801b022e 0x8b447583af01de)) (q (w 0xb0c00b888304e6 0x27ac06182c1056e 0x2ce03980010166 0x189a061c39b0da5) (w 0x42c0f340ef849e 0x1f32085c7790dfe 0x32fc129810b168e 0x42e0b181750ef2))) (q (q (w 0x317462182cb002d 0x15dc4de85150caa 0x70c38787110de2 0x227c0858c6101fe) (w 0x316c06380c10192 0x25e432f85850662 0x25fc331858d1b56 0xd6c1758d0901ce)) (q (w 0x27ac49f845b00ae 0x24a442c88bd0812 0x2cc1fb887f12ae 0x25fa039c00100e6) (w 0x12d453240b39a12 0x224c15f8718827b 0x1ab469185d30942 0x128444941d18d56)))))) (q (q (q (q (q (w 0x2574559422d8bae 0x122628b8255035a 0x28bc35884b11729 0x35aa26ac2d70bc2) (w 0x1ab469185cf0942 0x136e34382cd0d56 0x13863b28d830ecd 0x13a4316807d04c5)) (q (w 0x2e542b883e70c16 0x35aa274c6a90c9a 0x12c425085071542 0x18c10944e989d2) (w 0x1f444de874901d2 0x13a42de85430f8e 0xc3c0af816f02c2 0xe0c1fb826909c2))) (q (q (w 0x21ec3318aeb0b1a 0x161419881ad0912 0x21ac35988790cbe 0x954175886f10e2) (w 0x218426a8865057e 0x21f426d88671bc2 0x1552031c00100e6 0x17644d38dab11da)) (q (w 0x102403180e98b26 0x21f400080730d66 0x173c2508d6680c7 0x58635586ad1a46) (w 0x16f41348dbd0d55 0x9540d6892f106e 0x31c0108c4c82df 0x4f4356889d08fe)))) (q (q (q (w 0x8622d8687059a 0x20c5c981d9061d 0x26f44d487c90ed2 0x313438787110e26) (w 0x766175816b018e 0x9540d68ae1123d 0x135634285bd0ff6 0xb643fe86b10d06)) (q (w 0x5c0ec889d096a 0x197c02b80010042 0x17ac35844db8662 0x1a1444944e18962) (w 0x8b435544e98d06 0x2dcc27084e90d5a 0x1a1436e422d8562 0x1ff427086d9199e))) (q (q (w 0xacc44e88d7096a 0xac40108017056a 0x4039833109b6 0x86693806312ee) (w 0xafc4648cc71b41 0x1aac691888f0942 0xac4343813d0d5a 0x86010893c89b7)) (q (w 0x4c0e080dd0519 0x12842e780110012 0x28bc35686ab1a46 0x1a1c1668273027a) (w 0x313412a8ac08383 0xb5c44c88d302d6 0x1534399453585b2 0x2f6429bc255123e))))) (q (q (w 0x15c29b454380ae 0x28bc27084e88a6f 0x1352274c537110a 0x12d43fe86b11a0e) (w 0xcc40ec854309d2 0xb9402b865f0b0a 0x2aac6b341d984d2 0x584341868507e2)) (q (w 0x5c17281d90a6a 0x1fea0b0c4090382 0x1ff43588d070d0a 0xacc158822d096a) (w 0x70400b8161056a 0x58600080730812 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123153825833025),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,131952268165252),(11,1523770),(13,90719507546152),(16,72543961792965112205156393),(17,157908300264026679235277382531611468398597),(21,71636418715908711663075461),(26,103907741499416),(27,89070240825351),(28,947887850003419409791487543849531981078634512),(33,1294487),(34,130857454854279),(44,1582203757426076486034534661431300),(45,9664798852),(46,13422895236),(47,72846230195440250728587421),(48,742796666782169733297973993489),(49,7379269633370103291928),(51,212522434585259103273066868442397856799337966311882756),(57,138546988621889),(61,14942214005766452543494),(64,626464459966691111982079385749),(65,170432825614374),(66,1396172513494769686),(67,95668115996806),(71,2596366326361660222386870461579284),(73,572025878663045180),(75,1062181872851422762905601449992),(84,1085498367919587473),(89,9298194909238529433625),(90,1860033377093230611),(97,9372031483413855486157),(102,139650795921569),(111,13422731336),(116,76776124683523669005861064),(118,1008921229187940496),(119,1085498367919587377),(120,1080987618177818652),(121,107598678076772488548032553),(122,557129844091804503893340389404),(133,5223167837897411083458543965442435024818990976220243427377156),(140,986391685037916307),(142,128657491853376),(150,2023550),(158,139103321940125),(159,106390194929469984315006999),(161,68626385329632782282587374795018977339),(162,96718751479049958346686489),(164,2596457951152719667378840056045590),(165,107598678072269438676475945),(166,130869688240410236721250326),(168,1319063),(170,139652943790241),(171,619035913036677177452637946002),(176,596756012393127167191425556505),(178,29319698121923943920222216),(179,84628054382809525573066757),(180,468430990994620441),(183,626473221542612511907197067305),(184,37728936119004548291370736441508450941600226582534),(189,72846340952458739624157318),(190,11843278126312325627942),(191,1013405584475791494),(192,68010194767478374821666956),(194,15033704604),(196,139105066270805),(197,970568567251504534098876243974),(198,1396143374758862870),(199,842268248611397656),(202,1029992711341084874621776502806),(203,9076843046387410583717),(216,9335178526562430001284),(217,1144042962843959422),(219,102815948365981),(224,9335137994166656204987),(232,5132068668962820361938092102787133),(234,11678310565),(235,15436488871),(237,26598766373981395964051476),(248,93998705413530772874706966),(249,1134996176539451420),(251,103916398510108),(255,6936682921528818565260),(260,3800322045598559969312),(280,68915671471426349287440412),(282,576530577801830425),(285,103907741466652),(292,316951038063971032578514092077),(293,841834288809837219203554377733),(294,2596457946921811340120965991735328),(311,4543804501661673148192130451275923),(312,540420573343902236399103891997682659540996),(335,10367646665915360477216),(336,170427658059801),(338,855787295844155546),(341,1148550411701772486),(355,15385138550811373772820),(360,139104060137645),(361,9335137985368012595284),(366,35062317171089653396717588),(369,12013568058),(374,115457138711704185627746351),(375,102762974726248130400165907),(378,8892375604548253098132),(390,12354758543975903794288607894604251078419778853995633529028633),(394,33249297426087129653755926),(396,89070240825411),(399,767547912445664095210085416964),(401,887298196832829572),(402,109412279795844),(403,950348591616016516),(404,1022406185653944452),(406,2535558723118196655833677358931976),(413,11953868503918762827780),(414,11953940561512800755716),(419,8707894637617501847686),(422,3800484189480675491860),(423,1026932878649892996),(424,1026937276696404100),(425,1026937276964839556),(428,179227241021511),(429,1638599),(430,16175005895),(431,1884359),(433,140204578537530),(434,96718677692073663374163993),(445,972891882211803272),(449,15101272263),(455,8458014897930527936529354805551140),(457,940873120095352198416634126396),(458,792319407653467450360950235161),(459,923326993851793540),(462,125906632155284),(463,986377388634980484),(464,1058434982672908420),(466,128657491853447),(468,20771398466877200190775672020326727684),(469,1540287703718469705),(471,842255046887669788),(472,12655042965142352937011),(478,127558450061438),(484,72846488485888830138253452),(485,12987084341976047935520),(489,11678343335),(490,89464311135661042608447524),(491,11806492721257092964381),(492,38689205319392536505483289),(496,1513254010118275088),(497,1513262256791060496),(501,132506252288198),(504,1139541013557887076),(505,2023623),(509,1427417854162196049566013710300546121934905350),(515,119860996235410),(517,2596388616233801565535721243181073),(518,732917329338174459687974780936),(520,131952268255381),(522,12544200349672429617172),(523,11806713414681264373820),(526,1540284404378157081),(527,38386973733882840616214550),(528,8560320693827207323812),(529,76775681939150651088748752),(530,2596462902913208890840510437507104),(542,794796195533383230333928349737),(543,114852675792889670577692701),(564,21104030004188964766253799230400495622),(565,69521536509453887972147228),(573,116562393784466),(576,8486529204579308216345),(577,34712091307185863899253005725818393308889713082374),(580,287233524986002384269429022761),(584,1612345298226061353),(589,170159296342097312103119500359980041125916),(590,96718788372538105765781533),(609,1135030266232471708),(611,1085493419445952713),(620,980480551153464649256701919238),(621,76472860026281199242059837),(622,12913288357932669026334),(624,1139534414541717677),(627,123160269373598),(630,11474424316780132057138),(632,623991301299501634498951888936),(638,940873120095352198417036615709),(640,77078245480485829981479129),(641,68010305578557651431817352),(642,1058469072567173276),(647,1135039056150782017),(648,140203907670214),(659,9408947492308324499622),(662,1053968771944571042),(664,309518561534689005446430736433),(665,6957440968053522941790063686041622),(670,13134568226422339960868),(675,1085493417432350883),(676,10957658747848140128288),(677,76473155304808919395377300),(679,7261734063094273548142895705088070),(680,316950433269028853980017942569),(681,41543364925418944029009601040052035788),(689,5152276789468475225108085965226110),(694,21270224100665007012282921133470302216),(697,77078097884011944036024486),(700,871548477895258300936567914521),(709,1040457422299799716),(724,126941712560545388294848554),(736,14093889002892771704883),(741,1396172513494917161),(742,8892389116999154548900),(758,1135039063399366828),(762,871613163358842760324578975769),(764,102815948243077),(766,4746640986165563165758628195041413),(767,14020102025498287898684),(768,1080987618177818781),(769,1648386740300103726),(776,13023797650400015990792),(777,1080995317913796782),(778,1148555360443547759),(779,76775681921134051944956078),(791,12544339963460102823956),(792,7708083210902230074478297239486505),(801,108505593838441141962948658),(819,36876517584269138064719897),(828,97021019953573890250776605),(829,2596457951153310044273785679749161),(831,1924881752448672614255098183005977527084704378400391954438),(848,9224480053770520772786),(850,68916741670855888258367620),(858,14093884498193632993374),(861,596757225082600549492833452076),(866,140203706269886),(867,193138595286318047908881178633),(874,14352044320389790793794),(875,14499438098204019703812),(877,14647012050793696116740),(879,14794766178158820032578),(880,15089733908562725355524),(881,15089787958356128956422),(883,1139534415078768788),(884,16980598910),(885,3481897),(886,176475777417241),(887,14351918195407746891782),(888,3547417),(889,2398346977998698446873),(890,1008895386972848156),(892,423385098378166297),(893,3350797),(894,15385134060406556999730),(895,14462598659850004201478),(896,102815948316805),(897,14794640053176776130566),(898,15938536382617843548210),(899,71333523232275341860118673),(901,3481929),(902,1040457422232682694),(905,3449113),(907,29231460167190159382762964010533700987573367930886),(908,1053962173263740972),(909,65893984287358909412515987),(910,68010231660983016593006739),(911,31240651152300351843461196176707133574),(913,193138594917351632440735694852),(915,3547421),(916,3481959),(917,9298244510967307911292),(918,32644834516288611965018150),(919,544750443698950702801200111644),(923,849258000516264611672729632809),(924,15503892681),(926,3547433),(927,1080987614016184381),(929,3350827),(930,3416365),(931,2535558722512516134796365530431500),(932,3547437),(933,193133457167108237248782532614),(934,11252811141231138619396),(935,15504023768),(937,3449143),(940,3547447),(941,3383611),(942,3416379),(944,572010483352559641),(945,89070240825423),(950,3547457),(951,14499618272979467206722),(953,3252549),(956,193138594917351635189179219972),(959,3449161),(960,3514711),(961,1720444883153985595),(963,631424986791640940076630130822),(965,14610298737421724516418),(966,309511609325692414002767011862),(967,900808995714924616),(968,15053020595190753755202),(973,103064505173339140929011732),(974,3449173),(976,14462814860124271362078),(978,3383639),(980,1589822351414444054),(982,774708206148550700),(984,534980375342558108005023515616144156803092),(987,89070240825384),(988,2555821323262962247516906628186118),(992,3514721),(993,1144003375592931454),(996,3416421),(997,3449189),(998,119686534126683053747281926),(1001,13208364209916567371817),(1003,3449191),(1004,1026909785281298532),(1007,729668911339962396),(1010,1860043275113930777),(1011,1035916984536039526),(1012,954852191243370580),(1013,13540261456164526620678),(1015,89070240825408),(1016,302088503152126530166981017620),(1017,89070240825368),(1018,1134996176338190460),(1019,1008895386771816544),(1020,139104127590618),(1021,1139541013557887020),(1022,1139548159779242141),(1023,66498779121444518171295876),(1024,1053962173800874068),(1025,1445712109395845145),(1027,2596457951153752739106110197735453),(1028,66801232054392092378579076),(1030,89464347903039054343880729),(1031,1139540462795399294),(1033,557129844091804505550192017555),(1034,990909029164671124),(1040,15503917257),(1042,15237587135463569604670),(1046,96718788228421268221042729),(1047,115759333137980367848308761),(1048,1261061223924047892),(1051,31133566376630258487336996),(1052,7859155233203050152083),(1053,1067470223769706644),(1057,1053959424954695720),(1059,9224480051571094864050),(1081,8744603465536419225748),(1094,66801010702470958015553683),(1109,65893984296366659362726035),(1112,69823915664425224804401286),(1120,9297996777242667491372),(1123,68917073599646573250576412),(1126,38388006895683748948836377),(1135,1032479775274921298433713315860),(1136,11806488233050628390960),(1137,114852675792886373519163437),(1139,139104127500461),(1141,842263293224878108),(1151,19275895277162757218576431334256312361),(1160,1130524467246309524),(1161,13904122818233013486354436),(1163,85838345315541998721253396),(1165,103366038691861),(1167,89464237222574612355031048),(1169,19647258443763689013379097),(1171,19647258443763689013354521),(1173,2398342466702019895321),(1177,51509167028037773176499104751672229892),(1186,8117414164280441520261),(1188,8560320691627378376852),(1190,1026932878649893029),(1192,1139539363417989148),(1194,9298212976966775767068),(1198,89767022219441209998868516),(1220,1031445275242807497),(1222,12618969115634038218783),(1223,170432557203481),(1224,170430946590758),(1225,13208395738412560998441),(1226,1148550411634647238),(1227,3383655),(1228,1080987617238163514),(1229,114852675792886373586272315),(1230,1139548160517742805),(1231,2150158270771006118228631549427716),(1232,96716463925156081484242976),(1233,12819316881),(1234,9224480046622621474994),(1235,1139540463466602721),(1236,3416405),(1237,140203303641289),(1238,2596457951152867254853227287904276),(1239,1148555360443678879),(1240,1148555360108077215),(1241,3481957),(1242,954873085386924164),(1243,846844688031185754536389525529),(1244,1053968771944571045),(1245,125355869642899),(1246,3383607),(1247,2629943),(1248,15638257688),(1249,255035295425023582961746124832),(1250,2941285),(1251,35062907538965853551042601),(1252,8892344075504718184593),(1254,3416445),(1255,3121473),(1256,309521885637894506920878243865),(1257,14056995480657270898720),(1258,13134568225872584286281),(1259,584378427639960483573290868876),(1260,12544308438262509412372),(1261,3137879),(1262,9224227824150619857043),(1263,1085493419445690532),(1264,96718677692073663508480025),(1265,871548477895258300936769241117),(1266,1085495068914892973),(1267,102765963206874462404886548),(1268,959370086669648029),(1269,16175079625),(1270,2596457951153752743608609910784050),(1271,465517444485211665817465389188),(1272,4722938491703529005094),(1273,12618969115634440847385),(1274,72846340952459289380028561),(1275,1139548160047677613),(1276,106390195064580722184093728),(1277,2548009),(1278,170428463464473),(1279,959364587500781715),(1280,1139545960823275707),(1281,3383679),(1283,12544308434413077864468),(1285,4888526236156368524870305942093964),(1286,21270000932261458185364615987217014804),(1287,1396172512689463321),(1288,2150158270771006118235229424582662),(1289,13208364209916567396393),(1290,2596457949340068839245044148207648),(1291,38689205319407381455831065),(1292,135256105328856),(1293,1004422574141300882),(1294,574473094970082794893887996036),(1295,4722659249834732814361),(1296,2547993),(1297,990912329042010260),(1298,1139548158973935773),(1299,139102516633757),(1300,15347983837391013412896),(1301,89070979162196),(1302,8302007727800892760212),(1303,1139548160852983981),(1304,17114661080),(1305,7379472288206509449257),(1306,127008962281581),(1307,105015240040582),(1308,193138595101796555179694358532),(1309,1139531664620732460),(1310,631423777755086811763161129138),(1311,8560320698775009566884),(1313,170432825614358),(1314,9335178533708785746077),(1315,114852675792886372512530491),(1316,1085496718316232877),(1318,102763306790159455309414420),(1319,140204713017564),(1321,1139538264443338925),(1322,846774598091694228),(1323,139099832082580),(1324,1062977070912282820),(1325,619026846056096037842839535750),(1326,114852675801898521180602428),(1327,255045572327589054522597621764),(1328,1022438076189417620),(1329,135256105222345),(1331,10921215642206197907497),(1332,138001259675772),(1333,1135036313747824852),(1334,127008090259540),(1335,139104126533696),(1336,1148522920890466438),(1337,9298167914030587977789),(1338,9297996750854388424749),(1339,1126004372998037658),(1340,812119194395164532798566768648),(1343,28413003757213521795006484),(1344,14020102025497213894707),(1345,188022797279257),(1349,99135754527523827993837585),(1350,1540282755513491478),(1351,1139543212715188412),(1352,114852675801898521180471356),(1353,1085496718383685828),(1354,15237474531175945519142),(1355,990912329042010308),(1356,132506655170733),(1357,9408965512754617917659),(1358,9076883580983483097286),(1359,9335137999664885596368),(1361,9408979020804519690448),(1362,250090486997119167457579499545),(1363,797232802361991302),(1364,1139531116745236628),(1366,1139543212379906244),(1367,30528955996465789566951449),(1368,10920936402532599889928),(1369,10920936417926232481828),(1370,63145550654552837226653139162414678052),(1371,20804157447),(1372,8302007727799416422557),(1373,1396172513494843433),(1374,63145550647122476612680803369643114532),(1375,2629913),(1377,3514649),(1378,71334187369106840803901597),(1379,3800452665932551536681),(1380,89464347790447414392070149),(1381,69218973125754596944412806),(1382,84627943648301887787311124),(1383,135255299915977),(1384,135255299989705),(1385,138004079059145),(1386,69288362297324820596267217313528881188),(1387,12544240882069075992596),(1388,96718788507646094452580393),(1389,84628386424216046014742548),(1390,16576921702),(1391,2924841),(1393,95118762942611),(1394,96718788228421268288020505),(1395,96718788228421268220911641),(1396,31435871632025957303656456),(1397,16175128792),(1398,1031427680707649684),(1399,3449129),(1400,2596405940442843567584320935952392),(1401,9335106466769972928608),(1402,8117414157133615825029),(1403,140203907670232),(1404,35062833729470457507553316),(1405,12138353934861957513224),(1406,2596366326361586435410575623372808),(1407,1004422576154566802),(1408,20771155045767958898774253527713890312),(1409,102815948374164),(1410,8449455560355388473408),(1411,114852675792886372848066589),(1412,2941225),(1413,2109588490735310581555671108599816),(1414,11474271148208413655048),(1415,131403183644834),(1416,6287861437478485036451390524882948),(1417,257519941175116337092313530436),(1419,9408924972660920434886),(1420,314474552489441271389002104857),(1421,15975348768584749072420),(1425,1540279456777158678),(1426,1032480683002335215376782622780),(1427,1008916273667153945),(1428,14020102025498220863548),(1430,14093889002893778599998),(1431,9408924974308643963053),(1432,11474951231339800313894),(1433,9408924972109620912304),(1434,1085498365838729361),(1435,56825896815999337094086801),(1436,114852675792886372445421597),(1437,8154447273364238590130),(1438,8560226109437798056007),(1439,9298226489421435977940),(1440,114856697196610189892943964),(1441,626473226154834541713504747720),(1442,1148553160682168510),(1444,314468810017930061360973086726),(1445,8892375604548789969060),(1446,1085498366912733360),(1447,1148553161084854462),(1448,562187348620351752458955774320797610082386),(1449,1071986469458567338),(1451,1148553159742546110),(1452,8080475629690918437011),(1453,8744815141316982169778),(1454,9224227824150619988131),(1455,1085464828586475654),(1456,8449410519962276364451),(1457,72846451448269549845381283),(1458,1148555360442638431),(1459,38388006981259838450270240),(1460,2576128492272046993798200480104454),(1461,63145226135999178799854289615189409812),(1462,13208364209916567396390),(1463,114852565071885135562375219),(1464,3578961117264740745241),(1465,837764099160416317),(1466,2810167),(1467,70126147164364328548991108),(1469,1261056276323049492),(1470,74659729681894429093560452),(1472,135254427377704),(1473,38690238323562511285649468),(1474,1612345298226061350),(1478,1139543211641372845),(1479,1071983720075436198),(1482,139105066909720),(1483,13208332683067894841382),(1485,188031454322713),(1486,1612345298226036777),(1487,30830265051100522454581254),(1488,628947897750370604595241828550),(1489,129757876101284),(1490,102762974748764479068282905),(1492,118780098020886115820675078),(1493,2048768509300306193827614299308036),(1494,29319919496382319014625300),(1496,1008892082800304153),(1498,9076843046387410583663),(1500,15571026046),(1501,254443782598804386995916655380211666936254822057410576),(1502,139104999932061),(1503,96718788507646094385324057),(1504,1139539913710731452),(1505,128657491853352),(1506,12544763315019013718036),(1509,102762974739760578751537172),(1510,84628312650750550461325332),(1511,2398346977998698422297),(1513,990910679573217413),(1514,75566940325728392431321220),(1515,107599010100150317097525289),(1516,139100904849436),(1517,139100905013276),(1518,1261056276323049479),(1522,84628054292737532555853841),(1523,837758601670074426),(1524,14462819353826145992710),(1525,1148555360443678783),(1526,1139541008322428956),(1527,1540287703114391577),(1528,131957100593356),(1529,386269332112014665571836854288),(1530,72539460291987127899766800),(1531,8892344075504718553248),(1532,139104127500352),(1533,139105066909760),(1534,1139548160853319900),(1535,9335183033460592312404),(1536,170428261982233),(1537,71334740861516989100040349),(1538,10920940892388331905032),(1541,6287740115727709995855576563843076),(1542,9335183037309419749416),(1544,425883413369146834369548369936),(1545,12544308438262711230531),(1546,1008910226822627356),(1547,131954079268892),(1548,628911625031406149845175746576),(1549,96718788228420167501291537),(1550,554629177676250378731163729936),(1551,623997344674162589130818617468),(1552,3800484189480675475481),(1553,102762974726249779869425732),(1554,8782540876508037190136792321564680),(1555,262472608284849956899566780422),(1557,89070979162191),(1558,1148553161084854494),(1560,188022394626055),(1561,33249297426094277888909337),(1562,959364588775964829),(1564,20771662175345689708212642909652328473),(1566,102763306790157805840179220),(1567,41543364920463858403387307941611061410),(1568,19275915537287626663686616996913905672),(1569,71782125306129033434434345598039244868),(1570,140203102314697),(1571,589386341560348899265717274439045479604230),(1572,9408924974860010389679),(1573,2924855),(1574,84627943648315082530856985),(1575,124826276785102731377909822),(1576,76776124724033519018672156),(1577,1396242332483207209),(1578,1085495068914458787),(1579,2048741269480400219812491260272662),(1580,1085495068914647213),(1581,2352977417163207235203741757112328),(1583,1044962122311188642),(1584,26598655598941361531961352),(1585,487338852667256153535083375946199657160712),(1586,1135039056150536257),(1588,59489240989777104305813159375188410409),(1589,1022435876964696212),(1590,70126147119328882098208916),(1591,1148557008368713906),(1592,1769950940862922756),(1593,31240779557235926670395968193247856532248187682820),(1594,84628054184646193965113349),(1595,9408852907919050186912),(1596,12013912231),(1597,8892344072205713907872),(1598,1139543212447015100),(1599,2941239),(1600,33249297426078882578448425),(1601,72846340934460285912645768),(1602,316951037252314309278749409321),(1603,15034122329),(1604,11806492721257092972575),(1605,103366039601189),(1606,1139548159779446972),(1607,96718788498638895332065325),(1608,1139543212245614718),(1609,12581075792630986752020),(1611,17114816570),(1612,1053966022695624867),(1613,1148553159808393279),(1614,32644797613773472538140713),(1615,135256105296073),(1616,871548477895258300936769216537),(1617,2596366326361660276430065990025224),(1618,135256105197769),(1620,10330505461644010897416),(1621,154485544861718),(1623,96718788372538105631416337),(1624,1148553160010981566),(1625,32734835854152893439095506549613412412),(1626,118788399055721483940708356),(1627,1144039656389091391),(1628,14093884496543492874302),(1629,8302007727798409789597),(1630,1393944954803470532306562123364968728857985028),(1631,31434358922440823179231240),(1632,1013428677710069917),(1633,1540279455770370070),(1635,1139541012483776675),(1636,12819161250),(1637,15385107025613780361236),(1638,9408965512754818957487),(1640,66498890031626627358703748),(1642,2329489014506730290142142308689471067226926271738367164422),(1644,139104999669853),(1645,139100973129882),(1648,631424986976067842369496899746),(1651,702614872546091032),(1652,8080529691580627828893),(1653,123160269373631),(1654,77078245480485829914345663),(1655,9408965512754617909466),(1656,84628386437713650757320721),(1657,6490925727432602161681675885813788),(1658,107598235323386772274577444),(1659,107598235323386772274618404),(1660,66497819940297229112336524),(1661,871548476862218111511356252177),(1662,619044377214708616912591798437),(1663,96718788498638895332040745),(1664,1112518865903722660),(1665,107598678076772488548261924),(1667,1139543212648267964),(1668,56629748113433),(1669,75566534542408513138040986),(1670,126457259827301),(1671,14020592919508079575100),(1672,68915708495540880294445188),(1673,1144051755916443772),(1674,1860113094102368297),(1675,66499000599488434414002316),(1676,89464237222574612355031065),(1677,1085498367650930864),(1678,68010194893609954538946708),(1679,9335065914577821614165),(1680,1035937872303824921),(1681,139104999809212),(1682,140204712763580),(1683,1080989268317118505),(1684,1080973868644245529),(1685,131956832239721),(1686,75566755957381139312214060),(1687,959364588775956637),(1688,9335047913369357680668),(1689,14093889002893778624574),(1691,1139527816330846334),(1692,8265145767598100816027),(1694,139654083911805),(1695,70730204146716229030150216),(1696,125358553669749),(1697,8117540287063193190533),(1698,9408924974859943542985),(1699,9224480048271284650147),(1700,1148557008570065101),(1701,1053968771273293926),(1702,8634058123378244501636),(1703,1053962173263945860),(1704,1053968221517553861),(1705,1053965472738410592),(1706,76776124651994072762384510),(1707,67707963312574717930692756),(1708,631425288764845945698136006820),(1709,846774598091571333),(1710,9408947492308190380210),(1713,628950013407461923093472321662),(1714,1148557009711120574),(1716,132506520846462),(1717,128657491853336),(1718,343041848540524302536541294800240064397445),(1719,9408695264887715373203),(1720,9408924972109150945425),(1721,140204578537635),(1722,75566940483363176556175494),(1723,9335137994716479037604),(1724,3813556047655863219273580453986451),(1725,76776124651994073097543806),(1728,596758432495665540243569868934),(1731,126035018222853264996188210),(1732,1540279455770124307),(1733,13134644787066249257001),(1735,8634058127776761315525),(1737,68916741670855888258506900),(1739,125905155538984),(1740,470474041341850402655652970643),(1741,274854729019115365489818542119),(1742,881448370657337264749968433157),(1743,1044962120431427623),(1746,1026932878649893005),(1747,38388006981253791136333853),(1749,127008962674888),(1750,139104396026044),(1754,76473450488741795987030100),(1756,93998484003065591866474546),(1757,9372085532107076313286),(1759,193138595286295528811232624644),(1760,96718788498656487719551005),(1761,23021148760014644191595623666231735954231065100420),(1762,126034796807880085240053796),(1763,96718788372538105765666845),(1765,314474553190449071387222319136),(1766,1062978720246833316),(1767,8560329690579423494292),(1768,5132068667451183481089886615126172),(1770,1139539363417530432),(1772,9335119983066211524672),(1774,792358096674179757583542591512),(1775,1139543211641512124),(1776,139104395436056),(1777,89464237222583958203867144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c44789271191 0x2469f41d985b2 0x1a14270822d8022 0x1a5469688c90d06) (w 0x704493801689ab 0x177c11644e989aa 0x1ff43588d070d0a 0x764274888f096a)) (q (w 0x76620481c1002e 0x76415882b309a9 0x840b081c1002e 0x18c00080730812) (w 0x1da44d088d68043 0xb940b58c4d0e26 0xb5c00b889d02c3 0x1fe20ecc2d9059a))) (q (q (w 0x8b635586ad0942 0x1a146c744d58d0e 0x27dc4d385590d06 0x13a62f381bd09c2) (w 0x1ff435886850ff1 0x13a40b0889d096a 0x10240ec84d5002e 0x1a1c09e81d082c3)) (q (w 0x179438c41d18562 0x1ff45e086b10d0a 0x5c5b982b3096a 0x76615884e903a2) (w 0x76407481611279 0x1cc01086b30812 0x3442010c0630002 0x55c002800f016e)))) (q (q (q (w 0x17bc2d88273055a 0x5860dd801480c7 0x401089eb10f9 0x55c06e887283b3) (w 0x18c2eb80110012 0x1aac69184a104e6 0x1a1c09e82cd0d5a 0x4f60b5820881bb)) (q (w 0x2aec3a883f70df9 0x197c4be851704d2 0x4231882112ee 0x37400b82e50cfa) (w 0x401089eb0812 0x249c46b40dd80e6 0xb3416c8017113a 0x1ff45b9422d845a))) (q (q (w 0x294c11682b103a2 0x2b4456985970c8e 0x840ec89eb01ba 0x218c010c00100e6) (w 0x74601088ba81bb 0x1e8c0ecc6f116f5 0x197c0b580c7178a 0x1ff2116c33108b6)) (q (w 0x135625a82d9181a 0x27ac456822d116d 0x74426a888301ba 0x8b6010800100e6) (w 0x2bac45c82690fe1 0x135444180c7045a 0x5c22d83310cfa 0x7444f581c1115a))))) (q (q (q (q (w 0x22dc00080730812 0x3a2010c0dd0042 0x1cc01081d113d6 0x600086b30812) (w 0x14b2010c1630315 0xb643fe40738b5a 0x62e231882081bb 0x5ac0638c9315ad)) (q (w 0x178416841d188b6 0x17a42ea8008845b 0x2fba168c55516ee 0x23aa26ac9fd16ea) (w 0x266446b44e9837a 0x23ba29ac2c1056e 0x180446b453788d6 0x2f345e58bba8a87))) (q (q (w 0x5ac06380fa8a9b 0x157e63882928ab3 0xf4a20dc63d0835 0xf0c6d242438486) (w 0xd761c1835c87a7 0x1caa1c1c2751a5d 0x199429345758bb2 0x167e3328b448a4f)) (q (w 0x2bca2d0c6611ac9 0x1b2c69945a3895a 0x179616a89448ba7 0x1c6a2f3c6810d59) (w 0xfc5cf45e9859e 0x182e167871c8bd7 0x3472353c2b5179d 0x9ec6cc46d38956)))) (q (q (q (w 0x1b762c08a128db3 0xb4a372c65f1b39 0x1b446e042d3944e 0x20616d80808e13) (w 0x158a16dc2cf1025 0x15fc3964563836e 0x92636682488e33 0x201a38dc2cf1af1)) (q (w 0xc845d5471d8da2 0x1cae17989f08e43 0x2ad2072c0e502c9 0x1b4412641658cb6) (w 0x1cb632f8ad4849b 0x1cba398c2eb12e5 0x15fc196472f85aa 0x8e19a8022865b))) (q (q (w 0x311a2b6c4530ad9 0xb0466a47778b0a 0x39622980e48efb 0x1cba396c4570e59) (w 0x1134196472f823e 0x8e0628022865b 0x120a2b6c6cf0ad9 0x9443be44838d96)) (q (w 0x5c6228817084a3 0xa4a3bec1fd02ad 0x4c5ea47898c76 0x2e423d47978012) (w 0x15c02885ea88f7 0x1f862278b2301fe 0x26f450185c113f9 0x1fc665585588b83)))))) (q (q (q (q (q (w 0x16e62dc81a10a59 0xf601f803d0ac9 0x1fca01fc5810cf5 0x28ba33dc0db01a6) (w 0x12645a4480785ae 0x95412444998d3e 0x35ac64c8a968493 0x93c63d8b63069e)) (q (w 0xbac18988e102be 0x14a45da48138d9a 0x21ec35b86630b1a 0x204c3b2843d1406) (w 0xd744f5886f0b0a 0xa1c43082c310fa 0x36406d867b0512 0x219422f86710d9a))) (q (q (w 0x218c17588790492 0x2c0c2a888668cf7 0x196c2198d9308fe 0x126438b481390f2) (w 0xd5c3ea8c85139a 0x10046b5859d0922 0x57c12d86d31026 0x10f456c831311c2)) (q (w 0x1b34438886b103e 0x219432d84eb0ce2 0x21bc2c282eb0492 0x6ec3f9449990f2) (w 0x100c158828d036a 0x21ec40984990cae 0x19ec43e89eb15d6 0x218c43c824910ca)))) (q (q (q (w 0x126622f86cd05d6 0xb04433839d10c9 0x5f467f459d856e 0x72c2c189e510ca) (w 0x19b443d864706ae 0x27ac2c9886f0e9e 0x218c22f849910fa 0x120a0bec6cd05d6)) (q (w 0x27346578c8915b2 0x1b3440e88170eda 0x207c24cc5d30907 0x19ee175887110d6) (w 0x1c5e25c84a70bd1 0x6ec3f9881384de 0xadc43382731606 0x36416a83830cf6))) (q (q (w 0x9246d3886510c2 0x19ee43b82eb0cb6 0x2aec2ff8a3510f5 0x1d943b389bd139a) (w 0x124c6d387090c6a 0x36414488610586 0x205e36682eb10c6 0x33fc3b28a030ba5)) (q (w 0x213636682eb1057 0xbd401a84d10e55 0x21ec0e5884d10ca 0x1cae2c988770d9a) (w 0x1cac54c882b10c9 0x19ec43c881710fa 0x218c366817d10ee 0xf04218417d85d6))))) (q (q (q (q (w 0x1ab4358864f172a 0x5bc4e0887a8cf7 0x152c43c472b85d6 0x2194324866d0e56) (w 0xa1c16b86e71222 0x218c22f84ad0cf6 0x21ba2a5c17d10fe 0x21ac40f846102e2)) (q (w 0x1dac3e0876510e2 0x219c3438a2e82e3 0x37746e3849d10ca 0x10f224ecde110c2) (w 0x5c4575887b0b02 0x21f46f08861093a 0x21fc175886310f2 0x152c43b86cf02fa))) (q (q (w 0x34040b8866c887b 0x176424e8861050a 0x21f46f085931b5a 0x152c43b86cf087a) (w 0x218c175817d10fe 0x13b455d417190ea 0x40b8417d8a2e 0x28643228bfc82e3)) (q (w 0x1a446a88430887b 0x2e8a24ec64f0d1e 0x2e842b881970b56 0x10f6256843c89db) (w 0xc8a2a5c5f71a35 0xf0411140338066 0x1732111c3d3069e 0x44b245238a46)))) (q (q (q (w 0x19ee0db8a2a8b9b 0x26f42e08d9f052d 0x195414646e781ce 0x70c44a857705aa) (w 0x3fc0f380bd02d6 0x1b9c387873301fa 0x34244b186630b1a 0x15c1ae844901ce)) (q (w 0x34244b1472b85d6 0x1de2415caeb102f 0x14fc0b18175066a 0x1ccc3e380ff03ce) (w 0x65c37385150e1e 0x258c05686630b1a 0x6d40738d090fd2 0x20ac224872b0376))) (q (q (w 0x16141758249119e 0xd7402b86cd0cb6 0x24d44b389611166 0x17340008943122a) (w 0xb546e7472b82e2 0x3fc05e816b112a 0x1634373870f01fa 0x11240738d0912c6)) (q (w 0xbac459805706ba 0x1b340d688cf1056 0x24d44b389611166 0x6940b885cd0002) (w 0x171c61c472b8e56 0x24d2415c65b0582 0x39c2b6484d9a12 0x1334298456d85d6))))))) (q (q (q (q (q (q (w 0x2c645b38af10d6e 0x196c33886cd0906 0x15b2241c2eb02f2 0x257c02b89670ce2) (w 0x38426683a88a63 0x1b346518b1916ce 0xea617581790cb6 0x449a85311165)) (q (w 0x372a266c1710e56 0x300a298c65b0582 0x2c62395c3e70bc6 0xf3c619486d89a2) (w 0x6ec193487387a2 0x34240b848938806 0x2b642348b2c9197 0x1a7459484699836))) (q (q (w 0x1d4c4e687651032 0x39c0428751137a 0x232c487883d05d6 0x5c432d86710d9a) (w 0x23b622f8aea9197 0xbac07384551945 0x15c366816b11e3 0x57c16a813891f3)) (q (w 0x92465183d311aa 0x12bc17580e70872 0x1b34690889b01b2 0x305c1e98138924f) (w 0x12bc0af82490872 0x227447882eb01b2 0x249c47680570d9a 0x23c647c805708be)))) (q (q (q (w 0x253c490848312d9 0x2154241492790a2 0x120e4b7892512a6 0x30745a483fd0881) (w 0x2b6434e8b290b8a 0x1d94402816302ea 0x1b9c65185331092 0x1b3417580e70ada)) (q (w 0x163422a865b0ce2 0x15c2c289270906 0x120e2b6891887fb 0x21444a783a912d9) (w 0xe0c32a8c5e8753 0x23442c680d9051a 0x15b44b78897182a 0x6b40d781a90752))) (q (q (w 0x115424183fd034a 0x19c41ad88f911e2 0x330444e41af80ae 0x5c40d784cc8753) (w 0x126449b41af9196 0x20f4175893d11da 0x6bc49d8931121e 0x31ca0d7c4cd1196)) (q (w 0x13402987650f4a 0x17142df81cd039e 0x2d9c0b48ca30626 0x1154073835705d6) (w 0x196c36688271152 0xff628b857f10e6 0xcac1ed84c91625 0x10e4289850d07ea))))) (q (q (q (q (w 0xd5c06c84af1982 0x5ac22f888308aa 0x22b42bf83fd02be 0x22d40bc83fc8907) (w 0x12661758da687fb 0x107e17580e7083d 0x120c45683fd02e1 0x100c00d43fd82e2)) (q (w 0x22e447688ba8907 0x22d426888cc8a67 0x5c41fe85330dcf 0xc8a0d7c1af099a) (w 0xff62188bd301a2 0x6dc61a88931981 0x9cc41f88c9111e 0x23b429a889c90e7))) (q (q (w 0x117c4398d0908d6 0x14d616182c10562 0x223c44b80570ad9 0x6ec40987f69127) (w 0x27a406c8a73036e 0xa5a465c2b104e6 0x15b40f883d903ba 0x114c17580e7119b)) (q (w 0x14d444988cb09a2 0x14d616186710d9a 0x5c2478cbd319a1 0xadc00b84cd0a6a) (w 0x56c4464535835e 0x20e422f80431aae 0x6c20181131b26 0xac444183af11d6)))) (q (q (q (w 0x27ca1d7c2c30582 0xeba41cc1f113b6 0x6bc15b80170a6a 0x39c65141af899a) (w 0x25d44768976875f 0x14d649c81711a12 0x19c429a856d12d5 0x14d649c817100ae)) (q (w 0x22da446ccc313f9 0x6be0d784cd0a6a 0x260a14fc29f01fd 0x24fc684897f11da) (w 0x15b40f8898e8a6b 0x39c29a89710d9e 0x1154266805705d6 0x22f40d7893f02e2))) (q (q (w 0x178c31641af835e 0x35e06b8138899b 0xc4a1fec3fd0865 0x28ac1ce45358eca) (w 0x205c49a48f9836e 0x22ca40bcdab0002 0x5c440b89278002 0x5ac29a4817835e)) (q (w 0x24be684897c8a6b 0x13a44514945927a 0x25664a288ba89d3 0x109c217849d0cb1) (w 0x9cc0de839d0aae 0x17dc1ad8570884f 0xc443b28a030d6e 0x1b3446b82eb04aa)))))) (q (q (q (q (q (w 0x162429084270ce2 0x256445d845f0cc6 0x95440188e0893b 0x5ac57e480385d6) (w 0x348444d80e700ae 0x1b3412a88031276 0x235468488c89007 0x1e9444648039006)) (q (w 0xc4c3b2888d937a 0x1154073835702d6 0x22b445c888305d6 0x19244f28cc11006) (w 0x23b42c98a190c8e 0x127622f86cd093a 0x221455c835b032d 0x198c2c48521084e))) (q (q (w 0x3424274442788be 0x117c439842708d6 0x127416082c30562 0x109e40b81af02e2) (w 0x19244f28cc11005 0x117c2c98a190c8e 0x32ea24ec2b7128a 0x2efc46b889d037a)) (q (w 0x23b40a1876519fe 0x127433185890a42 0xb9422f86710d9a 0x220c3b28ae6893b) (w 0x19244fe8cc1137a 0x22ec134845f1432 0x5c17286cd093a 0x205c0d78171084e)))) (q (q (q (w 0x1276073888c884f 0xb0c18988250ec9 0x13a633886cd02d6 0x16ac32c86911aa1) (w 0x24dc684896c8c8f 0x1d643c089f29007 0x134465c881d1036 0x206e17586711006)) (q (w 0x155c21082790c8d 0x15c40cb8c5f0aaa 0x191e33185890a42 0x13c6175881b09e1) (w 0x206e1ad86470892 0xadc172886d1005 0x514679828c904b 0x1adc216881d0eda))) (q (q (w 0x17dc2ab819f09d2 0x15c42bb819718be 0x209433185890a42 0x5c17282b70dce) (w 0x6bc0b8835b1036 0x109c40b86710d9a 0x11542298936833f 0x67c3a784f109d3)) (q (w 0x67e21381af02e2 0x109e26888391971 0x162429088ed09d9 0xd6c684897f0cc6) (w 0x5c435988bd127e 0x67c0008967035e 0x13c6684893e89db 0x70c17580e718c1))))) (q (q (q (q (w 0x198c2c485210aee 0x11740bc84f112fe 0x25c41ad893f00ae 0x5c40cf84ed035e) (w 0xf8a0cfc19f117a 0x27a20d7c6ef0f26 0x11b424d44ed8596 0x29745488bbf165a)) (q (w 0x1d9440c829d1652 0x26f43a9875d139a 0x196c33886cd0ea2 0x26b224dc2b705ca) (w 0x211a1fcc48507f2 0x170c3c846b78d1e 0x9cc27648178b92 0x206e370881689db))) (q (q (w 0x2d0c2ef85cf1085 0x22ec22f84ad133a 0x7044b24825916a 0x7042328a6c8383) (w 0x22cc49a8d0912c6 0x239c03141c18002 0x348c35586ad094a 0x1a1c16681c1144e)) (q (w 0x39c12a829e9073 0x1fec367878f00ae 0x440048bc30026 0x2ec42e784a50b46) (w 0xb4c69186ab0d5a 0xb3464684e91072 0x7060e084090d0e 0xeba14fc6cf12dd)))) (q (q (q (w 0x177c40042d3856a 0x20e634186850d62 0x152612a8549123d 0x1384517868317fd) (w 0xb6441c44e185ae 0x5ac44a8d3101ba 0x138446782b30a92 0x4459896100ae)) (q (w 0x24d2270c4eb0b9a 0x8d44af48398002 0x44af48438002 0x138442186cf108f) (w 0x193c66044e19072 0x290a06ec45f01ba 0x342444d4839937a 0x5ac5868a429087))) (q (q (w 0x227402b845501ce 0xb5c5c648739176 0x1bcc12a88d4911b 0x210c0b582b51a12) (w 0x2f0c1438dde91c3 0x209434186851222 0x21cc476888d11c2 0x13ac22f84ad01ba)) (q (w 0x8d44b748e189c2 0x25164708911853e 0x19f45d882d31125 0x354a169c05709d2) (w 0x1ac434285df0ada 0x12ec16c8a251a0e 0x28bc34185a29127 0x152446882d7111a)))))))) (q (q (q (q (q (q (q (w 0x1b3c4b58897056a 0x15c4498bb105a6 0xacc18942d38cfa 0x11fc3b6888d1146) (w 0x13443c18425103a 0xb4c45a81790d9e 0x19f447084e9128a 0x1a9c44742d389c2)) (q (w 0x2234519442581ba 0x24da212c4ad084a 0x22b449e84250ec2 0x1e0a169c4e105a6) (w 0xb4c00b4425905e 0xbac0cf81710382 0x1acc6dd892e8383 0x36b449e8dad06b6))) (q (q (w 0x36b445d42d3859a 0x24f2169c2d3059a 0x13862e680dd10e6 0x3a421ec45f0879) (w 0x2444074c6b309c2 0xebe5d883ae89c3 0x1d8644b892b11a1 0x26f462789311621)) (q (w 0x1d9402b80510096 0x1d843678145075e 0x36b415882d705b2 0x3a607484e909c2) (w 0x10a46a8868517f9 0x198c5758aad153a 0x3a445d41458b26 0x10f421288b4875f)))) (q (q (q (w 0x22cc1d78dad0562 0xb4c00b80e90002 0xbac0cf81710382 0x67e2d882ac81d3) (w 0x7c44fe83b113e5 0xb4e17580e70383 0x17321d7c2e50849 0x22121d8c0e913d6)) (q (w 0x25da212c2cb0592 0x3a44f589830a62 0x3a44f5816b11ae 0xb2c44e82c902e2) (w 0x22ea21ec0e913d6 0x27ac4c189770492 0x10f400b82e501d2 0x6a40fa827089c3))) (q (q (w 0x3e20fac33b0a7e 0x12c63a80c50876 0xbb428b86b903ea 0x3a41b0897d1a56) (w 0x2154492867d05ca 0x280c3ad816b12ee 0x1c4c3b387c90eca 0x22ec0b88bbf0ed2)) (q (w 0xa1c530814281f3 0x19f423186630b22 0x1e2c3a1877101f2 0x171423f87910daa) (w 0x2ca434e8a911672 0x196c3b28767139a 0x254c60b8977177e 0x19f42708983124a))))) (q (q (q (q (w 0xac421e801705ca 0x3a44f5850f0812 0xa2c51f40f982e2 0x165c4c484390ca6) (w 0xa1c63641438686 0x3e4142859708c6 0x235a07cc3b101d2 0x25f445d889d027a)) (q (w 0xb3416b89eb002e 0x3e439c817101ba 0x259a07cc3b101d2 0xb5444a413d8002) (w 0x20ac17588cf1b4e 0x44b0895f1166 0x3e409e86711a82 0x126c52141f582e2))) (q (q (w 0x2344164801704d2 0x25ac07382eb0492 0x9c60b88919128e 0x196c41584991109) (w 0x32dc436428b8ce2 0xb2414542e58d66 0xebc00b428b8596 0x1b9c13882e50516)) (q (w 0x3e420482b102e2 0x107c4b841f583ea 0x3e415881f504e3 0x107c4af41f582e2) (w 0x3e415881710002 0x273454089fc8517 0xc443b28767137a 0x234423f825505d6)))) (q (q (q (w 0x22d44b78c590286 0x165c07c82b102e2 0x3a41a184610d9a 0x7d41588171083e) (w 0x107c0b841438516 0x3e4158814312e2 0xebc3b088b48287 0xb3416b82d9002e)) (q (w 0x50c07c82b102e2 0x211c26888cc81f3 0xbac07383b1190e 0x1b3433880011166) (w 0x227209ec171027a 0xa5c30089bd0a6a 0x72c17580e711ae 0x19c44be8977007e))) (q (q (w 0x126c4fe403f8a1e 0x24944a9897704d2 0x5c401f801705d6 0xfe4c188bb09d6) (w 0x16a0a1c73f1305 0x1040518acb01b6 0x165c1a1837f06f2 0xd7c0a1803f0083)) (q (w 0x27ac09e84610812 0x366a01fc0e901f2 0x17044e682971672 0x1d9c2e285bf137a) (w 0x5ac1898b670eca 0x50e32d82eb01ce 0x100c55c838302c1 0x235c0a183a9113a)))))) (q (q (q (q (q (w 0x24944bb82eb0492 0x3a44f5846101f2 0x143c4c1855d02e2 0x4f429980e913d6) (w 0x1cfa0a1c03f0aba 0x27ac4c180e913d6 0x22c20a1c14301d2 0x14841448197008e)) (q (w 0x198c2c881430b16 0x3a409e8461007e 0x2ca42348a5c807f 0x1d4c4e687651032) (w 0x25b40428751137a 0x39c20f88491232 0x1b340b8865b05d6 0x50c172896a8287))) (q (q (w 0x5c413881710dce 0x58646588968287 0x109a0fac1dd07b1 0xbac073816108a6) (w 0x19c415b82c3002e 0xa5a0b0c1710d9a 0x72c17580e703e2 0x22f44bf86cf08a6)) (q (w 0x1040a1424992e2 0x3e41af824902c2 0x4f4230803f02e2 0x18ec2b6403f81d2) (w 0x7c414b829303ea 0x4f439c803e8083 0x94636403f81d2 0xde4051805b004e)))) (q (q (q (w 0x353a051c34306fe 0x1a145e98431067e 0x12b4646864f0d06 0x3a44f585cd08c6) (w 0x233a09ec03f01f2 0x95434385cd145e 0xbac11a83d9002e 0x211c367800109a2)) (q (w 0xfc493813d01f2 0x107c4b7400182e2 0x173c20f85a28287 0x329432286ab0d5a) (w 0x401f80f901d2 0x165c051416182e2 0x5840a140a388c2 0x2120a1c171027a))) (q (q (w 0x25f422980e703e2 0x5c409e896f05d6 0x254415f87fa82c3 0x1ab435584a50b9e) (w 0x50c0b08ca50c8a 0x401f80f901d2 0x28bc0b788d08287 0x25ac4b68ca50c8a)) (q (w 0x50c367829f0e62 0x3e409e803f0d66 0x3a4000835f0146 0x114c26882d2807f) (w 0x25ba07cc8b50d9e 0x4f407c803f15d6 0x5c4074800108c2 0x134407380408287))))) (q (q (q (q (w 0xa7c175814308a6 0x5c407c803f15d6 0x3a40008461027a 0xfe2928d748003) (w 0x39c22984d10381 0x3e622989f88083 0x1fca09ec1ad07a9 0x308a0a1c00b0006)) (q (w 0x63c4334161890a 0xb0415b886110ca 0x5c643f859d0586 0x220c452817b1145) (w 0xb0453a418f9052 0x221a0f8c8c10383 0xbd40f982b717ce 0x7d60f882b118aa))) (q (q (w 0xc03681bb1b01 0x33e403785e88493 0xa2e06786d884e3 0x33c67c871f05b5) (w 0x342a14fc2730016 0x32f429c42d38d1e 0xb6e0b087210a7e 0x14fa0cfc68f033d)) (q (w 0x19d41c942e58e42 0x6c47542eb8cba 0x220c45f8d6f0037 0xa3c20642ed884a) (w 0x19cc1d986de851f 0x1a7c2ff8b251826 0x273417589a90cba 0x9cc1478afc8687)))) (q (q (q (w 0x2bbc12d8051084a 0x2f41768c1b0ed2 0xa3e227800105be 0x1b1c48e8aed1189) (w 0x7740f0829505ca 0x1d643e480ff03be 0x2a0c3d787a70de2 0x1ed426e82730cba)) (q (w 0x2a0a172c2eb0e06 0xb9418b87650f4a 0x1c0c3da84dd01ce 0x32406080bd0002) (w 0xb96207848b05d6 0x2f7438787a51861 0xc6450842e585ca 0x7f45fa8249006e))) (q (q (w 0x2fcc608810f0226 0x19cc2de82a9054e 0xb9434f85ff0cde 0xbb421282730cba) (w 0xbac147800105be 0x2c943a882a0806f 0x1de454085ff0766 0x30401b8387092a)) (q (w 0x416f82ed0192 0x13745414037851e 0x1ed43d2848b090a 0xa82172cbdd0e06) (w 0x32463880c10ef2 0x304c3788bdd0dfe 0x1bc44de865d05ca 0x2014408880b0f3a))))))) (q (q (q (q (q (q (w 0x416f82ed006e 0xde174844f051e 0xa3e5f28abf1835 0x13741fb80e714fd) (w 0xa8638187b505d6 0x415081d91021 0x1c445bd41d9851e 0xb7c17681d911be)) (q (w 0x326a01bc0370002 0x4b438787a51736 0x401b8bdd10ba 0x17142ff4037889e) (w 0xbac5948a11092a 0x3c6078896e83b3 0xa3e21288c712d5 0xa8646f87bd0af1))) (q (q (w 0xde17382e9006d 0x5260a486390f19 0x23400c83b700cd 0x1bc43938101024e) (w 0x10fc2ff862f0f46 0x52401d8497018e 0x641da806685cb 0x4040938415011a)) (q (w 0x202c37887270f3a 0x125c06382e51022 0x10fa00cc1490076 0x1d9c4d489cd0c5e) (w 0x125c0638019062e 0xee34688be8033 0x6601b844f0031 0x125c063865d1995)))) (q (q (q (w 0x64117831680cf 0x6601b80670ece 0x954454882704a1 0x2a0c5ee87b8806f) (w 0x20443d286f1089e 0x121424a8037100a 0x96432e80010916 0x4061748019045e)) (q (w 0x17fa093c1910529 0x197417580370b92 0x3fc0648058806f 0x39c4ec84430826) (w 0x1bc43ce83f7089e 0x2014408880b0f4a 0x19741748101006e 0x6412a822f04b2))) (q (q (w 0x1dbc24a8342806f 0x2c8c3d987b5063a 0xba454180e709ba 0x113c4e682eb0002) (w 0x194645820c80b3 0x1dcc0f6833d19f6 0x19bc3c586fb054e 0x171c40b80bd0192)) (q (w 0x304c34f8b250b92 0x164245824d11be 0x9cc16f81f7089e 0x26a43a287650f4a) (w 0x238c175876b0f82 0xdc18b8767139a 0x1c0a02cc0190cba 0x137457e87b500a2))))) (q (q (q (q (w 0xb9c1748a8301ce 0x2f743b287a50002 0xc5c3b48713089e 0x12542e48a148203) (w 0xbac08041918cba 0xdc18b8767139a 0xd9c602410180b2 0x1e2c3b9833d00ae)) (q (w 0x2c942e388170dc2 0x93427f82ef1826 0x2f740b381010916 0x1c4c4d48059089e) (w 0x1dac3e0876915de 0x1d9c4e688e305d6 0xdc0c8865d062e 0xc743b740198032))) (q (q (w 0x39c26e8b230f66 0x113c00082e91506 0x113c0738148806f 0x7410740198032) (w 0x2d43a486db0422 0x63202cc8051022 0x8400e805918e2 0x30c4108820f0f9a)) (q (w 0x20444de87a50e92 0x209c5084059900a 0x238c2ff8495016b 0x58c32e805905d6) (w 0x27b202cc8a902ea 0x3245d48c71024e 0x15340108675090a 0x1e745418c31006e)))) (q (q (q (w 0x202c4de87a50de2 0x5d432e88051022 0x113c1fb82e702f2 0xbac05a403781ce) (w 0x1642e485c3006e 0xaa4153810303da 0x58c13981f71152 0x40b5803b02ea)) (q (w 0xc1c17380e7089e 0xda02cc2df0032 0x1ed426e83890722 0x30c45918703063a) (w 0x440287a51506 0xb9c0bc817502c6 0x19201bc0e7089e 0x76108820f003a))) (q (q (w 0xa5400e81c503f1 0x1a742ff863b092a 0x243a00ec65d11c6 0xc6c4f580f706da) (w 0x2fd460e8bbb063a 0x742e4881707c6 0x1d643a489a90e16 0x1ebc3d387ab0de2)) (q (w 0x1bdc3c984dd1506 0x1bbc37187b50e82 0x39c227870300f6 0x7632e88e305d6) (w 0x101c58781a10cb1 0x33a44ee86c1054e 0x4b416580658d1a 0xdc00e882310ba)))))) (q (q (q (q (q (w 0xb7c000840905ce 0x58c0b582730532 0x64183817902ea 0x2bd200ec059040e) (w 0x1f0a02cc4b300de 0x158c09a80b701aa 0x6cc0db84b300de 0x1a444b988db1142)) (q (w 0x1ee212868d0d1e 0x221405ac12d00c9 0x2842080c42504e6 0x11fc24a8ab70e5e) (w 0x1a742ff863b0ce6 0x1e3a09ac2eb0cba 0x92423581499a12 0x3c421289eb0c12))) (q (q (w 0x2d744ee81350b7a 0x2bb41474135884a 0x208c08d81d9016e 0x1ebc3ac81351116) (w 0x1b0426481591506 0x5d40b18cb11936 0xaa401b82e705da 0x10942048101025a)) (q (w 0x7403d82df04e6 0x640af816b02f2 0x356c19441358002 0x225c42586f513ba) (w 0x2d740968659026a 0x1ec154847b0202 0x1094000815f02f2 0xb7c00c816b003a)))) (q (q (q (w 0x2bb209ac40904e6 0x277414787c301aa 0x236c45081d916ba 0xdc09a885d125a) (w 0x5d40b1827305ce 0x5e400e807b084a 0xb7c00c815f02d6 0x6fc14640198002)) (q (w 0x284383401d81aa 0x4e40dd8b3f1ada 0x4062048100806f 0x4d616082c30002) (w 0x15ac19489ab107d 0x3fc29681bb00ae 0x2f43788aed051a 0x13245418a7f0f5e))) (q (q (w 0x4b432c8c9b0d82 0x113c1fb800105da 0x1024154847b01ce 0xb7c153820116ba) (w 0xb04161818d84e6 0xac4181813513ba 0xda0c8c2df0032 0x1bd43fb808700da)) (q (w 0x2d740fd81911096 0xb0c34a8409026a 0x43c4ee8ce9054e 0xb7c00c82b10552) (w 0xac383403784e6 0x61c55381bb013e 0xae42587f71aa6 0x40616082c30201))))) (q (q (q (q (w 0xaa09ac3030319 0x2d7410081fb0322 0xdc094812b0202 0x467489dd021e) (w 0x6415882a9054e 0x225a015c27305be 0xac41608885026a 0xde00c82c30056)) (q (w 0x26e42b589ab0619 0x4b414686590d82 0x80444b800105da 0x1024154847b054e) (w 0x9cc5768899089e 0xdc05b82b1110a 0xb04161865d0056 0xb7c00c82b10552))) (q (q (w 0x5fc02c402b84e6 0x33a44ee87c30366 0x22845ae820103f6 0xac42f897311b6) (w 0x9cc16f8001054e 0x6416082c30562 0xa340dd83968057 0x7ec15281290226)) (q (w 0x22840d9817f036e 0x1ec42f897311b6 0xac346868f0d22 0xac413982df0002) (w 0xae00c82c10586 0x4b427584e71935 0x43c674802b0002 0xb7c00c82b10552)))) (q (q (q (w 0x56464d402b84e6 0x46c23c8c9a806f 0xb7c15882a9006e 0x182444e403784e6) (w 0x2c0c32c89b917d6 0x2bb405c82a70402 0xb7c1548037016e 0xac4160888504e6)) (q (w 0x198400c802b0586 0x277438087c28057 0xac46d88a116ba 0xb0c15882df0002) (w 0x356a015c0190582 0x7fc145403781aa 0xdc3e180cf0226 0x22840d981b700de))) (q (q (w 0x1a34347869111b6 0xac416182c10056 0x9cc16f80010032 0xb2c20480b48033) (w 0x664587402b84e6 0x1b0c0c684e680b3 0x43c0158207025a 0xb2c67489dd0552)) (q (w 0x9cc16f8001023e 0x118c02e85028057 0x15ac304866d12de 0x196403582151372) (w 0x22ac0438aed051a 0x1400580b70172 0x16dc08d800f0406 0x1b0423c8159048e))))))))) (q (q (q (q (q (q (q (q (w 0xaa4153812d0d86 0x11e450d400584e6 0x196423b840680bb 0x1741578b0f0342) (w 0x223a035c12d04e6 0x27ac304807b9086 0x1b040fb8897113a 0x1e744ec40b5825a)) (q (w 0x31c24b81230e4a 0x2c3c1578103016a 0x1b0c360806b001e 0xac00282c9025a) (w 0x197416f80010812 0xc2c18286d104e6 0x83c3a28734800b 0x25ec0d285c7123e))) (q (q (w 0xae06a801d051a 0x684035c47b0cb1 0xdc01588da816b 0xa9c0f680b50f86) (w 0x9cc16589dd0552 0x1c42015c12d117e 0x125c62680b59996 0xac080c8a1018e)) (q (w 0x27ac4a088bf00ae 0x102400289731a7a 0x1b4432e82df0002 0x30a002c309060a) (w 0x6b43a3402b9b56 0xdc1a8872a8237 0x6bc045811b11b6 0xcc4612878506e6)))) (q (q (q (w 0xba4015897b0b0a 0x102416584b305ce 0xc24185830504e6 0x6cc1d3885d0c9a) (w 0x15c22d86910d1e 0x25cc69e89eb1282 0x1b44002803b0d1a 0x250408080010032)) (q (w 0xec4b98d3d13d6 0x6436880050d1a 0x1d8a00cc65d0002 0x2d740348c2b0bfa) (w 0x91c2db808702fe 0x277415482a7021e 0x210413982cb19d2 0x1b0413982cb00ca))) (q (q (w 0x125c16e402b8d1a 0x113c0158891018e 0xf3c1e6865d0812 0xae000812d12b6) (w 0x252c0cc81bf17a9 0x17fc05e85c7051a 0x21041e782c10542 0x27342458001025a)) (q (w 0x5e422c83cb0f7a 0x2d7401b8bd48077 0x2774153803b1822 0x1dc03a82730596) (w 0xe341c5838500f2 0x4b44ad868d1082 0xee01589470002 0x224416180c70541))))) (q (q (q (q (w 0xac4a381790076 0xf3c4ad868d000a 0x1616f80010032 0x1400cc2e1002d) (w 0x6b458d87d0800b 0x1bf2015c5811b16 0xee5d48c71024e 0x133203ac58d162d)) (q (w 0x23ca03bc3e904c2 0x1e5a03cc6810d1a 0x5ec032408b8022 0x166444f89790596) (w 0x1ca449f85590dba 0x1ebc3d58d090de2 0x17dc3048a8312fe 0x22f436186c10992))) (q (q (w 0x216c22782df0812 0x1e40738001025a 0x1417088f304e6 0x40601b8c1e80f3) (w 0x1e600280791305 0x17dc3048b6d12fd 0x48e16c8d1e8237 0x22a093c2d713ed)) (q (w 0x348c2db808b874a 0x336c16682a708f2 0x1b0c360801904e6 0x1984000818905be) (w 0x16dc12386128033 0x4ae1668dd08253 0x348c35585ab0115 0x1b043568b57026b)))) (q (q (q (w 0x177c25e8a4e831b 0x6600c80788323 0x338203cc2730201 0x43c32c84e70342) (w 0xaa46748079080e 0x1e613982a71ade 0x1284080cb5b0365 0xb343568d230d56)) (q (w 0x261c0c482df04e6 0x6417088f5000a 0x404355410f8002 0xb3409581171a46) (w 0x1024087827319b6 0x144c3818905be 0x400c82e111ea 0xacc15a8c50800b))) (q (q (w 0xb6435540198562 0x22c2598bf68203 0x1bb2087c6bf0c0e 0x5e44e883130c76) (w 0x2ea43d8412b800a 0x169c0c984dd0f66 0x27220a3c46d028e 0x1a72087c10f0946)) (q (w 0x340c45b419393a6 0xa342c985bd034a 0x93c05e862b0c52 0x92a0ecc30f01f6) (w 0x58c01089131752 0xfbc08786bd03b2 0xbec538817f0112 0xfdc000812d000a)))))) (q (q (q (q (q (w 0x22bc41388a9089e 0x1a344f588ad1052 0x19410382ec83b3 0x9ac0e7801703b2) (w 0xa5c133826d04d2 0x1d644d487c913fa 0x1ebc3d3876d0de2 0x144445688b917de)) (q (w 0x14204835d13d6 0x7660738001025a 0x1352095c6d10255 0x22b411d88b904d2) (w 0xd744f581d90a22 0x1974002812b116a 0x7de0d28c2083b3 0x51a0ecc1d91175))) (q (q (w 0x1e0414d829d1862 0xf3c190875d1352 0x1be433387510eae 0xfdc07382690526) (w 0x5c0a3c677089e 0x7660ec888283f3 0x2e720fdcafb06dd 0x5ea0ffcabb18fe)) (q (w 0x25ba106c8d11096 0x3243bc42118da2 0xc3c07e829702c6 0x1ebc3b686f10eb2) (w 0x132437c8a8304da 0x29c40bf8089021e 0x81c12a806505f6 0x11ac4298921129e)))) (q (q (q (w 0x142048d0900ae 0x9cc34680e7089e 0x5fc087422f8596 0x1afc361860d14e2) (w 0x1e0454184c9021f 0x20fc49d80850eae 0x143468273045e 0x1400081f901ce)) (q (w 0x43a0bfc4eb0cba 0x5fa087c68d04e6 0x4b41ae89eb0a22 0x31144bb417f8002) (w 0x1f242a1893d1b16 0x25f468480850ea2 0x19740a341f981ce 0x58c0ba8038828f))) (q (q (w 0xcc42a481ad18b6 0x254c2a1897704aa 0x19740028057124a 0x24f4073844f07ee) (w 0x51c00b84091b56 0x62c000800509d6 0x40a3801703f2 0x7640bf84eb000a)) (q (w 0x3dc4f3837c8073 0x3de22783f70092 0x3dc07e891b03c5 0x25ac1068255061e) (w 0x17dc53886dd07da 0x2a0c26486bf0d86 0x1ca456187810eca 0x1d5c4de89a90dd6))))) (q (q (q (q (w 0x72c04287510eaa 0x200c1af896d0b32 0x113c000812d000a 0x9cc346884b01ce) (w 0x11bc68b40f78596 0x139c5388a370136 0xddc35f86c10c56 0x182428889b108ca)) (q (w 0xb2c07b8aeb0b1a 0x51c42580170d1a 0x4b400284090256 0x25ba07bc65d0002) (w 0x76401c80f70256 0x27ac288807a8073 0x225c44e807b86ba 0xe60ec80390256))) (q (q (w 0x27ac28880b3127d 0xa7a07bc8bd06ba 0x260a0bfc1130c16 0xe445e418b81ee) (w 0x7e62328aea83b3 0x1024059c93f0166 0x8be01c81d90316 0x1afc20985f71325)) (q (w 0xcac26484ef03c2 0xdf45418313061e 0x26a439487810eca 0x1d543ab89bd0092) (w 0x72c0428c610ea2 0x5e4002897f06be 0x12607383f708b2 0x93c24e8765061d)))) (q (q (q (w 0x14443c383550477 0xbec53883ed0092 0xb2c117859900f2 0x4b4002840914d2) (w 0x11640bc885b0002 0xe444f818b12e2 0x6a436b404983b2 0x1bfc4bc8ab102ce)) (q (w 0x94c02f86eb1586 0x38c070824f04b6 0x2ba446c87550eae 0x160c1048abb18c2) (w 0x14204897f0396 0x9a4494895710b2 0x10240fc893f00ae 0x23cc4b8845902f2))) (q (q (w 0x25e419b8cf480bf 0x2ea417a867f0a3e 0x77c0f080bd0182 0xb5407f8adb0fc2) (w 0x1d743e48ac30f02 0x134c3ab88d90dfe 0x95412981950996 0x1bcc37c89fd04b6)) (q (w 0x9a402f859901ce 0x2164002804911e6 0x11640bc892912ae 0xe444f818b12e2) (w 0x33c46df404983b2 0x39c4fe898d052e 0xe4024898280bf 0x1261ae85108073))))))) (q (q (q (q (q (q (w 0x48c03dc07b1105 0x4091889d0002 0x1442071c03901c3 0x1fec0b787e7064a) (w 0x241f880110026 0x1aac25485cf1786 0x62e16c81910bce 0x12a416c87f90d55)) (q (w 0x25dc0008189177a 0x16ac67685a08323 0x64429788e70bde 0x1aac69184a9025a) (w 0x6240c582d9177a 0x62e00280390002 0x62a0a9c15305fd 0x182444d418b81c6))) (q (q (w 0x2214237816f0d7e 0x348c5178bed0982 0x227444186ab0d5a 0x2f64491888682df) (w 0x4b4441816f059a 0xe40c480050812 0x38c0c58bb10002 0x30b467586c08073)) (q (w 0x19e418940e38c0e 0xfdc073878c82df 0x2aec63f85688317 0x6460e586410c7a) (w 0x26a41668cd913b1 0x5bc1638766832b 0x3da0b7c4970626 0x62c01c41d98316)))) (q (q (q (w 0x76601c81d91306 0x1fc20efc2cd1b59 0x786002826901ce 0x18d43888195002d) (w 0x39c3f8855903c2 0x40c480c7000a 0x7660ec8039032b 0x762033c0670e21)) (q (w 0x4ac4bf41d9889e 0x62c4b841e192da 0x2884042418b889e 0x4ac45e80e71062) (w 0x78406380050316 0x7642278039032a 0x1c4431a8cca8317 0x20c20f0c8310fe2))) (q (q (w 0x8440b740b5816a 0x113c0ca897082df 0x20c455f831283f3 0x7e40ca816b18ca) (w 0x8ec599416f82de 0x1194288835506ee 0x5ac002840915d6 0x764227818b0072)) (q (w 0x31c0b5800502de 0xe60ec844f0072 0x5be0438a711999 0x9cc2bb85151885) (w 0x5c0e186f105aa 0x318407f814711b6 0x48c08589870a92 0x316c45080c10192))))) (q (q (q (q (w 0x197c198858503a2 0x26042c68dab12f6 0x15c1fb80e71a12 0xd744a0845b117e) (w 0x1420484eb193e 0x4b4496895b10ba 0x17a085c0010072 0x26f43d2871302ce)) (q (w 0x95418787650ed2 0x62440388bf11b6 0x5e422c812b130e 0x256c002810b12e6) (w 0x26140008039125a 0x1aea01cc0390002 0x63c03d846b1a12 0xa3c62285930092))) (q (q (w 0xb0c16082b7002e 0x17e07b84eb0562 0x10541e58333063d 0x26f44d487bf187a) (w 0x2b3438787110e26 0x122c0bc80050816 0x48e10688968217 0x45dc840908c9)) (q (w 0x1e6c4ec412b8b26 0x221408987ac828f 0x6e458782ad037e 0x51c05e828d05ea) (w 0x285c07384c90d7e 0x48c0bc848b0da2 0xac40008593025a 0x1a3416082c30cba)))) (q (q (q (w 0xe415b801704e6 0x18242cc84808247 0x85405386290c5a 0xab46e18a710436) (w 0x8c4571811313ba 0x234c01b81b70fb2 0x48c45b884f1132 0xadc00b868d04e6)) (q (w 0xac420482c30582 0x26da091c03900be 0x26f43d281470c6a 0x2eb4047870f09de) (w 0x39c0bc800515b6 0x15d45878624811f 0x1fd40898119055a 0x23c05e828d0372))) (q (q (w 0x7412a8a7107da 0x1a3413988d900ca 0x102444f81f502f6 0x5ee42d80390562) (w 0x5ec063848d03c1 0x4b42c9812b01ce 0x48c45e897112f2 0xe402f80050002)) (q (w 0x11646b4896a8247 0x402f81230892 0x3424451405f8072 0x52400d41239192) (w 0x48c0db803702fe 0x9cc03d804908d6 0xb0415b801713d6 0x3dc01c82b10586)))))) (q (q (q (q (q (w 0x22b40fb88b880f7 0xf7c3bc40f791d6 0x3941e78c611242 0x285c073832d1882) (w 0xcc406080c907ee 0xe400280570216 0x1b4424581790cbe 0x21459886be81cb)) (q (w 0x72c50b80e70992 0x14072893b0a2e 0x200c368848b02f2 0x19b4575857d01ee) (w 0xb04161840908ca 0x4b415b80170d1a 0x39622780390002 0x2d7c1f6821b0c59))) (q (q (w 0x44c17e8a71055a 0x228c00d88eb05da 0x9cc34688291106 0x854053862c81ef) (w 0xab46e18a710436 0x2f54146811313ba 0x225c0db80370dea 0x1a341588a731096)) (q (w 0x17dc36e412384e6 0x1d5435f87290257 0x39c50b80850992 0x61a0bdc8d50293) (w 0x864316813107da 0x11ec156821b042a 0xa3417e89b90cb2 0x132405e86c3185a)))) (q (q (q (w 0x10240738a17028e 0x9cc34680390562 0x52444d418b82f2 0x14bc002817b0316) (w 0xb0c0bc868d0cbe 0xe415b80170582 0x17ca0a4c6d10916 0x35141cc83a316be)) (q (w 0x1afc1bb84e70c56 0x182402285111362 0x2ee407b81230292 0xac420480e50b32) (w 0xb0c03d805f0a5e 0xadc00b868d0582 0x11601c8001025a 0x39604289fb0279))) (q (q (w 0x26c27384790261 0x18243c386bf146e 0x23c05e80e512fe 0xe4158800504aa) (w 0x39c4b8845910b6 0x22c0898b58811f 0x1dc0f987f5165e 0x23640db803716be)) (q (w 0x29c402183ed011e 0x227c03c82fb05fa 0x216c01c82b10812 0x51a03cc2730d1a) (w 0x166403c80c7091a 0x197c20480e70166 0x25c4000812d117a 0x46c33786be80f3))))) (q (q (q (q (w 0x14444bf858102fa 0x1074060877906aa 0x1e040b380fb19e2 0x132426987291586) (w 0x27f437c87550eae 0x5c13483f701ce 0x17c32f800500f2 0x4b445e892912ae)) (q (w 0x25c422c81790002 0x1e3a022c07b008a 0x17e05e80cf0216 0x1e644180f51145) (w 0x3c203dc73f0071 0x2ce01c808f8586 0x39c1c7871101fd 0x2c0c1ce8977034a))) (q (q (w 0x5e4632848b00be 0x6dc59380570166 0x235c13982b1006e 0x227449e80390582) (w 0x1ec01c82c31176 0x1ee022807a80bf 0x2ce01c82c111ad 0x2ca072c0451175)) (q (w 0x2cf2047c039011e 0x1e041bd841d0cd6 0xa5c2f48757077e 0x22405d8779080a) (w 0x324053809f0086 0x134c6e182fd14e2 0x44c4ee826f028e 0x39c50b8b03015a)))) (q (q (q (w 0x215c208801507ee 0x14204892512a6 0x6dc02f868d0cba 0xe415880b3006e) (w 0x122c632817904e6 0xe4161889d011e 0x5c022807b01ca 0x260a002c039056e)) (q (w 0x1b72002c005008a 0x9cc0c6404598fe 0x1afc139813480bf 0x4b402f82fd09ce) (w 0xac435684a90ffa 0x1400081890072 0x1fec2e788d680bf 0x17c00b82b311ce))) (q (q (w 0xac435684a90d56 0x1400081890072 0x38422d819480bf 0x1ee01c800509b6) (w 0x151430c856b0b35 0x11c451886bf1402 0x1ec260846508de 0x1aac3568d250812)) (q (w 0x140c4812d00be 0x1ee01c82b10002 0x128403185d70115 0x1ab469289eb188a) (w 0x2272031c2730d56 0x80c517819500be 0x11d450082ad0342 0x130422783a308e2)))))))) (q (q (q (q (q (w 0x63417d807b00c6 0x3494096840904e6 0x62401c82b10d5a 0x18e02f8001000a) (w 0x2dcc15a8a2f1139 0x62401c82b1002e 0x18c02f8001000a 0x17e30f850a800b)) (q (w 0x18e2d6806b033d 0x1ae09b80990265 0x1ee16182b7110d 0x23e4eb8069010d) (w 0x44c4ee80cd0559 0x193c0a880ba8133 0x44c0bf8dc30132 0xdc3e180cf15c6))) (q (q (w 0x261c16088db036e 0x217c01c82b10812 0x27e002800104e6 0x29145de8d630d55) (w 0x400289848167 0xac404f81890166 0x27e00080050072 0x236c1618a691a25)) (q (w 0x27c4508039057e 0x6204fc0050002 0x23d415b89870312 0x40028039013e) (w 0x13242fb8c32800b 0x6616f8c9b0d82 0x5ba01cc32b0a81 0x10e427183d30302)))) (q (q (q (w 0x3644f5810f1ad2 0x12bc22f88bb0596 0x1a344598829116a 0x27e359812d000a) (w 0x22dc3a8865b1b0d 0x23b42c989fd1172 0x19dc66088bb07ea 0x117c1de82e104d2)) (q (w 0x5c45988bd116a 0x27e3598005013e 0x27a40cc8b0f0d81 0xb2c13988b3054e) (w 0xb7c17080170d1a 0xab2059c6b3025a 0x1adc066c2fb0406 0x6e42018d6f0226))) (q (q (w 0x9cc165868d1b2e 0x263c34e40e189da 0x38445b85c70cb6 0x27f2070c6b3025a) (w 0x22cc070801704d2 0x1d943b389bd139a 0x5e436882c10626 0x228c45e80050166)) (q (w 0x1a045fe409f813e 0x2ef425d88b28167 0x27e002809f0d02 0x26f44e687890d39) (w 0x38618987650ece 0x1ca414a863f0ad1 0x3963d787ab0eb2 0x1a8a078c64d1ab1))))) (q (w 0x180c0a686730242 0xd5c2228c330f5e 0x2cc407855281eb 0x352434086b30bb2) (w 0x3de2648c9a8167 0x39c3d2849d088a 0x217 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(2,5704785945),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,131952268165252),(11,1523770),(12,42374213577143041566602584552355913753),(13,842253397620228124),(14,1031427680707518597),(16,118477608307068424572575750),(17,2353017036080757964170407656497157),(21,37782732347126299540922406),(25,887299847174111366),(26,103907741499416),(27,846774598091645061),(28,107601666485343975293861924),(29,38094768941338576635000250998641666620208988602372),(30,1612345848116297735),(31,619044377030227657128129241222),(32,576530577801855001),(33,1294487),(34,1400679964164792361),(36,140203907670241),(44,131403183644837),(45,9664798852),(46,122606016749714),(47,72846599224911064077140184),(48,742796666782169733297973993489),(49,619044377325411590555416617138),(50,5172623579510583414304701565730973),(51,1265580220472336409),(53,8117414155484147122321),(57,1067479570826682530),(58,1148550411634622662),(59,1085495067303846033),(60,8301881612706534195228),(61,837755300987019325),(64,76472712330718781350584469),(65,170432825614374),(66,1396172513494769686),(67,95668115996806),(69,9224480051020600803506),(71,39216972425023949057494210953050562694),(73,572025878663045180),(75,1062181872851422762905601449992),(76,628949104757517136684624617619),(79,9408614183043804233753),(81,125908377215174),(84,1085498367919587473),(89,631425893670518144827867734229),(90,35062427851552442628120596),(97,9372031483413855486157),(102,42374213547458777896677446768328458394),(107,66498779238544706290942085),(110,139103322153117),(111,13422731336),(112,2596457949340068717646204941631510),(113,77078245480487479920034010),(114,12654961887153309925398),(116,13422813249),(118,1008921229187940496),(119,1085498367919587377),(120,77078282319927483605622948),(121,107598678076772488548032553),(122,704098679293074661598558500597622928668757959723831421922338576846000481737293845),(123,1148553151285567551),(124,106390195064580722183634969),(128,139105000063133),(133,124830999822621945702653977),(140,986391685037916307),(142,128657491853376),(147,139105000005805),(148,131957436235947),(149,1612420065151197225),(150,2023550),(154,76473782570679064679907506),(159,106390194929469984315006999),(161,10872741912),(162,9335137995816192090310),(165,107598678072269438676475945),(166,130869688240410236721250326),(169,105015844126881),(170,139652943790241),(171,619035913036677177452637946002),(176,102763306875729497698246724),(178,7708197101385844351988185782779940),(180,468430990994620441),(183,631424986976153409112209752198),(184,1135033004541321240),(190,302092432234885799152122740777),(194,15033704604),(196,139105066270805),(198,77078356178969066445701298),(200,4058747612612151197737),(201,2596457951153752788629761435336736),(203,9076843046387410583717),(207,8744815140217403359386),(215,237708971168674583382570696710),(216,9335178526562430001284),(217,1144042962843959422),(219,102815948365981),(224,1135009365041324077),(234,11678310565),(235,15436488871),(237,26598766373981395964051476),(239,139104396026043),(248,1135009372222005309),(253,2109588498292167009418566680363016),(255,3800484181233600184361),(260,3800322045598559969312),(273,564561111473924030507882152068),(278,139104395681965),(282,576530577801830425),(289,1400999),(292,72846488341756046990352517),(294,309517654397525855717827125280),(311,4543804501661673148192130451275923),(312,66498963701488990584733843),(338,855787295844155546),(341,1148550411701772486),(360,574473397570499607670585401508),(361,8670816494189718904986),(365,17879270029863546260076370463505778473528311694397320049246212),(369,12013568058),(375,102762974726248130400165907),(378,8892375604548253098132),(394,33249297426087129653755926),(401,887298196832829572),(402,109412279795844),(403,950348591616016516),(404,1022406185653944452),(413,11953868503918762827780),(419,8707894637617501847686),(422,3800484189480675491860),(423,1026932878649892996),(425,1026937276964839556),(428,179227241021511),(429,1638599),(430,16175079623),(431,1884359),(433,140204578537530),(434,96718677692073663374163993),(449,117109599527069),(455,8458014897930527936529354805551140),(458,792319407653467450360950235161),(459,923326993851793540),(462,125906632155284),(463,986377388634980484),(464,1058434982672908420),(466,128657491853447),(469,1540287703718469705),(478,127558450061438),(484,72846488485888830138253452),(485,12987084341976047935520),(489,125357748953229),(491,11806492721257092964381),(496,1513254010118275088),(501,132506252288198),(505,2023623),(508,316950433490335737471323045908),(509,1427417854162196049566013710300546121934905350),(510,66498890031626627358892166),(515,119860996235410),(523,11806713414681264373820),(525,102762974757775526815367188),(526,1540284404378157081),(528,8560320693827207323812),(529,76775681939150651088748752),(565,69521536509453887972147228),(577,959382730179969064),(580,287233524986002384269429022761),(584,1612345298226061353),(590,1860035029313765401),(609,1135030266232471708),(611,1085493419445952713),(620,980480551153464649256701919238),(627,123160269373598),(630,117110539059357),(632,9298059801251721584665),(638,940873120095352198417036615709),(640,77078245480485829981479129),(642,1058469072567173276),(648,140203907670214),(657,1085496718383685796),(659,1148547113099509926),(662,1053968771944571042),(667,69521536509407155775176732),(670,13134568226422339960868),(675,1085493417432350883),(677,1085495067303870575),(679,7261734063094273548142895705088070),(680,316950433269028853980017942569),(687,118788399055734678080241668),(697,77078097884011944036024486),(719,140203505017022),(724,126941712560545388294848554),(732,126459139874987),(741,1396172513494917161),(745,1720444885033295934),(754,990887036314665093),(755,140204712886460),(757,3763460089245669244944),(758,1135039063399366828),(762,871613163358842760324578975769),(764,102815948243077),(767,14020102025498287898684),(769,1648386740300103726),(776,13023797650400015990792),(777,1080995317913796782),(778,1148555360443547759),(779,76775681921134051944956078),(792,7708083210902230074478297239486505),(801,108505593838441141962948658),(803,8523427205679788114107),(819,36876517584269138064719897),(829,842268248611397716),(848,9224480053770520772786),(850,68916741670855888258367620),(851,292766414593564697),(858,14093884498193632993374),(859,9076856556085707235506),(866,140203706269886),(867,193138595286318047908881178633),(873,8302007727800557240468),(875,14499438098204019703812),(877,14647012050793696116740),(878,1612349146651205673),(880,15089733908562725355524),(882,107598235323386772274356229),(884,16980598910),(885,3481897),(888,3547417),(889,2398346977998698446873),(892,423385098378166297),(894,15385134060406556999730),(895,14462598659850004201478),(898,15938536382617843548210),(900,11806479210458210877469),(901,3481929),(902,1040457422232682694),(905,3449113),(907,8154420250116200046739),(908,3984960646213924364326),(909,463042169349179571497212215443),(910,309521886338924840862033125405),(913,193138594917351632440735694852),(915,3547421),(916,3481959),(918,1032473428561996332260836057124),(923,849258000516264611672729632809),(924,15503892681),(926,3547433),(930,3416365),(933,193133457167108237248782532614),(934,11252811141231138619396),(935,15504023768),(937,3449143),(940,3547447),(942,3416379),(950,3547457),(951,14499618272979467206722),(953,3252549),(955,71946554610135212425623432576966533126),(956,193138594917351635189179219972),(958,5071142199596459437693659790934162),(959,3449161),(960,3514711),(965,14610298737421724516418),(967,900808995714924616),(971,619044377214654560520776073350),(974,3449173),(976,14462814860124271362078),(978,3383639),(980,1589822351414444054),(982,774708206148550700),(987,89070240825384),(992,3514721),(993,1144003375592931454),(996,3416421),(997,3449189),(1001,13208364209916567371817),(1003,3449191),(1004,1026909785281298532),(1007,729668911339962396),(1010,1860043275113930777),(1011,1035916984536039526),(1012,954852191243370580),(1013,13540261456164526620678),(1015,89070240825408),(1017,89070240825368),(1018,1134996176338190460),(1019,1008895386771816544),(1023,66498779121444518171295876),(1024,1053962173800874068),(1025,8486511190180530298905),(1027,139105000104109),(1028,66801232054392092378579076),(1030,89464347903039054343880729),(1033,4543787170501123152868281863536787),(1034,990909029164671124),(1037,20771398439638892106222028723817857028),(1040,15503917257),(1042,76473782489599976527364136),(1045,309521885785522502704942096409),(1046,96718788228421268221042729),(1048,1261061223924047892),(1051,31133566376630258487336996),(1052,227057674444822),(1053,1067470223769706644),(1057,8486204875583189647385),(1062,7822320263808810295321),(1109,65893984296366659362726035),(1142,132506655138005),(1144,8117540287063797284998),(1148,1031427130616160340),(1151,19275895277162757218576431334256312361),(1161,13904122818233013486354436),(1163,85838345315541998721253396),(1167,89464237222574612355031048),(1177,51509167028037773176499104751672229892),(1188,8560320691627378376852),(1190,1026932878649893029),(1192,1139539363417989148),(1194,9298212976966775767068),(1198,89767022219441209998868516),(1220,1031445275242807497),(1222,12618969115634038218783),(1224,170430946590758),(1226,1148550411634647238),(1227,3383655),(1229,114852675792886373586272315),(1231,2150158270771006118228631549427716),(1233,12819316881),(1234,9224480046622621474994),(1236,3416405),(1239,1148555360443678879),(1240,1148555360108077215),(1241,3481957),(1242,954873085386924164),(1244,1053968771944571045),(1245,125355869642899),(1246,3383607),(1247,2629943),(1249,255035295425023582961746124832),(1250,2941285),(1251,35062907538965853551042601),(1254,3416445),(1255,3121473),(1258,13134568225872584286281),(1260,12544308438262509412372),(1262,9224227824150619857043),(1263,1085493419445690532),(1264,96718677692073663508480025),(1265,871548477895258300936769241117),(1269,16175079625),(1271,465517444485211665817465389188),(1273,12618969115634440847385),(1274,72846340952459289380028561),(1275,1139548160047677613),(1278,170428463464473),(1279,959364587500781715),(1281,3383679),(1283,12544308434413077864468),(1285,4888526236156368524870305942093964),(1286,21270000932261458185364615987217014804),(1287,1396172512689463321),(1288,2150158270771006118235229424582662),(1290,2596457949340068839245044148207648),(1291,38689205319407381455831065),(1292,135256105328856),(1294,574473094970082794893887996036),(1295,4722659249834732814361),(1297,990912329042010260),(1300,15347983837391013412896),(1301,89070979162196),(1302,8302007727800892760212),(1303,1139548160852983981),(1304,17114661080),(1307,105015240040582),(1308,193138595101796555179694358532),(1309,1139531664620732460),(1310,631423777755086811763161129138),(1313,170432825614358),(1315,114852675792886372512530491),(1316,1085496718316232877),(1318,102763306790159455309414420),(1319,140204713017564),(1322,846774598091694228),(1323,139099832082580),(1324,1062977070912282820),(1325,619026846056096037842839535750),(1327,255045572327589054522597621764),(1328,1022438076189417620),(1329,135256105222345),(1331,10921215642206197907497),(1333,1135036313747824852),(1335,139104126533696),(1336,1148522920890466438),(1339,1126004372998037658),(1340,812119194395164532798566768648),(1343,28413003757213521795006484),(1344,14020102025497213894707),(1345,188022797279257),(1349,99135754527523827993837585),(1350,1540282755513491478),(1351,1139543212715188412),(1353,1085496718383685828),(1354,15237474531175945519142),(1356,132506655170733),(1357,9408965512754617917659),(1358,9076883580983483097286),(1359,9335137999664885596368),(1361,9408979020804519690448),(1362,250090486997119167457579499545),(1364,1139531116745236628),(1367,30528955996465789566951449),(1368,10920936402532599889928),(1369,10920936417926232481828),(1373,1396172513494843433),(1374,63145550647122476612680803369643114532),(1377,3514649),(1378,71334187369106840803901597),(1379,3800452665932551536681),(1380,89464347790447414392070149),(1381,69218973125754596944412806),(1383,135255299915977),(1390,16576921702),(1391,2924841),(1393,95118762942611),(1394,96718788228421268288020505),(1396,31435871632025957303656456),(1397,16175128792),(1398,1031427680707649684),(1399,3449129),(1400,2596405940442843567584320935952392),(1403,140203907670232),(1404,35062833729470457507553316),(1406,2596366326361586435410575623372808),(1407,1004422576154566802),(1408,20771155045767958898774253527713890312),(1409,102815948374164),(1410,8449455560355388473408),(1411,114852675792886372848066589),(1412,2941225),(1413,2109588490735310581555671108599816),(1414,11474271148208413655048),(1415,131403183644834),(1425,1540279456777158678),(1426,1032480683002335215376782622780),(1428,14020102025498220863548),(1433,9408924972109620912304),(1434,1085498365838729361),(1435,56825896815999337094086801),(1436,114852675792886372445421597),(1437,8154447273364238590130),(1440,114856697196610189892943964),(1441,626473226154834541713504747720),(1445,8892375604548789969060),(1446,1085498366912733360),(1447,1148553161084854462),(1448,562187348620351752458955774320797610082386),(1449,1071986469458567338),(1451,1148553159742546110),(1454,9224227824150619988131),(1455,1085464828586475654),(1456,8449410519962276364451),(1458,1148555360442638431),(1460,2576128492272046993798200480104454),(1461,63145226135999178799854289615189409812),(1463,114852565071885135562375219),(1464,3578961117264740745241),(1470,74659729681894429093560452),(1472,135254427377704),(1473,38690238323562511285649468),(1474,1612345298226061350),(1479,1071983720075436198),(1483,13208332683067894841382),(1489,129757876101284),(1490,102762974748764479068282905),(1492,118780098020886115820675078),(1500,15571026046),(1502,139104999932061),(1505,128657491853352),(1513,990910679573217413),(1514,75566940325728392431321220),(1515,107599010100150317097525289),(1517,139100905013276),(1524,14462819353826145992710),(1525,1148555360443678783),(1528,131957100593356),(1532,139104127500352),(1533,139105066909760),(1534,1139548160853319900),(1536,170428261982233),(1541,6287740115727709995855576563843076),(1547,131954079268892),(1548,628911625031406149845175746576),(1555,262472608284849956899566780422),(1558,1148553161084854494),(1561,33249297426094277888909337),(1566,102763306790157805840179220),(1567,41543364920463858403387307941611061410),(1569,71782125306129033434434345598039244868),(1570,140203102314697),(1572,9408924974860010389679),(1573,2924855),(1577,1396242332483207209),(1578,1085495068914458787),(1579,2048741269480400219812491260272662),(1580,1085495068914647213),(1581,2352977417163207235203741757112328),(1583,1044962122311188642),(1585,487338852667256153535083375946199657160712),(1586,1135039056150536257),(1588,59489240989777104305813159375188410409),(1589,1022435876964696212),(1591,1148557008368713906),(1592,1769950940862922756),(1594,84628054184646193965113349),(1595,9408852907919050186912),(1596,12013912231),(1598,1139543212447015100),(1600,33249297426078882578448425),(1601,72846340934460285912645768),(1604,11806492721257092972575),(1606,1139548159779446972),(1607,96718788498638895332065325),(1608,1139543212245614718),(1611,17114816570),(1613,1148553159808393279),(1614,32644797613773472538140713),(1615,135256105296073),(1616,871548477895258300936769216537),(1618,135256105197769),(1620,10330505461644010897416),(1623,96718788372538105631416337),(1625,32734835854152893439095506549613412412),(1626,118788399055721483940708356),(1629,8302007727798409789597),(1631,31434358922440823179231240),(1632,1013428677710069917),(1635,1139541012483776675),(1636,12819161250),(1640,66498890031626627358703748),(1651,702614872546091032),(1652,8080529691580627828893),(1655,9408965512754617909466),(1656,84628386437713650757320721),(1659,107598235323386772274618404),(1660,66497819940297229112336524),(1661,871548476862218111511356252177),(1662,619044377214708616912591798437),(1663,96718788498638895332040745),(1665,107598678076772488548261924),(1668,56629748113433),(1670,126457259827301),(1671,14020592919508079575100),(1674,1860113094102368297),(1676,89464237222574612355031065),(1677,1085498367650930864),(1680,1035937872303824921),(1681,139104999809212),(1682,140204712763580),(1683,1080989268317118505),(1684,1080973868644245529),(1691,1139527816330846334),(1692,8265145767598100816027),(1696,125358553669749),(1697,8117540287063193190533),(1698,9408924974859943542985),(1699,9224480048271284650147),(1701,1053968771273293926),(1702,8634058123378244501636),(1704,1053968221517553861),(1706,76776124651994072762384510),(1707,67707963312574717930692756),(1710,9408947492308190380210),(1716,132506520846462),(1717,128657491853336),(1719,9408695264887715373203),(1720,9408924972109150945425),(1721,140204578537635),(1722,75566940483363176556175494),(1723,9335137994716479037604),(1725,76776124651994073097543806),(1732,1540279455770124307),(1733,13134644787066249257001),(1737,68916741670855888258506900),(1749,127008962674888),(1750,139104396026044),(1754,76473450488741795987030100),(1756,93998484003065591866474546),(1761,23021148760014644191595623666231735954231065100420),(1762,126034796807880085240053796),(1766,1062978720246833316),(1770,1139539363417530432),(1772,9335119983066211524672),(1776,139104395436056),(1777,89464237222583958203867144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2462740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d4351867309b1 0x10e43f682e908fe 0xcbc37086db1226 0x73401185390656) (w 0x171c32d8517039e 0x35a42be88b702d2 0x5ac41388a91772 0x22b422a80e7057e)) (q (w 0x22cc09688bb194a 0x3d605f80bd000a 0x1b4438480f71941 0x14c07a845f116a) (w 0x1f1c40280fb01fe 0x42c38787650f76 0x115428888b906ae 0x3294456835b01ce))) (q (q (w 0x4b400288b31176 0x220c451816b0d66 0x185461940f5813e 0x244c09d84d309ce) (w 0x145c27581cf039a 0x15f445b882502d2 0x1a045188d691552 0x4b445d8ca5115a)) (q (w 0x48427b410f8d66 0x1ebc315814d07b6 0x134c61984450bee 0x7341878913049e) (w 0x145c0b48019039e 0x19ac05988b71a1a 0x14c087845f116a 0x3fc05e80c5017e)))) (q (q (q (w 0x1c3c3b287bb01f6 0x144445c83570216 0x3294456835b08aa 0x4b400288b31176) (w 0x39c340816b0d66 0x139c09a86be818b 0x1ab40c684a505fa 0x4b41668273191a)) (q (w 0x22f2085c6810d66 0x228c15f80f5018a 0x1c2204fc09f1106 0x1b441708b07139e) (w 0xcd402681fa818b 0x14c3a6825c809b 0x3ec07f830f017e 0x39c24e870f0eca))) (q (q (w 0x35d2029c45502d6 0xb241398b0316ba 0xb7c17080170d1a 0x3d600288b2817f) (w 0x204a087c5d51b99 0xdc208dc2cf04f6 0x1dea090c7690efe 0xfc1ce4123952a)) (q (w 0x26943be403f84e6 0xfc27680d31aea 0x9cc16481bd073a 0x6c03c811a807f) (w 0xb24103811f01b2 0x73c0e680528037 0x5a428b8019009a 0x2bac45c801986ae))))) (q (q (q (q (w 0x1acc096809f040e 0x5ac07388271152 0x28c42be88bd0586 0x22ec22a80f508be) (w 0x1a3401f88b7115a 0x220c359812d1052 0x13607a809f0036 0x13602689eb1175)) (q (w 0x144445c8d0d0031 0x1acc096809f040e 0x5ac07388271152 0x22dc1ad88bb115a) (w 0x6622988bd0586 0x22d400c84611701 0xfc00d8883009a 0x3d4359812d013e))) (q (q (w 0x35a200cc68d1052 0x12e461f401b8d66 0x32ec2418a2c809b 0x14e06c820708be) (w 0x298c0468ca91159 0x41411588bb0e96 0x27c103816b0d4e 0x209c45786b3025a)) (q (w 0xa6c3ab8ac301ce 0x19dc3a8875d053a 0x1d944f088b508be 0xb8413489fd137a) (w 0x22f400c8017056e 0x14c441407981ea 0x1d944f088b500f2 0x9a417089fd137a)))) (q (q (q (w 0x5c15b80f5013e 0x2d5a00cc8bd0032 0x12945e140539346 0x349435586ad0bae) (w 0x6445982d70d02 0xaba03cc005013e 0x1fac301408d961e 0x14ac478409f87a2)) (q (w 0x11f207ac5bb16a6 0xaec46e41318d16 0x4d60f8890b1186 0x150209dc1b9064d) (w 0xe5431b87670f92 0x196c0d685c71056 0x247c56f853c827b 0x161412a81ad0b8e))) (q (q (w 0x4ee0df813a828f 0x229a0a4c2e10b95 0x53648288c3035a 0x3320a8c5c702c9) (w 0x33634689dd0226 0x46a0b2c0d31605 0x16145eb40d181a2 0x1ab43428bf882cf)) (q (w 0xe8c2f941698d62 0x1a1c356417b8732 0x606332857282ff 0x2b3a061c0c30239) (w 0x62e23080a307e6 0x63634082d70d55 0x9cc35b84031609 0x14440418f826a)))))) (q (q (q (q (q (w 0x20c20cac00112d2 0x53c09c4199818e 0xb54124806d0bca 0x5cc15f8316839b) (w 0x7463458a9a839f 0x7420ecc4ed10c1 0x2daa0e8c6b3025a 0x78632e89a9139a)) (q (w 0x7c633985bf0d35 0x23ea0f9c1bb0fdd 0x24244f581f59a12 0x7de4538869120e) (w 0x7e62938cc90b3d 0x7ee0d28b030299 0x7de0fb88ed1211 0x23ec106cd09120d))) (q (q (w 0x21a44f58aeb0423 0x1d3c1084215914e 0x84645388690316 0x34c21685470fdd) (w 0x237210cc28901b6 0xea115c869046a 0x1d644d48c3d0192 0x5dc3d787a70dfe)) (q (w 0x285c54182f905ee 0x13441fb804101ce 0xee245865d0ce2 0xe0c01b80d10fdd) (w 0x2952068c2730592 0x19c0cc417784ea 0x354444886900cf 0x8c62c98b4a845f)))) (q (q (q (w 0x8be11780db1201 0x241453785930ab5 0x123405a423b9212 0x21a448088890cbe) (w 0x242c11d80db01aa 0xc401780bd045e 0x316c02b88a6816b 0xcc432f83f701ce)) (q (w 0x2f4117c86908b6 0x24244f588fb0477 0x2d448180db1202 0x118c2cc8c828497) (w 0x96668488a684a3 0x155c290890710d2 0x23ec12589050b26 0xc405a890304a2))) (q (q (w 0x96484802f004a 0x229c434870d0419 0x1024484835d06c2 0x240422f8214805f) (w 0x2412017c909005e 0x7dc480802f0476 0x122c2f3890a805f 0x1ad448540b588fe)) (q (w 0xa1c0b484d10bee 0x14a4215890d0ae2 0x198c2c68aeb0556 0x240c4848d09120e) (w 0x34c3f78869005e 0x1c3c50188a7004a 0x240406c88891062 0x2f4434835b045e))))) (q (q (q (q (w 0x7de017890306c2 0xa245be84650cd9 0x24142c98361004a 0xbe484802f03ee) (w 0x85648282191211 0x1d3c10cc259120d 0x24140178869042a 0x2f6c0b4402f83ee)) (q (w 0x29344ec890b08fe 0x1b1a0fbc3f7174a 0x21436e82950472 0x144448342158396) (w 0x229c10a83550473 0x3f426884d3121a 0x265c3788a83083a 0x1e643d189bd0f4a))) (q (q (w 0x23f447b865f03ee 0x118c4818449017a 0x39c230890107ee 0xbc47d88691212) (w 0x1b2c3388b508477 0x2934486879909a2 0x35dc1ba890b00ea 0x198c29082890aae)) (q (w 0x11244848599017a 0x24041fb84631206 0x241401788fb08c2 0x2f6c63e424b8476) (w 0x5b44d48a4d1216 0xfdc5468a7f0f4e 0x18ec2798b4084a3 0x33c14a80fb068e)))) (q (q (q (w 0x22244de86f11016 0x19c3cc87a30f3a 0x2d4485865d149a 0xa2414381cb1b5a) (w 0x944268890d114e 0x8ec482824b120e 0x166405e883501ce 0x240c43484491212)) (q (w 0x118448083f708c6 0x2872033c02f11f6 0x2d6229890104a2 0x1b2c24987bf01f1) (w 0x5b4418890b0e26 0x364217888902d2 0x2f4484837f016a 0x185a05ac0e709a2))) (q (q (w 0x3e6050807f07da 0xd7c33080b500b6 0x19b45dc88691206 0x19c4f5828715d6) (w 0x9401788fb0b32 0x6645ed40259212 0x24c3d7890b0de2 0xa3448082b1151a)) (q (w 0x16c0148027086a 0x1344073845301f2 0x2ee432586490cc2 0x944848aeb0cda) (w 0x2372013c90310d2 0x13dc16687bb1072 0x22245fc816d151e 0x11fc48484bb1552))))))) (q (q (q (q (q (q (w 0x1ef40fd8dc48053 0x1b2c11a84f511ba 0x1604014890b0cb6 0x10cc482847f0a2e) (w 0x241c45380250422 0x39c268890915d6 0x281a014c32b08a6 0x2fa431a826b1752)) (q (w 0x26a46788295010a 0x1ebc3d386f10eb2 0xf6c01489011506 0x114c1bf83810656) (w 0x192426881cb01ce 0x2ee4453890706be 0x240c0138aeb0cda 0x242441988fd11ee))) (q (q (w 0x9e48489eb10d2 0x9c47d8aeb0431 0xaa2013c90910d2 0x29c40b786c302b2) (w 0x182436e89068053 0x1a3c061402f8bee 0x19e48480990c9a 0x27bc033868d14b5)) (q (w 0x4640898025106a 0x63c28084be80cf 0x334346839b0c0e 0x242c46182c51112) (w 0xac409a8119001e 0xa9434782028133 0x1ac04c830113ba 0x44c033807f00fa)))) (q (q (q (w 0x2c1400e8669001e 0x4d416282731112 0x36b417a890b1186 0xac401380251212) (w 0x22242e78dd4803b 0x4d415c86ab02d2 0x230c158890911ba 0x1a04346813480cf)) (q (w 0x19c13980288133 0x242441a86610132 0x118420340b58562 0x67c47d86590172) (w 0x17cc0bd80570b5a 0x1cf468d862703ce 0x271c3e8824f0bee 0x196c2e38d8b0056))) (q (q (w 0x72c43489091216 0x53446189050b02 0x9cc334855d003a 0x30e01382b100ce) (w 0x2fe42e7847119f9 0x19a406186ab02d2 0x24240338273051a 0x741588027004a)) (q (w 0x93c2a540678aba 0x196c2e3802b138e 0x1a44347890b023a 0x2222061c1cb0d0e) (w 0xae40b48bfb097a 0x19c06188dd026a 0x241415889091186 0x108a033c55d003a))))) (q (q (q (q (w 0x5a45fd86830776 0x30e48486810bc2 0xbc47d872d0fa9 0x2404312890306fa) (w 0x12e41dd84b3077e 0x183468d40f988fe 0x4dc0868b5f010e 0x1bc349805b01f2)) (q (w 0xe641cd80770bc6 0x1424211405b906a 0x4dc0998d57043a 0x47434581150176) (w 0x20da05dc64f0ca2 0x243431382f3049e 0x9a434485af0b6a 0x47423980ba81f3))) (q (q (w 0xaf4444805b01f2 0x1604158855d11ba 0x222202dc90b034a 0x10dc1378901155e) (w 0xee41dd890311f6 0x178c21183e707ca 0x1a44347868d023a 0x6ec3f780c300b6)) (q (w 0x2424328864f051a 0x2414434802706be 0x19c0bb855d003a 0x119202dc2b1004a) (w 0x100c21183e707ca 0x19a43f780290cb2 0x20d41398b030376 0xe6c0128177004e)))) (q (q (q (w 0x2ee48485e300ee 0x2e4061c6690cb1 0x7343f7813704ee 0x3e601281771212) (w 0x1f74113873d14cd 0x93c12f802f040a 0xeec31686250846 0xaf4444806f01f2)) (q (w 0x178c29680bb11ba 0x7448280270736 0xac401281770aba 0x242402d88071216) (w 0x7cc14640bb80ce 0x3e60bb8657080a 0x34240c3846311f5 0x4445af8a0b00fe))) (q (q (w 0x242441a85e50272 0x1b4012817710d2 0x1c143ac829481f7 0x24041fb80e7021b) (w 0x19dc44480fb094e 0x23743f7827f057a 0x30c133827304ee 0x9c296811d01f2)) (q (w 0x5dc28b81cb10d2 0x242c32d82b1004a 0x19c484805b100e 0x2ec2ae801d120a) (w 0x3b42308a6a81f3 0x16dc31280ed8a0e 0x924036807d044e 0x9fc15e8889039a)))))) (q (q (q (q (q (w 0x9cc13b88dd0fde 0xac40128177004e 0x3ee48485d11216 0x17d42648c2d1219) (w 0x23ec231890309ea 0x3b421b89010662 0x1f243e0853f0656 0x1cd439d87a51352)) (q (w 0x2acc34c86970e66 0x189c1ed824f15f2 0x30c2d980a90c4a 0x145c2c088690892) (w 0x74482890b0cb6 0x9c33485d10aba 0x3e407d828d034a 0x242402d88070176))) (q (q (w 0x30e01282b100ce 0x39c13486770219 0x2e41fa82d311ba 0xa340dd87ef0186) (w 0x196c05d80f901f6 0x5dc02d88071216 0x74482851700ce 0x21a401289090562)) (q (w 0x243200ec1cb0aba 0x2404481809301c6 0x342447d846108c6 0x21a433483a31212) (w 0x16e00e80271216 0x7d423084630a09 0x173c35586a905b2 0x21a4013890900b6)))) (q (q (q (w 0x19e2c1880c80b7 0x23ec23185d31205 0x1d4c375881900ce 0xbcc041824f0eaa) (w 0x242c48688dd0c4e 0x1a2434785af0b6a 0x9c484805b0d06 0xa5202dc1cb10d2)) (q (w 0x131c13489051b72 0x1a2c346811d11ba 0xfdc32e8093121a 0x108a033c66f0c9a) (w 0x2fec3428bf907ca 0x2424033890b0d02 0x37545de40678aba 0xa5431a8ba48107))) (q (q (w 0x1c3c38889bd1352 0x2ee1fb80e70332 0xb2c6748d390551 0x9a416f88dd0d86) (w 0x30e14a829704ce 0x18ec135881b0d45 0x1bf42e48a5e81c7 0x332076c9cd0d46)) (q (w 0xb2c1468b050372 0x3b433b88dd04e6 0x241462c88c301c6 0x132c35f87dd005e) (w 0x2a0c064832b0992 0x1e04526841305de 0x1d5c3ac89a9139a 0x243409680c30ea2))))) (q (q (q (q (w 0x242c32e80930916 0x19c05d88890106 0x240448180e707ee 0x23f447b846108c6) (w 0x112401289091066 0x740e58869004e 0x37540b4401d80b6 0x7d202dc88917b6)) (q (w 0x243200ec869003a 0x2a0c1aa84d10556 0x1e9c033c0e71646 0x241c01384491212) (w 0xd842324083803a 0x2ee2758409004e 0xa5446e82f10ef1 0x23dc133827313fa))) (q (q (w 0x24ca061c0e711fa 0x13da066c2691802 0x2ea4269879507c2 0x32422c81c50ef2) (w 0x35bc48640e38182 0xa5c63882df17d2 0x104c19b80e3052a 0x16c6e1847f02be)) (q (w 0x2374524811304de 0xa3401b87ef019a 0x3040bb8cf10186 0x1bc43ac87bb0192) (w 0x1ebc3d281f705aa 0x23f447b80e700ce 0x102401288351066 0x74483845909d6)))) (q (q (q (w 0xfdc32f8ba51112 0x23ec2cc80831352 0x2a6448240e39212 0x166400e890701c6) (w 0x241a071c90911f6 0x119468480270b1a 0x13ac07183611212 0x67c08e40e38812)) (q (w 0xcac08c811314b2 0x122c1398413160a 0x131c48581350cba 0xac42cc85211b5a) (w 0x18c1bb862481db 0x18e54e86050d1e 0x139a01dc6cb0075 0x26c435f80a902f6))) (q (q (w 0x243404c802f016a 0x23f447b890b0076 0x241c33189091066 0x241448180e3003a) (w 0x33446e806300b6 0x7dc06480c10186 0xac407689050cbe 0x112401288fd11ee)) (q (w 0xfdc00e89070cc6 0x222404189a901ce 0x2404231890301c6 0x24242cc802708c2) (w 0x18141bb8a9e805f 0xee484805b153a 0xb7c2de8b6f13f9 0xddc16580651a8a)))))))) (q (q (q (q (q (q (q (w 0x30c066851111ba 0x24c17780c9121a 0x242c32e848b149a 0x33c4444802f0076) (w 0x1bc43ac87290332 0x1ebc3d589a9139a 0x39c033808301c6 0x2404481866307ee)) (q (w 0x11242308463120e 0x23dc2cc8027003a 0x3762017c90911fa 0x2cc6b4403b8bae) (w 0x18e33086b30b26 0x229c1ad8d090471 0x2c240f3406591f6 0x3282033c583170a))) (q (q (w 0x1b2c11540838d96 0x514323890d1216 0x117c481835b00ca 0x744838dab10d2) (w 0xbc4848593004e 0x104a00ec8a710d2 0x135c4d4899f092a 0x1be43a885190a36)) (q (w 0x9a41798a430cce 0x19c407383f70cbe 0x5040488778804f 0x3fc0f381eb151a) (w 0x1f1c378873d0f4a 0x65c28a853f1886 0x7ec13982cb051a 0x16c485802711ba)))) (q (q (q (w 0x31c06480c11112 0x24341fb80e7045e 0x198c2c68049153a 0x9441988fd11ee) (w 0x197c22d858500ae 0x23ec00e89050662 0xd744538869005e 0x257455840279212)) (q (w 0x145c198865f0b0a 0x23ec013820c8093 0x9e4538869005e 0x5342c68049120d) (w 0x9c48180e30176 0xbc47d80571212 0x744828869114e 0x16c0b680fe804f))) (q (q (w 0x1b2c3ab890b1586 0x12607382351486 0x18f41ff80230ef1 0x11040f382f90c66) (w 0x26f43d286eb13e6 0x3fc12b870f0e2a 0x161402b816d18ae 0x8e26880e708aa)) (q (w 0x10421b82df0099 0x193432985290066 0x242c0cb89bb0d96 0x222402d84ed0596) (w 0x23f447b88c30046 0x23741398905106a 0x34244838a9d0092 0x229c02b84551212))))) (q (q (q (q (w 0x242c3df80828047 0x193407f88070e26 0x2c0c444819702da 0x1634331886901a2) (w 0x8a020c8ed1206 0x12446e804103f6 0x2a74476890309a2 0x243448386630b1a)) (q (w 0x19422a8d0901ce 0x74013890106b6 0x21a401788fb00ae 0x764848025114e) (w 0x4419183270861 0x8e1d280130012 0x961a2833f1a99 0x9e29f851712f9))) (q (q (w 0x1b02017c6611949 0x340a020c6890d42 0x7fa024cb85138a 0xf0c1a9404d86ae) (w 0x11e457f405b805a 0x69c0d5899e80cb 0x1f244e68abc8107 0x1f240d681508123)) (q (w 0x165c4a44093939a 0x4b464f897c8133 0x2d6000812c8167 0x2ee34586891a95) (w 0x1f9a036c06d01ad 0x21ea060c1bb036a 0x364061c963000a 0xb54060828c818f)))) (q (q (q (w 0x10d424f8d508193 0x352a066cd5d0866 0x71c65a40d18bae 0x35e1ac85eb0eea) (w 0x241a071c27713fd 0x129406840ed8186 0xb5c35686ab1a4a 0x44c0868101da)) (q (w 0xacc5b840d1920e 0x22e412a887b11de 0x3e606888d5120e 0x25b406e86a71135) (w 0x21ec45c825501f2 0x241c47780d111aa 0x2c436b40d181da 0x1bfc14e8ac901fa))) (q (q (w 0x1bac56181c5038e 0x32fc0b181750eba 0x1bcc3a887550eae 0x15c69089fd01ce) (w 0xef4059857d1276 0x9a44a7892110a2 0x19dc15b80ed05c2 0x21ec47780d112fe)) (q (w 0x241c00088b904aa 0x2c45b8896c8163 0x3444bf82b704aa 0x241c43d88b911de) (w 0x278468a87648163 0x25fc15b82e104d2 0x21ec45c88ef01a2 0x174407a40dd920e)))))) (q (q (q (q (q (w 0x352c05d84af0c0e 0x2f463b86d31136 0x3fc07e815f02d6 0xbc49d8d2100ae) (w 0x2b0c14d81ed12fa 0x39c3a887570eba 0x3744b6845f13fa 0x21ec45c80b111aa)) (q (w 0x2604170826910a6 0x241c15b80ed0002 0x23bc068897f0cee 0x2ee22f80cc8163) (w 0x44c0801b12f9 0x15c57e40cd920e 0x5e406ec25501a3 0x21ec45c893b01ce))) (q (q (w 0x1b44066844908c2 0x35d416080bb12da 0x214c01f852511aa 0x44c0868d0cb2) (w 0x2c41398907016a 0xe8c2d98cee8177 0x9cc34686590a5a 0x171c12a8a14819b)) (q (w 0x2c458188d51172 0x2352076c65b120e 0x1da41ca89e1017e 0x21ec45c88310e26) (w 0x5cc16180ed017a 0x3340cd84ed1136 0x196442984eb0da2 0x2d400089810d1a)))) (q (q (q (w 0x25d40588273120e 0x2fe4bf847f0176 0x171c12a80911451 0x25f2066c65b035a) (w 0x23545818d93194a 0x1046ba82df019a 0x352c0b582c30a56 0x21ec45c857d1136)) (q (w 0xef466084ab093e 0x25d405f896d08be 0x25fc429847f0176 0x44c0868d0cb2) (w 0x2c41398907016a 0x10c414482228177 0x117c017843317a6 0xc3c4b6897d049e))) (q (q (w 0x16e415382df13c2 0x1a3413980b50cb2 0x21ec48380011302 0x89205fc0b10592) (w 0xbc5af843107a6 0x16f44b6897d08be 0x18ec54086a30da2 0x1d9c4de89cd18a6)) (q (w 0x25d432d88530eca 0xa9c17e82df1172 0x2d432c85b90592 0x2604058868d04e6) (w 0x11aa066c9070002 0x278405f896d02d6 0x16e415382df019a 0x1a3413980b50cb2))))) (q (q (q (q (w 0x21ec48380011302 0x2fe46a80b10592 0x14dc063811b0191 0xb2405f82c31136) (w 0x9cc14c890711aa 0x278443d40bf8162 0xe421b40cd920e 0x4940e780bd0416)) (q (w 0x40c44d891702e6 0xb7c15382af0596 0x1db439387cb019a 0x1b442ff88111016) (w 0x1a3432c85b90a2a 0x9cc05a80011302 0x241c160865b0162 0xe64ba80bf0b8e))) (q (q (w 0xa1c1a7839902ad 0x2f4c21880b301a6 0x25b422f8cc10866 0x1a3432c85b90072) (w 0x241c05a80011302 0xca01cc0b104e6 0x10dc156819b0226 0x214c06382cb09da)) (q (w 0x44c0868d0cb2 0x2c41398907016a 0xbec02f8612817f 0x55c15381d109be) (w 0x23c406982870a56 0x25b422f83bd0866 0xe405f889b0926 0x1a3432c88530b72)))) (q (q (q (w 0x241c05a80011302 0x2c0201cc0b104e6 0x39c0bc805704aa 0x117c43d88b912da) (w 0x23c449d82c10892 0xfc292898911aa 0x214c32c80bb0072 0x260434680b504e6)) (q (w 0x25fc05889070002 0x25f42c983bc8073 0x17e00086d112da 0x39c0b58d2101b9) (w 0x311443d88b91276 0x2ee48380011302 0x28c12a80d11275 0xd7c00c80e708a6))) (q (q (w 0x17c05d896d02e6 0xfc46a897f0582 0x2d400089810d1a 0x4ec276889b120e) (w 0x2c442980390806 0x31c064405f90f6 0xb0c160889b11aa 0x2ee0588273120e)) (q (w 0x1e944c680d70885 0x15c028804b137a 0x114c1b28afd0eca 0x35d2025c0e702f2) (w 0x13b4581815703fa 0x9cc42982c90182 0x44c0868d016a 0x100c20080b1120e))))))) (q (q (q (q (q (q (w 0x24ec39a8d18816b 0xef42be80b30126 0x2484428804b12da 0x100c05d897507ea) (w 0xe405a88d512fe 0x44c0805f0032 0x157c010404b920e 0xcd465f89bd038e)) (q (w 0x247c0a3830b0e66 0x24ec690805718ae 0x25f41de802f0afa 0x95402586d112da) (w 0x214400c80e7035a 0x44c0894f1242 0x17c4ba897f120e 0x21ec01c80b511aa))) (q (q (w 0x44c080b10216 0x8648380c3120e 0x291a01cc67507f1 0x97c624404b8916) (w 0x21f469488ba80bf 0x50c00288348127 0x163401040b18fd2 0x2d62c380208167)) (q (w 0x8205dc55d06bd 0x157429640bf8a42 0x30e2ae89b88183 0x82063c56f0041) (w 0x15c401040c98c12 0x3462bd8020819b 0x8206bc55d0c25 0x164401040dd8b1e)))) (q (q (q (w 0x3d6331802081db 0x8207cc6650041 0x15742cd40fb8b12 0x436294802081fb) (w 0x82088c60f0041 0x1d3c010411583a6 0x46e59980208233 0x8208ecaeb0041)) (q (w 0x317c01041259746 0x50e4ca8020826b 0x820a2caf70041 0x26c4010414d8a22) (w 0x58e39c802082a3 0x820b4c2ab0041 0x2e3c010416d9532 0x63e2ae81d682eb))) (q (q (w 0x820cccd450041 0x65c010419b9ae2 0x1ce2ae8072832f 0x820cfc8210041) (w 0x1d401041b98c8e 0x7162ae884280eb 0x820e3c55d1005 0x157401341818302)) (q (w 0x860fc8020804f 0x1fca094c55d0251 0x2c05841cd9a12 0x532058c00d0006) (w 0x1edc02387c3039a 0x2c0068003002a 0x73600087ee808f 0x2c0068003008e))))) (q (q (q (q (w 0x1f0c0178014808f 0xc023878f0162 0x2c0e6800b001a 0x179a001c00d0006) (w 0x1fa43ff8c6f0506 0xc9c19487ef000a 0x4b43cb400b8006 0xb340bf400d8006)) (q (w 0xe841b1800c808f 0xa043e18397073e 0x342403a400d8006 0x2c60018329064a) (w 0x1f7c0b581db0019 0xc8c21a80bd1456 0x143f4800101ce 0x520bfc003064e))) (q (q (w 0x5fc230878f0162 0x434a87c30032 0x67a0bfc0050fd2 0x10d4006847f0aa2) (w 0x1154224878f19a2 0x1fa4193832302fe 0x43e18019000a 0x1e3a006c0030d2a)) (q (w 0x1fdc00a83eb0162 0x43e183250da2 0x1e3c22a817e8163 0x3432d87d90146) (w 0x43e180190162 0xc9400287e90d2a 0x1eb44038014801b 0x2c4a886a704aa)))) (q (q (q (w 0x143f483a105c6 0x343fa8c6f0d02 0x1f0c03c8329064e 0x1fcc005c0030002) (w 0x2fc07d8556801b 0x2c63358134802b 0x296a043c003010d 0xc5af417f8006)) (q (w 0x7460018a70839b 0xe5a0e9c003146d 0xc40441d78006 0x7ae001832683b7) (w 0xe7a0f9c0030741 0xc5ea41f58006 0x7e60018d7483ef 0x2b2a0fdc0030ffd))) (q (q (w 0xc1a341ff8006 0x82e00188f08407 0xfa106c00307f9 0xc047403f8006) (w 0x5be001816e811f 0x92019c0030065 0xc09d40258006 0xe00180288277)) (q (w 0xa625b84a517e1 0x55a108c2070bd9 0x3e00781fd036e 0x55e0968ca512dd) (w 0x5740e8823f05fd 0x1b0435f86270152 0x86606486be8153 0x240a10ec2d91a6d)))))) (q (q (q (q (q (w 0x1082115c9730002 0x25ca09dc4030276 0x240c000896f02d2 0x8be335846106b6) (w 0x3d408689a5001d 0x8bc08e896e846b 0x22d40ab81c6845f 0x55e115822f0d66)) (q (w 0x55c4af80051205 0xfdc321849082af 0x55e0ab8876838f 0x8ae07c80c90d81) (w 0x2d605a80bf0301 0x1c20eac23d03a9 0xf2431681bf0136 0x176c1a083e50ab6))) (q (q (w 0x1ac0bf813280e3 0x26e06d85f880d7 0x3552099c3e50331 0x5fe69186ad0bae) (w 0x12942148a930365 0x28646488593096e 0x123c27f41b3825a 0x25461341bf87ba)) (q (w 0xd6a04ac4ff09f2 0xbc464422f82c6 0x250a11cc8d7119e 0x447e423b800a) (w 0x55a124c95b047b 0x117c0ab424b88c6 0x95e256815684a3 0x55a12cc4b502ad)))) (q (q (q (w 0x12c40ab425d895e 0x99e255815684bf 0x55a135c3e702ad 0x141c0ab426d89be) (w 0x9ee24f815684df 0x55a13fc4a102ad 0x142c0ab42838a26 0x55e28681568517)) (q (w 0x139a147c4eb0985 0x13ac0c2429f89d6 0xa862758464830b 0x1312152c4eb097d) (w 0x13ac0c342ab89d6 0x7c632d81f0830f 0x6ca157c2c10729 0xb0409e406380c6))) (q (q (w 0x9e32d8026827b 0x1c2048c65b0121 0x196c16d40718b2a 0xae612b86ac8367) (w 0x28c443884610475 0x23f400080ed12b6 0x3a647e80e90477 0xaf6059835b02d1)) (q (w 0x250c47e800510e1 0x256c15e8952858f 0x642074c23b01d2 0x42c22388e505c2) (w 0x140e5894301ca 0x23f443880e700f2 0x3a41e783d1079a 0x29c14540e58492))))) (q (q (q (q (w 0x53c0c140e982ae 0x10cc074847d01b2 0x1a2c200827b02ae 0x42e11e8bb881d3) (w 0x16644988d0910e1 0x42c4a9811d115e 0x1ea41e5410b84a2 0xf3447e817901ce)) (q (w 0x21c40858453079e 0x55c36888fc82af 0xb1c07289570216 0x219400288c281cb) (w 0x21f405981808217 0xa6c3af87531576 0x218c170826902af 0x1abc43f82b70cee))) (q (q (w 0x6740d0812f1ae6 0x8841148ac503da 0x6d4000888105aa 0x33c3f981b710ce) (w 0x21a097c00501aa 0x63c08a826502a2 0x21e41fb817c822b 0x4540d18b61021a)) (q (w 0x85c03780691ae6 0x19dc32e826910c6 0x55a034c1b710ce 0xb840f6819d0342) (w 0x45633b82b704d2 0x220408a8069044d 0x219c17088630002 0x2ef2034c005036e)))) (q (q (q (w 0x1a443f86810102 0x6d4000888105aa 0x33c00287f304ea 0xa42034c12f01aa) (w 0x2aec08681a30386 0x322097c26905c2 0x4c435f83f502fa 0x21e46b9808b04da)) (q (w 0x21f42ee85e30ba2 0x1a8c08186d108fe 0x1d744e6829d0d3a 0x4b408a812f0ea2) (w 0x6d444082e104d2 0x19dc15b85bd04ea 0x219c000865d10c6 0x35406787f3036e))) (q (q (w 0x179a034c069000a 0x6d4034887f0102 0x1400087f31102 0x42c16a80cf01aa) (w 0x240064069803a 0x4e00880130103 0x1ba4067c0010039 0x40e0728a3881ab)) (q (w 0x1c8a08ac0e50f15 0x3943b7412f81ca 0x55e0728a108263 0xfea0c1c0e51815) (w 0x3943bc418f81ca 0x67607287768323 0x6ba0d1c0e50d8d 0x3944cf41af81ca))))))))) (q (q (q (q (q (q (q (q (w 0x6ce07281b28387 0x852041c0e50105 0x72461340e581ca 0x7b607c82188393) (w 0x1ae348811700d5 0x1ac13880370fd1 0x6dc16782731456 0x45e125835a80d7)) (q (w 0x6de2f185d11001 0x233a10ac24b1099 0x3ce2de85e101e6 0x49a10bc5df1b69) (w 0x11e436141278dd2 0x17210cc68b14ee 0x8a647c839d016e 0x1964061822b12c9))) (q (q (w 0x17405b80b9051a 0x35bc3f440b78d86 0x80411480b7006e 0x9cc36182a70552) (w 0x200205bc2c90d1a 0x259c3558d230bae 0x18a404e82248173 0xa8c4b281b7039a)) (q (w 0x198405b81d10d7a 0x11e4139800f02b2 0x55a04ec2c90d1a 0x27415440b785ce) (w 0x1af4164868d04e6 0x89600089008403 0x1a1c05c422992d2 0x8a205cc2c912ce)))) (q (q (q (w 0x44b4409d813a 0x574154868d0477 0x8f648082730592 0x18a2124ca2b166d) (w 0x16f41ed8965039a 0x27343e085ff09f6 0x5cc24987670ed6 0x92444a87090586)) (q (w 0x29dc0fe82df03a2 0x8a43468201055a 0x132413982c90da2 0x8f604e823d1202) (w 0x259c05c846f1475 0x2e61648299040e 0x11bc1528b4d12c9 0x1a3453b81d30d2a))) (q (q (w 0x2e41148201047a 0x1ac0c241d3813a 0x1ae05c823d03a6 0x20040e88b3512c9) (w 0x1a34100826d14ee 0x274169806b0452 0x1da035c2730592 0x101449a88010b32)) (q (w 0x21d432c87dd033a 0x7b461680c10dba 0x22cc1398845122a 0x74435f85f71202) (w 0x1ac34686610d86 0x25840da81bb0fd2 0x298a03bc965037a 0x6743848935042a))))) (q (q (q (q (w 0x1b744b387dd0eda 0x24544b281ed145e 0xb7c35f85f7108a 0x22cc035868d0d86) (w 0x225443a86611202 0x9cc03b828d0cf6 0x164c4fa409d8592 0x2744b089650173)) (q (w 0x198436181d100ee 0x1ae346806b0592 0x8ea03bc2c315c9 0x21d2035c90100d6) (w 0x19dc368819302f2 0x27648082e1056e 0x1afc55d85f70089 0x1a2c04e826d03da))) (q (q (w 0x41708969025a 0x9a46a089611202 0x6dc03588e91166 0x27606b86be808b) (w 0x2592022c04512c9 0x2592022c0450bba 0x11602289670bc2 0xc4405980c901dd)) (q (w 0x20444de876d1576 0x1d944f040d7900a 0x2aec43a89bd042a 0x1a746a0816d1432) (w 0x19dc33088b301ae 0x1140c68967056e 0x1ac47482e104d2 0x35e114890112ca)))) (q (q (q (w 0x3be2cc884d0165 0x19b408b821502d1 0x2594459887501de 0x4b40c689670da2) (w 0x35c022800112d2 0x3bc33640459202 0x409689e1042a 0x240455d89bd0eca)) (q (w 0x48206bc8b310ea 0x24d44f0858500ae 0x45c1bb887507b6 0x2584224862506aa) (w 0x2cc08e80c9029a 0x9a417080d702da 0x6344b388b3056e 0x2594480800112d2))) (q (q (w 0x1142de806b11d2 0x1a2c3448800808b 0x32406e81330152 0x41c08481c280d7) (w 0x415e896881af 0x225206ec9651202 0xafc10b85e70952 0xabc18789670562)) (q (w 0x5e412a849d0eca 0x8ac34688e881df 0x1ac07782df05c2 0x11241aa811701ba) (w 0x233c059811d02d2 0x25a4459812d008a 0x2594035c9010002 0x265c4c680e481bb)))))) (q (q (q (q (q (w 0x1ccc58589bd0f4a 0x92c55980e702f2 0x24542cc866d0892 0x233c12a81ad025a) (w 0x21d406e8581008a 0x240400088b312c2 0x3cc35540e592ca 0x31a44748635059a)) (q (w 0x145c12a812d15d2 0x1ccc4cb89bd0b02 0x1f246c589670dd2 0x24d402b8de30e6a) (w 0x21d406e896101ca 0x11446789691166 0x3764b289010002 0x3960f28b091709))) (q (q (w 0x642077c2bb1335 0x54414f40f3866a 0x1ac43a410783da 0x263417381a280d7) (w 0x26f43d28295052e 0x1b441578afd0eca 0x23a40ef89670582 0x72c22481790412)) (q (w 0x164c5dc821504aa 0x233c48a80e700f2 0x8944b480dd008a 0x11643a806b1202) (w 0xb840a489bf1059 0x376022896480d7 0x1aa2084c4a91779 0x12a46bd412184ae)))) (q (q (q (w 0x4cc3748bbc8267 0x5b62cc8bb88267 0x1ba409985cf0201 0x4ce12881948203) (w 0x1b410684030f85 0x64616a82510706 0x6420c9c1791101 0x6540b588a104ba)) (q (w 0x57e0af81931102 0x5fe374817f0d55 0x32c19c841b0dc9 0xa2c20081548197) (w 0x94412b8b430506 0x2ee431186a882ab 0xd842978155130a 0x9444c386e904ae))) (q (q (w 0x6460ec887482ab 0x7aa0c4c0010311 0x125c0f041938806 0x68e237829e833b) (w 0x7d40eb82ab0045 0x15fc67b41b783e6 0x17140ab41d38a2e 0x786345829e83b3)) (q (w 0x5a20cfc24b033d 0x34240f5c0b3045e 0x230c00088db0472 0x228c467886511ae) (w 0xa140ff410b8216 0xa9a0f9c4610132 0x31d202cc6c100b2 0x1a3402c41ff82d6))))) (q (q (q (q (w 0x19cc33a811480b3 0x8060ae829e822b 0x85635f820d8d82 0x85e29282790cb1) (w 0x10dc41d894d0519 0x4fc1748292844b 0x5660ac829e827f 0x8a61a280db0869)) (q (w 0x2a607c80c90151 0x836303820d1859 0x27c3f184cf0261 0x158411b8b690c06) (w 0xf628b803d172e 0x1b02098c2cd0571 0x8de306862b047e 0x1d9c4de89cd0c61))) (q (q (w 0x95401542398eca 0x2ce417381d88057 0x32bc64485ff1652 0x1db436884930e12) (w 0x7663ea89cd0fba 0xddc31581d50029 0x50c06480b506ea 0x72628e81c8816b)) (q (w 0x69412a82310215 0x72c2c18ab103d2 0x1b140f086c083ab 0x265c2a783aa83c3) (w 0x2642118c3570f4a 0x159c2b285f717d6 0x42a11dc9bd132e 0x48c53c423d9696)))) (q (q (q (w 0x75c0fa82aa8247 0x7d632d80c483af 0x2552124c179143d 0x21fa132c2b7056a) (w 0x7d443042718492 0x994138824910f2 0x56c59d8017003a 0xe8c23a80e30086)) (q (w 0x100c21a83bf0556 0x80a021c40903ae 0x3a04cc09901a6 0x1a340fc81fd03b6) (w 0x9cc1648b030136 0x1e603c886281c7 0x1d9c09289cd1a1d 0xadc17083d70472))) (q (q (w 0xf141e3822682b7 0x6dc0fe81db0556 0x2c0c04d81650856 0x7ac43e41b78592) (w 0xc1c27c41d78aa2 0x1f6c61387c1158e 0x1542e285bf04a6 0x114402480e5170a)) (q (w 0x21bc2c181cb00ce 0x196c43e8ca503d6 0x1b44435881f0cc2 0x73c0d281908093) (w 0x8ec399876503ca 0x7ac2c181cb06ae 0x2204346812d0812 0x5a033c2550002))))))) (q (q (q (q (q (q (w 0x3164085806700d6 0x6c0f585930852 0x1b440c5886f10fa 0x396000888110fe) (w 0x6b400b80e30215 0x196c02481d7034a 0x1b4423f80e510f2 0x4440812d10fe)) (q (w 0x3544fb40e390c6 0x62e00280dc81cb 0x6460c0864d0151 0x75e0b181eb1a4d) (w 0x76e43c80051209 0x11c17f420392c2 0x18ac0e6823f02f6 0xddc0a881070346))) (q (q (w 0x19340cf86c10d7e 0x534064819102da 0x11e07c86b30302 0x5e4073845315f9) (w 0x606000886881f3 0x6464bd80011209 0x2202132c0cf1309 0x7bc2d441818302)) (q (w 0x86404641ef8bf6 0x11e423b821704e6 0xb7c1708c9b002e 0x1b4411c408d8d16) (w 0x85e16184930e12 0x23430380710115 0x9cc05e86c1073a 0x132400b8a0d0d1a)))) (q (q (q (w 0x85c64d855105be 0x5b422483f7016a 0x4b42cb886310fa 0x1b4424980011102) (w 0x1a5408f828f10d2 0x752038c8750cba 0x2a419584ff06d2 0x16f45928aef0f82)) (q (w 0x9343b387690ed6 0x5cc1618255039e 0x164c22b86d10926 0x197406280170d1a) (w 0x6f44fa8002839f 0x9cc0e7810b006a 0x4b406280170d1a 0x164c00088810cba))) (q (q (w 0x1c4437886910fa 0x159a01ac86310ea 0x189c63185f703ba 0xc5c2ff824f0b7a) (w 0x265c3b689cd0efe 0x1eec3e287bd0f7e 0x42a038c58306ae 0x95431681cf8bba)) (q (w 0x7242b041d5849e 0x18942fb87d70ace 0x1da44e685ff0b7a 0xf6c0ea83170ece) (w 0x6fc27f89e319f6 0xd5c431858300e2 0x1124437835b0286 0x21f400d802f0b26))))) (q (q (q (q (w 0xb0c40f886b006a 0x124c0b980011102 0x1c6a00dc8690da2 0x42a01acd6f05fa) (w 0x97c6b54071837a 0x1b44025414384fe 0x197c19888fe837b 0x21e443183570992)) (q (w 0x4b42c980b3185a 0x21d42cc886f089a 0x72635982570286 0x18646b5826d0d7d) (w 0x4b452785df0b9e 0x7260e486810d66 0x1acc30d812d0d7d 0x173c6b5826d0d02))) (q (q (w 0x8c43e341dd8bbe 0x21bc43a857f13aa 0xa2c096824b04a2 0x145c2de86b303ba) (w 0x173c6b5826d03da 0x2ff443c8a4f0bbe 0x9bc51841dd8d02 0x7240ee81431546)) (q (w 0x2d9464041438302 0x6062268357158e 0x42a0a1c14310f9 0x56436441c985ae) (w 0xaa41538129147a 0x1ab413f803a8253 0x7ea01dc2d7031a 0x1b406c838315c6)))) (q (q (q (w 0x56610f810a80db 0xf2072c0e50215 0xdac4ea81f1075a 0x26cc40583ab1516) (w 0x1e743d289970e16 0x15fc20987990f3e 0xfdc245865d0662 0x21f201ec3570896)) (q (w 0x25940eec909000a 0x7c616a810a83db 0x42a0ddc1bb0215 0xb2408541b5836a) (w 0x8662f0810a83f7 0x42a10fc5e30215 0x1bc08542218442 0x89e113810a80df))) (q (q (w 0x42a118c20704c5 0x81c2f741fd83fa 0x86e10d810a849b 0x17c2127c5d70215) (w 0x9840854257840e 0x98652b810a84bf 0x42a131cb030215 0x22ac08541cd839a)) (q (w 0x9e662a810a84df 0x42a13fca0b0215 0x2d74085428399f2 0xa3e1c1810a8517) (w 0x42a148ccc70215 0x1794085429395da 0xa5e517810a852b 0x42a14cc9df0215)))))) (q (q (q (q (q (w 0xb44085429f85ea 0x88e111810a8547 0x42a01bc0370215 0x43c085403f807e) (w 0x23e047810a821f 0x42a152c7170215 0x594085417782ee 0x5ee103817a82cb)) (q (w 0x42a02fc05f0215 0x8d4085400f801e 0x26e04d810a846b 0x42a05cc0b90215) (w 0x5fc085422d845a 0x49e093810a82ff 0x42a0afc15f0215 0x81c02c418d831a))) (q (q (w 0x6de0db810a80b3 0x42a01ac0350215 0x1b4085403b8076 0x7ec0fe822680db) (w 0x8c34983c10786 0x8e32784310416 0x97406c82510865 0x10e4019828c8217)) (q (w 0x36414786570806 0x9440f8810b04ba 0x4b465282648067 0x42e00e8001032a) (w 0x9944408d090165 0x9445dc810b1282 0x740008195117e 0x7f610282268217)))) (q (q (q (w 0x816122823f02b1 0x1b04120824702b1 0x5340f64159840a 0x12444e281d2840b) (w 0x21bc0f6816903a7 0x102412581170cd6 0x21ba103c1a510c6 0x1acc0b6811d03a6)) (q (w 0x76c10381ed03a7 0x102408581a500e2 0x2f41a6420790c6 0x19dc0e3422784c6) (w 0x72c113801704d2 0x7b40b6811d10de 0x21fc32e88630812 0x71e08586b3040e))) (q (q (w 0x71c43c8d6903d9 0x71e204810b0d66 0x193432a800303f9 0xa7c02f8031136a) (w 0x8f413c82990172 0x198408781ed039e 0x13c0d940318216 0x17146c489a90f92)) (q (w 0xd343ea81230e6e 0x72c24883570e32 0x814027c5850662 0x19ac437803103b6) (w 0x71c224824b022e 0x21ac431887f040e 0xc6204810b103e 0xc601880050039))))) (q (q (q (q (w 0x8d202fc1bb0325 0x13443740b98d1a 0x21f42c9802f10f2 0x94c2d2809e809b) (w 0x41435386dd04b6 0x20f44478939013f 0x27c4bb41059a12 0x4140b68855113a)) (q (w 0x2b3c049409f8d66 0xa74026809f1ad2 0x1d543ae87290536 0x9a417081490ea2) (w 0x1e43598bb90cc2 0x364a026c2b70cee 0xa240dd81b50326 0x944019804c813f))) (q (q (w 0x74085803101ba 0x27f40b58b0c820b 0x48e02b845501ce 0xb8449e887d113a) (w 0x4140b1814504d2 0xc406e803304a2 0xce085801d00f2 0x2e404f81f904c5)) (q (w 0xfc139825102c6 0x27e08586610d1a 0x212074c26d01d1 0x25dc07380271896) (w 0x5b413782df10fa 0x1a94133832b034a 0x82c0fb8435051a 0x27c00781f90326)))) (q (q (q (w 0x9cc04d868d007e 0x15f43308033002e 0x7403c86b31772 0xc406e825101d2) (w 0xbc27840278216 0x5144c140339306 0x37403c82510066 0x9c43f810b0062)) (q (w 0x62c01d4027803a 0x9c37482b90286 0x7b2013c10b0d66 0x6a406b4031828a) (w 0x17142df81d30196 0x164c14e86a303b6 0x1d744d487c9139a 0xc40a4875103da))) (q (q (w 0x207c3598bb90afa 0x125c33b865d10d6 0xb84134807910fe 0x602018c0dd000a) (w 0x21bc102803b8b06 0xb84018824b022e 0x14330807904d2 0x14158886101ba)) (q (w 0x5f4102408581ba 0xa8c13482e103b6 0x1934142866b00f2 0x1974042868b0cde) (w 0xfdc08b824b10fe 0x5c0f888610062 0x9c15881c903f6 0x7408580dd000a)))))))) (q (q (q (q (q (w 0x74128804c8063 0x9c0f881fb002e 0x21fa026c10b0062 0x7403c804d0066) (w 0x42c01880270392 0x21f4091893c8067 0x51460b826905c2 0x7403c803302c6)) (q (w 0x7ec00b803104a2 0xa2013c10b004e 0x1ba435686ab049e 0x40f589830392) (w 0x64c0fc8d428053 0x118410586570c9e 0x53460b828c8063 0x64c0fc835b0376))) (q (q (w 0x409686570c9e 0xa3432a80b08067 0xd6c06d81bb182e 0x409680310416) (w 0x21615b8a1e809b 0x27e01381790da2 0xfc1e982831139 0x10dc04f80170d1a)) (q (w 0x534026800b01a6 0xc4014803306b6 0x21f2019c001025a 0xc41ad8033029a) (w 0x2e2019c001025a 0x5a026c27503f6 0x5e4026809f810a 0x1b44019828f10c2)))) (q (q (q (w 0x922019c0270052 0x2692058c2c30da2 0x3ec0878d5101e2 0x7d443c40b9802a) (w 0x43405c80cb8162 0x4b40138275036a 0x35e01980290002 0x4b406580bf0171)) (q (w 0x12443140b98002 0x1c4058804990f2 0xcc24980b9034a 0x21f205cc029004e) (w 0x19541ad80750162 0x9c06b80310172 0xcc0148001025a 0x1dc07b89e280eb))) (q (q (w 0x1f443e7876d0f82 0x14fa03bc1730da2 0x1dc4bb80b18cb6 0xcac0548d270092) (w 0x1e4224866b034a 0x59421b82250a2a 0x7e432c80310416 0xfc026819303ee)) (q (w 0x9cc0fd809b0d1a 0xcc2498075002e 0xa4000812d004e 0x25407386108063) (w 0x14ec129832f0b7e 0x69428a8af10162 0x1340db81930cb2 0x1dc139809b0d1a))))) (q (q (q (q (w 0x31422e8057002e 0x196c42a8925127a 0x1b4408f82c312ee 0x5e40f5816308fe) (w 0x4b4071801903ae 0x1a5401380310002 0xd6c01040298052 0xa3c25384b917e2)) (q (w 0xc40f58163113a 0x10a408c40218052 0xc40108071002a 0x1ec124887c8043) (w 0xad41384029802e 0xa600b8029113e 0xc644781c510c1 0x62019c4f110fd))) (q (q (w 0x21fc49f82e1158e 0x21e432d871c8033 0x1b4433b824910c2 0x129414840198032) (w 0x27201fc18d0bce 0x4a415682fb00ba 0x882024cc650052 0x10c2026c6210c32)) (q (w 0x5740d181cd0446 0x19b402686c10d7e 0xad400c404d805e 0x132402e82ad002e) (w 0x326c10b80328033 0xc402684490032 0x840138049005e 0x36406980db0ca6)))) (q (q (q (w 0x6842958525036a 0x7e4143803f00f2 0x663268001025a 0x1042d982010d7d) (w 0xa4c14680c30746 0x194c3268021004e 0xfe00c8001025a 0x522020cc650051)) (q (w 0xc2024c765137a 0x1b44019404d87ae 0x1e4024c049009a 0x5c020802f009b) (w 0xfc0f881fb00bb 0x1ca01fc021004e 0xfc0c6812704c2 0x6601080010032))) (q (q (w 0x3494252824f0115 0x724340818d0bce 0x1ce34589a4807f 0x1d604585ab0429) (w 0x1a246b980110101 0x7c4014407580ea 0x1d410f8c6503f6 0x4b401f801900e6)) (w 0x3bc0270002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1040449),(1,631424986976153409663912001680),(2,5704785945),(4,128657491853445),(5,729663412841750553),(6,89070240825409),(7,75565907353110007013204012),(8,128657491853459),(9,128657491853377),(10,125907236061286),(11,1523770),(12,9408861911817218695212),(13,1031393040654376984),(14,64),(16,1148535009813471276),(17,42208100654907829184900358589826498604),(18,1053962173867958469),(19,786476),(20,76171181910632319779872833),(21,37782732347135645389758502),(23,140203907522761),(24,900805694293614620),(25,1135017065582485545),(26,5172479970909649515673737965494316),(27,846774597017706540),(28,38690238323562511285583892),(29,5172633493303556966668981714173993),(30,316950432789404503614436220994),(31,9408979023551821922348),(32,9298239979325234094145),(33,23021193373759859287360730453109619091024640999521),(34,16174973012),(35,77077913376036609257160806),(36,623982231846660465097569689641),(37,940873120095325166373106581563),(38,631425589741579909493609209915),(39,2535556246633175546402500103184390),(41,9408947484610937700497),(44,631423775984059767448656977965),(45,125358554259597),(46,631425590221330392536339718209),(47,959382730180935724),(48,742796666782169733297973993489),(49,1139543212245557374),(50,122608030015634),(51,40047313989294432374984528210931556376),(52,86321662697516),(53,4722830389369352069161),(54,66498779238546905515663404),(55,112710479093804),(56,15369281580),(57,9408947487359716991154),(58,631423777718188827712024223809),(59,77077765716494184639635500),(60,17113292840),(65,2150158270166174178968100162125830),(66,4722929468561154113561),(67,11678236816),(69,9224480051020600803506),(70,77078097875003094707216447),(71,4787228079226556281432397791338540),(72,1032479775680835256241600561188),(73,16107765863),(75,1062181872851422762905601449992),(76,1062975420436652196),(77,117110538805292),(79,6862765324896095698969),(81,125908377215174),(88,107599010100150317097713700),(89,16175145062),(90,77077913376037160087003238),(91,2150158270166174269052186867662854),(93,1630311),(95,15369789542),(96,1053967672365301863),(98,4612208489314839388189),(99,124807925784678),(100,140203907735654),(102,9076870068534930620518),(103,127),(104,9076870065234516426854),(106,2072827),(110,1736788),(111,13422731336),(112,2596457949340068717646204941631510),(114,139103590383660),(116,1148538315999977568),(118,15638012006),(119,114852675792886373586264109),(121,2048704130070959921577917788864528),(122,2023526),(124,38689205188785397592956936),(125,15638241382),(126,1080992018976014439),(128,1144053409747542142),(129,19948973277232295430979588),(131,9408965510004495663201),(132,139104999923869),(136,140203773485158),(138,1783494180170465346),(139,14564253792),(141,9408924959464767225958),(142,16175005798),(144,1139548160517644384),(146,129757741351014),(149,1612420065151197225),(150,2023550),(151,19948788832309556472315908),(152,1139548158973927520),(153,139652540137537),(154,1044959371652776038),(157,1044961022195704019),(158,309515538777264968922904731673),(159,7140175741998950235397851745501215),(161,16979329048),(163,309515537891821253384846254088),(164,1396172513696243753),(165,107598678072269438676475945),(166,140203907399782),(168,1148555360107487334),(169,105015844126881),(170,76774648426026082411216969),(171,262470491963644309505084358662),(172,631424986975914711735291969580),(173,38052478011468648303824029189079900189),(175,1143983578947092513),(176,102763306875729497698246724),(177,14295834726),(178,959369535974170668),(179,107599010086637867270250537),(180,1148550411701502054),(182,132505648308350),(183,77078245480487476698267792),(184,1135033004541321240),(186,1071980969618358374),(187,103365032968236),(189,1135037413527871533),(191,9372085517260782813228),(193,767542773920580879481858818052),(194,10805805153),(195,88521290416225),(196,139105065934913),(197,14227611673),(198,140204713017388),(199,174245343525658697456788760473825303666694),(200,17047519332),(201,117112149655684),(202,17047388225),(203,9076843043636752195686),(204,9408924974858399981670),(205,9408924955614798553190),(206,1032480683002317199327327658004),(207,13489717344),(215,29017208385589903601303558),(216,9335178526562430001284),(218,11074297900),(219,623988580810520605512071651372),(220,8449586183989391482982),(221,11074052140),(222,940872213068833487083121639483),(223,871548477895258297637496496160),(224,1135009365041324077),(225,262470491963644302907209203716),(228,16980090924),(230,132503030710316),(231,132507057823788),(232,140200551866512),(233,631422265785624071743216058392),(234,72846340952470277247606825),(236,488666250438911380074335862890197831360518),(238,1966165),(239,139104396026043),(240,9408947493954840150113),(245,140203907522662),(246,1966292),(247,1039906509222196338817910562861),(248,12684861484),(249,125908377215124),(252,9224480039473044013205),(253,12685107244),(255,84628054292737532824330245),(257,15302557796),(260,3800322045598559969312),(261,990910679573217442),(262,77078245480487479919984737),(264,1135039063399366701),(267,37782732329121248021127197),(268,139104396091436),(269,130303604858924),(270,139102516387966),(271,132507057627180),(276,972894631594893445),(277,1148555360107741286),(278,139104395681836),(279,14295818342),(280,97318457180205),(282,619034401879402659165699358764),(283,77078245480487479718576303),(284,794796195459591744389531533353),(285,1022615550695204519221190508582),(289,1400999),(293,14564270176),(294,8855504637150434525229),(295,139104127639596),(296,14564368480),(299,9298240007368015970349),(300,139103053258848),(302,121510330343520),(303,132503030603820),(305,102815344263212),(309,132505178579040),(310,140202699612256),(317,121510733455456),(319,4888526236156368524865358005370924),(325,9224227824150619906092),(327,117108928389164),(329,1031427680707444780),(330,990878240020144172),(331,1139548160852983852),(332,1085493419445616684),(336,119311240331361),(338,8154420250115126222892),(343,96718677692073662367473689),(348,1139548158973935712),(350,140203907416166),(394,33249297426087129653755926),(413,11953868503918762827780),(429,1638599),(433,140204578537530),(455,8458014897930527936529354805551140),(523,11806713414681264373820),(580,287233524986002384269429022761),(630,117110539059357),(638,940873120095352198417036615709),(657,1085496718383685796),(680,316950433269028853980017942569),(755,140204712886460),(767,14020102025498287898684),(851,292766414593564697),(884,16980598910),(885,3481897),(900,11806479210458210877469),(905,3449113),(930,3416365),(950,3547457),(953,3252549),(976,14462814860124271362078),(978,3383639),(993,1144003375592931454),(996,3416421),(1001,13208364209916567371817),(1003,3449191),(1010,1860043275113930777),(1034,990909029164671124),(1045,309521885785522502704942096409),(1053,1067470223769706644),(1222,12618969115634038218783),(1239,1148555360443678879),(1246,3383607),(1249,255035295425023582961746124832),(1251,35062907538965853551042601),(1254,3416445),(1287,1396172512689463321),(1290,2596457949340068839245044148207648),(1297,990912329042010260),(1304,17114661080),(1319,140204713017564),(1328,1022438076189417620),(1344,14020102025497213894707),(1361,9408979020804519690448),(1362,250090486997119167457579499545),(1369,10920936417926232481828),(1379,3800452665932551536681),(1390,16576921702),(1399,3449129),(1404,35062833729470457507553316),(1406,2596366326361586435410575623372808),(1447,1148553161084854462),(1473,38690238323562511285649468),(1500,15571026046),(1548,628911625031406149845175746576),(1579,2048741269480400219812491260272662),(1586,1135039056150536257),(1589,1022435876964696212),(1591,1148557008368713906),(1592,1769950940862922756),(1596,12013912231),(1604,11806492721257092972575),(1607,96718788498638895332065325),(1611,17114816570),(1613,1148553159808393279),(1614,32644797613773472538140713),(1618,135256105197769),(1625,32734835854152893439095506549613412412),(1651,702614872546091032),(1663,96718788498638895332040745),(1668,56629748113433),(1681,139104999809212),(1682,140204712763580),(1696,125358553669749),(1699,9224480048271284650147),(1704,1053968221517553861),(1716,132506520846462),(1717,128657491853336),(1737,68916741670855888258506900),(1776,139104395436056),(1777,89464237222583958203867144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2462740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x17e0bb805f0519 0x3c014c0d90051 0x3194327805f03f2 0x640398075043e) (w 0x9c000812d007e 0x1a34014407780ee 0x319403b86591076 0xfc0138075043e)) (q (w 0x4096801900e6 0x1a3402080268053 0xbc024407581b2 0x9c06c807900ea) (w 0x12634680170042 0x61c03f80a5011d 0x1bc09c8137029e 0x34008805d0972))) (q (q (w 0x1240bb828d0376 0x1cc01f8021004e 0x196434686890052 0x46000812d0032) (w 0x1964346805d0041 0xfc00c801103e2 0x460138001025a 0x64a014c04d002d)) (q (w 0x193c0fd809b001e 0x7c406c805e8093 0x17e038815a809b 0x102037c029004d) (w 0x124026806f194a 0xfc01080270022 0x4096801900e6 0x9c0f8805c8023)))) (q (q (q (w 0x6600882730042 0xa540a980650d85 0x640ac802900da 0x840138815005a) (w 0x6ec06d82730ca2 0x9dc000812d001a 0x66230801104ea 0x12e4004820d0125)) (q (w 0x118400c806f094e 0x9cc3288021004e 0x9dc000812d001a 0x73200cc01104ea) (w 0x56413f8621135e 0x9f41a5802d01fa 0x6433684350452 0x36c13986510042))) (q (q (w 0x4b432b800d0376 0x4413a82770002 0x129412780088033 0x7240c685e71a4a) (w 0x9d413b800d0032 0x40bf80098022 0x12404f40118392 0x1b440af86570802)) (q (w 0x22040138011130e 0x21200cc0090002 0x220401386d102be 0x40048011130e) (w 0x34c15280428043 0x1c40da800b0416 0x9c00889870da2 0x6400480011102))))) (q (q (q (q (w 0x1a3c01140298136 0x5940db87c3001e 0x5c04d802909da 0x400880270042) (w 0x9cc04f400f8012 0x8600088810da2 0xa4c6c983450085 0x19640fc8c6b051a)) (q (w 0x1b4410584a708e6 0x261c00c8021001e 0x4b4004815f0022 0x85a00cc0270002) (w 0x1a4411a828b05be 0x56c32d81908047 0x124c0118017018a 0x640da828f1142))) (q (q (w 0x1b440af8021001e 0x22fc0138011130e 0x13f2007c0090002 0xa3c11a88a10cde) (w 0x3fc38889cd04e6 0x196c02b844901ce 0x21400b81b90322 0xd6c0af80270da2)) (q (w 0x22fc23089411a12 0x444c3800f1102 0x2c200cc0010012 0x79c28a825b01e6) (w 0x19ac0d2819718ae 0x6400580ad02ca 0x1f243758585131a 0x1c540c889bd0f4a)))) (q (q (q (w 0x26c0dc870f0e22 0x15c684801701fe 0xd6c4a0808501ce 0x2204007844908c2) (w 0x22fc496815f025a 0x2400889870da2 0x25ea005c0270002 0x22fc062865b00be)) (q (w 0x9c24986d10002 0x7ec0f880171142 0x2400889870016 0x654004c01d0002) (w 0x9c06288608017 0x7ec00b81f1000a 0x197c00281c910fe 0x62414b887c801f))) (q (q (w 0x46007800510fe 0x2cc4378457009d 0x29c10d862d0b32 0x97c0898035055a) (w 0xdc001800d00fe 0x9c139868d04c6 0x3c0bb8001025a 0x7b4002886b103e)) (q (w 0x3600580110012 0x21bc1bb84170c55 0x47406480b30eda 0x1544408818f029a) (w 0xb8415b81bd0cee 0x207c368848b0cbe 0x18aa00cc00510d6 0x16641f6819b0256)))))) (q (q (q (q (q (w 0x8e0df80b68043 0x1ef433983131912 0xe3c0c78b830ece 0x8443784570662) (w 0x97c0b982c303b2 0xc0d288610112 0x9cc3468263001a 0x21ac0f68019002e)) (q (w 0x40968009103e 0x3c32f800b000a 0x9c00886d10916 0x2c00288628017) (w 0x2406e400b803a 0x6c430400b8016 0x3e0c5800d90fe 0xa4c32a829903d9))) (q (q (w 0x24013800f03e2 0x724072400f803a 0x241018071001e 0x8c384400b8016) (w 0x1d9c3a887bd027e 0x67401c863b0ce6 0x844378457031e 0x1a34001808904be)) (q (w 0x21e406281d9002e 0xb0c1438281001a 0x2f443f86d10cba 0x1234435881f032a) (w 0x218c013886102e6 0x1a4000812d10fa 0x2406e80050016 0x72437482968007)))) (q (q (q (w 0x4002887d0006 0xe00e800901ba 0x261d186890419 0x5b2005cd0910f1) (w 0x482006c6b30496 0xac2de893f0d02 0x24e40e581ad15f2 0x3740f582511ad2)) (q (w 0x22b44378255000a 0xc00e86b301be 0x177c2e7808a801f 0xae409080e904fa) (w 0x50c00280dd04a2 0x46330801d0d02 0x1406e803303d5 0x4400e88bd10fe))) (q (q (w 0x196c2e38af88023 0x9446b4800b035a 0x1e412a86b303d6 0x6b40e9401b803a) (w 0xc3598d690406 0x74022800500f2 0x50463887a08043 0x326c563803b061e)) (q (w 0x1d94359846704da 0x160c1ab81cb0476 0x6bc33981ee8047 0x1f5c05780eb0386) (w 0xc540b0841906d6 0x17dc28a832b0fa6 0x176c31285550ab6 0x8c6b583a704d6))))) (q (q (q (q (w 0xb0411d877b0f32 0x207c435865d04aa 0xd5c0e58583000a 0x148c0d581a707ee) (w 0xf046b54027834a 0x193434585570aaa 0x106405780828053 0xcac2e1831502c2)) (q (w 0x18942ad80270bee 0xe9c13585db00aa 0x1ccc3cc8d6b03d2 0x148c014823b0046) (w 0x95416081a50356 0x1440f886b0cba 0xfdc1ab81cb0b06 0x8ec0a48c968047))) (q (q (w 0x8c0f28733137a 0x72c1ab804f0016 0x19ac08b81690b06 0x21ac40f80210892) (w 0x95400d8045000a 0x1984001801d00f2 0x24d2005c00f0022 0x2a007c86f000a)) (q (w 0x1acc0b6400b801a 0x11432f89c6801b 0x7410180790006 0x323a008c5f7005e) (w 0x5c4368848b0472 0x114046800510fe 0x1764009807903aa 0x16f400885db039e)))) (q (q (q (w 0x28408d862b0c5a 0x19840048599005e 0x32ca008c01d0016 0xdf4368848b0cba) (w 0xfdc05d887f02e2 0x2c02280b5000a 0x742248599005e 0x17642de8011001a)) (q (w 0x293c0ef8052801b 0x122c11c8cfe8037 0x6c43f81710da2 0x4c0228005011a) (w 0x1e40e6837d0682 0x66431686250176 0x1664017801d001a 0x2c330800900fa))) (q (q (w 0x5ec083400d8022 0x5c57c868d0332 0x171c00c8255035a 0x1432f887f10c6) (w 0x80c005801d008a 0x259a00cc02f001a 0xa00dc87f000a 0x86431640198032)) (q (w 0x9f432c4021839a 0x4c00384710182 0x2ec1be83bf0362 0x740cc86ab149e) (w 0x2c3308009005e 0x64340800d0022 0x16f464e40078b32 0x31e40ba402385be))))))) (q (q (q (q (q (q (w 0x31c023402798de 0x11dc0118169004e 0x187403c81e10d7e 0xbc006820300fe) (w 0x166403e80210d02 0x6400385df0026 0x7400586610012 0x2ac08481848043)) (q (w 0x46c05d837d00b6 0x1c2ef80130042 0x4400680190d02 0x2c00e86610012) (w 0x1e2003c599005e 0x139436182df193a 0x17642ef82030026 0x54400e86610b7a))) (q (q (w 0x8c4316400d8d02 0x21c551802f001a 0x19842cc8681046e 0xa006c003000e) (w 0x19842cc82370462 0x1e2008c0070d1a 0x176c1018d41138e 0x4c008862d0b7a)) (q (w 0x1b0c2fb84e50036 0x5bc5a7822b0d82 0x74330868d03a2 0x340038599005e) (w 0xb8467f40078006 0x3bc408876d0023 0x1e41018d410b8e 0x4636880108033)))) (q (q (q (w 0x273406e865d0095 0x5c03c80110ece 0x1b4400180070382 0x2c017800d0036) (w 0x13940434007803a 0x1b0436180130c1a 0x154405a400d969e 0x2ee400c848b0cba)) (q (w 0x1acc001804500f2 0xbc00d86d10b32 0x32008c01d0016 0x198400b836303a2) (w 0x1c1f283ed003a 0x8667389c28033 0x1e40a682b3000a 0xddc00180450212))) (q (q (w 0x4c16f85991462 0x34134800b0012 0x741f280110d02 0xbc00383ed0cc2) (w 0xa8408e40078032 0x36003800b0013 0x1403c8de10041 0x3400180450566)) (q (w 0x2c00e82e104d2 0xc40b982088023 0xc15e821d00f2 0x44003800b003a) (w 0x77c00b40118d66 0xcc424440198022 0x8b402280790cbe 0x3c2bf8011002e))))) (q (q (q (q (w 0x64101801d000e 0x173c009400d801a 0x179c3558d25094a 0xb3400e800d0d02) (w 0x218a006c011002e 0x21fc368800300ce 0x1c005801d10de 0x2a045074011801a)) (q (w 0x1d943b389bd139a 0x1b441618493055e 0x1e401880330006 0x2c00e801103d6) (w 0x1f92009c00d000e 0xabc02c876505be 0xc13984ed0596 0x19840f580790066))) (q (q (w 0x34003800b003a 0x1aa008c0110026 0x7ac03c80330da2 0x1c005801d0006) (w 0x460088017001a 0x2c00880070011 0x35a401e82028013 0x1c00786b30542)) (q (w 0x2c006801b0da2 0x21d44358009003a 0x37400e80050022 0x9446b440078022) (w 0x740038001032a 0x22fc0e5802a8013 0x1c00e81910002 0x4cc00e400b8012)))) (q (q (q (w 0x2e0058007023a 0x4b40aa8ca51281 0x740c88001032a 0xc00380090016) (w 0xb9c1748c188013 0x19d43398051091e 0x20ac07c8a1501c2 0x22fc12a85c70582)) (q (w 0x1b440bc80e70006 0x444089870cb6 0x1c0008101003a 0x3e2005c009003a) (w 0xb040f9894100ae 0xc06c88bf04aa 0x261c368800b0322 0x444081950202))) (q (q (w 0x2e004801d000e 0xb9c0f181a70205 0x7fc57e8183025e 0x5e422e8057012e) (w 0x1d944de876b04aa 0x2a043b48aef0e26 0x124c1578767139a 0x262006c6d1057e)) (q (w 0x344a081f30512 0x17fc2de85c70322 0x1b441578767139a 0xc15f892d0926) (w 0x1174552400d8002 0x6444a081ad001f 0x344c38063194a 0x654096800304aa)))))) (q (q (q (q (q (w 0x2284004888102f2 0x1c00e80010016 0x1c00e8001117e 0x171c1628090800f) (w 0x1c44e4009835a 0x3617481568017 0x2612008c2751a8d 0x9740054013800e)) (q (w 0x403c80128033 0x3640054001914e 0x8612185ba8037 0x21f2011c0071249) (w 0x1c42a4027800e 0x24f402b81468053 0x3746a8802512ee 0x24f2012c32b000a))) (q (q (w 0x1a1c098402b800e 0xbe2c08488805b 0x4a018c6890025 0x1b0400940338222) (w 0xd616c800a8027 0x2a01bc4bb0015 0x9ec511400b84b2 0x84068403984a2)) (q (w 0x8656e80330062 0x25da018c0071305 0xb7c0094033800e 0xd601a86ac8027) (w 0x21fa005c6e90016 0xd6c010403b8286 0xcac012802f01da 0xe45dc8a610872)))) (q (q (q (w 0x6400d802704a2 0xc10881dd01ba 0xcc00e865b0016 0x40058031000e) (w 0x37400280268017 0x3200dc01d0033 0x52c243830f0466 0x243b48061041e)) (q (w 0x2bbc19787450f92 0x15c6f181470e6a 0x19b40cf857d0056 0xa401182c304a2) (w 0x9540d68af902d6 0x2be456e85c70cb6 0xc0d682550b8e 0xcc00d80270cb6))) (q (q (w 0x5a004c00b003a 0x1c4c1802d0d4e 0x2401d800304aa 0x400e801b0016) (w 0x348c2d5824c8013 0x7c19d400b8d56 0x45410981670ee6 0x1d9c24787450f92)) (q (w 0x4f431b8a150046 0x6b42e382c1055e 0x196c001882b04aa 0x1b440bc80050066) (w 0xc4013801d0012 0xdc00d400d8002 0xaa00dc6e9006a 0x3e0198163001e))))) (q (q (q (w 0x1da40058013061d 0x2acc00b8aef059a 0x240bc800f0412 0x1ba400181ad04aa) (w 0xafc09680070066 0x1406e801b0006 0x4013800d003a 0x161a48001819e)) (q (w 0x2004c0a30001 0x3ec000400b802a 0x3e0928000801b 0x2009c0bf0001) (w 0x4400040158276 0x16ac1ad80cc8003 0x2c007800504ae 0xc0b18013000e))) (q (q (w 0x65a001c0f5001a 0x340098003045e 0x409a400381ea 0x354336822f002a) (w 0x4c00680f50006 0x22000c00703da 0x24a001c0010176 0x640008003000e)) (w 0x3a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  intro h27 h43 h56 h90 h92 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,(R u121 Z2096 121),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z322 71),(R Z3959 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u92 (R u90 Z1317 90) 92),Z2330,(R u121 Z3132 121)⟩,⟨⟨(R Z572 u28 28),(R Z4070 u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1604 u91 91) u96 96),Z2462,Z3385⟩,⟨⟨Z799,Z4161,Z799,Z799⟩,Z1869,Z2651,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3896 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1124,Z2145,Z2892⟩,⟨⟨(R u71 Z366 71),Z3979,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1483,Z2358,Z3182⟩,⟨⟨Z659,Z4093,Z659,Z659⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3451⟩,⟨(R u65 Z856 65),(R u101 Z1899 101),(R u37 Z2710 37),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3919,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),(R (R u43 Z2193 43) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z444,Z4001,Z444,Z444⟩,Z1515,Z2377,(R Z3259 u128 128)⟩,⟨⟨(R u7 Z714 7),Z4113,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1750,Z2566,Z3524⟩,⟨(R Z913 u84 84),(R u101 Z1937 101),Z2760,Z3762⟩⟩,⟨⟨⟨Z261,(R Z3939 u76 76),Z261,Z261⟩,Z1224,(R u124 Z2263 124),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u27 Z496 27),Z4052,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u27 Z1554 27),Z2412,Z3327⟩,⟨⟨Z761,Z4134,Z761,Z761⟩,Z1818,(R Z2615 u59 59),Z3602⟩,⟨Z989,(R Z2034 u56 56),Z2794,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1086,Z2117,Z2837⟩,⟨⟨Z334,(R Z3965 u96 96),Z334,Z334⟩,(R u92 (R u90 Z1328 90) 92),Z2340,(R u121 Z3142 121)⟩,⟨⟨Z609,(R (R Z4075 u56 56) u96 96),Z609,Z609⟩,Z1615,Z2479,Z3397⟩,⟨(R (R Z810 u76 76) u96 96),(R u37 Z1875 37),(R u124 Z2675 124),Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3900 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1128,Z2154,(R Z2909 u128 128)⟩,⟨⟨(R u71 Z370 71),(R Z3985 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1496,Z2365,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z679,Z4099,Z679,Z679⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2529 121),Z3467⟩,⟨Z868,(R u37 Z1906 37),Z2722,Z3719⟩⟩,⟨⟨⟨Z141,Z3925,Z141,Z141⟩,(R u71 Z1172 71),Z2223,(R u121 Z2937 121)⟩,⟨⟨Z455,Z4005,Z455,Z455⟩,(R u90 Z1531 90),Z2382,Z3263⟩,⟨⟨(R u7 Z722 7),Z4119,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1755,Z2577,Z3534⟩,⟨Z924,Z1957,Z2773,Z3776⟩⟩,⟨⟨⟨Z287,(R (R Z3945 u76 76) u96 96),Z287,Z287⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2278 37),(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨(R u43 (R u27 Z509 27) 43),Z4056,(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,(R u27 Z1559 27),(R Z2434 u107 107),Z3333⟩,⟨⟨Z769,Z4139,Z769,Z769⟩,Z1831,(R Z2620 u59 59),Z3616⟩,⟨(R Z995 u28 28),Z2053,Z2798,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1100,Z2136,Z2850⟩,⟨⟨(R u7 Z342 7),Z3969,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2344,(R u121 Z3150 121)⟩,⟨⟨Z629,Z4080,Z629,Z629⟩,(R Z1628 u28 28),(R Z2486 u128 128),Z3433⟩,⟨(R u1 Z827 1),(R u37 Z1885 37),(R u124 Z2681 124),Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3908,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1139 7),(R Z2164 u122 122),(R u57 Z2916 57)⟩,⟨⟨(R u1 Z392 1),(R Z3989 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1500,Z2369,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z699,Z4103,Z699,Z699⟩,Z1726,Z2542,Z3501⟩,⟨Z883,(R u37 Z1910 37),(R u101 Z2736 101),Z3746⟩⟩,⟨⟨⟨Z158,Z3929,Z158,Z158⟩,Z1184,(R u43 Z2228 43),(R u121 Z2941 121)⟩,⟨⟨Z473,Z4010,Z473,Z473⟩,Z1535,(R u43 Z2388 43),Z3280⟩,⟨⟨(R u71 Z736 71),Z4123,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1762,Z2586,Z3574⟩,⟨Z940,(R u37 (R u7 Z1974 7) 37),Z2783,Z3783⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z3949 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u57 Z1254 57),(R u101 Z2307 101),(R u57 Z3106 57)⟩,⟨⟨Z548,(R Z4061 u56 56),Z548,Z548⟩,(R u27 Z1565 27),Z2443,Z3339⟩,⟨⟨Z773,Z4151,Z773,Z773⟩,Z1843,Z2641,Z3632⟩,⟨Z1028,Z2059,Z2803,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1108,Z2141,Z2886⟩,⟨⟨(R u71 Z362 71),Z3974,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1447,Z2349,Z3178⟩,⟨⟨Z644,Z4089,Z644,Z644⟩,Z1659,(R u57 Z2493 57),Z3439⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),(R u124 Z2690 124),Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3913,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),(R Z2169 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z431 65),(R Z3994 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1508,Z2373,(R Z3234 u59 59)⟩,⟨⟨Z704,Z4108,Z704,Z704⟩,Z1732,Z2562,Z3512⟩,⟨(R u90 Z899 90),(R u101 Z1932 101),(R u101 Z2745 101),Z3757⟩⟩,⟨⟨⟨Z164,Z3935,Z164,Z164⟩,Z1196,Z2236,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u90 Z485 90),Z4015,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u90 Z1545 90),(R u43 Z2395 43),Z3321⟩,⟨⟨(R u71 Z746 71),Z4129,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1788,(R Z2592 u122 122),Z3579⟩,⟨Z971,(R u101 (R u71 Z2000 71) 101),Z2790,Z3789⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3954 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1279 121),(R u101 Z2317 101),(R u57 Z3116 57)⟩,⟨⟨(R Z567 u28 28),(R Z4066 u96 96),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u27 Z1572 27),Z2458,Z3373⟩,⟨⟨Z777,Z4156,Z777,Z777⟩,Z1865,Z2645,Z3651⟩,⟨(R Z1049 u5 5),(R u57 Z2070 57),Z2817,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1072 u69 69),(R u121 Z2100 121),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z331 71),(R Z3960 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u90 Z1320 90),Z2332,(R u121 Z3136 121)⟩,⟨⟨Z599,(R Z4072 u96 96),Z599,Z599⟩,Z1609,Z2466,Z3386⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4163 u56 56),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z1870,Z2657,Z3658⟩⟩,⟨⟨⟨Z61,Z3897,Z61,Z61⟩,Z1125,Z2147,Z2897⟩,⟨⟨(R u71 Z367 71),(R Z3980 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1487,Z2359,Z3183⟩,⟨⟨Z675,Z4094,Z675,Z675⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2519 121),Z3452⟩,⟨Z859,(R u101 Z1901 101),(R u37 Z2712 37),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3920,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),(R (R u43 Z2194 43) u59 59),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z447,(R Z4002 u96 96),Z447,Z447⟩,Z1516,Z2378,(R Z3260 u128 128)⟩,⟨⟨(R u7 Z716 7),Z4114,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1752,Z2567,Z3525⟩,⟨Z917,(R u101 Z1938 101),Z2762,Z3763⟩⟩,⟨⟨⟨Z264,(R (R Z3940 u76 76) u84 84),Z264,Z264⟩,(R (R Z1229 u84 84) u96 96),(R u124 Z2266 124),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u27 Z499 27),Z4053,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1556,Z2418,Z3328⟩,⟨⟨Z764,Z4135,Z764,Z764⟩,Z1819,(R Z2616 u59 59),Z3613⟩,⟨(R Z991 u28 28),(R Z2035 u56 56),Z2795,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1088,Z2124,Z2839⟩,⟨⟨(R u7 Z338 7),Z3966,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u90 Z1331 90),Z2341,(R u121 Z3143 121)⟩,⟨⟨(R Z621 u5 5),(R Z4077 u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1616,(R Z2482 u128 128),Z3401⟩,⟨Z811,(R u37 Z1879 37),Z2676,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3901,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1132 7),Z2156,(R Z2910 u128 128)⟩,⟨⟨Z386,(R Z3986 u84 84),Z386,Z386⟩,Z1497,Z2366,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z680,Z4100,Z680,Z680⟩,Z1712,(R u121 Z2532 121),Z3469⟩,⟨Z876,(R u37 Z1907 37),(R u101 Z2729 101),Z3721⟩⟩,⟨⟨⟨Z155,Z3926,Z155,Z155⟩,(R u71 Z1174 71),(R u43 Z2224 43),(R u121 Z2938 121)⟩,⟨⟨Z458,Z4006,Z458,Z458⟩,(R u90 Z1532 90),(R u43 Z2383 43),Z3267⟩,⟨⟨(R u7 Z723 7),Z4120,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1758,Z2579,Z3545⟩,⟨(R u27 Z926 27),(R u37 (R u7 Z1962 7) 37),(R Z2776 u56 56),Z3778⟩⟩,⟨⟨⟨Z289,(R Z3946 u76 76),Z289,Z289⟩,(R u57 (R u27 Z1250 27) 57),(R u37 Z2287 37),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u43 (R u27 Z512 27) 43),Z4058,(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,(R u27 Z1560 27),Z2435,Z3335⟩,⟨⟨Z770,Z4147,Z770,Z770⟩,Z1839,Z2621,Z3618⟩,⟨(R Z996 u28 28),Z2054,Z2799,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1102,Z2138,Z2855⟩,⟨⟨(R u7 Z343 7),Z3970,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2345,Z3155⟩,⟨⟨Z631,Z4083,Z631,Z631⟩,(R Z1629 u28 28),(R Z2487 u128 128),Z3434⟩,⟨(R u1 Z830 1),(R u37 (R Z1888 u5 5) 37),(R u124 Z2684 124),Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3909 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1143 7),(R Z2166 u122 122),(R u57 Z2917 57)⟩,⟨⟨(R u1 Z398 1),(R Z3990 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1502,Z2370,Z3211⟩,⟨⟨Z701,Z4104,Z701,Z701⟩,Z1727,Z2547,Z3508⟩,⟨(R Z889 u26 26),(R u37 Z1911 37),(R u101 Z2738 101),Z3752⟩⟩,⟨⟨⟨Z159,Z3930,Z159,Z159⟩,Z1187,(R u43 Z2230 43),(R u121 Z2942 121)⟩,⟨⟨(R u90 Z476 90),Z4011,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1536,(R u43 Z2389 43),Z3317⟩,⟨⟨(R u71 Z739 71),(R Z4124 u56 56),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1763,(R Z2588 u122 122),Z3575⟩,⟨Z956,(R u101 (R u71 Z1988 71) 101),Z2784,Z3784⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3950 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 (R u90 Z1268 90) 121),(R u101 Z2310 101),(R u57 Z3110 57)⟩,⟨⟨Z551,Z4063,Z551,Z551⟩,(R u27 Z1566 27),Z2445,Z3341⟩,⟨⟨Z774,Z4152,Z774,Z774⟩,Z1844,Z2642,Z3635⟩,⟨Z1032,Z2060,Z2804,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1109,Z2142,Z2888⟩,⟨⟨(R u71 Z363 71),Z3975,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1469,Z2351,Z3179⟩,⟨⟨(R Z647 u69 69),Z4090,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2497 57),Z3445⟩,⟨(R u65 Z847 65),(R u101 Z1892 101),(R Z2696 u84 84),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3914,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1158 71),(R u43 Z2177 43),(R u57 Z2925 57)⟩,⟨⟨Z436,(R (R Z3995 u56 56) u84 84),Z436,Z436⟩,Z1509,Z2374,(R Z3236 u59 59)⟩,⟨⟨Z705,Z4109,Z705,Z705⟩,Z1734,Z2563,Z3514⟩,⟨(R u90 Z907 90),(R u101 Z1933 101),Z2748,Z3758⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3936,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1199,Z2238,(R u57 Z2951 57)⟩,⟨⟨(R u90 Z486 90),Z4016,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1546,(R u43 Z2401 43),Z3322⟩,⟨⟨(R u71 Z748 71),Z4130,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1813 u107 107),(R Z2593 u122 122),Z3589⟩,⟨Z973,Z2011,Z2791,Z3791⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3955 u76 76),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1280 121),(R u101 Z2320 101),(R u57 Z3117 57)⟩,⟨⟨(R Z569 u28 28),(R Z4067 u96 96),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1594,Z2459,Z3380⟩,⟨⟨Z778,Z4157,Z778,Z778⟩,Z1866,Z2646,Z3652⟩,⟨Z1051,(R u57 Z2074 57),Z2819,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1075 u69 69),(R u121 Z2109 121),Z2833⟩,⟨⟨(R u71 Z332 71),Z3961,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u92 (R u90 Z1325 90) 92),Z2335,(R u121 Z3137 121)⟩,⟨⟨Z602,(R Z4073 u96 96),Z602,Z602⟩,Z1610,Z2468,Z3388⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4164 u56 56),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,(R u37 Z1873 37),Z2663,Z3660⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3898,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1126,Z2150,(R Z2906 u128 128)⟩,⟨⟨(R u71 Z368 71),(R Z3983 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1494,Z2361,Z3184⟩,⟨⟨Z676,(R Z4095 u56 56),Z676,Z676⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2523 121),Z3454⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),(R u37 Z2716 37),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3921,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1169 71),(R (R u43 Z2195 43) u59 59),(R u121 Z2935 121)⟩,⟨⟨Z451,Z4003,Z451,Z451⟩,Z1520,Z2379,(R Z3261 u128 128)⟩,⟨⟨(R u7 Z719 7),Z4115,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1753,Z2568,Z3528⟩,⟨(R u27 Z919 27),(R u101 Z1939 101),Z2770,Z3764⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3941 u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1233 u84 84) u96 96),(R (R Z2271 u76 76) u107 107),(R u121 Z3036 121)⟩,⟨⟨(R u43 Z500 43),Z4054,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1557,Z2424,Z3330⟩,⟨⟨Z765,(R Z4136 u56 56),Z765,Z765⟩,Z1822,(R Z2618 u59 59),Z3614⟩,⟨(R Z992 u28 28),Z2049,Z2796,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1097,Z2126,Z2841⟩,⟨⟨(R u7 Z340 7),Z3967,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u90 Z1339 90) u122 122),Z2342,(R u121 Z3144 121)⟩,⟨⟨Z626,(R Z4078 u96 96),Z626,Z626⟩,Z1620,(R Z2484 u128 128),Z3417⟩,⟨(R u1 Z814 1),(R u37 Z1880 37),(R u124 Z2678 124),Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3902,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1135 7),Z2158,(R Z2911 u128 128)⟩,⟨⟨Z387,(R Z3987 u84 84),Z387,Z387⟩,Z1498,Z2367,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z685,Z4101,Z685,Z685⟩,Z1723,Z2537,Z3483⟩,⟨Z877,(R u37 Z1908 37),(R u101 Z2732 101),Z3722⟩⟩,⟨⟨⟨Z156,Z3927,Z156,Z156⟩,(R u71 Z1175 71),(R u43 Z2225 43),(R u121 Z2939 121)⟩,⟨⟨(R Z461 u26 26),Z4007,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u90 Z1533 90),Z2385,Z3268⟩,⟨⟨Z728,Z4121,Z728,Z728⟩,Z1760,Z2580,Z3546⟩,⟨(R u27 Z932 27),(R u37 (R u7 Z1971 7) 37),Z2780,Z3780⟩⟩,⟨⟨⟨Z290,(R Z3947 u76 76),Z290,Z290⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2291 37),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4059,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,Z1562,Z2437,Z3337⟩,⟨⟨Z771,Z4148,Z771,Z771⟩,Z1840,Z2633,Z3619⟩,⟨Z1023,Z2056,Z2801,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1103,Z2139,Z2856⟩,⟨⟨(R u7 Z344 7),Z3971,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2346,Z3158⟩,⟨⟨Z632,Z4085,Z632,Z632⟩,(R Z1631 u28 28),Z2488,Z3436⟩,⟨Z833,(R u101 Z1889 101),Z2685,Z3690⟩⟩,⟨⟨⟨Z87,(R Z3910 u96 96),Z87,Z87⟩,(R u7 Z1145 7),(R Z2167 u122 122),(R u57 Z2918 57)⟩,⟨⟨Z410,(R Z3992 u84 84),Z410,Z410⟩,Z1503,Z2371,(R Z3232 u59 59)⟩,⟨⟨Z702,Z4105,Z702,Z702⟩,Z1728,Z2553,Z3509⟩,⟨(R u90 Z895 90),(R u37 Z1912 37),(R u101 Z2740 101),Z3754⟩⟩,⟨⟨⟨Z160,(R Z3931 u56 56),Z160,Z160⟩,Z1193,(R u43 Z2232 43),(R u121 Z2943 121)⟩,⟨⟨(R u90 Z483 90),Z4012,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u90 Z1543 90),Z2392,Z3318⟩,⟨⟨(R u71 Z740 71),(R Z4125 u56 56),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1765,(R Z2589 u122 122),Z3577⟩,⟨(R (R Z964 u84 84) u91 91),(R u101 (R u71 Z1997 71) 101),Z2786,Z3786⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3951 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 (R u90 Z1270 90) 121),(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨⟨Z553,Z4064,Z553,Z553⟩,Z1569,Z2456,Z3351⟩,⟨⟨Z775,Z4153,Z775,Z775⟩,Z1846,Z2643,Z3644⟩,⟨(R Z1046 u5 5),Z2064,Z2805,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1121,Z2143,Z2889⟩,⟨⟨(R u71 Z364 71),(R Z3976 u56 56),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1470,Z2353,Z3180⟩,⟨⟨(R Z651 u69 69),Z4091,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2499 57),Z3446⟩,⟨(R u65 Z849 65),(R u101 Z1895 101),Z2700,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1161 71),(R u43 Z2188 43),(R u57 Z2926 57)⟩,⟨⟨Z440,(R Z3997 u84 84),Z440,Z440⟩,Z1510,Z2375,Z3257⟩,⟨⟨(R u7 Z707 7),(R Z4110 u56 56),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1735,Z2564,Z3515⟩,⟨(R u90 Z908 90),(R u101 Z1934 101),Z2753,Z3759⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3937,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R Z1205 u56 56),Z2241,(R u57 Z2952 57)⟩,⟨⟨(R Z488 u76 76),(R Z4050 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,(R Z1550 u96 96),Z2406,Z3323⟩,⟨⟨(R u71 Z751 71),Z4131,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1814,Z2594,Z3591⟩,⟨Z976,Z2022,Z2792,Z3792⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z3956 u56 56) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 (R u90 Z1315 90) 92),Z2325,(R u57 Z3118 57)⟩,⟨⟨(R Z570 u28 28),(R Z4068 u96 96),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1595,Z2460,Z3382⟩,⟨⟨Z780,(R Z4158 u56 56),Z780,Z780⟩,Z1867,Z2647,Z3653⟩,⟨Z1054,(R u57 (R u43 Z2076 43) 57),Z2821,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,(R Z2112 u107 107),Z2834⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3964,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 (R u90 Z1326 90) 92),Z2339,(R u121 Z3138 121)⟩,⟨⟨Z605,(R Z4074 u96 96),Z605,Z605⟩,Z1614,Z2472,Z3390⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4167,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R u37 Z1874 37),Z2674,Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3899 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1127,Z2152,(R Z2907 u128 128)⟩,⟨⟨(R u71 Z369 71),(R (R Z3984 u84 84) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1495,Z2362,Z3204⟩,⟨⟨Z678,(R Z4096 u56 56),Z678,Z678⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2525 121),Z3458⟩,⟨Z865,Z1905,(R u37 Z2719 37),Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),(R (R u43 Z2196 43) u59 59),(R u121 Z2936 121)⟩,⟨⟨Z453,Z4004,Z453,Z453⟩,(R Z1525 u26 26),Z2381,(R Z3262 u128 128)⟩,⟨⟨(R u7 Z720 7),Z4118,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1754,Z2574,Z3530⟩,⟨(R u27 Z922 27),(R u101 Z1940 101),Z2771,Z3775⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3944 u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1235,Z2276,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R u43 (R u27 Z503 27) 43),Z4055,(R u43 (R u27 Z503 27) 43),(R u43 (R u27 Z503 27) 43)⟩,(R u27 Z1558 27),(R Z2430 u107 107),Z3331⟩,⟨⟨Z768,Z4138,Z768,Z768⟩,Z1830,(R Z2619 u59 59),Z3615⟩,⟨(R Z994 u28 28),Z2051,Z2797,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1098,Z2135,Z2843⟩,⟨⟨(R u7 Z341 7),Z3968,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u27 Z1358 27),Z2343,(R u121 Z3149 121)⟩,⟨⟨Z628,Z4079,Z628,Z628⟩,(R Z1627 u28 28),(R Z2485 u128 128),Z3432⟩,⟨(R u1 Z823 1),(R u37 Z1883 37),Z2679,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3907,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1137 7),Z2161,(R u57 Z2915 57)⟩,⟨⟨(R u1 Z389 1),(R Z3988 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1499,Z2368,(R Z3209 u122 122)⟩,⟨⟨Z696,Z4102,Z696,Z696⟩,Z1724,Z2541,Z3488⟩,⟨Z880,(R u37 Z1909 37),(R u101 Z2734 101),Z3724⟩⟩,⟨⟨⟨Z157,Z3928,Z157,Z157⟩,Z1182,(R u43 Z2227 43),(R u121 Z2940 121)⟩,⟨⟨(R u90 Z472 90),Z4008,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1534,Z2386,Z3274⟩,⟨⟨(R u71 Z733 71),Z4122,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1761,Z2583,Z3572⟩,⟨(R u27 Z935 27),(R u37 (R u7 Z1973 7) 37),Z2781,Z3782⟩⟩,⟨⟨⟨Z293,(R Z3948 u76 76),Z293,Z293⟩,(R u57 Z1253 57),(R u101 Z2304 101),Z3105⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,(R u27 Z1564 27),Z2438,Z3338⟩,⟨⟨Z772,(R Z4149 u56 56),Z772,Z772⟩,Z1842,Z2636,Z3620⟩,⟨Z1027,Z2057,Z2802,Z3830⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,Z1105,Z2140,Z2858⟩,⟨⟨Z360,Z3973,Z360,Z360⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2348,Z3173⟩,⟨⟨Z635,Z4086,Z635,Z635⟩,(R Z1632 u28 28),(R u57 Z2490 57),Z3437⟩,⟨(R u65 Z840 65),(R u101 Z1890 101),(R u124 Z2687 124),Z3696⟩⟩,⟨⟨⟨Z88,Z3912,Z88,Z88⟩,(R u7 Z1148 7),(R Z2168 u122 122),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z418 65),(R Z3993 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1504,Z2372,(R Z3233 u59 59)⟩,⟨⟨Z703,Z4107,Z703,Z703⟩,Z1729,Z2560,Z3510⟩,⟨Z897,(R u37 Z1915 37),(R u101 Z2742 101),Z3756⟩⟩,⟨⟨⟨Z161,(R Z3932 u56 56),Z161,Z161⟩,Z1194,Z2234,(R u121 Z2944 121)⟩,⟨⟨Z484,(R Z4013 u56 56),Z484,Z484⟩,(R u90 Z1544 90),(R u43 Z2394 43),Z3319⟩,⟨⟨(R u71 Z745 71),Z4128,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u43 Z1773 43),(R Z2591 u122 122),Z3578⟩,⟨(R (R Z968 u84 84) u91 91),(R u101 (R u71 Z1999 71) 101),Z2788,Z3787⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3953 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 (R u90 Z1271 90) 121),(R u101 Z2313 101),(R u57 Z3112 57)⟩,⟨⟨Z557,(R Z4065 u96 96),Z557,Z557⟩,(R u27 Z1571 27),Z2457,Z3372⟩,⟨⟨Z776,(R Z4154 u56 56),Z776,Z776⟩,Z1849,Z2644,Z3645⟩,⟨(R Z1047 u5 5),(R u57 (R u43 Z2067 43) 57),Z2806,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3895 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1123,Z2144,Z2891⟩,⟨⟨(R u71 Z365 71),Z3978,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1473,Z2356,Z3181⟩,⟨⟨Z652,Z4092,Z652,Z652⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2503 57),Z3449⟩,⟨(R u65 Z851 65),(R u101 Z1898 101),(R u37 Z2703 37),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3916,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1163 71),(R (R u43 Z2191 43) u59 59),(R u57 Z2927 57)⟩,⟨⟨Z441,(R Z3998 u84 84),Z441,Z441⟩,Z1514,Z2376,(R Z3258 u128 128)⟩,⟨⟨(R u7 Z710 7),Z4112,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1749,Z2565,Z3519⟩,⟨(R u90 Z910 90),(R u101 Z1936 101),Z2758,Z3760⟩⟩,⟨⟨⟨Z247,Z3938,Z247,Z247⟩,Z1212,(R u124 Z2261 124),(R u57 Z2954 57)⟩,⟨⟨Z493,Z4051,Z493,Z493⟩,Z1553,Z2411,Z3324⟩,⟨⟨Z758,Z4133,Z758,Z758⟩,(R Z1817 u107 107),Z2597,Z3593⟩,⟨Z982,Z2029,Z2793,Z3805⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3958 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 (R u90 Z1316 90) 92),Z2329,(R u57 Z3123 57)⟩,⟨⟨(R Z571 u28 28),(R Z4069 u96 96),(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1600 u91 91) u96 96),Z2461,Z3384⟩,⟨⟨Z788,Z4160,Z788,Z788⟩,Z1868,Z2650,Z3654⟩,⟨Z1056,(R u57 (R u43 Z2080 43) 57),Z2824,Z3861⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
