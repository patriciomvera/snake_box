import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2287719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456722931776) (lf 57349) (lf 57349)) (lf 3288719399) (lf 14832853147) (lf 3162395)) (node (node (lf 1302673) (lf 126458870415456) (lf 1302673) (lf 1302673)) (lf 1581239) (lf 130857454854310) (lf 3391829)) (node (lf 120409073885339) (lf 140200551866527) (lf 69826572574767) (lf 12214255623)) (node (lf 1335331) (lf 14832771277) (lf 8389615675) (lf 105564391079976))) (node (node (node (lf 4630585349) (lf 15435874371) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 123709890863261) (lf 3457321)) (node (lf 5436219409) (lf 94905178124557991190806554) (lf 7047258185) (lf 3359079)) (node (lf 87971467575436) (lf 565315) (lf 1974385) (lf 1106020)) (node (lf 56628003282983) (lf 1958095) (lf 14093884496544365527102) (lf 11543273516))) (node (node (node (lf 13745036271621) (lf 13422788680) (lf 13745036271621) (lf 13745036271621)) (lf 97318524526761) (lf 1843297) (lf 3522871)) (node (lf 46731190509573) (lf 11658900734477227884572) (lf 7449960491) (lf 3482023)) (node (lf 10671579287) (lf 112163408068740) (lf 132507057856689) (lf 13087473688)) (node (lf 1384489) (lf 6241820755) (lf 141304291655872) (lf 109963377180726))) (node (node (node (lf 95117487743109) (lf 17046683727) (lf 95117487743109) (lf 95117487743109)) (lf 3959873587) (lf 7181475939) (lf 3178821)) (node (lf 7896026205551422750854) (lf 69823216672815) (lf 68726792429645) (lf 3473789)) (node (lf 88521357631641) (lf 876635) (lf 811059) (lf 105563585773596)) (node (lf 129205167022243) (lf 794711) (lf 3326217) (lf 117660227125306)))) (node (node (node (node (lf 1335429) (lf 13422362691) (lf 1335429) (lf 1335429)) (lf 4228243499) (lf 68725987057755) (lf 3326235)) (node (node (lf 1433735) (lf 15435874404) (lf 1433735) (lf 1433735)) (lf 12282306713) (lf 1908841) (lf 3277149)) (node (lf 51129505521691) (lf 9371810785588483047582) (lf 110620845065368920025317422) (lf 12886007872)) (node (lf 87650737709102135901454371) (lf 13758931085) (lf 68727731888189) (lf 13892911144))) (node (node (node (lf 13221568645) (lf 1015875) (lf 13221568645) (lf 13221568645)) (lf 62125695688745) (lf 69825498701855) (lf 3309867)) (node (lf 11879456905) (lf 104466155389082) (lf 132506789404873) (lf 3391851)) (node (lf 120957017759884) (lf 1614019) (lf 62129722695729) (lf 16107233392)) (node (lf 88858040197222780681601030) (lf 62128917192721) (lf 140203773386943) (lf 11543412780))) (node (node (node (lf 22541666230281) (lf 14362001487) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607919) (lf 12986944728738600452128) (lf 3522875)) (node (lf 47832447000599) (lf 35738356244511) (lf 130857723322538) (lf 3375481)) (node (lf 14966841503) (lf 8486430125394151096454) (lf 8892402629997261095088) (lf 10201235480)) (node (lf 10920940888539839889416) (lf 12544200348022960848916) (lf 3195139) (lf 117659958689846))) (node (node (node (lf 112711552868493) (lf 819284) (lf 112711552868493) (lf 112711552868493)) (lf 3959840787) (lf 59930430972003) (lf 3211591)) (node (lf 2214797321) (lf 106115691405487) (lf 132507057873069) (lf 3408255)) (node (lf 123705863954585) (lf 1794253) (lf 974935) (lf 13892812828)) (node (lf 59926672416811) (lf 696393) (lf 3244303) (lf 131953878499386)))) (node (node (node (node (lf 1335443) (lf 688195) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 68725987057741) (lf 3211553)) (node (node (lf 927837191354318982) (lf 131956831289446) (lf 927837191354318982) (lf 927837191354318982)) (lf 105565331456152) (lf 57731273498665) (lf 3342687)) (node (lf 51131384569877) (lf 1441187619047702576) (lf 140203907735787) (lf 1695879)) (node (lf 55528088969251) (lf 1695823) (lf 1711436586065559612) (lf 11275108392))) (node (node (node (lf 188423) (lf 13422420040) (lf 188423) (lf 188423)) (lf 62125695672361) (lf 123710025195735) (lf 3178801)) (node (lf 7674638256168252833928) (lf 68723839311931) (lf 131957033582760) (lf 3260783)) (node (lf 4228128799) (lf 55531042086981) (lf 13577312605488510795824) (lf 17046757502)) (node (lf 127004935774371) (lf 132505178579089) (lf 1153061708313116862) (lf 126455380754476))) (node (node (node (lf 110510650499205) (lf 819279) (lf 110510650499205) (lf 110510650499205)) (lf 132504104607917) (lf 141302345474257) (lf 3277119)) (node (lf 118207768879251) (lf 69823350956087) (lf 68726792478821) (lf 3473785)) (node (lf 53330676293663) (lf 128107132035271) (lf 1007735) (lf 126454038577176)) (node (lf 1400875) (lf 122609976533143) (lf 3285391) (lf 131953610063926))) (node (node (node (lf 253969) (lf 17046683732) (lf 253969) (lf 253969)) (lf 11437512784544503578662) (lf 13134568226422339960868) (lf 3195211)) (node (lf 1269787) (lf 106115691372703) (lf 130307833036972) (lf 10200743943)) (node (lf 123705863938201) (lf 1925315) (lf 8523800631) (lf 10469802012)) (node (lf 130303739125901) (lf 794649) (lf 3490065) (lf 13087801408)))) (node (node (node (node (lf 1089541) (lf 15033172035) (lf 1089541) (lf 1089541)) (lf 12819226795) (lf 68725718491165) (lf 3211559)) (node (node (lf 3288473609) (lf 139654083887216) (lf 3288473609) (lf 3288473609)) (lf 33539064487979) (lf 7047274537) (lf 3391845)) (node (lf 85837127663780156267462668) (lf 12953575601) (lf 140203773485287) (lf 14362402902)) (node (lf 55528357404677) (lf 909391) (lf 69827243663455) (lf 139649252048936))) (node (node (node (lf 1237127) (lf 123158724870216) (lf 1237127) (lf 1237127)) (lf 62126769446953) (lf 140202833862815) (lf 3359031)) (node (lf 82814444134824463330082835) (lf 68723839311917) (lf 7449976939) (lf 3375473)) (node (lf 6375596055) (lf 97926681079912863791333380) (lf 141303419363565) (lf 100065759117336)) (node (lf 127005875364007) (lf 132506252353681) (lf 141304358772929) (lf 102266795671606))) (node (node (node (lf 110512261243017) (lf 16107044943) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607889) (lf 9445746397716005126304) (lf 3440961)) (node (lf 118209782210711) (lf 34638576148511) (lf 62129722662989) (lf 3375485)) (node (lf 35736342700049) (lf 647245) (lf 1007715) (lf 92369446043676)) (node (lf 10994736881380318601250) (lf 14430027926) (lf 3482023) (lf 13087752250))) (node (node (node (lf 647199) (lf 131955757547606) (lf 647199) (lf 647199)) (lf 12819292327) (lf 108203214755541699262988326) (lf 3342667)) (node (lf 10404369013426501156891) (lf 105015911309487) (lf 69826572574827) (lf 11274616839)) (node (lf 106113677861009) (lf 6241787981) (lf 25233899624) (lf 139648446742556)) (node (lf 129753983303820) (lf 6241869851) (lf 3227927) (lf 12885590080))))) (node (node (node (node (node (lf 155653) (lf 131954281152576) (lf 155653) (lf 155653)) (lf 4228259887) (lf 14967070875) (lf 3195163)) (node (node (lf 1433745) (lf 131956428636256) (lf 1433745) (lf 1433745)) (lf 1499305) (lf 1071984270166769830) (lf 3424597)) (node (lf 981871590655615122) (lf 140200551833775) (lf 69826438324327) (lf 12214919222)) (node (lf 2617548835) (lf 15906513101) (lf 8523833451) (lf 11274838056))) (node (node (node (lf 1409392645) (lf 15436636262) (lf 1409392645) (lf 1409392645)) (lf 26941189365801) (lf 123160135155916) (lf 3522857)) (node (lf 82209907429036952849055752) (lf 105015911211163) (lf 7047258153) (lf 3424615)) (node (lf 120957017759898) (lf 581699) (lf 62129856946281) (lf 15435874311)) (node (lf 56628540153895) (lf 1712209) (lf 14093884494345342271550) (lf 13087637548))) (node (node (node (lf 22541129293829) (lf 139651399532616) (lf 22541129293829) (lf 22541129293829)) (lf 106114751783085) (lf 6510338141) (lf 3359035)) (node (lf 1237015) (lf 1564735) (lf 109412288176133265261609002) (lf 3359091)) (node (lf 12819095707) (lf 1630279) (lf 141303419314353) (lf 109961363914776)) (node (lf 22542605918217) (lf 51132995625029) (lf 141303352131776) (lf 12214460470))) (node (node (node (lf 112709673787525) (lf 17047347326) (lf 112709673787525) (lf 112709673787525)) (lf 3691405347) (lf 6778806307) (lf 3195205)) (node (lf 1253401) (lf 69823216672799) (lf 68726792429613) (lf 3539325)) (node (lf 106113677910173) (lf 12175328519692063703106) (lf 13651140118577370775602) (lf 10469531676)) (node (lf 1053937981860438178) (lf 712777) (lf 3326221) (lf 123157785346106)))) (node (node (node (node (lf 1597573) (lf 13423370312) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 68725718605909) (lf 3391773)) (node (node (lf 1433759) (lf 16107044964) (lf 1433759) (lf 1433759)) (lf 1581225) (lf 62129454243941) (lf 3211615)) (node (lf 51129237069837) (lf 1581121) (lf 110621361578709332567638062) (lf 13422362631)) (node (lf 11476983971) (lf 15906611405) (lf 68726792364093) (lf 11274977320))) (node (node (node (lf 13221601413) (lf 1597564) (lf 13221601413) (lf 13221601413)) (lf 62126769446959) (lf 69825364451415) (lf 3326251)) (node (lf 11879587985) (lf 12550750362) (lf 132506789404841) (lf 3441003)) (node (lf 1302559) (lf 1630403) (lf 13577312605488510992464) (lf 1015815)) (node (lf 88859811084653856798556166) (lf 101553901350691461298487368) (lf 140754603065566) (lf 117659287601196))) (node (node (node (lf 40134926082057) (lf 14362992726) (lf 40134926082057) (lf 40134926082057)) (lf 97318390276241) (lf 141302345490653) (lf 3244349)) (node (lf 47832446984211) (lf 69823350956091) (lf 1941613) (lf 3408249)) (node (lf 1318945) (lf 8486466157489704943750) (lf 9445818464107209818288) (lf 117657945423896)) (node (lf 10920940892388331929608) (lf 1761367) (lf 3219847) (lf 123157516910646))) (node (node (node (lf 95118293049477) (lf 15435874388) (lf 95118293049477) (lf 95118293049477)) (lf 1499191) (lf 13134568226422340206660) (lf 3227975)) (node (lf 10330320810210796666888) (lf 106115691405471) (lf 132507057627309) (lf 3441023)) (node (lf 123708011454623) (lf 1925325) (lf 974903) (lf 10469670940)) (node (lf 59926403964965) (lf 5704851481) (lf 3260687) (lf 12483264570)))) (node (node (node (node (lf 1597587) (lf 1597524) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 68725987057693) (lf 3277089)) (node (node (lf 1187857) (lf 15436054630) (lf 1187857) (lf 1187857)) (lf 1531963) (lf 7584161895) (lf 3490145)) (node (lf 85835946946058649289785356) (lf 1441187619047702560) (lf 140203907735783) (lf 688135)) (node (lf 24741763391493) (lf 663631) (lf 14020088513050138345532) (lf 126455112319016))) (node (node (node (lf 319495) (lf 13893173320) (lf 319495) (lf 319495)) (lf 35737416605713) (lf 140202833862875) (lf 3244337)) (node (lf 1204243) (lf 68723570860077) (lf 128108541313192) (lf 3285391)) (node (lf 6375612447) (lf 46734412128261) (lf 13577312605488242360368) (lf 85772107743256)) (node (lf 127005338443943) (lf 132506252353737) (lf 140203706269886) (lf 131952938975276))) (node (node (node (lf 110511187370117) (lf 1695844) (lf 110511187370117) (lf 110511187370117)) (lf 132503030833297) (lf 1153045214564942032) (lf 3350935)) (node (lf 118208171548823) (lf 69823350956079) (lf 59930565189677) (lf 3539321)) (node (lf 35736342732825) (lf 1044949476249747652) (lf 974947) (lf 131951596797976)) (node (lf 10994520702001000833058) (lf 14899929286) (lf 3326211) (lf 12214829110))) (node (node (node (lf 385041) (lf 123159664394326) (lf 385041) (lf 385041)) (lf 11437512784544503578646) (lf 1892455) (lf 3244363)) (node (lf 32437673615379) (lf 140200686117047) (lf 131957301805228) (lf 10201653272)) (node (lf 106113677893777) (lf 1925339) (lf 7986798679) (lf 126454307012636)) (node (lf 96768634470540) (lf 598041) (lf 3358995) (lf 109964048269376)))) (node (node (node (node (lf 872488965) (lf 15033983072) (lf 872488965) (lf 872488965)) (lf 16040452267) (lf 105180088500219139439820828) (lf 3227943)) (node (node (lf 5435957257) (lf 17046683772) (lf 5435957257) (lf 5435957257)) (lf 94905178124558541550665770) (lf 57731273269289) (lf 3424613)) (node (lf 85837127663781805736230924) (lf 12953575585) (lf 140203773452463) (lf 15033171975)) (node (lf 1368103) (lf 1712335) (lf 14093884496544902529118) (lf 100067101294636))) (node (node (node (lf 1368199) (lf 13422592072) (lf 1368199) (lf 1368199)) (lf 62125695639569) (lf 140202699612375) (lf 3408183)) (node (lf 10403111059) (lf 68723839311901) (lf 7315742763) (lf 3408241)) (node (lf 10805829787) (lf 112713432342661) (lf 132507192107217) (lf 102264782405656)) (node (lf 6715398561535624495238) (lf 5839167571) (lf 141303419248833) (lf 105565330604086))) (node (node (node (lf 1155085) (lf 16107823216) (lf 1155085) (lf 1155085)) (lf 8855301943827497320616) (lf 1153045214564843680) (lf 3506497)) (node (lf 6715326495144419672198) (lf 69823216705591) (lf 62129722662957) (lf 3391869)) (node (lf 53330676293657) (lf 745551) (lf 1007699) (lf 94568469331996)) (node (lf 102816082665643) (lf 122060220711062) (lf 3547567) (lf 109963645616186))) (node (node (node (lf 647215) (lf 14362312790) (lf 647215) (lf 647215)) (lf 12819292311) (lf 108203214782563847118569510) (lf 3211601)) (node (lf 10404369013426501148690) (lf 105015911309471) (lf 62129856929839) (lf 11275395112)) (node (lf 123705863905425) (lf 7315529805) (lf 8523849851) (lf 94569274638376)) (node (lf 129754184654988) (lf 6376087579) (lf 3277079) (lf 117660629778496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885917760) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 122060556427418) (lf 3244315)) (node (node (lf 1695889) (lf 15033401440) (lf 1695889) (lf 1695889)) (lf 1499289) (lf 127558852591782) (lf 3178845)) (node (lf 981886983952621714) (lf 140200551833759) (lf 69826438324271) (lf 12483354682)) (node (lf 2886000675) (lf 14832738501) (lf 8523833435) (lf 13087604776))) (node (node (node (lf 4630618117) (lf 16107044931) (lf 4630618117) (lf 4630618117)) (lf 35737416622125) (lf 121510666272924) (lf 3195179)) (node (lf 10805715085) (lf 12752216234) (lf 7584161833) (lf 3457383)) (node (lf 990879889489084556) (lf 680003) (lf 62129856946225) (lf 15436144742)) (node (lf 56628540137507) (lf 62128917192781) (lf 141304358887647) (lf 109962706092076))) (node (node (node (lf 40133315338245) (lf 688207) (lf 40133315338245) (lf 40133315338245)) (lf 132503030849709) (lf 6510321697) (lf 3391803)) (node (lf 30238247673875) (lf 35738356244535) (lf 16040960235) (lf 3391859)) (node (lf 14966579355) (lf 98530627489893313900199942) (lf 9445818464107210014928) (lf 10201194520)) (node (lf 57727649128487) (lf 6241820741) (lf 3162371) (lf 13893025846))) (node (node (node (lf 95118293082253) (lf 14362001492) (lf 95118293082253) (lf 95118293082253)) (lf 3691405331) (lf 7181492323) (lf 3227973)) (node (lf 2214797335) (lf 96114251522628260181950494) (lf 68726792233005) (lf 3359103)) (node (lf 123705863954589) (lf 1695949) (lf 1040503) (lf 13087506460)) (node (lf 1053944579064422562) (lf 712729) (lf 3162383) (lf 12483067962)))) (node (node (node (node (lf 1204359) (lf 1695811) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 68725718605853) (lf 3522845)) (node (node (lf 1695903) (lf 1015908) (lf 1695903) (lf 1695903)) (lf 1581209) (lf 7047274597) (lf 3277151)) (node (lf 33537319477269) (lf 35738356260913) (lf 110621361574202983892762670) (lf 13422878792)) (node (lf 11409866915) (lf 14832738445) (lf 1711436586065690716) (lf 117659019165736))) (node (node (node (lf 107761535877253) (lf 17046683715) (lf 107761535877253) (lf 107761535877253)) (lf 35737416605737) (lf 69825364418591) (lf 3440941)) (node (lf 14027071633) (lf 35738222026797) (lf 128108608430249) (lf 3309933)) (node (lf 2214846491) (lf 1613893) (lf 13577312605488510992432) (lf 1106044)) (node (lf 88859811120685952352403462) (lf 101553310987325458780586000) (lf 140754603065534) (lf 123156845821996))) (node (node (node (lf 79791760533807327459983364) (lf 15033172047) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030833321) (lf 123710025212065) (lf 3277117)) (node (lf 84022336846697872777953286) (lf 35738356211759) (lf 62129722712165) (lf 3424633)) (node (lf 35736342749213) (lf 1646665) (lf 9445818464106941382832) (lf 123155503644696)) (node (lf 10920940892388331913224) (lf 5839052823) (lf 3227907) (lf 12214632502))) (node (node (node (lf 112711552966797) (lf 16107044948) (lf 112711552966797) (lf 112711552966797)) (lf 30239992635415) (lf 13134568226422340206628) (lf 3342663)) (node (lf 10805780631) (lf 140200686117051) (lf 131957302051020) (lf 3473791)) (node (lf 88521223381137) (lf 1794255) (lf 8523800679) (lf 117658213859356)) (node (lf 90671650296583557193433100) (lf 696345) (lf 3293455) (lf 139650460008506)))) (node (node (node (node (lf 1597603) (lf 14362001475) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 68725718556749) (lf 3293473)) (node (node (lf 2214731789) (lf 139653412798566) (lf 2214731789) (lf 2214731789)) (lf 34638710399019) (lf 62129454243881) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 1441187619047604256) (lf 132507192058031) (lf 1106004)) (node (lf 55528357437477) (lf 647239) (lf 1711436585126035516) (lf 131952670539816))) (node (node (node (lf 581639) (lf 13422461000) (lf 581639) (lf 581639)) (lf 62126769446957) (lf 140202833862871) (lf 3260721)) (node (lf 1812127763) (lf 68723570860061) (lf 131957033337000) (lf 3309935)) (node (lf 2080595991) (lf 55531042021381) (lf 13577312604388730732592) (lf 92369177608216)) (node (lf 127005875314855) (lf 123709085524113) (lf 141304358904033) (lf 11543740460))) (node (node (node (lf 110511187435657) (lf 15435874383) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607913) (lf 1013431976714698912) (lf 3375425)) (node (lf 118209782161559) (lf 69823350956063) (lf 68726792478765) (lf 3187075)) (node (lf 35736342732817) (lf 936859236700815496) (lf 974931) (lf 10201563160)) (node (lf 10994736874783114616866) (lf 122060220711062) (lf 3350935) (lf 139650191573046))) (node (node (node (lf 647185) (lf 14362116182) (lf 647185) (lf 647185)) (lf 11437512780695877238806) (lf 108203214782563847118798918) (lf 3260747)) (node (lf 10404224882845128286226) (lf 140200686117039) (lf 1957999) (lf 10469212167)) (node (lf 123705863938193) (lf 1053962173398220994) (lf 7986798647) (lf 131951865233436)) (node (lf 129754184655018) (lf 1794139) (lf 3162391) (lf 12885549120)))) (node (node (node (node (lf 1409359877) (lf 819267) (lf 1409359877) (lf 1409359877)) (lf 12819226791) (lf 105181121517887267174711324) (lf 3326247)) (node (lf 3288604689) (lf 94905178124558541550665754) (lf 7584161893) (lf 3457381)) (node (lf 88521223397517) (lf 12953460897) (lf 8855513644349823500462) (lf 15033491552)) (node (lf 30239321546787) (lf 1695943) (lf 14093884496544902529086) (lf 102266124582956))) (node (node (node (lf 1630343) (lf 126457259802696) (lf 1630343) (lf 1630343)) (lf 62126769446929) (lf 9371954918371161129118) (lf 3424567)) (node (lf 10335994003) (lf 68723570745373) (lf 7449960547) (lf 3441009)) (node (lf 12819112095) (lf 112163609419970) (lf 132507192107185) (lf 105563317338136)) (node (lf 8486285992611741450374) (lf 6107603027) (lf 141304291786976) (lf 12214362166))) (node (node (node (lf 9887797121270329483268) (lf 1015887) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8855301943827497287824) (lf 1153045214430625952) (lf 3522881)) (node (lf 7895918115861830975622) (lf 69823216705583) (lf 68727060930637) (lf 3416479)) (node (lf 53330676293649) (lf 876623) (lf 1007667) (lf 100066027552796)) (node (lf 102815948431523) (lf 712789) (lf 3211529) (lf 13893058618))) (node (node (node (lf 9961593105864873607174) (lf 139652339056726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105015642742935) (lf 131407277777063) (lf 3244369)) (node (lf 102815008792731) (lf 140200551866551) (lf 69826572574823) (lf 11543085063)) (node (lf 123708011454617) (lf 6241755205) (lf 8389615723) (lf 100066832859176)) (node (lf 1433647) (lf 6107586587) (lf 3326231) (lf 123158187999296))))) (node (node (node (node (node (lf 1106053) (lf 139650862661696) (lf 1106053) (lf 1106053)) (lf 3154468903) (lf 1810525) (lf 3277083)) (node (node (lf 1302663) (lf 139653010145376) (lf 1302663) (lf 1302663)) (lf 12953510041) (lf 130857387475110) (lf 3244381)) (node (lf 1286173) (lf 7084410014100092207262) (lf 69826438291503) (lf 12885426183)) (node (lf 3422904355) (lf 15906480325) (lf 8523833403) (lf 109962437656616))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (lf 35737416622121) (lf 1826911) (lf 3260715)) (node (lf 10805715081) (lf 12752216218) (lf 7047028777) (lf 3359083)) (node (lf 120956816408716) (lf 811075) (lf 62129856913457) (lf 16107044871)) (node (lf 56628540203047) (lf 62128917192777) (lf 141304358756543) (lf 13892943916))) (node (node (node (lf 22541666164741) (lf 1695828) (lf 22541666164741) (lf 22541666164741)) (lf 132503030849705) (lf 53332555735073) (lf 3440955)) (node (lf 30238650343447) (lf 35738356244527) (lf 16040943787) (lf 3252619)) (node (lf 12819095703) (lf 127008023060679) (lf 9445818464107210014896) (lf 13892780056)) (node (lf 10920940892388331929636) (lf 51132995510293) (lf 3187075) (lf 12214501430))) (node (node (node (lf 112710479126669) (lf 15033172052) (lf 112710479126669) (lf 112710479126669)) (lf 3959840803) (lf 6913024035) (lf 3293509)) (node (lf 1677910025) (lf 106115691405495) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 106113677910169) (lf 1679555) (lf 974951) (lf 109961632350236)) (node (lf 1417261) (lf 794709) (lf 3211535) (lf 126456320278586)))) (node (node (node (node (lf 1335431) (lf 1695939) (lf 1335431) (lf 1335431)) (lf 7449600047) (lf 68725987057749) (lf 3178785)) (node (node (lf 1695919) (lf 17046683748) (lf 1695919) (lf 1695919)) (lf 1384601) (lf 57731273498697) (lf 3318163)) (node (lf 51131384602653) (lf 35738356260897) (lf 132507192090855) (lf 1695751)) (node (lf 24741763391523) (lf 8707854109071898083468) (lf 1711436586065690684) (lf 123156577386536))) (node (node (node (lf 73735) (lf 17047249022) (lf 73735) (lf 73735)) (lf 26941055115281) (lf 105784551419033653416149022) (lf 3522861)) (node (lf 14027202705) (lf 35738222026781) (lf 132506789159081) (lf 3211631)) (node (lf 2214846487) (lf 55531042054213) (lf 111225344864161882050265136) (lf 17046683655)) (node (lf 96218610196643) (lf 132506252353741) (lf 140754602934462) (lf 11543543852))) (node (node (node (lf 84122371432581) (lf 15034081376) (lf 84122371432581) (lf 84122371432581)) (lf 106114751766673) (lf 123710025113761) (lf 3326269)) (node (lf 84023517438318590189256710) (lf 35738356211743) (lf 68727060930667) (lf 3449251)) (node (lf 35736342749209) (lf 44535120437257) (lf 9445818463007429755056) (lf 10201366552)) (node (lf 97318121824393) (lf 52232641372183) (lf 3252619) (lf 126456051843126))) (node (node (node (lf 918828891648401540) (lf 1015892) (lf 918828891648401540) (lf 918828891648401540)) (lf 11437260579116744491030) (lf 13134550210374361710628) (lf 3162443)) (node (lf 87971199107208) (lf 106115691372719) (lf 131957302050988) (lf 3539327)) (node (lf 106113677893785) (lf 1925327) (lf 8523800663) (lf 123155772080156)) (node (lf 90673421184014633310388236) (lf 794697) (lf 3326223) (lf 12885450816)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745452199) (lf 68725718556701) (lf 3391779)) (node (node (lf 2214731785) (lf 16107143280) (lf 2214731785) (lf 2214731785)) (lf 34638710399003) (lf 7047274569) (lf 3375461)) (node (lf 85837127663781805736280076) (lf 1441187618913386528) (lf 140203907735727) (lf 14362001415)) (node (lf 55528088969221) (lf 778319) (lf 2089087) (lf 11275305000))) (node (node (node (lf 1122439) (lf 117661166649416) (lf 1122439) (lf 1122439)) (lf 35737416572945) (lf 123710025162911) (lf 3309873)) (node (lf 5570224147) (lf 35738221912093) (lf 1925227) (lf 3342703)) (node (lf 4228112407) (lf 97926090784102505085681668) (lf 132507192107241) (lf 94568200896536)) (node (lf 127005875298467) (lf 132505178546321) (lf 141304358904001) (lf 139649520484396))) (node (node (node (lf 110512261177481) (lf 15436734566) (lf 110512261177481) (lf 110512261177481)) (lf 132503030800529) (lf 1153045214564941984) (lf 3408193)) (node (lf 118209782145171) (lf 34638576148527) (lf 68727060930661) (lf 3219847)) (node (lf 53330676293661) (lf 1044949476249747592) (lf 974899) (lf 139648178307096)) (node (lf 10994736881380318609451) (lf 14899929238) (lf 3416479) (lf 105565599039546))) (node (node (node (lf 385055) (lf 126458199326806) (lf 385055) (lf 385055)) (lf 11437512784544503480342) (lf 108203214782563847118798886) (lf 3293515)) (node (lf 10404368998033204142098) (lf 140200686117023) (lf 62129856929895) (lf 10470088732)) (node (lf 123708011454621) (lf 5436448837) (lf 7986667575) (lf 10469998620)) (node (lf 1062946280693907596) (lf 6376104027) (lf 3211543) (lf 13893107776)))) (node (node (node (node (lf 2483101701) (lf 1597540) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 123709890977949) (lf 3408169)) (node (lf 5436088337) (lf 94905178124558541550600218) (lf 62129454227497) (lf 3539301)) (node (lf 121506572230797) (lf 1153027620231053472) (lf 9372022478413690945710) (lf 819207)) (node (lf 30239724216359) (lf 1827023) (lf 14093884496544902398014) (lf 105564659515436))) (node (node (node (lf 1122313) (lf 131954818023496) (lf 1122313) (lf 1122313)) (lf 91882494582086001678942224) (lf 9371950412022486253726) (lf 3473719)) (node (lf 46731190509587) (lf 11658630518499585654812) (lf 8255299691) (lf 3457393)) (node (lf 14966595743) (lf 109964384813188) (lf 141303419347177) (lf 10201096216)) (node (lf 8486322024707362447494) (lf 5704933395) (lf 141304291786944) (lf 13087719478))) (node (node (node (lf 86321394720901) (lf 1695868) (lf 86321394720901) (lf 86321394720901)) (lf 8855301943827363070096) (lf 6913040483) (lf 3547567)) (node (lf 7896026205551489900678) (lf 69823216705567) (lf 68727060930605) (lf 3441021)) (node (lf 87046200935750735069642768) (lf 745539) (lf 811091) (lf 102265050841116)) (node (lf 129205167038635) (lf 5839167513) (lf 3227913) (lf 12482936890))) (node (node (node (lf 1187975) (lf 15033204832) (lf 1187975) (lf 1187975)) (lf 104465886920854) (lf 130857454854342) (lf 3342673)) (node (lf 102814874558611) (lf 140200551866543) (lf 62129856897071) (lf 11543830572)) (node (lf 123708011454609) (lf 7315628109) (lf 8389615707) (lf 102265856147496)) (node (lf 3288719403) (lf 14967087323) (lf 3522841) (lf 12885721152))))))
set_option maxRecDepth 524288 in
private def p2287719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd24c3c3ff07a50bc61c2838106a50bbe17882ef012126161ee887491bf1e1446f875893070ca41958352860b0c0c182809093030ed422d497f87420e6c2a6497d894a15e20f1c4c703c525ee0ee81f292f307740c6497781fe048a4bac57b0b3d1b3e032816d0251171636a85c50009199636386648d9b1b3436786bc8bbf1b1c2ef447f8a2611fa4b9c58112e3104c2c8496f92be221a33cc67906c525b61f6887092bf0f9c438494388be12444a1895f08d925ae15888b092d315742b085930c4211b245dc0c7018a22ea4a4c2b112912576197895c92cf163c496c8f10a6915de064857704e5229e127824301211a76453807c8c4324b434e45ff89ae163a2edc5db0bfd179e2f3807c820b051408245d98bb218824b2c2af12c1258e2b587d48ce719cc1b1496182a60c4a4afc9230c3d257622f846a92b302ec4ac4933895e153a344c5670ad6225449987d48ceb1a242e8c3630ba219d24adc06d03f50b5e0cf82d704e125660a0810492af164c2ac846c92ab077c0fc49538aea068c1384951846a137c4a4c581058a163c4638310928b11b42ac858e928712440d181c682b7056c479858e8ca30b9c15342e580fa0b942f586b30ca124f6455858e926f02ac04843d787ae250c1eb89370ede12244a4893d0eda0d1c4a2877507660d5c3b5877107da128c39980590eb1253e21883d2929b052c189494b85a20c424a4c773091a1dc24a3c6390db1091e1238090928b12743b849438ece12843b849418a2624fe1a3847e87af0f5c49b876e87af0f5c2bc43d187a20d5249ec3dd0ed524ee12c8249012124e61db809087af19bc3bc85690ad61db43ae843512721ccc06a83d692730fb43b5466f8aca15e210ac0ab042a02422e3c5c70cde0d8a49bc3e70ed524ce06a83d89257117c23641a584e609c406581a7034a22ea494c57b0b1d1a0e2b882d109fa125445045a38132025c18a45a1897212f423540458b4615442d040418b0e0a6a00ec5570aba167a00dc6cf0d05000e2b882db04e5000604c80970086010400e801b007e030c00080450e6a1e5c48080030eb20a5c48e878e80070aec00149158aba164234cc699012203f417d82a68d33076c494404580820a3c0228914835f0d1c1ed404580820a3c3a386f30e82030c0498019008a1d5415d82b905621ccc39b873b0d3203fc07e8017012207740d7818c8d330aac0ee80bd002d175e3388362808b0a3c020874900820a3c010801f012e026406180450e861d3c18b865707ba175c3a5869907b224ac3a8492985f20a9248cc2ad0fd5245e44282b90f5923ee21a83d68d030bfc18080908c17066c0c64603886a16ba2e5c2db100d0ff60ee82aa852f05c4077411b85d224a2089c13b01eb0a9c155813d0c1503361208090800724cc08940018086010400187351202010c00180010f15000e020828f05161cf43a480018236026404b804100e2000c00083fd11f61a0406685d70bee195c2e58317062a180c14b80f491f7046c04c8097008201c41fe86810bae195c0018001062a0b141ee891901e90ff608d804100e20074010800300020f7406785f70b96180c07b83fd07f20f22464c2f505ee0242350c8fb0d41182e10c80908237010c020860b0e6a240400d801d0086025c04c860b0f161e5c15d8417062e232408d460b851e01043a4828f0082007404b89170132006c30582bb0ea924d62b385690ea20d1c3a5460b862e195c2eb860b0236105c3aa493391920c5a1ecc34707b124c636888b9125524be2bd84e30b1d246e48d892a8cbb197418b492d8d821b82495c45f091a11ba48cc919019d24a61758090924f084c09e8090924b0e6c1ce83568c1b176c30648a991521a62491c6dd0d31248617682a6923f0f9c434491d87ce1e2a48dc6990bae1b2c48648cf893a0c5432ec65d119e15e248bc041122d24662fb86d70c05245e147891585161cf2489c6990bae1b2c2bc46258dae1892464c8c90c1524461478790921f1e44147874e921b12342bc48139026005a485c3b306ad24262498578920f1c544238090920b0ecc22e47d99202241234dc6cf0d351c163ec8705002d189e3598626920b1cf4145873492070f744344901851a0a3c3c048ff84aa15322fac6d50be923f60a2810291f71b9c35c48f985b6167a47bc4ff09ee23d603e83630bce1b5c33848f3918e0c5a349c6950d2523c636d86ba91c323bc35c46e591c21b92320c5db0c8123be37386e48d471a8c36786ea91db1b3c36648eb91821b22474c1410176036a473c153062d2396375863d8d9e18f2471c1a308ed2386373865491bf108420f837491bb0f9441b46c38ac6164436186e70db1236e20b859091b31b0c2b148d781fa0a9a46ac57508ee158413a48d380ca07ea2f7c66d0bab01f42ea85ee91a3019405848cf8bb61b4a466c29b0b1e07a418848cb918e0c4a464c6dd0cad231e32b86db8dba1b6a462c3b908b1230e31c86c891831b9c35046398dce18e245fc313117b1b3436786589177001403e85c90dae179a2e7c0050b9b173c2e648b98d821a7245bc5db0cb922d636e8680916700141b185cd0d8e19ca458c5810b1d22be2c788ad8af222ae36d88a98dba1b2a453c5e50daa18c2452c2a303ed228e0ba816501210dc61b880169143068c23b856104e1227e0d384ff08ed227643283e110cd) (ReplayFast.packedGroup 6 0x27c29a4a1187260e6429549f988c627e2507c5210b020c2c11c82b10b8616fc1f683e510ca10d422a83a312ce283626b88689417214440e871f11e922f645e8310941313dc23a4a0787da1d520c7c18f033a071a40fc271103e09ca502c75514070fb4437438f80da0e3a27dc4fb0a59280616c827293db13344f684d90bad1afe42f80150016004c35f490587e220d448288668daf211c36b49cb9336272c4dc49ff875e11624fec23104721e7a4fdc2e305c2179a4fcc19108d927de15781570625007e0e3801f03951ef62e485cf0bce13ec3394325864a09843de46ff87260e6429943398cf2171c002866104ce1bfc19c49f5829e0b2418942c7844e0b1c18849f38d160d124f2c587027227924f8c1310266167a4f7c399072e166a192c325064e236216ec58705ba14042ce49ed899a11c419885d693d31e244f449eb8596167a4f4c00b002a004c33544cd899a118423649e789f2133429649e585be167a4f1c8e10a591b5e00586d693c30b0c4efc4f50b5923763fb88dc93bb121c42b469580161a524edc2d305aa15ca4ecc19508d9275e3e280150016004c35849d590ea06543d549838b0e2542372c58705960c44372895092ff0e8c22c49518ada13f42ce492b8aea068c248845f08f11c160058704808f011c0e4482b801620aa46ec0150026002c35548d7898201f435a8508905f0d0c1ea482b80260054333482791de1672382c01500261c1234ac01500261a5236bc0150dad208e2ce84f5090d207e0cf819d1175206e1188534902f06740c781c8902715c413841158826055c08a480f90fe128c3c7480b828202ec07047f180ca07ca3dfc22b099e23d2348c57b0d921b4c36588ef116e1b6c4ba83130622164409983f7068a02742ea86908f4713b40fd4785909e0fc43a34765909e0f8442547418e8223743a1474187c60fcc3a5472180aa0edc05841f183e200b238ac2fd0549090e121824f0ded1bfe23188d88df71e4426b87948def046c04880fd05511b9e2ca858f081a10642be86728dbb211c0ee81df00161b5e00986a88dab13a400a868e8d8f076c0ee837501211b162db88d68227021c08940178e52005a360c71d0d811afe39686be8d671bcc35946b18e061ac2355c7090d551aa638a88128d4f1c6435446a58e4a1a9a34ac6f70d491a3e39086948cef1cc4347466b8df619da333c6ff0cd5194e3868666865700f4195434b873a0d2a1a4c39d06910dd63888652806b0e541918034802b00541ba400b80160dd2009c01306e9005e41380168d83206c00b46bf9056005a359c741002d1ac63df80168d571fc400b46a9902e005a353c823002d1a963b280168d2b207c00b468f905e005a33bc785002d19ae3d180168ccf202c00b4653901e005a195c32b002d0d9e1b38016800b194c002464f8ca6193a315c6530c551876329861c8c13194c30445fd8ca617f22f1c6530bc5178632985e086c71a3c1b1407d8d1e01f2331c68f0ccd185634786148cbf1acc358461b8d8e186a2fcc6c70bf11916363866a8baf1b5c2eb45c98dae1722317c6d70cc5180636a86008c47197c31146178cbe18ba2b1c6dd0ac5174e36e85d283131b740c445f38dba1912051c695014517c636086be8bdb1b0435245e98dce17a205cc6e70171158e362856289871aac26145e98d4e130a2e9c6a909850d8e33b83628313185c0c440b98be602e2051c5f1014501f62f6807c8ae717a403e40058ba600120d2c573034924364bf8982917700c445d4671873219c2344c5650d11237e15c895082270234089489f8ace243244ec575113d21ce3c488de8a1b1234495400384c2000a0d6c033035906a601981a8835700cc0d5450b8732142a19cc321067114261cc8508885f0e642864345872e10ba19bc321066d0136017804c806b00d41a243ad87260eb21d5c3930755033e01880ce842b0bf42d941bf8742085206ec03901b9038601c80e081b700e406d40df8072037a01dc03b037d06f601d81bc8a3b0e8428e41bb807606ea21ec87311390cf61cf843c86530ca419e433f86520cfa21fc39f087d0d2e195834a8a3f0e8428f434986560d220f1c21b03c523a601c88e893a713f44e8c45f08ed273e1ed884a939b16e44e5c43508ad17ae2f5807c8b93172400249c9834607224e3c4a3094a222a4e2c52b0a6a13e411d88f48c93197c32449c3918609c2321c6e70c85249e0558926938310d41d9845291b31b9c46c424584a6091404848d183ba0a92302c05511a1173607b80050b9a1812338c3630a1219c436b86ae937f0ecc22a49bd92ea26ee47786c88c6b18d4359861293730f741f6874a936f03541ea49b5894a19ba4d9c1df054926c628885ac935f15ec33788ab0b190e061c0838b0a9526b6054802c91af235c4c949ab885a10ac47a48d785da235c49d49a98b6e144c2a345e58bca01f24d3c3e907ce20e22f2c5e50daa183a4d2c5190b59268e1cf839b08b526862bd8590933f00fc07745eb8d6617aa1e7c3cf08f12676265858c92c715944b1499b87ce0fb43a6487387ce0f74439499988020a9a4cbc5690ad61f22468c3b711a126560328120931313ac2a54983930626221a0c3290681264e176831e852f00e401b86f7052e1bca4c8c4a90a2615324c7c1070849263628884e90a95262e1a383d2931315342a7838b098a)) (q (ReplayFast.packedGroup 6 0x1bfc47b47bd87321ef252fc39914bd22862ba88a093570e5c4d545c58642171236ac4eb0da925ce15a897292bb15ac2bc492589d62a0208ac2bb0229123e247895c828305044924a9d8b6e2a72089c08102252a0e2548a8290571e9c41547058fba1c121a5c03d06950d2601e8348956704a4091806b01fe19da555c86300162aaa504c3bd077e00143368679006a2822558c1db05492abe0ef82aa952316041628a90955b132c2ca4aab90c6005400986769553027c04e853081af035c1ed4aa781fe049a549ca930ea92a9617e85ac8d431a8429540dd89be24a205dc0bb01b92a8e2b682d30a0e16724f1c57b09ae278a521c4d714852a8615c892e953f0e1c1a04a998ff208d43d4462189ae188454c4a9d85ea29d254cc4d715312a6e2b889fb0bce10a42cf4a9988be122c2364a9787420e7c2d54a95898a147a549c6db125d05061b2839b073a2a3c1a940dd82820372548c2610562254c4a38590951f00a41a046958ed21a5249bc13b126d087610c821d03192a361ce839f07b52a2e0098015065628b43534a6d8afa13442c7468b88c21a2a1c6c5b71322144c1db838c8cc3103453645c58b8a198419b4a89915624a2543c8a908d92a1628d82f50b59079630d857282e707ec0f984e903c9058e0b981629507143c49f4a81849a256a0b1c16301210e362db88c90b5901be0918121071a01ba49cc99114f624e204cc099013614d253fca670b1d29f621a85b50b5529ee28985ab029216b253cc56714ef12642bc4a758a2e16b2539c24d0a8d29c62be84d50b1d278e24589e28c43188449448e58b3a239413b49e392a213f44f14a6f881229b62bf859094d70fdc338415d86220c5c52882cd02ba23d2534c23702ba0c5a533c55908d524b6496859494cb11ac531c5590b19298616982d511e9133e2678a608f7f08ac3df88f514c315f42c74a5f8a0213e447a49d38916274a52ec92905a2232a52dc2b9062129664fc81d294af030c1ea4a5589b614b2350c6a108e9294e3dc85810fa52946167815182a20c4a527c5c90cd200d22f7c0ff054d091e12b8246834311dc23a81a10bde00d2269c55d0b39103e269840e949b065411884db1285292e13182650b91262612983b1131129262c6857d0afe19e2523c8f30b2929162cd88e10a55290e49488f191e214b2520c1a3039528fe2bd82d10ae2167a51ec251063d22e651784e311721b842c74a3b8b1e23c42954a2f89c627624f5c29d016a182614d829d097603dc30486789397035c1ec48e78472239a49ac4bd11b123de29a852d07520e9447b40a18142128c43480a10946234e1f6874e8c570b0c2d840a1814218aa127c24f11a50b7651182dc881f11844ec415b884e25d2050ca050b0202840ad8749081e266c4e584570eae109c16f856505b624d44e6c9bb0b3d103e3a485810e7a0ac449a86c90d9623bc36d8591081e1d344e584570eae109c2b289ea920b0b24517831282b7028450283ed02b627344824a398c4a1abc28449cd8b020fcc1f883e5106a219c432845d08ae27341da8427086e21c448385650cde1b24477859b12ea13d427e82db10d61f1c1a381b9090d056e1f680a1140a1fe40ad890590da0fcc482426784ce118c2b1415b8562160411c886909ae056c4b388670746117251bc85109cd28d613483bf0ac528ce1068205038d28c62c082b511b528be096829c945710bc2994a27840a19c2507c46108d50b5e13082d6940309840638a0089f708a427d49838a2216aa345c67308c6173a050c0a10c571cec1f687de85bb0a8447a814f05aa0c4a150c22705a60c42050ca0513061d2450780a112690a5623583c50b19028605087530b76266a050c6cb0db616045158a27052a0acc2c086cb0db6248c2c6840f0e9a16e43ab82a1014103ce13086ac81431d1439f85810d961b6c50a858d081619e436488ef0aca0b742eb86390de203cc00280a113ca000c16fc2810e71028636885f10da6188c3a286f10e7e27142f380a1013607340cb874e81e7160436586db142a163420586790c561b24477856505ba07542eb868b0c3a103c36885f10da6188c32180f307ba27142f383450142026c4ba859b03960b6c27e81ac854327e43a740f384d20b7c07982a0852b1b2c36d86c911de1604267858d081e1d342dc87570aca0a543a74a0f941e24d62bc83e9133626e42b287430eae24d4516c43507a5283e39e82b10e8a1bc439f85810d921b4c36588ef116e1b6c163858f0b22103c1bf840b0e9a28b43a985b50eae15941658a0f06260c4425c89f1046e23d2516c73d0562160436586db1457163c513c4d70e9d260e502898307da21b451385bb07e2219a514c26112a5289e51386cb0db61b4c45b86c911de211440887130b021fe415882c713ea288c2c785910baa0dfc514867908120fdc43385b510e21594165897494531fe41588581144e1b2c36d858f09a221a2513c57907e2159443385b510e1289616d859c8d5b0b6c15044e789ce0d8c3564a23846e28860ac8316941f1594165859c9307281450783ed1305287e110852c943b0fcc41a4a1b89f216724c1c7f90b020fc443385b910e2159433786c911de0fcc1f2883510ca286c2cf8983084e262c4354a1b85b6286614087c68ceb19d420d429588c213e42e982950b39285e09a829c942b105426e858c9427) (q (ReplayFast.packedGroup 6 0x24a44d08313097208141bf83f7037909e6406870f07220aec330878510c615ec168894b0b3a24a44d08313097208141bf81bd93e2027447a40bb90b60f4442782770ada12241b6836f06ca0b7415c82b105761e9c38286950af21b4c45b8623050a1d1c141878909120a5442d8711011e0234042827b102609e415288d10d8e01ac0fd82210176066c41981bc81770e741cf827f07a602ea13cc279054606340fc806b06e9204e388808d010a0a9c15582c30d8e01ac09081fb0296088418a427b81fe17bc13d80bc85bb216c427827705ba230c3c442778aca09dc2da886285bb08542448579115e1b2c36d8591108e102c42786d3116e085436586db0b221e14431837f101a1c3c1c8881305ba0a143a3481389a2214a3c2c29510b60e6c1cf83a10b6a152c2d8822105860c42076c711011a02140fd81f500d61b1c07f80bd024603b41484765834606022b6c7f709120a5442d839b07421d943e28785109e16ec2a582510f4e15ac54b886310be15e436586db0ad91ef613088128f0b11043de87849067072c254804b10651ef614687f68ecb1fdc3b286998e8e0fb4423456d8d3215b23b2c85b0eca16ec4894765873a0e7c3b2469989c6214a14ac69910b60504265836d0a1e1ef442b897905291ef625487bc84ef159413b44f183ce13c24bcc3d1109e24f62da8a968ecb26dc3b2491382fa268a10ac36d06de0e7c1b283a10b0215ec382821510c5230e25787bd90660fa442346d5891e20ca366c23311e9143624689130a191a661b7836509e1182e1e9884a8b8b08543e2456d8af60db41b7839b073e0d94494858d057a101c34a817708b10ff613280c504e90a56431856d0af61224429845f0af21b2c49186db052a211a0a0c84707d2050441943d187ce211a13bca9710c5090e1308813043b230c2bc4211927a29e2037c03b001e002404880fd00dd033615c8a5b118e24ba01dc1dd0d3200ec152800f03e607e4493838b025102ae4e3879481031b34296403b83ba1a640fc869903ba0aac07e80cd00760204570878081031a640ee800f03e6090c0ee800f031a066c468869903e6249c01d808109960b0c30582790f7615ac4be81290d921b2c20386390db616342ae827081530fb439e40818076003c1fe801509d21a640ee8adf100500ee46881dd031a09e40ee8699001e0ff400a82ab01fa0334274818d11a207cc10e808115ae00ec493886d061604a4211829115ba10d41e983e9068e20fa040c30b001e0ff400a84e90d32077415580fd019a2344161860b01021e440558ae90efa07cc0c682110152249c0cd8291093a03bc4ae80c30d9218e40c040af87da1cd2055c2c303ba07cc0c6821d044200ec38a89e28103020434c81dd055603f406688d103ba063410e82790075020646882c30c161b542908ae112f2077434c81f90422020405780aa84df127c0cb833515a5060613b855704dd02be04984d70472127c0c0856b12ba233c36486d30d961b4431c862312461b6c2f885350a5a0634572819b032e270c325827703961574132846b006204bc2c6832106ee0d3c3de85c48157003c0ee82a50d020aac0048699153e2ba457089790f8e07cc05580a9015e0a441f480ef15ba1f041e8898a81032b844bc869903ba0204108c1f3031a084412e408195d22b84041808106122342575c62303951b565748ae112f2182c00483fd03ba1a6400887cd03e607e40c686d504220974049888b03ba06340cd81f9099607cc11088690e3e20740c082a505862bac2ab855d04ca271c4be86c90da61b2c3688639116e188c36d85f104ee0c5400f858d142a14b409787bd88161ef2575c1dd054a0b0c0c6819b1387271c2b589c312b92ba60ee81b703192b9e3c58ae3894621a2325c5610aa609c2305c3fd0c16192c28788968c97077434c81f88c17223457181dd054a1a6418080cd05861c545668107093a20143cb87d3047215ac4ae86c90da618e445b8623062220a439581dd03ce0a4c0c08ae5032e0b0432585cf04ca182c1384ae58c16071a571c1dd0d3207cc1108ae303ba1a640fc84cb111a226c5728797019a03f41554ae58aca1274414885d0e5615e436486d30da218e431185f10a6a14b428084fd112606340cd81b70396007c3e9809b05a209c413b88cf149604bc2f34ae3900a2b8600781dd0d322b7e12181f29513135c4d746998d3223424bcc1b112f125ee544866e819b003c4bd824b0199278e3c887950f32278c3c9435186a212041a54add8286249c1098091015203bc13d880a95b71e3c11c88828d330774007806502361a0415581430d3208741844ad584262b5256ccad915b6222424a888a95b7124424f889095b31e443ca848b0f252b5e0ee800f043a07cc56ac24306112b4e26b847095a315442c7481385b6204a1fec10107f92b3e252869b11da11b42a9897c959b0bb415242a985d20aa20f0c1e105552b2e14680a0959303f40904abf8f8e0a3455f4ac780d607ea562c3e70f8d2b0e2cf820f0b352b0603e86b4957f0fb439c4abd8e720fb43e34abb82020a9a55cc329005925de0b88976956f223c16887cc956b1384540c4110b2917962f2815e942300744a9450f89d613a435f44f383be13a428784c889df0404202425f89de0dac279425b84b6020c12f433986420ce23dfc23d0f7d271650889c491ef) (ReplayFast.packedGroup 6 0x4a1d0c005114d0e7e00286f6802b001400a42ef800a0bba1cec005124d0c160028304872300143404375800a23221b7c0050d890916002824486db001449d40f5800a03d208dc00502350246002809086cb001445142f3883e13ba13bc55304ed09ee24f846c84ef136c24f89d8842b12a41d9835281bf224c3da84f3112d036e11a82ad01770b14188408f8c36276a046c6450069001642f808d0fee0a2c002408d811a023c3e288530176135c406870f072212742b580ed115e1b4c36586d10aba15642be857f116e248c36d85f108d608542ca837d059a0b3c3df88f514260c5a046c005011a0ac415d87dd0ed2211c141828f0e8e037c06d8a8d07be212a06fc39d011a0e7c07f80bd07a6037a002c0050f11097632188b70db60a7418889050b220fe43df42158176135c04787c5101a1c3c1c8849d01da1b2436986cb0c7222dc49186db04e60c441898a7f0b2a04bc11e822b06fa23d2076c49d12b9023e42980ed011e215a076c0bb09ae085424580d78ace22ba047c0050f120e741d081b5090d021626e8594800b0bcc3d38085038202ec290808f04ee09743fb800501da217c1b6836f06ca035c15d82b10d2a09ec38240d7817609dc3fb823901ae1f142b5897d0da622dc076836d06de0d9418882c3058a0a9c38242f3817609dc3fb823910be035c3e2856b12fa1b442f886cb0db61b4c45b84a5101a1c3c1c884df0572296c2ca8535062e133c2c782cd059e0de404f857f11e909de04781c101ae0dd40c582f301da248443180bb0f8a15ac4be86c911820e741d0885304ee27721bac2f301da0aaa179c85f0176035c3e2856b12fa1b2c36d80ed06da0dbc1b287dd0b020dd415a869510a6135c2c68407108e0f9c179884e87a301ac093437581ae1f143ee885f0b0202ec2b5897d0d961b6c1ba858e81af217c10a80bb094a0704290839d011e02141cf885309ae035c3fb825d07a222bc2b4860a87a30014076885f06da0dbc1b282bb05620ae434a87050f4e09ee13d82aa81af217c05d885309ae211c25280d710c625ec4d783e7080e213c076885f06da0dbc1b286510fba0ad434a82f382ee048a06bc39f07420bcc2d9400587a202ec06b897d0d9602cc42988470db6248c05d885f094a2034387839109ae27e4137858d000a1564524833108d50f461e8885f0176035c4be86cb124602cc252880d0e1e0e442c5885313f2211c205841504de173c33983c5141d0f4642f80bb06ea217c05d80d712fa1b4c45b80ed094a0db41b78365115e25ec2c088630e0a0a9c49082c30fee0e6e11c831085bb137413cc4190b29035e1ce839f0ad61f142b480d681db214c42f80bb09ae03b4046836d020602cc1b2836f0d2a0b743828279094a25f4365839b05761fdc1e8884710c6105c4d743d186de0db41b28705073e0e8417685b2873702ec252885f09ae248c4fc86db101a1c3c1c88a7f128a1b9c01385ce86eb135c42940cb81961722076c36f06da0d9416e870501da09e61cf83a10aca15ac2e2886281db0dbc1b6836505ba1c1407f869910be070405d8521011e02144be80ed04f20b0c14687f704ba0ae41ba4279817625f4369869904f20a3445b836f06da0d9416e870501fe02ec42f81c10a42023c04287f704ba08e452d83758f4e09ec152427986de0db41b282dd0e0a0a8c05d897d0da622dc34c852109da0a3405d885f0382148404780850fee097411c8a5b04f103b636586db12460dbc1b6836505ba1c1405d885f094a0704290808f010a0dd4151885309da135c2c7897b0b2a251410a8863080e065456687a704ba03b21bac0bb10be12941cf83a10b66214c43184d712f50b7634c80bb10be0db4149895905ba25f436988b7051a1fdc11c82b106220b1414287c485bb0e741cf8569139d0a5626f858e84f702ec2908711011a02141b783650d8e01ac3d1427983ea1e9a13bc1a313a5062e0c581ba82830ae445c40bb817605020dec8ed0af102ee05d885e82b30b144fb40d781ae212a05dc56d0912216c1e8884f04ee02ec3e2895d0d921b4c36588ef116e1b6c0de829505721e9c13c827b02b10a561cf83a105860b4443185b50b6109ee2bd82dc84f30dbc1b683650ada0f44427885b04ee02ec3e2848912ba1b2447786d3116e1b2c36d81bd04f21a54491858b080e0dbc1b6836505621c14429830b10b6211c13d84ab095e1b5442b427b852a216c1cd839f052203b40b8854308b105662b683d1109e216c13b80bb0f8a12244ae86c911de1b4c45b86cb0db609e442986230c72163413d84e102b109ee1e8884f10b609dc05d87c50912257436488ef04f625d416e427b89121f144ae86c90c72230c3c4827b109610ac16e427b873a0e7c1d083d5018606040cd81a313b9056642781e710b609dc14a880d07220e6c1d0815900ee01c413d83150442152c2da88630b3e167409c84b9144e06042e381a30c6208fa13dc9f105b90566427885b04ee122413d815905bb24f44314159862a20341c8859f0b3a12e42e385d10c1e1a341a2815900e608340af80c90301056618a880d0e1e0e4433888f50b4605643a3828f14821e2213dc85b109e09dc14a880d0e1e0e441cd83a10442152c2da88630b3e167425c820511ea174411b868d0f120d14257828f07961d020dec80d0e1e0e443c288630af60b444a5859f0b3a)))) (q (q (ReplayFast.packedGroup 6 0x1b6c46d8aa10eea1ecc231859f03520ac43f4803b092a101c20f842114aa163400b84cb00d625540054495807605c44bb8a870251118e16882850fa10b4e1f689dd05a61cd42bd87910df6127445789af05720ac415d84070ef61dfc3ac897702e200ec1a8c12900d619aa16ac02f10b50b4e040857b12fa1b2c36d8a1501ba236c36885f112461b4c31188b70d9223bc11c89c70dfe165c18585bf13ba1104169859d0b3e0c5427a8501084e052c4f882d509ae1c7c44485e50b46072c0cd8487090212d41a3835108b50b564d78535080e25fa169c2390b2e0b544f382d285ab1d3c1428ab685a70b4c16882390af6135c4d786b913f214d420586790c3a06b40e5802f01360b52115c22b0f9908f615886e481030fb4040408f882a13842c640818102023c3cb8495112d023e2398ad9047a023c3ca872710b220941e787d0811f15ec27e808f08c60c34245c59d037b06f4375446389ae13f429681bd0d7908f63c8871f103a21441e787cc810302041428754810308f42398ad909fa0a1439a82390e9e15e426b8080847b0a143a9422b850a1d3a047c4fd148608e4047418388d6283c231864b0bae18640d5408f891613f426b857b125218845088a3b0db208f41158393118223bc4e9859d0066060c168808e8bc301342f083ac8b8f004c00585c6867f0cfc0b28007048a256a545c1970b9d04ce09985e4950f01ac00b4a738db21b8c47788b7035225d21fdc3fb0ce1297e14d8a59830a06aa35cc321064e11aa312c57b0db21b8c47788b70b3a25d418883130a0204cc11e85e48bd303fc52a812285ab0b4c16a85e70c4a0b2c11c8a6114be279c23086b90d7617a44918a5891c3012c0e546ff93de238437f4a5780ca03d252ac41f084225e224ac4950fa506a615083130266218a047c08f0351292628a8090945b08d452a4a2b80e6057a50ec3dd10ed242e257890a81bb0ae406e48db8576236a50bc323064e11d2509c40b0b21284627e848b148527de1ee887a93d7117c24889d893bb165c18589dc91cb080410288e493c707bc0e882a493bb10a44cd47c9868e1f224edc5870b061614160864f0cf1147e10d851e8bc3178433f46cd94e21b32465c417119527461df88d88d3b1a7411f49cf90ae04a403586b28bf70df42fd496f87e2266c3a44429885225ba4e1c6af14550cce19980c10791069652581a488530a3c21448c384421532341c399072e011224ac2d1092a1a0a214c42910ce1ff43c782850f962214407843d05a215e436488ef12ea109c071884d10321c6c1e788811282269a283c22d032a230c18a43cf85a2126453c86c90da60f3c31185068b330a942cc82aa9347055c15d831290470f641a38822933f1ed4158879c9317128c2bc46a3808a167c2c28a5e8bdb0eec1df80ce80a7014c01645998286040a24ac599092a15744a9449589fa12544a885990d462282069c0d307a9166631e86eb0c7e17b40d184950b322542341c2d109fa011437786ed0c8217b4341497981fe2abc00944298852232249cc1a3093211ec46a834314ad24760d189d089a7134c1384429887a10a448e446f832e11ba214c3cb12720b4407183e7085221bc57385790d9223bc4ba8427128225c61f78834928323bc31c8940885310a44354959803e01324a0c347035e208e0618822927b052c11b8314927708341384429885229e2411c18104e6066c2ae882292730a145624937846e055418a48cb8576232c4d04031806200cc0c0493181fa048a3fbc559150d034606887f691e708b452d45fb86fe11c22fbc09f0bc90f3e46086390346126449387650c960f3a283c8c10c720b440d18953124e1d94450826304ca04e428380cf0bee17ec47985c888df0cd4237417980d604a4090802d080205e2493c63911de2842214c49905a210a2489c2d105961ee247dc89f065e24c2214c6d30c461b2447788c10c72068c4a987651142192c23c8265003a00c41cc8507064610a406785f70bf6292c479c5eb046e007a478c4af076e0d5a372c2390dc9217e1f3886a909703f442f48478542211c189884b062d23261f387f887c30f8443248c3839a052c4cf48b98d5e142a3c2c3130622027411285e482c305843c245998ab2166423b48a7848a07ea451c1df0991218e1888313046e179242fc1610241216e04b85e480ab00dc02a4857801a03fc4ca809090a7105c433484f845a0c5a425c23713b5211e0a681550ae520ce03586a890272b0c338859a901b285c4f5456f90e215bc43247f781fe02f2033c06702511e8e00580150f450b9610782e48fbb107c21086a682f30e14211416782f2059c04844ab895629ca3e2c43b0b551e9e16183128f47004c3594789859a08ac188478582da02423b4c15711e601ba3a3c00b0026005434745438016150a3a0c0d511f51816129816d0c09015602a80908e2323c42c7470f8972289a37bc3ed14391b9e255851309051b5628c84868d8f0d1c51646a78016004c00a86a68d8b004c00580150d811a6625384a310751a06009801500161a92328c51314f918c628984a90a89182e25489408b8f005432945c58aa217fa247c87f091e2202037c55112e10016002806e8077001401d458b800a2b522b6c005126d150e0028a8a871b00141c643df800a24e20b1c00502c5091e0028246801700140054013800a) (ReplayFast.packedGroup 6 0x1c043e9875d0af60ccc14b81710b3a1e6c15884f50f7200ec2f486b100d604a4203841f084216344eb84cb114512562b284a30af21b2447786830d961b6c31c821510521cac3e983cf11260fa442083dd104621ea1c7c58b13ed08562bd88da837b1c3c39c838f0eaa1594378873f0e8a118c399857b0e6a1bfc3a982150d921b2c0de88ef0db60ac415c876912ea167439d8737084e13d412683e90e860ecc2578549099613a42c687a3080e13ba10ac6ff0ea615942bc8489091a12844dc87510e862a0c1a383b3092a253c10a890b0f4600dc21083870ed218d432a88ef02b6162a3b4c2b9124a1cda31ac3130622052c11084550a9210dc52444638af61bfc2b282bb11b606f436c8579091a0104012438f861607041484367895e1532099c20502650d8611f863502bd03ee142874f0eaa1d143788565045603ec39d82b1052e20942bc42978aca06f207dc74f01f61ccc3aa857b0aca005c115870f08821da415c8737050600ec39a84a30af20a5c36582f905f61b6c19f824506ca02442318065080e04844ce88a4867f003400386b2852f1ccc39b803b05260d840368421071e2a9c19f833b052e0d9a3b4c0fb0eaa15ec3a286f10aca0a0c39a84a3035215e2348c347121508ae348870f04560b442cb8769156e1f4c489840705a20b0c42382b9057626643cd875d08421fa2423c57b0aca164436f88ed119615e23f4c9b313ad1da614286918e1e08ac3a4874f05860b2c39d82d10e721d541f487431372159400b80fb0e66107c21087a306c22a0c39b875105721a42387c5650b2e0c2c21489dd0e9108ae168870f04551c9e14287cc8e1f1c3c42387690e4e0ae415d828505a21fa2393c7690e1e211c16887270f930a143e347278af60b442b28017050a244c3e4879b119615e436586db11b61c9a465c4a310b70a3c3be47c98af6159427188af091a128c3e7877d00b20f743e4890a908f0b2c16185650e921cec3aa8017108e0ae415d885b0e6d211e3a48565002e0b4439c82cb0e760b0c423873701f6216e3998361007601b41c78aa706761aca07dc28301f5211e3aa857b0e72159427188af104b128c14187348fd3244c393879a867f1cec39b873306c201b41c784eb067e04a23b4c2d105a61d52387c2d10e1e1f041f487c68e4f1d740b8897700761c9a387c70f050a1d22387c2850d870fa43a140fb8eaa03ec39a46918aca12342bc828515261b2a335c41509cd101611a879487b70f6c47484048c3b24a44d0837f07ee1c3a26ac4e509aa19e22fcc4e114c10e3e1d784eb071d140e11b810c897b107c210800a86c326cc55d87a2866708b4066420d86fe18220d2c6d3116e1b2447787e705960ac4163866a82330f743b640fb8af6159446d86df11da15e4251874e8083098431c864311de1ef4020859d041a1304348850900fb187435b401b80360ac4130857b0dfe232c46d814d02aa1b6437186390c8623bc45b87bd008216744a5820111ad006e2bd82bb1196105c46d814d02aa1b6437186df0c7223bc49388b70036254c3b2859d1546211c13285030bf2069406740258af6277422086ff0576232c20b88db029a055436c86e30dbe23bc45b860d003616742cf894b040a17ac03e85e70d1a181c35a850906c212f41a283bb0d86099452580fb01820f240128118834b179c1dd81a5066626aa06ac87b01aa1d52393c12900d61ac237fc5210103159404046e580aa0d52366c5e50d4704bc4f8855d04e51a46130858714be1ef2345c8ef0c7214040cf84d28cd71a0c39187e70b0e167c099c313062202740994555877615522fbc2250bed18962ba893888c700ec231462189ae2b3a248c575092115562aa8a088bef0ae436641a5806206922c5c5711281090e2b882428b0b0e4c2fb4327864e1a2a291c2bb0ed1143601d8ab28923124448e44d98ace143224ac05711e101be15d806e842f11044b7418b842e062a019c55f079100be01780330df208e40d9c4a50395036601c80d9012104360aa831681030fb400bc01701020a3c3aa4081810206cc08641bd8af61b24477859d0da622dc4ee844107ba0c44102869083670a3c00b410d87da1d4a06ec58b03e902061f68017051e2774220810d037a15ec378873f0e8a037439d82b10c4a268450a80810b1d037600b810d01ba060e24e874e81bb06f439987450e7e27742bd81c10af21b24365863911de248c36d89510b3a037450a875109ea140439b828300761ce43a784d7135e101c2058183065e1d0c2568297090206cc1b284639262273a0dec57b0576236c36c86e30dbe23bc45b88ed0b3a0c442938578821b005c1688283051e1ce2040c40b01020c4418987bf0a5206f44f840818caa196447788ed0b3a148c2bc401787da005c3cb88970102224c3aa8463111a12942bc86d3116e08e418886d10be21b2c491885d10521cac24a855b0b0a043431084d909b6276a310c55913b214d4235837713b5043625285790da217c411c89e70da622dc18a83110d9622d436488ef13ba1104086810f126e05341e483dd0662175c4f986a2892b12942bc87550d9223bc2cf8427050a1f4c24a84fd87d2210224ac94113ed118e16882d3850a1f4a00bc2d307da005c3ca41a98d921b4c47788b70352167a00bc75310b21c9c2bd89dd0882271c44585790d921b4c36588ef116e)) (q (ReplayFast.packedGroup 6 0x2044389884509ea0d9436986cb0da222dc36d85f10f120c5c2c785950a62053c1bc82a086cb0fb4076886884af0a0c1f6886f0f520ae418587c707e2219c12b8a9911be1f7c1b2814b05820fb421a860304360c0448389810ded0d961f687c7062e19641f286f711da2194363895d092621aa12bc3ed10ce1f1c43787a90572038c43682570fbe160413082c5097a15dc43284350ca2260c1e5896506261dac0a5836507821b5c1a4841f07b50f2e32b86db0b22101c1e786f684af0fb4436886710de1ea415c825705830f94432425787960fb421a860314fa0b0c17f8301120e01fc12b83b905821dac0a983130cae1b6c37b84530856101c5564507819221ea282c4e9001513be1628973118e268a0dac1b50dcd139e1bc8674897b160415c863b0c7217cc36d8655119912560fd8065012111a615d82b10ebd0bce21982f2824f049c052812284370bfc152821b0b65118e048839114e910b626b8a4688570edc49943db88760f6a183c13d060d0f3e2da89c0878316d41d9843508b50eee0d2855908be11942c8866b0b1d04ce07f8a55026509a6203891481ef09a407b4365884227fa160c365118a107c16085110a850e3e3f182c50f950d8635e8a2c86bf0b143e94351898e086c28e4333893e06540e343238eee108444242a18afe15f4150421590920852160c36508422312150c8f50f7e288214bc40311f908fe27580dc8457138c43f4215902a1c5c47a41bd882a13942ca41a9834a29b447a841509c21652042c415010906962bf8a1282b727bc2bd885c826700345538a570bd103ee16182a681bf2a9c036897881bb001c03588a680ef109c4094045933e0ae448c401b802e006c3c58031851e1d2200dc01710d2159425185790d961b6c387874900361dac0b88713108a08ac220859710de15ec19981a90f520ac43ef803b0bd21aa4003806b02520484203841f084203f4142858d0dba132c06e82a48037005c3a4801b003900962b2849d046a22f42bc401d851e1e2a00dc01710d220443898845045621bc2b284a30af21b4c45b89370d961b6c2bd82bb115e29b418982a10cc213840a688f4802f005c48780170aca1c7c42880fb0f9a20741e788890e1e1d3c00d877102e21bfc445822b111a00743d7802505621f9401d84f30bd21a3c0358129083e10843a340258aca1d3c38f88510dfe222c3b88171003a1ebc2bd881d088204cc53985910b1e15e4203840b082a1a641ee89bf0252139c43a843100da12dc3a3401d8af611042b282b9003a23cc53985910af21954203869911de056c4df401b802e03ec3e6874f04562444428881d0e3e22342b283cf0036009200ec6c90c7223bc01886830aca1b24369863911de22dc18986a30f09005e022822b01f600740de85650e1e005c0d280df00ee159400b82b905620854246828f0ef61e4c3bf875909e605c401d88730bd20d4210ac07705620ae42bd8565002e15e436488ef12ea167421384f507d20a3c3bd87870efe1d641d9817108aa194c43940778aca005c06f85650dfe11042bd81330af20f5c24684a102e201dc32a865711de010436d8975154226842138407137e12f203bc56502660f742bc848d0af61bfc1888313013a085414b86ef0dd2190436d89a112520f04234856304c6099411f807711ca057c06785f50c1d08fe04e823f0c6618dc30d86150356057c0978180852f02742ce89f1040a0d8210ac311062602742b2892f044a1b6431c88ef00621a0c36641338af6159436486d30c7223bc45b80310d0625d42ce8133062106960d2848d0942085415d80de842b0c8c2208311062605540a682c10aca15ec10a82970db2081441343238cae1b6c10a82c18f2e224c42083dd00b21a4443d42978aca08541ee86d90c7223bc018868312ea17ac231868d06be0d120d2c5650af21b2c36d821501bf0a3c3cb4045845603ec00e885b037900760de870f0aca128c2bc86c911de1a0c3698623116e230431c86ff002e125414b8031064606943bb817107d2210400e859d008a15742c3842704e61fac4df80c3083e108428380df0d7d00762b28017034a0fa442084a30af21b2446088ef0d0618e4018832308821b4c45b84ef0c461bfc1dd838f0b3e00742c1858704e20b040cf864d0cbe14221c7c8930d92109c1c743bb80621a0c2518565032a08b451981cd062a168c36641a58aca128c2bc86c9118223bc341863900620c8c22086d3116e13bc19989750562109c1f484bd034a20842c583dd102906962208565094615e4364863911de1b4c45b84ef11821a0c018832306660ac41f484bd0af6167427a8975084e1b2c36d808f0c6a06942c583bb0eda1f840b884f30fba26fa1ddc4410aca128c2bc86c90c7223bc36988b709de2304341803106460ccc15883e9097a25d4213857b0b3a1b2c36d808f12460eec216842b09a21184282858d08de158c2038a4b137e24f42f341a5888215943b981a502e200ec2f489bf0d4a107c210800b0ca713a44514635884e1b24220875b0f6205c42c589bf0f56107c210842b096e20aa25ec7670fb61e9441e8171007617a4279865300d612f4094442b8d9223bc34186d3116e1bfc215842d0ba2289c338861314560c52191c565079e0c8c49544ef80621a0c2b282a106261a8c4314297892a159425185790d9223bc34186cb0db6) (q (ReplayFast.packedGroup 6 0x98405d84bd0cb2254c47680008d4b245c348c28d0ff90dbe0b1836e8d17021c2d64683855e02ea340c0870b5519ae06d82770cb118de164814d062516664dd890884bf0a940ed8090802300440ee803b0b3104760f3825e800f001c08e4463800e118a0b0c00702c11256003849482cf001c0b3456d800e15b21c6c00707190f7e00383de82c7001c0b14247800e091a1d0c00707410dc60038370873f001c1cf42ef800e0bba1cec00707390c1600383048723001c1c84375800e0dd21b7c00706dd09160038244837f001c0df436d800e0db207ac00701e9046e003811a8123001c0484631941a21b2305cabf0f75180e1f686a888e7145c17a85b0826711cc099451f88e6147a1a8c47306a1028e31b80a2836b06d4051448f88e6123a255c4ab014514ce4d280a28a3718c405145198daa028a28ac60b014513ce27980a2835f06bc0514513950a028a1c6c38d01450f7e1ef80a2896724fc051447f88fe028a258ca83014512b653d80a28953272c05144879352028a242c99101450f661ec80a2837306e405141b18362028a0dbc1b701450d1e1a380a289071454051447d88fa028a240c51b014510ae28c80a287ab12b405143c188e612ca1dbc4a901450d2e24380a28693120c051433f8902028a044c4850145021e28980a280ff11cc1a5403d88e612c201cc473069100de32682be801f012c4e4400d893a14ca003c72d00fe15ac01e800f000e00e400686a907ba0f9c1f680370e321c74379857907aa1b24213843511de1cc44ba82d1051a1c2201bc489007a00dc01c83dd07ce0fa438c871d0e1a0d5c1ec83b30146124c394407f8e060224043807f001e0a1419f83ed120d0bce24980d680fb01f421742a989ae22ba14bc5790da622dc1058316852b16b42d7829503c60a9214ac011052e0a9a0fbc581052906162bf867282670edc04184af0a9a2a54215411d82c60aa40ed811d03ed028e449885f110204cc44883c1100221ac1f6801b112a16d405187510e4a0f740c2887702f60e443014133826621aa0d5c2d5109d04ce1e0880103561e4c11c813283570fb414787508267028c1e088010dfe22541f6875110be22040d587cf0ad6215441087250e4625f425286d30d961b4445b89230db617c4320877302e219ac15c87b1007604cc44486a505e6135c0358129080e10842c686810ab2077c23582a503e60cb44d683908cd71bfc1f6839b0f120c5c2678085034a0b3c2eb85851385190636586db0da622dc15d866a8c330b0c13940a3878220040d587cf0fce028c44945298afe10242c644ef89be206a170c2e10d15139e2c388f8852b0acc14a41ef80b607ba1e0c28d09cd01062b5858105b6081c25180410db224ba1d5c417151108362b588ae840f138c45741ab8502217c44081ab10d60fb43a88741143a21aa0e2c2b909c629fa0d5c895100221ac00bc3ed002d06161f683dd07d2006c43b883d07822252051c56b10aa208439182c5056216040858579014607941f686e30ea2236c34187728217160415882c504c215ac36486d30d9618e432188b703ca1b6c139829d120a0c4c4578591016a0fe4084820c8147160415882c504c215ac2bc81e50dc616442c7837f000218ec31c85f30caa0a7414d831307f212ec22281090ce900062c082b10ad615e40f286e30b1e16441bf82c504c209cc13882010caa196c321829d053604d405a83f9040e061425d86091166175c47a84ef0212042c30c867b000206ac4be84a7038a0eac0514201858a09842b5827104e61604158858f0b220dfc05d8313040214a40e2809d01ca04bc222869d0bca19842fb41e5858a09842b588b70c82192405d831304e20a6c4828201013a07140f28a588d070ac4071886b0d061d4414787928d07041c2c082610ad621544108889094615e445786c90d96138431c86430db609cc0d2880c89cf21ac1f68750888f067451c81d4871304e413942d58af21b442f886cb0db6137c26788af0b2a14d42bf844709cd082e31188b70622071c0e6813104160b521a0c6db12460654298413792461b6c4ab410588060412015c02b07120d02067c27504e204dc067466b8f120b7408682cf0bd50436267866105ba23d43df810c8cbf22a423546538476072a328c587144918de2898aa48c6b126c47044638722118c2d78633828a0a9a30ec23b045223d230dc57d09a2163230ac6650cf9183e16582b10a4b15ec2b286c90da61b2c47788b70db625d42ce83111252149430e45f982620b522fac52d0a6a13fc2c245eb8cc20c44189814d0f7d0aa60b181db055117a624e8ad28b1712742bc4277893e1a6c47682770af10cce11883328aef128c2b285790d961b6c36988b70af60aec28186610bf222ba2a1c7ff100a1e7c3eb84e3116114c627189448a3b1ffc3cf81950f01142e1628a28880b1fdc45743db845a10121e7c045100a1e7c15987d684bb0ac42c085790d921b4c12e86ca86f3160436486d30d96190c45b86db0536241418883790b1d0f2e2c08579115e1b243698643116e0a6c482831106f307fc0f4869c84af0e64560850a844b0b341128a5a829f0fb4437825707da053c1b2c2830f8d0a862b38908829f0fb43d4830b07e2219c2da886d15320f9443283ed09be0ae421a814f0b660b0c52d86f70cb223b44ae8489092624fc435414f87da) (ReplayFast.packedGroup 6 0xc9e03a83268ba701d443145d180ea17922e1c0751535170603a87be82bb01d40ae45bd80ea18222ddc075103d16e603a89fa8b6b01d447a457380ea19d22aac07513d90d8e03a83628a5701d42e8447980ea175a1ccc0750cf10e4e03a85d486bb01d42f3435b80ea19ca1acc0750ae509b603a88ba84cf15841368478845709140fd415b87da1cda03dc43507a501e60b5809080eb0d741ad835900f601e403a8a0b02b6159c115848d047b230410ac6c90af106fe1da817f0129056e422835d06b60d6403d807900ea0f741f4821510620d1c1e9835d00ea01ec03c835906b621141ee821507ce21440ad8859093a217426b85b5086a099c430415b82b621141ae835b06b201ec03c807507ba0f9c1f4821510620d1c1db83b3047a0d5c5478385070e114c22885450a9e10dc0df4349886a114a11ec3b7108a0d741ad835900f601e403a83dd07ce08f410a42e5868e0d4a11ec34707660d4a0adc35d06b60d6403d807900ea282c42283e702b60f0c42c835d00ea01ec03c835906b60f7410a843507d220c41c983ed0e8a0d2424e86bd047a23b41a3895d136e1f0a0adc15b0fea0b94430415b908a0f9c1f4883107260d7403a807b00f20d641ad8339072e218442c815b0dda17c41a48a0a8727159c1ae807500f601e41ac835b0ad208541a3856b0f8621142da89b70aa908ae246822a869321741cc839309ae127429541cf8a9a073c1a4422b88be08aa2dac35d06b60d6403d807900ea15942b485b510c10e561dc8374847b21741cc83950726135c11e40ad88ae02b422945b78766153a2dac435042915561f68744827f114c228813f02fe150e048836d09061532292c17d08a10f2e15883ca8a2b0aec2f542078af6081a1e7c3cf0a85126e09886a2801f126c00742e18ae20b8214ac2ed0529139e1578636897b15c4328448f8ae2139a239c5b708e5110622085bc88bb11042e044238882108a22dc4410b850cf6220833c812b116c04a445588aa025222cc4590129115e22b809488a7114c04a445188ba02520bdc17b012905fe0bf809482cb059404a416982d202520b5c16b012910c62188094883f107c04a417d82fa0252227c45101290ee61dc8094889b113c04a43b5876a02521d9c3b30129112e2268094886f10dc04a443988720252219c433012910d621a80948853112c04a43af875e0252210c42101290f0e2da809482e305c404a417582ea02521cbc5bb01290ce62dc809482ef05dc04a400d84720032172c01710890a661a3808884cf0e5c1cc83930af6291211ec45f0d4108ae1ca839908e907b654c886c83430ac4165823d0a4a26d20c2c569115d05e615880ba812b219c1f6874d110a06843f18267110e02540bc8407082e1dbc01d86cf072217bc360806b1096097a0bcc88502f20f0c2e1822b0f1e220c25287fd15b6099c44381a10fc607b43b7887f09ae061435d86cb0a5a257427a8aa50f95061644281791106135c43383ed0e9a02540d087e3007608ac3c7884d10321c6c49186db0b1a1564235832d065e0cc441c818501661b04035805283db08ac3c78179110612941e187fd15b6221413381a1109a1c6c0f682bb125a291c2ca809f029a1b8c36f86e1116e23b42f8831112ba0b94296418589ae248c36d89f904de186c2c685cf0309099e04a81a104ce22142bd81791106219c115878f136a1b2c36d8a15124623b43648565094a1bfc3fe81e7109a206414087cb10fe0b8426b85ff135e27e415f840b0c9a189c2e881d309f211842614267910a05e4441886704561e3c2528417135e07b626b887e8343068443f88850b0205e4441886704561e3c53c86cb0db6285449186c91182159c252884d10321c6c26b845f04de17fc24789f90b1a28d423585550816236419c829909ee174a0d0c1a107861ff20d0c86707da0684214874c82f307b413383c30ffa05e43f181a108530a143e541a18456221442688190e36042c25e417983da06843b783c30ffa038c3878887012a00ec28a830105fe0e440b088570d82013c0bc43c3851a07b2133c1ed03421dbc433828d04561e3c24c85670a42221404a81e7109a206438d87fd0af21b2c49186db08521f8c2c082b10b220eec0d28415146a21fc536846f1166064413383c3123510a62b38429012a14541c88605134d145604a803b0bde0a9c55d89b30d8203f411f86c4887b12640d182428343219c4cd888503420aec34841a1910a219c20b822b0342221c4d086df11da203c33741a190ce221420b83ed0e9a269c1a6852104561e3c426871b0b2e10f41ee86a50d921b4c3658639118222dc36d8591122a15442ac857d051a1ff42818515050a1f2c4a982cf059a095c24c81a08d4b08ac3c78a790a29090612582410121049e09380f5024508ae115828f0e990806100857886df15ec2b3848d040d0a562db8a9d06de0a5230ac57b115d0e3e1bb83370c2a0eb20d5c97d0da622dc11884a505720fb40d5422b87da219a04ac09503db266c4334095851e0a143e5856b012a203c2bc4095812a1dbc35288850f5a1b2c36d822b110a214c2ca4095850a1f2c3c786a501c61eb4442884d0e36041c14687fd045a0e3c25e86d3116e185c479884f044a0b0c16785e5054a02540e881ed032a21fa25ec80f12b90e3e3d6822d110a0a143e586a5109a206438d87e3071e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe43e3886901da1b4c45b80830ed6019405e83130622052c1108995054607ca041c86d00d216bc434849d10de1c4c40882ed05fa1fe43e385f912b901a603480f50292051421982a7072226543b58103154a1f1c15581db010621bc07d80df0ff105262138069010621bc07d8871052e1bac47681f90f160aac15381db02920a0c18441f98aca2b8c2bc40f590de020c3fc81450896029c3b582bb029601a421382ab054e03d40ed82c30626195447781f9052e21c408182fd01be1f1a14bc56512e907e62138433086221c42b78974828b21bc04187f900d207e40a2810305560a9c07a8aa503b60b0c3e383f10e9205843b580df08760f820a2c069010605143fc842703f2040c15382c3072226543b589a30576055c20986570cb61b6c34985950892132c1d1863104f709142a541f98ff221c41f8801a828b0524153408380d221bc04182a6826705ac0bf8090810701a4490887105ce1f1c2b882c3084e21c4146828b0e921e2c4de864c80d3109c437806910e204cc0a2857b05861fe4173828b051a1f1c3c587490ae2273432640698206020c1c88068828b100c4378869028a109c438833d026615ec2b282c30546167c13d86eb048223b40fa858b0a0a21b2099c14508060cf421f886f084e2ac404881f90ff221c400d80e30aca09ec12082830f8e23a416886f707b21664099886c84f721a42b2801b0e2620443c58ae70af21b2436588ef0db625d42bb876b0cf2029a0fcc3a102fe0c7a081c5a90205059e26b86210dbe16342a885590b1622a413d41038b4a01a61538403054a077c36b814503b6024403488d102ce040c35480a703f20e144d64167854e100c0a282a503be1b5c0ed809100d208ac436886f02ce1fe44348713102203fc3b582050f8e0a143a483f107ca10d4432422b8a0a08aa102c5f901d907e6053838b03f5059e1d08acd1326076c0b38091042e05fa041c5ad154a1f1c201886f01060b0c17682a30ff207e43b580df90d20814573849d091a128406f886d07be20d2102c56b0e26204415d85790da617e445b886d13461874282869c83f3029c03281f90fe221bc1c5824b08461e2c14b8200825b0f9437b83f110ca0ecc218845281ef15ec2b287f91022051c494859106fe03dc32a88ef12ea167425c84430ae503de1bf857b0aca1c4c40883130622027407b859d13e212e410285b481ef0dfc3778649088a106c2b986850976180414f829b025a03da0a3c57b0aca1fe438986d90dc61b7c47788b711da167418983110af227c404e820515c6149c2eb414381fe050c2f740bd828e040407f80bd01c60bbc3d4803b014e019414786a90f16013c0168201070a108a0a3c4050287051c0a180bd01c6006c438839100ca05b4090414782860bec17e82f910e20244032801b02420fc40ba41438fbe0ac443740bd90de0c2c15c82b10f521f7c05380bd0546050c08f81f304820a4205ec2b10fbe0ae43d4803b0556076c352809101ea051c09080bd10651a9615c87a900ca048410b81748d470fc420f44058f520bbe15c886e844715ac202895c8327162c436825515ce15e2020c37505de046c43887c70fbe0dbc020404b87660d5a007c1a30096003c31a88170326088c117826c8d4305dc18f469d8772152a319c17f0b6f0e5c04a456d84a20e5c1ba8425063d141627584e90dad1096128839702d6024428b8473086611344c6854b09d61b5a1e8c3b9012a114421a843310ca10941f283e300d21d243908834879709842b58579058a1b24369810b0c7222dc4a98179062602741e5439d915a25ca10cc21901210e1e1e1853b0b5507c625785b6824f10d42d740df84820c0431985b2814f00ec093869101be1aa41e8806b01fa14141ce81fb03e60e1c0ed81f1014e02421cec39d156215b2282c6d70dba26cc1ce81f282771fe415d82b10ed61f7c01d81270d22037c35483d1027608fc28280dc8d2300ec091812901fe20ca09cc9f90b6a0d6c09c82730ac20994545846c8b3315ec2cc89508d1312744344577857629b42bb41278202049a33cc421083e0a5a33ac88f094619343ab867310e20f7443e86890af119ce42183e910e119461d983b7068e150c172845106ae0bc45474543872e05fc0b585428c9b0fb40e0864190e22b9c337463782fe096418f462b866e19941ad461d878608841228311087218aa304c4350786260a16ac2b9062e04c426f86cb0da21b6c2f88ad10a5a0b54107810c852f038c36b840706161b74557811f03f22b9c30484cb135e21c2100c29704021f7a14bc74910de101c30e420190de1d24210841f0dae101c0e082850f8e15ac14b87a90dba2abc4348ae7023e25740fc81f30d96132c11089230db608042c6832d14cd0a5e08382b9045a07044348ae7032a0a5a30ec2b10b02204438982850f8e2a442c8810b128e0002304c6dd0e2a0a42100c6d700361d2443882850f8e25243ef803b12f21b741528aaf0d520e4408f804f005901d603a8200835701d40d541e580ea07922fcc0750c81082e03a820a800301d4000410b80ea042a16ac07505a90a5e03a82968bef01d430e45eb80ea17e21e5c07507950de603a8378821b01d4086451580ea14522bbc0750aed097603a825c877701d41dd44d580ea13522f3c075116506a603a81a88bcb01d42fb45d780ea1a722eac0750f09) (ReplayFast.packedGroup 6 0xc345863080d3001c3ef856b10221c4c00180690ff2000c31880d7000e1f7c2c080030996094407283b70dee044a072c547090e13d4245887081af0a2c57340698ad609842c082b1058a042c2bc800103ca18ec31c86e30be619542c8829b053a0c4c1bf83f90976111408485728007001c3ef886f0b0203ec3fc82b10b1e1b7c476800310da1a244ae87c7050601a43c5400381ee1e2c00387df10de160407d87f90562163c37188b70db218e400181e7027621c409c80d70ace1f1c13082c504e60c4c14780e50e9104ee3fc82b10596051a06bc24d0272035c24b8289106a085c0f84139810e12aa07bc0070fbe21bc2c080fb0ff20ac42c786df11da1b6431c87131022070410881f9000221c457387c7010e03da096c251063e18dc21240fb800603ec436828b0f16094443780070fbe16040968281063e2b2c14687c70586101c3a482610b1a1b6436f863911da254c09c864d0912121a096c13b051621bc00387df0b021dac15a858f0dbe23b45738138814b07ec0fa80a5025903ee0a280070fbe21bc2c0813d0d961b6c2c782b50ed616342038acb02ee05bc07d413d8d1204e209dc17702de085a09cc2810af215ac3e3412d827a0862001c00310dd01a62c082b10b1e1b8c45b8811034208e41cd887113c21c42001c0690ff2000c089c28d0e91000e434800310da127403487f9000e1f7c2c081130ed60ad41068a188227038c434800310da127403487f9000e1f7c14087c70ad615e436486cb0da218e446086db0be22804001886d000e1f7c2c0858d080e01a43fc82810f8e044c434849d0e262044145878b0142058c0bb85290822144c24888f709ee17da089c869000621b424e80690ff2001c3ef887102260ad43b5828d0e9226bc203828b0f1602841f88176822721c424e897a80d3000c4368869000e1f7c2c082b100d221c42b2849d115d01a600387df05621604001858f0dbe23b4434806907160e0c436849d01da1f1c0898865050a085c1a441138ad215e2034c0070fbe0ac42c0800310da163c36f88ed00d221a436b84c5093a03b43e380f78b5603dc0c2886481ef10d4038c285042d01a61b4837309d9000e00187c70a0a0fd443480070fbe1604034887105021fe41588071016f0a0c3c540718946084445780870ad21f144324069800e1f7c03482b512521b8c45b82810ff2006c16580de80d3001c3ef81e705021fe415882cb01ed000e28283f50a4221a400387df0b021c4c40880690f1615ac25180dd0ff201c44388641087a185412186c90d960ad40cf819d0c7223bc49186db0ed6000c25e858d13ca101c05b8671082205dc56540b78c86098423084c10b42236423686ad004e02dc2e6407190221c4c00387df0a4203743fc828d042e1414219856d02fe0ee42db406990d201c443880690a0a148400387df0e2620442198681091a0e1c06e87f90c6615b206ec2b1079501c601885050ad621a4038857907ca1bdc096848d10ca020e1a3898680e3001c3ef85810d961b6c2c68929080e0a2c09d4069851e085a003c08302261fe4437828d0e9201a409c80070a0a0514438857b0c9a1b2c36d858d080e04b2003c139000e1dac437808310e2044c3fc806904a20a343a482810f8e15c42bd828b0f16193436580710db60c7c2c6841301b904e608987f900d209441468749010621c414087c70ae221bc265828b0f161934038831f027203760b580dc8273044c3fc828d01f501c62bd86c911de0fc403840dd8c6e097a038c2c305d6046c2ce83b909ea09ea003c1130ff201a4437808310e209442bd803b014e101c14586410d961b6c2c684cb000e0c7c17582e901ba215c354406990de01a43b5863100e101a643681130ff20a343a4886f0c6201a2038c86f02261fe40418871014e101c1458ae7135d01a6434849d010621c42b2886f02261fe403487131022162c4d786c90da2101c20c8413081a17c4038828b0f160a043e382e305c227141d1845280e3020c438856510d221bc2c586cb12461b244778639093a26bc2068413083215ec08987f90e2620444ba859d0a0213e4295868d05161e2c0388139143101c603883e506890516145878a822721bc04188710e262044434801b0456044c33786d30d9622dc36d81450ed6037c0a482d106ca1e2a0a2c66f0d961b6c36988b701c6029c0a282170cf1044e089808310e208ac279801b10d22b9c250824d106a09a43b580a7124a1a8c36b42698576054c1f881f1099629741b2422b90d221b424e822a8227020c438811310da124c437822b8c6226bc4bd84070576050e053876a822721bc04188710e2620442bd88690036123433786d30d9622dc36d81450f1605243b5803b014e101c4d0858d0286132c35480dd00d6044c56441498aee037a0a2c24d028a1dac06f82d106c905162bd80a7080e26842c6814309962b1c01d86a881bf0aec4b0408380d216bc041886f00d21a042b382c307220bb417e87f90f8e037c3b582bb028a1e2c0a483130cb223b42bc8161891a21a20a4c1530061051615d8567093229e408186c90d96052c0ab86390db60ee44a9826908b1040e15d80f5917e15e206fc2ed0602091417e839105fe037c07a40fb87e21d2207ac7f105220a8c0b0899481bf0e4403280a706020a3c11586a30e91020e034886d0b5e0b0c1c882ed05fa)) (q (ReplayFast.packedGroup 6 0x190c2c082b100020a742c78591026a02d406b83f906fe16f20bcc581058a09842b580dd115e137412e410b8946042a022c17b0f360b1414980450626052c3d4801707ce0fa40ad83dd0f6e1e943d5843502f21ecc1e181d082f305e411c828f0ef505e60bd879b02f21ed2085c56b021615e20f7c3ed051a1cda0f6c4270c4907962be857f06b5042e36486390a16042a0ebc56b0932238a0e8c3b30129073e13289d0837f0e5c0f841b1878612120bdc17b0f51064e1ea819283430f0c345417b850a056a02cc4b70bcd012e2578059009505a60bd8169012102b609385ab015a115c1828391043e0c1a0cfc17b076a02520cec5ef07220bfc180816d10ad064e0d88298831f0ecc22841898bfe1dc20c3c3b30a89061611b8a4082df0fb4399416b852602820b1c42f0a5d030636d861b12460584270836306b6179c3148163030e06740eb820904e100ce0608335006611ba0b1c5cf064e0644131819d0311058630d89f90b1a1564235846f0662179a023c197008d0126024865282a30ecc0a3c17108a104960928870827b138c2ca412d92c615e2092c28f01970fb43ab40a588f222e2021c23b00860732020c5790da622dc16a8a5a803b0ae42ba822d0932068c53c865d0d921b4c3658639118222dc31186db11e608940e5801f031e29c4167809704ae0d7406588d4800f10cc340400380061ea44348007014a21bc02087f9024a21c400e8749029e1e2c116821707ca1bdc0968864803b21a402087f910de04f400187a9003a0ae4271819504461f2209ec007014a000c3d4886f00821fe4092887115ce053c0184125857221a42b2801b154215ec10386d909122b9c25088ef106a0fc41d983e510ca0d1c1728357039e2a3c27a82f10b36109c229404190de0294434800700061ea41468749008221c42b28125040e128441a83f10ca20b02092c0030f52001c052886f008221c4092857b051a1d2443484e30a42204415e876b05020a2c3e3878b15ce19040ca86c90d9618e447789230db628bc207858d0ac217ec09e82c307e21a8209ec57b0aca09c42ce8975033e29aa092c57b0aca21a4271822106da0954124825903261e2c57386d30d96065410386170db60af4159858d0ed61f7c18e8407073e03f40e881ef02490106146886f014a001c00187a9010e0a543ef82b300820db417b85b1042e10e2020c0870e92148443487a9042e0b0421a87c5130616c436b804107620e040bf845882731594103412d876610d404a84530296101c43784e30572291a052c139014903ee0b58437012901e61d98435037e11cc03c8094814b1e2c09680fb0f1604f4052874881f71e2c438812d10d212342b380030f5203ec2bc413d803a04e600187a910d221bc0ca810989c6136207bc8ad0b2903362578255121902f615988b0800f21a400187a910da001c3ef80f70f8e04243c580bd10e20a2c3fc81ed05a2033443740bd90da1f1c084878b093a000c3d484db017a04b614587f8817b21b43e380030f5208d44ae86d30da222dc2f8852d13be0b0c1c88311056e02f43b5410980061ea4389806980d2293411881950ad6127426d895d04ee009436986cb0d7a188c49185350a5a0734519840f08e20e9c1d28021085e0cdc33186b480d308c40ca849d09b601a433782770d921b4c36586bd0dd60b8431189230a6a07344ec8471074e0e941d480210ab20cdc31785c281ef0a0400387df10da21a424e80030f52136c3fc81ed05061e2c13b86df0d7a14b427a8aa501ee21c207dc6cb0db603de550886e814b000c0a7400790d221b40528006804b1274012857881b70acc2c0820c814b000c3d4828b0f16065443781f70c421b7a034c49d0cde009613b86d30d961af4311892309b6065411881cd08e214d404c8021069e0e3a003c86910da000c3d487f900d21d2401280db0f8e029436f8006814b09dc05b402580061ea401288710cb209dc0a7878a804b0ab4165802480d321a4147878b0cd61f22003c1f710dd000e437806905021fe407d80a500d2000c26580070fbe18c414180f7095a1a2c1228303092903ee05280690006132c00387df0ed603ec31880b7076e070457380f70a36021c1d98547073a088429140fb800620d431880a500d2001c3ef800309960a0c07b80870b560fbc219843904f60ee41d786d7060a14ca07bc81110e2183c32040a5814a01a414280e58dee1d22052c567000e1f7c158858100061c4c40880f70f1612642bc86d30d9622dc36d82c70b220dfc07d876b09ce140c05280e481f7001c3ef80690ace03dc3c5849900060ac42c085790d961b6c2c8837f0c6203ec36988b7099621a42688285080e1f7c15882c70e2620443a480a113ea288c0a585b506260c5c20482cb044205d40b288710a96145c04840fb856216042bc86cb0db6164436988b7058e1c4c40883b314d2102407d80e581ca16d207dc2c902a103de141806881cb29b443440d7858a15ac13085810caa195c32c86430db623b414d80a50b2224244ae84bb06fe123451b40698f8e000c0348630814b0ad4330406980d2058429080070fbe1c4c40880a501ba1fe2052c0a500d2001c3ef828b051a1e2c06b843d10e102961288069000e1f7c00184cb014a0a2c146878b0e9210f44388375049e0fc41e840d7842e04b2034c0070fbe01a416182db10e2) (q (ReplayFast.packedGroup 6 0x21b41f383e9107e0f7443c82850fa215ac0cd81bd0f29075e4a98765018620bc13341c9946222ac4ae41c7851a200a0dec081113210d41e9888b138e0d0c1a3857911d624aa05ec1eb017a07620cdc28f0ea6050e1f6886c8197076c00240a583e60012024c5831435011e0a18004803b12642b58579008e0a3400e86c90c72142c4644047842e007613086c90c72254c161856b034609d43de850b001e13d400e80491136011c2d884350a0e1d52024c01d0d9218e4285828d1009011e19c8804803b1b2431c81a30a16007402387f90672000a023c7bd10e100762b5826b0b021b2419282610c72254c16181a304ea1ef416b850b0da217c436586db12461b4c311800f09ea28c4024801d03ee001406581bd0e7a011c3ff401d8db628c416180a5000a066c00e8779113205dc0f1419b89ea06f40cd8802837b0ce42d8843508720e8435080c98e6603243b640a5856606f453881a501490126146856b001e098436486390a1609ac4a982c305b21604192804901c61b2c36d81a304ea066c40184f7142a07240e3856283930ef42f685fd0731071e22f87fe833713d4031807987ba1fea024c6c904c218e44a9828d0039003e0078427009206e424c856b12ba1b2446088ef03ae15642cd888e801f01e400784990ad6066a024c0790092003c24c856b086a066e11e862481cf0acc2c082610346254c31d863f0be61b6c2ec829b0b2607ac0f481c6803b0b142e5400f837221d42b584990346003c4be86c9118211ec03c8202801f012400781a3093209ac0e481ed07c6066c10a807901ce06e44ae82c31076207438f87ff0d9205e455b82d111821f941e1801d11aa001406182a503b605a412f843900aa03ba0cdc19b042b06e4445419b833607b2101c3cd11a9066e0248397033507b60dc887483c70e5c51e41c990f60f74437419b87ba000a024c3e703362304024419b8932078a073c0790932066c45040c78bbe0d6203cc4990ad60872024c49110d1003e24c856b042a003c46084911119003e13481a3093215ac007897d0d921b4c31c88c10c460ff450b81d70922235423d804908ce1c7c06480c704da08a41ac864507e600d2007c269001e068c24c856b0372207438f8a770d921b4c31c88c10c460ff40eb88a111aa11ec23380c904da0c341f887ff0ad629dc3648639093223040d181d711aa032443a855911de222c1cb807903da166a046c0e7039101e622f888b111e01e43ff400f834612642b585790d921b4c36586391182188c36d83fd142e075c24888a111aa11ec2ac846708ca1c7c06480c70b220834136820304e209e4007822f011909e61dd886884e30dfc38f85f7034a21a2136c635003e293a03cc3f307ca20ec03c887484d306e43a741ff875a0e4c33f41b9893212440cdc8c103c502261a380890966066c27a84d2836f006c39e41af89b6206a0c6c235093a19720c1c34707a502ee1d983b70a8501d613082c5056216040008313017602741bc8075053624140ff85d680eb15ac32386430c7a1b6403a4179856205e2004c5670aca1d5c0048753010e15a43a5874900a21b0a06cc9890009018e1e184350b6101461db84b2801300243a183e90e9100262b381830012018c2b287570ad21d2c0c6821703720d1c0d7827d01b216cc02883b508fa0d5a0c6c5650eae15a43a582170869060e2b385690e960a0c39a8347030612a43598281036e0d2c39e84f504721d3c134852d031a1aea134c4d70ea906360c185670ad21d2c141873509521acc140873d068e06dc1a584f50e9e06d4002818d03ba1cec36d8755056217120dac27706c1018e0da80630d6506d62b3856909521d2a031c5690e96159c1a3834b0ace15943ab85690e960d1c28c848100c616a41e9406384fe03641e9805108761e8c031833b0059060e0da81830ea506d62b4874b0ace06d41a3874309421d3a0dac5650eae159c0da874f09461cd2131c5ef0602215a12fc3b303dd02b621a80ac84bb0f74573425b8382094600b8ae68447107c111424f89461a641a3887484930ecc2924243802a002c009832a84671b6c0d4422b8e960fb443240478346127c023804909ae27e4136822909fe14b2111c3230d7d086e52d8233057229c42ea83930cc2135413c839884331b2c36d86d3116e1b2447782b90ad60b442bd8615052e252c4d0831313e213941fb85e483df05a404a41e38d9225720f0c3910b6505ee128800480bb01742f18398811b02341ac41618b1a15fc0b0415b87660edc172412787d21d9a068c4e30179019e213845880bf062c15240058f5200140f7879e808b162c26b849d0d9622bc49186db0ab216541e2846a800b049c022879d06161ea41f483ed02b60f741f387a500361eac0b887b7086a034410d800506020e4402a83b5033e0a3c22a83c304b6107c21080b11056017c08f81e10ccd0016022879d0f520fb400d87b707ba1eac1f384350436056c0938171157616cc15284c703c620ac002842100cd049e10c86fd02f61e6c3d787b50f421d6c10287b3008a1e743d483e902b60f9c00b87a50f6e0f0c21a812684331eac1ee87a8824f049c0cf8390842312fc49a4209859a24ea09ac4f5143d035e4608639113a069c166864a816b25640d9404582f61e6c3d086fd008a1ed4000c56b058a098432a863904e6196447686570db6) (ReplayFast.packedGroup 6 0x22340448053103a1c7c337821902a31ffc0a8828d0e9d05461f68868825304a40314147872e194209ec431012904c60c584c8811312942518499094e04c40e0883b11161ffc09e839715ce19444c2405f81120a64161805e827b07041f38ae6820f041c031413184b6014a096c28d07da1d0a093c49d055104961f682c082331ffc00b8868821b123424c87908027065447d400b802a002c009826313d20cac0254107820e088a068c22d0406200a052c241014902b636d866114e2248c27180850a62163c20c81990ab218ac23540a387d21e1a04ec49d0942123413a8787076602743cb825100a60f0c051851b021a1dfc11080d10dc622dc1e1879705720c5c52d814b058626c4278838b08a1027624e8275091a1df404e82c305a20684029409d8f2e1df4056809d01f30fb43c540ad8572138c2b586550cae196431c86db11da163c2bc855d01f209ca04ec797057215ac37c82250626296c0a5809d044208d41ed80ad0db21b7c31c88ef11da15e424484a1091a1e1c1d9810d00a615ec2ce8297093613d421383930a92115435b838b0a1212dc278410d876606c2056ca5b07b60ae418982250e6a0c2c37c8783010a24bc10d840700a605341e180ad00c61e340a883e30f0d03e606184a10f0e12341ec825d0f19001e003805281bb0d8c31440c982e2018a060c4dd150102ee32c86df0f120b7408682cf0a29014e33980530176201a05fc17700c502ee4b6828d0ead014e0928799111e128c416872f061621c41f68757050a1f5405d80c90d961b4449186db0be202fc44c82390182018c44d85bf09ae05e429a87ed007603742038a6502c20cb4059867700d6014a06ec3a307da1d5c1f381468183223c05d80bf113221c406483ed0eae0a143ea882d0e5e17e444d40bf90e2032436586db124622d436488c10c7204941f68757050a258c3ea8799069a128c416872f0a42226c06e87ed12be03e403182bb082e236c33085950066156c06084e107ba02fc0f2887d0792191419680351256056a07cc3ed0eae05c410e8421083e2aac0ed81e28193049413e40bb911e04943cc887107da1d5c14284a3025a1b2c148889a8173117c32f407d89b6065436986cb0c46248c1998a33081e27e403e81ac80c7018c3b54085857204f2040c37d066e18ac3328687083a0ae4538406380c614840428081052a1d82042c77107ce1de414a876100c60fb4399828f0eb208e425280850ebe0a143ae856b03960f5c36885f10d9218e43bb84d70a5a13d405d8265077e0824108842f0d6e02e42b583d70da622dc36486390dea078414f8093062a09cc09783928177018c3bb8239094a1b442f884d70a5a13d429a86cb124609bc4fc86db0ec61bd40b085cf082a19f41f483ad0172024c0f040b98eee0ab408c4085852a1d841eb86cb0db61ddc031858105620622033c4df057208d40d28085099e296c18b83e70a560d8c09886130d6a057c039842f1551018e1f68733053a1dc4031877507ce049c20380b900ce05f40b740678eee0f5c1cb831905861b244778281051a1d74050856b1326046c3bc83b900ce25d205cc777081610541cb84a307ae1b2c49186d30c461b240e587630dea02ec110817b06da0d045178195081e138c09582b30ac2157c0e6852b07d211c414080210c0e1d9c1e3828d0eba0c9c07c8651019202e205dc397039602ea093c77500c60f9c1cb84a307ae1b2c3bb81cb054605ec09380bb863e0a3405d81e6824f072c3ba806307ce1ddc1eb86cb09460a8c49186db02f60afc26582d50ef2159416683970d9223bc161859d09ea151c1db812685ab05ec1cb808703420e542a542cd8eee072c2bd85810ef21d7c17681a0857f1ddc0e5858d14ca15ec1978779071a1d9a151c6db124628bc2718a6283cf1ccc1f5876680c71dd43b087710eee0f5c36581cb002e1de4251829100c611a41f3824d010e0f0c34084630866036434a40638eee0f5c36587750ee2128c14881cb002e1de404386d3116e0f9c1e181e707ba1db43e2860900c60e0434a40638786018c21a82c3129a115a0e5c2a30eed007e0d18499003e072c4a98a4b0c221d941f683150b4604bc1f3815e85470f9c08c82950ec20fb439982850eba0ab4151829c855b0f5c36488ef084e10d451f87788547003c27a849907ae1b2446086390ace075c14fc2c305a216cc3bc429d851e1d6214dc2bf0c9e0e62124c39704910a56146816e8527087c0b4429185720d0213fc19509c60af409b427d8cea1e6213dc2b9109d09e63a183ed106909d60cd879484c7005413141e3847e07cc08f80fd03ea078a138c8d310d1098e009800b04c509b611c842c84c7180c359400584c60012134ca3d0009029e053800484cf09ec002419d833a0012129c6910009079e30e8004829f079c0a7401180220012120c2410009093627980048497079c1e7424583ce147211fcaaf000908f611f8004845f1814002403b80760012114c50f00090876286800482e705cc002421583ce2752101c1e713f907ee36e800483ef0e8400241f5848a00120f9c9b300090196032800480c3018400241ed84a600120efc1df000901ae035800483bb0774002406d80da00120f5c1f5000907a60fd800483c7229400241db89d200120ecc4eb0009071e1258004837b0934002414382861d4c0e381430ea6)))) (q (q (ReplayFast.packedGroup 6 0x101c0a08125012e0b0c10a8875026e195c0e588f30ff502361cb844b033204ca00ac1bd0342072c08682c3072e000c0de81a1051a0c6418d8181015a06b405a80af051a0a041cb80030766072c00a808d027a27da00ac181037a0e5c14682810006072c185838b01ce076c0d7898f002a01940b940e7880e182c07383ed0e7506061468281037a06841d981cb072e132c203818b03ba04f44d7808d89961d5444682290fa606544f581a30d2e1a7c31c8623011a06020eec9af0f2d072e0e581d7872e000c14681be83ab090c1a541cb828e062a0dfc6f70d8506f629c8003037e0a34140830b09ea06f41f687d9001e1ce20dec53b0a7a131429c85370716150c0de41bf89ea072c142828f037e20140d88017010d06fe29c800303960a3c14284c509ea0e2c0df81d502ae275c00789e883ab072c29c8003037e14ec1c584cb131e0ffc20081d503ae029c0f741d792f6005c24c8900837f14ec29e84c50a7214dc1c58483037d075629d8539056a0aec3eb82a7052602520e5c4c50a720e2c13183ff02ae000c0ce8a05015214ec29e84c50a7214dc1c584cb080e0aec2ca86e3116e06f40a587a70275071605381bf82d206f61f4809507fe24342e341b589ea0fb400b87350372021a0d8c797001e1f4a0d7c3ff028106b605b80b5012106ae00b81a587d21fca0d0c4af07660e5c47f419d802e02a20ccc0a7022d064e0a080971371062e1cb8003051a26e20c4c353151e0d5a0c3c347012e0f4a0bbc3b7030d05d6042812482e307740088101055505be07f86aa82db03fc11f405780ae0ed40b2c0650161058612383668243076c13340638242018a091c12300c505760b2806282b705d403141598842018a0abc41f00c50196032806280d701ac031415382da018a036c06d00c504060808062823f047c03140fd81fa018a07fc0ff00c5053e2cb84408293165c21f40538b66014a0a0c5ab00a504ee2d78052824b16b402941178b62014a08ac43900a5036e19c8052818310ac02940bd85fe014a05dc30100a502de17b8052816b0bd402940ad85da014a055c5a700a5029e28b8052814b14440294087810e014a04ec5a900a5021617e8052810315d40eb407d894a02d203dc0bd03a901c625280da80df0c84315405d89460272028c49f035d011e2bd859c808309540df403b833602aa00bc017000900c600287f880531e5c37c878302f21dfa013c235117a03b2011c33103fd006e52881a50182133c2e0815c803310cc029400590d200144088019091a008c1f7889f004e1b2a00cc0190286006c029808700060f0c1f0805112e1009e43786db12460ae427181c5128a021453780ad004e0202011c0190286006c02983c3000500660028869093a00643c5886f046a006c02988110e26053c02087490ad600a200cc00510d2136c24e801b0e2601a40da819509b201f44be85510aa60504437400590221c4c18580050e9200643c58ae7004600c4031886f0006116c0b88201008e02ea018c023028621a4002874910221c4c43782050f91008e00c878b15ce21a400d80530076018c00183c310de017445b8023006201c202ec6d30dc601bc2bc402388260aec0ab8811116e183428189a305860a9c0788115022e008c02e86df11da2574038c0710f8d01763308a6d156a017201dc01915ce00143a4801b00a600ec40887130fbe21bc023c1790f9100ee00183c3033a00ec02386a907220c04027806b045e08f455c40318036014c3ef800302b20f0a014c2890f8d0066018800590de21a400d80530616000c01481430c62116c00287df0b020ac417986f7024a0d1c03d400580060c2c22d8143000a0a940528abb003207ea052c143093a20443898063057608140a987c705061e2c11c88e70cba195c36d85c48033108405340058036014c408871305860e4417e82ff0602024c3e3856b040a03b403186c90d96029c01d817500ca18e436d8407083e1084002858d03f61aa42ae80a5003216ec3c540478076029c2f78999054e1aa421180fd047900a6001801b00a60fc41e1401b808e0c2c4378597003621a400185bf08ba159415c8aa1040e0dbc36c848915ce1284477883507660494172834703260d5c01486a909520f4c3e38427147d011e185886f0b2e000c2df852108ba011c05b40df86ee0dec23840b78fbe0b2c2c3856506160ac409d8591080e006c0718869016e128c050814b01e902de18580030b2e16fc29087df10221c4c3c5807506c9011e0a180030786014c2b2886f0af602dc26585390a7e21a400d80470dbe23b42bc86f7024a123425940478b1e163415d8407008d02de0a180030786014c00d814300060f0c0298565016e15e40fc86f7024a12243c583b3037a15240f481eb03be147c015815a816f050c071814900c621bc00183c300a61b4c45b80df05a21f1c0a1886f00060f0c029857b0d961b6c434801b01c6052403182bb016e16420a4c0a7083e10840f18262816f014c36586db0da622dc4088713080e029c0318149016d057e1e180528177094c3ef4097886a014a044c91f111a0ae4044822d0ad61c7c40e815f0cb21b7c35e884f0622089453882c3059e025c25284ef017606ac2c240978b2e070438f888b0342003c0d1810d14f2095c369809715d5057e044856b11da15e453c8489138e11fc481824e8113) (ReplayFast.packedGroup 6 0xa1406480bd02e2032c0b6823f00aa0dc408f80ef005a0384196809707a60d1c05c82a080b3032403e8191032e0d3426b8239094603b42b589490d921b4c36586d10c72188c49186db0be200bc35c852d0a6a13d41d18063018e101c20584150252048c22a806d0032041438280b300b1031e11c84d70a6a14b435c8a650c361634198855d0afe082423c867b0d5e0eb421780990309018e14280c9017a032c02a809101de0194061812900c6101c405858d012e157430c805280fb135c11c84a302ce188420386df0d7a04a44b5853500ca0e8c22a8115012e024405e83dd0fc1007e00084d70472128c07184b5050a0fa438588090f8203b44a486c90da61b443ed8639116e188c2f880bd019605c429681bb012213d4049833f0346035c00f807d059e031a055c0bd0196024202dc78102a6091401880c900b6057c1f487f30766025404b807880b7000427180c9100603440b38621080e1b7c35e862d049601441d1812908a2115402d80ab13c5054e3c080c90062054c401815f034a0ecc1428451012a1eec00a8115001e099a0a9c0c90062000425184d707d20a143dd895d0d961b6c0a9820d0b2a160420387d702c304a405e80cb02e5054e25184d7050a1eec4ae86cb124627e413786c90ad61fbc3838151081610542c4815308be06e40e784f70bcd054e3f9818700f1054636d892314ca163430d83310afe160414d4149916e082c18b413f843e02ee05d8090824b020c229411987660edc0bb8083027d03f608a825e81f702140f9400180020542046c08d08a1022622c80830a95018604b811680bf0c7c226854a801f13d40078086809f045409d401b876e017a000c271051e0c2c3c88001050a0222002c0a50241000613882850036222c185811904e2001444680010fca02f407d82bb02e2032c0fa809100ca054c03181290e4203fc347804f005a018419440fb84e224441858119111a001400d80010fca02f43e6888b024a1b4c45b80fb05860a940ef83e702be03f400784f5022e045400c8160824b29e41f380fc81f70c2c08c888d000a006c00087e5017a1f3444583ed0e3e0c441898221044e247c07d895d0d921b2c31c86db01fa1d944a9812f0aba236c2e940fd82be021c1268007024a1d1c05d814881f7057c0e084890d3204341d980870a9900063e6888b103a1c7c158807501f60b1400083e7003a122434c831102be0ecc04388c2803709c438f801b0fca03f407d84a5122103f61428270803709c4393888d103a1c7c07e85f902e2006a07ec30b023200141f482a107ce0f740be883a80370c2c13881190ad602f42908005051e1e4411c897d0da622dc065809100ca006c0a9818102520c5400782c309ea014c092845b0851006e1858119017a032c048856b111a09c4147879112fa1b2c36d86d30c4622dc3648639047214844e3800507da207438f814b0302068c00f80d703660c3c00d85ea819702ec07e40bd817a032a0c0c0650252018c08080ff0d1e013c016838507ba108c194817d830e21d2067c0cf006903f607e82a682e7019404841618e8e052606c8090819f19a43368a4b0bfa033a069c11501a504f61f38030823b005408e413186be1faa07dc88d103a05e43e640c1818204c41a5406180c20e2c0f440cb81960a92020c015008205ca046c015012a152c1ff81490139004e07d808d0f2e2104009886e81f721bc072c0e506d60dcc4c783b3011a005409e816100fe05f402080fa82fb201450280170192057c04b8094827b12bc1d9813d100a03ee1cb817d0a960db407d89f6827b005c09e417d89ea02940d8801705022012072c01501ca04f20b0c2f1031104f60af83b307da0f743aa887b012e097c053854b0426045a072c3b3011a005400b8805072e01041f683dd0eaa21ec0be813d050e03ec35f81b106da13d41c0408d90de02340438017100a0fa4420814713ed023600a808d002e20141cb817702e50236437801502be05dc27e4015802a020c04680cd802e2012046c083011a02be1468754811b280c041c0150996101c2bd858d0dbe23b43378083071602341cb80af0766033408681ca815f0e2c00a80830996101c2bd858d0dbe23b433781d7011b00c41f483dd015e005c08c88dd0ff612342584083802a132c2038017011a0e5c01888050af616341f483dd0dbe1fcc3fd88ed010619bc2468118811b02340b08002811b023400a801707fe21bc40280e502fa07420b0c08d01ca0ffc1d9809502fa097c04580150996101c2bd858d07ba1b7c476866f002e1fec04181bd093205843c040e5802a0fa40eb80af802e1fca046c015011a03940eb819c811b000c00a84cb080e06741f68755037a072c0d0810d135d00560de815f01ce057c0d781810766057c1c584cb080e062c43d86a710ea076c00a87fb0572165436f869b011a05843c6805d13d602ba046c15f0116045412f822a802b06040af8015011a077608b811506d9062e0c083b302be062c2a6819904b20db40d68115022d071615c80f68317062c0cc40898f9a02243ff419987ba00c20c5c541011b06040af8015011a0c7a0c0c181071620d40af83dd037e20dc0738537098a14f429d81c48303057c37b83e307d21d24432803102fa025c04a853b077206b408b4173908204de1f4886e81cf025c0a040af871613c4262815f0996)) (q (ReplayFast.packedGroup 6 0x1d5415c84e30e7200b40cd815f076600e404a84530442052c2038a46805b15ac15c8044805700f4017400b807a00240008005006a0a0c01883ed0eaa1bc439f809703821ce42b5802d033601d40af873b0056039c09d809309ea021c161848d08be15e436486cb11821b6c23b81a700160aec07a814d0351002e0e0815b001606fa016c3ed0e721bc439f8755093a08140bc81bf005a1cea01ec28f000900e61d9812503e100d6147802f833208aa016c0ab02b6071c02b402b812e039c09f813a80470694018400d87d200c2004c0050062070448080a8800f07044804005800e1e5c000800909c6001c3c08005006203e420b873500ba07142b5806c8013001c00f80070f2e001c3c080050062000437c87830012057c13a820500d9002603684170576000437c87830ad608141f482750f0e0ecc016803d03ea043407b84cb006a152c04b8019014a029c03f89e902d21b941c2818e800f00c400689b9000e00c41f6800d0002001401187530eaa128c1f482790766057c04b8095029600ac55e8009005e040a015c001094615ac0da81030586045a011c3ed00461d52006c031000e0014006815f000200ac04b8143004608e424f8039050a00fc3e986c90da618e446088b70d061fac02682a500a60d440c1404d812e0b0c04081828073000401184fc8057050c01189f6801b00c40038005005600340a189f701ce025c27a80a7010e06c44db825f0071003600089f7001a025c11c802f06221964476803e805f0b0c09d400d856e0abc04b87eb017a04ec0b48085001a1f4c35e88ed01d900ae0008031000e001415d84170946008c0a1802f076600b401e856708be29e407b86c90996138c46081f504ce13d4053816908ea0154048834306aa00ac390403d8766021c1db81770a9a132c0418221148e052c0c7402f87d20f7441b809700b2003c0a040238576105c25183e90472135c13680f70b2a24b40aa814d0aa2154c37186df0e2222dc311869b073600bc235820f004500d61d9802d04be029c1334007800e201200ec5dd0d5e0134039809b02c5001e0038001000a00c420b801d02be200c0b384d707d209143f983dd006a0e8c1da802709ae105c25187ef0e0e25740e486cb0da21f5c49186db0be202f4532858d0c3614d404883310afe04ac2fb4035804e1fec3f9841709461fbc4ae81c90d921b2c3eb88c112461b6c05e8a650b1a0cb419881e50c8a00d4495834701a61b9200ec031003a01e2016c08b01f9007600e8027850a1eea00ec0970062007400780e6803b001420b80010946200c0b383e9039209143f987d7033e02f405d813a800b001400e801f81f21cd200ec0050002009c00e801f00521d5200fc22d0946065400f82910cae187c13d80e9039900a61f68030804f0014000801d0062128c1f6873f0de228140138029029605740ad809103fa02f439d810b05622af4004857901ea197436582c9046e08ca014c1610141009e1f680270ea6057c0ab815904c602940c9402787da281426b80270d961b6c4b5873b015601940ad812907da281426b80270d961b6c4b5873b0da217c449186d30c461b2431c84a3080e055c0ac8263037e0d342c6855101f6031c55e4027894615e40768009157900760028007815200c2002c0070f2e001c06480050062057c27e83b301ca1142002c005000e032440288970062000426d819501c613f41a68027005100160038797000e0324018801d02be13f41d98451012a041c08a8004803b001c40281430002032427e803f0d9218e414287d30ad600b4094806501561fac0988261003a09cc06183d913ed00b600084fd007e0a143e986d10be21b2446086390192041c0ac802d09960f7443d800d089e016c01e892b0686062202dc3470181003604b809501ce0e8c27a800c805b041c14287d30ad61cac11c84a301c614d401687eb0262098416b88cf04e604bc2c2403f81da0b4a014c239094611c42368331066a154c4be86d30da2188c2f881cd0a6a02642f040278472128c071869f1246188c36581cd01da0f7401f87d301aa03ba003c0310002038c02d800700ba007c15c84e30192009c0af83e90f0e0ecc2288095080e025c07b85690f19009e00080e300b6001c02e801f0df21e0c15c84e307b6050c142877d01da15ac01386d30d961b440c682cf116e1b6c2f885f500cd007e15c8195045a052434f86e30a61001e018805b01920004003801f0016050c37d80288017057c1d9809508a2045400c8159002a002c05282668053032424e82850efa03b42b580290d921b2c36880bd015618e436d85f10196015403283b500c604d4058406d850a1df200fc0a3000f016c064801f02be001c1d98451012a005408a81f504ce029c02a81650121001e0008285000e132c036807d07d21c2c404810b0fb5001e003807d87d21f02003c0010946003c4ae86cb0db625ac00383e90fb5001e0af800701560f041dc81ed0a9901b60af800701560f041dc81ed0a9d016614287c0800f021c0af80bd02e205d412680ab0376001c06c81d4803f0004251805b0192050c11c84d7003e0a1402c806d0252019405587b914a60ac44b388af0746265c04b845480db0a1438084d70472128c071840702ae05644eb802d0f72294c4b582b112ce1b6437188af148e190c45b8557013e0b1c48285d0805b) (q (ReplayFast.packedGroup 6 0x128c0058009006202fc0028007000621bc33786c911de003431889af080e05c400840038002003c251800b001200c405f800510de02842038003135e0e5c31840118252048c03580ff0d51003e004878b051600c2004c005002a15ec00580190192003c00080290946159400b800713161b2436586390c8623bc49186db011e004c4d789f9080e102c09180f100121f5c00d83c508e1002600481010021006e002857b0fde0a143dd82d7097a03cc26080dd00f5004e00780150002135c0a180050aca00a44c586cb12461b2447786390af6006407180170e0e1fbc25181c1003a0fa41ee87f30ff6009c00d845f08de004a00dc01b0009007600c800f000a005c000801509a2135c2bd85650052262c36586db011e1b2447786430c721fbc3eb802705ae10f400284bd091e0fec00380050f7a12f422380f280330014007819c802b0074007c00f003e000401484a3000a006433786c911de050c006c005001602fc2b2800702f60e5c18f800d05860ee4023897509ea109c044400f851a007c00c8005000200a4251866f0d9223bc00580bf000e15940508143002a05ec1cb800f0586011c27a854b076606fa00fc019000a15ec0008029094619bc36586db011e1b442f8892311da002c05f8565002e135c09389af0d7227e4203840b003e0a340b5401f800e00dc00380050002189c295846109f2130c27d81d280330a34503400b80320a3400f8019000621bc1cb886d000a15ec2b28001024e18c401184a313161b2c49189f9135e043c2068419022220443898749143200142b2800113161b4c2ed83f30da217c436488ef0c72128c0058197004203141fe81c301d5008e00f81450031007e00c8001000e001401180290946009420b801f028605ec1cb82810cde26bc36484cb11820fb439c81bf0766152c2a784f509220eda00fc025000200a4251801e8053001400b83ed0fb100965038023851a00660148005002e240400084a30062001400b8019003e2012010c0050002179c2e4804913ce08ec2dc401f800a0eac00040198002128c0e0802901c6001400b87070fde00c42b28143100a19bc2bd84170d921b2c31c88ef116a248c36d803314621f5c1f483dd0fe61fec14287bb0036004e46086390031003608d82688017000425180050cde1b2c49186d30c461b2417088ef0c72135c2b285e9099a11b423c806f0ac2010c1ae85b90712004a004c129024601ac0b74007800e002c29080050aca0004011800d004a1d241f48005001614840118009001a001c378802105bd00361468009800a002c29080090056008c00380350e0e00c4006802107da1eec14281b6800f00b4003828b003d00b61468007800e00a60028029036d001e0168005002e001a016c02b0016148400480350f0100ae09b800b000a1594000802b005a00bc3aa802587da0092017c01d005a00ac3958021050e1f4a016c79705160072015c00b000a1484011c14f00550086005823100020654290800909b601a401783ed04ee1b4c36586bd0c46248c02881cd08e2037c04c80210bc1004e2b885b912e9002e0a1802d00460e5c0058012804700c41f68013805a008c1cb803b00261d0c1f48002802700b40118397000600b40118013028e00ec4dc4013800200e401d8735032a0424009403b851a008a01cc28b00470004009802d000a06dc01c803d006a008c01d8030807b128c02e8780807700b41d980390076001400b87ef0f0200042518013000a15942bd84e3005a19bc4d786c90d96101c20b840b082a23bc49180c9081e01dc22a4039807200ec002802d009600c400b834700f100ee009800109c612341478035048a136201cc03103560012009c14310de0fb44378005005a005c4028755000200ec00980388077010401cc24909f900d60028001057204e2017c4a312b900b61f883e7022604f200dc26b003500760668005800a007410b402b87ce000a00ec28d027a001200cc45f034624ac0e780ce8013000424e803a800b00141458009000a036c005c3ed00050026004800500160b7a007c0bf063d0026004800b0ea900260028009051a1cd2004c0010012001406d8019003a002c3a48195082e059c3a9800f00c226e200ec01900020024271800501b602b405b81ad02fe007439d80710ea6003c1b683b90a960474228401d8002001425182c3035a0af40ca84e301b6000c20b83e904fe059c4b4812d0c76067c4a9809d0232050a00cc0010012001400c800b0e7e02fc0ca84e30ad6036c3a483e9063e08844a1801d0ea6003c0ee401d832a128c271897d02ce188436986cb08161af431189230aaa0734207826f0039006600280bf0002138c06d80ad016e06b4005873b00e21d4c00783b906da00b4044400b851a0012004c005015e0014000800b00120a3439d82b50b021cd42b580db024e1d4c007817b005604cc05a811700be00640ed81d90f4500ae0bd80db063e02dc01581ac805b025c046400b800a0c2c00087d90012036c00180bf0ad60c2c016831f051a05ec39f873b02861604005402d8012036c00180bf0ad60c2c05b81ad03ee0a3439f873b0b02002c0a1800f00570ee406c8121011200643d1400b894625f426b812701421b2c20381508013036c05680bd02660c7c02781f6800b002401880050002002c01e83e904f200ac04b828307da) (ReplayFast.packedGroup 1 0x600c400283f100010016089800387ce00060008009051a00c2000c001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287719 : (runProg 6 (evenMask 217) (s2287719,get4 s2287719 0) p2287719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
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
  intro h44 h60 h64 h90 h92 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u94 := (R u122 (R u92 (R u90 Z1327 90) 92) 122)
  have u82 := (R u122 (R u92 (R u90 Z1329 90) 92) 122)
  have u74 := (R u122 (R u92 (R u90 Z1330 90) 92) 122)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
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
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2287719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4074,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u7 Z1135 7),(R u101 Z2311 101),Z3441⟩,⟨⟨(R u71 Z320 71),Z4148,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 (R u90 Z1421 90) 92),(R (R Z2642 u113 113) u123 123),Z3708⟩,⟨Z635,Z1595,Z2815,Z3905⟩,⟨Z811,(R u101 Z1933 101),(R u57 Z3112 57),Z3984⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4093,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,Z2370,Z3512⟩,⟨(R u7 Z344 7),Z1473,(R u60 Z2661 60),Z3784⟩,⟨(R (R Z699 u74 74) u94 94),(R u37 (R u1 Z1666 1) 37),Z2859,(R Z3928 u114 114)⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),(R Z3235 u64 64),Z4003⟩⟩,⟨⟨⟨Z152,(R Z4112 u126 126),Z152,Z152⟩,Z1209,Z2435,Z3579⟩,⟨Z458,(R Z1525 u26 26),(R u37 Z2716 37),Z3830⟩,⟨(R u71 Z742 71),(R (R Z1763 u106 106) u114 114),Z2898,Z3947⟩,⟨Z970,(R u44 Z2118 44),(R (R Z3313 u124 124) u126 126),Z4038⟩⟩,⟨⟨⟨Z285,Z4130,Z285,Z285⟩,(R u57 Z1248 57),(R u57 Z2493 57),Z3632⟩,⟨Z545,Z1571,Z2770,Z3877⟩,⟨Z785,(R u37 Z1885 37),(R u57 Z2927 57),Z3965⟩,⟨Z1067,(R u60 (R u44 Z2229 44) 60),Z3359,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4079,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1143 7),Z2332,Z3449⟩,⟨⟨(R u71 Z328 71),(R Z4153 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 Z1428 92),Z2647,Z3746⟩,⟨Z656,Z1604,Z2829,Z3910⟩,⟨Z833,(R u101 Z1938 101),Z3168,Z3989⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4099 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1189,Z2392,Z3524⟩,⟨(R u71 Z366 71),(R (R Z1497 u94 94) u125 125),Z2679,Z3803⟩,⟨(R (R Z704 u74 74) u94 94),(R u101 (R u65 Z1692 65) 101),Z2872,Z3932⟩,⟨Z938,Z2031,Z3257,(R Z4008 u106 106)⟩⟩,⟨⟨⟨Z158,Z4116,Z158,Z158⟩,Z1217,(R Z2459 u64 64),Z3596⟩,⟨Z503,Z1556,(R (R Z2748 u113 113) u125 125),Z3858⟩,⟨(R u71 Z751 71),Z1814,Z2908,(R Z3951 u106 106)⟩,⟨(R Z994 u28 28),(R Z2142 u58 58),Z3319,Z4042⟩⟩,⟨⟨⟨Z289,(R (R Z4134 u106 106) u114 114),Z289,Z289⟩,(R u57 Z1254 57),Z2542,Z3644⟩,⟨(R u44 Z564 44),Z1581,Z2783,Z3882⟩,⟨Z791,(R u101 Z1891 101),(R u60 (R u57 Z3002 57) 60),Z3970⟩,⟨Z1080,(R u60 (R u44 Z2237 44) 60),Z3385,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4085 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1161 71),Z2343,Z3470⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4158,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R u92 Z1445 92) u124 124),Z2651,Z3757⟩,⟨Z671,(R (R Z1628 u28 28) u64 64),Z2834,Z3920⟩,⟨Z868,Z1958,(R (R Z3181 u58 58) u64 64),(R Z3993 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4103,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1195,Z2409,Z3545⟩,⟨Z386,Z1504,(R (R Z2695 u114 114) u124 124),Z3822⟩,⟨(R u7 Z713 7),Z1729,(R Z2883 u64 64),Z3938⟩,⟨Z947,Z2053,(R Z3262 u123 123),Z4012⟩⟩,⟨⟨⟨Z180,(R Z4120 u114 114),Z180,Z180⟩,Z1223,Z2475,Z3610⟩,⟨Z523,Z1560,Z2758,Z3862⟩,⟨Z768,Z1850,(R u57 Z2919 57),Z3955⟩,⟨Z1023,Z2214,Z3324,Z4046⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4139 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1363 u28 28),(R Z2567 u58 58),Z3663⟩,⟨Z599,Z1585,(R (R Z2804 u114 114) u126 126),Z3895⟩,⟨Z797,(R u101 Z1899 101),(R u57 Z3012 57),(R Z3974 u114 114)⟩,⟨Z1112,(R u60 (R u44 Z2242 44) 60),Z3397,Z4066⟩⟩⟩,⟨⟨⟨⟨Z35,Z4089,Z35,Z35⟩,(R u71 Z1169 71),Z2349,Z3500⟩,⟨⟨(R u7 Z340 7),Z4164,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1452,(R u60 Z2656 60),Z3776⟩,⟨Z677,(R u92 Z1637 92),Z2843,Z3924⟩,⟨Z883,(R u37 (R u7 Z1974 7) 37),Z3225,Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4107,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1200,Z2418,Z3572⟩,⟨Z410,Z1515,(R u37 Z2703 37),Z3826⟩,⟨(R u7 Z723 7),Z1735,Z2887,Z3943⟩,⟨Z961,Z2057,Z3300,Z4034⟩⟩,⟨⟨⟨Z187,Z4124,Z187,Z187⟩,Z1228,Z2485,Z3616⟩,⟨Z538,Z1565,Z2765,Z3873⟩,⟨Z775,(R u37 Z1873 37),(R u57 Z2923 57),Z3960⟩,⟨(R Z1049 u5 5),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3335,Z4052⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4143,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u92 Z1372 92),Z2618,Z3670⟩,⟨(R Z623 u5 5),Z1590,Z2808,Z3899⟩,⟨Z801,(R u37 Z1907 37),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z3979⟩,⟨(R (R Z1127 u82 82) u94 94),(R u37 Z2285 37),Z3425,(R Z4070 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4075,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1137 7),(R u101 Z2317 101),Z3443⟩,⟨⟨(R u71 Z321 71),Z4149,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 (R u90 Z1422 90) 92),(R Z2643 u113 113),Z3710⟩,⟨(R Z647 u69 69),Z1597,Z2817,Z3906⟩,⟨(R u1 Z814 1),(R u101 Z1934 101),(R u57 Z3116 57),Z3985⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4094,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1183,(R (R Z2376 u106 106) u126 126),Z3515⟩,⟨Z360,Z1487,(R u60 Z2662 60),Z3787⟩,⟨(R (R Z701 u74 74) u94 94),(R u37 (R u1 Z1672 1) 37),Z2860,Z3929⟩,⟨Z926,Z2011,(R Z3236 u64 64),Z4004⟩⟩,⟨⟨⟨Z153,Z4113,Z153,Z153⟩,Z1210,(R u44 Z2436 44),Z3589⟩,⟨Z493,Z1553,Z2722,Z3833⟩,⟨(R u71 Z745 71),Z1765,Z2903,Z3948⟩,⟨Z973,Z2122,(R (R Z3316 u124 124) u126 126),Z4039⟩⟩,⟨⟨⟨Z286,Z4131,Z286,Z286⟩,(R u57 Z1250 57),(R u57 Z2497 57),Z3633⟩,⟨Z546,Z1572,Z2771,Z3879⟩,⟨Z787,(R u37 (R Z1888 u5 5) 37),(R (R u57 Z2929 57) u58 58),Z3966⟩,⟨(R Z1072 u69 69),(R u60 (R u44 Z2231 44) 60),Z3380,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4080,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1146 7),Z2335,Z3452⟩,⟨⟨(R u71 Z330 71),(R Z4154 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 (R u90 Z1431 90) 92),Z2648,Z3752⟩,⟨Z661,Z1606,Z2830,Z3915⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),Z3178,(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4100 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1191,Z2394,Z3525⟩,⟨(R u71 Z368 71),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2680,Z3805⟩,⟨Z705,(R u101 (R u65 Z1698 65) 101),(R Z2880 u64 64),(R Z3935 u126 126)⟩,⟨Z940,Z2032,(R (R Z3258 u123 123) u125 125),Z4009⟩⟩,⟨⟨⟨Z161,Z4117,Z161,Z161⟩,Z1220,Z2464,Z3601⟩,⟨Z509,Z1557,Z2753,Z3859⟩,⟨Z758,Z1817,Z2909,Z3952⟩,⟨(R Z995 u28 28),Z2170,Z3320,Z4043⟩⟩,⟨⟨⟨Z290,(R Z4135 u106 106),Z290,Z290⟩,Z1341,(R Z2562 u58 58),Z3645⟩,⟨(R Z567 u28 28),Z1582,Z2795,Z3883⟩,⟨Z794,(R u101 Z1892 101),(R u60 (R u57 Z3003 57) 60),(R Z3971 u106 106)⟩,⟨Z1083,(R u44 Z2238 44),Z3386,(R Z4063 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4086 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1163 71),Z2345,Z3472⟩,⟨⟨Z334,(R Z4160 u126 126),Z334,Z334⟩,Z1447,(R u60 Z2652 60),Z3762⟩,⟨Z673,(R (R Z1629 u28 28) u64 64),Z2837,(R Z3921 u106 106)⟩,⟨Z876,(R u37 (R u7 Z1962 7) 37),(R Z3183 u58 58),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4104,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1196,Z2411,Z3547⟩,⟨Z387,Z1509,(R (R Z2697 u114 114) u124 124),Z3823⟩,⟨(R u7 Z714 7),Z1730,(R Z2884 u64 64),Z3939⟩,⟨Z950,Z2054,(R (R Z3263 u123 123) u125 125),Z4013⟩⟩,⟨⟨⟨Z182,(R Z4121 u114 114),Z182,Z182⟩,Z1224,(R Z2482 u108 108),Z3613⟩,⟨Z526,Z1562,Z2760,Z3864⟩,⟨Z770,(R Z1865 u108 108),(R u57 Z2920 57),Z3956⟩,⟨(R Z1044 u5 5),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3327,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4140,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1364 u28 28),Z2594,Z3665⟩,⟨Z611,Z1586,(R (R Z2805 u114 114) u126 126),Z3896⟩,⟨Z798,(R u101 Z1901 101),(R u57 Z3013 57),Z3975⟩,⟨(R (R Z1123 u82 82) u94 94),(R u60 (R u44 Z2243 44) 60),Z3401,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4090,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1171 71),Z2351,Z3501⟩,⟨⟨(R u7 Z341 7),(R Z4167 u126 126),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1469,Z2657,Z3778⟩,⟨Z678,(R u92 Z1638 92),Z2850,Z3925⟩,⟨Z917,(R u101 (R u71 Z1988 71) 101),(R Z3232 u64 64),Z4000⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4108 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1201,Z2420,Z3574⟩,⟨(R u65 Z424 65),Z1516,(R u37 Z2710 37),Z3827⟩,⟨(R u71 Z733 71),Z1751,Z2888,Z3944⟩,⟨Z964,(R u57 Z2067 57),Z3310,Z4035⟩⟩,⟨⟨⟨Z247,Z4125,Z247,Z247⟩,Z1230,(R Z2486 u108 108),Z3618⟩,⟨Z540,Z1566,Z2766,Z3874⟩,⟨Z777,(R u37 Z1879 37),(R u57 Z2924 57),Z3961⟩,⟨Z1051,(R (R Z2222 u105 105) u123 123),Z3339,Z4053⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4145 u126 126),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u92 Z1373 92),Z2619,Z3690⟩,⟨(R Z625 u5 5),Z1591,Z2810,Z3900⟩,⟨Z802,(R u37 Z1908 37),(R u57 Z3106 57),Z3980⟩,⟨(R (R Z1128 u82 82) u94 94),(R u37 Z2291 37),Z3427,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4077 u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1139 7),(R (R Z2325 u105 105) u125 125),Z3445⟩,⟨⟨(R u71 Z322 71),(R Z4151 u126 126),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u92 (R u90 Z1423 90) 92),(R (R Z2644 u113 113) u123 123),Z3742⟩,⟨(R Z651 u69 69),Z1598,Z2821,Z3908⟩,⟨(R u1 Z823 1),(R u101 Z1936 101),(R u57 Z3117 57),Z3986⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4095,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1184,(R (R Z2380 u106 106) u126 126),Z3519⟩,⟨(R u71 Z362 71),(R (R (R Z1495 u89 89) u94 94) u125 125),(R u60 Z2665 60),Z3789⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1677 1) 37),Z2863,Z3930⟩,⟨Z932,Z2025,Z3245,Z4005⟩⟩,⟨⟨⟨Z154,(R Z4114 u106 106),Z154,Z154⟩,Z1212,(R u44 Z2448 44),Z3591⟩,⟨Z496,Z1554,(R u101 Z2729 101),Z3835⟩,⟨(R u71 Z746 71),Z1787,Z2906,Z3949⟩,⟨Z977,(R u44 Z2128 44),Z3317,Z4040⟩⟩,⟨⟨⟨Z287,(R Z4132 u106 106),Z287,Z287⟩,(R u57 Z1251 57),(R u57 Z2499 57),Z3635⟩,⟨(R u44 Z553 44),Z1579,Z2773,Z3880⟩,⟨Z788,(R u101 Z1889 101),(R u60 (R u57 Z3000 57) 60),Z3967⟩,⟨(R Z1075 u69 69),(R u60 (R u44 Z2233 44) 60),Z3382,(R Z4059 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1148 7),Z2339,Z3458⟩,⟨⟨(R u71 Z331 71),(R (R Z4156 u114 114) u126 126),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u92 (R u90 Z1432 90) 92),(R u60 Z2649 60),Z3754⟩,⟨Z664,Z1608,Z2832,Z3916⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R u101 Z1940 101),(R (R Z3179 u58 58) u64 64),Z3991⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4101,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,Z1193,Z2401,Z3530⟩,⟨(R u71 Z369 71),Z1502,Z2683,Z3816⟩,⟨(R u7 Z707 7),Z1712,(R Z2881 u64 64),(R Z3936 u126 126)⟩,⟨Z943,Z2033,(R (R Z3259 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨Z163,Z4118,Z163,Z163⟩,Z1221,Z2465,Z3602⟩,⟨Z514,Z1558,Z2754,Z3860⟩,⟨Z761,Z1818,Z2910,Z3953⟩,⟨(R Z996 u28 28),(R u44 Z2179 44),Z3321,(R Z4044 u114 114)⟩⟩,⟨⟨⟨Z293,(R Z4136 u106 106),Z293,Z293⟩,Z1355,(R Z2563 u58 58),Z3651⟩,⟨(R u92 Z578 92),Z1583,(R (R Z2800 u114 114) u126 126),Z3884⟩,⟨Z795,(R u101 Z1895 101),(R u57 Z3010 57),Z3972⟩,⟨Z1097,(R u60 (R u44 Z2239 44) 60),Z3388,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4087,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1165 71),Z2346,Z3473⟩,⟨⟨(R u7 Z336 7),Z4161,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1449,Z2654,Z3763⟩,⟨Z675,(R (R Z1631 u28 28) u64 64),Z2839,(R Z3922 u106 106)⟩,⟨Z877,(R u37 (R u7 Z1971 7) 37),(R (R Z3184 u58 58) u64 64),Z3995⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4105 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1197,Z2414,Z3548⟩,⟨(R u1 Z398 1),Z1510,(R (R Z2699 u114 114) u124 124),Z3824⟩,⟨(R u7 Z716 7),Z1732,(R Z2885 u64 64),Z3940⟩,⟨Z952,Z2055,Z3298,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z185,Z4122,Z185,Z185⟩,Z1226,(R Z2483 u108 108),Z3614⟩,⟨Z529,Z1563,Z2762,Z3866⟩,⟨Z772,(R Z1866 u108 108),(R u57 Z2921 57),(R Z3958 u126 126)⟩,⟨(R Z1046 u5 5),(R (R Z2218 u105 105) u108 108),Z3328,Z4049⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4141 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1365 u28 28),Z2615,Z3666⟩,⟨(R Z620 u5 5),Z1588,Z2806,Z3897⟩,⟨Z799,(R u101 (R Z1904 u69 69) 101),(R u57 Z3014 57),Z3976⟩,⟨(R (R Z1124 u82 82) u94 94),Z2276,Z3422,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4091 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1172 71),Z2354,Z3506⟩,⟨(R u7 Z342 7),Z1470,(R u60 Z2658 60),Z3780⟩,⟨Z680,(R u92 Z1649 92),Z2855,Z3926⟩,⟨Z919,(R u101 (R u71 Z1997 71) 101),(R Z3233 u64 64),Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4109,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1202,Z2432,Z3575⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1520,(R u37 Z2712 37),Z3828⟩,⟨(R u71 Z739 71),(R (R Z1759 u106 106) u114 114),Z2889,Z3945⟩,⟨Z966,(R u57 Z2070 57),(R (R Z3311 u124 124) u126 126),Z4036⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4128 u126 126),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1233,(R Z2487 u108 108),Z3619⟩,⟨Z541,Z1568,Z2767,Z3875⟩,⟨Z778,(R u37 Z1880 37),(R u57 Z2925 57),Z3963⟩,⟨Z1054,(R u60 (R u44 Z2226 44) 60),Z3352,Z4055⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4146,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1384,Z2627,Z3691⟩,⟨Z628,Z1592,Z2811,Z3901⟩,⟨Z803,(R u37 Z1910 37),(R u57 Z3110 57),Z3982⟩,⟨Z1129,(R u37 Z2294 37),Z3430,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4078,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1141 7),Z2329,Z3446⟩,⟨⟨(R u71 Z327 71),Z4152,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 Z1426 92),(R (R Z2646 u113 113) u123 123),Z3745⟩,⟨Z652,Z1600,Z2824,Z3909⟩,⟨(R u1 Z828 1),(R u101 Z1937 101),(R u57 Z3118 57),Z3987⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1187,Z2382,Z3522⟩,⟨(R u71 Z365 71),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u60 Z2667 60),Z3801⟩,⟨(R (R Z703 u74 74) u94 94),(R u37 (R u1 Z1678 1) 37),Z2866,Z3931⟩,⟨Z935,Z2028,Z3247,Z4007⟩⟩,⟨⟨⟨Z155,(R Z4115 u106 106),Z155,Z155⟩,Z1215,Z2450,Z3593⟩,⟨Z499,Z1555,(R u101 Z2742 101),Z3854⟩,⟨(R u71 Z748 71),Z1799,Z2907,Z3950⟩,⟨(R Z992 u28 28),Z2135,Z3318,(R Z4041 u106 106)⟩⟩,⟨⟨⟨Z288,(R Z4133 u106 106),Z288,Z288⟩,(R u57 Z1253 57),(R u57 Z2503 57),Z3639⟩,⟨(R u44 Z555 44),Z1580,Z2776,Z3881⟩,⟨Z790,(R u101 Z1890 101),(R u60 (R u57 Z3001 57) 60),Z3968⟩,⟨Z1076,(R u60 (R u44 Z2235 44) 60),Z3384,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1149 7),Z2341,Z3469⟩,⟨⟨(R u71 Z332 71),(R Z4157 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u92 (R u90 Z1434 90) 92),Z2650,Z3756⟩,⟨Z668,Z1609,Z2833,Z3918⟩,⟨Z865,Z1957,(R (R Z3180 u58 58) u64 64),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4102,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1194,Z2404,Z3534⟩,⟨(R u71 Z370 71),Z1503,Z2692,Z3820⟩,⟨(R u7 Z710 7),Z1726,Z2882,Z3937⟩,⟨Z944,Z2051,(R (R Z3260 u123 123) u125 125),(R Z4011 u114 114)⟩⟩,⟨⟨⟨Z178,Z4119,Z178,Z178⟩,Z1222,Z2470,Z3604⟩,⟨Z515,Z1559,Z2755,Z3861⟩,⟨Z764,Z1831,Z2911,(R Z3954 u114 114)⟩,⟨Z1002,Z2188,Z3322,Z4045⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4138 u106 106) u126 126),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1362 u28 28),(R Z2565 u58 58),Z3661⟩,⟨(R (R Z594 u74 74) u108 108),Z1584,(R (R Z2801 u114 114) u126 126),Z3886⟩,⟨Z796,(R u101 Z1896 101),(R u57 Z3011 57),Z3973⟩,⟨Z1099,(R u60 (R u44 Z2240 44) 60),Z3390,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4088,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1167 71),Z2348,Z3479⟩,⟨⟨(R u7 Z339 7),(R Z4163 u126 126),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1450,(R u60 Z2655 60),Z3775⟩,⟨Z676,(R (R Z1632 u28 28) u64 64),Z2841,Z3923⟩,⟨Z880,(R u37 (R u7 Z1973 7) 37),Z3211,(R Z3997 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4106,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1199,Z2415,Z3550⟩,⟨(R u1 Z402 1),Z1514,Z2700,Z3825⟩,⟨(R u7 Z722 7),Z1734,Z2886,Z3941⟩,⟨Z958,Z2056,Z3299,Z4016⟩⟩,⟨⟨⟨Z186,Z4123,Z186,Z186⟩,Z1227,(R Z2484 u108 108),Z3615⟩,⟨Z535,Z1564,Z2764,Z3868⟩,⟨Z774,(R Z1869 u108 108),(R u57 Z2922 57),Z3959⟩,⟨(R Z1047 u5 5),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3331,Z4050⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4142,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1366 u28 28),Z2616,Z3668⟩,⟨(R Z621 u5 5),Z1589,Z2807,Z3898⟩,⟨Z800,(R u37 Z1906 37),(R u57 Z3015 57),(R Z3978 u126 126)⟩,⟨(R Z1126 u94 94),(R u37 Z2278 37),Z3424,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4092 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1175 71),Z2359,Z3509⟩,⟨(R u7 Z343 7),Z1471,Z2660,Z3783⟩,⟨Z687,(R Z1656 u94 94),Z2858,(R Z3927 u114 114)⟩,⟨Z922,(R u101 (R u71 Z1999 71) 101),(R Z3234 u64 64),Z4002⟩⟩,⟨⟨⟨Z141,Z4110,Z141,Z141⟩,Z1205,Z2434,Z3577⟩,⟨Z447,(R Z1521 u26 26),(R u37 Z2714 37),Z3829⟩,⟨(R u71 Z740 71),(R (R Z1762 u106 106) u114 114),Z2896,Z3946⟩,⟨Z968,(R u57 Z2074 57),(R (R Z3312 u124 124) u126 126),Z4037⟩⟩,⟨⟨⟨Z284,(R Z4129 u126 126),Z284,Z284⟩,Z1234,(R u57 Z2490 57),Z3620⟩,⟨Z544,Z1569,Z2768,Z3876⟩,⟨Z780,(R u37 Z1882 37),(R u57 Z2926 57),Z3964⟩,⟨Z1058,(R u44 Z2227 44),Z3353,(R Z4056 u106 106)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4147 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2641 u113 113) u123 123),Z3696⟩,⟨Z631,Z1594,Z2813,Z3902⟩,⟨Z804,(R u37 Z1913 37),(R u57 Z3111 57),Z3983⟩,⟨(R u7 Z1132 7),(R u101 Z2304 101),Z3439,(R Z4073 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287719 ok2287719)
