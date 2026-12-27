import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2262228 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 57349) (lf 57349)) (node (lf 123705863938201) (lf 14362992726) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405495) (lf 123710025212065)) (node (node (lf 918828892453707908) (lf 3441009) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736874783114616866) (lf 12101460473106039095304) (lf 7449927727)) (node (node (lf 99516339658901) (lf 10201096216) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 51132995624981) (lf 17114783959)) (node (node (lf 102815008792731) (lf 12214460470) (lf 102815008792731) (lf 102815008792731)) (lf 105015911211163) (lf 16846135515) (lf 3514795))) (node (node (node (lf 2483101701) (lf 3539273) (lf 2483101701) (lf 2483101701)) (node (lf 6644129827) (lf 139652204838996) (lf 6644129827) (lf 6644129827)) (lf 7084410014100092207262) (lf 59930162520101)) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (lf 97318390292621) (lf 1679437) (lf 958547)) (node (node (lf 47830433718291) (lf 105563585773596) (lf 47830433718291) (lf 47830433718291)) (lf 33538930286613) (lf 9003002018649834291348) (lf 17114816747)) (node (node (lf 121506840682651) (lf 117660227125306) (lf 121506840682651) (lf 121506840682651)) (lf 68723570860085) (lf 51132995575837) (lf 3522835))) (node (node (node (lf 73735) (lf 3490135) (lf 73735) (lf 73735)) (lf 55528894275589) (lf 106115624206496) (lf 1925227)) (node (node (lf 1812127763) (lf 12214919222) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 8707854109071898083468) (lf 2007219)) (node (node (lf 6715326495144419672198) (lf 105564659515436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9002857884217955877012) (lf 1777753) (lf 1139544861982818492)) (node (node (lf 6375858207) (lf 138551351017536) (lf 6375858207) (lf 6375858207)) (lf 106115557187741) (lf 139103053717709) (lf 3522845))) (node (node (node (lf 10268778629) (lf 3424613) (lf 10268778629) (lf 10268778629)) (lf 12282355879) (lf 55530236715013) (lf 59930565189677)) (node (node (lf 15944596496389) (lf 15033171975) (lf 15944596496389) (lf 15944596496389)) (lf 4362477615) (lf 114912791199888) (lf 2072821)) (node (node (lf 84628054252200188107194376) (lf 12080144436) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1107989974220161174) (lf 14564384921) (lf 1024097)) (node (node (lf 18143888220177) (lf 16912449603) (lf 18143888220177) (lf 18143888220177)) (lf 139100905971869) (lf 105785658223678075989245982) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 1695844) (lf 106113677861009) (lf 106113677861009)) (lf 106115691372719) (lf 1013431976714764496)) (node (node (lf 647215) (lf 3391859) (lf 647215) (lf 647215)) (lf 129204227498147) (lf 876623) (lf 131407344681134)) (node (node (lf 117110136316053) (lf 13892780056) (lf 117110136316053) (lf 117110136316053)) (lf 12550840499) (lf 102762974708232082422267924) (lf 2007257)) (node (node (lf 981871590655615122) (lf 123157516910646) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224227824150620029098) (lf 14698569883) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 138552827412566) (lf 15235063971) (lf 15235063971)) (lf 1581121) (lf 13134604257418382426180)) (node (node (lf 3288473609) (lf 3408255) (lf 3288473609) (lf 3288473609)) (lf 130304812916909) (lf 6241755205) (lf 974899)) (node (node (lf 47832446984211) (lf 10469629980) (lf 47832446984211) (lf 47832446984211)) (lf 93091568025198314593337364) (lf 103367511432038939215151126) (lf 16846119099)) (node (node (lf 121508719730837) (lf 138550948364346) (lf 121508719730837) (lf 121508719730837)) (lf 35738221977645) (lf 123709890978005) (lf 3408153))) (node (node (node (lf 1122439) (lf 3211615) (lf 1122439) (lf 1122439)) (lf 99517413499043) (lf 581699) (lf 109412288176133265261609002)) (node (node (lf 10403094675) (lf 12886007872) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 909391) (lf 2023603)) (node (node (lf 1253401) (lf 11543371820) (lf 1253401) (lf 1253401)) (lf 31339772698647) (lf 53332287348809) (lf 140204310257855)) (node (node (lf 12819112095) (lf 1597519) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 9298167940976811344076) (lf 3391779))) (node (node (node (lf 24740957921293) (lf 3359079) (lf 24740957921293) (lf 24740957921293)) (lf 11879637129) (lf 116561924366530) (lf 8389500973)) (node (node (lf 46730922074117) (lf 835591) (lf 46730922074117) (lf 46730922074117)) (lf 11879702701) (lf 5704933395) (lf 16980549813)) (node (node (lf 720660063086346376) (lf 13893009460) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953558581) (lf 15101272217) (lf 3195139)) (node (node (lf 35736342700049) (lf 647240) (lf 35736342700049) (lf 35736342700049)) (lf 9298010295745849426076) (lf 140202833862815) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 8264866511433774596240) (lf 16913129596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117023) (lf 1013430876934635680)) (node (node (lf 1433745) (lf 3539315) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 1794253) (lf 909361)) (node (node (lf 117110136283269) (lf 10201366552) (lf 117110136283269) (lf 117110136283269)) (lf 12282388643) (lf 119311307530389) (lf 8389615675)) (node (node (lf 51129237069845) (lf 139650191573046) (lf 51129237069845) (lf 51129237069845)) (lf 9224227823600260169882) (lf 53332555816989) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 138553498501216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4362592289) (lf 107598678076771388835266596)) (node (node (lf 11879456909) (lf 3539327) (lf 11879456909) (lf 11879456909)) (lf 8707655931444491223180) (lf 14832771277) (lf 811091)) (node (node (lf 84023517546408279781031942) (lf 123155772080156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996995749) (lf 119311441748119) (lf 139105067180253)) (node (node (lf 8117414155484147122316) (lf 12885491776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311917) (lf 121510733455517) (lf 3522841))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 1630403) (lf 16040943843)) (node (node (lf 14161207443) (lf 589831) (lf 14161207443) (lf 14161207443)) (lf 11745452199) (lf 1958095) (lf 9224480056518695862450)) (node (node (lf 31337759301641) (lf 123156845821996) (lf 31337759301641) (lf 31337759301641)) (lf 93696104730989123407855638) (lf 53332287332377) (lf 1148555359906676926)) (node (node (lf 14966579355) (lf 14362001475) (lf 14966579355) (lf 14966579355)) (lf 106115557138605) (lf 53332690034775) (lf 3227943))) (node (node (node (lf 9887797121270329483268) (lf 3506535) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1351817) (lf 98530627489893313900199942) (lf 139104127639725)) (node (node (lf 46732801122309) (lf 17046683655) (lf 46732801122309) (lf 46732801122309)) (lf 11879686289) (lf 14698586323) (lf 8523800663)) (node (node (lf 972865490711117960) (lf 12080414772) (lf 972865490711117960) (lf 972865490711117960)) (lf 1531963) (lf 6241869907) (lf 3285391)) (node (node (lf 88521357631641) (lf 15033172040) (lf 88521357631641) (lf 88521357631641)) (lf 35738356244527) (lf 9371954918371161129118) (lf 3424567)))) (node (node (node (node (lf 873787397950718084) (lf 3408201) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (lf 140200551866543) (lf 7181492323)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 24741897609229) (lf 1794243) (lf 1657385143260282928)) (node (node (lf 7822230220957683957892) (lf 94568469331996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 6863008549520194945170) (lf 8117540287063797563540) (lf 17114833147)) (node (node (lf 85837127663781805736230924) (lf 12482838586) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738222026781) (lf 53332555767837) (lf 3260687))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 17046683748) (lf 55528894275619) (lf 55528894275619)) (lf 869299194305052832) (lf 13208400242012121219142)) (node (node (lf 11879587985) (lf 10470088732) (lf 11879587985) (lf 11879587985)) (lf 1433647) (lf 13758931085) (lf 2023669)) (node (node (lf 118208171548823) (lf 139648446742556) (lf 118208171548823) (lf 118208171548823)) (lf 846776247694688404) (lf 9076798002144061571222) (lf 1139548161054703804)) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 123709890928797) (lf 3391773))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 40133852274697) (lf 40133852274697)) (lf 10846928735012479320070) (lf 46734412161093) (lf 1941613)) (node (node (lf 15944596496403) (lf 14227767303) (lf 15944596496403) (lf 15944596496403)) (lf 16040452263) (lf 6510223433) (lf 8389566517)) (node (node (lf 84628054144109948558278664) (lf 139649520484396) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105015642742935) (lf 14564384981) (lf 8523849825)) (node (node (lf 1318945) (lf 819267) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 52232909938719) (lf 3375405))) (node (node (node (lf 112711552868493) (lf 3457387) (lf 112711552868493) (lf 112711552868493)) (lf 32438747504683) (lf 44535120453701) (lf 1957999)) (node (node (lf 99516339626131) (lf 98966247473176) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 8043744303020015894674) (lf 7986667575)) (node (node (lf 50031738724379) (lf 102266795671606) (lf 50031738724379) (lf 50031738724379)) (lf 94905178115550791936065562) (lf 6107586587) (lf 3416479)) (node (node (lf 123705863954585) (lf 17046683720) (lf 123705863954585) (lf 123705863954585)) (lf 34638576148527) (lf 53332690051105) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 15033172047) (lf 106113677893777) (lf 106113677893777)) (lf 106115691405487) (lf 123710025179345)) (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (lf 96218878664867) (lf 12101460473106039078920) (lf 69826438291503)) (node (node (lf 117108525703317) (lf 13087473688) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 102762974726248130400632900) (lf 17114783927)) (node (node (lf 102814874558611) (lf 13893025846) (lf 102814874558611) (lf 102814874558611)) (lf 102816351084699) (lf 14832853147) (lf 3522821))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 87650737709102135901454371) (lf 123159664394326) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9371810785588751483038) (lf 55531981545509)) (node (node (lf 1140957193) (lf 3473789) (lf 1140957193) (lf 1140957193)) (lf 130304007577771) (lf 6241787981) (lf 958515)) (node (node (lf 30238650343447) (lf 10469531676) (lf 30238650343447) (lf 30238650343447)) (lf 31339638464533) (lf 1761367) (lf 17114816731)) (node (node (lf 103914386186389) (lf 123157785346106) (lf 103914386186389) (lf 103914386186389)) (lf 33539064438813) (lf 68725718556701) (lf 3211543))) (node (node (node (lf 188423) (lf 3539287) (lf 188423) (lf 188423)) (lf 10773132750418740527108) (lf 106115489988768) (lf 7449976939)) (node (node (lf 5570256915) (lf 12482723847) (lf 5570256915) (lf 5570256915)) (lf 4228243499) (lf 663631) (lf 2056439)) (node (node (lf 7895918115861830975622) (lf 11543273516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1098981675319459988) (lf 53332287348821) (lf 2089087)) (node (node (lf 86441664369572614550798358) (lf 139650862661696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472891) (lf 121510330736797) (lf 3440927))) (node (node (node (lf 10268844169) (lf 3457381) (lf 10268844169) (lf 10268844169)) (lf 819750800901554310) (lf 55531042086981) (lf 8389501029)) (node (node (lf 29139004497941) (lf 15033491552) (lf 29139004497941) (lf 29139004497941)) (lf 4362477613) (lf 1728595) (lf 2007253)) (node (node (lf 88520954929289) (lf 13087703092) (lf 88520954929289) (lf 88520954929289)) (lf 1107986125593821334) (lf 15101272277) (lf 1024065)) (node (node (lf 35736342732825) (lf 16913031292) (lf 35736342732825) (lf 35736342732825)) (lf 139100905906333) (lf 140202833862875) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 835663) (lf 123705863905425) (lf 123705863905425)) (lf 106115691372703) (lf 1013431976714764448)) (node (node (lf 9961593105864873607174) (lf 3424627) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167038635) (lf 12175328519692063703106) (lf 909421)) (node (node (lf 99516339626117) (lf 116558433779736) (lf 99516339626117) (lf 99516339626117)) (lf 12148170915) (lf 102762974726246480931749908) (lf 16510779608)) (node (node (lf 981886983952629915) (lf 12214632502) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3440973) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 139652339056726) (lf 11476983971) (lf 11476983971)) (lf 35738356260897) (lf 13134604257418382426148)) (node (node (lf 5435957257) (lf 3441023) (lf 5435957257) (lf 5435957257)) (lf 130303739076749) (lf 5167947789) (lf 1007715)) (node (node (lf 47832447049751) (lf 13892812828) (lf 47832447049751) (lf 47832447049751)) (lf 93091568007182266614972436) (lf 103367511405016791359471638) (lf 2072701)) (node (node (lf 6936696433977169445004) (lf 139650460008506) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221977629) (lf 139103322218715) (lf 3424537))) (node (node (node (lf 1237127) (lf 3244383) (lf 1237127) (lf 1237127)) (lf 12148121765) (lf 680003) (lf 16040960235)) (node (node (lf 12013707411) (lf 1597447) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 1712335) (lf 2056403)) (node (node (lf 13745439023113) (lf 13892943916) (lf 13745439023113) (lf 13745439023113)) (lf 30239992635415) (lf 53332287348761) (lf 1148555360443678942)) (node (node (lf 14966595743) (lf 1695939) (lf 14966595743) (lf 14966595743)) (lf 103916399599773) (lf 8265136760400524181660) (lf 3457315))) (node (node (node (lf 24740957888517) (lf 3408231) (lf 24740957888517) (lf 24740957888517)) (lf 1450151) (lf 112163408068740) (lf 68726792429645)) (node (node (lf 46732801155093) (lf 1106022) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 6107619411) (lf 16443416757)) (node (node (lf 972865490711134356) (lf 116560312827956) (lf 972865490711134356) (lf 972865490711134356)) (lf 31339772813337) (lf 1008925627905638552) (lf 3219847)) (node (node (lf 53328528744465) (lf 1695816) (lf 53328528744465) (lf 53328528744465)) (lf 9298023808193998979228) (lf 140202699612375) (lf 3522869)))) (node (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773784) (lf 17046683727) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 105015911309487) (lf 6913040483)) (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (lf 1053944579064422562) (lf 1925325) (lf 893009)) (node (node (lf 6641530511650192507012) (lf 10201382936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388627) (lf 121510599237781) (lf 8523833403)) (node (node (lf 85835946946058649289785356) (lf 105565599039546) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1548349) (lf 68725718605909) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 139653010145376) (lf 1351717) (lf 1351717)) (lf 96716463925156082222497824) (lf 13134604257418382180388)) (node (node (lf 10805715081) (lf 10200743943) (lf 10805715081) (lf 10805715081)) (lf 8707709976289488486540) (lf 15906513101) (lf 811059)) (node (node (lf 100615582834835) (lf 10469802012) (lf 100615582834835) (lf 100615582834835)) (lf 103915996995733) (lf 122610110881943) (lf 139105067180221)) (node (node (lf 8117414157133615890572) (lf 12885549120) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311901) (lf 139103053766813) (lf 3195163))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 13745036271621) (lf 13745036271621)) (lf 1368103) (lf 1728707) (lf 16846282987)) (node (node (lf 14161240211) (lf 1105992) (lf 14161240211) (lf 14161240211)) (lf 12819226795) (lf 1712209) (lf 2007157)) (node (node (lf 31338296188949) (lf 11543543852) (lf 31338296188949) (lf 31338296188949)) (lf 93696104703966975552176150) (lf 48933972287513) (lf 1148553160883421374)) (node (node (lf 12819095703) (lf 14362894422) (lf 12819095703) (lf 12819095703)) (lf 106115557138589) (lf 69825498701911) (lf 3309863))) (node (node (node (lf 86321394720901) (lf 3539303) (lf 86321394720901) (lf 86321394720901)) (lf 1450121) (lf 98531217785703672605851654) (lf 139104127393965)) (node (node (lf 86321931657363) (lf 17046757502) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 14295916691) (lf 8523800631)) (node (node (lf 1269787) (lf 12080431156) (lf 1269787) (lf 1269787)) (lf 34638576050203) (lf 6241869851) (lf 3293443)) (node (node (lf 106113677910173) (lf 819272) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244511) (lf 9371950412022486253726) (lf 3473719)))) (node (node (node (node (lf 1089541) (lf 3424585) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 14227898452) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 6913024035)) (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (lf 90673421238059478307651620) (lf 1925315) (lf 974965)) (node (node (lf 7822230220957885309060) (lf 98966515908636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1482805) (lf 9003002018649834406036) (lf 16980599019)) (node (node (lf 88521223397525) (lf 12482895930) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311931) (lf 53332555702301) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3408215) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338053) (lf 16912449638) (lf 29140078338053) (lf 29140078338053)) (lf 106115624304816) (lf 13208400242012121219110)) (node (node (lf 14027071633) (lf 11543830572) (lf 14027071633) (lf 14027071633)) (lf 3288719403) (lf 15906611405) (lf 2056437)) (node (node (lf 118209782161559) (lf 98967589650476) (lf 118209782161559) (lf 118209782161559)) (lf 1098981675319574692) (lf 9076770979996205891734) (lf 1139548161054572732)) (node (node (lf 6375596059) (lf 123158187999296) (lf 6375596059) (lf 6375596059)) (lf 68723570745373) (lf 139103322218701) (lf 3440925))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10847144907794593103878) (lf 55530505183301) (lf 7315742821)) (node (node (lf 46730922074131) (lf 14228185172) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 53331750363153) (lf 7852564565)) (node (node (lf 84628054252200188107210772) (lf 100067638165556) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 135802505322647) (lf 119311441764505) (lf 1040481)) (node (node (lf 18144022470681) (lf 1597540) (lf 18144022470681) (lf 18144022470681)) (lf 139101174472861) (lf 69825364418591) (lf 3440941))) (node (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (lf 32438613270563) (lf 48933166964805) (lf 7449960551)) (node (node (lf 117108525670547) (lf 100065759117336) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 1744981) (lf 2089207)) (node (node (lf 10404224882845128286226) (lf 105565330604086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105016045559987) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 123708011454623) (lf 14227767375) (lf 123708011454623) (lf 123708011454623)) (lf 34638576148511) (lf 6510338129) (lf 3391803))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375425) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863938193) (lf 15034081376) (lf 123705863938193) (lf 123705863938193)) (lf 106115691405471) (lf 123710025179297)) (node (node (lf 647185) (lf 3539313) (lf 647185) (lf 647185)) (lf 102816082665643) (lf 647245) (lf 140203773485231)) (node (node (lf 99516071190661) (lf 10201137176) (lf 99516071190661) (lf 99516071190661)) (lf 3959840787) (lf 102762089264516544363790356) (lf 16577650871)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (lf 138001260044443) (lf 16846151899) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3244363) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 14362116182) (lf 11208532131) (lf 11208532131)) (lf 9371810785588483047582) (lf 64328745918501)) (node (node (lf 5435957261) (lf 3359103) (lf 5435957261) (lf 5435957261)) (lf 103915460059301) (lf 7315529805) (lf 974947)) (node (node (lf 47830836387863) (lf 13087506460) (lf 47830836387863) (lf 47830836387863)) (lf 93089501971846011145191444) (lf 65427317907479) (lf 17114816699)) (node (node (lf 121506572230805) (lf 12483067962) (lf 121506572230805) (lf 121506572230805)) (lf 68723570860077) (lf 68725718491165) (lf 3277079))) (node (node (node (lf 319495) (lf 3359067) (lf 319495) (lf 319495)) (lf 11611185315) (lf 1597507) (lf 7315742763)) (node (node (lf 82814444134824463330082835) (lf 12483354682) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243495) (lf 647239) (lf 2023651)) (node (node (lf 7896026205551489900678) (lf 13087637548) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1499191) (lf 48934106603593) (lf 8523604031)) (node (node (lf 10805829787) (lf 589891) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 139103053717661) (lf 3178785))) (node (node (node (lf 684626317392527492) (lf 3506533) (lf 684626317392527492) (lf 684626317392527492)) (lf 11208532105) (lf 55531042021381) (lf 7315693645)) (node (node (lf 46731190542357) (lf 819207) (lf 46731190542357) (lf 46731190542357)) (lf 3288702993) (lf 5839167571) (lf 2007221)) (node (node (lf 119307817394327) (lf 12080185396) (lf 119307817394327) (lf 119307817394327)) (lf 1107989974220062870) (lf 123709622493337) (lf 8389402689)) (node (node (lf 53328528777241) (lf 17046683715) (lf 53328528777241) (lf 53328528777241)) (lf 7084401006900703232156) (lf 140202833862871) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 123708011454617) (lf 1695846) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117047) (lf 1013431976714698912)) (node (node (lf 1187975) (lf 3473779) (lf 1187975) (lf 1187975)) (lf 102816082649251) (lf 1695949) (lf 7449976913)) (node (node (lf 117108525670533) (lf 117657945423896) (lf 117108525670533) (lf 117108525670533)) (lf 12148170899) (lf 102762974726248130400518164) (lf 2056315)) (node (node (lf 981886983952621714) (lf 12214648886) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227824150619963546) (lf 1810525) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 15033204832) (lf 15235080355) (lf 15235080355)) (lf 4362592317) (lf 13134568224772871192612)) (node (node (lf 82209907429036952849055752) (lf 3473791) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 6936768500368374268044) (lf 100344827939109294114897932) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 116558702215196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 93091568025196665124454420) (lf 103367511432038939215052822) (lf 8389615709)) (node (node (lf 8117414157133615939732) (lf 12885450816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311925) (lf 123709890977949) (lf 3473689))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (lf 11611185285) (lf 811075) (lf 15906726115)) (node (node (lf 14161191059) (lf 1105987) (lf 14161191059) (lf 14161191059)) (lf 12819243183) (lf 1695943) (lf 2056371)) (node (node (lf 31337759301653) (lf 116559775957036) (lf 31337759301653) (lf 31337759301653)) (lf 34638307581975) (lf 48934106505241) (lf 1148555360443678910)) (node (node (lf 10671579287) (lf 14227767363) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 9298154428528259072156) (lf 3309861))) (node (node (node (lf 42334217805837) (lf 3424615) (lf 42334217805837) (lf 42334217805837)) (lf 1368201) (lf 1630279) (lf 68726792429613)) (node (node (lf 29139004465157) (lf 16912449543) (lf 29139004465157) (lf 29139004465157)) (lf 12953460911) (lf 5839151123) (lf 2023543)) (node (node (lf 972861642219094152) (lf 117659824472116) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737953558553) (lf 1794139) (lf 3227907)) (node (node (lf 53330676293657) (lf 14227767368) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 140202699579551) (lf 3359031)))) (node (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 17047347326) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911309471) (lf 7181475939)) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 1794255) (lf 892977)) (node (node (lf 7822122132367603810436) (lf 138548666662936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824099) (lf 119311307415701) (lf 8255266875)) (node (node (lf 85837127663781805736280084) (lf 12482797626) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026805) (lf 51133398294557) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338083) (lf 835684) (lf 29140078338083) (lf 29140078338083)) (lf 106115691421873) (lf 65428391780423)) (node (node (lf 11879456905) (lf 10201653272) (lf 11879456905) (lf 11879456905)) (lf 8707709974640019669132) (lf 14832738501) (lf 679987)) (node (node (lf 118207768879251) (lf 10469818396) (lf 118207768879251) (lf 118207768879251)) (lf 103915996881045) (lf 9076798002144061571270) (lf 139104664527037)) (node (node (lf 1302559) (lf 13893107776) (lf 1302559) (lf 1302559)) (lf 33538661785629) (lf 123709890928845) (lf 3277083))) (node (node (node (lf 40133315338245) (lf 3408225) (lf 40133315338245) (lf 40133315338245)) (lf 56628540137507) (lf 1859779) (lf 16040943787)) (node (node (lf 7748434236364146507923) (lf 1105999) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452267) (lf 53331750395977) (lf 8389566565)) (node (node (lf 31337759285257) (lf 11543560236) (lf 31337759285257) (lf 31337759285257)) (lf 93696104730988573316399126) (lf 53332287234073) (lf 9408965512754617893054)) (node (node (lf 14966579351) (lf 15033172035) (lf 14966579351) (lf 14966579351)) (lf 139101174472885) (lf 53332690001951) (lf 3309867))) (node (node (node (lf 95117487743109) (lf 3391851) (lf 95117487743109) (lf 95117487743109)) (lf 96768164659336) (lf 98531217821735768159698950) (lf 138554371817676)) (node (node (lf 99516071190675) (lf 85772107743256) (lf 99516071190675) (lf 99516071190675)) (lf 12953460881) (lf 14698602707) (lf 7986798679)) (node (node (lf 32437673631771) (lf 138550545711156) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550665770) (lf 8255168603) (lf 3326211)) (node (node (lf 123705863954589) (lf 835656) (lf 123705863954589) (lf 123705863954589)) (lf 35738356211759) (lf 1843297) (lf 3506487)))) (node (node (node (node (lf 872488965) (lf 3457353) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 14227914836) (lf 2885984291) (lf 2885984291)) (lf 140200551833775) (lf 15772442787)) (node (node (lf 1695919) (lf 3391869) (lf 1695919) (lf 1695919)) (lf 90673421238059478307602444) (lf 1925339) (lf 1007733)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (lf 31339638579221) (lf 9002984002601856041108) (lf 16980599003)) (node (node (lf 88521223397517) (lf 13893058618) (lf 88521223397517) (lf 88521223397517)) (lf 33539064504365) (lf 68725987057693) (lf 3326223))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 17046683750) (lf 55528894341157) (lf 55528894341157)) (lf 106115624304800) (lf 13208400238163494748198)) (node (node (lf 7674638256168252833928) (lf 12080021511) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 14832738445) (lf 2007267)) (node (node (lf 118209782145171) (lf 100067101294636) (lf 118209782145171) (lf 118209782145171)) (lf 1098981675319574676) (lf 9076798002144061472918) (lf 1139548160517701820)) (node (node (lf 4228112407) (lf 12885721152) (lf 4228112407) (lf 4228112407)) (lf 106115557187765) (lf 123709890863261) (lf 3473693))) (node (node (node (lf 9740205138888510980100) (lf 3375461) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11745419427) (lf 55531042054213) (lf 7315742765)) (node (node (lf 29139004465171) (lf 14362001415) (lf 29139004465171) (lf 29139004465171)) (lf 8781505959783715651750) (lf 5436416017) (lf 7852564533)) (node (node (lf 84628054252196339615170568) (lf 102266661453876) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 855784546461073558) (lf 15101272279) (lf 1040449)) (node (node (lf 53328528793629) (lf 835651) (lf 53328528793629) (lf 53328528793629)) (lf 103915996946589) (lf 105784551419033653416149022) (lf 3457325))) (node (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 12101460473106039095364) (lf 8523735147)) (node (node (lf 117110136283283) (lf 102264782405656) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 48933972369477) (lf 2023639)) (node (node (lf 10404368998033204142098) (lf 13087719478) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911276715) (lf 14967087323) (lf 3482023)) (node (node (lf 88521223381137) (lf 14228774996) (lf 88521223381137) (lf 88521223381137)) (lf 69823216705591) (lf 106389051217826615441096736) (lf 3440955))))) (node (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 123708011454621) (lf 819279) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117051) (lf 123709890961569)) (node (node (lf 647199) (lf 3359091) (lf 647199) (lf 647199)) (lf 102815948431523) (lf 745551) (lf 139654017663182)) (node (node (lf 117108257235077) (lf 10201194520) (lf 117108257235077) (lf 117108257235077)) (lf 12282405043) (lf 102762974726248130400632852) (lf 2023641)) (node (node (lf 120409073868947) (lf 117659958689846) (lf 120409073868947) (lf 120409073868947)) (lf 7010609527555859234970) (lf 14967070875) (lf 3383707))) (node (node (node (lf 78582687194285503361908741) (lf 3260747) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11476967587) (lf 14362132566) (lf 11476967587) (lf 11476967587)) (lf 9371806279240076607646) (lf 59930162274341)) (node (node (lf 2214731785) (lf 3383707) (lf 2214731785) (lf 2214731785)) (lf 130303739125925) (lf 5436448781) (lf 974931)) (node (node (lf 47832447000599) (lf 10469572636) (lf 47832447000599) (lf 47832447000599)) (lf 93091568025198314593337380) (lf 103367511432038939215151174) (lf 16846250171)) (node (node (lf 103914654638229) (lf 12483084346) (lf 103914654638229) (lf 103914654638229)) (lf 68723570860061) (lf 105181121531399715726917660) (lf 3375385))) (node (node (node (lf 581639) (lf 3277149) (lf 581639) (lf 581639)) (lf 12148056227) (lf 565315) (lf 7181459499)) (node (node (lf 10134659219) (lf 12885426183) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 778319) (lf 2023635)) (node (node (lf 7896026205551422750854) (lf 11543314476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638441930791) (lf 48934106603545) (lf 115457101795695841518534718)) (node (node (lf 10805829783) (lf 1597512) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 139103053652125) (lf 3359011))) (node (node (node (lf 1155085) (lf 3539301) (lf 1155085) (lf 1155085)) (lf 1368229) (lf 117111747289221) (lf 7315693613)) (node (node (lf 29138736029701) (lf 1106020) (lf 29138736029701) (lf 29138736029701)) (lf 4362477585) (lf 6107603027) (lf 16980549845)) (node (node (lf 88520954912905) (lf 12080242740) (lf 88520954912905) (lf 88520954912905)) (lf 9076653868811560468630) (lf 14564368537) (lf 794689)) (node (node (lf 53330676293661) (lf 17047249022) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401632412) (lf 123710025162911) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 123708011454609) (lf 16912449615) (lf 123708011454609) (lf 123708011454609)) (lf 140200686117039) (lf 1013431976446263456)) (node (node (lf 1302673) (lf 3506547) (lf 1302673) (lf 1302673)) (lf 129205167022243) (lf 1679555) (lf 909393)) (node (node (lf 117110136348821) (lf 123155503644696) (lf 117110136348821) (lf 117110136348821)) (lf 12550856883) (lf 121510599237843) (lf 8523849851)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 9224218816401005428890) (lf 53332555817045) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 15033221216) (lf 15235113123) (lf 15235113123)) (lf 35738356162593) (lf 13134604253569890156580)) (node (node (lf 10805715085) (lf 3506559) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488486564) (lf 14027432133) (lf 1007667)) (node (node (lf 84023517438318590189256710) (lf 117658213859356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 93091568025198314593222676) (lf 122610110882003) (lf 114852565098911132447113276)) (node (node (lf 8117414157133615939724) (lf 13087801408) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738221912093) (lf 139103053766869) (lf 3490073))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (lf 12148056197) (lf 1614019) (lf 15906726059)) (node (node (lf 10403111059) (lf 1597575) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 1827023) (lf 1728691)) (node (node (lf 31338296188951) (lf 117659287601196) (lf 31338296188951) (lf 31338296188951)) (lf 93696104730989123407855654) (lf 53332287332425) (lf 1148555360443547838)) (node (node (lf 12819095707) (lf 14228676692) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 1826911) (lf 3211559))) (node (node (node (lf 9887797112474236461060) (lf 3457383) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450149) (lf 56630687899719) (lf 59930162339885)) (node (node (lf 46732801187861) (lf 16912539772) (lf 46732801187861) (lf 46732801187861)) (lf 12953460909) (lf 14430150867) (lf 8523800679)) (node (node (lf 972865490711134344) (lf 123157382692916) (lf 972865490711134344) (lf 972865490711134344)) (lf 35737953542169) (lf 6376104027) (lf 3252619)) (node (node (lf 87046201075363972919820304) (lf 14362001480) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356244535) (lf 8265145767599913156766) (lf 3408183)))) (node (node (node (node (lf 1597603) (lf 3375433) (lf 1597603) (lf 1597603)) (node (lf 8265006124671490523280) (lf 117661971955796) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551866551) (lf 6778806307)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (lf 26941055131685) (lf 1925327) (lf 663601)) (node (node (lf 7822230220957885309074) (lf 139648178307096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12550824083) (lf 9003002018649834406084) (lf 8255135803)) (node (node (lf 85837127663780156267462668) (lf 13087752250) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35738222026797) (lf 68725987057749) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404707) (lf 16912449636) (lf 55528357404707) (lf 55528357404707)) (lf 106115691421857) (lf 61029808136231)) (node (node (lf 14026940553) (lf 10469212167) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488437388) (lf 15906480325) (lf 111830139851395718072385586)) (node (node (lf 100615985504407) (lf 138548935098396) (lf 100615985504407) (lf 100615985504407)) (lf 134702322458773) (lf 8191327264458147414166) (lf 1139548161054703836)) (node (node (lf 4228128799) (lf 116561118134336) (lf 4228128799) (lf 4228128799)) (lf 68723570810925) (lf 139103322218709) (lf 3375389))) (node (node (node (lf 40133852209157) (lf 3440993) (lf 40133852209157) (lf 40133852209157)) (lf 56628540203047) (lf 1613893) (lf 9224444023324234498218)) (node (node (lf 1220629) (lf 1695879) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 5436448841) (lf 8389566549)) (node (node (lf 31338296188937) (lf 138550008840236) (lf 31338296188937) (lf 31338296188937)) (lf 105015642841255) (lf 123709622509781) (lf 1040509)) (node (node (lf 14966841503) (lf 15033983072) (lf 14966841503) (lf 14966841503)) (lf 106115557073053) (lf 69825364451415) (lf 3326251))) (node (node (node (lf 95118293082253) (lf 3441003) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 113263053914246) (lf 130307833036972)) (node (node (lf 117108257235091) (lf 94568200896536) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 14430134419) (lf 7986798647)) (node (node (lf 32437539397651) (lf 139650057355316) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124558541550665754) (lf 6376087579) (lf 3350935)) (node (node (lf 106113677910169) (lf 16912449608) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211743) (lf 53332690051153) (lf 3522871)))) (node (node (node (node (lf 1409359877) (lf 3490121) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 138552693194836) (lf 2886000675) (lf 2886000675)) (lf 140200551833759) (lf 128658095751330)) (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390292645) (lf 1053962173398220994) (lf 958563)) (node (node (lf 30238247673875) (lf 102265050841116) (lf 30238247673875) (lf 30238247673875)) (lf 33538930286629) (lf 9003002017000365523092) (lf 16980598971)) (node (node (lf 103914654638235) (lf 116560715481146) (lf 103914654638235) (lf 103914654638235)) (lf 33539064504349) (lf 68725718556749) (lf 3522833))) (node (node (node (lf 1105927) (lf 3473751) (lf 1105927) (lf 1105927)) (node (lf 55528357404677) (lf 139654889193596) (lf 55528357404677) (lf 55528357404677)) (lf 869299194305052832) (lf 13208400242012120989734)) (node (node (lf 1204243) (lf 12080701492) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 15906480269) (lf 2007251)) (node (node (lf 118209782210711) (lf 102266124582956) (lf 118209782210711) (lf 118209782210711)) (lf 1098977826827436180) (lf 9076798001593970114710) (lf 9335178535360133824700)) (node (node (lf 6375596055) (lf 12885737536) (lf 6375596055) (lf 6375596055)) (lf 106115557187757) (lf 139103322218653) (lf 3490077))) (node (node (node (lf 9731907717) (lf 3391845) (lf 9731907717) (lf 9731907717)) (lf 12282290339) (lf 46734143692805) (lf 68726792478821)) (node (node (lf 46732801122323) (lf 14362402902) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 123159329751244) (lf 7852433461)) (node (node (lf 84628054252200188107210760) (lf 105565196386356) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1107989974220161190) (lf 123709622509721) (lf 8523620417)) (node (node (lf 35736342749209) (lf 1597542) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971885) (lf 105785658228184424664121374) (lf 3522861))) (node (node (node (lf 918820095555379332) (lf 3408241) (lf 918820095555379332) (lf 918820095555379332)) (lf 58827831894059) (lf 12101460469257547055112) (lf 8523735143)) (node (node (lf 86321931657349) (lf 105563317338136) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 51132995625029) (lf 2023607)) (node (node (lf 10404369013426501148690) (lf 12214403126) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015911276699) (lf 14832853203) (lf 3490053)) (node (node (lf 106113677893785) (lf 14362001487) (lf 106113677893785) (lf 106113677893785)) (lf 96114251527134608856825886) (lf 123710025212121) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p2262228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e61d483ad12ad04b609780530106008400f8023000600041b4812d0f461dac3d9817d02f615e42b982fb072a142c59aca9d06592cce593896b0db625c2598c2d3013d05fe374824902fd1ee644f87b8825f0154029812f12092cbe32c858d0e6d2cb6381841f06c12cae25b84b50e6d2b66374817f87be0cea097c12f15b20eac053805500a6020c010801f00460074001800113e605fc4fa4b298e321cda0bfc6130dba18bc43088630ef61df43dd87e703320cb42b982f905f605fc57bcaf702592c9e36e86df14352c3636f8b0c902721ec4094b258e4a0e42590ca7d0c792b6609780a900aa0084011801d0036234c4e3896515621b94524839315b2251c1ef876313ed04be02a8053025e2412567c719159d2c0e361838a9147220c451412f80aa04bc4d847bd84be0c441b1422b90ce1fac195412f8f7a015400d80510142063c4e388d3045625944f5811d014e008400f8023003a27cc4fa86dd0c2618bc43088630ef61df43dd8833148e27c40978b0313da27dc2b386e307b21c2c3618ace948f08342b4816e84570bbc576824b07a22ac459083390456291a591c40d0e061d32590c2ad055e12fc03f412f814e014c0418021003e008c00e800300022c342cc850b073e15e4272812e963f101404f4b1d90c6220c41947bd823a02a405380550042007c011801d00a2006c4d889470f7a25941da8ad896370984587cb0f08122c663648364962f05bc0b681f701ee027c00c826106222c3a56cc9f315b227d23dec8d3138e0c6c3de4b1584be0c441ae4b1390aa17f2588c2cd0392027a587c40906b92c362cc81990f761dec3f28831065a1ad428547c18f0a1f023eec8830fb91ef65588b0d13ee2ab43de89f2961b1ba41ea8a4896170bb404f4b09913e217a524ca49160f091c19d43378d7e293c19b80d48f7b0eec33685a30f7a0a72567c6e7159d2c1639c87410e36298a581c3b90b3a0662580c4e50a111ef60cc87dd11061ef257fc7010a712bf61dc8afb8b461cba57cc62f0c2627d2097c12f02fe2bde3d188990f652bd63ed87e495e71ba4578c3d506792bbe18680f506791f6e44a87da90ab21544174aed85de092c13a4a839506217a575c7e715d31df4431862e95cf0bbc13a4ae58f0e21a431c49cf939e0062571c4e50db61ada556c965155a27b2570c8db13fa027a56fc4f301a92b663098667053a2b643164add938e234c5274adb853a18c456cc7db15af22544304997932e231400c4ac3937a08345164aad8ace2ab255fc6e90dd6287a556c10902d92a9e37f870a845b08b45564a7f83a20622288c6fd0ab21c2a116c22d15861b4c46989c70a22044400c830b156d14461168ac30da6234c4e38a4f068508b611686fb13f22afc3ae89b08667229c43e422d938e2b0c4698a7f0222006408789270212241419980d70da61a8c34d870b0a82158c2ac851113e227bc0f28aa713ee0f541e489b113321d7c4fc87190da208b4569897f07de049c1b6835115ab056c3f6c7ed114e1e9a563c08b09161e5444c882294ff2b1c56186d311a6271c53f897f060e293c19f4ad386be0d8c0e9814294ff2b0c36988d3138e29fc1b68905149e2a04554c6c9067d29fe36986a30d421a6c56986c90d9a29fc3858a810a82158c2ac890513e227bc09383510fda1fd43c3878110fa210429487650ebe173c4fb8aa913f12b4e56188d3138e293c369833e95a316e428d4acf8e721cec3388a62959b158c5604acb8b8a1cea564c7190e712b0e3698abb15862b1e4d88abf87aa2afa561caa713ee2b0c2db8ac58ece27c2561c6d301fa13cc55389f70012271c28f851b0ac627c423584b70e6e1c643af89f8958316dc28d4abf954e27da42cc85b10b1215644f8854957b13bc29d4abb861a03f419e486d912a21b253fc307061229fc4bf47f78f0a1fda55cc85d114b229c4524ab786760cf407e8a4e956b0c1c1b04ab38e3e1b42558c30d06160062557c6dd13e51fc644a87f0907b225441e4aab89e21b42554c74b0e9e0b6c369867915521d9c4f88aab155b27b436d89f2955716dc2b187370c1219642698698955327ac171894707be1ce43388688954f1b544f947eb8f0a1faa552c4ef0a692a8e0ae8aa18fc62a7e44f87a8953b2a1c3f44a9b81ee13cc28d4a998416027a3c4c8870d6d0176045805d0f26225c3c44a9780ee0ada3cec08b0eee1e7254ac3b7152708f41934a918456098a547c1fb041e027a546c56113dd2a2e17d872f06522a2652a88a0950f1e0441a4a8585f60ca2541c89f100d227644f889c9503159c371870a94ff0fbc4cc4a7d90ba29ee453886894f3201453bc8a70fd929d60638362845308a430f4a73912a2022538c199032a01ac0bb81750edf0014045876911321e523b6c0050ede1db2537c62b14db1f9c535c88310c529a627a853e94cf0be41944a65906e202e21987851015298e2d785c1093d2986206841707c9297e44f882e94bb023c048842094b70014245876d1126209252cc5b70e6d295e1ea873894ab1dec3f24a53913e1f8a528c24b067508161e58381056507d610281f5013d293e123824f003129364cc89a5133e11742814a4b844e0a4424dc49b0031292619d833d049e291e07a80188a1b1be4093854b0a55141628286a10a1929162d985c7093d290e12b86810c7529061b4836d11f1) (ReplayFast.packedGroup 6 0x1b0c54047e385f61f8c3fd8329064e038c119823d16d907460e8818c825f1c644fc8719025e28e2412c82509151d0654f882e825f1d0438c86cd0d861aec38588350e660cf419d80d7046604ba41ac6c30d761c2c2a0845d0db61d0438c86cd110e218c3be8833106a035c19e83e11272039448b85690ac228cc515859909ca140a41ac5410db6141441a858d1466104c2cc83e11271221e22e86db0e821c64366888704662b644ac8a3d0cce2e4e3098628910f1c6422e86db0c5e184c51e412f8a82117436d88f313ce196431988630efa20cc28288351466166409789388e831c644f38a1516721c7c4d5871b0e1a1aec4bb82fb0dbe2d943a089f917261504443891706de03ac4e18a3d147211745718a2b0aba28cc5c888630efa1f9c419832d16fe08f42c689590ce62dda5c8ca3d1472184c5c3862f0ce60f64177823316ee12f415b4ae38c26139437a850915c62e4441648878e3228f438c897713f22e4c2b08a2b0ad228cc2a0871f13561b7c17d870d14721bd423784e508ba184c571888711121e1c3bc8817105a20ec23e85030bee149a5c9c6c30d761c2a5c8c8a7110d2dce09d853a8e831c644bb86df13ce285459c87410cb219cc5b98a3912b21f9c11e877d10c62e3c4fc45f98bf2056a5c7c45d0c652db64ac8b6d12712e262a881ed02b5291607787818b322dfa3a0c7190d761c6c38f89ab13ce285459c897716ca28e436f82fb0f0203bc49c8a450e820f8c4ac823d064e1f9c3be886313f211745c3cb8912b11e0638c86bb0e361c7c4d589e7142a2ce44bb8b6514721e0449c8a450e820f8c5c34b8b8c26199c3154b878dbe0bec19487e70efa218c5c54b818c5e1ac428448358a822e1a3c0c6bb0e321c6c38f89ab13ce285459c897716ca1b7c17d83290fd21e0441a8b8114712dfe2a78b7e971b173c2fe4b8b92b21b7c4fc845d1713199c5b14b818d861aec3858541170228cc5c3c55d13f228ac5c2c45d16012e062a08b80970711744fc4b8193f216645bfc45d0a092df62b0870a96f7056c08e836096f315a43854b7787b2104a5b9c71f0e3226ac17d89e7142a2ce438d86bb16e52dd609d836096e719cc5b28a39152625625b6c3e316d92dc6075850896df0f644ac4b6d80fa06c415a817304ee0de25b5c3db03fe104c5b4c4bf03652d9e0b1827496cb28544f38393073e0e7449c8959148a19cc3a0482784be0d7a3b8c48b0ee2209a539c07d056d1ebe42d87ae8fcb0d8c1af811d07da056c2198a730f551dee3f287e70ef61df445088630e5e1aac3154a9983f22a625b1c6290c66184c11e895486870244179842708810ce619c86c106852d86021804506a52d3e2d78b4e96bf16dc2b1852096bb1b7c075832e9073229c41c4b5b861e10041c54b598db20edc1934b578192160c0c44b5584120bd42204b53877a0c2419d48018f3221ec4004b51839602e404f4b4f89e2147a5a6c3d515912d2e1ea873a8a7304e429c4b49881a1d325a3c0b9059e027a5a2c2fb072a0c9a10bc6130c55084e109808f042d2d0e10d82589683139429440ab88fe02ac23e4b3f81d6154c19486b50a112cf63898374967718bc598ca6d064d2c7e0ff820113752c5e4508831912a20c2430c2ef10c11cf637983fd06a11056106844288271cf435d874080a7014c04f8055830210541c54053850a104a000c05500a600044824b0d8cb20a72411c8230915104e20983888f7f1e043df4ac5872e26a2558c70306c12abe20c841b013d29262f287010e9d218612282748fb70a1c1c747a38206171437384ef0a351dde38f8725147d1dae3bb8828866f100c58f419f838a02a61c5838f03922cc200fc2e9013d0006000811d0152029c02a8021003e008c00e805100361e8c3b5818f02020cdc0b4819f138e234c558812e8ed7249c4e388d315621b94524839303261eec3bd8861045a1daa3d1c11d00aa008400f802300a21f6c0c787a3155e15a45624aaf82de08045624aad879e1cea1c8c6b90e75068e1c481a30721293e20b83608fb7000408e80a700aa0284010801f00460074028801b138e27ac4698965124e1f6c4d88a4713e2293c0c987bb0ef61f9458689ed0ace2c5c4bf82f9155e0cb2527c8d313d60e4c1cf83b51332251c1778443087607dc201809e8fb70eac0c987bb13e627d43bd86dd0c262184317400180aa014c0008904825f1b9419e833b01f2293a000c001025e05cc08e80a900aa008400f8023003a014400d8337924e04040b685410636271c4698aad045a2ac42b0833713de0e4c1f083dd13e613944fb89470cda142414e87db10610cde524833706712ce638d871d093d2cde37385c5164f0f6c39d4af9881610e2567c93712722b3c48c4001825e01540298021003e008c02880010f46241257bc43d0f67103c208809e8f47259408e89b1124e07fc0b785410ace15844f689ef0dbe139428488330efa218c3b5caf913e50cce199886882f710041b0412d84c2027a000c12f023a01540298051120a25944938001025a27b4001c567000500060298055120a04bc493811d0042008c028817b02da040c4f98b2713ea00043098aea82f7014c02a8905003e008c2a085670ac227b44f786df09ca0004041ca9d0a11000e081816c800304bc02980830042007c0018001065e0cac1ca82f915ee05ea096c6df0259)) (q (ReplayFast.packedGroup 6 0x26bc00c488392c6006243cc9d3003121de4ef801890eb249400c486f93b6006242dc9e70031213e4a28018908b271c00c484193960062411c9c90031200e46580188933126400c445188a20062222c4450031114e2298018891f123c00c444f889e006222ac45500311dd640187748117213c0454005909e00123e8c8930fa120464498810901b2264411476991321da23c1c8970f05031640680c4815b20340564027901a009a3efc80d0fbd1f0e44a87c29037225440d47a1913e1e823cdc89f0f351e4e44f87928ff7227c3fd477390b61dca415c85b1081207e42d881e8f3f220c3cf479791061e5a40ec88310dd1f2e441881c8af7229c2bd4223914e088a35bc88d0d6d1f2644786b68f8f224435b47c391161ada3d0c8890d6d192643b86488f3f21e4324479b90ea19222bdc8450af512b641584ac84471f1c11147978f96088a3c9c7c90445070e3e181c2818b1e8406240ad8f3e02b2045c79b01151e0e3c9808a8eff1e5c04540278f06009a3b9c77f004d00163b980048eeb1dd40024a71874629c25e5c6f517952e1e36e8b869727010c5c94ae38db62b8a1a1c08f06852e0636d8b80967f1b7c59f4053861e014a567c925159d2f761798bf497b31a6c5ee4b9d889a2e725d0c6db17411dee36a877a96c71b745b1419f8136067a02ec04100b92f562a38c18965b107c596431d8d460c725c7c6db171d2dae2e38b6a94871bdc5214a958daa2a525afc6d917a92a1636c8a84968701045a14b518dc22d7a39ec3010e790966022825884b7011412d45e1898e17822eec4c70bb9177e26385de80b7010402d4475808e11d2239c04708e511c602384708263010c0984acd8dce2b3255ac6ff15692d1e2688b46969f133c5a84abb8dce2d3a0bfc30b02fd1446371851095231bac55d406580920192270c4cb09c1137e26584de8287012c0a141478096051a0a0c04b02810516025814485a30b44548468989a21a22131c04d04c517c626785f089f3114c27c4469889e11a2235c44f08d51a1e268868684531154114461f88aa187a2f9c4cf0be517be26785ee88ef114423b4bbb85aa2f625abc049177506960d28b56984319fc60fc6130c7530762068440983717943054c1989ca049c294438d871a022a3b4c7690009305e02f8274982b018c43047ff901a1ffa3fcc8a70ff12c4605c8b10982722843974c118d6618aa607c13d06c11e2645387888faf0a1c1c4476b8e4e0e22245c48b0ed61f5a606c705027e0d82596c7030bd22cb4605c6cd0e9d30261af8261151d16062c0857d0e9d2c5e58b8328980f12ec25e82b2980b012c02688f30e060d9a601cbe50e9e0984366835e98032f6c04f830f009601341ae4bdb933a2f6a5ffc30f07961c9c145838897fb1c9c325864f0e9a1b241c4487b83120e2a400c5db0bae2b1a3e2c08b0f26225c3e247998122023c213453d899e132c30745378a6e1b1c29e45cd891a12542e643ff87fe2004045438d90f61e621c3c38d0d9a0e1a5fdc5810b060e2a5fcc9a31356174c4d04bf780ee06aa5fac08f041e0d0c1df844297e71394283412d86c20d7c09b812c97e3074c04f4bef8816102404f4bed8e220dd25f5c5e50a6a1b2c3a54be981de23d25f3c2f516152f9638186538ea21d3c26886530d112f8e20e841f013d1d4e03180bc8ea31d4c361875097c30bd404f4bdf89ca14aa5eec6a90d4e2ee25edc8c5013d0c7635a831d0a112f6632a829097af091414382ac97ab0bec1d0832c97a713ac2e8852697a301dc0fe81b2979f049c0ae4bcd823a14aa3c6c8930f192f2e2378bc988fa149c5e3c839102d2f1629d853d09ea17c25e1ca2b0df226425e0c9910dee28f25dfc6dd14712ef6177843a977702cc015816700c92ee61948a9d0a0d2ede22e8a38976b0eb44e14bb381c62ec2414c82909152ec60b08aa106512ebe17d839506512dc636f8b70975b0be41a94bab8d8e145a5d4c5c50a352e9e26d8480974b0d741b082650d720cfa290c3d30671146628c86bf0a412e8e361835e974313942a2845d0a122e7e58e8628973b186430d8a5a94f30db41f78301086629e44514b9b8d5a141a5cbc2f916b12e4e091811f0edd2e4617c832a950b0e845424b6584a60d8a59cc45d17252c5e35a850695a71b5c3978b170a0d2ade2ae870a94c7097c56948a3824e1be41a848638cc628e242fc46f0c7920be17982eb013d1f8e33186288f63228c43147ab912a1eaa3c2c7850f61145638c8515146604bc51087878d861aec3bcc5630e15145638c812f144223cc4f386cd0d7614544bb8ab707aa21a228ac719147228f430989f909b220bc48b8555142a1c6c4f3812f1442298c59c871f13561c3436586bb16ca1b745cb878708ae145428d8559145611bc23e88190ef2217c3f18b91160b0dbc4e145158d861aec28a870a8f0f1c644f38a15025e288435d8a39147a184c38d871f13562ce45b28b97160a0bec4fc8a630d96145c28f855901ae28ac3c3823d173325641ec88698ece270a3c3c46f0dea1b74309877d865a1f843f387870efa21a443186390d1618aa3cac79501152e5e36e871f0e3226ac17d8a150e36279c0978a2114c62ce436586bb0cb219cc25b89590a3e08f406b88350c552e56550816096db11bc54fc6130c7120be38c812f105e2882443c5670a3520d6536832c905f) (ReplayFast.packedGroup 6 0xc1c1af417b861e05ea677c08306552f5651b8bd5131e1bfc518859903ca1544072885513ed2f5651b80e5146207942cc8cef17aa154447789f708ee13645bf883710621e1442b815b0bfa047409385cf0a6e28a25eac55106d62b3c4fb8a3b146e13645bf845d10661f2c23e846f17aa28a2677ca310b3215440728cf5131e27dc51d8a3709b2184c37b86db19de1174678882d10660dac1b68a7b0f9629ac4ba89c1090618a402886670d16255c31d825315d933c62cc80e519e233ba67aca310b32079407287070aa227dc51b885589b233bc42a85fd0b9e1d9c3ad89c1147e33ce2068c0299e3154441b878503ca05840ad883314d620b453d86db141e27844fb845d00b2015c51d86130dee18a4521862f0d162e4c10d863a99df2dfc4fb4ced8b72040c28d47f3903a1fca675c03908d533a627584ed14b51766295852d09da1db42ec428f851e08c22ecc8250bb21dfa673c3d3123d324e342874c99230e4c1d683b10766257449f891f19220944124899719260c3419e4ce58cf218e2671c3d306793386284874102b9337e31486b10a0533061e88cc099bb20ac3fa4ab78dfe2ada66dc95107ae24c266cc91b07ae24ea66bca2f156e289a66ac919186a213a662c93502163312669c91d0216222a580c54716013346183833e999f1f2c4194ccd8a8e2fca665c40d087933265f7843c998f20c456b86330c5208cc358833901ae14221fdc3fb07f21dfa662c93501f221da54bc2f3152d330e2748508998310f422182f30f6532fe08580f9112132f618284e90f4132ee30a8628994b0c040918ca49973209430b876c99230cec19c830d0616324265bc30d111932d61cd83a112bd32ce2738502996323c44f28ac6956310345584caf87a60f4448c4cad861a222a640cc6119022b1a655ca0713b223945634ca989ea1b425a5c6e91695329e33d8638994b0fec1a84c7b98e231ec332880c994710341af4ca18cca196c31388290eea13a406d8508993f284400b800d002a223a64ec71d113327f444c4c2b8e3a1c6c484800d1855326e08e8b649933094c31d4c978e361c746204897912e250264ac2fb1879324e07c8c918216265a615c9090e361c746154c8f89521dc2646c3d507c22482645c307067932261ef83e11231321e22984550da1321640684a98a0e12a428447718ee2211c2d34c838ed21f3a2bdc4e702f2165463f857a9903112c2238508837f077c0df815a98ff139c2b785068f8b03ac5d741ef8f8a07ba63ec44b089a1e2263dcc710c66118c4064c798dfa2ada63bc251067131d6332882498e70f646354c718cb61854315458f89ce163c2834899801a2262637c6790e9931b61f0873a98d7110c21e840b105d319e5178c67144d30fe4da8c3e98d326ec2ae89b898cf13946254c25801a3092632c6fb0dfe2642631c7e9150e2dc2630c0430082057209fc13f0a75317e584881895d32ba44194c5d90ce18ba62dc71d18a131064b48c4098b3192c3444c5786be0d8c0e98c55818e050a629c1ed03c624c2628c983002e003400a888a989f13942a88b890a52313641c87a6827f04fc2f885349897154407285990a0d3126183833a988f03c452d4811859e1a22239c77f102211ca2fcc12709ca15443f087e910721ebc54385f8988b184c31e45f9912617e42834c27801a309a621c3d91851088e13d861b0445306e2ae8c1a984727f41ec8c2f184530b60068c2c9883005c00a800d110530fe00b8015001a222244bc73b0e3a104c3398671136a30bc00b8896985326746144c3d8dbe03ac1944c3b8cce2e3a61cc30b04920cea3d6c7cb0f5930a66178c28986f006461ac30d01f20cf2619c5cf08da14da618c0050faa0a02617c73b08261c6c38e8673001930b600a8017109d30ae00b8015111930a639d84130e361c743398c27802e00544cb4c25802e005443a4c238e76104c38d871d0ce6226600b88989833228c44983ed17eb173c3a74bd58dfa1c2a592c2790edd2c0e33389bc959f1b84372897493cf117c28249db932626a44ae86e113b5278e3fa882b0a55276e1ea89d6872f276c48c8397123d277e37e8a2693b70e641d7893e93af1cec4e9c6c30e152146379834e9047275450188e10edd1e763ce8850888b1114411876e939f0bc41748c00939700ec33a82b693930a1c3b58016938f0be444f8329135f294c3f7458b8e52162a4bec30f082e2c924b1c317062a12624a2c4bb096e147a492c30f082e240e392838891af017c05e48b9877e0bac17988b8919f18543c448cb8d922c0a45cc337013e06041c341878b061ca40c388a7862a0e3a44fc2f906a1061e3948499030e0c5c1c74187830e126244cc0151121225e00a888880a70f2c029489592562b3a0cfc095033d224e37c8bd48033238c00c488f91de223a446c8b51119222e460888a911323244444883917e220a448c8db139d21e646f887890ef23ac43b4875917221d2437c8e710dd216e479885a909f22ec427484591a6211224fc8d7093d208e46a8822900700fc4014451809e1142222c8cd08890b4602682d088ef133423b484191ae210223ac4c508e911ce262847288e313142384475889211d2239c44908e511c62248470893f233c24f4017802e127a006c00d093d005600a849e8033275c00c488f93c60062446c9030031222e4be80189113))) (q (q (ReplayFast.packedGroup 6 0x21744338a7b0fd618e4197867906d62d244bc4a75881e1a224edc11b1342276c2b3899f09ca26643838541094a268c4d289a70c26117426c86f508de11f45e588170b9e2fe453d871919c9276e25289a30dc2265638586fb1a29046e37086fd02362df447e411b8dfa1b844ca8511133e046c32c89a513b625e4333836b127e25741e8824b13371ce4366833a82371bf44ca8511133e266c37084a51346276c4bc836b12ba0f5408d499b8dfa2664288899f0ebe26944d3899b15ae2ce24cdc857133212944d184d90dc21c2c2a0875b135604bc4cd891f03ca16642fe85cf0e9e1d2c2078c589337267446283db0e7616cc2e38c43184e1ecc325874c932b1bf425289a30ebe26744628995133626944cc89a70a22267c4ed897914ea34bc48f8c430eb626ac57b87b3161534be37b845d0c26155407281e50b322dfc4168837106629ec3c28a6b148605840ad862900b2015c5c9868b04aa18ea53ac75f07aa0f6c1ec895d123e24fc17c80eb0b3208f41958a9d16fd276e4d2899908ba269c30984a513461b843af89db14ea257469783db07b2247c49f8599047a2ba45bf4d2f8dc2276c4d2899908ba269c30984a513461d7c4ce88c51992247c2cc8b7f106629ac314865902371d6c56489aa822f045c004811a9993310c6648bef161707cc585843a9887080c578c2f5088529d61ea8c49060e322c1338a7515e1276e06b80eb12ba0f5464548c38b32190e27285070a4e176e52f883a894b1b844d28c791342276c4cf89991186269437084a50bb6190c333893e8c87267462183d90b7616ac32187389a5b20ac3f445db933a1c7438d8c270b76176c20986e1134a19644ed899f18f2318c4d048c39186269a2edc6c313b6267c25286e107aa0f6c4ae891f01de31e438589a10ad223f44cc85db1349276e37084a50ac62a9c4bc872b085216dc4ed8d2b11fa0dac17c8c430ebe1c2c3c386c70e6e1cec28b8acd0cb20e4c22b80d7065226943f38a6b16c534ae2db85630dc2083454086110f0e1b1c39b8517159a12cc6754d2985b61a22341c0eb138d129625286590dc231e44d08683133e2694631c9a71332230e30984e50ebe1514461845d0b1a293631489d3963a140a461c54508de1bd4272875f0c2611745d0862910ba219441c881f0a56149c23e847f0b9e134c0a586090ad223f2341c4a50dc2158c2db870b0d8e145c56684b719d5190e3388c26894b1b84252899f0ac616dc4e98736894b318c37089a50ebe267463c89a109ca129438585410ad223f44cc845d149a1cdc366871d025e1c6c61384a10c8614245b880d7067e2572321c45d0dc231e44d084e50ebe230c4ca899b134e20cc53587cb105a29ec41c86f10c2611bc31485270c7202ac3218683100129364cc86e118f226844d285bf123e03942edc68d134d12963708c79134213944d2875f133a230c4ca899b0d861bb437d87371356269c2c685bb0b56184c5268c27133220b4419864108ba1514237883914f61f2c53586290a4e18e423e80ab0bae176c34184a5158d1d063a0815a9a4f1e243f04c638dc2349c4c98d2b0e6e1b0c1198393134a1b8463c870b134215042b484e511fa266422e8d29123e0f844ae836f18c534a663c89a109ca1d7c69480e50a1134ae11986e1134a163463c89a11a52293627284fb0ebe26642a28a4c9a531d7c4198a6b134e184c317845d1331349e4ce873908261c7438d85bb184d318e6318b5c9a4b1ce4209871b1a21348e2948c4d02b5345e1858a628ebf1d7c36989a50daa1b7436d89a912ba267c07e811115e2265c185833b07aa264c6918d250ac6345a692c6d30e15348e37d875d135534464ce85af1a21348637d87190da1347e0f2815a8ebf1d7c4cf86db1349347641588709a3716dc39d4d198c961ce23afc9a50dba2574369875f0d9e13cc19f8af1849e091c4cb475f934a1b744ae86d513521b4c4ce88c50ebe2aec28f85c1184e34644c98af107aa0c341858339049e126a68cc9a50daa26a45668d178ece268a68ac75b13551d7e4d286d513522b344d186dd12ba1b4c4d3851113423454366871915e226ac3af89929a2b266422b89a30a4615244d0846f13461a8434f869b09b22f2c23e85cf17f2205c37d8a7b19cb33943a54d138d9e146a688c5c1184d343e1d6839b12b932461cd8c909a1b2a741944d0b94ee0d3a684c6fd0ab22a92683c2d705b21d32012c6bf0a69008e073802302c21ea45298a5f065600945b84cef8dba090419540238042008c67747d799fa223c18a87d699fb0c5c0c1838a97d7228c66e889295571b8c5554bd591de283c4f088ed01ca2f544fb8a3b08ee28dc2a986130db611743468a290aba1bf45f58d03147e33fc2e785e719fa14ec08e8c790d822b3c68289c11a0e297c58485090a0a2e043148571047209046504d07823a1bbc0a48a0f13c223b443587a9115218ec1298d07131e05045218255017e0dac0ad815d014e076c02b876e9a0f0d7c1f684010e8e1c4c4d44d058aa603940f1836f0756056c59f87a8981330242204cff8dfa157467f4d038dfa1574680c5e519ff14d467ec6bf18f133ee0e9814097d719e433f8beb147d1a3622e86db0c26154c37a846f17422c04416883314f61f2c31c868d08f933e61258309078a0cea67bc24b18912cfe5298a5f167d33d601b811499e3) (ReplayFast.packedGroup 6 0x194c564873b088610ec25d86071c251a2e38c89130df61c2c2a08911121222d4345890f0ece23fc3498e110ca62b2439d8443087612ec709c1c9080e1ecc2068c431c2629d433b8d310631384e25d86fb093a192c2e5874b0a2217ba708c90f09b21c6430986fb07aa0f6c1ec83c311f223d447b811b0dba08f417d821710ba219c53d87eb065a035c6cb8511121a1bd42378c5f0c72115c33c8abb1c1f1d343a581d70bdd1a4e32c86670e720f6447b468b8c2615042b18c791216243422e86f508de382c34586931851382e22e86db0c26382c59c4e0d8df6244448986130e16150448286d50cc61d84487856318f2242c486845d16721bd42378e0b90ba317c53d868f0c7138262798e070d9e0cfa703c247049e114a25ac51d0a3612d42354db99b7225d2702c00f000e00446d84e03809601341b14e01874e24826ffc30d01f20cfa6fec98f06da27026fdc9b106da25fa6fcc261083a0d7a6fbc62f01ae08cc19f4df593620dbc4b24a638622298a413c311104d07364b7836f1375033e06781cc9b87370c4b54df392e60dbc4df4df192e20dbc4de4cb78dca0ce419e8247049e32da6f7c247049e216a583c30b160d37b60858de29bd719dc6f4c49d0b95379e2c68599191a1cea6f2c86f01f224ca6f0c71f06120f241c54cd38dca24741f0888b986a3784185888b19a6378e12783389bc3247461a833b067a091c6694ddf8b1a1664636891c9bbb163439d4ddb9a2e223a6ecc9b905c6253a6ebc9b705c625326eac9bf05c625526e9c9bd05c6254a6e8c311062622226e7c97706d626426e6c6d90daa25c26e5cc6506d625da6e4c9c306da26426e3c98506d625aa6e2c96f06d626226e1c36f136d3706206835f088209846bd4dbf8daa198c10b4dbd948223ea610c6ef18412c1658289769b771b845678db986de27026dbc9b906de25b26dac98706d625b26d9c3dd067136866d08da312f536861b78da09b63220c1b788889b5f1344267874a9b5b027c3d9844103961d3a6d5c211088136a618083fd06a936966d28da71432152c50b4da78aa2151c5114da59216243c2a1890c9b47257c1b588fe9b4329044ad4d9f8dc61b944b54d018a82241423b8d091a02242c2a7890e839b07340a140e781ce015c0b04ac18aae2b026cec5e30e461d3a6cdc5a31999366651987571461365e07780e31215309651c89f9144229144bb4b19925630921aecb1906b931b63748c6c9b2b1c7c3948c9e9b2726ac1d3893899530b4c16b823094d31c8c3808ca889330e8c1bb4451893221e4228804b0e0229a218cc01706312ee636f8bb886330054006849f0632321a6c8c5091b1f1ac43144d8d87da227a6c5c25304e932e630a8cb89b130bd41768bef013e04dc1b24d8787b2105617784149b0b04dc0b741c782e2071c0b64d838dce16dc6c0c51b0a2e035c22b8aeb065d29663738a58857f17943808534857b0afc15e863a9aff0c9c359862e9afb08e43b64d7b840607cc04f4d79881a1c0c21e843b18162d1a53ac57d0b0229d43a54d3b88de317a698c6e505de330412583d106760ce421d830b16ae103c131827498c709d416882ac93431b8c27785590a35231623b8d028237046c4d48d3b023626a44628d3108ee26943ab89ab0df6340c4d08c63133e1de637187788ca70bd417686fb0f6610f45a786529aef081c2214aa38a8e049c17c80eb154630f26bac40f151d2b4609387850fee057c0db88a28b7316e456882070a2e18440868d73895e11aa6b8c4570a2d354e3728d529adb1bdc093854d08de35b429586b50d620d4c6b7c7f30c7935b637b8843107e1fdc40e83530d6618f229bc5e50a6a14dc36584f70282074c3a74d6b8d6a14aa6b4c6f7024e11bc5ef4d6781b603a43b44d6581b21db26b1c1030a31358641c8bde98bf18a462f847c9abf1b9437d8b789abb297c2814d5b88ba2f226acc6c71501355e37d8a809aab07540a34d538df61c2a2e8c5d50ba22b1a6a8c81d1065353e53d8d4d8b9e33926a5c46f0a55352637f8a809a8f1d4439185ee9a8b17bc6a1c49d0d112aae30f8aaa9a831c8439185ef0d121d42605c1c70396302a692c20303e62fbc6924d3f881a1d3c69ec53306c134ee3b089a29a7310345a4835f193319e464c4d3781ae05c2671c30719c534d65e3847e999f333c2414d3388de1202698c11b1a6226a254fc6ef0cfe2a7a5b6c6f10cfe2db2698c6631349302e60583609a3b34742964d2f8f8e1e243f5882d11360cb428586270e5d3496417843a95ab2b5444f4d158a7614d40ea80c702812f1608289968f1f14dc29d8bc50d9e075c606478384962b62037c7830f1e01ba688c16f02e2031c0a34b6585ee2d9263ac4e50a4d30a623e863914f6205a5fcc65b18e92f2e277851696171ac431c4af7820e1474017816c894b0be407585f91879046e25289a302361d9c4c949db8b9e1d2a4cac71d0b5e1cea3afcc29127d046e08d86e10ebe276c69284a513462654383875b1356145439d85af1a22192c3a5874d082217ba199c3330c7126564ca89a293b7046c4d084a51346276c47e854b0dc2267c27289a5133215ac4d3870b09b2117437d8bf917951d7e4d384a515ee1c643af4af79a2a268a3afc11b13421bd44ed88fd07b6247c1ea895d01c60f6449f83930ebe1bec4d28999047a199c309846f0c56)) (q (ReplayFast.packedGroup 6 0x14342968a4302b2095427685d501c21dba0c5c6fb048e093c19a8331111e2b7c0c5849d0e462aaa69ec2f508862c1c54880b304c6223c12782749a330f4c6214c138df61c2c2a087191b5e304c349873b0e720124026808d11a62304475858d0cb212ec1b588bf15da19dc24e864b0e96173c2ff85ef11c6156426c8ae10db611747088cc710ca215c40f85fd02ae120a609c7190df61c2c2a0839307b60f641ea8c131b8a34641b5896512e6246c26c86130dee34f40a6815501ca25ac2888db508de34766998817107229ec68e4d3d86d624ec3338dc503ca25cc37b861312ce22f44b087190df61c2c2a08d3d1c2225ac2888db508de350443886390cf21d2c2f78491093a16bc33b87369a83049c23786670dee13643d7881f1056056423e850d0a5a015c22d86a10b9e085c3a582370d1219046744d3d8dee184c1b586fb0e16150442e8865107229ec543878112d614446da846f024e347631c852d13b719e44ed4d1992b6263448e893d0dba0bec0718cdf8cce08f441a82169827158c63c8dc71b6a304c1b580eb197725fc346898c982725945a4c97312362156072868c86670c7c23486fb0e160c8419982ed0876110442a871907b61d3c3028b4890ab0bb421d86fb0e160c844c7836b12ea0f4c5a489370ac62f5450f43338df6215438585410e860ccc38685150eee1c8439188ed141e278450889f71476263c08d8689193e184c37b836b06021d4425089750b9e34c44ab8667182628a4237812717c214b433d8681108620ec41f88390ffe2c243e5881d10a6384431e8a1f068e1e1c51885ef09b206d40e58481087a01640ab8393158e17f42b983769827284437d8c130e150cce37d88550e1615046d7874f0e9a173c33c868909261274325833313ee28ec4c7861317c228a4609c5590bda287c04f8bd505ea24dc6bd844097c31bdc23781271a3a18e2199c6fb1b5e1c2c349873707b60f641ea85ff0b96371428885ef1b6a023c6d682df17c20dac4bf898d127a136430986f506652f864b2897312b624ec26c86130dee0cce237866706661a6242ac097118223bc1b58719117e1d341ea8d190d1111a637d840d08d2012c026836488d3103437d870b18262f942678be108d235ec42a84409827103404c8b1b1bf21b34189874f0a66050a5f0c6fb0e1631e45f08099163637e4604c31302852f862068be5099e18142f48be1183911a62068b4917ca133c2344b49812202641768daa88d310345f2846910ab0bd4135809f03aa0d72234c40d17ca1bec38584411816027c05784690d9a34f46a044698df610342208c0b08762f943858b490d12124c24e864b0caa17bc2ac85330b962ad41b083650e6e0c3c13382b107d10c7e19086fb0d821aec37186e11b5e11a418f8acf11de36ec4fb8a1f06d603ac2a9898f1bf210343a7836103aa027c17a8441181237040ec8a31126e166442a44698df61aec6d786e50dc61b0419088e71be225c41b5898b1bf210345a4874f104e0d841af81d5013e1a2417a8493093a11046048dc108d217bc05780b3022e04f424d826700790c7e37d86bb1b5e1b943608321063e234c4b28df506d625fc6fc840d0e9e0d840ea809f05ea3024602c76113e10c7e37d86bb1b5e1b9437186c106420c7c46d8dc31b8e37e4206874f06c2075457082f518121d8450c431f8df61aec6d786e506420c7c45f8c051826194c21d8443081a103c54787611b89304e372831f1825301618f83210dca3014609c76312bd30163b086630aa6117460283930dca1b4c4b78c131236081c1e0811b0e2232dc2c6859f0b26306c4b68cbb0d1a25ca65dc6e512ce22f44b0845d0aa61b4c0aa80db01d232ec432881f08fe11bc4b94cbb88ba2e3c65d823714b532de39788a110622b5c66f4c138aa6117437280e50b4614144198a6b1c2225ca602c3930dca1b4c49d8cd9077e03942d1811b0a0a1c444188c12863f117419085530cc61b04369874306de0dac65b88a11c1a38445c78629063e08f4355872f0ec2168c4df8e1519b638742068c051c35387648e83d71279386e37d86bb1b5e1b046fc840d151e110470cc26b06bd385637d86bb1b5e1b9470c4e0d864203ac1b5836f0df61aec6d786e50da6219c43287eb150e2c0418e85050b1a165c2d18e151c1a385c70cce190876110c206840f1b8a23045474e1985de22ec3294e17876e385a706c6d30726383470bc23d0659385637d86bb1b5e1b943608321137636847028db7124237e40fa8c1a9c1b336c6808d399a0611de02784769a0324bc1eb894e86430c8437186e1122a34e468088fa996f11744188ad7196e3642680c90b116a244c23b86f7122224143318761121e34046818e0b08de243269cc3210dc2245437d89110da61b0435d86e30cc6241448588b5122611dc3098b3910ba29ec7068d391c271d8c47f4e0d8dea24343b08d03121d01ce03981aa9aeb194c21d8d750885340648288b50df6151448685e51a0133963b18914996f0c8c5c7468b8ec22452190c911120a242445a89130d160e4c1908cb7121e1d9c3b088ff0d26245265bc6130df61c2c2b18c79121624345d08ce50cc62452190c39301ae0c8465b88f88d172414706868b1229384636d8b3899cb11bc37a84e508ba1b6c38c86130a822e842848659105a1cdc53d85ff19c91a4e38c86fb0e16) (q (ReplayFast.packedGroup 6 0x11a43b189b888d3198c37d870b0a8220843b189be84db26fc1b6898c82a700c437d831f0e161504190846902a6198c136856318f2215c3498adb11b635d450689fd1042280246dc8eb11b6208446f4adb93d6234c6ba48579b8e36d442b882112fe0dac4b2485792e60dac4c648219c221bd4346846f10ba05346b046938726198c36a83d107a60ef408d87110d261a5c497891d126a24b4093846f09ca1bd4180861315751a5e38886630daa208439785a3130a285c4a68a1d139a23644fd86969043198c36a88a11042261450b894d143a273446c89fb10ad208656b883108ba03946c8469393da27bc0e6892684db1bec3858153180a1bec3858761140a37144c48a2f11c634c44a8826d0236208449883d318861a4a136c3bd080e09b2410c3bb11c2280c4ea86630daa150438886971446156450c845d0b4632da34bc3010e220eec30986f70cc61b54093846f10ae1cbc2d28abb0f261a5c410864919d11a5e230823f00d6317c34b8ada8f270c0430986f704aa09ec11b863d0f2621aa55dc52b0f9320ac3e446498cf609f4324482190da20843e1485788de0c0438886130dee198c36a889b114229ec3c48ad70c7a18e46df862904aa19ec11f845b19d120866538ce88d271ecc136c65308750566221843b081e35ea0a9c8e71412262c1b589711a62254c33481590ca6110c21d840f151e054a0acc54107260f4c1de893302361c440ac8a250ec228b42b18a1b039b13942d180e515a505662ae81538ec228b2018c31f0642054c4738a09146e00c4234869313160f541b5897080631bec0a98a37063e1c2c1908df1137a0db44c580310aba1564136821282a71bec18f870b0a820c840ac8821039a36846fd815302ae2c4c4df897b0dea11bc09388571376158c1b2845d0d1a2f7c0aa8d3490af26fc23786f50c261c642a085f509b215ac42b8abb16861d3c3a5867905b618e4344886b10e2192c5848739137e26cc46389ad0e320f7c646894103ca35025a1c5cf0bde2f840eb8c6e9627054c0ab86fb0e160db44c68cd310aa26142b1876714c12aee248849d0b5e1cec39b83df0ced215e23786f5029a055468e415793720db44c341538e321bec38585410aba156410985cf06ca29840a98ddf06da379a0a9c4d902a605540ab8b1316fd054e26c845d0c06120c0a9881b10ae17f2530c98906da26ea301c45d09b2333c5bf4365930a0db44db42138e321d3c3a582db06c9073638c831f0df61c2c1908213039a0c1c0188df90aba1564136874b06cb1a24249849d0c961cdc39c83e10b9509b637d870b0ab2157418387190a6617ac29783630da2097c133861f1892124c32683e10b961cda0e6c7190df61c2c2a08df51be636dc309855d0ab207345998dc309b21174136848302aa055c1b286591c22219c43287eb150e1e042848b7f0d6a163439d87670adb0e4c4af8921065a08f41f1894086cb117426c87190e6e1ce42c68b7f106620c453588570c5217f433385cf0ece1d3c3a58941083a1a241f182a9892637a2136c45d1032297c58486290cb21cdc2c68b7f01d61d9c4af42138e321bec18f870b0a820c8429180311bea37cc30986f508de084c2e7836504da07342b580d709b2144c39d873707261964154852d0a4e010c55d86a10896205c40c8c5f14f62c2422d84610c7218f410b84c90cf6086c67442a9839a136423786f50c26148c1a286fb108620fc3f587cb103a34cc23e86390c7a111c22d8679099219ec34082530e9a0aa43b384170bde257c08d856d0dba0bec196880d0f9e2d0a109c321063e148c0188df51be611bc37a86131c0a1bec38c8daf0e1615043a7874b083a2f8c33c86890c72124c328864b10d621c439b873914be207c41586030da20c44189849b00be2aec5ef8dc30ac6171426f8a6104260bc403a80bc957715040a8814d1a661a3426c8dc30ac60732301c58d0a82138c287852b1666370c0a6850684db0c8418f8523006237d46f9846f0dea184c38c86fb0e1615042e78365039a136413682530c7a21c440f882b1a660544296426d8e320aa413643658b9e11bc37a85410ac617fc6e1873709ca1964293818b1c2109b62b5826d0bdd0aa620f81d506c909b6248849d0b5e2aec39d873708d619dc154824d01a300bc13a40318df61c646d7870b060e1e0c018833d067e0f84133826f048e093c138835f06c6107c025814317c60344368861f0926127432880810e96180c2f740318df60c1c6fc87191b5e1c2c609841f18aa0d8c026825f04da09ac5f18d19190e0444018856b0c061d2c344849d0ca213e436846038c0a180c05e4d198e3203f4066856b0da2187c328864d0e9617fc39b4c138df60c1c6fc8ab515bf2f940ea8c549043056437d831f0e160c844fb8a3b1b7227046fe86fb104228a42ae8aab8ece28c2410c30715560cfc133824b06c6255c08e88209557148c47780d70d1a287c07e81111bb5208623786f50a82199c3b38a310ac6287c199ce1117be062e415886482b31bec18f870b0a820c84234833307da103c20884070236304c4768a0f13c223bc50889f71476263c3d9861306d60c0405082f512ea346449b8bd5143e14442b18a29146211bc0938d3d02b201443b7814504a6062c13a476f8dee35bc1aa415983ca1364093846f0dee34cc40b882114ee20e453d878506aa) (ReplayFast.packedGroup 6 0x1bec37e8a2b017e0a0c3c68917024e28f451c86ff0dda26ac1808bed01ae043c07d89771b9e216c36e81671ada08644e1825304ae36044308959047a0e742ec4d8184e62d5c032879908812fb636386b90e0e12d2554cacb147d1e3636386b90ace040c25a45d992ee1b742378613142623c44f280d702060cb448b87e10fd21f9c0938dcf0a9a20e43d78a6b02ba085c6dd8059051f198433785d885071bec4fc41a38d861b240d14167872a059a0f3c6b91551059e1f789c6817f319437d81e712ee0be449c8283017e28cc37e8a2b147a1bfc3768167122e049c6e781e501c636b44fc416782ce0a3a144cdcf1b05059e63286fb03ce25dc17c8939050602fc51986fd145628f437680d702ce0a241b48dcb1386245c07b885b13f228e4237854909b21b7419687e10fd21f9c53d881f14d631142408a6104a60144430895882cf1bec0f3897702ce256411e8a3882cf1bec0f382891b96245c07b885b0ace31944bb8369138608cc17c8939050602fc51986fd145627e42a484d902ce28e437d8a3d017e28cc37e8a2b0a9211bc37686c30d8e1ae4309863d10e2207c2d484570a2e1d8451f85af0b820f646d083478ce21ce20b3c6fb147a1bf451582ef13f211bc63286c90d8a094c1a38275046201440b38277050e120422189ab102e0f643fc8bed147d0a2606b8c650df6079c4bb82f912720a0c05f8a330dfa28ac51e8a1311e2279437f86ed0d8e1ae414483290fc21fa43f38a7b0f5e1efc40f885914d628e43098d811b06245c2b380f70a2e16344fc84d908de15245218d3308fa18e43c6845b0cf606642fe80a30ba1360e093854b1a3d360637d8a3d127202fc519828301ae31940f3897705f20a2419487e9103e1bf4515845713f234ae23785490b53136423e42898df62efa0f3c2890df624e414180bf14661bf45158c650b5228fc1ef83d5079225644e189ab03ce1c1c1718a79122e042436386b9096916a637d80bf0ec228ca147c6c70d72159c25a42899b721ae458342838df60e4c1448977050636ba144c3930df61b0c35c83b9076a28fc4ac873b0e7219c42d785c11b410a0e1c986fb0d861ae4364833d06760924113895907760ebc1d18a3f1386046c39d838f071210140d240bf8df61ae405f828312ee0a241c98b068513158c37d86c30d8e1ae451c8289147e16dc39b8517096e11aa144c6fb18ca1bf451586b90d92091c19f8109122e049c51e8a15142623c44f289f90a9a11bc36a82190ac61bb436386b90d921b14331828908ae116c23085170b1a360c3208ce90a5620ec41f889d103a1cbc622871104a60a3c08d42898cc611bc36a86130c52317c42e868f16150a0e18d80bf0026158c37d89390d8e1ae425a811305060eac1dc89c31a5628fa141c6fb0026158c63286fd0dfe0a0c1b489c3041a0a242d485b51532138430785f303aa075c523827308812a660478063028e05ba144c6c70d72145c6b9861085071b1c2b186b9096a035c37d8a3d147227e437e8a2b08de1b743098c6505f223cc50a86ed0d921b1419487e10fce29ec5358c450c72094c33c8d81046608f4118895905060a246c1851708d612bc54c86109b0716a42da80169b031b7450a86c30d8e1ae43628d810c56360c2d485b50cb228fc00b86570cda0a244ac4dbb8dba1184120862e8f1b07640a48051014e05bc0a381b50efe1e3402d8461004218ba05fc5630df624e437e8a2b147a284c47889e518ca1bfc37686c70d72216c05f8a391b7636f44bb82f90dba27e425a80d701ee245c0938dcf1ada36b42a6832904ae09540f081db0fd21dfc3d7876d00ae05726dec6fb10b6158c36386b901fa12d26ddc6fb0d861ae41c98dbb12ee0ee468d8a3e9b770e4c6dcc6fb1b5f2a4442d4dad88de15340ad87a70f5220e4529852b1b571a841944da1942a005c00a885a99db1b1c35c8cec9aeb1b8451f4d718dca130661a8b071bda216a152c075001200ec01682a5053e0a9c1c580bd098206840c4432f88060e3c1138290864b0c94351832e9197232c1c78403052135be2378b0b907229ec585852a9ac311742844d4188020c3c1af4c17849a305a69ec705019d34d61df811a977b100438f8bbc981b2fbc606809e999f333c2814bbd87860c3c5ad80cf06c12e2e1ed85c70825298636e823d1715236e1ed8cc890430f645de4365892215f44d08ceb0a2d09b621d843d05da35ea0abc03110ae37ec6e486e504da20840ab875b14c1055e33f86ef18f2055c5b6846f10d621c4584881f1056236c1b28d3d0ac61c2c69a86c71ae134f62db87571bf934d6237854d0c2630a423f84d302a214b429585cf0d42182431485b70cc637f246dc54d0db6117446d4d1d81ca1e0268ccb1d171d298e0098a6299a713dc09e853e98df0f2c0c181b090bf184c42f4c1388b6118452d4c058c26117436d8d69031618ba5a1c45d0db618ba589c46f08ba1b6c30988db0c792b6e1b181d306bd236e435887114be20ac580814d17bd215e6d08dbd11fd20864de836d1315054e0a98914863f297c3c0415386d6263a018c03102a60c7c3b189bc864324cc0858de4863f054c01886fb063e1c2c190855d08d10c8601881530df60c7c38583210ac611a2349c725082e1d32234c7610ec626ea190c03102a60c843b189b086430c8418f8153006211a43b189b688d3))))) (q (q (q (ReplayFast.packedGroup 6 0x29b41924da18e32365639c84bb0e7521461fe88509b230c2419e4d8d8b5e170462847db8796061439489630fb53606075850691171b940c7888a9207101c4814d7188060e1a6b4c5bf025e1cea62dcc5b0e75357623b853e9aa301ec15b4cad861632b25f8c66d16bf117465b48a78e4e229a544c7110db22d7c544872e8f4b0a14156476b8e5206141c542cd8c9e1daa05ac049088610f416680b517e104c61c687a5026134be3718563154d1fb63f683509a4b30d45838ded111d2a961f683ef0e9e1c9408d414189de2a9468a81d5096a00240a04d2187960e2a68bc185036133b62cc80ef09ca150c5dc458b830a162a674c5150dce16bc39b4ce180c605a2141c6f50505272e23389ca834701640d148cb8d86232a589c6f51625180e2a7860294eb1c8c53a468386d61a0a252c36b094932c60088cb098171c0c60547c586de1f12560c4ef1581328639287210e461f1a312c6251941336636b8d2e99af1bd46d64cd38e063702109c6e9042532de36b8cb68adb32342b64cc78db6331a63dc6db18f5272e01a89ca851f1bd414741a38aaa068a465c6c911952c4e2a68b129827111c6094be18a9a2f8265fc6db1b2129d624e8a7495ab0f5c692480386d62b522e8c4c70ba11a0e36f868280471b7c0114801898e20022bdc7170af51116401844482cf0da40b34b0b8dea2c2a602c54d1809129636f84a49963004c68b47d787961f5a657c44b19d1329e4ef8cd698cb284c658413f8e0a04fa4e4c315139130b636c8e1694c700445314aa386d62a8a613c5451ad1302e20f8c0a8f8b1b7c3e242238606088a60bc2f1182d2fb63798da895831b9c5604bb78e0637e20abc14902ad2dce3828b72970f1b945bc4b398dc2348254bc3d7152d067e047819e95ef15946764a419482368a56cc70519a52aa63728cf8952b1b94668499d995e336244fc10f197d21863728c48902b252c61647c7933a309a3d6c7271b291e361e581b3035a01ec0c1885a8a1328540068da08383139c2748775102a20a42388ca6817f0f4c6b8401b98ca02fc0e086fb0036288437e8a2b0a8e28f451c8c0513f10c8e45187f70f8d070637d81c112ee08cc19141c1817e1bec00d8a210dfa28ac51e8c650dda284c0e08bb713f10706075836b0dbe0be42a3812709ca33845b88021105a20dc53b88390f0a228c1a988931ad2056c12b81c1014e017205fc6fb122e006c510850912ee1b7c37e8a2b147a284c47889e518ca1bb438389f9147211bc2a28613051e117411e82410472256405f8a3f10c62ce45d08c5f10ba0a0c06f84dd14f604ac3b68a430efd02fe37d801b1442117437e8a2b0a8a14244bb86df017e139451e878d07b20f8c1e689c3127226ac0778083175d1e3622e86c30d721ce439d86590b1a274c59c45098df6245c00d8a210dfa28ac51e86ed0e0e14241198a39051e27e2284c6fb06471bf4515801b144228f435c86c9067e035c19144db8c261b6c272846f0a8a117431e84819aa21422191ca3913f2184c5d086670cc6256456c8a3e851f151423784e50db6184c22e862f10ba219441c881f150e14ac23f8509023a014406b816c85131e2442e40bf8df602fc4fc41eb849e0cfa05fc6fb017e25dc37d86fd1456006c510854509ca28f463286ed0d721b2451c86db0c2611740f5882d10ba37dc28440bf8df627e437d8c650036288436f86fd1456139451e86ed0a8a02fc51c861303d620b442e8509064618ba0f5c46f107229ec29583491889074e6ae8818817f1bec00d8bb71441006e37d80bf03a6006c6e5891703cf159c0f3401b8e0e006a0d1c4db03d612043d6815e80371bec51c81d312ee1b7405f801b0dfa28ac51e8c650dfe1bb436386b903ce245c09381a301ae043401c89390a2e0a3c53b8839113e27e40938a1311e22794237854d1ada095c12a852d0a56070427584ed0ed221243ca85df09b6016414487ad09010a3e4bb82f90f4e1f84144832914660ee42db8a3e83471bec05f81e7122e1b1c35c851d0a36115c01789f90df628f463286fd145628e46b6825504a6153409381d312ee1b7417c81a30c2602fc00d8a1311e2279437686c30d8e1ae413a8283170e18a417786590cc6270c51f85c5159a1ce449c8c530726038c6d6428388de217443288391ade207c295867b08fa135c67441e780121bf437f86c70d72041c0308af7038f071c0a341d3834602fc08881e6834702fc1278c650df61bf451586c7017e00ec35c80370a3a159c48b8127147a28e44fc8563146608cc50988f113ca1bfc37689771b9e0be46b6825704aa09344ac8a95051e038c49c414585160e3a05fc0bf0df628e43c6891710c20a0c11981a3028a256454a83c71ae1051637e86ff0df61b0c36386c9048a0f2c42d818319fa03540e98144952b1bec51e8c650dfe373c4bb86dd05f21b0c35c85d9064e2a541c98aa88bb31f9c5358a60851f1b742a6846f0c260cac3f087e90fce20e43d78a6b02b6085c6dd81eb051d068e141823310c2319437d86fd145602fc3c68917024e28e437f86ed01ae043c07d89771b9e216c17c86dd0656089c3f081a314ee3632141c8610df602fc141878d122e28f451c86fd1456319437f86ed0d861ae436486c517da043c07d89771b9e216c17c8d6d0432094c12b8231050e256411e85d907260edc554486198ca) (ReplayFast.packedGroup 6 0x1fac61e44cb8aa2125e2a989f0892b00a422e8b9e891b1bbc3788511144d0df62d682a389ea162a143ca9d1879090e2a0858d0d4e1aa42b1855d0b7e285c49780eb07562ee20c4ca310aba28a20b1ca1d126a03ac2a983ab17b1035651389a11439027650f89370b8616c464f409b8b8a16bc2e08b1881270c3c1b1402988ba2dc2012c755004a1d744da4025804a024c0148a0081271d54049853d1c09024e1218a11141a1d5426584cf121228244f5875b140a37c4495885513fa1e1c52c406596122982012c2431422125c2468025104219da012c659004a28343aa8743013a026c21386ff141227ac0148a010eb62db4502886b0ef22c241be40298eaa33fc70240258052009442e80930486284424687ad12961a5c2878e0d0312002403f86c700520f0c3e6898312d219645068497141219dc30986dd042e0bbc4108233088609d46e08b5700ca0e040b180d48313090c50886e1091a1eb44a5850f1c1a1b1c014828707861f344c18659141a125404d8497108206241c788cb054e0a8c221827514121c1c5ab802f13d614741be450f80520a1c1218a11091a1eb44a586590dc20f0c39d8a0d092e1c2c504861f0da227ac287837d9c2227f2014c24314220f0c3e68983091a1eb44a58497062a0c5c420867705de2084126827506fa00a4156402594f6090c50886e107861f344c1848d0f5a252c34b89690e76163424b84cb099e0a1c0128841142a37c42e28e0d140a27f438586df141219dc2a08ca105de09344f584e304ea136422e8051199d00961438a7b0486284424687ad07860024012838f01a6328650687550486284437084971412187c4f586d116da1bf45004025848628441e187cd130612343d6894b141a1d5404e8093092e0a4415382a304ea28244f5806516da00945004a15850e090c50886e107861f344c1848d0f5a252c5068755092a027404d8093092e21040c4838f05220a9c151844304ea282403089eb04222db463c8a00850f090c50883c3091a1eb44a584950136125c0098de503120e3c14386769307090c24687ad092a027404d826305a2004c6f2831503120e3a4a5c6e107861ce23e6c24314221e7e1e18d41080209ac21d47558486284450a87191bed1a5e1218a110dd2125c2468cf90ced19f633e879e89a30ed453344cd849e38a2121c757048510de5b68a7d1c21090e21b83930ec626d426784d1142a006c12183a1074a1d2c4b4894b0d9a1aec5284437941a10dc4b48763136a133426784d10eae285400d87550e9638841f686bb13061c2c37b8761140a340c2b48563140224244fe8683824e1a0a21bc4370b9b1d5c00d44378b9a091c1278841049628243728763136a13343ab8a150486354c710854104de27ac3b08437140a35dc5778a911a0624ac34b89088b9b1b94650833b0f9a10de3b189b50eaa354c21b84350ec228142b185cc9943133c26886cd0eae37d23e6c75714291d5626784d10ea1090e50a801b0ea9001600287cd04851f1e23785268eab125c24a848d0f8e133c2688ca1080e1d52197c32f071534f61af8d3d06b938b60ff84389c570c041a74e29820a0ce22e6c4cb099e183422183d507a61732012c6fd099a133c2b080250e1514f62b4853c99ff13342678cfe976707945d94b758e0a2dd2713c3c9067935461268d509c4b092c19c48518602214267ac6e907aa312467a8c8a8a6f1c0429b4e21899e1344710453d841a14f2711cb091c212c86309846f16423842710c40d0ea1387e10d8c129c3b1bf45be4af595ea0a6a70dc3c9114d385e5368b449be3081c2df860c9bcf1ba45834de5862a379438f83cf0dc2379c6f8848d092e26d439c873b0cee0a1c177838f0342110a6f8c01117ae385c6f889c29c2f00445eb871f079e37ec70ac75b1375383600d871f079e37ec7024de78eba379a702c75b140937f6370873a9bf71b842df873a9bf338444b24de79bca1c7c6fb801f1bce28e46f8c71f1bee006c37083cf062a004c6d08dbd0e721cec2d98df1002d37de00d84d1099e37d63a58a149bcf379437083cf0e3e379c39d85bf1bd31d9c5174de78036379437083cf0e3e37a418a80131bce37dc6fa897712b22cc61d486dd05f20da4530823d1661379e12f8de69bef006c37083cf0e3e0c5400989911beb36846de87390e7619dc2d98df18c3a192c368874b09f214bc3854de780361b841e7871f062a0d7c20b87670e7616fc5194de5946e379c6f289c09bcf28ec6f489751422007c4ab8a6110ce1fac36e823d062a10a41d489c9131e1bfc12f835f082e379a6f4c3c7114d379e4e0875d147d3796508801117af0f04621833704d9272617c8369064d229e3728b068fb706f40ad42b58dae1b5450d42ab943603ac488401f8fb60f2c00882870556229c5eb8b11048a007c15a81811391229e1e58287055637941c347db8796004400587db050e0aac00b88a71bcb060400f4ddf8bfe1d2a6edc45d12fd2a86550815a9b971cac3b08d989b871d8c3ab89c29a831bfc6a049c9897606ba155c01100161f6c1e5807d0556272200fc01117ae0bc400f4dc185660ab432c82330c5536f638f8db98dce2b2a32bc2f911450aae143801100161f6c1e5831500fa01dc00b8337155e18744538727039e014c2128ca905b60aac32b4daf937636b63ad89c29b5319cc33880169b47)) (q (ReplayFast.packedGroup 6 0x90e376839307420ee408d89b5080e0e2c3a78185030217ba0b1ca170df22612060c48d02921bb438581630182090c44a8e37092a31e44dd8a2f0dee2624165839300622f5a24ac48d029218ac376870b091a03041218cff02c637d465a8495072622547178e370d4e1aa47234495881a332c302874f0ea21b346a340c1829212540188149091a125431585111212030451f8863151d18ae0188e38892b030424a86ed0e16150435386a90c562ecc2888c6b01d62f6461e85970fd228dc543802898d71d8450f41b99c1a06e47024bb381822dbe3b08cc89597012c728462b8a8231ac4fb81b913d917867178cc9037303ac2cb8bd8818312542fa86ed0e1612340a486a70a2a2dbc0188e551cae03042888e3d0fd22a1c0dc83db0a4a38140148df68a4b1034591874f0a6617ac58d86890926192c2e58b288373123428a85410d4e1bb434d873b1ca616346c08e04818317d42a081490d4a1aa434d856b19d6136406083d91982199c11e8a148183123428a86a50d521a6c39c873b159619642c68dc101c607945d983290082015c3f487e70f5e1efc42c8a6b02b606542fe86290c5603040dc85250aee111c11c87691092178272bce5516de0524018849502c61a9c6fa89bd0a2226dc7208e3c9cab2dbc0a480310dda12540b1870b0a8226c46358e551b792ece354869b176539564fa89ed0dee03ac5ec897f0b320b2c1ed89269c9f0f6c6e04c6b8ab236f25b7c48d0a2a058c4e18a3d0dea28ac28889f9151e28e432c866716de1ce224ac163091a125463585f51c9e0e4c376870b181a0b2c70683a107720edc08d8a010e4a101c67e80250876001c00882ef109d30363b089c085971034665843b0172394c3668e0306be0b2c6064e53881a2c8c3a78d790a663946026835c9c9f0e4c3768df519920e841dc811b1b821c94203874f0e9a10ec21e82cf03e63512635c39311e6270c51f8a3d13fa0ee437b893913222b5656a8bee951f12343538e4c921300c44fc4495891a058c4848c6b0a2a0e4c39c86590e7636542fa86ed0d4e1a9434d8a8f1c9a29d42e58e4f1c0a12546fb4e4f9646236c325849e9c9b28f451c8a211c97384458e802892131bb44848a0498d70e4c0b186ed0e1612340a485591c9237d46e0839f02362ef465a4a8f8726123428a873b1b2a17d40b186ed151e26c44fc89f514ea1bdc2e5897f11a631aa6bdcb231a8f380c6bc498391de27044c1840d199635e46058d4716452a3e24689f902c626c41c986ed0e1605242ac8d7b081a332c21d8c0b0172084472489f707420edc08d8a8f128e1c9404b80529c93145456541638dda1c2c35386a906de1d9c0b188951c6e2f5c2ae8e2f1c8f1d546754e41953a00a25ebc6a70d5228641438bd69c6f27c42ae8dbc97af28640148a2c912b1bb42ac877919fd090e5198a3d0aba38da0b1c7670dda1c2c1d6816317ae06220b1c6ed091a1d9c1c983ad07520eac1ca811b0eee22541b7870b0a821a9c34d87390e7619642c68e411c8636044198a6b1c8a090c2df86f502c539165168e11145d390e50c85bf125939061c9848d075a0e5408d87770e760eac3b389f10b7e249a71fca330b7e24e244ac779112a2b2c5184e3d8e321aa434d8c3d06520c9c50d80e3047a24b44a683e30e72368471dc73b0ce216cc44c4e338b1a38ca71cca2b0dea28f271bc6f5145538d651786f7131138ce32c8b289c631c643a54e2f943a388637a8a169c1b28ec37b898e9c0b261437b8a1c8053154c0144df7946a1bdc4c54cd38b8230fa65accb519a537d64dc86f5137d37c62db858a9b8324bc37a89349b7b27d46d4c6f513dd36264fa854d144d35ee4bf86f913dd35de00a849f001a321a698c5e50a6933fe5178cf98dea288a675ca250dea28d265ac6f71969334e4c686f9144d33265eb8a289983253c37a8954996b1bd44c34bd78dea28ea0a0c4ef028214ea012c02517ad007e012801e816b009405a4be7804a2f9a650c0251b510566012815898e700946c4426d804a09b246dc02511b50c660128318981b00946064c6b804a3322617c02519a5301e0128d3095ab009456a4653804a194a3c7c0250f1d30060128d7a97df00946354be3804a33025dac02518e50036012800c802b009400a4b9f804a30ba417c025105d273e01289ce9173009445c4017804a005a5c4c02517dd2c460128b10965700945f14aaf804a2aba3d9c0250f6504b6012812c951f00946004a6f804a2a3a054c0250151014e0128052866f009419b409f804a027a0fac02503e928565378326942324f437c894e941b046c1ca8cb51381282651d83ad137d28164bd86f7137d280648e86f7126927f64ac83b7147d06360d581b30b0606324f5c07d055a301c01b81b2936b247437c892e9307263c37c8a2892d32ed451f492b804a2fec00a800d093e321a492c73b1b2a1ce46fd85ab163219c448c49098726270c38c8da10e761ce44848c3f0ce2193c4a08925073a046a484c5810b66105c465c921073e046a3aac5530eaa30f2420c39d06591f36075836f17111d5654e80288d2f0f3c6de40398a2e00e428d458b8a2e146c5958cea8a7b1bcc377898c89eb19645cf448d8dde12343788a270aba13d2246c48d0dde1a9c35286ed0d36287451a850f1476198c4fa84958aa61252287c6e10e1513d63ad8a2e899f) (ReplayFast.packedGroup 6 0x3c46774cc38dbe037c6614e858dfa13dc09a84770a7518ce17487a48c5b18b434f86329d0712dc33b4e8192ae0e6c49f41d388ba074c23e4e7f87c20f8c49d4e7d862e060c0a280149cf713a45dc4e798e26046a1a0c2510681260e2d789829cef03bc5334035806a11aa681c3091a0510960e4842495670c245594e7592a611744a34e73851e28e2738c23d064939be37f8e6d8dca1c2a10ac21502dd2e1636d8b849cd71d746d744239682108a734c31300312ea63738ba89ccf01240b64ba982062ea2211c52d08de27b2049c04b009a025404b8acb0126108a50ac6dd0d5e1aac50a4e6584660a3a731c3cd1275334e4b986df143909de2d78cd2846309dc11845898b1213e2706c1811c19398637483c90675397e04d892c9cbb21a45194e5b848a09d417482f1013d396653089588903139422e848116d9395e5b68a2c9cab2db440e86b691871b7c07788c29ca70e641ca891a9ca3091c12780189c9f03fc07980189c9b091c12788889c8f091c12788909c7b091c12788789c73041419f4e3780c203fc71a816903e2027a71ac06303fa05a26bdc1f11af51f3656587cd06b9274e309845d13a618ba6bbc71f1aed389e2b3892c962f1b7c5298a5f162d38662b38a169c1b07c40d545258b661492702c5c70a1137de49a846f124d2fde007818317ee027a6f8c3af1235073e1d58918831b06340e781aa97e716640778bf29a8b1b9c1f18e4888e713142394d398086011c5ef88dc9783040c5e045798af225d41d8893a9a1f343c50689749a071ba47134cff8e3e1ce2660c0f301fe223a617c0f301fe21e25e0c0f301fe22425b9c6eb16df0cfc12784b495ff03f40888c868ddb1b9c6f846a988fe02ac02d469b847a2542315c95707ae24da29ec00d002e37da292c5c700190b2e10481f7013d030635480c10dda14f416585250c5634e465a462b8ad21c2c360820d081a386460e45258d520b2c292856119fe2dbc29282cb0ac233fc060853d1aae38bc3848dbd0d4a1a6c38c862b19d611745e0883314d618a43178659047a2b241ec8cc08c5716342cc8e4f0e75149616580c10a7a1bb4287870b0d821aec2928e350ec23832292c40d06c22c8c1af874f027604dc16c8d448597030429e8e05185e10341658c790d762922165c0c1185e3814288853d0dda243c57f862b05961d8448a871907b6149257fc0c10dda143c345453d8dda2bfc5d98b730a7930ce619870a940b19cc61547a38e4617ac3a5478f8ab61e8a354c6a90f1e03043768a05196a38142b0850f1c1a11dc68187651c69381647d86f7122537de00a888c9b4b05ac0b8813900c6027a6bdc1fd013d35e60068015002e21ba6bbc3cd0e71358e4a886710485351e38c874c97b3136462f4b3b8b8a358a354c78f0dda35dc5b98d770a22030435486ed0d3623fc0188911121611dc4828d0308ba243c3b2854f122a1b8438c8bd91a8e2cec194823d1b2e23dc47a83e30e76368439c85b30ce2328400a800d11192dce23b8b729aef03043768df5185e35dc2b4850f0ec633226bbcdf50ece33fa6a3c6a70d4a1a6c3f487e7150e29ac2818e330c5134fe7018b2b02592dce2b08b730d7e1c2a698c3ed0cf2173c3a84c2f921a1bd44894b3b8d4a1aa434d8b3a97872f0c2a1854f13dd2f0e50b854913d91e3e3c7853c97831a9c34d845d0a9e140a29ec53d17811bc65e186f30de2261a3c7c6ed0f1e30bc2b48bb316f230ce35f847716e51e3e3768bb3185e158409d84770f1d30be0608afe97b30e4c1d583a9072a23d447b88fd003e1c7c187873b1b2a1ce42d986711aed2ece71c86ef0de2289a57fc9170dde244a506c31b1419232e46583ab072a247a560c71909292a3e2d985c718a1293e08e8c32936b29b431849838b82090a44ac417061e0d9a3e6c261013d1d561e7838a8bc317042abc5af0a11133e27b86d0891b003400a801710f1090e00a800d002e00620d3c015002e003443b4113861e293a01cc6e70e32179427785570b6e2b0457f80390e76182c06381a7022506e6392830f0da1030624681490d4e030437086e3037200c43e641b98eaa030437186e10d761b0435386a90dda260c23b81b91a0636f465a8e2f19d633240148bb7106e2a3c26741b98eaa260c06086e30dc21aec36086ed048622542f085410c5638340dc83b907422a3c500811b012e00922f0c895048611dc3aa80c10d7e1bb429d8535176607545f385e0912b1d544c180c10dc21aec36086ed1462225471a8bb7151d17863aa898301821b8435d86c10d4e1aa437685e101d615444da859717720e4c547840f087526d67068bd5185e24da2f0c0c10dc61b8463542438eaa260c06086e30dc21aec360814919fe369412185e09307030437186e1091a1a9c3e6ca3f147227e43318e4c8eab12340a4831b136a0304384847701821b8c35386a913061f345ec8d031bea36f47178ceb075a1d525ecc7cd01821b845ec8c0d13752f661d6876511291f364c1847701821b8c37086bf0d4e1bb451b8cc91382287c4fb8d030a7600a4518811d106e1e143e64bd78aba34c25d9c04b009e14ea547c3930742046c203890308761d3432a82ef0ca6004414849b580622c124c1c0c10dc21234484ca3f0ec6270a44ac0c10dc62f5c4f8462b8d761b0469f424388521bb41c989831af6090a24acd791645))) (q (q (ReplayFast.packedGroup 6 0x176c7594823823a044a31dc6f512e5008e76987e90f5e1f8453d82f901d603040ad834d023e18ec358861b0046208a0dec1b7037a348a78ec9ff1e393cae0758ed30a8e3ca60938aa095eb08f457a8b5c9e4f10a46e145378aba14da792cbb717cb2f9413385e918aa2a52791c4c518ea27fa790c6e50ad62a9a78fcab50dca1d3c2998aa694ff161c53f434182160d0278ec9d111ba2b1a117c7250ed633f43a6838909f22eec11786d09e3700c44ac4f1792a229244a74303860609ec59e4e818e3a00521c7c727071d0516393814498df31bc03e8c5c958b0ecc78b43b19d020ec45624d2785f6349c5424f19803e21da78bc3ab12e932ce2c98cb29e2b003c003888c869f0d3c1a8825704aa2e4a318c6b30c613c4e09389c69e230bf43b44e4189ca39043e247f38fe62db2787c3c91a063c36289873a9e171b841f08f099bda30d445388909c8f1c7c1e483091a4a340c39d8d950e72391c2d580c9002a0e3e327838e9e0f0c044514c9d8e363272782c0e31729346e3708d1a9e07158c7734b95972a0c92760c07d1d813c0608880fd00313bfe77789f11dde152c4f74efd8c3218e255ec6fd157935ae0938a77107235aa77dc42902ad3be63718aa69def04340d94d0988ee342277ac8a7152204444474ef390721f1a6b5cd6b11453bc61848c9086cb11dc37185590dfa050209fc6e30ab213bc6848365027d3bbe2aa854d1445128e36a845b0cd6128c62f456f8ade13ac2934eed84a6217a44fc33906760c2c44f4eeb8cfe18e201dc03b089d3b9e2db8ee70a1d3ba65408ee78d8e1b0c2c54ee58ad2397268ac4771a293b8e2e185b118b93ad676186c71599043e375810f0b8a0f8428d86cf0679011e1278eb4808b011c022863c9dc319ac31447ed945204ec48a458986da1fb476c40d381a61622643c00d002e321a049c3c90e3e0c1c6f0809307113b0e2b4850e9b1f1574287448186021c4c7618850854b118c3328d8e838313940e040e189220a92013c0e1004d024e372809280831b6c240401d80820072461c0c111852c8637a8b208c9319743244bf38a862fca69fc7031a7d323e38c8b368d4f12c4259841283831a9c0e0469d8d3a323a152c08f054933660608cd886471be4191402788c2009a049c3070125074e36d81d28903151424049d38db6274a2c5c6e70b152ace3748ab281071b6c041401d81460072211c6f5084532e62268cb89187150c4614bf787962fda57fc6eb15fd35be37a8d6e8f1b007c3c646498e2a1922401c0c11005271e06089c681bf0bfc06f4e8b8dca3a2a71bc0071c6d2fce36f8bf29cb7004472d46838df21a0a0b3c0c102cd136e37a84da9b031b7c6c04a8987422a2273ec3cb1cf93a8e3728ea29d230f8c7484e858ac23a12759c6f51d6511ce023847280ab0c3c02a485f8dea217a62ec3cb18b91d5638f87549c931b9c72441b98e0606e276fc6e50675222e1e9888a99c308246704edd8dca322a687c4291a1d260e2db89828f471c043d14d478df6351a712c6fb0a1d2256381889482271c0c0894de787aa379a6d0c3d11c49252e38f894a89731b846d04035897200d2656c30719593b6e03182749db3078c072815a991f1ab46474cdd914633746134b858a8a1b6c5338a9d17093b5e763892e8e83154c0f180e50e822e12762c3e11bf5398e7318ec49dab193430f4bcd89ca1b6c5c2882d16cb11bc41c8bcd16c93b4e17c8c3c9da315145c247d18fa20962767c6ff0a1d3b361c983971d3e3b2c764c73b1d921ce2765c71b0e3a2c6274fc5bb0ce6104a6f8c3931d8e37c47624925872a3a7c370839307560ea44924ec98ce216ac58c4ec592760dc438f8d770ebe36543388ec49d8f16fc5564ec58b5631025bcc6ff16f1188e311850a9cc324dc07c8e609d870dd410f825a9d8307d40d74ebf8e5233f273ec5ad0b7a317673e87270029009e035823f00ae009c62e4ebd8d1a28da6c7cd8f0a153aee2bd8a5a9d73018c0b84b6594f6184c6228b650f113ade5358c3a9d6b091c4474db3849636ca759c4e50a8a1f1a758c037018e0452559cab31a4a340c066803708a53abe3318e1090f71274393887a9d5b093c43a4eab88ba28b261bc6e5186d3aa625b803c9d4b0c0408d4dff926e37fc19c8b071cc33aa449b4d2586123982677c6e5078e3492098c3dd06760cf461a80370492223a021c043026132461c983b1076633bc7528c908f731ee43d44ea98216223a61bc8a71bda30da647cc8f1735024e64580c901253a9e4538cc481271bfc4308093006e089c6434ea5914e2aa419d803719a93a8e4538339067a093c125830d109d007600e806e8ebf1cec38f875e9d430c1c3c14b9b8d3a2e6a151c5b305453a7e38f811a9d3b198c4de4e9b8ce630fa74cca61137d3a5e3ae8e14955b1c7c556417d89ce13a40be4e958e76365474a45a7895215cc2d34e9597f6172a749c45d12093a462e38e8f8ce61cfa73dc2ff1cf52dc62258447139a2dc44804db3820236ca735ca81144138a65838aef1bde38a442d4e5d9cd63972686c7671465037e36f80df1a1a330a746c30d01ea0cfa745c8a7099a2bbc00c4e898c261e22743c23d14593826084856715021b243638b729b231bac7044cef8726364464845f1839617c210dc4770a6903c610d825a810703c4232808319dd39ee06f8e7a99df) (ReplayFast.packedGroup 6 0x1cdc6bb858d0b7616ac4ac8bb903321424273806d01461904632404786120f2439d8d950e7216ac011c2cd0a11007627d814916f6007429180230bea2a3a011c01d0a8e1394291875d00360fb45bd812f0e9e173c6a386e1008e03ac1b780c109f60524037842b0046033c08d87c505f61f845dc88390b1a2d04594811d0c962a3c5968c4e819f1d3c6a386e1061e044c65d80cf03aa0f344be814300262eea011c75d008e0dbc5bd812f003a01bc2158bfb085e07a40f180eb09ca006c1f6874f0b9e151c06081bd03721b8436f831b1312260448e8d9d01a637ec76385bf07c60c6408d8b29127a12841f887c505f619644c587e7010608f43ee802280df052427d8047003a151c3ae801b07da2dec097874f0b9e13941b780eb0182148c3708d23023a01bc089811b072a0bec5dc858d16522a3c6a3864b029217a4627406f803a011c1b780eb09ca03042a3875d00360fb45bd812f0e9e173c6918127037a1b8436f89891b3a24940698c510b76010c594898b127a196411e82e316ba2e5403787e10fd21f9c1618839150e1f7453585271da20a7453080a308e5034e2e78d470dc2192c4c687370b1a190c237897e80df16ec594898b0cb22bd200ec4310039008e037829c803b011c069811b07e60fc401183ed16f61d9c08d87c50fce29ac3f487af072a0d146a3875d003604bc3a7836f003a288c6ce85e905460f962a989ee8547237c4ff86e101d6056c31d848d1d2a253c021c5bb0ce62ca200ec75d025e292424b875d025e351c524801b0e9e17ac15188e3140617b408d87c50fce1f743f487bf0f5e0e541a286e101d60dbc0ad81610c76090c00e8f1707c619cc49887370b1a39ec0cc80a300850076501811b072a1b8418d8429052a3a1c171801d07c918ee32586850e6e027c2c680a11cf6010a00ec18f0942171c00e8b0d16510a8e37084b90e72192c12140d38ece1d7400d83ed16f604bc27d802301a61b841878cbb079a3c5c24b83ed16f61d7409786e100360c3c65d8393008e0dbc7438b5d0fd21ebc1e7893110463b62069c6e100361d3c6a38149149217a40698c4e804710b45bd875d07da04bc011811b07de261c52487670c75008e5bd875d07da04bc15180231e66261a151c6e103c607b475e8c5314460a8c1e784b90e722ff41214ebd94923b5a011c04706de3b4c3f487af16f631843ae812f01d60fb40ad834d1d7a011c1b78b7b07ea0fdc3b383ed1a8e19e407586df05f22ec451789f100b2008a75ec7e114f6351c33c80c11492289c60f8a249d2b28945308a2698c305242a8855308ee27bc29b89f096f7011c075876316f630266838a2896f731843b186cb0eba30240f6855116f5302600d87db14612dee3b1804718c23aa41f7898f0d9a2dea03cc07903363022630c04701d631843b18d0794763af44fb4c618ec60fb460c4b7b8eba006c075836f07da1f143f487af16f530663b38f2e97f73b4c3f0883914ee0be400d8c18808f0524018804697eb2fd4691463b93460fbc4c4422f926e0ebc5548956808f011c117852309f6052431d8a8f8ad6389231dc047045e2a3c5fd895b0e060fb43ae812f0e9e173c3b18acf0a8e13942918d071236078c0728c610c76348a630c047045e2a3c1f6852317f6256c3b18acf1a0e246c072811d12e60d744b28c6112e1341e381875d025e1d3c2f48d47029216fc39b864b189f02443444bfb8df6011c1178a8f07da0fbc4ae8d0712de049c37c875d025e1d8c567874f0b9e313c072891b079e2ab42d98bfa9a0f049c3ae812f0a8e1d3c2e7889310861e1476c891b079e37ea65dc74d0e761604643cd950e72192c64346558dd20f2474a42d58caa0b543444a8f8eba04bc29183ed09f605245f28a8e8f7307b40728ed90f723cb2547c6fb0eba04bc1f6874f0e9a32ec08d83ef151d32ee37483091bc20f241c485871b2a1954643c49f190d2a3e547898b123a039465d4a8f8dd20f8463687390c962a3a1a0c6e907c235a2117c76312ea011c567822f0ece1d8c1f685230eba006c183835f029228c455a83071e4908be3ae801b0ec6263c3b183ef13520c2475481270a8e148c1f684fb0e9e173c44988430f0a3b6449b83c7045e0d043eb492b945228c45678c78808f24ac1f783ed0eba13ec0a48047025e3c7c4b6898717cb0c1c3818ab51e420d7c6838be49e3f0fb43ae8047025e29244958f2307da0fbc78f4c87802a321a78fc75d025e3c7c3ae812f1e672924798c76713113c7e3808f1e808f24ac1f7876312ea28a44c787010ec60fb455a813d104e011c54a8e6197aa398203ac07505613cbe5148a49146124ae3b18ea912563cbc4b642a38bd60a8a797c3ed14923c8e3b3896e97f712e439c8bfd188124ae08d83090ec63aa41f6892b14521ba41e483891a8e12e439d865517f61232495c3090ec63aa41f687011e461ba41e4892a9e473c8c3b18aaa9e471d8c75483ed14920c2451486e90792365439c873b0712193c7914f2d8b320652495c3890e9e1d346ca873b0bd6195400b892a9e4716ac2464ea98e321c944d44c6184a6136a626c55313f1273e0a4803080f301e44e78d510966235a604c07700be273c1268ea914e52f5e2638f228fb711dc5eb41b98a8e148c69c8c4d18c1034e32a865112fa034c0dc409181222edc60487cc836f06dc3ed45db9da2)) (q (ReplayFast.packedGroup 6 0x36f44f982e308661f9440288071012094c53d8a5f0f56307c254857b1db219ec34081251901058607281e3003a10a40b0868d1da23754532416189ca03940f1801d085223944ec8dd319d628d450384330fca11bc40288071012094c41c8a7b14be1eac31e8bdf02c21a7c30d86190242015c2548eba83d3024c63c800503c600744f78a270ec62f542148ea1144a253c6ec81318cce10cc5418e1081270524049800508ee14dc072801d03c604c41a784310aed04c64b686df0585034e3ae812f01ca007409386f90b123b641c686a30f5204c408d4093829207a40498cb5000a03940698573131a15de4bf868d131515ce3ae812f0036049c1c68ed902361e9c2b9883911d6309c46940d38eba006c65a812f000a03940f1801d130e27fc46f89d113de289c51286db0c2611742b9811b060215dc2c68505105a034c41b457788522ca439d865907be18a46ec880b10cd15ce1e48e1b15663b5439c4431803a049c34189650e8225c2161ccb501ca261c4ff89d112da27bc51382c31ced0e3600e8301024e16220f4c00502fb1d8c5ea413194be0f246ee8ccc81a729dc3c2813102c100164e7838d085a0e3421880050eba034c097872b09f2046c3b3817d12a20f8c74887390e76077e2d98d6282fb00743e28a5510121d9c4708a0313aa1fa454387e10ff203ac171843303be07a4265817c89f31c0c1e78473882e0c3c65d438d88620014069838d01d61d74097814918f224bc067891f0f8a1fa44998a871da2249a067c703082e033a1c6c5f5000a1b7c07580c10eba034c395801d09f605246b48ec707c6046c3e282fb0fc21fa43fc8839150e31e41c684e50a8e33342548b7109f10e3600287c514aa20243f48a870fc21fe42fa80eb01a61cac00e842911ba27fc4e8894f1bb210cc0ef81e907ca05f617d86df08e60dd41bb8279071a1ed4423817d0b4e2ee227ccbd708e61e241ba83770c8e15cc3b844738e2a1c5c34e4431800a034c00e814908622474341892f0ece024c4984431803a10c42398767092e2622239c4730b1a10c4075852318c21d9c4c489f11da61fa45438eab0a0911ce3ae8431025e2ab42178c3d0fce29ac3b38472892f1a0c51144739652196439d83e3089b25444f88421145910c63ae812f003a10a46b485bf1d8e0f8c594842f0cb20fdc61e87e90fce2a1c53586df01d610c43418b011bb6262a218c94f13de2894210c23d171d0fde3808a490bca0fdc0e48e3105b61082217c2f905f625e21fbca490bca0fda002c0051e46001448d80d30eba35a473f82e30b7e2ca432c801d085e10cc0ec8c1b12da151c4b2897312e21bd42378e0a885f16fc5948659100e2c244b98df912e10fde3068a5d09661382002c00507ee10b63b3893087ef00141fb442b8df235aa1fbc0d307c208863b38c36800b1d74069812f06820fdc0028c791d9e249c2a0892f126624d46e08df7044100163ae83410036007400243f79912246425c8ec8800b247445b89231b1e38944998a01126a24bc2a0892708de30146b6868d1ad6095406d80e910ba00143338e1081a7034c1fac763155625d407588ef118a30221f9c7111a4d0fc62e78eb2857b11bc272855301d61f843f4883914f61ebc5438eb317be039c0b084a918fe048402c8b9d0bbe0af43ce434f92e61a0c4c643239da60b0e17c87e1176229dc098c05900ae0d3a069c76315561d8c49b80d3060e04c44ab831b0bea31e44958cc9147627dc2a38a37054711bc110c6671c150756402843281a71d8c49b8aab003a263c4778cef118a26a451489f701a628ea023c6f90dae011a0ddc41706bd011e388854709ca148c093830106a22fac19187ef0fea131c22687fb14be20ac1ba83771a72011a069c30119b9024e23b853680df0c1c70140478aee06ec32382210bbe21246b38c84804739f40d7401d885a1d743b1801d147e1b84037875d003a0fb4214801b00462c1477d830706be28f44fc8253162628e2011c06f0eba0074023897705861d7400e806f0046078c02389771e5626444d5830f0eba006c037801d07da024c1b0404780461d740378763003a28fc1f68047079226ac1f78991156a024e08e89f90e8228e2023c023031e1d743b1801d147e04bc1f684fb0292024c519804701a5024e011818f003a0fb43ae84fb0292024c069c9ab07de264455a88611d623b72049c02300de151c3ae8763003a28fc1f684291bc2024c0b98991024e1ee2011c75d0ec6007451f84291272008c5828efb07c2034a011c01d0eba24e40ea806f0a8e13942918763147e04bc1f684fb004625dc07582a3079e1d7400e89ab00de0b0e51c8e4113f10a8e097873b1b2a16342d98bb90a120bdc17d82cd1355008e00d83ed07c23b146368d95004616cc4d5850907de19344c883070da230d427c41d580de151c272875d0ec6007451f812f0e721cdc1f083cf0b1a25dc4d580eb037b0bec5dc40d3860e322c07c8def0675028e1d78aa912b101be037801d0eba1d8c6ba406f803a1d74686806f003a1d7455b8a2a80df00743ae8763147e1b843ae801d00de3432011c3091bc20f2432a81851b2a008c39c406f8eba00744c883ef13560fdc1fa84291b921d8c51f812f07da3b1c49c81e301ca011c4bb82f9075630f43f487e70f7e29ac36f8a3d13f228e42a98e11176219647638939025e) (q (ReplayFast.packedGroup 6 0xaf40ea41ed83da25b21c6cf03072e38947988323000a0b8c1c687670681058e1fa81e30e86006c0028429029225344c28dd7142e058c1d7838d07ee25ac071837d086315344f6437d85f2049c1be43f78dc23894723856a87eb1b840a4836507df001463c83b18ece28621a7c039000a1d9c1a743978dc21c647878e24871b046c1cb8a7886fb008c0ad8aa50f4e1ea42e7883914a636ac294434f925a07a449843419432156451142e78e9a06e43a74039800a00e4117871905ce1b8438c84f9023600141a0800506a207a43b38a2d12de28bc36e834e86a3286c4b58b33143a0d3e11e8e1714c10d064a681e9064508863b381e904410b8622484470b5227120b3c00503e900e6002822f0e321b841738039129a24f449d85c50d2e1cdc08d865907de254c1a086dd129e049c32b81670fde035c58482e106471d9c4a842e196a2115c5b14039800a08bc38c82e70e860b8401c898512b61a5c08d898b0dba08f45a287e714d629844c642e187260ea4724896a807308bc1918697023600e41f787670e3217141a080c103da049c32b87ef0fea294c41582e1145a158c2c589f3146a138c2a68d4a83db28945988a268073001438c82e70b8a0c041f7803912de07b41a0896d05c629e21a0c55909de162a01cc7190292158c01c858b12ca25b465a897309c6049c451854d08de278a191c005045e1c641738767000a25ac3708719031e10a47218a190e6e2ab41fb811b142e0fbc32b87ef14a60b8450d42e798da171478542e18dba08f44e4422f8ece08ba15ec96d12ca25cc237842a845f0884002876303d2287a116c23d042d030e36a866d0e220c0437b861306a21fbc3fd8b09113a1e841ba83770c521cbc061857104fa09ec60942218ec628c20fac763143d07a63a1801b0ef1073e1f68aa50e9a06e62e7867917c1034e3098be081473ca4533401d848235f2002c75d003a001421480a312ee25a41c9812f075624e46fd8d0c81471d7400e8005014626ac1cd8a3f0dd20e640dc8938814700743ae80d31272028c002417d821603e442d40d38eba007437281b9003a1d743728309000a324451f401d939e007203cc079039e24ea03cc3af0752246a02fc1b1015e06b2029c57d0425007600e800500a60eac492842d000a24941d4875d025e0e4c37087390e7612e42d9805e80a70074370800509f60524029807901a6046c1cc8ecd151d034e370875d003604bc00284fb0292034c14a8aa91cc63c8a069c3930dc21ce439d84b91c4a19dc2b5864b1bbd01e63ae812f000a0e4c37087390972006c27d807902360e5c72983990ce23b3458c85eb042501e6370875d025e00141c987390e7612e427d80791be23c8a03cc8a7061231e476a8a690b95017e3b38d6280a7007400283930eba04bc6fd82211bf63c8a011c1271005007603c8023159e00140be8ac5126e04c42bc8d0f0726007402980d305f2017c51484e511461fbc52f802913ed017e2918023000a0e4c0be8d0f0af22b1449b88ef00be2abc1788aab003e23bc2f2837d045a07a4447405f80f2008c35d8c18804700140be85791a1e0eb445f839300f21b0435d8ac51236017c55782f100ee1064791801f117e07d411688830306008a02fc01f117e33f41c4876b0716220c142828b1882060403d809f05e2354425984b711ae066c02f417d8dca01e60be83f480a723bc3928371061e105c02980550ed62ffc3eb838b00f2327a116c24d00f618cc0fa82ad056e0a2c33a84b30b7a235c30685e9013d07a639281831cfa33f462e84191d8105f60be8005072607a41d8811b0732092c6ff41e9800a33bc117417d800a0e6c08d8ef10009017e02f824d007900163ae8005085205f4370890882fb1d74002817d1a1906e61f084c082fb1d740028c79145605f44bb80eb147a27e43468a3882fb00143ae8c79145605f451f8341127228e44fc8855147905f60028f26812716142f940058ec6024c00286e1145205f40758d0682fb00140b0c763159d024e3b1800501261b8455541318dc228da069c6e1131d024e00286bf0d721f6a002c1490062034c049800509f60524547817c81a71d9c098809312de28bc04980d3000a078c00e89f103d228b2069c093003a0584069876703722622069c005012605843b187671b4e262451180d3146105860498de9099604c4049800501ca078c00e876712de05844f84131812637a4049875d003600140f1801d09f61d8c5ea812f042617ac3b389f1145a08b41718130845b25441ef87391b2a358a0dfc34f144d06e624b896e82c31b7c06089d514060c8c4c440938eba006c04985410e15024e11684e50a46058404985f50eba001407281e3003a13ec0a48b330ec62f5409780cf023606e44e288d113ea27a44f989651b7a184c0de87c505f616542d087e10fd229543c487af10121c5476c8433101a049417382e10f2906e627d8b3301ca078c00e875d071a03043e28e4103721f843f48a55146a281c41c87af10123acc21981bf05790e364b9868d12e10b0e07286d71b3508b60b08093000a078c00e8c79144a25b44f78a2703d3117459f8d05100e047421981130d2a046c7088a6d0f890586049875d00360c1c7018c79000a13ec0a481e90ec62f540978be5019e2cac08d80a109ca0c1c3ae801b01ca078c00e8ea102c208b44fa89e9128e) (ReplayFast.packedGroup 6 0xfdc33e47dd8ec228ea3ebc767137d1f4e19e8aef006e1f1645388768f73198c51a47b58622097c76d8d3e8f5704cc1898e351a7d0926128824910ed1e7661a8c39198a31dc43b478580f63bda3b8c01b0e9d1dae1e583eb035d1d063948727034d1a7e3ae801a8d3b1d7401c8a3c8cfb244c2c3c03100710d4e36a87e283a3079478241b78e2609f433e40f18b0e074202ec12701d60be4060882d106e29dc41c87eb0f0a195c1a98bdf065605740ad81b7058a0084053805d011611bc3e980f089ef030417d87130f1104d627b81350a751a56206813306c11a16221843b04120cda25ac71306ee2cf40ba817716490ec625a851d00120ec2330c4ed09d632bc6098ee08cab217c53e82168c8f0f6439c463b8e3237f22fdc30d01fa2dca2d3c6b91755165e3908c928b2714a44a04589893e005c0068015089e114c28b44ab8cde0a74255862c8b0b0f6c2e28db908261b2c38e871b0a3e2514006846a864f0e4c193832505f6038c4c983cf124115e627286630db2030422e8b8f0a8a21744338865196e1e243f58a870b3e164c30a8617065a330c623457781c6360a0e1c5d502ea14b441e81c28ae71b7454945298ce23a6a27cc0e913cd13c65748ed08857049c41c842b161634c429644c19a5a309a1e3c6dd15d60cb20bfc3c7124102ae0558d5f138605fc1a740ab9cba1bec0558a81136d0ec6017816c82ff02ac4db810907ee3ad472e40ab937a1b944d880ab02fe15a41d889c11d8631e436489b9067e39944df43b1937a13c40bfc9b11376397437d817f138226fc37283b116fa26e21d8c5970a9e117436d84e508de140c416883310721f2c75985fb08f905fe72e89b11376153c22e86db0e3238942b089b909ca0ec4281817f10590ec62c6859918da24820bfc4fb076102ae4de80d7020203d40828921111213e44dd8781105a20cc53d87cb14d613044e0817f1d2e25042a7845d118e26b44e18e250ac226e44df8df50c26136c708846f0bb61984337863901560b1c2e844f981ae26f43728d5f138631e44dc8041137d13c66af8dc2898313043a18dc28983270c6af8468892f00c44e141bb8e0606ea246c3c319fd11ce33d8efc88930bec11e839d064d111e14588b905650fae1e58c01050a35c21d8c8390df626dc4df8eb30b9e084a1bec75d1442001448b40cb819607a42b189c31dce0d3e3ab89c081970d3c065824506fa26ec1d881031cba0fac1fbc5671c490ec66d68031069e257c06589bd048a25041be839301ae08cc1d8832481970d3c01b8889018e03dc06583f710ae1bfc219c26706c50fde1be8393069e257c06b8233064a1f9c53583f7138226f46df89be87ef00dc44480d706fa0e4c1a7895f04660c943f487af01f6248407b88ff0196099c1fb85590ac61c1c4dc8c571376360c4bd437d8dc60df21d7c4130e761c74650437d86fa0ebc1fb85150ac63852216c5150e750fde7738e251b5d0fd653083ef94fa2db21d8c7e714d63a621d7cd1b13761d6c39d89c30a2638921ccc6c31d860e5e38c8e5c871b124424e867686fb27046e181e908d10d9638f873a86a315645e5434f81fa3932191cb1d1da10886370873883d7043407d8888838f097c72d416d838e05b20f1c04b1ccd010e18381ea807308bc3708743003600e421481e31a8a0df402181e90a22088408d88cb069e1d9c62980c1126228b451789f101c61b74191434f8ece288a110c719079a11ca021c039045e0df40f183510e863514214814906ca0d3c46582210dc21c643a1801b0ac6010c52c86710dda13c418c434f81821d0c6a286e10e32006c1e68d771a3612e439d867118a616bc6c6809b130612341d5834e86fb078c1a881e91e450d46370871904960f7c7128f0d06710d3e071854b06f9078e3708719000a0d3c712835102360e341d8800512d605244968d9701820e642a081e30e86006c2ae8a1713da0df44c28a1b16662874191cbaf0646184c23787e114aa0fb453d88090c721a44219438d8dc21c643a1801b07be12e439c873b0ce222642d5805286a3001438c86e1079a35dc25c873b0ce222642d583b0869f0f8c7488e3b0e7101c6255807086470bec5d78cd705c71f8408e8a7b1dda0d7215ec763145108863b3893101c6314c0608743003626245118eff06f907b62d88d1683ab006c38541cf879601ec01e89cb05160ab20b3c6d90dba28da0b1c76312e9033e1898c0e80f32a845334075849a01d2037c0e314cd00e60b380cf02c61c0c01c814903d2298c0e7806f00f20c8c2168767145e28b44b780e31d0e368c530406f8e321c0c37181e90e860c1c0378aff152a364413386d115b63b541148ce90ca217bc3a541cf8442033a0b3c511019f001401c8163039e38bc50b8a1d125a078c4a683af0e06052450d861302ce1c640678e250236150417189ed06a211bc1838be507da10cc402883914f6217c31c82530cf20d8c718811d0b9e14b20e7c00502c61c0c0e78d8f0761073e0028a1f00722874496894d075e286c0e7896b01c608f419287e714d636fa0e7c6e507dd058e01c822f069e078c0b1838d00f2073c49e895b01c626344c58a61047a368a0e7c3f503c61d0c00d81cf1422253c49d80e306fa15344a341cf83da1be417181e30e86006c38c81cf01c60df42a68d89166227ca0e7c96512e625c42a68613039e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd451e85c5126a079416c86250b1a02b44b987e910b227d426c85fd0b9e14443a78a27081a156c4c6479d815a25cc4df8a09075219c44aa468788020c3c1c44625815a25cc07180eb0c490d1e1ec83468c4b28742e289348ba700944d34035806a1f721bcc01f11d60de22c2c24d0559035634e89be806b1b842e981bb12261a1c01a80ad12e619f43128a1d01aa268434e89bf0b0a24d407181e50eb628f428a8b29122602b44b98a3d0036156c4c68b23081a3164048c0990121161637085848c4b1a1c05689730dbe174c48980eb03761b8433e8005137e09744d38c950fd22a1c2c787e714d6207c4fa84d9015a25cc0758a0b13ba23a451a845d170232fc2418021047218922e9c5d3143a1d7e2b386b28ba702b44b9876114761b843eb8249006a1d0449a8bf3106629ac4fa875b147a145451a863b08ba174c1ec8b628e832dac1ed838f0e750b7616e85028d0f1a1c4fa46b38ec21d6c51d8e2514791a1e01a854f0a92035208bc77f022e2b1a2e9c6590cce1cfc1ec895482cb0b2c0b28b1a822f00746384035815a00d450e85d31226045c00289bf0ec228ec37083db0c2d066e0cd83ea85e7110c21e82f3066d19f6056897307261cec1b28413071e269c339839d12a9185e39d86158eb614522e9c5d304921b843ee45d393ea00d450e80d7015a25cc3b08a3b0dc228d422e8ed1106629ac3b3875b137e10b451e83d9165219645b1459d815a25cc1d083b70772269c4aa893501e603fc78c448b8a0a0b7622e8a34806b00d42888a270a9227d216cc55513e900d601a89a709161b8c3b387610eb626fc51d8a3d003614545408c8f1652244c0dd893503ca0b642ac84ef05b90b6648980d7015a25cc513855b131a2c8c62c809905b23154587455b8182049c05180230d420fb45fa448b8dc602b44b98393073e0e841ce89351476255408680fb075e21da235c6dd14690b765538d14851b159c77441bb8eb600c451e40358fba00d448986e7015a09742454035820603dc08381bb0ec200d451d425d8e3e0f0c39d403590ee17d447583f71cba0f0c01a825c8377041c07b88770bea0c5412f81bb1a82397212ec8eb04ba2f9c0fb843c84bb0c5421c82cb03ee0974146887b0d0e0b7201ac5670dc6100c19b82cb05ea2a641a8846b095e00d43a944cd852a0dc41e6875e891726fc6f9869c888f007c1eb88eb1dc6170c2d88877034e01ec223440587821004716437980ee01ec03e833710ee1d0467e42c998020fac142819d05650a5e277855b0a35076e17d8378815b02b44df869f03b62a0414b42998ace04243728d9107610a5e05689bf0eba19f451e41db943a02b44df875d147a00144898d5f1bd1056e18489028247048c0ed815a815b0a6414b8a3d1abe0a5c51e8299015a0ef44d383d514761c441e8895507a624d41c98a2f0b3a0b246ab89f5143a2fc451a42c9852e28f42a08d5285831b243638b6e853302b41ea8a3b12260a643ab8a3c853302b41c983d514760ef44d3871107a22554334829907a624d43a182c1145e006c6a987790a82073450e42c1815a0f543ee4299815a0f5451d86e50ec2329a14bc0ad07aa1d5c51d4249944e277c5be40ad946a13340a4884907da1f4c4c68a0b13ba23a4372824912aa0b045178ca70cce10143bc870b143a15044fa845d0592331c49a87fd01ca3b445d0882d106e20cc359861714ee29ac4518c3b006208cc11f8a3d16a6269c1d18b3d096a0a5c14c81e100b2137405644058dca0b04653824912aa1b2476f833d0466035c4058a1d065f27d4191c32318750b0612489550cce1d8451d85f5099a052442487d310162874164893505823b7c11989f51a323472160cde70dca1b24366870b118a15aa124c249143a1b943ce84051476168c42488b70db60a5426683ed0fa6263450589dd11d6174c2fa8c79065e329c65a8a3d17ba049c27282c3066e20b441889a714ee1fe441c88a106020e9c5f688930f120dd439785d70c2e185416082810cd6122a2e9c761145d101626686e50492287436d879d031e30e40a488490fa610142e988c50d9a1e0a462c6e516961ce46ca85cb1daa15f42bf88c48ba728bc3e9898d11d6289c633882d1072301c2e98892918b1b9437e86d11aba0c3467d44059d3e0e3c5a587390b5619c40d3438f8e3a1c6c0d3432f881e29bc5f141a58612340c6928405034a0e3c19747e583c20662124ca910dd6092461c87e50671133637284cc916f1c4438789a7080e28f2266c91315de2c1c2668876909310f4475843b17ce07ec5178653108f1d6c51e479d8f3a24d2411c7010e99174e2e98a3c90172a443758b0710ee202612787c582220ce2164c6e5186a37b43e24291853e0b241484807877a2d4c6458cf7049e03245254805881229ba401c443087a102c5f347e5822221da3e9c3070dca1f9419e8ea7060e1b943f2833b0fa6063c40183070dca1f9419d833d006e1bfc08a80c70865200e18386e50fca0cec19e803715221f123f2c7e5145e200c6978a1c90071f9451786e50dfe2e1c38589131006001449a83d3137d200e3f28a2f072615042b4855d1226289c00280e509ca26fc1de83d507a2269c51d89550e22168c3348ad28fcb0e4c3f28a1d0fae0ef41e983d507a2269c49a8a3b12aa1c442cc8a3513ea153c5f847e58fba0f544df875d147a) (ReplayFast.packedGroup 6 0x8cc45f852110e9078e008800f000e2244024804b0eba001442d88b51abe05bc0f18201023111ae6ab8049000e012c007816f03c6354c0ff811888a304bc223c76111dd1056203872510450e3e47980490022001c025800f148e041a1bcc3ed08750d9e2ec8572865f1ba452b42dd8dd22d3216cc39f1ced06fe027804b037d0aa646f804f0022001c025800f10b604bc38084510a7e1d2c3678c86850f04bc5a541bf8d721afc29d40ad91821bfc05640c99792276c61440ad8022001c00780ad00320a4c0088007001e2304064885b081a2b2a064c011001e001c08380ad8022003c0038287112206fc05688c10092012c15487130eba23240648a47117e363c2878f150182237c2a080eb11a600845e688e6855306fc3708011000e003c42d828711222304026801100962de478a8005119210341ae4287850e1de447142878022001c007828705271d9c444428791820134025835d081a09263ad88f2837f230447781bf11920134025835d081a1d5c47941bf8022001c007875d10b606fc1178f14837f23bc460804d0022001c025800f06c61b045bc8765003106ee47981078eb60062064c8c1000e32b470140ad9182025c04a808d009a0044003804b001e2f6c187889511e602b41b384010eba2222056c6ff118100d600b8292805b03240784021837625540108a2f005a00d44df820d0ad210541ec83d7147624d4056858d0b46184450e82871502041c6b985a6815b28d401a89bf037625540108a2f005a10541ec8a3b077e269c38880ad12e60bec36c83d7126a0e4c0df86630eae1cbc51e88a11aae20c450e80ef09ca2a243118cd8837706ec29181be837702b44b98a35047a09241548a1d01de24d406b8021145e00b401a89bf041a289c16c8a3b076e06ec0b58171016a0f044d382fb0e2202b44b98a0b13ba23a42bc89f485b302b44b9824905522874077893501ae0084517802d006a26fc2df86e10e810aa612480d7050f00b40108a2f0aca144469786e315021b1c1d84249852a0084517802d015a25cc51a86dd047a15a41248a1d1a5e2a043c3898d15ee0be449a83b5065a1f9c5358287147619b43bd8b630b1a115c2d342878d8e1bb2124c0ad12e628d411e832f037f00845178a27194e277c35f86e114761d5c3ed8a3c837700b40108569145d03561e18685087a0bd419b4035806a1d8c51d405b8e4a1d343a7805b17760e241c3831714fd016e009831514fe0e2a01ac021145e00b434f8ec2805b00b448980ad12e600d451d86d90d3a26fc4fa805b037624d40df8a1d0b46035441b88310fd6228461e86af0f721cba0dfc021145e17343bc41bb922600b434e89bf004228bc4758025134e06ec50e85630dc61de436385b8837700d451d8913005a1a744df805b13ea02b44b98c950fd21f9c5438a6b146a117401481a78d620d4a06ac553015a25cc075848a80b702b44b988eb07720e842e98934806b00b448980d5004228bc370802d122602b44b98035143a34bc2db898d04ba19f44d3805b0d8e277c00d8acd024e0ff406b846b138d016e0108a2f006a1de450e4035815a25cc36f8021145e1b840168913141623a423b89f50aa6016c51e812f006a263429b8a2709ca01745fd81a71b0100d601a89f480b7016c4fa41a78b1a19f202dc9130aa602b44b980eb0dbe008451786e1005a282c4748c79194e00d44c6805d199a163412e867d134e0ff40df403580421b846538a2f18f2244c056897301d600b447586ff11b62ef449a8a35134e3b4417d839f050d00b64898021145e02b44b988eb1be60dac4c686ff0ef200c44fa8a1d146a28f4075845d0eae28ec3708ca71da220cc53582a9176a20144104021804206ec3ee89f50ebe28742a780ad19a625cc010805b131a0da44df80350dc209243ad8a3d003604bc53a802d146a20cc22e8a6b05520f641a384b9034d0aa6056897312aa199c5b140a18e061c64206874e80b700d42fa88eb0d66159c2b0876114761d6c51e87d70a2a1bfc5918495081a29d41ed8771055217bc04c8688805b139401a858d05b900861bc8a1d015a25cc51a86dd0ec228ec01682d9122600d42c689dd11d623a437082490a8613944fa8e7b09b211742818ccf106e20cc3f58a6b1afe0e3c3ad80210472255451e87690f16016c0508767137e1ecc410438f8dba15cc11e866718210de616c875f122500b616c8913006a02b44b988eb07260e3c51d8a0907720e841db859d126a269c4aa81ff003e0de40d58e0d0b06060c4178877005a12ec0d3828b0b0900b6475882f06f200d42fa844705660adc2e48285005a12c405e809e871f0b644898035071e0e4c05689730dc21ce46ca84750f3a26fc0d383ab0b6624d21c7c0ad12e61c7c1c789a70b8e0e7c49a44758dc2092429183930e72365442380350bea1bec53a8e0f0c96069a16cc035015a25cc3b387610eb626fc51d8a3d00361b8428a8a7505b20e4c56484b9034e0d1c32589551a8e0e7420389a685b300d42c680ad12e61d8451d862505b2156c50e8b17103239ec370875b003605242fa89dd11d21c2c2b58a3513ea148c22e84d916fe180c02b847d106e11d43f5880f1e2230f22adc767137e1d6c00d8035147a29d43b08a3b0a2a1b8431280ad12e617040d3834712aa156c192823d1469156e3ad8761147614543b389bf0036)) (q (ReplayFast.packedGroup 6 0x16d41c983d907b62544498823d01de2cd476845b593e21b8470e8a230e761c7438d8243075e254411e832301ae03bc5b589308b3b27c4516858d051a25441ec81f702361b8470e8a2309ca1b7c22e85450a0620b427b85658c260082290c39f06590a363708e1d1446139436f823d13e211742a285031d6e20ca032ca310a4201944c18a2d051a1b843ae89bb004201944c183af12a2097408d84fb0636243c2c28dc50dfe15944f845858dba176422443af8dc20f641d78b9f16ee1cec00c86731d01160e093873c80cb1d744dd871b0dc20d1c4a889f10b06008437e8a231cae019451645838eba26ec38d86e1068e254427d80210acb1b84516870b0682395c032c06510d514865188a330a2a12dc48780310a42159401c89ba8acb1b841ec8347130618ea290ca33146212dc290811b12a200c41ce82fb145a156e2b985378fce29ac53080208a43006c51986970a6e148420383c300b5148629089ba8a6f1b841e68d770c7619c44c14521946612dc487836f86de00e225bc01b150112d67088020893f31e44b7433388de1bd4199422d8dba08b224dc059174d07de179845503ee08ba24ac3091dbd000e001880281ab000c06a4165800605920cdc00303350bce00182f2891f000c56a42c980060b2214cc0030531122e001880688eb000c3b543eb80060faa235c0031af500ee001803a88ab000c342445380063642228c00315810b2e00182ca889f000c6d2444780061252222c00315fd00960018024871f000c5f34159800605621c2c00318e509b6001826c86db000c46d43658006381a19bc003180d0b9e00186528553000c600429380062fba141c00317c509260018962845f000c41742158006113a102c00308a907a6001849a83c7000c22941878006061a0dfc003117106ee001848e8347000c5c441a180062c42096c0031655041e0018aae8193000c3d940ad800604b2054c003168d027e0018b4e812f000c054409580060cda046c003013d013e1d184b4809b000c1e584b1097601ec0c081a1105e27ac15b8205050a0e141c180e1013d012e0718d1e809301243ae803910b501260018049111e10a4229845506da36c4656875d1672216a024c72b0eba08bc42d403f87920d92008c3d50885003e2e78746800f2e6c3974003801e001c008803f0032012c008800f000e00fc00c875b0e0e00440078007009a22340dd8889007e0064422855509b200844378613015a1bdc42d80310006013c0248879024e35b4237876105ce068c12b82550856223c1f684070f4e205c647811b1a6621d402b81e51b06070c06c84448007000c3908723093d013e3848011001e001c026888d03762224437804f0cb2198c333888f0c8e213a027c011000e003c42d804f007e01342b58523011a025c04a8ae10e1222340dd8889003221142aa84d910de0084708876110ca2b5c4478a8710b2220468e869910ea0b7c1ed84430e760aa40ec858d1719013e0088007001e2114437808d012e0254570845d0db600fc026856b006222340dd88890032155426c80210c2602b437b80030cf21e8c20a849f02361c84180882307da013c7088c5f10ba18dc685404f8e1200440078007009a22340dd888910de198c333888f068e213a026c011000e003c01f8019108a1364010886f0c2602b437b8097012a023402685410ac2159c383887915c21d6c237845d08a21394064885a809b0044003800f007e0064025c04b10b638943b0888e80970044003800f007e041a024c04f0096156455e403f8022003c00380490ad222340468097012a158c57088450aba21e42728541015a235401f828311060dac36f805d005221ba024c011000e003c0df887903c607a4773885b0eae223a001c8d3000602b446a803f0022001c00780490a8215a42b1855d1e2a224423a88de8093000c0df88df0a42078a001c8d30022001c0078019009212dc25d84930922025c04a808d00062b8437183510bde013412486890df638c2026c011000e003c22380188007000c00288c90022001c0078019009212ec32c80ad11ce1b6c3b088ef0dc219cc12e88bb132e1d6c14388bf06d611245368420800722d404b8095011a01345708567000611ac1c7404d809a0e3c0268011000e003c00c84930922025c3a186fb08d6158434484511c1d01360088007001e00642498491012e22243ae885b00361a2429b844680930044003800f0916006402682928007025404680490096159c00182148a6f1c6471285611c1d06ee0088007001e1d7442d80ad068a3bec01c404d8916124404a804d0bde0044003800f0032124c04b82490df61a243a58719088d01360dd88d3009a22d42b0846a809b239c008800f000e1444448845d0db6013402480210c2614dc708862f0cce08cc573884e8a6f0044003800f11ce1444448848b003221945438d1d10ea2e2c22341bb8022001c00781bb0917122c2ae81bf837e31e2245c8df091614862b185b50dc6124404a81e90e1617cc2d384af0c11122e05688d5007e0044003800f1122078c2a0856911a63c5423ac283117e0dac07586df00ba3b444734283800a2324056812711a6013402488cd11aa00fc576802111ce22ec602845d0cce08fc11b82831c21078e008800f000e224405680490096078c4648a471e2a234c01088e70d1a301406b80eb01ca) (ReplayFast.packedGroup 6 0x2a7454243a793e210ac4d1801312de0bec060803504263734516818d12620e9c50188e1075e28646ab890f0042038c309846f150a0fcc3f087e709d613b453d8a6b10be11cc6df8e1f06a510ae01a84951376056c1df82ef0e5610ec2038d9883ef0efc0fb418d892a26ec0ad83d705de00d40ac842a812f002407f807b0319017e02f809703590ebe27283ae892b1d8c01a415b82b611a6009896e88ab168c00343418302023218ec2091d710a861de845485130c1c58d8ce10596068c5d2816883bf184c144821682b728b44a882a113120d040ad89f1047a1bfc01a83b70db203043958a0313aa23846cc84691a9228640ef845d10ba219441c8a87092a1c2c70e854114460c7427285790e5a140a24acd491432103437f86c10d760d845ba874f023a288c2e785451681056e4a8823d006a19a41a082a113120edc36c872b142a36642348d491432077c4338ad70fd62284224815b0226268c66583c112610d061508989006a25441db890f068228b411e853704322d7477c8a1888571d5c519434192a20a844c489f1145a00d4334853708563a1c2a080350cd21bfc48783b70db2030442e8757146600c45ae8b59142a0d0435a8b65004110ae116802087cf07fc22043af81de168c5dc42a192a20a841b4836b121e28b411e80350cd226ec17c83b70db2030401086131b7e1d5c4338ad714d628cc3f588a11aae30b450c80ef126200944d187110d6e140439742a192a20be415087e714d600d436c8a2d0cda08f4198c21700410a8601a83b70ae628b214cc1bf045e0a840c0847482271b6457e4053806a2a0437d8dca8027014c4878e8b0042014c48786e502260c2c0098e51067e042406b8a1900a6243c3728035145a198c30989f117423874511411393e228b4029890f02261b9474680191c721b2473680350cc6014c48781130dca3a3400c8e390612046c38883930a82159c50c845d196e168c49883d308d1044e01080350eae28cc00d829913120cc419a8053121e00d4395824b1ca204cc34a87ab02260f9a14cc035145a198c029890f068a1bdc7288e8514460a6450c89f108de089e2a28e0a82b700d436b872f0ec6168c58f893081a31254203815b0e4a03420f0c70d0e22046c1de8495080e056c068c43b0e9a089c14f8bba80a700845168053143200144dd80d11262039401a85a30c2627c4265815f88ba141408ac83314d60d4a068c3d3186d030e2d18bf080a7052401a872b09f628b436a8021075e15042ac834119f227c402980d113760e4c1de83d307a2046c49889510cda045410c80c313121bfc1838a95046619546cc82531945030e01a86d50c26009c388846f11c22754501812706021e4c55d84ed0eda030c1fe83fb146601640f0842b0f4e057a10cc0310425045601a8a2d0daa0ebc4f88053137603441e989310042184c1e88951004e0ef408d8711072613ec1a0846f0ab233e42a0814911c2275406b8f01043216e44c4812706022aec276876d022a049c2378149006a23845018a33006210ac06187a707f601640ae45b98dfe32c21d7cd53042728cc08ac7570069034645380d080a705243ae8587146500d608a89bb0eba006c51980351502161c4874035945a014c4a88667022a26ec3ae801b146628c401a896f0dd22864002890f1c3a39b4511854109ca27c40108cf9042639142e78ef310b9014e08a89bb0eba28c428a801b146600d44b786e9052a0f7c31d84b90e72358c2d78052822b28c401a896f07aa3a2c08a85b9006a25bc51883d50dd20ebc38586c90d861ce46ca8de70f0603446f543af8b7224c448783af143203942a081150b1a00d44b78a3107aa27c40108a2d0c261b6c22e8505106629ac708862f0cb208cc11086cd1dbd16d60eb843c875f045428985b4822b16e401a896f14620f54374863b0e761b3436586c30e3a2bcc76f83af022a2a447284115806e1ba43858115018e09bc2b580110be235721d7ca31006a25bc1ea86e90e761b3476f8a2d0e360ebc4a8823315e6035c361870b0ace387450c8a23064627c22dcc03512de28c41ea8c368b6b00d44b78a3107aa1ba419e8339061a3942068ca91003239443e2403b807603422cec303009d096e165816e823f214439e825b023e320a226c7030d250e2e04a838a872f0f0c22a42a383461102146c3b51ce1090e09b835c83bf28b44a886670899019609b808c806b019450c8a31018200d4214875d000a0e5c519801b121e090c0ef893101de1b8470e802113e228b4511861308de3b442ed8d4f1059077e4a886e107c63a4431d81df0e71090e0328a19006a001448780c10eba28cc51886e1145a389470e802113e215041518a22806b019450c8a3113761674519801b0a2a00d41218a2d12a227c437086df08ba08f4146858d04ba18ec594811b07260f6c32c82fb12622d8c077883484871b841ec83470c7612e453a8242806b28c40328035143116764dd8a190b3a00d6487803513e112f627b885d14c100d60758a2d13761b7c22e85530042184c2da858d0a0a20cc5358e450c5e1964119823d129625441ec82ef1042088415b82af0e3a1c6c25e82d3006916d6309845d0dbe1b8412e811b05f616d4209873b0cb21c6c70883af10ce25443f5823d108116d61c983d90d360f1a2ceca2d0dbe1b8470e8a230b3a097408d82fb13e2))) (q (q (ReplayFast.packedGroup 6 0xe465743ff80720ffa1fdc03907f507be01c81ee8a8700e456344c9807231ea262c0391019130e01c8828891300e43ca408b8072022a243c0391049121601c877e83e300e45ce41c780722e4a080c03914e1034e10781a2813f0f5462440898eba30fa043c09f0202021c07c810b0112222204fc101010e0404002810b01f22234044c3dd114d021e47b8005128102161ea82dd087610f4176809f18b21d4201cc039141e173406989670dca00e45078489090e12140448087010a1c2c2a08a0713d2071c78e876104c5071e01c8a0f038e27ec36b84c5098607c422e86a50cc6317a0e3c039141e1d8437182190e1600e42e68a0e831b155c05d85488073071c0c680210072259c37484c78dfa111e131870a84270ebc20941c7804200e44b38447031a1ba437e870b0a2227a4503854113f61d6c1098a130a2a1bdc0e38980888f0634010803912ce1ba43ae8a130b0e387448341c7804200e44b38447136506364ff80210dea071c5038613031a21c4415854313f600e44b384c7099227a43ad8a130e320fdc483876717c226cc4c0844787aa111a2a1c4c7098a150c63a41c793fe071c4d980210072259c1ea86e90b6a241c14f820d0e16110c364826f1dbd16d601086f50912121c2428089010e02142da8541043227a44fd8213195516d6010803912ce26cc1ea86f50dd2131c262870b0d921b0c19e8b4b01ae16341548a0713f61b6c2a38642838f008401c89670dd21d7400d870b053e08640e340938b961cec04981cb0b69172e28f84950b6a17ca0f8c4c7098a130c0f845c983a61ac462f45bf85521cea2dec6d50cc116761d1859c89031bd45b241dd87fa120202ec36b00b9070e0ee81c281470dac051407986d601e21f9c0c107e5126e2aa849a8b771bd43e3457786d615da210c667084116de1b58f2a8123107404845ad8dde3baa2c3c1490b0d112636e84488b570dac32b457986d63b4a2b5c2a91c8508462fa82108ad317d42e545638bea15aa26fc5f509bd157e2fa85ee8027183c009455d8c1a004a2abc60b0025152630480128417082c009420f841e004a0fcc1f9002507ee0fd80128a6f16b4009451f8b56004a280c6070025083610680128997181400944af8abe004a24ac601002511a62f3801288cf17a4009442b8bc6004a204c5e5002510162de8012875f16ec00942018402004a174c5bf00250afe2ff8012855316dc009429f8ad2004a131c55d002508662b18012840f081c00941c7838e241a0f8c4e51ab5034e0108039818200e450380d303e226cc3ae83691426006c4c08263141e08646a4870b13f611dc4f487610d7e084c00982bf0a8a27fa131c1f113661d7400d8a1301a6281c06086e11d860fdc70e829f002507c60698a070182098c5098d5713f6184c4f481f108ba084c4358541161238941a98a0e84c7034c50384c5153e21ac5848a6112921d6c0098d870eae283a069ca0700720304483836b130200c450989e90eb6004c697826313f500e650380d3007203043098663031a1d5c4358a13161227a46ab8e1113f50a7e4f48bc3042627ea10cc5690eca004a069c0d300721d8400940d3920e030410c80d30dc627ec50389e904c7154c109421980721b6426384c5018215042ae856313fe27ec4f4800501d63acc4d986431086168c3f58929150a009408d40d3954e260463c8907098e13244ff89e901a6281a01cca0f043227a401c85410dc231e477389ff0a8a27ea10cc9e90072004c2a7854913f614444ff4039807227ec06089e9140e084e26484c50986184c22e8c2883e3184c0c64039941e07c400d8a13098e13240608a81120e144401c89ff1366281c4f48613031a2f844358981161210345308821129107c65078f030eb6004a0e3c00513f506fe1da8572831b1314264863882bf365439d86710aad056e36e8537089104fe08686cb0f5a170c233851e825b15346994115877e06fc1564097877e07cc154822f0f4900f614f81be8027004c08a401985ae098a009c15b002624c46d9896f027e063400c898906d22c7c14a89bb19b6110a00cc13f002624c40ad815f03e2025c72e8703025a209c00c8e4f049a018403d803d04ea0984235808d11ae12bc26f412d802624c40ad80971cba057c0f8841d025a018c0e380191c6e0d6460b4097802624c40ad815f03e204fc14a8cdb03fe101421c80970346006412f8c1483e304cc0798e350f5602343e684091cb9057e09f80131262056c14a809903e204dc71b815f0032393c3d58e5d19b62be20afc137048a2c543da840b1cb904fe009893102b636cc4b7818d05e20bbc1748053137639741b4875d1312006c09681371a7e209c71b8e6880a70bc4174808c806b0b2c1308b671635004e0108a2d002625bc08a8053006a184c1098d57143227c42d180ef02bd045610c818c80a711a408a8a19063606344f8847700a6243c0188eef027e3712029c11500a628621d3c61308e6311431c8825058e1f4208ac0ef006a168c36c8a2d074e1aac35689f108ba045428541a788ba069c28543a7806a00844f88a2d08ba184c33183530f62044a0c6c035031a24c421589a30426004c37d896f145a37344f883a70a821c2c37180211432184c077845d0fc629b454243a793e228b4009896f0856268c0c68931006a0e9c51185111432168c077845d0a0a) (ReplayFast.packedGroup 6 0x25c126885a807b00f425d8509017e181a01ec3bf007a2a5c04a82ef050d00f602683eb017e28fc1448a210dae163400f83bf046600f404a840100ee26440d580d702fa00dc4bb885b01e6245c6e78b910fd22a1c14d8509052e101214dc58d0a6e0a5e4fc8b7f147101360c2804d0a1100f61df803d059210e2026c01f0306013442d42898b8616c42844287803e29cc15b82af00f60a2c42d8ebf0a11057e28a815f0e7108a637089c30a2a0d1c2f0873a819b03045d640bf8b66381204fc289122e027c0028a21017e37bc27985fb0ece086205fc287013e0a2448b800514421bac668811101fa012428885b8813f270c05f89c3050e027c51f8297077a033435d86c316a6322c0bd80c71bdd0336143830708020ef41448b5b0d0e34f413086e50915027e49c89c3050e0c1c14489170dd20a6c04f83d51bce288467a8a390466322c09780cd0042108c2268a2b0e0a1b4476a82290e7e124c305444d8b32151c27289d313f1108e1ea83118ca618fa14bc9ab1272270c1438289122e364c38887610dca2a9c2638297014a1504515886303990a6e1ea86eb15222c1c6f787c510b50a1e1438a210dd6006c385821910d20a5e00d86eb0e160a5c51f851507aa2d2c54885131bde17a214bc6eb0be50a1e1438541003639b2143ca3917060a2448b800513860a5c51f83d5025e1ba4143883314d61ce432c80211c2227e214bc761052e20ec144891713221b94263802113f2309c51542878512245c002828713850a5e1448917000a270c52f8287852e24e407285050b1a168c14342978512245c00280bf13850a1e1438a3e813f1ba404f428980361b94714829712b20f7c14442979472382451089f908ba1b9400d86db1c3a39b40108a2b0a820a7c309846f0cce2f62144ca3f0ec20e9a07ac0f502660a22148c6e705521cda141c3110626216a11fc409046f098c29a41b5889a32646a040d18a3e0ebc44c40a58c1226dc0688a1f07aa02944cf8291033d029611b8609136e034450f83d5143606d405242378c1226dc0688a1f07aa1b947848a210c46354c14b82e70a02110a052c75b014a0b7c21d83ed0506253417286e51e1224b4010866711b227342638653142e2614180823710ba18b44f6846116da16743ff8872846f29ec5b689ec814b1c4c010867f050625343728f09125a0e8c33380a50d3221f4442887f114a1f7c584829b053a12ac13e827900d208fa052c0210506253433380a510ce21cc3168a9f08f227b2052c713004219fc141894d0dca3c2449683a30cce23644e687ff0fbe0a6c14e827d04f2129c052806b046e229411fc75b00421bbc37288d9139a131c31f8a1707da20043a342378cce217410b86a30eb616740f0c3ed0c7d06d630489b701a2287c1ea86e51e1224b450d80210506253433388d9139a08cc11f8edf05ee1b24366870b16961ce46ca867713da12743258569098e18fc28082bf142e0fb4008874b08de0b7c5108a9f0cfe21cc53d87ff10fa167426e869881a303443ab8a2081a318244db86fb036a267c1de80d0836b1d844f68283129a18244db86e5056a286c33384c7142e08dc01086131c4211bc0da821710ba1a4457241b58dca131c0108e211aa60a7c0188a171216150437d81e10e860a0c0da894c846f18244db86e5098e285c6a9829f121627b42a086fb03c21d0c15a8a1b0506253446c89cd004200c47108489036b08cc11f8237036a26141838bb71562103456f8a94836b27b4237861311b227341808d6d024e095c1298abb09d613b43b6884b036a128c24285df09ba108c5e3812c89470c043098ca515a21fc443386490b7906d6028805904ea12140da838e891311bc30983a50cce085c42e886710ca2b5c53b883914f61f7c40f88a10c9218e414d872f0d1e1a0413d84a30ade04b401c84c500b2329424446098eba2884304875d003639b43b3829e85230a0c50f8abf0e3e12340d28b4a833f0c2421d843d071e067c0e286bb0e4e0e1c5a98b07052119561c784408ca7068c10780028c8f05dc0bc85d28c7f10ec21e81fb071d188e5108283143e2afc311462588220e3a311c515052e0b746ca86118cee182e24e85688507182c3728611136e0f443118a210c1a0a0c50f876103f6083c11780c90875188e3ab875b143e084c64e87388c231b94305875d144218340fa460f881214d219bc3d10dca33dc19b460d87be2b22305c60b143e19cc338889907be2afc38e873b0a3e1d6c3b38a21003629d44db460b8ec626dc1e886e51872182c448825110c21d5c19b8a208c171d8c4db86e507a20c3452846098b0e242a303c491093a19d2302c1fb041e0232247c3d7091d18063888a8a8bff1c04204874e8bf31b641dc80a28beb0efc179843b041e025202fc729030a017a044c51f075e02222f9c01b0ec217c610c870a8bdf204c42645e987aa0ce214bc719169505b614b8a9b02d9175614f8e6c8b6f11bc26c881f105634cc295852d00ae13b42ea876d090907be06086df05f60ca43f08a77194a17e445185b715460fe405381ee8bcf13942a285068bcb11bc36186cd14f635bc64d863e8bc71b0c1d78c2b074f0a7c385403980720e9a2cec0390b39045e01c81168b7b00e42de405d807201722ecc03917f1013e01c804e8ba700e452d45cb807232e20e0c039038116d601c8c128a93)) (q (ReplayFast.packedGroup 6 0x392c06b80e51276338c48c43eb8cb20f2c10c894d128e098c4a7854103a6049c199895287970d6c4ab86e103a62a9c49e83cb0d861bf400d894f024e0fac32c895307fe25342a38333128d0ffe1ad8957063e074c0a482a904922d2c01c893a87d70d6c4ab831f03a60a444a58221129a24fc1c983d507fa1a0c49d43cb86b6143c4ab435b928e0d6c1e583e78b9a1c2a1e5c953004211dc0e986b90d7e1b94371893b129a03ac346894f047e1d5c4ac435b84c6253c10c894d128e15040e989530cc60d6c49e8127066600821c5c05d00510d6e131894f043225342728947063e074c010868d1c96035c072893b133a3b7218fc1d304bb09744a042f383ae0a6215ec6e10c7612e43088ac8856f01f44a584bb0c21074e47b82b703a6256215bc02112a6251c3ae89410eb6083415b894d057a1d5c4ab42bd8db6000c49e86ef0c261b8406a8e1d127e253c180871309ca395215bc29f15021b1c361875712ae0a8e154858a83a7008437d847703a61afc37089570546253c3b0823e8547074c372893b0dc2255c37d8953128e2a044a6829b8a8a11bc06086631c15074e37d8953128e184c540894d0db639d470e870b129e150414f876108de139426c895703a60a1e7198c5e80731cd401089530dba030432c8393128623dc12e894107860f6c49f891905f6038c12f89591e36389419485410fc21fa43f38947107229ec3d78a6b1c22085c5b1894d0472116c2888219129e11bc2bb8bd30071097e07186dd04be1bfc37e893d129e0ff41b58f1284bf038c385825f04d31d6c131425f928e253c3ad80410432253212ec75d0b0e2562027c06b00d20c04027425b881a2c8c3a887230abd09163028440844b11bc33f8747115e22b4415881d0a4e1ac42d6420b888210ec10383e88413151c33681cc8377154c06141b58fd21f9c5438a6b197d03d636e80f483470a3c26d82331b15058e3b3875d12ee0a7c7128162831705e40ba854282f7000c7724137826e158409b870518650596031820b02dd04de09b800313721d9c14f8e25057904ee38183a6826f000c4dc875d1455010e3758042826739644bb40f585f609a2040c45b0cde317a01ac71709d62aea001c003010200d46a489ec806b00d409d85611636096a01ac00313e6000c4f784e501ea259437f80350042184c36d8137026621141128245104e35044a3840d13f212f44cc41338db6008430984e5000603d44b286ff062604cc34a8b1b02f605944fc82cb133203cc0b784f7124e0a7c4168bf2826f00840018da913de03d44b286ff006a00dc1268165128e04dc1c78a61031621941b6850f150e249c5f9829e8317000c07a8965128e27dc010861314c21d5c42e89f914f610341f3843b036a0fa207ac003006a03d456e416596360b2c0b440ad85f61482001c00302762c6c12f82cb0715000e12e813700060594010838f183a2ecc14f85670a82047401a8233015a040c141846f17be062c08cc613168502b6001816504ba04dc1c78c1d053e04cc01a8233004238645158a251c7a117436d861312da18bc4328a87148a24bc1b687591451000e04080030412068c37f80ad0d822a9a081c75b1471020613880348007000c0d182b68007000c01a817104ba04dc1c782330042307404081030eb628ac7398a208103097409b838f006a00dc09981190496091c0dd8080823300d401b825d0266352408c408189be02043a9400382e2097415b840d06b600d401b80d704ba04cc010814915021c2c0018e6d02321b840d485570b9e0a1c5158a210bb628e2143c2650eae1fb42ed8a1e84cb1d5c51b425d96360b2c12f816f04be097414f425f806a099403181a306b9097658d82cb02d200d458d82cb04be0972141c75b1441097e1378c1c84bb00d401b86ff0eb60a0c21942438eb624e201ac02104ba00d4121825304be0a1c151816f02d2035c1798a8d079630bc70c892f053e0a6c512831f10d50f2e143803505460e2e2b0816e85e700d414382a302de0bcc14f404f8606013a1c2c7c30c910a1e12182610709090e01a8003050e0e3c21a8242870b04dc1ac8b5501190bce291825d00421bfc5408bc30eb628844fc8a3909b21d840578a3f0b320b261b68938858b1d6c42d403582fa00d215bc2b70881097612e8d3f081a2d5215bcd85071d0a8e03181a304ba1bfc056429b9456308451242998afa157a12ec25d053209d401a835708810a66364826b07090a5e4bb89ab14722564134c39d19bd0976364825d04d20e12144c0ef06450a1e13a825d806a018c15141f9841607e404642498dce16fa0cec725079603cc67e81070832106c0fe8bf68337072404641838e3e15ac373873a820b1ba41ea8aef1bce21d475681050bd105fe0c183bd02fd060e673899282fb0bb4165415d9a4a048c37488fd1326379c2f48aef1789048e1e483d5132504564ad888b123902be272846f03a5029e1a682c501c6299c3f487af0246057403c80a707fd00f639583a1077227f44d5803d1271025e18684ce80fb1b8412e404d877e0bcc177879f1042025405780b318c500f600f803d092612741458c5d10b601ec1268114807b0efc01e8299009a066c03e85090e52061423a807700f609241c5407d803e01f40d781830302216c01b89eb00560adc14284b3017a0232026c03d003e1e341f5819d0306) (q (ReplayFast.packedGroup 6 0x1d744af80210e16127c36386c305790096012816312bd0096001896512b60b2436986b90d761afc5678d9f02c2257c0e4802112e2198c10684771c22217456b88a1004a1c3c38889770236101c3a7844105cf119c1c740258dee184c331802512ba0c043c484e512da08fc3ab8976804b07dc012803912360eec57d42dd88ee08fa15ec2bd0eae25d2164c3e712ea0b24165ce2512ed0b264b2875d12be387428786c70d86008415ec96d12e21d6c1f48b6d054621ac711896a8487196433382279aee00e2108c419071107263b08ace80b7101c410805a82b30b24165840f05da10ea04dc2e702b100461b8893301361b9400889370cc607242638021124e24bc6e0846f0422089c49642118b9a0efa0e4c371013600443b08936820b2c1c18f40118dca10a46f38c8d063e029400882dd08261ce449c8ecb0eb60eba008c10511ea00842148c8d0dca24cc32c8011098e0c44493892f123a154c0938332802310a464680110c76090a008cde70852323418f84bb0e6215a41c68429191a1b946ca8b4b020a0bbc7508821068e0cdc00881c90f322c64108851e813724cc48d82fb06a224dc3708021124e0d9449c801b0a2a38941e4809b1c3a144401883eb15921cec6ca82bd0ce229d458c409b92661b840108e25079213642a086dd125e0a1c4968e2700620fac564873b01360e3472f864b02f90fae1c983d906ce00e21f4c6590cce1ce41f0c3d900710a1e237861308ba0a1c05743c9877e0a7c131892d11ea24bc075868c86cb246c1a88937124e008417d871306ca0f2449783cb8dfa098c28743c98c261b740608b6d10d62c243d08a6109ca00e449683d901361b0c1df43658e86090a1a8c91b06e21cac1a883e9052a0bbc3ab893900360d9448e802106a20e8438882fb0c260f243b086130cc61b74060892708ee0efc49685791c2223d442e829f05361e2468084e30c1d0f261d087110cc61b7417d80c10fc21f9c52a878914d62284314872f0ec213fc49683bf8dc617c21b2c9390036000c60e8cf30ec21814204809086a31d843ab893905ce0b2421d820f01910c7e5488ead0f8a21d2164c43d0c4a110a04dc6e70e760d1c04d428388a2027c4bb836d12720a0c1888a390c261b7437089f90a2214545108c250e72117427a428388a20b240018451122e0c4404f89770f3e26ac21480e30036143c2b18a39045203d401c4133826628e2136c3bf07b226a20f5c83909d61e242ba85ba83bf11bc2dd852d09d604942a141a1879209220c1c4e909ce174a0b6c3a30e2612641818646821f139c2ca850280770c340f4402f821e00ec017800b1362171401c807d0042046c1ce82fb06ce27ca087c02f0016043a01dc02f001600ec087c16d021e143c4af86c3166d05b610c89b107b60faa01dc00b007624144d8836b06da25fa01dc02f0ace2ea4363850e805f27b4005c039001600bc4db836d014a0094010898512d6267c17c839d06ce286a017c9b707b600bc1748207014a110c21e8311071e371c0eb890b053e155a017c9b707b609b462180c90505002e00583db07d6060a005c6e70016257c1f08c351c9a227a005c3650dce1714005802f0ace2cea017c31b10ae00c437f83511386298c3ad81eb04321462005c6e70b8a002c07d84f30a3600bc0188dad043100be07d86e70b8a13cc443400b863600e40058889005e215c37f851114c500be01c8b030072030439585671c4a37940108ba9137a270c4c984e30dba08f438982fb03bd002e22b89bd0796217453d800b04a600bc3c789b910be0082017c0c104ba008433f8496801726f4017810d06361714005803b11fe00c44d0802113862db46db403b8dce17142b38ba902da0c7c0b886c703420d7a005c00b00750f2e33383ca86cb00e41b283db07c20f3c4c9839312be26f417d855a87ff1c7c4d2436586ca0fae37385c50c2d0f2e11e862c86cb171410c82b683071b9c2e2818f040e09240c186cb0e361c741b282190b110d962e284130dce1a9c4a284bf0aba03ec07881ae82fb1d2c3a684110abd03560be80d486b718a45368a66863f1b0468942b78dce092420986cb0e363a0c28b425f88be174a12ec253183e008212cc6390c7a0b1c12c41d389de13cc36386eb060e0d9419f810914c61112050c01d090d00e618f80390ec2255a01cc1d304ba0c7c0e98953007224ec1ea80a1123200846f38ea304be25344a383d50dc234744198a6b0232384411986591335097e5488111109d028601c893b031e0f543708de71bda335201cc6e1056e24f4553854112a61b7418f81d3029200841b6879f123224fc4a384d903ca038c17d839f04be256478d85150142114419485cf00721fa439b88590b1a17f215bc31f056e24641ed826d188603241ad42b7831e254c18f81d30796253c2888947129a0adc68e893f106e0e7c3f585788797074c071831f03ca254c36e854b0046028c1f6839308760b9c1adc75b12b10c7e010835b12ae1b8418f81d302920f2c2a082630432253c4a684e507d6252c49f83ff04421cdc1c983d507b6163449d891901d60bec5dc8f1b04be254a1ffc35b12ae0c7c1f5894b127e0f2c10c894d0dc2074c097871b0e3a254c40a821317160e4c1ea891904be24ea1f5c6590796098c4a78219129a13944a3835b12ae1b8418f81d307d624f44a986131742) (ReplayFast.packedGroup 6 0x317401c401f803e00e21e2cda100710e5e650803881c3038401c4389982e00e21b2c82100710a4e1498038845f08bc01c4351984600e21a1cbd100710c8e1a1803880ef01dc01c42eb85d600e2145c28b00710c7e3388038854f0a9c01c4305852a19da03dc07b00710bc61f1803885df0bbc01c42b1856200e2159c2b300710bb63398038855f0abc01c42e7879a00e216dc3c500710936126803884a3094401c42ad85e200e2125c24b00710a861eb803883070f7401c417787a200e204ac3bd0542067c17a809481b31b7c38885a30a0a20dc41887eb1142060c05640c5860a05dc06c84ed018a210c29541c387f6070c242428d853e004c2ab84b109c1060e0c186210225060e41888a1105a08e412086df01821c4417d81130f12197c3358182850b0a1401c40d581aa0e5a0edc2ad007106f609b897a807b1cac01e8968818f05bc0638170832b1ba41ef81950e76147c294419b814a25aa040c4d5010106363e48526810b0f7c01c40318142063448b803100422444042876711fd02163cf8451081a021447e88f905f60faa0c6c75b0141058e180878881431b840b188ff0eba245c28a801b051a00e417388f9037a028439b86710ce614f4215874f0e96155c0c682db033502860b188ff0eba0b9c47c891705da23f417d839512221b7401888b31202163417482a903b623d448586411b2e2ebc3f487e7150e29ac152831f01423a4c28540a18d6213f427484e701420f1a18fc8ff11f21b743ae891700622ebc3f48a871d261412173c28d0072058c47f875d122e1b8430683df05cd06f6488821912161b6c131890d09ca241422e854105da23f4146803902c623fc3ae8515122e1b840188395037a1cdc31d865907c623d46cb81b5175d06f62c682e917d206f2176c28d0072058c47f875d122e1b841e68d7705cf18ec33881da851b058c47f875d00360a341df890a851b24140b188ff0eba006c28a89171222199c146890d004202463098090851b058c47f875d122e098c712421d884229b4224416392221b840b1821d00720f645bb8a050e7508760b1821d0432242c131890d120a1b8414686cd18560b9c47c83d515e60cec06b823306450b9e11e832301ae03bc47a8b8b040e0f6c5b4428d92162d2c39d88f907b608f447a8d970645058e10e82191216241422e86db04c6243427285410dc216342f1850307d2058a10ec21d00410a06536828c843b087437089d712221b8455388fb05d20aa40ed85e311ea242c1a386db00720a0447c84c71aa6243428789170d922bcc06b804112090a0617c8d97047a29841da8834843b1b841ed83d507860f6447a88f911fa00e428786c70042087407a8910843b035c6cb82a90a350246708809110b9076e28f83af0a790656374860c81170e7c04585430faa16440bc8717032a1edc3dd87f914aa076c192821d0501032e375833b01960cf216fc51f1af10b7651c875d13790b261f683fd1a6a10ea163c3b519d90af60028910848b1bf400d875d1371072617d839f19d905f605588fe82c3186432440e9848a0b9c3a740db86020ff459e4025804203a44b280c9004a25dc45e817d11f225c415e8dcd02c21504131821912da25ac5b680db10d505f616480e9804a1d6c4bb40c9804a25dc3ab8ace81231bd4237883914f635347594025812223e46ab896b12e2009459982c90a8215844b2896d0ec213640e48975050e0082048c6fb012203240e4870a819303a44b6809112ca0bb437d840902fa25ac2a982c70e9e0324107818d0026163426982dd0da61afc567823f12e211b422e86630b910b7637d80910e150b1e074896d0df61b2c16e417d81d225b42048d0881d3024437d80e91b3e1c2a074c02101d2256c27d809112ca153437d88bd184e20ec4b88b330e16036c56740e98122259417686fb154e10343608acf06be25c4331825316420082048c2ed01d2256c206809104c625b44b2821912d6150445e897116660af406d883b0df600841f88c0281d302444b2897102fa0af206dc45d09ca297c5848ed10a0632cc1a980e901b6167c2e5417d8122098c4b68965043225ac0108c2710762c247578970812302444b2409b8e4a101c3a6409192e200840be82df0a82184c04d896b0ab225b423786f5012221c4348863884b7072c220409192da0bb40a486fb12c222f401881df12b602446798c1d1816096c6a1855e83bf11bc40f849b0dea35b4093825504ae16da04dc2ed03921d841a8897510ca2a1c68e891b07b6026a0bec2ed039213642a081490df6008401889710c26077c3b089750e3205f41f4896b1666158c34c845d1c2219e462f885d063e1d3420a86370c6a29dc4ad83ed1c5625720efc2ed12e20724010861309b2258445e887d10fe220441c8a7b1612206c1a8896b0a2225b4699846f0dea217c02c85a908e618e4163845b0ba2077a1a8c7611c2225d438c83e882fb156437d87430e320fa434c867902fa124424e85af19d219dc1ec863a863f1bec5918cf30d9a14cc55842ed8b0e257a15ec2bd12be1d744bb82c90b0e23e2164c29f00490af64ba82bd053e098c10c88f912da25ac16482e916910b2615e821912d6098c4b6829f11f22b3c4ba82c905971a3401042c981ae039448d83db040e06cc39d8413097e325a15ecacf12ea05841654163906629ac25a416192ca))))) (q (q (q (ReplayFast.packedGroup 6 0x73a0dfc01b077d02fe00d80bf122e06fc14f82970a1e28fa14bc9f9017e245c0df87631386083451c845d1386027c4bb803d01b20be42b2802106a60d9c43382ef0fd6110c73b8287854200420dfc761017e245c51f81bf1dca07e637081d483931b840fc41bf8dc2027c4bb80d905f238744fc8a2b09b206fc00882c703920a1a0dfc01b0a1e1504370812f07b61cec2c68a39015e008205fc09f12ee036417c800501d6270c0df8011052e15443b08a3f025e1b841ed873913f21cec32c80bf063e28e422e823d036a0caa14bc1bf002200144e18297147e04bc3708e3f164d0a5e04f897701d6036401e8579147227e4331855308ba06d20dfca39000a270c04f897701d606fc3f487e714aa29ac4508a87189a001404f897701d60b3c14b8a3e859f027c4bb803d0cc6115214bc9c3025e1b844fc83e9096906fe04f897701b20be453381bf172200f41cf8233147e01344d5402f87520ed40178010850f07dc4d5417b8ec228fa06cc17b147e1d8406c41f985e21cec39c831f017d05ee4c8801b0dc21c2c0fc817b122d07e64c8809f004225dc0a482870022038c0fc829706fa270c1f0828283f328e44c8809f004203644bb876701ea07e214bc0d90dc22e640af4287932203641b6886883f3270c3cf89aa80cb07e40b8816b00c6019206cc991013e25dc4f288f1050e26ac14b8a3f007a006c1df8dc3147228844fc80210006117448b82db01d6154c1f180d900210a5e4c882cf1386000c48b809f12ee0db400880e306220f8414389ab05f6006c1df802116660a5a143c991050e1e7c4e182cf8dc20e6a143ca3f1b8628fc4c8809f12ee000c48b801b01360efc51c8a21005227e2016c02d0ab908fe00d829f0a1d081e1038010845b0ebc200417f8dca131a082c91514523c1c4d4403f8dd200fa074c715119d024637d83a680230044010405b803a1212008c01112421d7400d805b1272161c54088f480b724cc008892100b61d7449c858711ea24b449386db09b21d842a789370dc23874143892e80b70044490875d1272161c47a801b12660efc14f85d5124e24b4712870b004a24dc35f847700420a6c11f892e802300844998011123e016c04d86670122249c21480e90d721bf44978b6d10d62c241168e11004a041449640e98cce0efc4968e1110ba29ec5b6892f07961d5c49b409b85de0faa048c93300b6249c008891f1272006c392840701d200842ff83bf01360b3c497892d07d6199c048405b8022247c3b0893707861d6c49c801b00b504160bf8104867703ac2d183b90a0a2a742bc4337898215e2014c66d08ba1b5c075823d066e00a435a86b1136a30b219bc23d0cda20dc41987eb14d618c461641ef81d60dac0f742db81d6184c22e823d0cda0f1c35a8e4a83770eec0dd42098776082215ec9151452263c0728ed1105a20e4613802084ef0e841d28195802a009208cc915000a287a044c11910ca207c42e883908ba11bc147854509ca3acc14f847d0bee274a043c54d0dba13941c5408581de0362024c0e30bf1005e51284a51221003600b800c80730bbc221401580721d6c00a8337013d005601c8015181a00e430a80390eb61b9400a8039009202940428897032a021c6ca85690afa1ce418f801b138602242c04195878a0652125c2bd143508a63b0898e832b005401c8ea3010b02146064049802a01240bb808513821d8401c4183863e09da024cea301fa044400a8049114e2222024c3370092005404282290eb600e2024c24b007201240c1817715220ce4088885b0eb2223a0c1c0150829012600a8039061630340bb8ede802b1d9c01c400d802a003402440899a521d2a024c049111900e604486fb077e022437d86e50e1610140ca817d014a00e40c182db023602144e08711072615041318e9d0835094623784e508ba184c281882d107229ec240878917be217c1a588fa832b022437d85d500720214052800519c900e620280890df61b941df870b07be02942a08263053e06541198251057a00e419d888d122a0c3461a833d01ae0eca19dc6e5000a26e44d889c11112198c5c78c3510ca248454382c28073022437d86e50e160a7c1df80a5080a1d0c0978038832b022437d86e50e160a7c1df80a5080a0cec3668195007302840028038832b022437d86e506760ce4385829f077e101405280870612046c13183df08321c440ca8541014a0f9c33182bc87cf106c70943b391fe243448288f5076613941f385a30d56198c56942bd857a26f220dc0051372073449044199cc22452044c089080b10141e240898dca0e6c4e18089082b370c4e0440582ee092c31f82ef088618145ab82d704e90d1e38d834687cf1b6c22e84f087371d7400d83bf0e160a7c1be40898dca021444b80890e360c7c110405f80be0f9a164c15702f906561cd8e008073065401c42b7859200e214ac295056d0e3614a838c84170a54105400b852a002a017c295005d09b6136803882670a540994229845200e20cec19d00710a5e14a8296866f0cdc01c44019d1e00e21f5c5f50071057e0af803887cf31bc01c404d809a00e21f1c48f007107de0fb803880a7014c01c43df987200e20d2c29503490d1e1a3803887bb133401c43d98f0a00e21ebcd21007101d603a8038839f073c01c43d18c6600e21e6cee3007105160a280388793) (ReplayFast.packedGroup 6 0x1cc00f807b0a4a08140f18b3880f701541c9863a80bf0e5408d83ab002201cc02a871f07520e4c02f8181011a084407b405f8756004403980550eaa041c0074055875600441d683a9072610a4506805500be01ec039875d001e1ddc083821106820f5a03dc01f198201dc031834303fa0ab40d580bd030a12c464f405f885228341d5801100aa01cc1d683a9003e0e4c249849d051605141e48181016501561d58011075210a4506801f075a0e4c08c84fb01f6017c447807b021a025404e828b01720264047818100aa0e1c0d58107084902e61d48429141a0eb408c84fb0756025404e828b00220e4c00f80fb00be02ce447807b020502561d483ab002210a4506801f075a0e4c08c80fb00be223c03d83d90362071404a80b3017602e4081801f01f6017c447810d00f607b414583830702327c07081ce812b007c08c80fb00be223c03d81b107b2071404a808c821b1aec09f405f862e017a07dc10d01f6223a037c193053a05d403742278e3a2d2a10ac0e503ca0662108c285042107d610a890b0ece089c0fa4019803209d2113c75d047d08563ae858700790806204803c8127024c0acc1590079079e3668ba28017038c075800b0021075e180804f0fca16720e3c6ad0d6a0e8c0cc837500d209ec13c81c6836706cc00841c98df20c043e141ad90a226bc16c418b80220a840d6417b877a0b320afc5b3002105764b58985005e299a0a4c0e501c625aa099c27b04fa174a097c4af0d7e1ae42348538821303942bd40d18552034207fc375093209e40c540bf8c261b6c22e8c5e80e71b0403980918122003a039c317062a01cc36786c1001e02fc422854f09b21d8444783cf0c76163470e802110de02bc43c40bf842a22445e085670a3901ce07f80bf001e01cc18b830f0d9a1b24360874f00c205a470e8d5480e7041c1bd837f00e5040e029824d03b502fe0ff80bf040230343b38200817f02fc3608525155903de3ae803c817f11ac0fe86c9012600f40838596812b09341e840938e86003a02fc3cd00bd01be17285428027117436e832d078e1fa43588a871ac1003e01080bf0dc200f43ae814901ee0a7c007802502fa0f542ea817f0126004a007c095023602fc07b86e100de003c01e810302120ba400880ef025e083404f4109807a003c03780bf01ee025408d81030dc21d74084889705e20044077812f8eba38744dc80411361042614f86e1041a38741f080930aad040e14f86130dc21b6c3ae8a6101ea217407784f700223874272870b05d226e43618b26812b02fc07b803d0dc2003c03786db0eba05241b882430206042442e886710ca29ec3f58a87153e387404a807d13722db44d8409580de0254012823d053e1b8400786db0b1a0ba400880ef076a0cb435a82f90e16141c28586ff08f625fa04ac03d0eba052404a817c8213085c119823d02ba0092081c6e107ba089c28f81f70b2503de3ad803c817f00f43ad803d001e01bc07b80250eba02fc4e0810303ee046c17d8713041a278447680c10db6000c1778021131e0c8c2218441056e27dc309867f051a0e4c315845d0b9e075c0778747011a0f1c45888a90572090411c87ff161232f406d8e110c8a30c2081c03d0eae008401e875d13820a7c106806f001e03dc012823d01821b6c33f8a6110ba219c53d88a50fd62a7c23681030e161afc4fb828f000628a44c7853505f2173c234838f088611041c983ed065a1d1c06b8713089e100c08d41038dfa28a404489f681ef0054333875b02fe00843ab8a29086e27da037c06f02060a7a063c3e1068e08b416f873a80df00f43ab806e816f018c0638a988027083437e86ff051a004c04780b71a2101be08182dd146e04c4007803d041a2a9c70e86f10042035408d89f31316289438983fd0a8a08942e7828d0f322d52007c0bf01b200f43ae800f143e26dc70e8021142e27b43ad820d14362db44358b0900de027e17783e10885003e05f803d0eba003c4e083990eb6159c6ac82a2801f00f405f809f01b2003c07b810905de110c3ad820c81ef159c2878d491c3a1b1c36182490e761ce42d781e701aa0ec408d80f7025e0e5c162400f817e027c06c800f07c20f0c08d812f8ace143c01086c30d8e38746a483b10546035c07a8102801f00f405f809f0182159c06c80030042263c33f810904da1c4c1fe8a811c3a1b1c5148a3713ee0ec43ad8b6d01ee08344368a991156003c1464109804238745148a3707ea27da04fc567013d036637086e3143d02fe3ab803c813f00946cf819b15020424160406f833600845308a1a807b027c4bb80d9003601bc1b589171cd6036404f897700de0dac48b83691386006c36f803d147e1b8411f850f13f204bc70e80210a82136451c8a2b0c260fa422e8d3a807b1d8404f8977007a0364037836b122e0da44e1801b05f2030414f820d0e1628e4010847710c627e435e86c10d7e11742b28e11053621745158a770a7604d408e8139071e11041f6835504a602fc11982711a6e0f1a05fc09f12ee0364037836913860e3c1b5891704ea018c030808d1952216a037c09f12ee2efc01080d9017e28841638567122e1564515829713f215044f288f103be1fa4432817b0ace245c06c86e3013e25dc28a81330392057c008839300dd0b1e05f8a2103ab1b8c0ea4297817e06fc51041cf821a)) (q (ReplayFast.packedGroup 6 0x1b0c37f85a70a360a44124897b08ae035c32c839306b502ae03a83bf00bd02764d889bd02fa02ac03d807500be008423b809d13721d6c5b68219017a21cc73789930fee25ec1648582813b1b8c37e85591cde050203dc07500be049410c80950a22145400d86e3004226f405f834514c601ec012809d060e1114368833f1daa187c1338ce90ca22b6c2af803c817f00844de8613024a01d402f8219012a23fc28889b9003626c42a68515135a231c4bd8157017e077c1f687f50b56228c01282f70602048c065412580ea075402f40bf84a206e4116407b8036022c03a805f0dc601ec385408b80ea017c04a88ff0182184c0ab86ff13620efc3ad85550a2a14444dc846f011620e453d885f0c72094c33c803d045a173c0e7820503fa14b44c9808d023a053407a83891ba20d8a045c08b00ea017c04a88ff02ae1bfc1df875b0a2226e44d884d90dba1b8c3f0881710ba04b4530821702aa02fc121829b015a264a045c07500be02544d888ff02ae1bfc1df875b0a2226e4237855509b20dac0608613135a231c11e8241047202fc14d82e7132603143b487cf04b221ac4388a7b103e20ac43e8d2b025a126c5e986270b6a054438a867b0f3606ac15d869880f71b7403a805f136215644dc846f04321d6c6fa8541012a23fc30989ad118e01ec11e8241047202fc1c9829b05ce038c4c982fb018a0ca43b487e10f9e29ec12c407b8dba01d402f89b10ab226e423782190eb637d42a08613135a231c03d80bf07260a6c173818501c607940e889930fc2016417d8a7b078e335c31c847308b60494340808a817f145403a805f0dc6225c0c1873880f72984017800b1b4501d603d80751c3a1b8460680be80eb01d44de89b108ba09144af86df11fe290407585530252199c11e81b5172104a6122895f136226f4094876113821b8403d86fd00ea1d6c28a812b0e72164c18f81f5054904ae1c9829b0af22a74522412980f61bf4131870b017f01ec23b86bf0dc20d3c11b407b80ea26c44de824512be26b446389b9010e23fc03d89c10cc6008402dc545011211bc0818b21017e04a4095825709ba016a03dc9b1048a257c4638075137a021c47f8545027901d64d889bd12f601d447f81bd0a8a01ec4e0813d8dc20e64048802109b211bc0578b2f017d01ee37f87610cc6024436080210206326c5904075937a26c4122895f01d601d416589b880eb09144af80eb00ea0d3c37f824512be03ac03a86e104d21c2a03ac6ff137a09144af821b0ec2270437085150e16008415681ef0a661ef409e836106ba01ec11687cd061e098444482d518b2264c07a8074827b1bfc122895f137a086c3b089c10dc21c2c01082ad0a661ef40f781cf040a264c046813d01ea0d5c189838911110ab627d824512be145437086ff04a200f415281cf040a3164249849d13261cdc39c818f01ea0a6a10dc6ff03c7098c10082a10d7e086a09ec6ff137a09144af84fb0dc21454150870b004211dc07a82ad03fa0814046813d0f7a078c0fa852f0b261b4439b87390c3e0a6c249818e83c700f429f8ad905aa316403a81e2827b0ab40fe8205011a04f41ac85310a660e2436882a50c3a2222156c3610a660942122c24500410a9601e8d2904a108de00d8201046d0916122817d1362154c3728015137a199c36d845d1c22052c433886513721fac54382a50542041c28287810ec21ad42c689c10ada10b2152c17d01ca035c37282a10ec227046468339067a0c3472642a18036111a0a5c6671c22219440f845d0aa611bc34682a1029611fa122c9b102fa1b9400a82ad12f626f43338e11054a217441c8c27048a1c2a156c9b1002a39bc4de82a58cce384442e8a7b16da1d6c63442a18cce040a14ec6bb0d7207f412841ab8a9616da0c7c18f0ad101fe0c7807e802306ac00841af835e004214dc2f100210a5e174801083e707cc008410b821600420d4c1a90021080e101801083ff07fc008428f8b8a0042145c3c100210a161ed801084f70f4c00840f381e6004207cc0f9002109e62e3801084e31d0c213403d8e9600f2128c74f007908b63a6803c844f1d4401e422588ce00f210ac41100790846207803c840b107401e41fd883e00f20fac5eb007907be2f6803c83db101c01e41eb881a00f20e9c7490079073e20b803c839b1c8401e41c58e0600f20e1c7250079070637a8250822f1b7408b40ff874603fa0dbc6f9038506c635881c0835b1bd42f2404f8746013a0d2c3c30349069e36d8a4c834300140f7419f8dea07aa0cec6ef0449030e1dd80c2800f1b5c00341938dae069a0c2c055064d060636d82a482431b7c0d640c5824203120a2c3a10c0102be2a280ae827f151c0e6405d8a8e017209dc45316e504662cc8214821b1b7c16c41078db63582081c545066503ee27985fa81ef19740db40e18dbe39da067c6d907e503261a8805e80eb0ab403a40bd8e3e068205dc3bd033d02e62a984f88167147c11340438222010a007c13b001d027636581d2812b0fdc007407b8e0a033a03bcd57001d01ce37280c880bf07d44db40558eba0dbc01e401f8dce1704200400d81ee007c02a83ab00220eb41ca83a907263aa4110831f05da00342d9863a803f01541d58011072a0ea41c9805f011e01dc08d801f05160c7c02982b2803f03dc1d483950756004402a811b033a) (ReplayFast.packedGroup 6 0xf2c4f98a25001611bc2a6807b14362ccc19b84e513161e7c5538311134a0a1439982fb018a02fc38980c7065a08ec11a877501c2175c03684c303e203dc35b406d8b4201b422c84a909ae20c425640e189ca190c0c685950b4207c2063c54d08de030406284e50fc21fa452a84f7150e058430d8109160212a412f40bf825607ac2658095844a195203dc18304320efc39986c7054500be000804d071a01ac4888429002225c44728129076a00bc03d871f0f3e09e42c68297131635e4325805d144a1bf43ad807f83da08b202ec0eb0dbe0172026c06b0e5604c40108001002225c41f0831f05da0d946bc83ed0e3a0494063807f0e76286c59982ab0afe15f402689a5073e025405ec98b0eb60a0a04ac911002225c41b589c7002e047437e8d5c809b0f8402682a7049a061a035c72b02620084000801112e20254048800301aa387450d898b134a28944f9875b08de145400d806b02b20a142cc88c30096173c325803c80d70f840ac405d80ba3332034c29701790006000871b093a124c39581310e721cdc142806900ee063c0484069802225c44a589a505f6000438d872b02621cdc2c68739050a0d1c1ce849d092603044ec88e51222038c0358a1b1666063c4f9855300420f2c51284e5066e333423786431772262c41688370b9e1fe441c87eb0f8204ac5ef832d029e08ec3a2819900d21672035c911002225c44a589a505f6000438d872b02621cdc2c68739050a0d1c1ce8291001f27cc0f2801112e2038c38d849d09b215540108511144a1d6c0078cd706d6262c0b4812b0cf2173c6b788530bf9003e512811d024e262c0f5812b06ba157c135825a800304f46bc800114361b9c2e087370d8614543ad83be80031b8409e8d79000201ac24689a50e26262c0088971017e0e7c17d86df01de128406089d911ca2a9c2a0875b04260ebc00783cb07c21cdc4888a2513e61394010867f08de06b406287e1105a0cb46668235047616542e981f1070901ae000898b027a35e428a816902561cdc1d784fb154e000c344804f8ac614cc58d4001827a35e405f848d134a000428a8d950e6e0f842c683af009700444b8839f05f61b7c07789d911ca013c67680e1144a1f843f487e71c3a1fe43d787bf150e24442a881e5009604646258f2d00d601a435881c7069a04041b982350f2d013e00d801112e20dac48880211c3a0a944f98a250b9e11bc461400180021d6c109400187c212344d283fd0e2600444b880bf073e0bec36f80ef09422764472875b030a03844e387e10fd21fe459e8499009e0c0c13e864701fe08ec000877308be27ca0c2c01112e20dac0bec091122104f609e875b0e3a1cac098801b0e6e05ee2be82a4827b1c74395851f02621cda01fc71f007e069424640d38526034c05940f18406110a059c43b087a0bac3024019841e2bc2008c019002200ae3b08a368033004451b875702fa26f400d83bf0056006431f80b185ea00da015c011146e05f44de83bd134a1c4413d8393002a19a450d82b50b461cbc45088310ec2004451b86e5098e024451282c3122100660be89bd114e02c40bd886f067200ac00c843a816305f44de8093122200540088a370cd21b941868a91067a286c07c83bb0ec2131c512813f0e1e18fc38881ed023500664308018812f0e340c7406f87aa18fa008c17d137a0f5437280110166025c39d803f08261b3438d8af31af212cc25f80b103c201ba058c20701f2157407881ae80df00440be89bd07aa1b9404b873b13e602cc38d8d7909421b3476f823315e6035c209865907fe145438684c7144a061405280911222151c00a89d911ca0e8c010831104de19fc0ce898b0886175c0938c2703b218146b78843107a0ae43db87d90ffe0584027806e812f05f44de86e50022131c5128185014a0244488854701660f5400a89d911ca16341d782971af2039438d87390c96025c09e8e6f0042262c33f81270c7e27cc1f681a5184e35bc4d288430f6e20b41d187ff016104f60be89bd002202cc1d78d790e361b941ea87390c96025c0488911030a029414b80e50b1a131c512801513b2239428089f3087a110c1f681a5134a0e8c1c7840b0042262c613884310761ffc3e08a5f016302e40eb4097803600f415f850e802306140be89bd07aa1b9400a875b003614542878b4b0e7236541c68d79031e04f4326864b007a08b401b821504060a6422180970a5e02c407886d100220c2c190418582fa26f41ea86e5002a049428881830eb6006c28a8b4b0e7236546bc864b007a08b410a829883070aa410c829482fb10a43ae801b0ece17541df824a82f7093c123886e82bf08141af407f8e721cec6ca831f02be35e2019c2b3055e00cc03f416983d60714116410187f20fec6b2810082af192c182414d80ee287a0a3c1eb088105061de8ef4827b0c240f6817a810b11740424061840e09ec2214037842a084404640098012018413a803702e205a42578146825707140f582508253046c1ce8024824b1b9c4ca4123847a03bc3c083b51669032e0ff8442817f0a1413c8412817b0a1420940ab8402155a03dc07d00f5022e33c867f0386073c1164075811601d402f86e30e16006c03d834e813b15345e7408b80ea017c10c8c0d00f701ec3ad8021013a257c03a805f0dc6086415489bd0dba022c30980ab0d8e))) (q (q (ReplayFast.packedGroup 6 0x15c43f087e90fce168c2d287af14d6285c4c288d900b227b2026c04f044a0804002838f000207b401b811b0e2202ac0268019013b027405ac1bf016a02946e340b5841209ec012836b005225fa04ecdb5037e01840528065837627ba026c00503da046c0558001009e0274026804783da046c1f681bf008e26140cd8065047a26bc5cb4047874a1c441048047022a08744bf404d844a0e3c10081bf142e01344f740ab800a07b408d8711006e013c1008001015600641c98177050e00946da836b037e2614331813e8157001401b804f0402000404e80a700c707b408d8711006e083c1f686d5037e005413b866300320094143842f00c604fc3f788a31309029e4c381bf002a285c00c89ef004a117419d8286813b013c1008085037e017a042c1bf07ca285a027c201044a00140008085009e02740418655041a081c265801b037e242c3858905012601ca04ec001000a0894042804f0cda080401b809d012a01ee48688fb037e242c482807b004102760028201044a021401b808903da046c027838f000202540df890b120a013610e8025009a018204ac20f011902261078541016e0224486408583d6003c32a404f800200143318015004a08941c78201009e01e40418655041a06fc010890b1b2e24143098ba0809f00540128225071e0fac217811b0cc6080401b81d3041e006402782870112023448088b3037e242c0428904811b0a7c05b4089841e150405b81bf121615144824083921a083432a406387421c4452987fb113a2a141bb872f01ae05cc0c8858d0315013e00a80250daa24344e888dd009e2a040318a1680f3081c143843e80cb0fb40f68ea51145016653b8127019a16ac07186dd0a9a029c0608a77194a0be436e85ab013a0fe402c8543022e13b4074406381de168c06081f702361c4454481130472090444d88a114f620c456b8193030200840d88e8880bf151c2184005837e0012006c6e301210016006807500be0014029c011014100ae12a85d280231b84048400d80ea017c008805f001a014c03a800100c604dc0488073004208f404487630055018e03a800100c6001c0124063847a00845988987011225fa006c075000201ac006405381221afc23b8236801b003402f8011800a1d8c025400d80be003409b8091053e0084360807900ca035c0088053011a018c3b181a300550046112829c801b0054012800d002203bc3b18a29131e27dc1b48b8480230054012800d000a1b6c3b188ed13c228a44c784e506d20be4008802108ba151423780890c26016c06f80830472196c33287690ba61e2c0cf88170d5101e60e28078812708f4144404d8b460eec06186ad009901ee0818349164101e6130815e80bb0864737404d8cda11745f886ab034d012e0508914802300444fb402b847e27da008c515052e0a6c6fe40078dca0242000c02b000228dc3ab8006801f07ac00181c503f618141308b1b06be079c189812b0402050a003c04b038a001c00889710002059c51b80c1077e286c4f980210b4603bc026800303d6003c4888a250aa63334237882d0c86173c09582270cf206b2025c98b000e00444b8800102ce28dc06088e5009606fc50d85a301de27cc0358a2500ba179c2a28911105a2b0c14f883900423acc23785cf17be0a3408e816480d7006c0f1400f84020a8435d812a800f003c0158007009a01560e2820703d611041c7822504a2089c017c1cd1021001e003800f80020992003c98b002225c40008a37000e0da41b589bd122207fc0498761030a0a7c35f8477046e003c07981a91532155c01b8094801f05c418e8273001d001e4c5806b005606fc488801112e2000451b802f076e0be450d8c3d14aa22843f48a87055601544de820711ca19a44f98553000e163403689a50342289413180aa80db081c0f6828b087901ae25b804b1436262c035802b002225c40008167146e00bc1db80d714ce1f8441c89bd03fe0a7c04886bf0126008423b81a913e608dc2ab83f1144901ae0008a370ec226f40ff802f0002004414f817102d602d4145831d04e600dc105402b800200aa017c001146e1d84017404f850e07fc221843d042a08ba017c02f009b26f4025c0010ec628da017c2870166000451b8757050e081c10a822f0885000601780010ece26f2017c72b000226f4098801112e201540be401785060082007c03708810006000804d071a01b400b8a1b0a22003c399802f13161d6c09581690abe026462c402f802225c400783c3134a0bec036806b12220a140f280e3002e286c2888a25005e00841b5812719ae27ca007c06d004202f40368615002225c417c806d00d6244400b8a1b005e0004026838d0e5604c439d8d950b1a0a3c0078d78802f01b4017804d00d61cac098800109f601ec14283c30e66269400b898b0eb62a9c0958169009e316200bc01112e20bec2cc891103ca154407586df13b20dac00b85790eb601e40258bb9162e1bf43f087e90c961ea44f987f90f7e08b407383ed038d01ee0368021017a01b403589110aa200444b880eb0dbe00bc000804d071a1cac098802113b223941b580170af21bf43f087e913e62a1c2c7875b0a2a1cec6ca858d1af239ec28280b90c82192c22c807f0ba6269411a8255044501b6017804d00d6244439581310042000432c8429002225c406089d911ca) (ReplayFast.packedGroup 6 0xf400580150002006400b89750016014c0028077122a006c37186dd01822784476800f03ca038c17780210a221c2c3098a2913ee150423784d9003e263c0f5843b072609b417d80c5004600bc2c8859b006221cc43588710fd62c2440f80ad1b7634cc24d8239003a01540a885d303561c5433d827f0f3500c60f5846f0c26217c31c82530cf2079c0b4402f85f611bc30980e303ca1b74060802f048208e400e87690f221f3c12c887310d621c43e08b0900aa207c0cc8629093601c2017c6130dba03043be40238dba335c1718328803f028c011839306f1005e00580530a2a1b9c1f08125003e006c1f08515002e0d940f680468033002c0298005000200640178a1f0062287c5ea8914806325d40fb811b073e0bec2cc80ef13c223b4177800313ee29142a78603002620dc41980510466090411c87c114d609d401082d11c221964332865b0562191c0338196805f002c029802107c20a0c1f0851505de10ec00d80590dc207b418f873b02f600ba015c28705de032a00cc0530016003e14382ef0055002e01080190016003c0298005000200ec018868b00361b943858541006e00d43b0801b131e2f5450f81eb0086209c678888f04ce03f454a40378ec2278201ac037014a14443b083010dee184c47689f714521364093846f018a1e4c02280350d42143441f87cb103a04b424d8a4300ae1db40db4035818a009c0408034808b05844368472806f1d845ea403184f600c417a838f006e07cc21e403b823607b405d403184f600ae21d8443040600da00cc51500a6002c1ea86e91b2a2d2c19780051bce00ac00c83051522006c38581e90a26378a015c3d50dd23654197830507aa379c0158af31bc600ea015c0f9021607a2005c001004a08f4060800f00a60014005802b076a006c530885d10ce29ec3f58761122a038c07a83250236054c6a0808b04b900ae012801b14c2219440f802b023616143b080f5122a27dc0aa80eb09b204b450f8511145100ae0e181ed051601fc128843d0876072c054400b804a003c0298429000a000402681f90a82002c018879f01c600a607a811a80172984432881f05c20304309885d14f6011443387eb10720ed411e86dd00b600a40308511005623ec4c3800b004e11bc196847301022f4c17e82ff0ba500ae060861314c2217453d804510ce1fac1da823d0dba0be42b9832d06d603b406e890d08de067c42f8473010200aa030cd971216371c0ae405b920a25fc071836b09a101360298515050a006c370804d045a085401b838f01e1003e000800500a6016c007806100c61d8426c831b159e01dc70e80a514521664057406383fe09ec21e80b1088501863b089f6801f016c02983d50a2a2d2c3748005009a003a014c23d0dba166409186b50051016e0128005000229844328a8700b61d8403089f7148a0532030c053004a016c0008a6115ae219440f885d0dba030400180d5023610bc07a816101de037403180010c2629ec0228005003601dc28789ed0a82158470c846f1a56067c3c985b480b70004029800500c2000c114805b00ee31aa02dc2f903fe03043098a6110ba29ec0228865103e199c11e876113ee278426c845d0a9e016c2418a2900a215840b8816f01ae04e41e3838f0726032a030c06100a5018e03b898480c307fc142843d0162032a01ac0350ba5016628a822080ab196c33286210bb2152438b87a080a701d43b38004807b1d8400240298a9e274a00ccd950e72025c39d400f803608b401e8e1d05e500160df8005001e00a4000801907aa0a140a483c302360f84012804f81ea0082014c053001d006600c80370a2a10f40148227045a12541c8402d852e06cc01681ae809b1ce46ca8156809312346ca8304808f0d1c18c402f9b2a0c62007c001000a003c0df8a1f00d627dc514802f00aa000c0108855122900be017806b145227dc0df8a1f0036263c0238049057a024c2ea8024809301ac51481bf143e23b4103806d0caa10f408d808f044a0e4c13d828d004a068448a404793ee0bbc03c8441041a0af2017c06b145227dc0df8a1f11da07ac10a8037131e02541c78915057a021c0308024801f0014000804d001d00a621e843b03f602a2007c02903d6003c0958227005e1102014c06b0cc606fc00d8029044e094435d870d0386073401080910e16046c40886890a8209dc220809903b2081c023804f027e2614024819a809f285c4f785a316bd011e36a8083121624142d181c0805301ac0f68215006e046c1c780190e2209dc0148047009e027400a404f80d6198c0df8db51b8e02d409f8286808f01ac04a866300f500a60f6811b0e2201ac0df804f005201640238065142d0166027803700d6018c04280a68053013c01b8019042a0e3c03581bf050e01840238025142e00a44f7404f83da046c13b8711006e00641078215071e01ac0df8089009e0164012819b002a001c2d18bf1120901660468d97121a242c4828b8511f5013e143806102b60092026c005044a0e3c026800f028d01360278005044a0e3c1008001009a016422082070996006c0df870b0cc6008437280730c2636d46e3814906d62e844bf4059809a013c0028001044a0e3c1008429003606fc32a843b040e132c1c9870b00421b9403986130292016408d809b0502298202cc6630daa033c54281450896)) (q (ReplayFast.packedGroup 5 0x1f9c53587e90f7e039400086db03b207ec302820f045e2f541f0800f0b1a0ebc0cc8067002200cc0ed865904660cc2008c0050eba01d400383e105a602ca007c0050eba01d4003819517aa0f8415c84130cb2003c1f08413063e0bb437080d318b5003e1cf8c950fce29ac06082fb000a1c4c00086db0fc231f43fc8a7707fa048406d868316c20ddc10f8179001e077408f87cf04821322007c00507fa000436d8e11001d0036106809f131d002e00680050eba001c00980750dc6002c00a80250032054c008401987c2092436185f08023001c04d811b000a00044fb898f00420ff42888a290fe60412005c6ff077d001e0028757002200143ae80750002005c0bf80070042012c309800b04320efc011805d01f61b1436486c70d8604ec1518ef50222050419a8a29131e0e4c447811b16da11bc093830107fa21cc3b787ff04a608c406d400b80020044002875d00ea005c0108613000e012c0bf86e50cce007c052801d08ba38442a9814b10ba219451488dd13a21fe4543801907aa043c03780e5004e0c4401f81070a0a261c08d84e90b42002a00ec011014a007c00080050eba01d400b80210c26001c025817f0dca27dc46889c513de00641ea805f09ca01bc072831107da00fc4bf811b0e260c040e48ae30ffa058400e402393ee0f546f38a9110122112008c01100271d5c0024011804a00143ae80750002004403b80170096004c0c180190786038c027811a8027000411e86dd000a199c4fb80210a22085c1f78a28802300143ae8075004a000411e86670022005c0148a1f13ee263c2108003004221740258e4b14f603ac2a986b500460ed40094029800a1d7403a80010dc200641e580910052365c01086e1000208f436e80050eba01d4333821701ea217408d8a7b0e3e252c1e1804916da193c3438986805327b44bf802101de1e7c01440118002009411e86dd0cce0be400b8011005a287c210885d10ce29ec3f5802100460ed4077832c804700143ae8075040e000411e86dd018211dc5b6818914521bf438586bf0a6a173c234838f0caa110c1f6828b1cf2008a016c00105f21b8400c83b50ab60dac048804a80331b84002875d00ea081c14b828500d201f439d871b00320c12008c2f90dba27dc4f680110042028410b836b01d608aa011c0010cce001433f821715721d1a00cc6a70031007e00086db014a2cca00ec46508c605b2007c0010c26001433f83010e261bcc3fc8a7b114a003c1bb8a9f0e8e139c0ba84710bde177200dc0050cfe1c4c379800114ee29ec452873d153e293c3a34019897e00b200bc75b0009003e389816280170e8c09980da800b) (q (ReplayFast.packedGroup 3 0x9402580eb06d6054c4bf83cb00421a346da4003800e005401280050eba01d4000820d053e02440fb86bd0d821ae4370811b05f6004c00182ef007200ac23b8021088227dc1c980ef0c26117402083c7145208cc097813504e20b5c6548009111d0036002875d00ea001c000800f002a009414f81f70122046c370801300060bbc010802b001a0adc4fb80ef021a01043f0801b1451003e00380050eba01d40078011840e0a1c01c400f801e00143ae8075000e026a007c11b00021b6c00785a3002200940778663028900460038014801f00143ae8075000e012c007809f17a9003e00380050eba01d40ca839f192a) (ReplayFast.packedGroup 1 0x17000e0014005875d00ea00040098a1f01b203241a380d0800300143ae8075000e000400680150006004c02580110012034c1f08bd48013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2262228 : (runProg 6 (evenMask 217) (s2262228,get4 s2262228 0) p2262228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h64 h84 h92 h116 h124
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2262228 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z797,Z4117,Z797,Z797⟩,Z1580,Z2465⟩,⟨⟨(R Z298 u69 69),Z3828,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1046 u5 5),(R Z1843 u52 52),(R u56 Z2813 56)⟩,⟨⟨Z478,Z3946,Z478,Z478⟩,(R u57 Z1248 57),Z2124,(R u121 Z3037 121)⟩,⟨⟨Z628,Z4039,Z628,Z628⟩,Z1487,(R u101 Z2310 101),Z3337⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3660,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z830 1),Z4139,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1600,Z2548⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,Z1105,Z1905,(R u57 Z2917 57)⟩,⟨⟨Z497,Z3965,Z497,Z497⟩,Z1300,Z2169,(R u121 Z3142 121)⟩,⟨⟨Z682,Z4057,Z682,Z682⟩,Z1507,Z2347,Z3410⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z884,(R (R Z1657 u92 92) u128 128),Z2700⟩,⟨⟨(R u1 Z398 1),Z3906,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1141 7),Z1957,(R u121 Z2934 121)⟩,⟨⟨Z540,Z4002,Z540,Z540⟩,Z1339,Z2223,(R Z3210 u128 128)⟩,⟨⟨(R u7 Z725 7),Z4077,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1529,Z2372,Z3458⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3778,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z948 84),Z1728,Z2760⟩,⟨⟨Z451,Z3925,Z451,Z451⟩,(R u56 Z1191 56),(R (R Z2060 u100 100) u120 120),(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z572,Z4020,Z572,Z572⟩,(R Z1390 u92 92),(R u124 Z2259 124),(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z769,Z4099,Z769,Z769⟩,Z1545,Z2408,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z801,(R Z4121 u114 114),Z801,Z801⟩,Z1584,(R Z2482 u128 128)⟩,⟨⟨(R u7 Z316 7),Z3835,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1056,(R u37 Z1880 37),(R (R Z2855 u115 115) u120 120)⟩,⟨⟨Z482,Z3950,Z482,Z482⟩,(R u121 Z1268 121),Z2141,(R u124 (R u116 Z3092 116) 124)⟩,⟨⟨(R Z647 u69 69),Z4043,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1495,(R u101 Z2320 101),Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),Z4145,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1606,(R Z2562 u52 52)⟩,⟨⟨(R u7 Z340 7),Z3882,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1117,(R u37 Z1910 37),(R u57 Z2922 57)⟩,⟨⟨Z509,Z3969,Z509,Z509⟩,Z1311,Z2193,(R u121 Z3150 121)⟩,⟨⟨Z697,Z4063,Z697,Z697⟩,Z1511,Z2356,Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3752,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z895,(R u37 (R u1 Z1672 1) 37),Z2722⟩,⟨⟨(R u65 Z418 65),Z3910,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1158 71),(R u37 (R u7 Z1974 7) 37),(R u121 Z2938 121)⟩,⟨⟨Z546,Z4006,Z546,Z546⟩,Z1349,Z2228,Z3256⟩,⟨⟨(R u71 Z739 71),Z4083,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1533,Z2376,Z3479⟩⟩,⟨⟨⟨Z261,Z3784,Z261,Z261⟩,(R u84 Z1002 84),(R (R Z1759 u100 100) u114 114),(R u56 Z2768 56)⟩,⟨⟨Z455,(R Z3929 u115 115),Z455,Z455⟩,(R u84 Z1209 84),(R u57 Z2074 57),(R u121 Z2979 121)⟩,⟨⟨(R Z593 u92 92),Z4024,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1395,(R u124 Z2268 124),Z3319⟩,⟨⟨Z775,(R Z4103 u100 100),Z775,Z775⟩,Z1551,Z2418,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z806,Z4129,Z806,Z806⟩,Z1589,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z321 71),Z3841,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),(R u101 Z1891 101),(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨Z486,(R Z3954 u114 114),Z486,Z486⟩,(R u121 Z1276 121),Z2147,(R u57 Z3112 57)⟩,⟨⟨Z659,Z4049,Z659,Z659⟩,Z1499,Z2333,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,Z4151,Z859,Z859⟩,(R u64 Z1616 64),Z2566⟩,⟨⟨(R u71 Z363 71),Z3886,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1125,(R u101 Z1933 101),(R u57 Z2926 57)⟩,⟨⟨Z519,Z3973,Z519,Z519⟩,Z1319,Z2200,Z3192⟩,⟨⟨Z703,(R Z4067 u100 100),Z703,Z703⟩,Z1515,Z2362,Z3439⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,Z907,(R u101 (R u65 Z1698 65) 101),(R u101 Z2738 101)⟩,⟨⟨(R u65 Z428 65),(R Z3915 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1167 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z2945 121)⟩,⟨⟨Z554,Z4010,Z554,Z554⟩,Z1364,Z2236,(R Z3261 u128 128)⟩,⟨⟨(R u71 Z746 71),Z4087,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1537,Z2383,Z3501⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3791,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u116 (R u84 Z1012 84) 116),Z1787,Z2788⟩,⟨⟨Z460,Z3937,Z460,Z460⟩,(R u84 Z1220 84),(R u121 Z2096 121),(R u57 Z3011 57)⟩,⟨⟨(R Z598 u92 92),(R Z4028 u114 114),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1447,(R u37 Z2281 37),Z3324⟩,⟨⟨Z785,(R Z4107 u100 100),Z785,Z785⟩,Z1555,Z2432,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3653,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z811,Z4133,Z811,Z811⟩,Z1594,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1082,(R u101 Z1898 101),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z491,Z3961,Z491,Z491⟩,Z1282,Z2165,(R u121 Z3132 121)⟩,⟨⟨Z678,(R Z4053 u100 100),Z678,Z678⟩,Z1503,Z2342,Z3386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z873,(R Z4157 u114 114),Z873,Z873⟩,(R Z1653 u92 92),(R Z2615 u52 52)⟩,⟨⟨(R u71 Z368 71),Z3898,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1129,(R u101 Z1938 101),(R u121 Z2930 121)⟩,⟨⟨Z526,Z3979,Z526,Z526⟩,(R Z1335 u92 92),Z2219,(R Z3206 u128 128)⟩,⟨⟨(R u7 Z716 7),Z4071,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1519,Z2368,Z3452⟩⟩,⟨⟨⟨Z159,Z3762,Z159,Z159⟩,(R Z938 u20 20),Z1723,Z2753⟩,⟨⟨Z441,Z3921,Z441,Z441⟩,(R u71 Z1174 71),(R u56 Z2028 56),(R u57 Z2953 57)⟩,⟨⟨Z568,Z4016,Z568,Z568⟩,Z1384,(R u124 Z2252 124),(R u64 Z3267 64)⟩,⟨⟨Z758,(R Z4091 u114 114),Z758,Z758⟩,Z1541,Z2395,Z3527⟩⟩,⟨⟨⟨Z289,Z3806,Z289,Z289⟩,Z1025,Z1819,Z2806⟩,⟨⟨Z472,Z3942,Z472,Z472⟩,(R u57 Z1239 57),Z2112,(R u57 Z3015 57)⟩,⟨⟨Z609,Z4034,Z609,Z609⟩,Z1472,(R u37 Z2294 37),Z3331⟩,⟨⟨Z791,(R Z4113 u100 100),Z791,Z791⟩,Z1564,Z2439,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,Z4118,Z798,Z798⟩,Z1581,Z2466⟩,⟨⟨(R u7 Z304 7),Z3830,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1050,(R Z1844 u52 52),Z2824⟩,⟨⟨Z479,Z3947,Z479,Z479⟩,(R u57 Z1253 57),Z2138,(R u121 Z3038 121)⟩,⟨⟨Z631,Z4040,Z631,Z631⟩,Z1490,(R u101 Z2311 101),Z3338⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z833,Z4140,Z833,Z833⟩,Z1603,Z2551⟩,⟨⟨(R u7 Z335 7),Z3877,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1106,(R u37 Z1907 37),(R u57 Z2918 57)⟩,⟨⟨Z499,Z3966,Z499,Z499⟩,Z1302,Z2170,(R u121 Z3143 121)⟩,⟨⟨Z684,Z4058,Z684,Z684⟩,Z1508,Z2348,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3724,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z885 u20 20),(R (R Z1658 u92 92) u128 128),(R u37 Z2703 37)⟩,⟨⟨(R u1 Z405 1),Z3907,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1143 7),(R u37 (R u7 Z1962 7) 37),(R u121 Z2935 121)⟩,⟨⟨Z541,Z4003,Z541,Z541⟩,(R Z1340 u92 92),Z2224,Z3211⟩,⟨⟨Z728,Z4078,Z728,Z728⟩,Z1530,Z2373,Z3463⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3780,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z969 u115 115),Z1729,(R u56 Z2764 56)⟩,⟨⟨Z452,Z3926,Z452,Z452⟩,(R u56 Z1197 56),Z2064,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z577,Z4021,Z577,Z577⟩,(R Z1391 u92 92),(R u124 Z2261 124),(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z770,Z4100,Z770,Z770⟩,Z1546,Z2411,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z802,(R Z4122 u115 115),Z802,Z802⟩,Z1585,(R Z2484 u128 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3837,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1058,(R u37 (R Z1888 u5 5) 37),(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨Z483,Z3951,Z483,Z483⟩,(R u121 Z1270 121),Z2142,(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩,⟨⟨(R Z649 u69 69),(R Z4044 u114 114),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1496,Z2325,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),Z4146,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1609,(R Z2563 u52 52)⟩,⟨⟨(R u7 Z341 7),Z3883,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1121,(R u37 Z1912 37),(R u57 Z2923 57)⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,Z1312,Z2194,Z3158⟩,⟨⟨Z699,Z4064,Z699,Z699⟩,Z1512,Z2358,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z901 84),(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101)⟩,⟨⟨(R u65 Z421 65),Z3912,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1988 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z548,Z4007,Z548,Z548⟩,Z1355,Z2230,(R Z3258 u128 128)⟩,⟨⟨(R u71 Z740 71),Z4084,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1534,Z2377,Z3483⟩⟩,⟨⟨⟨Z264,Z3786,Z264,Z264⟩,(R u116 (R u84 Z1003 84) 116),(R (R Z1761 u100 100) u114 114),Z2770⟩,⟨⟨Z456,(R Z3930 u115 115),Z456,Z456⟩,Z1210,(R u57 Z2076 57),(R u121 Z2982 121)⟩,⟨⟨(R Z595 u92 92),Z4025,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1397,(R Z2271 u100 100),Z3320⟩,⟨⟨Z776,(R Z4104 u100 100),Z776,Z776⟩,Z1552,Z2420,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z807,Z4130,Z807,Z807⟩,Z1590,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z322 71),Z3854,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1075 u69 69),(R u101 Z1892 101),(R u64 (R u56 Z2873 56) 64)⟩,⟨⟨Z487,(R Z3955 u115 115),Z487,Z487⟩,(R u121 Z1277 121),Z2156,(R u57 Z3118 57)⟩,⟨⟨Z673,Z4050,Z673,Z673⟩,Z1500,Z2335,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z4152,Z864,Z864⟩,Z1627,(R Z2567 u52 52)⟩,⟨⟨(R u71 Z365 71),Z3895,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1126,(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨⟨Z522,(R Z3974 u114 114),Z522,Z522⟩,Z1320,Z2203,Z3193⟩,⟨⟨Z704,Z4068,Z704,Z704⟩,Z1516,Z2365,Z3443⟩⟩,⟨⟨⟨Z152,Z3758,Z152,Z152⟩,Z917,(R u101 (R u65 Z1703 65) 101),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z431 65),(R Z3916 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1169 71),Z2011,Z2946⟩,⟨⟨Z558,(R Z4011 u114 114),Z558,Z558⟩,Z1365,Z2238,(R Z3262 u128 128)⟩,⟨⟨(R u71 Z748 71),Z4088,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1538,Z2388,Z3505⟩⟩,⟨⟨⟨Z284,Z3792,Z284,Z284⟩,(R u116 (R u84 Z1015 84) 116),Z1788,Z2799⟩,⟨⟨Z467,Z3938,Z467,Z467⟩,Z1222,(R u121 Z2100 121),(R u57 Z3012 57)⟩,⟨⟨Z599,(R Z4029 u115 115),Z599,Z599⟩,Z1461,(R u37 Z2285 37),Z3325⟩,⟨⟨Z787,(R (R Z4108 u100 100) u114 114),Z787,Z787⟩,Z1556,Z2434,Z3577⟩⟩⟩,⟨⟨⟨⟨Z35,Z3654,Z35,Z35⟩,⟨(R u1 Z814 1),(R Z4134 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1595,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z331 71),Z3873,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1098,(R u101 Z1899 101),(R u57 Z2914 57)⟩,⟨⟨Z492,Z3962,Z492,Z492⟩,Z1288,Z2166,(R u121 Z3136 121)⟩,⟨⟨Z679,Z4054,Z679,Z679⟩,Z1504,Z2344,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z881,(R Z4160 u115 115),Z881,Z881⟩,(R (R Z1654 u92 92) u128 128),(R Z2616 u52 52)⟩,⟨⟨(R u71 Z369 71),Z3902,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1132 7),(R u101 Z1939 101),(R u121 Z2931 121)⟩,⟨⟨Z529,Z3999,Z529,Z529⟩,(R Z1336 u92 92),Z2220,(R Z3207 u128 128)⟩,⟨⟨(R u7 Z720 7),Z4072,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1520,Z2369,Z3454⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3763,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z940 u20 20),Z1724,(R u56 Z2754 56)⟩,⟨⟨Z444,Z3922,Z444,Z444⟩,(R u71 Z1175 71),Z2029,(R u57 Z2954 57)⟩,⟨⟨Z569,Z4017,Z569,Z569⟩,Z1386,Z2253,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z759,(R Z4092 u114 114),Z759,Z759⟩,Z1542,Z2401,Z3530⟩⟩,⟨⟨⟨Z290,Z3823,Z290,Z290⟩,Z1028,Z1820,(R u56 Z2807 56)⟩,⟨⟨Z473,Z3943,Z473,Z473⟩,(R u57 Z1242 57),Z2117,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R Z620 u5 5),Z4035,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1474,Z2299,Z3333⟩,⟨⟨Z794,Z4114,Z794,Z794⟩,Z1565,(R u64 Z2443 64),Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3614,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z799,Z4119,Z799,Z799⟩,Z1582,Z2468⟩,⟨⟨(R u7 Z306 7),Z3832,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1051,(R u37 Z1873 37),Z2847⟩,⟨⟨Z480,(R Z3948 u100 100),Z480,Z480⟩,(R u57 Z1254 57),Z2139,(R u121 Z3041 121)⟩,⟨⟨Z635,Z4041,Z635,Z635⟩,Z1493,(R u101 Z2316 101),Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R Z4141 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1604,Z2559⟩,⟨⟨(R u7 Z338 7),Z3880,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1107,(R u37 Z1908 37),(R u57 Z2920 57)⟩,⟨⟨Z500,Z3967,Z500,Z500⟩,Z1309,Z2189,(R u121 Z3144 121)⟩,⟨⟨Z685,(R Z4059 u114 114),Z685,Z685⟩,Z1509,Z2349,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z891 84),Z1659,(R u37 Z2710 37)⟩,⟨⟨Z410,Z3908,Z410,Z410⟩,(R u7 Z1146 7),(R u37 (R u7 Z1971 7) 37),(R u121 Z2936 121)⟩,⟨⟨Z544,Z4004,Z544,Z544⟩,Z1341,Z2225,(R u64 Z3221 64)⟩,⟨⟨(R u71 Z733 71),(R Z4079 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1531,Z2374,Z3469⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3782,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u84 Z999 84),Z1732,(R u56 Z2765 56)⟩,⟨⟨Z453,(R Z3927 u114 114),Z453,Z453⟩,(R u56 Z1198 56),(R u57 Z2067 57),(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z579,(R Z4022 u100 100),Z579,Z579⟩,(R Z1392 u92 92),Z2262,(R u64 Z3280 64)⟩,⟨⟨Z771,Z4101,Z771,Z771⟩,Z1547,Z2414,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z803,(R Z4123 u115 115),Z803,Z803⟩,Z1586,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z319 71),Z3839,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1060,(R u101 Z1889 101),(R u56 Z2862 56)⟩,⟨⟨Z484,Z3952,Z484,Z484⟩,(R u121 Z1271 121),Z2143,Z3105⟩,⟨⟨(R Z651 u69 69),(R Z4045 u115 115),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1497,Z2329,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R Z4147 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u64 Z1610 64),(R Z2564 u52 52)⟩,⟨⟨Z360,Z3884,Z360,Z360⟩,Z1123,Z1931,(R u57 Z2924 57)⟩,⟨⟨Z514,Z3971,Z514,Z514⟩,Z1313,Z2195,(R u64 Z3161 64)⟩,⟨⟨Z701,Z4065,Z701,Z701⟩,Z1513,Z2359,Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z902 84),(R u37 (R u1 Z1678 1) 37),(R u101 Z2732 101)⟩,⟨⟨(R u65 Z422 65),Z3913,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1163 71),(R u101 (R u71 Z1997 71) 101),(R u121 Z2941 121)⟩,⟨⟨Z549,Z4008,Z549,Z549⟩,Z1358,Z2232,(R Z3259 u128 128)⟩,⟨⟨(R u71 Z742 71),Z4085,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1535,Z2380,Z3495⟩⟩,⟨⟨⟨Z267,Z3787,Z267,Z267⟩,(R u116 (R u84 Z1006 84) 116),Z1765,Z2771⟩,⟨⟨Z457,Z3935,Z457,Z457⟩,(R u84 Z1213 84),(R u57 Z2080 57),Z2999⟩,⟨⟨(R Z596 u92 92),Z4026,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1400,Z2276,Z3321⟩,⟨⟨Z777,(R Z4105 u100 100),Z777,Z777⟩,Z1553,Z2427,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,Z4131,Z808,Z808⟩,Z1591,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z327 71),Z3861,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,(R u101 Z1895 101),(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨Z488,Z3958,Z488,Z488⟩,(R u121 Z1279 121),Z2158,(R u57 Z3123 57)⟩,⟨⟨Z675,Z4051,Z675,Z675⟩,Z1501,Z2336,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z869,(R (R Z4153 u114 114) u115 115),Z869,Z869⟩,Z1634,Z2611⟩,⟨⟨(R u71 Z366 71),Z3896,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1127,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨Z523,(R Z3975 u115 115),Z523,Z523⟩,Z1331,Z2217,Z3202⟩,⟨⟨Z705,Z4069,Z705,Z705⟩,Z1517,Z2366,Z3446⟩⟩,⟨⟨⟨Z154,Z3759,Z154,Z154⟩,Z932,(R u101 (R u65 Z1704 65) 101),(R u101 Z2742 101)⟩,⟨⟨Z436,Z3919,Z436,Z436⟩,(R u71 Z1171 71),Z2022,(R u57 Z2951 57)⟩,⟨⟨Z560,(R Z4012 u115 115),Z560,Z560⟩,Z1367,Z2241,Z3263⟩,⟨⟨(R u71 Z749 71),Z4089,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1539,Z2389,Z3524⟩⟩,⟨⟨⟨Z285,Z3803,Z285,Z285⟩,(R (R u84 Z1017 84) u92 92),Z1791,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z469,Z3939,Z469,Z469⟩,(R u84 Z1225 84),(R u121 Z2102 121),(R u57 Z3013 57)⟩,⟨⟨Z602,Z4032,Z602,Z602⟩,Z1469,(R u37 Z2290 37),Z3327⟩,⟨⟨Z788,(R (R Z4109 u100 100) u115 115),Z788,Z788⟩,Z1558,Z2435,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3656,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R Z4135 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1597,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z332 71),Z3874,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1102,(R u101 Z1901 101),(R u57 Z2915 57)⟩,⟨⟨Z493,Z3963,Z493,Z493⟩,Z1291,Z2167,(R u121 Z3137 121)⟩,⟨⟨Z680,Z4055,Z680,Z680⟩,Z1505,Z2345,Z3390⟩⟩,⟨⟨⟨Z87,Z3719,Z87,Z87⟩,⟨Z882,(R Z4161 u115 115),Z882,Z882⟩,(R (R Z1655 u92 92) u128 128),(R Z2618 u52 52)⟩,⟨⟨Z386,Z3903,Z386,Z386⟩,(R u7 Z1135 7),(R u101 Z1940 101),(R u121 Z2932 121)⟩,⟨⟨Z535,Z4000,Z535,Z535⟩,(R Z1337 u92 92),Z2221,(R Z3208 u128 128)⟩,⟨⟨(R u7 Z722 7),(R Z4073 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1527,Z2370,Z3455⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3775,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z944 84),Z1726,(R u56 Z2757 56)⟩,⟨⟨Z446,Z3923,Z446,Z446⟩,Z1177,(R u56 Z2030 56),(R u57 Z2955 57)⟩,⟨⟨Z570,Z4018,Z570,Z570⟩,(R Z1388 u92 92),(R u124 Z2255 124),(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z762,(R Z4093 u115 115),Z762,Z762⟩,Z1543,Z2404,Z3531⟩⟩,⟨⟨⟨Z293,Z3826,Z293,Z293⟩,Z1032,(R Z1839 u52 52),(R u56 Z2808 56)⟩,⟨⟨Z476,Z3944,Z476,Z476⟩,(R u57 Z1244 57),Z2119,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R Z621 u5 5),Z4037,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1484,(R u101 Z2304 101),Z3335⟩,⟨⟨Z795,Z4115,Z795,Z795⟩,Z1566,Z2457,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z800,(R Z4120 u114 114),Z800,Z800⟩,Z1583,Z2474⟩,⟨⟨(R u7 Z315 7),Z3833,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1054,(R u37 Z1879 37),(R (R Z2853 u115 115) u120 120)⟩,⟨⟨Z481,Z3949,Z481,Z481⟩,(R u121 Z1265 121),Z2140,(R u124 (R u116 Z3086 116) 124)⟩,⟨⟨Z644,Z4042,Z644,Z644⟩,Z1494,(R u101 Z2317 101),Z3341⟩⟩,⟨⟨⟨Z61,Z3666,Z61,Z61⟩,⟨(R u65 Z843 65),(R Z4142 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1605,Z2560⟩,⟨⟨(R u7 Z339 7),Z3881,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1109,(R u37 Z1909 37),(R u57 Z2921 57)⟩,⟨⟨Z503,(R Z3968 u100 100),Z503,Z503⟩,Z1310,Z2191,(R u121 Z3149 121)⟩,⟨⟨Z690,(R Z4060 u115 115),Z690,Z690⟩,Z1510,Z2353,Z3432⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3746,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z892 84),(R u37 (R u1 Z1666 1) 37),(R u37 Z2719 37)⟩,⟨⟨(R u65 Z415 65),Z3909,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1973 7) 37),(R u121 Z2937 121)⟩,⟨⟨Z545,(R Z4005 u100 100),Z545,Z545⟩,Z1346,Z2227,Z3237⟩,⟨⟨(R u71 Z736 71),(R Z4080 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1532,Z2375,Z3477⟩⟩,⟨⟨⟨Z247,Z3783,Z247,Z247⟩,(R u116 (R u84 Z1000 84) 116),Z1756,(R u56 Z2766 56)⟩,⟨⟨Z454,(R Z3928 u114 114),Z454,Z454⟩,(R u56 Z1202 56),(R u57 Z2070 57),(R u121 Z2978 121)⟩,⟨⟨Z583,Z4023,Z583,Z583⟩,Z1393,(R u124 Z2265 124),(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z774,Z4102,Z774,Z774⟩,Z1550,Z2415,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z804,Z4128,Z804,Z804⟩,Z1588,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z320 71),Z3840,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1067,(R u101 Z1890 101),(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨Z485,Z3953,Z485,Z485⟩,(R u121 Z1274 121),Z2144,(R u57 Z3106 57)⟩,⟨⟨Z652,Z4048,Z652,Z652⟩,Z1498,Z2330,Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R Z4148 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1614,(R Z2565 u52 52)⟩,⟨⟨(R u71 Z362 71),Z3885,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1124,(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨⟨Z515,Z3972,Z515,Z515⟩,Z1314,Z2197,Z3183⟩,⟨⟨Z702,Z4066,Z702,Z702⟩,Z1514,Z2361,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z904 84),(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z424 65),Z3914,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1165 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z2944 121)⟩,⟨⟨Z552,Z4009,Z552,Z552⟩,Z1363,Z2234,(R Z3260 u128 128)⟩,⟨⟨(R u71 Z745 71),Z4086,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1536,Z2382,Z3500⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3789,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u116 (R u84 Z1009 84) 116),Z1773,Z2772⟩,⟨⟨Z459,Z3936,Z459,Z459⟩,(R u84 Z1219 84),(R u121 Z2093 121),(R u57 Z3010 57)⟩,⟨⟨(R Z597 u92 92),Z4027,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1406,(R u37 Z2278 37),Z3322⟩,⟨⟨Z782,(R Z4106 u100 100),Z782,Z782⟩,Z1554,Z2430,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3652,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z810,Z4132,Z810,Z810⟩,Z1592,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z328 71),Z3866,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1077,(R u101 Z1896 101),(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨Z489,Z3959,Z489,Z489⟩,(R u121 Z1280 121),Z2164,(R u57 Z3124 57)⟩,⟨⟨Z677,Z4052,Z677,Z677⟩,Z1502,Z2341,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z871,(R Z4156 u114 114),Z871,Z871⟩,Z1635,Z2613⟩,⟨⟨(R u71 Z367 71),Z3897,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1128,(R u101 Z1937 101),(R u57 Z2929 57)⟩,⟨⟨Z525,Z3978,Z525,Z525⟩,Z1334,Z2218,(R Z3205 u128 128)⟩,⟨⟨(R u7 Z713 7),Z4070,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1518,Z2367,Z3451⟩⟩,⟨⟨⟨Z156,Z3760,Z156,Z156⟩,Z935,Z1712,Z2748⟩,⟨⟨Z440,Z3920,Z440,Z440⟩,(R u71 Z1172 71),(R u56 Z2023 56),(R u57 Z2952 57)⟩,⟨⟨Z563,Z4015,Z563,Z563⟩,Z1378,Z2250,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R u71 Z751 71),Z4090,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1540,Z2394,Z3525⟩⟩,⟨⟨⟨Z287,Z3805,Z287,Z287⟩,Z1023,(R (R Z1814 u100 100) u115 115),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z470,Z3941,Z470,Z470⟩,Z1235,(R u121 Z2106 121),(R u57 Z3014 57)⟩,⟨⟨Z605,Z4033,Z605,Z605⟩,Z1470,(R u37 Z2291 37),Z3328⟩,⟨⟨Z790,(R Z4112 u100 100),Z790,Z790⟩,Z1559,Z2437,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3658,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),Z4138,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1598,(R (R Z2537 u114 114) u115 115)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3875,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1103,(R u101 (R Z1904 u69 69) 101),(R u57 Z2916 57)⟩,⟨⟨Z496,Z3964,Z496,Z496⟩,Z1299,Z2168,(R u121 Z3138 121)⟩,⟨⟨Z681,Z4056,Z681,Z681⟩,Z1506,Z2346,Z3399⟩⟩,⟨⟨⟨Z88,Z3721,Z88,Z88⟩,⟨Z883,Z4167,Z883,Z883⟩,(R Z1656 u128 128),(R Z2619 u52 52)⟩,⟨⟨Z387,Z3904,Z387,Z387⟩,(R u7 Z1139 7),(R u101 Z1941 101),(R u121 Z2933 121)⟩,⟨⟨Z538,Z4001,Z538,Z538⟩,(R Z1338 u92 92),Z2222,Z3209⟩,⟨⟨(R u7 Z723 7),(R Z4074 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1528,Z2371,Z3456⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3776,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z945 84),Z1727,Z2758⟩,⟨⟨Z450,Z3924,Z450,Z450⟩,Z1182,(R (R Z2058 u100 100) u120 120),(R u57 Z2956 57)⟩,⟨⟨Z571,Z4019,Z571,Z571⟩,(R Z1389 u92 92),Z2256,(R u64 Z3274 64)⟩,⟨⟨Z764,(R Z4094 u115 115),Z764,Z764⟩,Z1544,Z2406,Z3534⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3827,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1038,(R Z1842 u52 52),(R u56 Z2811 56)⟩,⟨⟨Z477,Z3945,Z477,Z477⟩,(R u57 Z1245 57),Z2122,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R Z625 u5 5),(R Z4038 u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1485,(R u101 Z2307 101),Z3336⟩,⟨⟨Z796,Z4116,Z796,Z796⟩,Z1577,Z2462,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2262228 ok2262228)
