import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2371750 : Store4 := (node (node (node (node (node (lf 286725) (lf 104465954168982) (lf 14093884496544902398014) (lf 983107)) (node (lf 1204243) (lf 140200551866543) (lf 3350935) (lf 1204243)) (node (lf 8117414157133615939724) (lf 62127843385361) (lf 1105972) (lf 8117414157133615939724)) (node (lf 10994736874783114616866) (lf 1013431976714698912) (lf 11543150636) (lf 10994736874783114616866))) (node (node (lf 4630814725) (lf 104466155389082) (lf 3350935) (lf 15034081376)) (node (lf 29139004465157) (lf 106115288670369) (lf 3244369) (lf 29139004465157)) (node (lf 1318945) (lf 5839167561) (lf 1106044) (lf 1318945)) (node (lf 7449485359) (lf 68726792478765) (lf 12885426228) (lf 7449485359))) (node (node (lf 84122371432581) (lf 106115557187741) (lf 3195163) (lf 15033401440)) (node (lf 100615985504407) (lf 11953868503918561476612) (lf 3408241) (lf 100615985504407)) (node (lf 106113677893785) (lf 14832853147) (lf 10201563160) (lf 106113677893785)) (node (lf 62125695672361) (lf 1657386792661942320) (lf 12214730806) (lf 62125695672361))) (node (node (lf 1695903) (lf 69823216705567) (lf 3244331) (lf 1695903)) (node (lf 50031738724379) (lf 7315529805) (lf 3375485) (lf 50031738724379)) (node (lf 29140078338053) (lf 123160135155868) (lf 10469998620) (lf 29140078338053)) (node (lf 33538661720085) (lf 25233924214) (lf 13087801408) (lf 33538661720085)))) (node (node (node (lf 1106053) (lf 12886417590) (lf 140754603065534) (lf 647240)) (node (lf 1812127763) (lf 9371810785588483047582) (lf 3522881) (lf 1812127763)) (node (lf 2214846487) (lf 5839167571) (lf 12886007872) (lf 2214846487)) (node (lf 129205167038635) (lf 1153045214430625952) (lf 11543314476) (lf 129205167038635))) (node (node (lf 188423) (lf 68723570860085) (lf 3547567) (lf 1695864)) (node (lf 86321931657363) (lf 9445602264933595545776) (lf 3211615) (lf 86321931657363)) (node (lf 35736342732817) (lf 6510256201) (lf 94568200896536) (lf 35736342732817)) (node (lf 7449468967) (lf 1957999) (lf 1695796) (lf 7449468967))) (node (node (lf 95118293082253) (lf 1564735) (lf 3277089) (lf 1015928)) (node (lf 7896026205551422750854) (lf 12101424440460528091144) (lf 3539315) (lf 7896026205551422750854)) (node (lf 106113677861009) (lf 68725987057755) (lf 10469408796) (lf 106113677861009)) (node (lf 62125695639569) (lf 974899) (lf 105565599039546) (lf 62125695639569))) (node (node (lf 1140957193) (lf 106115691405495) (lf 3391797) (lf 1140957193)) (node (lf 120409073885339) (lf 1695823) (lf 3473789) (lf 120409073885339)) (node (lf 30239321546787) (lf 105784551419033653416149022) (lf 12214255656) (lf 30239321546787)) (node (lf 11363464594523139899412) (lf 8389615675) (lf 12885819456) (lf 11363464594523139899412)))) (node (node (node (lf 1335431) (lf 94905178124558541550665754) (lf 17249059008) (lf 15033172040)) (node (lf 10403111059) (lf 1441187619047702560) (lf 3293511) (lf 10403111059)) (node (lf 4228112411) (lf 6241820693) (lf 1695879) (lf 4228112411)) (node (lf 90673421238059478307602444) (lf 15973531814) (lf 117659287601196) (lf 90673421238059478307602444))) (node (node (lf 1237127) (lf 35738221977629) (lf 3211535) (lf 15033172052)) (node (lf 1237015) (lf 9445602263833815416992) (lf 3195235) (lf 1237015)) (node (lf 87046201075363972919820312) (lf 8120868889) (lf 13087473688) (lf 87046201075363972919820312)) (node (lf 11745452199) (lf 13503584176538449985582) (lf 1015860) (lf 11745452199))) (node (node (lf 112711552966797) (lf 69823350956091) (lf 3211559) (lf 112711552966797)) (node (lf 6789122479188201341064) (lf 1794253) (lf 3408249) (lf 6789122479188201341064)) (node (lf 2885984291) (lf 68725987057741) (lf 13087506460) (lf 2885984291)) (node (lf 97318457409680) (lf 13651140118577370775602) (lf 12482936890) (lf 97318457409680))) (node (node (lf 5436088337) (lf 106115691372719) (lf 3522869) (lf 5436088337)) (node (lf 1286173) (lf 909391) (lf 3441023) (lf 1286173)) (node (lf 12282355879) (lf 123710025162911) (lf 1597480) (lf 12282355879)) (node (lf 11437260579116744491030) (lf 1711436586065690684) (lf 1597512) (lf 11437260579116744491030)))) (node (node (node (lf 873787397950718084) (lf 104466222637226) (lf 3227907) (lf 17046683720)) (node (lf 29139004465171) (lf 106115691389105) (lf 3244363) (lf 29139004465171)) (node (lf 10671579287) (lf 122060220711062) (lf 1106032) (lf 10671579287)) (node (lf 846773498580123788) (lf 7449960491) (lf 11543740460) (lf 846773498580123788))) (node (node (lf 22541129293829) (lf 33538661785629) (lf 3457297) (lf 17046683732)) (node (lf 84023517438318590189256710) (lf 811075) (lf 3211631) (lf 84023517438318590189256710)) (node (lf 106113677910169) (lf 6376104027) (lf 117657945423896) (lf 106113677910169)) (node (lf 35737416622125) (lf 62129856946225) (lf 12214403126) (lf 35737416622125))) (node (node (lf 1433745) (lf 69823350956079) (lf 3424553) (lf 1433745)) (node (lf 828750302635262088) (lf 1925339) (lf 3506553) (lf 828750302635262088)) (node (lf 29139809902627) (lf 68725718491165) (lf 117658213859356) (lf 29139809902627)) (node (lf 3557187619) (lf 8523800663) (lf 12483231802) (lf 3557187619))) (node (node (lf 14026940557) (lf 140200686117023) (lf 3359035) (lf 14026940557)) (node (lf 121506572230797) (lf 1958095) (lf 1105960) (lf 121506572230797)) (node (lf 1333091880732508168) (lf 53332555735073) (lf 688168) (lf 1333091880732508168)) (node (lf 11437512784544503480342) (lf 2089087) (lf 1597524) (lf 11437512784544503480342))))) (node (node (node (node (lf 548869) (lf 101167352037526) (lf 14093884496544365527102) (lf 1597560)) (node (lf 1543675923) (lf 140200551866527) (lf 3375425) (lf 1543675923)) (node (lf 8117414155484147122316) (lf 101553310987325458780586000) (lf 12214255623) (lf 8117414155484147122316)) (node (lf 102816082665643) (lf 1153045214564941984) (lf 100067101294636) (lf 102816082665643))) (node (node (lf 10000343173) (lf 1548349) (lf 3449251) (lf 917583)) (node (lf 46732801187861) (lf 141300197695665) (lf 3424597) (lf 46732801187861)) (node (lf 35736342749213) (lf 8120885333) (lf 17046757502) (lf 35736342749213)) (node (lf 4228243499) (lf 68727060930637) (lf 548916) (lf 4228243499))) (node (node (lf 79174032212100) (lf 103916399599773) (lf 3326235) (lf 139653010145376)) (node (lf 118208171548823) (lf 12027664488512300269574) (lf 3457393) (lf 118208171548823)) (node (lf 123705863938201) (lf 14967070875) (lf 139648178307096) (lf 123705863938201)) (node (lf 62126769446957) (lf 1657386792527724592) (lf 12214796342) (lf 62126769446957))) (node (node (lf 1695919) (lf 69823216672815) (lf 3309867) (lf 1695919)) (node (lf 10404368998033204142098) (lf 7315628109) (lf 3391869) (lf 10404368998033204142098)) (node (lf 10773096719422698307588) (lf 121510666272924) (lf 139648446742556) (lf 10773096719422698307588)) (node (lf 1387141674136125476) (lf 8523849851) (lf 12885491776) (lf 1387141674136125476)))) (node (node (node (lf 1335429) (lf 12416630936) (lf 140754602934462) (lf 1695816)) (node (lf 82814444134824463330082835) (lf 9371806279240076607646) (lf 3547567) (lf 82814444134824463330082835)) (node (lf 4228128799) (lf 5704933395) (lf 589831) (lf 4228128799)) (node (lf 1053937981860438178) (lf 1594332548849745954) (lf 11543371820) (lf 1053937981860438178))) (node (node (lf 319495) (lf 68723570860077) (lf 3178765) (lf 1695868)) (node (lf 86321931657349) (lf 9445602264933595545760) (lf 3318163) (lf 86321931657349)) (node (lf 35736342700049) (lf 8120967253) (lf 10200973336) (lf 35736342700049)) (node (lf 7449600047) (lf 69826572574827) (lf 688180) (lf 7449600047))) (node (node (lf 95118293049477) (lf 35738356244535) (lf 3326241) (lf 17046683768)) (node (lf 1253401) (lf 876635) (lf 3211639) (lf 1253401)) (node (lf 123705863905425) (lf 68725718605909) (lf 100066027552796) (lf 123705863905425)) (node (lf 62126769446929) (lf 1007699) (lf 13087752250) (lf 62126769446929))) (node (node (lf 2214731789) (lf 106115691405487) (lf 3424565) (lf 2214731789)) (node (lf 102815008776339) (lf 663631) (lf 3539325) (lf 102815008776339)) (node (lf 30239724216359) (lf 123710025195735) (lf 12482723880) (lf 30239724216359)) (node (lf 1387141674136010772) (lf 8523833451) (lf 12885884992) (lf 1387141674136010772)))) (node (node (node (lf 1335443) (lf 94905178115550791936065562) (lf 17248813248) (lf 917576)) (node (lf 84672462880915) (lf 1441187619047604256) (lf 3342663) (lf 84672462880915)) (node (lf 6375596059) (lf 12544200348022960848916) (lf 688135) (lf 6375596059)) (node (lf 97318390292621) (lf 7449976939) (lf 123156845821996) (lf 97318390292621))) (node (node (lf 1368199) (lf 68723839311925) (lf 3244303) (lf 917588)) (node (lf 30238247673875) (lf 565315) (lf 3228003) (lf 30238247673875)) (node (lf 88521357631641) (lf 8120967241) (lf 10201137176) (lf 88521357631641)) (node (lf 12819226795) (lf 17114718443) (lf 102266795671606) (lf 12819226795))) (node (node (lf 385041) (lf 35738356211759) (lf 3309863) (lf 385041)) (node (lf 720660063086346376) (lf 1925325) (lf 3424633) (lf 720660063086346376)) (node (lf 6644080675) (lf 68725987057693) (lf 10469572636) (lf 6644080675)) (node (lf 105564995960976) (lf 8523817079) (lf 117660227125306) (lf 105564995960976))) (node (node (lf 82209907429036952849055752) (lf 106115691372703) (lf 3359031) (lf 82209907429036952849055752)) (node (lf 51129505521691) (lf 1712335) (lf 10201653272) (lf 51129505521691)) (node (lf 819750800901554310) (lf 140202833862815) (lf 589864) (lf 819750800901554310)) (node (lf 11437512784544503578662) (lf 1711436586065559612) (lf 1695811) (lf 11437512784544503578662)))) (node (node (node (lf 872488965) (lf 104466222637210) (lf 3252619) (lf 688207)) (node (lf 46732801122323) (lf 106115691323553) (lf 3260747) (lf 46732801122323)) (node (lf 12819095707) (lf 14899929238) (lf 983047) (lf 12819095707)) (node (lf 103365704237196) (lf 16040943787) (lf 139649520484396) (lf 103365704237196))) (node (node (lf 40134925950981) (lf 68723570810925) (lf 3490067) (lf 14362280022)) (node (lf 87421443301523) (lf 1630403) (lf 3285391) (lf 87421443301523)) (node (lf 123705863954585) (lf 6241869851) (lf 123155503644696) (lf 123705863954585)) (node (lf 35737416622121) (lf 62129856716849) (lf 13893025846) (lf 35737416622121))) (node (node (lf 1695889) (lf 69823350956063) (lf 3457321) (lf 1695889)) (node (lf 1269787) (lf 1053962173398220994) (lf 3539321) (lf 1269787)) (node (lf 29140078338083) (lf 105180088500219139439820828) (lf 123155772080156) (lf 29140078338083)) (node (lf 3557187603) (lf 8523800631) (lf 12483264570) (lf 3557187603))) (node (node (lf 11879456905) (lf 105015911309487) (lf 3440955) (lf 11879456905)) (node (lf 121508719730837) (lf 1712209) (lf 11543085063) (lf 121508719730837)) (node (lf 1333091880732491784) (lf 123710025212113) (lf 917544) (lf 1333091880732491784)) (node (lf 105015642742935) (lf 69826975227967) (lf 15033983072) (lf 105015642742935))))) (node (node (node (node (lf 286739) (lf 104465886920854) (lf 14093884494345342271550) (lf 1015875)) (node (lf 1812111379) (lf 140200551833775) (lf 3408193) (lf 1812111379)) (node (lf 8117414157133615890572) (lf 123709085556881) (lf 12483354682) (lf 8117414157133615890572)) (node (lf 102815948431523) (lf 9445746397716005126304) (lf 102266124582956) (lf 102815948431523))) (node (node (lf 81373256810629) (lf 35738222026805) (lf 3482023) (lf 1695856)) (node (lf 46732801122309) (lf 141300197630113) (lf 3490133) (lf 46732801122309)) (node (lf 35736342749209) (lf 8120967255) (lf 85772107743256) (lf 35736342749209)) (node (lf 7449468971) (lf 68727060930605) (lf 1597492) (lf 7449468971))) (node (node (lf 9887797112474236461060) (lf 106115557073053) (lf 3178785) (lf 983152)) (node (lf 118209782161559) (lf 963883583311200390) (lf 3482023) (lf 118209782161559)) (node (lf 106113677893777) (lf 122060556427418) (lf 10469310492) (lf 106113677893777)) (node (lf 35737416572945) (lf 1007735) (lf 12214829110) (lf 35737416572945))) (node (node (lf 927837191354318982) (lf 69823216672799) (lf 3457325) (lf 927837191354318982)) (node (lf 102815008792731) (lf 14832771277) (lf 3416479) (lf 102815008792731)) (node (lf 10773132750418740527108) (lf 123160135041180) (lf 11543085096) (lf 10773132750418740527108)) (node (lf 1387141674136125460) (lf 8389615723) (lf 13893107776) (lf 1387141674136125460)))) (node (node (node (lf 1597573) (lf 1531963) (lf 140203706269886) (lf 688200)) (node (lf 10134659219) (lf 1581121) (lf 3227973) (lf 10134659219)) (node (lf 6375612447) (lf 6107586579) (lf 1105992) (lf 6375612447)) (node (lf 1417261) (lf 1958087) (lf 13892943916) (lf 1417261))) (node (node (lf 581639) (lf 68723570860061) (lf 3244301) (lf 17047347326)) (node (lf 83572884127876) (lf 9445602264933595480224) (lf 3342687) (lf 83572884127876)) (node (lf 53330676293649) (lf 8120868937) (lf 102264782405656) (lf 53330676293649)) (node (lf 12819243183) (lf 69826572574767) (lf 917556) (lf 12819243183))) (node (node (lf 112710479093893) (lf 35738356244527) (lf 3178789) (lf 112710479093893)) (node (lf 13745439023113) (lf 12175328519692063703106) (lf 3252619) (lf 13745439023113)) (node (lf 123708011454617) (lf 68725718605853) (lf 102265050841116) (lf 123708011454617)) (node (lf 106114751783085) (lf 1007667) (lf 12482838586) (lf 106114751783085))) (node (node (lf 2214731785) (lf 106115691405471) (lf 3473717) (lf 2214731785)) (node (lf 981871590655615122) (lf 647239) (lf 3359103) (lf 981871590655615122)) (node (lf 10846928735012479320070) (lf 140202833862875) (lf 12885426216) (lf 10846928735012479320070)) (node (lf 1499191) (lf 8523833403) (lf 12885917760) (lf 1499191)))) (node (node (node (lf 1597587) (lf 105016045559963) (lf 3162371) (lf 983112)) (node (lf 1220629) (lf 1441187618913386528) (lf 3490121) (lf 1220629)) (node (lf 4228112407) (lf 1761367) (lf 1106004) (lf 4228112407)) (node (lf 846773498580123788) (lf 7315742819) (lf 11543642156) (lf 846773498580123788))) (node (node (lf 1630343) (lf 68723839311917) (lf 3260687) (lf 983124)) (node (lf 30238650343447) (lf 581699) (lf 3309923) (lf 30238650343447)) (node (lf 106113677910173) (lf 8120770585) (lf 13892780056) (lf 106113677910173)) (node (lf 12819226791) (lf 17114718383) (lf 105565330604086) (lf 12819226791))) (node (node (lf 9961593105864873607174) (lf 35738356211743) (lf 3326247) (lf 9961593105864873607174)) (node (lf 828750302635278484) (lf 1794255) (lf 3449251) (lf 828750302635278484)) (node (lf 11476983971) (lf 68725718556749) (lf 13892812828) (lf 11476983971)) (node (lf 3691421747) (lf 8121147479) (lf 123157785346106) (lf 3691421747))) (node (node (lf 9731940489) (lf 140200686117047) (lf 3408183) (lf 9731940489)) (node (lf 88521223397517) (lf 1695943) (lf 10470088732) (lf 88521223397517)) (node (lf 1333091880732508196) (lf 140202699579551) (lf 647208) (lf 1333091880732508196)) (node (lf 11437512784544503578646) (lf 14020088513050138345532) (lf 1695939) (lf 11437512784544503578646)))) (node (node (node (lf 2483200005) (lf 855787295844155546) (lf 3285391) (lf 1695828)) (node (lf 29138736029701) (lf 141300197744817) (lf 3293515) (lf 29138736029701)) (node (lf 14966579355) (lf 14430027926) (lf 1106040) (lf 14966579355)) (node (lf 103365905588364) (lf 15973834922) (lf 12214255668) (lf 103365905588364))) (node (node (lf 40134926016521) (lf 68723570810909) (lf 3178773) (lf 14362312790)) (node (lf 100615582834835) (lf 46734412161093) (lf 3342703) (lf 100615582834835)) (node (lf 123708011454623) (lf 6376087635) (lf 10201464856) (lf 123708011454623)) (node (lf 62126769446959) (lf 1657386792662171696) (lf 12214501430) (lf 62126769446959))) (node (node (lf 1302663) (lf 69823216705591) (lf 3522857) (lf 1302663)) (node (lf 32437673631771) (lf 1679437) (lf 3187075) (lf 32437673631771)) (node (lf 29140078370853) (lf 123709890977949) (lf 10469900316) (lf 29140078370853)) (node (lf 3959873587) (lf 7986667575) (lf 139650460008506) (lf 3959873587))) (node (node (lf 14026940553) (lf 105015911309471) (lf 3522875) (lf 14026940553)) (node (lf 6936696433977169445004) (lf 62127843418185) (lf 11543830572) (lf 6936696433977169445004)) (node (lf 1400875) (lf 141302345490653) (lf 983080) (lf 1400875)) (node (lf 855785096552431766) (lf 14093884496544902529118) (lf 917571) (lf 855785096552431766))))) (node (node (node (node (lf 9518817198302440767492) (lf 106115288719513) (lf 140754603065566) (lf 1597564)) (node (lf 5570207763) (lf 140200551833759) (lf 3440961) (lf 5570207763)) (node (lf 2214846491) (lf 114912791199888) (lf 12885426183) (lf 2214846491)) (node (lf 129204227498147) (lf 1153045214564843680) (lf 105564659515436) (lf 129204227498147))) (node (node (lf 73735) (lf 68723839311931) (lf 3514795) (lf 983119)) (node (lf 83418980732527781374738436) (lf 7121298999747529801888) (lf 3277149) (lf 83418980732527781374738436)) (node (lf 53330676293663) (lf 8120885321) (lf 10200875032) (lf 53330676293663)) (node (lf 4228243495) (lf 68726792233005) (lf 589876) (lf 4228243495))) (node (node (lf 9887797121271134789636) (lf 103916332482716) (lf 3244321) (lf 1015920)) (node (lf 118209782210711) (lf 5436416009) (lf 3359091) (lf 118209782210711)) (node (lf 123708011454621) (lf 1810525) (lf 94568469331996) (lf 123708011454621)) (node (lf 62126769446953) (lf 974931) (lf 139650191573046) (lf 62126769446953))) (node (node (lf 1187857) (lf 96114251522628260181950494) (lf 3375413) (lf 1187857)) (node (lf 102814874558611) (lf 14832738445) (lf 3441021) (lf 102814874558611)) (node (lf 1368103) (lf 1826911) (lf 426024) (lf 1368103)) (node (lf 1387137825643986964) (lf 8389615707) (lf 12885590080) (lf 1387137825643986964)))) (node (node (node (lf 1204359) (lf 94905178124558541550665770) (lf 141304358772929) (lf 14362001480)) (node (lf 10403094675) (lf 1441187619047702576) (lf 3227975) (lf 10403094675)) (node (lf 2080595991) (lf 51132995624981) (lf 1695751) (lf 2080595991)) (node (lf 59926403964965) (lf 1630375) (lf 11543412780) (lf 59926403964965))) (node (node (lf 1122439) (lf 35738221977645) (lf 3162383) (lf 14362001492)) (node (lf 85771907383428) (lf 9445602264933327044768) (lf 3514795) (lf 85771907383428)) (node (lf 87046200935750735069642768) (lf 5704851481) (lf 105563317338136) (lf 87046200935750735069642768)) (node (lf 16040468655) (lf 13503521126143666798638) (lf 983092) (lf 16040468655))) (node (node (lf 112711552835717) (lf 35738356244511) (lf 3195173) (lf 112711552835717)) (node (lf 101715094462613) (lf 1695949) (lf 3375481) (lf 101715094462613)) (node (lf 2617548835) (lf 68725987057749) (lf 105563585773596) (lf 2617548835)) (node (lf 106114751766673) (lf 679987) (lf 13893058618) (lf 106114751766673))) (node (node (lf 3288604689) (lf 140200686117051) (lf 3506485) (lf 3288604689)) (node (lf 981886983952621714) (lf 778319) (lf 3383707) (lf 981886983952621714)) (node (lf 12282290339) (lf 140202833862871) (lf 548904) (lf 12282290339)) (node (lf 65425170161703) (lf 1711436586065690716) (lf 589891) (lf 65425170161703)))) (node (node (node (lf 1597603) (lf 105015911211163) (lf 3195139) (lf 1015880)) (node (lf 29138736029715) (lf 106115691421881) (lf 3195211) (lf 29138736029715)) (node (lf 12819112095) (lf 14899929286) (lf 917511) (lf 12819112095)) (node (lf 103365905588394) (lf 7315742763) (lf 11543707692) (lf 103365905588394))) (node (node (lf 1122313) (lf 68723839311901) (lf 3326223) (lf 1015892)) (node (lf 30238650327059) (lf 680003) (lf 3342691) (lf 30238650327059)) (node (lf 123705863954589) (lf 1794139) (lf 10201235480) (lf 123705863954589)) (node (lf 1450033) (lf 1144045712696787118) (lf 12214362166) (lf 1450033))) (node (node (lf 1302673) (lf 69823350956087) (lf 3408169) (lf 1302673)) (node (lf 828750302635278472) (lf 1925327) (lf 3473785) (lf 828750302635278472)) (node (lf 11409866915) (lf 68725718556701) (lf 10469670940) (lf 11409866915)) (node (lf 3959857203) (lf 8121147447) (lf 12483166266) (lf 3959857203))) (node (node (lf 10805715085) (lf 140200686117039) (lf 3424567) (lf 10805715085)) (node (lf 121506572230805) (lf 1827023) (lf 327687) (lf 121506572230805)) (node (lf 1333088032240467976) (lf 1843297) (lf 1695784) (lf 1333088032240467976)) (node (lf 11437512780695877238806) (lf 1711436585126035516) (lf 688195) (lf 11437512780695877238806)))) (node (node (node (lf 4630683653) (lf 103366643761306) (lf 3293443) (lf 14362992726)) (node (lf 46732801155093) (lf 141300197728433) (lf 3342667) (lf 46732801155093)) (node (lf 8191210140627843104918) (lf 122060220711062) (lf 1015815) (lf 8191210140627843104918)) (node (lf 3288719399) (lf 68727060930667) (lf 12482723892) (lf 3288719399))) (node (node (lf 40134926082057) (lf 106115557187757) (lf 3227927) (lf 15033368672)) (node (lf 118207768879251) (lf 46734143692805) (lf 3375473) (lf 118207768879251)) (node (lf 88521223381137) (lf 6376087579) (lf 10201530392) (lf 88521223381137)) (node (lf 35737416605737) (lf 13577312605488510795824) (lf 123157516910646) (lf 35737416605737))) (node (node (lf 1433759) (lf 69823216705583) (lf 3195179) (lf 1433759)) (node (lf 32437539397651) (lf 6241787981) (lf 3219847) (lf 32437539397651)) (node (lf 29139809902597) (lf 123709890863261) (lf 10469965852) (lf 29139809902597)) (node (lf 3691405347) (lf 13798732086666477617206) (lf 12885450816) (lf 3691405347))) (node (node (lf 14027071633) (lf 140200551866551) (lf 3277119) (lf 14027071633)) (node (lf 8117414157133615939732) (lf 62128917192777) (lf 425991) (lf 8117414157133615939732)) (node (lf 58827831894059) (lf 1153045214564942032) (lf 1015848) (lf 58827831894059)) (node (lf 104465954168998) (lf 14093884496544902529086) (lf 1597552) (lf 104465954168998))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab2326c1c3051d 0x11a2327c245028e 0x1946268846989ca 0x194e27184e509a1) (w 0xfc232ac3f107c2 0x108c235465787d2 0x196e16c83628cb3 0xb3420c84cd0931)) (q (w 0x10a4244465d800e 0x19860ea81e48cbf 0x1066003841b0831 0x15420b84df0861) (w 0x1354243441b800e 0x13bc239466389a6 0x199627284e288e7 0x19a61488667890a))) (q (q (w 0x1292335c1d703c9 0x1964273466d884e 0x19c621484da8cdf 0x10da339c15d03c5) (w 0x124c21bc0550842 0x131e26383d08927 0xfca0a5c14b00c9 0x13bc270467586ae)) (q (w 0x10a621484708cef 0x19e61af835d05b5 0x11da33dc4ef0905 0x1354269447789aa) (w 0x19fe27784ec8cfb 0x19ee1ff867b09d9 0x130225fc67f097d 0x137c24b46818cca)))) (q (q (q (w 0x1a0e02a82cd0862 0x14162e585050031 0x1a1628a861d00c9 0x12122fcc5f90031) (w 0x19c41f0468788d2 0x131423244898912 0x11b2338c4e908cb 0x9b40324689884a)) (q (w 0x79e0ea81e684db 0x19c60c8867107e1 0xf2c1f9468b874a 0xfa41f943cb8626) (w 0x1a3e24482948d1b 0x1a4614a868703d5 0x1a4e1f0865103cd 0x1a4a34ac65107c1))) (q (q (w 0x6cc032469387ae 0x8bc11985988d2f 0x1a6613482008b33 0x1a6e13b827900c9) (w 0x86c10f81170d2d 0x160c34c8586822f 0x9b6135826c8b07 0x86a210c421093d)) (q (w 0xdbc20546978492 0xa0414180648d3b 0x1a7e13d82188507 0x1a860ee824b0421) (w 0x1a7a351c4970599 0x9f410d469f8306 0x1a7c03286a581ca 0x1aa61b880648d4f))))) (q (q (q (q (w 0x7d2355c3cd07e5 0xf2a356c3db04ba 0x108c21384e7094a 0x128a1e5c46b08de) (w 0x124353442389aa 0x128e1f6820e884f 0x100e20283c50805 0xfc2202c4d509cd)) (q (w 0x8a40f484a58cde 0xf8c1f846af83ae 0x75c11281e28d63 0x1ad619985528d67) (w 0x154a35bc3d307c1 0xcb42a946b9866a 0x1af6062831a8d77 0x152c1b786b90a4a))) (q (q (w 0x158c1ea83d70ab2 0x156a2acc3e10d6e 0x11e22acc5590d6a 0x95c14746778cee) (w 0x1ae606080648d6b 0x10f21b5c36b062d 0x1c053841509ba 0x10d425d847e814f)) (q (w 0x3b2133c05504ce 0x78a21ec08f0682 0x9a410d447f8476 0x1b0604f81ea8d7f) (w 0x7da361c65103c5 0xa3a362c0290056 0xfa412583f10cce 0x1b1e32881e48ccf)))) (q (q (q (w 0x1b260e183a50ccd 0x52a365c0c50405 0x464077413b8276 0x1b3619a86188297) (w 0x126a367c0510339 0x107625382cd083a 0x52a24dc32d0c31 0x31418e414b8122)) (q (w 0x126624c82cc863b 0x1162253c3d70b8d 0x109422d445989aa 0x47608e80ee884b) (w 0x192368c43100a9 0xf0a369c1cf039a 0x5e2340c3f10d02 0x1a2422d46d582ce))) (q (q (w 0x19ae114866a88b7 0x106a333c2270ccd 0x11fa059c0b50166 0xdc36a40b583aa) (w 0x2ac05480188d13 0x1b5e11386568dab 0x7da36cc2290d19 0x8940f246db83aa)) (q (w 0x59c10246dd83ae 0x127e24f82cc840b 0x412246c4cd0919 0x1a9c21386df827e) (w 0x1b7e02486de884f 0x7a2370c3e30801 0xc6a371c1d70452 0xfca372c0b106ce)))))) (q (q (q (q (q (w 0x794202c46b080a 0x1846196861088d7 0xb461b282d106c1 0x86a1b0c2ff0785) (w 0xcac30843658482 0x196e169865a8c23 0x35a373c6530db1 0xdcc0328031005e)) (q (w 0x192374c38705ee 0x14e2142c285050e 0x9d4205836f0646 0x1844198852f081e) (w 0x884005818a850f 0x91c32d843d015e 0x36406b80fb011a 0xdcc0d786e900f6))) (q (q (w 0xabc205840906f6 0x81c207814d0556 0x2360c6800b84ea 0x11c41f083c90ce5) (w 0x13ac272848b09a2 0x6be1d283f709c6 0xa1c046856d0bd2 0x236308823b068e)) (q (w 0x1702143c1d50ce5 0x6be11d8569035e 0xf5c11d86950ce5 0xcb42b9437b83aa) (w 0x2340d7837b087b 0x9c4032408d868e 0x1adc30c41af84e6 0x138c27284d1065a)))) (q (q (q (w 0x8ec1d283f706f7 0x184a046c08d068e 0x236046852f865a 0x17060a0814d05a1) (w 0x87a202c3e30809 0x3c41b140f981f2 0x172c33c854c8dd3 0x8fc13782ac8b97)) (q (w 0x148c13685dc8dd7 0x3f2291c2490dc2 0xd0410d46ed8092 0xcac198853a8ddf) (w 0x129e1e984a68a77 0x10d2373c6e707c1 0x1b5407e44358976 0x39410e81850326))) (q (q (w 0xb541b144bb80ca 0x137c22746d5859e 0x1bc61f183f2889f 0x1b642e585dd047a) (w 0x1b9c2d945cb868e 0x1b1e36383e08bbb 0x158c11e86f38146 0x1564051866a8ac7)) (q (w 0x139424584d108e2 0x1bd636c84e309d6 0x1bde17b82f3070d 0x11ae11e80a308d5) (w 0x3f400a800d0159 0x8740c481930cf2 0x51c032826d01ca 0x2b60e781cd048a))))) (q (q (q (q (w 0x1be6207826f0d39 0x15421784dd0889 0xb34210844a888b 0x3e612180f88843) (w 0x662225c32d0bc5 0x3e633c818901f2 0x3e237dc1670721 0x3e6196860b0be2)) (q (w 0x7340e7826d0975 0x17c4286860b01f2 0x186207cc23f065a 0x154c23583e30df2) (w 0x7542e0834701f2 0x3e619683230c1e 0xcb407c86e70b99 0x112c308834707ae))) (q (q (w 0x3e419685b881f3 0xcb4198853281f3 0x173207cc0f90977 0xcb42c4460b865a) (w 0x3e604680f90b13 0xf8c35b865307dd 0x1be60c482188dcf 0x52c06a46fd8486)) (q (w 0x1c06134860a8dff 0x187a381c3310a59 0xbc06281af0646 0x1c1610380d901aa) (w 0x1c1429a84f3035d 0x25404f80fd0092 0x11c4108866b01b6 0x13ac277848b08f2)))) (q (q (q (w 0xfa411486d909c2 0x51c1a3870103ae 0x19e2380c249048a 0xcc429685310df2) (w 0x14c619885348a5b 0x19ac04f86b70a85 0x139424584d108e2 0x19e636c84e309d6)) (q (w 0x103c10385310a5a 0xd1c380864f054e 0x13ca327c245028e 0xc4017833101ae) (w 0x1c0437b81ae8e03 0x35214cc29d0532 0x47e060811f01ee 0x194018803303f9))) (q (q (w 0x47c0568702853b 0xaac1be829d00ba 0x193c0e681cf0532 0x14b202ec245028e) (w 0x73c14c805d040e 0x17612281470c9e 0xc8c30f80c50631 0x2b629882f505ee)) (q (w 0x47c032405d80ba 0x81c155837d0e02 0x1a7429c411f828e 0xf8435b83d50a86) (w 0x1344238866b013e 0x138c27584e50916 0x103c33c437d8db2 0x2b41a3811f06fa))))))) (q (q (q (q (q (q (w 0x7340e7829900ba 0x112c0a382450c9e 0x1ada02ec0f90c22 0x138c27280ad89a2) (w 0x182a08fc3e307e6 0x2bc068437d8dea 0x3c0188009005e 0xd1c134837c815f)) (q (w 0x103c1bd85ca86fb 0xdf415382af047e 0x196c16885c1040e 0x1bd4381437b8daa) (w 0xd8c173819c8a5b 0x14b41be823f0dde 0x802173c37b068e 0x194060837b840e))) (q (q (w 0xa6436a8207015e 0xb9c0e685c1039e 0xa6c14c40af85a2 0x14e427986a88533) (w 0xb941918331070e 0x8fc14c86ef06c6 0xb9c0e681cf015e 0x80214dc2d10daa)) (q (w 0xcc429c40c7818e 0xa8414e437d8646 0x31c1be413d827a 0x4f414d82a3053a) (w 0x7340e782990daa 0x14b417380af05a2 0xd1c02e844b015e 0x140c0405d81f2)))) (q (q (q (w 0x137c220845f01c6 0x44c19f80550862 0xffc3708399034a 0x11e427684a30422) (w 0x8a436c84e109de 0x19c1f183d303ae 0x9a40d7859b0b0a 0x162c27d824904ea)) (q (w 0x164a057c58d09fa 0x2c2cd40c78656 0x139426880c70d6e 0x16141a386d909c6) (w 0x170410382ab0482 0x2e1a380f1015e 0x2c09ec3310a51 0x103c35b859a8017))) (q (q (w 0x138c27284d1018e 0xa9c12085850db2 0x3c405785c1040e 0x2be09e800b068e) (w 0xc8c06a80c50b21 0x1b642c286bf01ee 0xf8426984d509ce 0x31c207859b07a6)) (q (w 0xa8c14f82a5068e 0x2e09e800b015e 0x2be207811f0b35 0x31e13486f50b09) (w 0x81c0f680c50b05 0xc8c2c840f78b0e 0x81c155824701ee 0x161c00580c70b82))))) (q (q (q (q (w 0xd1c04680f900ba 0x8f41988529015e 0x161c005854705a2 0xd1c04680f900ba) (w 0x40410b81948017 0x137c25c405d8486 0x23616683af092e 0x24a057c18702ad)) (q (w 0x6407280a90176 0x12c0c1818500ca 0x124121819d032e 0x862049c243033a) (w 0xc4436c40bb830a 0x13bc26340c78cd6 0x3e61eb83e081ef 0xc4409ec6950cd5))) (q (q (w 0x105426e844c830f 0xfd20b1c00702c6 0x12402e421789ce 0x13bc23c405d84da) (w 0x19ac10884670533 0x17540ea83e90452 0x103c1c1429b8b7e 0x3bc1a1832b0536)) (q (w 0x40404a80a901b6 0x15c02486df0516 0x174124824500b2 0x46c0d9828a80b3) (w 0x65a0ccc1010332 0x13bc23c820f02fa 0x16fc0ea866b08ce 0x11f20bec5d50452)))) (q (q (q (w 0x36c27582110916 0x25418880ff0db2 0x139c1f8428b8452 0xf8c145817c8537) (w 0x16fc32185d503aa 0x17412482450656 0x2c22580590d36 0xd9c183838082fb)) (q (w 0x133c27784ed0a46 0x66402884a707c2 0x91402e80590d36 0xfa4145813c80bb) (w 0x5f402e81d7027b 0x92402c869b094e 0x16622582450016 0x176049832b0bf5))) (q (q (w 0x122c2738471018d 0xf8426984db09aa 0xcac2df85d507ae 0xcb42f8405d80ba) (w 0x97430c40938126 0x754196860b027a 0x61c2ee40c7894e 0x129c04980c70b66)) (q (w 0x164156805d081e 0x16622582450016 0xa9c0d780490339 0x112c1228059040e) (w 0xe04195862080b3 0x2c02c82f305ee 0x17620b800680b3 0x106202cc0590975)))))) (q (q (q (q (q (w 0x24e0ed81d902be 0x31e2e381d50ac5 0x16fc11e81d50de5 0x31c375840f0ab6) (w 0x31e22580590656 0x152c09ec35708d5 0x5f61e483c507ae 0x154a0c3c43500a9)) (q (w 0xcb41f181d5027a 0x5f4063832d0b72 0x9a415340c780b2 0x112c11f80c7040e) (w 0xd5c08f854282fb 0x14ec292840f047a 0x31c13482ad0662 0x112c11f805902fa))) (q (q (w 0xc44238866a818f 0x153426d86f50916 0xdbc1c1411f8ab2 0x17320ccc40f02fb) (w 0xcb408f83570dea 0xa2e18f861e823f 0x16602c80c7023d 0xeda063c2bb0589)) (q (w 0xcc0b9411f85f2 0x32601880c882e7 0x10a14ec2f3060d 0x9fc2064043805e) (w 0x2e601480b8853f 0xb0a150c2eb0605 0xacc16042a5805a 0xb0617783688577)))) (q (q (q (w 0xe2a161c2f10761 0xac0b642c58572 0xb460ee86ac82db 0x1b22173c26906c9) (w 0xbc40464303846a 0x2ce01480b2811b 0x1a183c243084d 0x10cc02a4007883e)) (q (w 0x1562178054863f 0x22a039c43900e5 0x1274166408b8876 0xcfe25882c4859b) (w 0xb121b2c4b70589 0x12d416243698966 0xdf626483d0858b 0x130a1c0c4cb07bd))) (q (q (w 0x1314039438b898a 0xebe257849480e7 0x1172045c4af0115 0x137402a43b18916) (w 0x17626f805c80ab 0xcfa1dbc4df0d45 0x1334247433f89be 0xf7e266843e87a3)) (q (w 0x12421b4c4cd06d1 0x12ac00344158956 0xb3625582cc800f 0x115220bc4810885) (w 0x17d400c441f8902 0x10be2b88018884f 0x62218c5510031 0x178400c44338b4a))))) (q (q (q (q (w 0x10e63018018886b 0x6221dc6070031 0x5416d40198bfe 0x3600682da802b) (w 0xa9200bc01705b5 0x109a152c2ed056a 0xbd406342db8a22 0x109e27c842e818f)) (q (w 0x17e2217c4f50861 0x140421944318a2a 0x10d628484348867 0x10ea21cc51d0871) (w 0x146400c443b8a42 0x10fe1f486ae8033 0x192220c2430d4d 0x110e0c1818505b6))) (q (q (w 0x34226c0150861 0x115630e81850312 0x7d222ec1d503e5 0xf9424c445f83aa) (w 0xfdc1f8834d06b2 0x194072821c88d7 0x8fc0e681cf04da 0x7640ed841888e3)) (q (w 0x11f6366854288f3 0x117c0f2846908e9 0x1be400a447583aa 0x1b4c06082008903) (w 0x9a411f8207054e 0x6f41cf86828917 0x46404880c8891f 0x15d42b7841a8123)))) (q (q (q (w 0x4661ed81f28193 0x18520e8c05703a1 0x124c152432f865e 0x5421c42ed85da) (w 0x5c2264491802e 0x5c00a842e889b 0x5c00a8504885f 0x18d4197853e8927)) (q (w 0x1c2318180892b 0x792231c399000f 0x342194497813e 0x5ea24ec017002a) (w 0x34248403f807e 0x124e00684928923 0xc7a24ec5a90939 0x10ba253c25904b6))) (q (q (w 0x34226442f801a 0x12ae34381e2889b 0x109a257c4bf0779 0x15dc0068017002a) (w 0xadc15c80f68963 0xbc417783fc856f 0xbbe0b681788573 0x12ce085810d0801)) (q (w 0x9360dd824d051d 0x12d617582f10781 0x125225bc32d0a65 0x92410244bb8976) (w 0x130e23c8498840b 0x131613282630da1 0x1132263c3d70b39 0xcd4306444d8c3a)))))))) (q (q (q (q (q (q (q (w 0x71c112828e866b 0xcd429b44c984a2 0x10ea25dc4950976 0x18ac00b800d002a) (w 0x5ec0a78178802f 0x1336095831e8997 0x140a19ac3310669 0x3340bb44d38d8a)) (q (w 0xd541d183ee819b 0x43e087821082ef 0xffa1adc41d06b5 0x4ac14a43ef8756) (w 0x8a42d0441d838a 0x56402e44d5844e 0x137e0b781fe89bb 0x6ee0dd8259051d))) (q (q (w 0x842046c1a10119 0x8b433a41a1820e 0xbec1c444e387d2 0x93c0d0829089cb) (w 0x13b625f83c08343 0x13be1d281c10d01 0xe5c0718417093d 0x224071c20f0422)) (q (w 0x19bc36c43978422 0x8040b886b8882f 0x13ce10381af03fe 0x62a27ac3cd07fd) (w 0x39c10d418b82aa 0x13e405d843a89f3 0x62e0d8818a89f7 0x13f612a81270521)))) (q (q (q (w 0xf0201fc1c1007d 0x13b4201450185fe 0x100e12c83ad037a 0x15602a842b0089) (w 0x792215c235051d 0xfc2276c1eb0126 0x123c341850587ca 0xe7c2824509837a)) (q (w 0x11e404b81e48a0b 0x1456368831f00ba 0x7ac0f1809d08f1 0x94c09686828a33) (w 0x1486147829509fa 0xfc417183490931 0xf9c1f9452387e6 0x14a61a586828a4b))) (q (q (w 0x123a257c4af07fd 0xfc2247c1cb0746 0x1921f2c3e50742 0x792296c145026a) (w 0xc9c15245318132 0x26420c42a58592 0xed413b84088133 0x14ee32986b08a73)) (q (w 0x55a1a6c34d0a49 0xa3a0abc1b3036a 0x149611981b5838e 0x17b2217c555085d) (w 0x35a2a1c23d0462 0x35a011c0d50046 0x5fc18f45478086 0xe94358417f8932))))) (q (q (q (q (w 0xc401982028a97 0xce01a80c68063 0xd6112824b08e9 0x78a063c189043d) (w 0x18a4248445b88b6 0x124e2e784928923 0x322016c02d05d9 0x90c27d40c989ee)) (q (w 0x13ee0e5850885db 0x4ba284c2430435 0x56420c4445888a 0xd441fb454d82be) (w 0x146611985188aa3 0xdbc1c3807d0d35 0x3a410d402f805e 0x1b8c33783f480fb))) (q (q (w 0x63c1f8455387d2 0x10a4332821303c6 0x133c26d84d10532 0x148a0c7c1d70476) (w 0x9ac10e45238832 0x286050847884d7 0x11a433286ab03c9 0x46612e81188aab)) (q (w 0xa222acc3c507e1 0x87c08d844102ae 0x90c024826d0506 0x6d20abc1850022) (w 0x14ec35b42838cc6 0x3e40ea86c28513 0x90c0ab80ba8a77 0x156e11985b482af)))) (q (q (q (w 0x90c0c281570335 0x66e372840082af 0x158e1f1867b0a49 0x7c22b8c00b0bcd) (w 0x78a0f8c1f90792 0xd4c21741f983aa 0xb3c0a681410c42 0x16ea1a9c2d505ae)) (q (w 0x9242064583853e 0x124c14f862c8b0b 0xb3c17c83e907c6 0x162e16a82d705ee) (w 0x1ac204cc0990931 0x7ec1c845918466 0x164e198861c83f7 0x4622cdc6fb03e5))) (q (q (w 0x4b421b411983ba 0x2c437d81f08b4b 0xbd417b82f90632 0x67402584428633) (w 0xbe42c24443832e 0x19f41f0458585ee 0x24e04986c08b6b 0x12620aac15502e5)) (q (w 0x2840f541738a9a 0xf5c34a80b48143 0xa24316829f0b76 0xbdc17c815d0476) (w 0x14d205ac6290c56 0xa2a2c9c6290b26 0xa2e17a82f707aa 0x740a881a3000d)))))) (q (q (q (q (q (w 0x84c108850503c6 0x75c114818f0cd6 0xfa431285f30a1e 0x10a426782990c56) (w 0x16a4268866509b6 0x52c040828b07c2 0xb54030820d01de 0x18b206dc0db0c52)) (q (w 0xbe41e983d70b06 0x92418c414b85ee 0xa7c2dd8091081a 0x133c23982f705f2) (w 0x36c249814b07c2 0x18a416b82d5059e 0xdc05580d88123 0x59c0b7817905b6))) (q (q (w 0x81c15381b703fe 0xec407385930282 0x18a40a583e109b6 0xb5416780db0926) (w 0x110c2c6418f85ae 0x17940e98591074a 0x1444031806100b6 0x18941f084d10cca)) (q (w 0x16e314814b0c56 0x18b402d8269031d 0x39c17b82f9053e 0xb5416780db0926) (w 0x1872031c5a905ae 0x12c05581050016 0x504146862b0c52 0x63c05d82da831f)))) (q (q (q (w 0x36c24980e70b26 0x16a416b82d5059e 0x18941d280b4831f 0x63c2c640b58c56) (w 0x36c24985a9016a 0x63e16b82d5059e 0x484048809501a9 0x8cc14a862d0cc2)) (q (w 0x179402d8209038e 0x197c0738593031e 0x18941f084db0852 0x16ec314814b0c56) (w 0x36c24985a900c6 0x16e16b82d5059e 0x16c12486fb08b9 0x133c23980630b76))) (q (q (w 0xbd417c85a907c2 0xb3c06d84930296 0x16e31482d705aa 0x18ac37883570c39) (w 0x11ac1d1849880c7 0x16ec0ea81e30a9a 0xd34031862d053e 0x134421486650a0a)) (q (w 0xbe41f0823d09b6 0x17cc28782e905ee 0x124c0a586250c56 0xb5c217862901b6) (w 0xb540768081059e 0x16e02d85a900c2 0x10bc031840d0c59 0x85417b82f901ce))))) (q (q (q (q (w 0x52c1f084d10cca 0xb5416780db0926 0x18a402d822305ae 0x16a405a858c80c7) (w 0xb3c06d84930486 0x16e02d82d705aa 0x18402d806301d9 0xd641fb405b85aa)) (q (w 0x16c10d40618746 0xa2c0fd840c80c7 0xbdc17c83d30c5a 0x10441c2409185ea) (w 0x9240908347081a 0x1884147829507e6 0x71c119861d0656 0xbcc17b82f90bca))) (q (q (w 0x136c32f85a90b16 0x2441f084d10cca 0x2d631586290c4a 0x3fc2e780950cd5) (w 0x10bc0a3824505ce 0x187419583570c42 0xfcc1d283470b1a 0xb5416b82cf0caa)) (q (w 0x10a42d4858b00b6 0xf84268866509b6 0x18ac31486250122 0x1afc2494091816a) (w 0x2d404882230452 0xb5416b82cf0b52 0x262048c05b0c56 0x17cc28782e9069a)))) (q (q (q (w 0x25c29140998c56 0xd4c0a385350c42 0xd1c04c842f01fe 0x1b6404a815902be) (w 0x10a4332866b03c6 0x136c26883a3073e 0xb5c16783e10caa 0x17cc28782e905aa)) (q (w 0x16c31286290c56 0x9242cd405b83ae 0x11cc17a82f900c6 0x18a41eb83e1099e) (w 0x18e04885bb03aa 0x173c1f4822900b5 0x16ec1eb862b00c6 0x1b6202dc6290122))) (q (q (w 0x10bc2e7809906b2 0x5642c68245047e 0x19840f1867302be 0x75402d82230a0a) (w 0x10a416a82d7059e 0xf84268866509b6 0x189404885bb07ae 0x16e2d4862b0c52)) (q (w 0x149435a85850c59 0x17940e385a90466 0xf8426d865f00b6 0x18ac04885bb07ae) (w 0xfda02dc6250c52 0x53c20d40638746 0x16e02d85768123 0x26609681cb0529))))))) (q (q (q (q (q (q (w 0xa3a05ac22f0c99 0x12ac14a40db8496 0x5ea0a5c3c9025b 0x78a0c7c3c908b6) (w 0x8cc2a741a3880a 0x161a0e9c5430ac2 0x7ee2cc85ed0476 0x3f4082834101dd)) (q (w 0x8362ad85c481df 0x9b2032c05b00c9 0x16c220421380b6 0x45e02d8116842b) (w 0xc1a09dc05b0275 0x16c34d426d80b6 0xa1602d82848517 0x122a0d7c05b035d))) (q (q (w 0x16c238429f80b6 0xb5602d86d2859f 0x5216bc05b0901 0x16c006401580b6) (w 0xb6e02d84f2801b 0x55a173c05b0a59 0x16c017415780b6 0xcd41978634805f)) (q (w 0xba611285da80b7 0xbce31b82290ba1 0xbd631e82290ba5 0x1722174c2e90bd9) (w 0xba617484d50466 0x10d217bc40f080d 0xca431a42f98152 0x14941fd8500860f)))) (q (q (q (w 0xc660e384850982 0x1bc41a0c34f0c69 0x8cc30a83190cca 0x1924325863f0c8a) (w 0x6d218cc5eb0afa 0x10942438175040a 0xf240f1846d0cb2 0xf6431d80c5038e)) (q (w 0x816119805b0a7e 0xfec1a384e50781 0x121c27385250de2 0x8cc23686590716) (w 0xa64251434f838e 0x100c241839f0302 0xbec12884c90d02 0xf1413683890bb2))) (q (q (w 0xd3c0f28095038e 0x60611983c90286 0x197c1d881bb05dd 0x6041a386f109d6) (w 0x17401b846108a2 0x25404d80d30a9a 0x157c0a1834f03ca 0xc6c31a8367027a)) (q (w 0x5740af81590b2e 0x191420881c7040a 0x18040f683c50792 0x18ec062851d0a36) (w 0x192c02d853f07b2 0x15f418c86490466 0xe4c04640378bd6 0x192c1ed85c2811b))))) (q (q (q (q (w 0x71c2804037806e 0x5c4060806481a7 0xc414281ff0402 0x7404d84dc8063) (w 0x5c61e481e503c6 0x42c1a58421025d 0x5dc28283f3007a 0x139c0bc8525052a)) (q (w 0x11b432c8425090e 0xf2409e823300b6 0x4ba0c0c1c7078a 0x61c3418449069a) (w 0x14140d3810b0746 0x139c0ba852507e2 0x196401e8425090e 0x78c0c7814b08da))) (q (q (w 0x71c02d83c50792 0x5dc24c414b8466 0x18d20c3c3c50a0a 0x63e31d86150642) (w 0x80631f836f0635 0x13ac21481710c69 0x18041e2834107e6 0xc540f683810a36)) (q (w 0x1924100823307f2 0x3142be85eb006e 0x5c602d853f031e 0x38406e841902fd) (w 0xf24108820f01be 0x4fc03240dd878a 0x94c0de828e81c3 0x121c0f7852482ff)))) (q (q (q (w 0x61a0c0c6590302 0x121433283f30696 0xe3420682490a4a 0x6040f2809b0a9a) (w 0xdbc0a583170c6a 0xf24322841306ee 0x18043138037078a 0x15f41ee863b0a36)) (q (w 0x17ac32482330c2a 0x19220a5c1710b86 0x15f20c0c5eb0466 0xe4c161418782ba) (w 0xbfc0e380d30d02 0x10dc25e86150afa 0xe2c04c817f09fa 0xfcc27584e90cbe))) (q (q (w 0xdc1fc83c50682 0x189c32481710b86 0x19142f581810a36 0x157c09e86348133) (w 0x5f4182849106ba 0x30c09d8065070e 0x101c18d83b3076a 0x26431f836f0c92)) (q (w 0x147401b83c50792 0xf7431d805b0a7e 0xde0a581710b86 0x19204cc0c50d31) (w 0x1852069c1490272 0x4ee31f8139860e 0x57c06ec2bd01b9 0x128c371831302a2)))))) (q (q (q (q (q (w 0x139c14c84290846 0x138c1ab84e109d6 0x10e405486350abe 0x80c30a857d02de) (w 0x6bc04a822900ce 0x35401186490492 0x176409d814d06f6 0x18ec10380c50132)) (q (w 0x192c1ed83d90b86 0x189c01b83c70792 0x14fc28e851b0c02 0x8ec27740d580b6) (w 0xca430a414b878a 0x5f626f843882e3 0x4ea018c0410061 0x35606a8037081e))) (q (q (w 0x314101838f0639 0x170c10383d90c76 0xdc02d853f07b6 0x606194863e8277) (w 0xdbc0c0418f8d3a 0xb541ba840a8303 0x7be28e823b0b2e 0xf7431d818f0c29)) (q (w 0x16c29f82070b86 0x4ec3258635006e 0x7bc156418f81aa 0xc6c31d41ef8446) (w 0xdc10385c307ba 0x18d40c0805b0a7e 0x170c1ee863b0c2a 0x4ec3258037040e)))) (q (q (q (w 0x3ba0c0c05b0a7e 0x52c2af85970092 0xf141e482ff027a 0xafc06e414b8afa) (w 0x19b40f8831302d2 0x119c23784730532 0x189c1e380a30cd6 0x170c2be851b0c02)) (q (w 0xdc02d853f040e 0x1e407740dd8452 0x3741b783870abe 0x52c31f8199068e) (w 0x60405880bf019e 0x192406a86150c8a 0x81c2e183dd0c76 0x92431a805b0a7e))) (q (q (w 0x9bc2ec829704f2 0x192c0c7828b00ce 0x1e628e80370276 0x157c32c8357042d) (w 0x25405581e90c6a 0x191406c815d074a 0xb5401885970afa 0xdec05e80c102fa)) (q (w 0x14fc28e83c50792 0x88c157864900b6 0xf742e182750556 0xdc09d864b0c76) (w 0x10a018c07901aa 0xabc06b802300f6 0xd040cc863e8087 0x196427383f5068e))))) (q (q (q (q (w 0x165c2be83a50ce6 0xf2402180c305aa 0x16c29f851d078a 0x19240f78079055e) (w 0x4ec3258031006e 0xdaa021c64501aa 0xc1407d8363071a 0xbc1c380d905ee)) (q (w 0x5c431f836f0332 0x16c29f82b10c6a 0xa2c018807901aa 0x4ec32580430a3a) (w 0x25421f402f806e 0x15f406c815d074a 0xbc16a807b0b2e 0x9e403c805b0a7e))) (q (q (w 0x9bc2ec851d0516 0xdc09d864b0086 0x34a017c6450c92 0x4ec325802f0a72) (w 0x16c29f851d006e 0x126c31c402f81aa 0xde01783d30063 0xba021c05b0a6d)) (q (w 0x10e021805b096e 0xbc02dc3330c19 0x184401740798c62 0xccc2f1407980f2) (w 0xf54196860e8163 0xbc1ea862f005e 0x2fc1b786bc817f 0xcb42de4037806e)))) (q (q (q (w 0x10c03c80370b72 0x179a017c02f07ae 0xe5a01bc5e3065a 0x2ac2184043821e) (w 0x2ac21d40798152 0x8cc2bf40bf8152 0x12c21840cf8ace 0x153405081e281a7)) (q (w 0x48c094831e8143 0x35e0e284a681ab 0xa5206ec0ab0865 0x6fc14740ef837e) (w 0x1bb403240fb845e 0x1112087c00f01ce 0x96c0bd813b80da 0x3ec0ae80ef0376))) (q (q (w 0x11120a5c22f037e 0x5c61478291038a 0x3820c0c1890739 0x8bc07740e18266) (w 0xa4406b829481df 0x14c206ac1bb01aa 0x354050c0a103b6 0xcac2d540d58462)) (q (w 0x16e195805a81af 0x35632f842901a9 0x18c2058c0b10bd5 0x1112099c63f0c22) (w 0x6fc215407180e2 0x66605582f8831f 0x71605580a9084d 0x16920f4c6690de1))))))))) (q (q (q (q (q (q (q (q (w 0x8dc0f44127824e 0x4e602d813883d3 0x520f7c4f503e5 0x3b200ac0e7018e) (w 0xccc30b411b8236 0x86408d821e83e3 0x18141f182b68237 0x19fc0cd845e8403)) (q (w 0x4e4099419b88e6 0x1bc0cf80908407 0x20c147829108ba 0x78a037c01d08be) (w 0x1414294409188f2 0x4ac27386f102ee 0x27c36086910cb2 0x130a0cfc23307c6))) (q (q (w 0x11a42aa81e50696 0xd2c27386f0840b 0x107428a86830cb2 0xe8c1cf8205090a) (w 0x145204fc233013e 0x13ac32f8429083a 0x5640af809f0b22 0x6c02a409f833e)) (q (w 0x67e1a583f28037 0x152a10bc2370ce9 0xc8431d426d846a 0x37605480dc850b) (w 0xf8c06a84eb042d 0xa44086817081ab 0x12fc25a41718376 0x96c04f41bb8572)))) (q (q (q (w 0x81204fc1c704b2 0xa54348848502be 0x24c24b42058466 0xa2e03e80168127) (w 0x19940f185050985 0x39c219429788d2 0x55c08280ff0096 0x6f401080c8856f)) (q (w 0x108c14781eb0626 0x4a409184850852 0x7640ed84eb09ce 0x85c0f48555079e) (w 0xf8c0518357027a 0x72c22240218466 0xa3c14883ad021a 0x19fc32f83ff0dc2))) (q (q (w 0x3261f184e109d6 0x414073804b0031 0x132c177410d81fe 0x49609284cc83b3) (w 0x12720f4c5b509e1 0x9c09d42b986be 0xedc00181648277 0x132c0b68451089e)) (q (w 0xd2c09d817902f6 0x71c14a86f10a0a 0xf8c0bb826d042e 0xe12d825904ae) (w 0x37403e82b9056d 0x15240ab86f90286 0x88c295859f0b02 0xddc12482510006))))) (q (q (q (q (w 0xe13683e3042e 0xd741af81810939 0x15240ab80dd056e 0x484295859f0b02) (w 0xa4c1d48223044e 0x9b400183ff051e 0x197c1d88665042e 0x136c26881bb0cfe)) (q (w 0x71c2d783e1099e 0x15f2001c3e30406 0xcba001c003087a 0xe00180dd8662) (w 0x19fc32f81710801 0x5961f084cf09b6 0x16b2086c1570219 0xcb430b40038006))) (q (q (w 0xc0b8c64902db 0x12642a682968007 0x8141a580a50136 0x199428286f102ee) (w 0x8cc1f18295090a 0x147410a4181838e 0x165c0ae868a840b 0x11140358067040a)) (q (w 0x170c06a855f0302 0x180428d86270bb2 0x8cc1f1820306ee 0x96c12c825704a2) (w 0xa942f74205838e 0x114c1db84150566 0xac03881d908a2 0x1bc409d834b02f2)))) (q (q (q (w 0x19941d78295042e 0xe7c1d1865f0762 0x136c26884d90376 0xddc10283e10512) (w 0x95c11983e30406 0x6ee0e3825b04b2 0x180428d8627013d 0x27e0dd83310466)) (q (w 0x12c402881c50209 0x90c0ab86fd00fa 0x1bc40908545068e 0x19942b28295042e) (w 0x136c26883a50cbe 0x15f41f183e10caa 0x9442b582490466 0x1bc203ec09f0a4e))) (q (q (w 0x134424786650696 0x1f41f183e10caa 0x15bc27b825b0466 0xcc404f857d0aea) (w 0xdf203ec09f0afa 0x76418482c503aa 0x12cc09d82c10996 0x60420f84a90126)) (q (w 0x127c1db82cd0932 0xf841a586010a36 0x1b8410b86f102ee 0x11a433284590cfa) (w 0xbc41d583ad0cfe 0x120c24284870cbe 0xddc0da8563038e 0x24e11983e30406)))))) (q (q (q (q (q (w 0xa4427d81e90965 0x5dc1a58489051e 0x27e11983e30de2 0x8404f83310191) (w 0x13dc2b785750afa 0x80c1bb807d0126 0x2a400c40218466 0x90c0ab810d0156)) (q (w 0x52c3788595068e 0x134432f83b10cca 0x145c11983e109b6 0x50c29e855d0c46) (w 0x157410183770a7a 0x15ec322851701aa 0xc01086230bfa 0x191412885d70662))) (q (q (w 0x59200cc0030042 0x8cc1f1820306ee 0x15ec28b80d50c8a 0xc01085fd0c46) (w 0x8432283310032 0xa52001c1710006 0x860e580198252 0xef41e082e10541)) (q (w 0x13dc0e3817880fb 0x792049c0270056 0x55204fc09b03b6 0xbc1f040c98362) (w 0x436017845c81ab 0x2620a5c02f08bd 0x90c00a4099840e 0x5561148552802b)))) (q (q (q (w 0x11d201ac02f0069 0x90c0874165805e 0x6e034801a821f 0x66a034c2eb00e1) (w 0x9c00d4071805e 0x9e0f0806e8037 0x7ba037c32d0b4d 0x19fc23983ad02d6)) (q (w 0x28c118866082e3 0x60603483c282ef 0xc1e9802f0b5d 0x66e01983908007) (w 0x38a0d8c41f0979 0xc31a40e385c6 0x153404b84ec8377 0x127a04bc2330a32))) (q (q (w 0x16ba0e2c3a70742 0xd240e241db8466 0xb8c19c808c83c3 0x1b7a046c6b10de2) (w 0x1a7c05d868500f2 0x56c23f40bb8d4a 0x7aa0adc41908f2 0x56e0ad80a502c2)) (q (w 0x18a0b0c3e7033d 0xe9c1fb406386aa 0x62e1cd818a833f 0x19720cfc355033d) (w 0xd7c32041e582c2 0x19a41f841e98ac2 0x40c03b80fe83d7 0x40e0a7816280ef))))) (q (q (q (q (w 0x19aa0b1c2df06b5 0x10aa0f7c6d90cde 0xffa0dcc2530372 0x69612f820f034a) (w 0x90c173818304d5 0xa4409184fa8407 0x1112102c34d051e 0x10020dec1cb037a)) (q (w 0x44e13082110226 0x14da0e5c10b0275 0xee4046420f8006 0x1b841ff828f0d62) (w 0x134433f865f0cca 0x6ec1e984cf09b6 0x5740ba408d87c6 0x1a0c27d8018842f))) (q (q (w 0x66282834d00c2 0x18400c82550409 0x53c231425182fe 0x46425183ff0106) (w 0x69400e825d05a2 0x54404280068107 0x128c10883ff0732 0x2e2003c1a5003a)) (q (w 0x760fb81f3022a 0x75c01782250d8d 0x2e60118546810b 0x126208ac3430239) (w 0x4661f2819f02c2 0x3fc02580e70869 0x6641218157020a 0x195208ec1fb02ae)))) (q (q (q (w 0x53e1d2847f079a 0x79208ec11d05d1 0x5740a74151813e 0x3da0a7c02f0476) (w 0x69c09d4199872a 0xa3c0ba817b0216 0xfc20cfc3b10cbe 0x58a0f0c3f303c2)) (q (w 0xfdc1e183e706f2 0x19941d285050caa 0xf8426b838b09a2 0x544187819882c7) (w 0xfcc17184cf005e 0x19ac0eb84d10cca 0x4020a8c4db0852 0xfc20ccc2430406))) (q (q (w 0x38a0f2c2110cee 0xfcc044833b01e6 0x8440d082910caa 0xa6432f866503ea) (w 0x133c26d84d108e6 0x89c12581dd07ae 0xf5c32a40e387d2 0x5c6131817081e7)) (q (w 0x136c32f823704a1 0x78a0eec4d10cca 0xb120fbc1d70452 0x141407b82cd02a6) (w 0xfa40fb83510692 0xbc0eb86d90452 0x78c1f6800682a7 0x34434481fc800f))))))) (q (q (q (q (q (q (w 0xa9c0db82d50182 0xfb404140d1840e 0x6c60d882c283c7 0x7dc1f8815902a1) (w 0x199426d842907d2 0x19440a7415189a2 0xbc36341fb81aa 0x23e047811483fb)) (q (w 0x3c218832d0a19 0x7f2004c0110012 0x424148400f83aa 0x80e18083c08023) (w 0x194004c0090a39 0x84e004821280cb 0x45a10ac0090429 0x240d741178012))) (q (q (w 0x1660048058835f 0xb3a113c009053d 0x2416a42518012 0x97e00482da84a7) (w 0x662070c00901c1 0x2406841998012 0x6140ab811a8013 0x4401340138026)) (q (w 0x9e0e082168023 0x195a068c2130435 0x30405c411b8452 0x64c07281988183) (w 0x97a0ccc25104a6 0x8ac07942178292 0x41c0de40f387d2 0xfa433381e503d6)))) (q (q (q (w 0x197c00881f4820f 0x7f426784db08e6 0x75401783e10a76 0x1dc08b80fe8023) (w 0xa6433f808280ef 0x7bc0d184e108e6 0x8a41f4802f0db2 0x2940fe408383ae)) (q (w 0x75c01783e102a2 0x29404841178452 0x5ca048c4ed0a9a 0x7e40b080630a0a) (w 0x8cc2348665013e 0x5ce074850882a3 0xefa0d1c23b0949 0x4ca0f2c46d0716))) (q (q (w 0x103c0994147828e 0x50e0a1813283d7 0x4ca115c35f0265 0xdb4099425186de) (w 0x98e1b9813284c3 0x4ca135c3710265 0xd74099414d829a 0x4de09b813284db)) (q (w 0x4ca144c37f0265 0xe1409942978706 0x4ce1c38132853f 0x44a0b8c3db02e1) (w 0xfb40d2411387da 0x81611b8204834b 0x186a0f1c3db03c5 0x1fc1444237865a))))) (q (q (q (q (w 0x8dc313407f852e 0x9cc12942378c12 0x112a139c2ab0562 0x17c0e842898006) (w 0x74603785aa80bf 0x5f2150c1bb0bd5 0x99a0bec37b017a 0x8dc0594267846e)) (q (w 0xac611b848e8167 0x126215bc237063d 0x8dc21b42b9846e 0xafe11b83b6857b) (w 0x1312162c2370d05 0x8dc25342cd846e 0x10e11b8042859f 0x15216ac2370a41))) (q (q (w 0x8dc28a4055846e 0xb7e11b84fa85b7 0x49a170c2370889 0x8dc00d4127846e) (w 0x4ee11b813a8037 0x712092c2370249 0x8dc10241c5846e 0x6611b8018840b)) (q (w 0x4620e5c2370395 0x8dc0de4119846e 0x58e11b8162837b 0x54a071c23701c5) (w 0x8dc0cf4153846e 0x77611b81dc833f 0x41a0f0c23703c1 0x8dc0084107846e)))) (q (q (q (w 0x45e11b81168023 0x3e20a8c23702a1 0x2142d540e381c6 0xb8e0e38294846f) (w 0xef40b181ab0031 0x135c332838b0ab2 0xa5408583a509a2 0x123415c4163846a)) (q (w 0x32c35b847c85cf 0x15e02b80c085d7 0x34a03bc0e900ed 0x55c07f810501ce) (w 0x71c2bc407980f2 0xa5c17281328183 0x7160e2855081a7 0xb82177c24b0021))) (q (q (w 0x284043863702a6 0x144c2fb82b70a9a 0xd9407b41538b56 0xfa42828087083e) (w 0x1b431b80a703b2 0x144c2fb81530042 0xec426782370d1e 0x36c12684d10cca)) (q (w 0x197c147824f03ae 0x5640af81c7044a 0xf8426d84290d66 0x16ac2bc802f0c66) (w 0x21c09582da810f 0x1acc127815f02b2 0x197c214824d051e 0x71c34783e109b6)))))) (q (q (q (q (q (w 0x17dc11286330af2 0x17442d5802f0a26 0x72401c817a810f 0x29e04f815a8073) (w 0x19206dc02f0db5 0x79a075c0d101d6 0x1e204ec15f013a 0x6642eb407982ae)) (q (w 0xbba095c55d0b2a 0x14bc3194153844a 0x1994053811882b7 0x136c2688429014f) (w 0x89624482908233 0xae211bc5890b2d 0x8f41a680a10a0a 0x994160424f80c2))) (q (q (w 0x7da16dc3fd07fe 0x8dc2c741e383c6 0x1c426786b6846f 0xbc618083c285df) (w 0xaee15982e70575 0x8da10cc2810431 0x374295423f847e 0x3e607c85ae8503)) (q (w 0x602173c18f0acd 0x77414a818186c2 0xe2c11a83a50386 0x136c32f81b909ae) (w 0x197c17382550b5a 0x3e427f85a709b6 0x6e606585a30b42 0x63c0df81630b59)))) (q (q (q (w 0x6e429580dd0ace 0x16842d785a309fe 0x3e607c84db0cbe 0x5a0b1c3a50779) (w 0x71416a418f83d2 0x8d41f281e107ce 0x6fe20b81f68373 0x68e1d281a308fd)) (q (w 0x2320c7c26d031d 0x6bc154408d84b2 0x7860d38266838b 0xfba0f4c665049d) (w 0x65411b41f787d6 0x6a40d5810c832b 0x60e0c18236821b 0x4cc14b82e50539))) (q (q (w 0x46611d81188267 0x8da0d4c243046d 0x73c11b4235848a 0x90e0c68246839f) (w 0x8da0cec19d046d 0x13c11b4197832e 0x1460288236809f 0x8da0c2c185046d)) (q (w 0x62411b404b8096 0x7360e682368313 0x8da0c9c193046d 0x1b3c11b40498092) (w 0x91e37c8236848b 0x8da02cc059046d 0x94c11b4227844e 0x94e16b8236849f))))) (q (q (q (q (w 0x8da12cc455046d 0x55c11b429d85da 0x5600a823682af 0x62a087c10f046d) (w 0x2ec11b418b831a 0x31e06382368177 0x8da057c0af046d 0x2411b42a98a12)) (q (w 0xb5637e82368013 0x8da139c273046d 0x4c11b417382e6 0x6660cc82368027) (w 0x8da02fc18d00bd 0x1e411b418d842a 0x6cc0d6819480f3 0x150406e8636835b))) (q (q (w 0x49e09381b88367 0x157a0dcc217044d 0x53411342158d76 0x141404882b8842f) (w 0x24604f816100c6 0x155a05cc2a30171 0xaf42564215842a 0x8b6116868c844f)) (q (w 0x7a20a3c1470429 0x136a0f4c23d08d2 0x67e1f0868f033e 0x68a11bc6650121) (w 0x36a151c1d707d2 0x5640b48693019a 0x8d611a8214819b 0x18400c82550409)))) (q (q (q (w 0x18624384e702fe 0x242018c0310c95 0x852048c46709c2 0xbc26341438286) (w 0x167407c85b0840b 0x136026802481f3 0x18da104c20901b1 0x7ec31942b982da)) (q (w 0x3c40c742d78af2 0x16842b885ec831f 0x2c0cc805885cb 0x11a40534199851a) (w 0x18d404385e6814f 0x85c0a7861285cf 0x15cc04c860f064a 0x18320a7c3350a66))) (q (q (w 0x173436c866b0622 0x199426d8429029e 0x17320a7c6b709a2 0x8540a68199022e) (w 0x17bc285813d0656 0x19aa0ccc3350a66 0x78e0ea822903c6 0x7541f181990c19)) (q (w 0xa1a0ccc14f0b72 0x10a40cc82178476 0x53c2dc86b709b6 0x8520a7c5a70ae6) (w 0x8f42aa4199831e 0xe7211ec0a306ae 0x5740d140c98192 0x41410a41a387c6)))))))) (q (q (q (q (q (q (q (w 0x6f41a482b0850f 0xa4414783f30236 0x46e1f4848309c2 0xe720dec2510061) (w 0x6a403c42518312 0x96c0908019042a 0xd1c060828f0d1e 0xe9432f866507e6)) (q (w 0x195426d84d1011a 0x16ac043823307c2 0x6ec1e985f70a26 0x83c0ad863707c6) (w 0x8cc2d540198376 0x494167822480f3 0x197c214841d012e 0xfe417584db011a))) (q (q (w 0x16ac2bc81bb07a6 0x17dc31b80790032 0x9fc12340198a26 0x2360c18218810f) (w 0x18dc31a81fb02b5 0x67204bc5790b56 0x13c032804d00f6 0x13e422680e50862)) (q (w 0x5cc15482d5011a 0x25410a81570352 0x3c0ee85d10492 0x17dc28981530022) (w 0x25c03c80190062 0x18dc2d5802f07c2 0x1ec122400f8c6a 0x13e42268431009a)))) (q (q (q (w 0x6a40b982d5031a 0x15e2026c27f02ae 0x254026821503d2 0x14da026c5f70a26) (w 0x85419a81a90176 0x15541a3857903d2 0x25c2fb8513009a 0x16ac01783e109a2)) (q (w 0x16f413f863700f2 0x640188635001e 0x18d40ad828d05ce 0x660d48214801f) (w 0x7ca026c32b001d 0x384087404f8496 0x6a427c827b04fa 0xac06d850280f3))) (q (q (w 0x1c33540298052 0xa640eb8229005e 0x8cc0d940078cfe 0xb540d680648057) (w 0x88c06380e50096 0xb4c16c80150876 0xa3417481570466 0x1ee1188215045e)) (q (w 0x1040f6828d0411 0xac03d813f017e 0xb4c16c80150876 0x85417481570466) (w 0x56146822f0462 0x21c01880030c6d 0x8bc11180150b8a 0xe14682e90466))))) (q (q (q (q (w 0x63400ac0410049 0x2fc03c843b0096 0x1922012c21502ae 0xc10a818f009a) (w 0x1922020c2330462 0xa4c243867d07c2 0x5c02881050242 0x88c017804100ee)) (q (w 0xac1178157017e 0xa341748231042a 0x8cc32381c70006 0x540324017819e) (w 0x394028808d053a 0x95c34b828b0062 0x5c0ab80bf0492 0xac00180250b8a))) (q (q (w 0x8bc111828d05d2 0xe11882150466 0x3a00ac2610061 0x11a411b401781ba) (w 0xf2c1598060804b 0x28c00181770cb2 0xc0c081402b86ae 0xe8c0214041809e)) (q (w 0x1a8436b81f50676 0xbc12583e9037e 0x119c14c847303aa 0xc0fc865909ce) (w 0x1ac09382e0809f 0x2d40c8812d04aa 0x11940ea80170386 0x121c0bf84e708da)))) (q (q (q (w 0x14600181f90cb2 0x1040fa80890d41 0xc01784730532 0x1061f4824b03aa) (w 0x42423d847703e9 0x120c08d82910342 0xbc12583e90082 0x1060ea80170006)) (q (w 0x6d2007c00f0bcd 0x4740e940618006 0x1de11d80a680d7 0xc203cc3db05b5) (w 0x9d4018407b84fe 0x2261378030810f 0xc2046c3b50061 0x9e4018409784ee))) (q (q (w 0x2d61d98030814f 0xc205dc1eb0061 0x102401840bf84c6 0x31e20580308183) (w 0x47a018c4070061 0x39c10a40db87f2 0x39e07a821481c3 0x852072c0e50429)) (q (w 0x2a410a40e981d2 0x3d612082148153 0x852081c1410429 0x2ac10a4105828a) (w 0x12e02582148157 0x852024c0490429 0x9b410a4109826a 0x46e1158214821f)))))) (q (q (q (q (q (w 0x85208ec1370429 0x40410a40ff81fe 0x3f607e82148203 0x90a076c0f101d9) (w 0x47403240f181e2 0x1a03fc29700fe 0x6f4019411d8852 0xce05a80310722)) (q (w 0x61400980e9043d 0x1ec060411f8032 0x1344012800e824b 0x177c28385ed07c2) (w 0x1342093c5eb005e 0x4b601783e1004a 0x4d608081930439 0x402093c1270bd1))) (q (q (w 0x21c06341378092 0x29c04b8064827f 0x29e093856c812f 0x49e02580ab050d) (w 0x50604380bb055d 0x97c0a481cf03e2 0x62c0ff4145840e 0x54e08280648293)) (q (w 0x424082824f0389 0x43c37f415784e6 0x9a403a80fd050e 0x4fa03ac14d035e) (w 0x224060413f802a 0xab405f824e82e7 0x5442424177818e 0x10a0c5c003036a)))) (q (q (q (w 0x7bc233834b0532 0xe8c05286dd006a 0x62c02781070082 0x5c11483e903ae) (w 0x39409a40358496 0xc14180d48083 0x41e03d8246809f 0x4d606a81e909a1)) (q (w 0x62e08f80e10865 0x8820c6c1c7033d 0x496092807b0292 0x55a008c0030021) (w 0x2f40764149840e 0x17c34c8125027e 0x21c15782ab01e2 0x17e05d814d040e))) (q (q (w 0x4dc054811500fd 0xab203fc049050e 0xa1a05ec147046a 0x23e0248137011e) (w 0x86a060c08d0181 0x2d412840ed81d2 0x1ee03d80ec81e3 0x10e2076c04b0871)) (q (w 0x54a055c0ab0152 0x58c0db82ad0212 0x2240b980c10752 0x8d40a440c181ea) (w 0x3ac07680fc822b 0x73c12781cd01ca 0x39c10e40eb846a 0x3fc025818a81cf))))) (q (q (q (q (w 0x2642ec40ed850e 0x72417840998c76 0x49618082a481fb 0x38407480130871) (w 0x12e14380ff0096 0x10611a8041049d 0x38608f80ab0095 0x10640b481df0039)) (q (w 0x39c0ca401d87be 0x93c10980650306 0x19611a8109020a 0x66a02bc057049d) (w 0x47426d40db81b6 0x3a408040e7899e 0x57401f40f581ea 0x2b623480ac807f))) (q (q (w 0x5e29f80170bd5 0x2ec044823f02ed 0x5f2080c14d01ff 0x78c2e84105840e) (w 0xb5a084c0290b7a 0x134058411d8656 0x4ac03280588163 0x196146800b0bae)) (q (w 0xffc033810d0165 0x2ce12482130296 0xb7c16282c30405 0x4415f82550972) (w 0x96410e40118a0a 0x104072810f0236 0x102072c2a7049e 0x392020c1cf0426)))) (q (q (q (w 0x14dc04e80cd0166 0x8d40a382050416 0x2762bc85bd0bee 0x47c1a381270861) (w 0x89a059c3a30dce 0x7dc07e807904ca 0xf8c165839f0756 0xff419e82c080f3)) (q (w 0xb2425680f70776 0xb3401682bd067e 0xe400f807104ca 0xec0af817b03ce) (w 0x5c433f81d50002 0x1cc1d180468003 0xf418081c901fa 0x10b422382b70262))) (q (q (w 0xf4092401f8716 0xc3405982bb058a 0xda420c80f70102 0x133c1f185130bee) (w 0xf4435b84d9075e 0xb4002801c805b 0x41778265003e 0x144c2fb862f00f2)) (q (w 0x19fc23983e303aa 0xebc26d83b10852 0x5c426b838b09b2 0xc9c06586b7099e) (w 0xec40848633013a 0x11cc14c867f0852 0xf8c35b84cf09b6 0x16f431b85790c1a))))))) (q (q (q (q (q (q (w 0x51c14682050bee 0x611a81d10272 0x9ac06180b90265 0x5a40ac8174800b) (w 0x1419182f4803b 0x1042b584bb025a 0x10a426981e300ca 0x11cc14c867f0402)) (q (w 0x93c35b84cf09b6 0xa340058059039e 0x40b681d5028e 0x1609c820503a2) (w 0x45c02c80410b65 0x16dc2e285690016 0xa3400080050a06 0x60e88139028e))) (q (q (w 0x18dc2bc80ad042d 0xcb40a740058b7a 0x744000800502da 0x16144800e8003) (w 0x32401940018002 0x46c24e801f816a 0x25c05e402d821e 0x2ec05f808f049e)) (q (w 0xe614b8235028e 0x51c05d80ff005a 0xe2c060402d8272 0xf8407984d70b3e) (w 0x2ec016815b074a 0xb62ce82050272 0x3b409380a90865 0x1272023c11f0032)))) (q (q (q (w 0x11c087811b01e2 0xa040a180e30b3e 0x16c401685a101f2 0x4e42d5859d0b46) (w 0x2ec01c402d8002 0x2c2264047828e 0xe4087811b0332 0x2ec14680ff003e)) (q (w 0x14ba005c139028e 0xae416b843d03f6 0xb4000800b0073 0x29c172806a8017) (w 0x16dc106812c80cb 0x18c0b0801080d7 0x15a42b980cf02fe 0x46007856d0ade))) (q (q (w 0x17bc0e580690591 0x5fc12a82b50566 0xc027815105c6 0x1ac007803701ba) (w 0xebc1c580290022 0x135c239865f0cca 0x133c26d84d109b2 0x56c007820507c2)) (q (w 0xb4005800f02da 0x18ca000c1390002 0x17dc2898579026a 0x8f426880d48017) (w 0x415c800b0023 0x1bc007400183a2 0xb600086448053 0x3d4074804901a1))))) (q (q (q (q (w 0x4f411f8147021e 0x18d409c802d0346 0x15f40ea83e30542 0xde00085af0b86) (w 0xb4432c80430535 0xa64003804386aa 0x24409e808308e6 0x8a412e802d0346)) (q (w 0x146c19b80370bb2 0x7541f186350c02 0x42d785c30afa 0x1260008494806f) (w 0x1040558185032d 0x65a020c23f0096 0x62400980ab01d6 0x124020811b0922))) (q (q (w 0x68c09e823f028e 0xa8431a8139005a 0x170c2be81d507c6 0x4e01b80010b5e) (w 0xa64003834b0085 0x24409e808308e6 0x8a412e802d0346 0x7542be80130bb2)) (q (w 0x170c300851b0b5e 0x432483e30c6a 0x2ec11a807e800f 0x79410b4013829a) (w 0x15f400983a50382 0x234044809705f6 0xc4063829f0752 0x19142e18015021e)))) (q (q (q (w 0x5342d780070176 0x4e00081390092 0x4e40038101008d 0x22c0888164805b) (w 0x1064185809b016e 0xb7400d8045085a 0xec01e80330922 0x5ec0c8816702d6)) (q (w 0x10942328027003a 0x70410b846f08da 0xb41d2823b02ba 0x1914300851b0afa) (w 0x1c09c80bb0c6a 0x1242e185af03aa 0x6e00980010c2a 0x6c08d801f0921))) (q (q (w 0x4e405d80010026 0x7bc2ec4013800e 0x2ec00a80c70112 0x28c1ab80070272) (w 0x19242d780130c6a 0x34c374401b8002 0xc8431d81bd052e 0x53400986150036)) (q (w 0x431a86490092 0x4e00381390176 0xd42ec80e90689 0x170c300851b0b5e) (w 0x4c2f586490c8a 0x400380150c6a 0x16ba00ac139021e 0x5400dc51b0056)))))) (q (q (w 0x17ac31a86450b86 0x5600086490026 0x142003c00701e1 0x1c00ec3a5030e) (w 0x18042d780350bb2 0x4e432286350a36 0x4c2f586490b86 0x6407040078002)) (q (w 0x124408d801d003f 0x16bc01a85d9000e 0x19142e186010a36 0x14fc0a180150c92) (w 0x18d400985eb01ba 0x17ac00d81390002 0x170c31a86490026 0xc0010c8a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,182),(1,4362575925),(2,12885942393),(4,49185350819569433264028066123396513833),(5,563016479512371229),(6,128657491853445),(7,1572948),(8,563016479579480093),(11,12886147192),(12,103916398542876),(15,66497819881748233053372444),(16,11806425149670160572433),(17,828750302635278469),(18,8458074323887858559731097688940550),(19,10920981427534025793574),(20,12885893172),(23,974901),(28,8120606765),(31,89464679944435130163339289),(38,8120967233),(42,188180789725234124029280960516),(43,58337460022481032121098284),(44,435803255473469442647319289900),(45,991329),(46,14499438098204019703812),(47,58337422993856854038519837),(48,11806425149670294986793),(50,7084270384365607321653),(52,237708969987889299084955287558),(58,32071499804066465014058038652104867868),(59,126035128763685774618370054),(61,8080520683831348412444),(62,911225422852347120575190532112),(66,544971292999589908),(67,106115691372670),(73,162735304744967),(76,7121267455304389017658),(79,1387155418501259283),(80,983017480915942727563469889542),(83,105557411725365),(85,729667262273749020),(87,129203757670444),(88,12885893217),(93,141300197212256),(106,25233924149),(107,8120967220),(109,1053959972227170431),(110,696345),(115,7646782895128025348848445529882630),(119,11806208970289970487328),(125,11806208975238309716009),(126,13577312604386650038289),(129,106113677860892),(130,7121298996996669997176),(131,8670816494190054064172),(135,121510732496924),(137,945881095376874730880709836831),(138,9445602261082954891292),(140,113945870567539482871308294),(141,121509792972828),(142,563016480384786477),(143,102815276302364),(150,2535600816101256512896301120430086),(156,97),(157,29015916919841163728584713),(160,58337460022480482365063264),(161,88520954478620),(162,58337422993856855918190636),(166,106113677860960),(170,37782916774040687840886804),(173,991344),(192,500914421643742871103715344186341310267398),(198,20106967040383548971293768892075442200),(210,945881095376874730880709836847),(215,106115691372688),(216,1328631166756798510),(220,869297544701878316),(231,106114751537196),(232,991284),(236,89471357580218671389024264),(237,68727530332221),(240,311979932621640288056757059590),(247,563000534916046868),(248,8322490465),(253,4612231016108263841833),(254,544968543817842708),(278,1711436584052023325),(282,106115556016156),(294,11806208974139200757801),(297,65893984296366659362512940),(303,106115154256016),(307,311979932621640291905047756806),(322,117655797932105),(332,3383611),(336,12885942392),(337,4612194957624430927908),(347,1783450743219552262),(348,1015929),(363,563016479512371245),(377,102260219027509),(453,3481969),(472,3547433),(530,3481897),(532,3547445),(540,89070240825464),(542,8120868904),(543,4612172439626294001684),(599,314473646569925404647940931632),(605,152),(631,37783433377461889225039913),(658,96718677764131257546350633),(673,105557210341405),(678,119988322805682997972582406),(815,3547457),(824,309521886043610277204814233612),(830,3449209),(831,3383679),(839,4464643526331896037408),(856,1711437685778645052),(859,25233973369),(864,11363577188362316185625),(869,968375087236694169),(881,11363757331797655191572),(888,1711437685778513980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2371750,get4 s2371750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2371750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0xec412480950011 0x1e26d80e703fa 0x164004c1cf04bd 0x1a009c103051a) (w 0xbcc2e880d503ae 0x4c2fb85130af2 0x1e08181b9046a 0x1adc28b85fd0231)) (q (w 0x1c16b843d03f6 0x12ec00081d10572 0x4e02b82a6800f 0x21c0818207046a) (w 0x4740f840158002 0x12ec00380d7002a 0x45401c81d0802b 0x12ec00380150176))) (q (q (w 0x19f406a40078002 0xb5c1ab86f109ce 0x15c02c40158472 0x534103828d0016) (w 0x16c15c81d1002a 0x5600384bb0002 0xcac0a680090281 0x17a004c2070016)) (q (w 0x260e88009023a 0x18dc0a2832b00bd 0x400380150012 0x1600280078976) (w 0x10f4096832d0bdd 0x136c1d880930006 0x762004c02f07c2 0x1144097805300da)))) (q (q (q (w 0x42c2a6805d088e 0x10a41d88061013e 0x1a3c0af81590cbe 0xf840e3818d09b6) (w 0x2428f86050afe 0x50c0ad80650006 0x7b4014802f0162 0x12ec003800f0196)) (q (w 0xcb403e40038002 0x28413384a10356 0xe2c094812300c2 0x135c347865f0852) (w 0xf840e3808509b6 0x4428f86050afe 0x150c053804d02b6 0xc014802f0146))) (q (q (w 0x7b4003800f000a 0x46c12940038002 0x6400f843900f6 0x81c0094005823e) (w 0x1e0008235029a 0x534103807501b1 0x2bc36580da8013 0x9c400480ab02de)) (q (w 0x8d408a80bb000e 0x1e00082070006 0x41414280c50045 0x53410380098c6a) (w 0x1532005c0030002 0x84437182b701be 0x19fc21481a50226 0x8b427084eb0532))))) (q (q (q (q (w 0x9240d7808700ce 0x1c05183570016 0x17640eb83e90452 0x180428d84bb0372) (w 0xbc000857d0c6a 0xc30a86490b5e 0x41c00640078272 0x64002810f0236)) (q (w 0xe7c0d84005803e 0x1a40c081d90782 0x142ec824d0276 0x18d406e851b03da) (w 0x71c0ed82950242 0x4001857d0c8a 0xf041638178800b 0x7bc13381ab034e))) (q (q (w 0x1405183570042 0xa5429282490216 0x9424284570982 0x5c0ed8645038e) (w 0x4e400382a10bd6 0x18d4300851b03da 0x19242d780010afa 0x1912002c0030c2a)) (q (w 0x1b042368425007e 0x57430a86350a7e 0x1e11d80030afa 0x410380090c29) (w 0x19240028007029a 0x2609c80030b5e 0xa6433f811300a9 0x138417e83ad014a)))) (q (q (q (w 0x13bc257843f0ce2 0x19141d281c10d62 0x176403383e303ae 0x92413481af010e) (w 0xbc31a851b0012 0x42be815d0c2a 0x16bc32480050476 0xc8404c40098006)) (q (w 0xd5c32283a502aa 0x18d400380090146 0x42be815d0c2a 0xc32485af000a) (w 0x3f408581e0800f 0x130407780fb004e 0xa8c03b848508ae 0xa842f58645074a))) (q (w 0x1854002815d000e 0x180428d81ed0c92 0x16bc000857d0c6a 0x6) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h64 h84 h100 h116 h120 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u50 := (R u114 Z2541 114)
  have u118 := (R u122 (R u116 (R u114 Z2578 114) 116) 122)
  have u98 := (R u122 (R u116 (R u114 Z2581 114) 116) 122)
  have u82 := (R u122 (R u116 (R u114 Z2582 114) 116) 122)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2371750 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1390 u89 89) u123 123),(R Z3234 u64 64),(R Z4097 u124 124)⟩,⟨Z387,Z1594,Z3613,Z387⟩,⟨Z702,Z2030,(R Z3904 u90 90),Z702⟩,⟨(R Z1046 u5 5),(R Z2483 u108 108),(R Z3999 u90 90),(R Z1046 u5 5)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1499 u89 89) u125 125),Z3328,Z4119⟩,⟨Z457,Z1649,Z3691,Z457⟩,⟨Z758,(R u44 Z2225 44),(R Z3936 u126 126),Z758⟩,⟨(R u7 Z1139 7),Z2762,(R Z4019 u90 90),(R u7 Z1139 7)⟩⟩,⟨⟨Z178,Z1529,Z3443,(R Z4151 u126 126)⟩,⟨Z525,(R Z1737 u50 50),Z3827,Z525⟩,⟨Z796,(R u101 Z2311 101),(R Z3958 u126 126),Z796⟩,⟨Z1195,(R (R Z2884 u52 52) u64 64),(R Z4046 u120 120),Z1195⟩⟩,⟨⟨(R u71 Z331 71),Z1569,Z3521,(R u71 Z331 71)⟩,⟨Z609,(R u37 Z1908 37),Z3873,Z609⟩,⟨Z881,(R (R Z2378 u106 106) u126 126),(R Z3978 u126 126),Z881⟩,⟨Z1305,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z4066,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z3259 u123 123) u125 125),(R Z4103 u100 100)⟩,⟨(R u1 Z398 1),Z1604,Z3619,(R u1 Z398 1)⟩,⟨(R u7 Z710 7),(R u57 Z2067 57),Z3910,(R u7 Z710 7)⟩,⟨Z1058,(R Z2487 u108 108),(R Z4005 u100 100),Z1058⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1507,Z3339,(R Z4127 u124 124)⟩,⟨Z467,Z1654,Z3752,Z467⟩,⟨Z772,(R u44 Z2234 44),Z3941,Z772⟩,⟨(R u7 Z1148 7),Z2806,(R Z4024 u90 90),(R u7 Z1148 7)⟩⟩,⟨⟨Z287,Z1553,Z3472,(R (R Z4165 u124 124) u126 126)⟩,⟨Z545,(R Z1841 u52 52),Z3841,Z545⟩,⟨Z801,Z2332,(R Z3962 u90 90),Z801⟩,⟨Z1201,(R u57 Z2922 57),Z4050,Z1201⟩⟩,⟨⟨(R u7 Z335 7),Z1580,Z3564,(R u7 Z335 7)⟩,⟨Z635,Z1958,Z3877,Z635⟩,⟨Z919,Z2404,(R Z3982 u84 84),Z919⟩,⟨(R Z1313 u58 58),(R u57 Z3112 57),(R Z4075 u120 120),(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1470,(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z4107 u100 100)⟩,⟨(R u65 Z424 65),(R (R Z1629 u28 28) u64 64),Z3649,(R u65 Z424 65)⟩,⟨(R u7 Z719 7),(R u44 Z2130 44),Z3920,(R u7 Z719 7)⟩,⟨Z1102,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z4009,Z1102⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1512,Z3384,(R Z4133 u106 106)⟩,⟨Z493,Z1658,Z3767,Z493⟩,⟨Z781,(R u44 Z2239 44),Z3947,Z781⟩,⟨(R u71 Z1167 71),(R Z2832 u51 51),(R (R Z4032 u90 90) u126 126),(R u71 Z1167 71)⟩⟩,⟨⟨Z293,Z1557,Z3500,Z293⟩,⟨Z593,(R u101 Z1891 101),Z3859,Z593⟩,⟨(R u1 Z817 1),Z2343,Z3967,(R u1 Z817 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R u57 Z2929 57) u58 58),(R Z4056 u106 106),(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z1584,Z3570,(R u7 Z343 7)⟩,⟨Z652,(R u37 (R u7 Z1974 7) 37),Z3883,Z652⟩,⟨(R u115 Z961 115),Z2415,(R Z3986 u84 84),(R u115 Z961 115)⟩,⟨(R Z1362 u28 28),(R (R Z3180 u58 58) u64 64),(R Z4080 u100 100),(R Z1362 u28 28)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1495 u89 89) u125 125),Z3321,(R Z4113 u100 100)⟩,⟨Z446,Z1637,Z3665,Z446⟩,⟨(R u71 Z742 71),(R (R Z2218 u105 105) u108 108),(R Z3932 u120 120),(R u71 Z742 71)⟩,⟨(R Z1126 u118 118),(R u37 Z2716 37),(R Z4015 u126 126),(R Z1126 u118 118)⟩⟩,⟨⟨Z153,Z1517,Z3395,(R Z4139 u106 106)⟩,⟨Z515,(R u37 (R u1 Z1678 1) 37),Z3820,Z515⟩,⟨Z790,(R u37 Z2278 37),Z3952,Z790⟩,⟨Z1184,Z2863,(R Z4038 u100 100),Z1184⟩⟩,⟨⟨(R u71 Z321 71),Z1562,Z3510,(R u71 Z321 71)⟩,⟨(R Z598 u108 108),(R u101 Z1901 101),Z3863,(R Z598 u108 108)⟩,⟨Z866,Z2349,Z3972,Z866⟩,⟨(R u57 Z1244 57),(R u57 Z3011 57),(R Z4062 u124 124),(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z364 71),Z1589,Z3589,(R u71 Z364 71)⟩,⟨Z687,(R u101 (R u71 Z2000 71) 101),(R Z3900 u84 84),Z687⟩,⟨(R (R Z995 u28 28) u52 52),Z2450,(R (R Z3990 u84 84) u106 106),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1366 u28 28),Z3211,(R Z4086 u106 106),(R Z1366 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z1391 u89 89) u123 123),(R Z3235 u64 64),(R Z4098 u124 124)⟩,⟨(R u1 Z389 1),Z1595,Z3614,(R u1 Z389 1)⟩,⟨Z703,Z2033,Z3905,Z703⟩,⟨Z1051,(R Z2484 u108 108),Z4000,Z1051⟩⟩,⟨⟨(R u65 Z63 65),Z1500,Z3333,(R Z4124 u120 120)⟩,⟨Z459,Z1650,Z3710,Z459⟩,⟨Z761,(R u44 Z2226 44),Z3938,Z761⟩,⟨(R u7 Z1143 7),Z2767,(R Z4020 u90 90),(R u7 Z1143 7)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1534,Z3449,Z4152⟩,⟨Z526,(R Z1791 u51 51),Z3829,Z526⟩,⟨Z797,(R u101 Z2317 101),Z3959,Z797⟩,⟨Z1197,(R (R Z2885 u52 52) u64 64),(R Z4047 u124 124),Z1197⟩⟩,⟨⟨(R u71 Z332 71),Z1571,Z3524,(R u71 Z332 71)⟩,⟨(R Z621 u5 5),(R u37 Z1913 37),Z3874,(R Z621 u5 5)⟩,⟨(R Z887 u50 50),(R (R Z2380 u106 106) u126 126),Z3979,(R Z887 u50 50)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u57 Z3106 57),(R Z4067 u100 100),(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z3260 u123 123) u125 125),(R Z4104 u100 100)⟩,⟨Z410,Z1605,Z3620,Z410⟩,⟨(R u7 Z713 7),(R u57 Z2074 57),(R Z3915 u100 100),(R u7 Z713 7)⟩,⟨(R Z1072 u69 69),(R (R Z2511 u50 50) u51 51),Z4006,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1509,Z3372,(R Z4129 u126 126)⟩,⟨Z477,Z1655,Z3756,Z477⟩,⟨Z775,(R u44 Z2235 44),(R Z3942 u90 90),Z775⟩,⟨(R u7 Z1149 7),Z2808,(R (R Z4025 u90 90) u106 106),(R u7 Z1149 7)⟩⟩,⟨⟨Z290,Z1554,Z3475,(R Z4166 u124 124)⟩,⟨Z546,(R u37 Z1885 37),Z3852,Z546⟩,⟨Z802,Z2335,Z3963,Z802⟩,⟨Z1202,(R u57 Z2924 57),Z4052,Z1202⟩⟩,⟨⟨(R u7 Z336 7),Z1581,Z3566,(R u7 Z336 7)⟩,⟨Z637,(R u37 (R u7 Z1962 7) 37),Z3879,Z637⟩,⟨Z922,Z2409,(R Z3983 u84 84),Z922⟩,⟨(R (R Z1314 u28 28) u58 58),(R u57 Z3116 57),(R Z4076 u124 124),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1472,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z4110 u100 100) u120 120)⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1631 u28 28) u64 64),Z3651,(R (R Z436 u89 89) u105 105)⟩,⟨(R u7 Z720 7),(R Z2142 u58 58),(R Z3921 u106 106),(R u7 Z720 7)⟩,⟨Z1105,(R u37 Z2703 37),Z4010,Z1105⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1513,Z3385,(R (R Z4136 u106 106) u120 120)⟩,⟨Z496,(R u37 (R u1 Z1666 1) 37),Z3769,Z496⟩,⟨Z785,(R u44 Z2240 44),(R Z3948 u100 100),Z785⟩,⟨(R u71 Z1169 71),(R u115 Z2843 115),Z4034,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z305 7),Z1558,Z3505,(R u7 Z305 7)⟩,⟨(R Z594 u108 108),(R u101 Z1892 101),Z3860,(R Z594 u108 108)⟩,⟨(R u1 Z821 1),Z2345,(R Z3968 u100 100),(R u1 Z821 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u57 Z3000 57),Z4057,(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨Z360,Z1585,Z3572,Z360⟩,⟨Z656,(R u101 (R u71 Z1988 71) 101),Z3896,Z656⟩,⟨(R Z964 u84 84),Z2418,(R (R Z3987 u84 84) u100 100),(R Z964 u84 84)⟩,⟨(R Z1363 u28 28),(R (R Z3181 u58 58) u64 64),Z4082,(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1496 u89 89) u125 125),Z3322,(R Z4114 u106 106)⟩,⟨Z450,Z1640,Z3666,Z450⟩,⟨(R u71 Z745 71),(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z3933 u124 124),(R u71 Z745 71)⟩,⟨(R (R Z1127 u82 82) u118 118),(R u101 Z2742 101),Z4016,(R (R Z1127 u82 82) u118 118)⟩⟩,⟨⟨Z157,Z1518,Z3408,(R Z4144 u124 124)⟩,⟨Z520,(R u101 (R u65 Z1698 65) 101),Z3823,Z520⟩,⟨Z791,(R u37 Z2285 37),Z3953,Z791⟩,⟨Z1187,Z2869,Z4040,Z1187⟩⟩,⟨⟨(R u71 Z322 71),Z1563,Z3512,(R u71 Z322 71)⟩,⟨Z599,(R u101 (R Z1904 u69 69) 101),Z3864,Z599⟩,⟨Z869,Z2351,Z3973,Z869⟩,⟨(R u57 Z1245 57),(R u57 Z3012 57),(R Z4063 u126 126),(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z366 71),Z1590,Z3593,(R u71 Z366 71)⟩,⟨Z697,Z2011,Z3901,Z697⟩,⟨(R (R Z996 u28 28) u52 52),Z2463,(R (R Z3995 u84 84) u120 120),(R (R Z996 u28 28) u52 52)⟩,⟨Z1384,Z3229,Z4090,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1393 u89 89) u123 123),(R Z3236 u64 64),(R Z4099 u126 126)⟩,⟨(R u1 Z392 1),Z1597,Z3615,(R u1 Z392 1)⟩,⟨Z704,Z2052,Z3908,Z704⟩,⟨Z1054,Z2485,Z4001,Z1054⟩⟩,⟨⟨(R (R Z87 u82 82) u98 98),Z1501,Z3335,(R Z4125 u120 120)⟩,⟨Z460,Z1652,Z3713,Z460⟩,⟨Z764,(R u44 Z2229 44),Z3939,Z764⟩,⟨(R u7 Z1145 7),Z2768,(R Z4021 u90 90),(R u7 Z1145 7)⟩⟩,⟨⟨(R Z269 u5 5),Z1540,Z3469,(R (R Z4162 u120 120) u124 124)⟩,⟨Z529,(R Z1813 u100 100),Z3830,Z529⟩,⟨Z798,(R (R Z2325 u105 105) u125 125),(R Z3960 u84 84),Z798⟩,⟨Z1199,(R u57 Z2919 57),(R Z4048 u126 126),Z1199⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1572,Z3531,(R u71 (R Z333 u69 69) 71)⟩,⟨Z628,(R u101 Z1933 101),Z3875,Z628⟩,⟨(R Z889 u50 50),(R (R Z2381 u106 106) u126 126),(R Z3980 u84 84),(R Z889 u50 50)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u57 Z3110 57),Z4069,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1447,(R (R Z3263 u123 123) u125 125),(R (R Z4105 u100 100) u106 106)⟩,⟨(R u65 Z415 65),Z1606,Z3635,(R u65 Z415 65)⟩,⟨(R u7 Z714 7),(R u57 Z2083 57),(R Z3916 u100 100),(R u7 Z714 7)⟩,⟨Z1076,(R u116 (R u115 Z2626 115) 116),Z4007,Z1076⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1510,Z3375,Z4131⟩,⟨(R (R Z490 u90 90) u106 106),Z1656,Z3757,(R (R Z490 u90 90) u106 106)⟩,⟨Z778,(R u44 Z2237 44),Z3944,Z778⟩,⟨(R u71 Z1163 71),Z2815,(R (R Z4030 u90 90) u120 120),(R u71 Z1163 71)⟩⟩,⟨⟨Z291,Z1555,Z3488,Z291⟩,⟨Z548,(R u37 (R Z1888 u5 5) 37),Z3854,Z548⟩,⟨Z803,Z2339,Z3964,Z803⟩,⟨Z1210,(R u57 Z2925 57),(R Z4053 u100 100),Z1210⟩⟩,⟨⟨(R u7 Z339 7),Z1582,Z3568,(R u7 Z339 7)⟩,⟨(R Z647 u69 69),(R u37 (R u7 Z1971 7) 37),Z3880,(R Z647 u69 69)⟩,⟨(R Z943 u51 51),Z2411,(R Z3984 u84 84),(R Z943 u51 51)⟩,⟨Z1341,(R u57 Z3118 57),(R Z4077 u126 126),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1476,Z3317,(R (R Z4111 u100 100) u124 124)⟩,⟨Z440,(R (R Z1632 u28 28) u64 64),Z3658,Z440⟩,⟨(R u7 Z722 7),Z2170,(R Z3922 u106 106),(R u7 Z722 7)⟩,⟨(R Z1123 u82 82),(R u37 Z2706 37),(R Z4013 u120 120),(R Z1123 u82 82)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1515,Z3386,(R (R Z4137 u106 106) u124 124)⟩,⟨Z499,(R u37 (R u1 Z1672 1) 37),Z3773,Z499⟩,⟨Z787,(R u44 Z2243 44),Z3950,Z787⟩,⟨(R u71 Z1172 71),(R u115 Z2850 115),Z4035,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1559,Z3506,(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z595 u108 108),(R u101 Z1895 101),Z3861,(R Z595 u108 108)⟩,⟨(R u65 Z849 65),Z2346,Z3970,(R u65 Z849 65)⟩,⟨(R u57 Z1239 57),(R u57 Z3002 57),Z4058,(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z361 71),Z1586,Z3574,(R u71 Z361 71)⟩,⟨Z680,(R u101 (R u71 Z1997 71) 101),Z3898,Z680⟩,⟨(R (R Z992 u28 28) u52 52),Z2427,(R Z3988 u84 84),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1364 u28 28),(R Z3183 u58 58),Z4084,(R Z1364 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1497 u125 125),Z3324,(R Z4115 u106 106)⟩,⟨Z454,Z1641,Z3668,Z454⟩,⟨(R u71 Z746 71),(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3934 u124 124),(R u71 Z746 71)⟩,⟨(R (R Z1128 u82 82) u118 118),(R (R (R Z2748 u113 113) u118 118) u125 125),(R Z4017 u90 90),(R (R Z1128 u82 82) u118 118)⟩⟩,⟨⟨Z160,Z1519,Z3412,(R Z4145 u126 126)⟩,⟨Z522,Z1723,Z3825,Z522⟩,⟨Z794,(R u37 Z2287 37),(R Z3956 u120 120),Z794⟩,⟨Z1191,(R (R Z2881 u52 52) u64 64),(R Z4041 u106 106),Z1191⟩⟩,⟨⟨(R u71 Z327 71),Z1566,Z3515,(R u71 Z327 71)⟩,⟨Z602,Z1905,Z3866,Z602⟩,⟨Z875,Z2359,(R Z3976 u120 120),Z875⟩,⟨(R u57 Z1248 57),(R u57 Z3015 57),Z4064,(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z367 71),Z1591,Z3596,(R u71 Z367 71)⟩,⟨Z699,Z2023,Z3902,Z699⟩,⟨Z1023,Z2464,(R (R Z3996 u84 84) u124 124),Z1023⟩,⟨(R Z1388 u89 89),(R Z3232 u64 64),(R Z4095 u120 120),(R Z1388 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1426,(R (R Z3258 u123 123) u125 125),(R Z4100 u126 126)⟩,⟨(R u1 Z396 1),Z1598,Z3616,(R u1 Z396 1)⟩,⟨(R u7 Z707 7),(R (R Z2060 u100 100) u120 120),Z3909,(R u7 Z707 7)⟩,⟨Z1056,(R Z2486 u108 108),Z4002,Z1056⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1504,Z3337,(R Z4126 u124 124)⟩,⟨Z462,Z1653,Z3746,Z462⟩,⟨Z768,(R u44 Z2231 44),(R Z3940 u84 84),Z768⟩,⟨(R u7 Z1146 7),Z2773,(R (R Z4022 u90 90) u100 100),(R u7 Z1146 7)⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1551 u90 90) u126 126),Z3471,(R (R Z4163 u120 120) u126 126)⟩,⟨Z538,(R u44 Z1836 44),Z3833,Z538⟩,⟨Z800,Z2329,Z3961,Z800⟩,⟨Z1200,(R u57 Z2921 57),Z4049,Z1200⟩⟩,⟨⟨Z334,Z1579,Z3563,Z334⟩,⟨Z631,(R u101 Z1940 101),Z3876,Z631⟩,⟨Z917,Z2382,(R (R Z3981 u84 84) u90 90),Z917⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z3111 57),(R Z4070 u106 106),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1469,Z3300,(R Z4106 u100 100)⟩,⟨(R u65 Z418 65),(R (R Z1628 u28 28) u64 64),Z3645,(R u65 Z418 65)⟩,⟨(R u7 Z716 7),Z2124,Z3918,(R u7 Z716 7)⟩,⟨Z1083,(R u116 (R u115 Z2630 115) 116),(R Z4008 u106 106),Z1083⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1511,Z3382,(R Z4132 u106 106)⟩,⟨(R (R Z491 u90 90) u106 106),Z1657,Z3763,(R (R Z491 u90 90) u106 106)⟩,⟨Z780,(R u44 Z2238 44),Z3945,Z780⟩,⟨(R u71 Z1165 71),(R Z2829 u51 51),(R (R Z4031 u90 90) u124 124),(R u71 Z1165 71)⟩⟩,⟨⟨Z292,Z1556,Z3489,Z292⟩,⟨Z575,(R u101 Z1889 101),Z3858,Z575⟩,⟨(R u1 Z814 1),Z2341,Z3965,(R u1 Z814 1)⟩,⟨Z1222,(R u57 Z2928 57),Z4055,Z1222⟩⟩,⟨⟨(R u7 Z342 7),Z1583,Z3569,(R u7 Z342 7)⟩,⟨(R Z651 u69 69),(R u37 (R u7 Z1973 7) 37),Z3881,(R Z651 u69 69)⟩,⟨(R u115 Z958 115),Z2414,(R Z3985 u84 84),(R u115 Z958 115)⟩,⟨Z1359,(R (R Z3179 u58 58) u64 64),(R Z4079 u100 100),Z1359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1487,Z3319,(R (R Z4112 u100 100) u126 126)⟩,⟨Z443,Z1633,Z3663,Z443⟩,⟨(R u71 Z739 71),(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z3931 u120 120),(R u71 Z739 71)⟩,⟨(R (R Z1124 u82 82) u118 118),(R u37 Z2710 37),(R Z4014 u124 124),(R (R Z1124 u82 82) u118 118)⟩⟩,⟨⟨Z141,Z1516,Z3390,(R (R Z4138 u106 106) u126 126)⟩,⟨Z505,(R u37 (R u1 Z1677 1) 37),Z3774,Z505⟩,⟨Z788,Z2276,(R Z3951 u106 106),Z788⟩,⟨Z1182,(R Z2856 u120 120),Z4036,Z1182⟩⟩,⟨⟨(R u71 Z320 71),Z1560,Z3509,(R u71 Z320 71)⟩,⟨(R Z597 u108 108),(R u101 Z1896 101),Z3862,(R Z597 u108 108)⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z2348,(R Z3971 u106 106),(R (R (R Z859 u82 82) u89 89) u113 113)⟩,⟨(R u57 Z1242 57),(R u57 Z3003 57),(R Z4061 u120 120),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z362 71),Z1588,Z3575,(R u71 Z362 71)⟩,⟨Z685,(R u101 (R u71 Z1999 71) 101),(R Z3899 u84 84),Z685⟩,⟨(R (R Z994 u28 28) u52 52),Z2435,(R Z3989 u84 84),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1365 u28 28),(R (R Z3184 u58 58) u64 64),(R Z4085 u106 106),(R Z1365 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1498 u89 89) u125 125),Z3325,Z4117⟩,⟨Z456,Z1647,Z3670,Z456⟩,⟨Z754,(R (R Z2222 u105 105) u123 123),(R Z3935 u126 126),Z754⟩,⟨(R u7 Z1135 7),Z2755,(R Z4018 u90 90),(R u7 Z1135 7)⟩⟩,⟨⟨Z161,Z1528,Z3425,(R Z4150 u124 124)⟩,⟨Z523,Z1727,Z3826,Z523⟩,⟨Z795,(R u37 Z2291 37),(R Z3957 u124 124),Z795⟩,⟨Z1193,(R Z2882 u52 52),Z4043,Z1193⟩⟩,⟨⟨(R u71 Z330 71),Z1568,Z3519,(R u71 Z330 71)⟩,⟨Z605,(R u37 Z1907 37),Z3868,Z605⟩,⟨Z878,Z2370,(R Z3977 u124 124),Z878⟩,⟨(R u57 Z1250 57),(R Z3024 u51 51),Z4065,(R u57 Z1250 57)⟩⟩,⟨⟨(R u71 Z369 71),Z1592,Z3610,(R u71 Z369 71)⟩,⟨Z701,Z2028,(R Z3903 u90 90),Z701⟩,⟨Z1038,(R Z2482 u108 108),(R (R Z3997 u84 84) u126 126),Z1038⟩,⟨(R (R Z1389 u89 89) u123 123),(R Z3233 u64 64),(R Z4096 u120 120),(R (R Z1389 u89 89) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
