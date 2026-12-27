import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2218846 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1433647) (lf 123710025162911) (lf 94569274638376)) (node (lf 2214731785) (lf 101717040758936) (lf 110620845065368920025317422) (lf 126456722931776)) (node (lf 7969822190145161560200) (lf 4362575905) (lf 3326217) (lf 7969822190145161560200)) (node (lf 7084274890716363292816) (lf 1827023) (lf 3285391) (lf 7084274890716363292816))) (node (node (lf 13221568645) (lf 35737416605737) (lf 1013431976714764496) (lf 100067101294636)) (node (lf 1220629) (lf 35738222026781) (lf 132507057660081) (lf 13422420040)) (node (lf 981886983952621714) (lf 680003) (lf 3522841) (lf 981886983952621714)) (node (lf 94569275629700) (lf 1531270608053633044) (lf 11275395112) (lf 94569275629700))) (node (node (lf 1122313) (lf 132503030800529) (lf 15973802150) (lf 13087719478)) (node (lf 1237015) (lf 864795044787617948) (lf 1810621) (lf 17046683727)) (node (lf 10805829787) (lf 1646665) (lf 3408183) (lf 10805829787)) (node (lf 22542605918217) (lf 119311441666201) (lf 16107233392) (lf 22542605918217))) (node (node (lf 95118293082253) (lf 1396149973036711958) (lf 598057) (lf 12482936890)) (node (lf 6715326495144419672198) (lf 106115691372703) (lf 925761) (lf 139653010145376)) (node (lf 53328528777241) (lf 6241755205) (lf 3375445) (lf 53328528777241)) (node (lf 129205167038635) (lf 51132995575837) (lf 139648178307096) (lf 129205167038635)))) (node (node (node (lf 1597573) (lf 11879702699) (lf 140202699579551) (lf 11274838056)) (node (lf 14026940557) (lf 94905178124558541550665770) (lf 140203907735783) (lf 688195)) (node (lf 50031738724379) (lf 106115691389089) (lf 3244303) (lf 50031738724379)) (node (lf 2886000675) (lf 132506252353741) (lf 3539315) (lf 2886000675))) (node (node (lf 11074183301) (lf 132503030849709) (lf 1013430876934635680) (lf 109962706092076)) (node (lf 1946361877) (lf 4362575901) (lf 132507124760752) (lf 13422592072)) (node (lf 121506840682651) (lf 1613893) (lf 3178785) (lf 121506840682651)) (node (lf 56628540203047) (lf 1540282755446358086) (lf 12885426183) (lf 56628540203047))) (node (node (lf 110512261111941) (lf 417827) (lf 843877) (lf 12214501430)) (node (lf 30238650343447) (lf 34638576148527) (lf 8523833439) (lf 819284)) (node (lf 10671579287) (lf 972891882211819716) (lf 3277119) (lf 10671579287)) (node (lf 97318121824393) (lf 1794139) (lf 94568200896536) (lf 97318121824393))) (node (node (lf 918828891648401540) (lf 105015642742935) (lf 16040943787) (lf 126456320278586)) (node (lf 1261025489527685140) (lf 105015911309487) (lf 3195139) (lf 131956831289446)) (node (lf 106113677910169) (lf 14832738501) (lf 3359063) (lf 106113677910169)) (node (lf 1053937981860438178) (lf 14832853149) (lf 102265050841116) (lf 1053937981860438178)))) (node (node (node (lf 1597587) (lf 12819226795) (lf 1843297) (lf 13892911144)) (node (lf 14027202705) (lf 104466222637226) (lf 140203773485231) (lf 819267)) (node (lf 120407194837147) (lf 7121298999747529801888) (lf 3358995) (lf 120407194837147)) (node (lf 93469629776035) (lf 132505178546321) (lf 3219847) (lf 93469629776035))) (node (node (lf 73735) (lf 106114751766697) (lf 7315693637) (lf 117659287601196)) (node (lf 5704491029) (lf 106115557187741) (lf 811091) (lf 688207)) (node (lf 8117414157133615939732) (lf 112163408068740) (lf 3457325) (lf 8117414157133615939732)) (node (lf 100617059377319) (lf 122610110881991) (lf 14362001415) (lf 100617059377319))) (node (node (lf 110512261243017) (lf 3959840803) (lf 843849) (lf 126456051843126)) (node (lf 84023517438318590189256710) (lf 69823216705567) (lf 17114710238) (lf 123159664394326)) (node (lf 14966579351) (lf 972891882211819656) (lf 3440961) (lf 14966579351)) (node (lf 792726454291169416) (lf 104576584825608357357961242) (lf 10201096216) (lf 792726454291169416))) (node (node (lf 1302673) (lf 101167352037526) (lf 132507057873069) (lf 13087801408)) (node (lf 88520954929289) (lf 140200551833775) (lf 3318163) (lf 88520954929289)) (node (lf 123705863938201) (lf 14832738445) (lf 3359067) (lf 123705863938201)) (node (lf 1417261) (lf 14832738461) (lf 10469629980) (lf 1417261)))) (node (node (node (lf 872488965) (lf 16040583343) (lf 123710025179345) (lf 11275108392)) (node (lf 10134659219) (lf 104466155389082) (lf 9372022478413690945710) (lf 16107044931)) (node (lf 120409073901723) (lf 869299194036617376) (lf 3326231) (lf 120409073901723)) (node (lf 6778298373) (lf 5839167571) (lf 3277185) (lf 6778298373))) (node (node (lf 1122439) (lf 132504104607917) (lf 6913024039) (lf 131952938975276)) (node (lf 85772108734610) (lf 12685107357) (lf 8255266875) (lf 1695844)) (node (lf 4228128799) (lf 127008023060679) (lf 3473717) (lf 4228128799)) (node (lf 127005875364007) (lf 999917878962077846) (lf 1106020) (lf 127005875364007))) (node (node (lf 24740957921293) (lf 1387141673934684180) (lf 827433) (lf 13087752250)) (node (lf 118208171548823) (lf 106115691405487) (lf 1040497) (lf 139652339056726)) (node (lf 18144022470681) (lf 1925325) (lf 3195211) (lf 18144022470681)) (node (lf 32438613270563) (lf 122060556427418) (lf 123155503644696) (lf 32438613270563))) (node (node (lf 1695903) (lf 106115288719513) (lf 132507057627309) (lf 12885590080)) (node (lf 6789122479188201341064) (lf 1581121) (lf 3514795) (lf 6789122479188201341064)) (node (lf 106113677861009) (lf 778319) (lf 3514795) (lf 106113677861009)) (node (lf 6936768500368374268044) (lf 123710025195735) (lf 10469802012) (lf 6936768500368374268044))))) (node (node (node (node (lf 1106053) (lf 3154468903) (lf 140202833862815) (lf 100066832859176)) (node (lf 3288473609) (lf 105565532782744) (lf 132507192090855) (lf 131954281152576)) (node (lf 1269787) (lf 11806208975238779502624) (lf 3178765) (lf 1269787)) (node (lf 8264866511433774596240) (lf 1958095) (lf 3342703) (lf 8264866511433774596240))) (node (node (lf 10000375941) (lf 26941055115281) (lf 1013431976714764448) (lf 102266124582956)) (node (lf 15944596496403) (lf 4094124077) (lf 132507124990160) (lf 13422461000)) (node (lf 1286173) (lf 811075) (lf 3195163) (lf 1286173)) (node (lf 1368103) (lf 1531274456545656852) (lf 11543830572) (lf 1368103))) (node (node (lf 22541666230281) (lf 132504104607889) (lf 130857387475110) (lf 109963377180726)) (node (lf 17044108140563) (lf 1564735) (lf 15906611389) (lf 17047347326)) (node (lf 10805829783) (lf 40136939708425) (lf 3506487) (lf 10805829783)) (node (lf 97318121824421) (lf 123709622395033) (lf 17046683655) (lf 97318121824421))) (node (node (lf 112710479126669) (lf 1396146124410372118) (lf 7181459499) (lf 117660227125306)) (node (lf 7895918115861830975622) (lf 140200686117047) (lf 794689) (lf 15435874404)) (node (lf 87046201075363972919820304) (lf 14027432133) (lf 3391829) (lf 87046201075363972919820304)) (node (lf 102816082649251) (lf 12839366271999406604316) (lf 92369446043676) (lf 102816082649251)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 8265145767599913156766) (lf 13087604776)) (node (lf 10805715081) (lf 94905178124558541550665754) (lf 132507192058031) (lf 1597524)) (node (lf 10404368998033204142098) (lf 106115557171377) (lf 3260687) (lf 10404368998033204142098)) (node (lf 11208532131) (lf 132505178579089) (lf 3252619) (lf 11208532131))) (node (node (lf 13221666949) (lf 106114751783081) (lf 7181475939) (lf 11543371820)) (node (lf 46731190542357) (lf 35738221912093) (lf 132506990543024) (lf 126457259802696)) (node (lf 86322065875085) (lf 55531042054213) (lf 3227943) (lf 86322065875085)) (node (lf 88859811084653856798556166) (lf 1540282755446358038) (lf 12886007872) (lf 88859811084653856798556166))) (node (node (lf 92919001391241) (lf 3959873587) (lf 6913040457) (lf 117659958689846)) (node (lf 47830836387863) (lf 34638576148511) (lf 8523604031) (lf 15435874388)) (node (lf 12819095707) (lf 7969930299079227113608) (lf 3350935) (lf 12819095707)) (node (lf 101716168335497) (lf 6376104027) (lf 100065759117336) (lf 101716168335497))) (node (node (lf 918828892453732493) (lf 855785096552431766) (lf 130857723322538) (lf 131953878499386)) (node (lf 1261021641035644936) (lf 140200551866551) (lf 3227907) (lf 139653412798566)) (node (lf 123705863954585) (lf 15906480325) (lf 3408215) (lf 123705863954585)) (node (lf 1053944579064430763) (lf 15101305037) (lf 105563585773596) (lf 1053944579064430763)))) (node (node (node (lf 1597603) (lf 16040452267) (lf 53332690051105) (lf 11274977320)) (node (lf 7674638256168252833928) (lf 104466222637210) (lf 140203773452463) (lf 1597540)) (node (lf 102814874558611) (lf 869299194305118384) (lf 3490067) (lf 102814874558611)) (node (lf 1351717) (lf 132506252353681) (lf 3416479) (lf 1351717))) (node (node (lf 188423) (lf 97318390276241) (lf 6778560549) (lf 123156845821996)) (node (lf 5704425477) (lf 12953559227) (lf 679987) (lf 1695828)) (node (lf 8117414157133615939724) (lf 1630279) (lf 3375413) (lf 8117414157133615939724)) (node (lf 127005338443943) (lf 122060287959238) (lf 14362402902) (lf 127005338443943))) (node (node (lf 7379382255801213173892) (lf 169328817618980) (lf 843817) (lf 131953610063926)) (node (lf 84023517546408279781031942) (lf 69823216672815) (lf 17114710206) (lf 14362116182)) (node (lf 14966841503) (lf 972891882211803272) (lf 3227975) (lf 14966841503)) (node (lf 828759099802173576) (lf 14967087323) (lf 13087473688) (lf 828759099802173576))) (node (node (lf 1433745) (lf 855785096552431766) (lf 15906726061) (lf 109964048269376)) (node (lf 101715631349911) (lf 140200551833759) (lf 3326211) (lf 101715631349911)) (node (lf 106113677893777) (lf 15906480269) (lf 3277149) (lf 106113677893777)) (node (lf 90673421238059478307651620) (lf 1008927827197264028) (lf 13892812828) (lf 90673421238059478307651620)))) (node (node (node (lf 2483101701) (lf 8781505959783715651750) (lf 123710025179297) (lf 126455112319016)) (node (lf 10403094675) (lf 1548349) (lf 1974385) (lf 16107724912)) (node (lf 120409073868947) (lf 869298094524989600) (lf 3375385) (lf 120409073868947)) (node (lf 95119098552453) (lf 6107603027) (lf 10201653272) (lf 95119098552453))) (node (node (lf 1237127) (lf 132503030833297) (lf 6912794663) (lf 139649520484396)) (node (lf 83572884127876) (lf 12953559213) (lf 8255135803) (lf 15435874383)) (node (lf 2080595991) (lf 7896134315035445444742) (lf 3506485) (lf 2080595991)) (node (lf 8486285992611741450374) (lf 122060220711062) (lf 15435874311) (lf 8486285992611741450374))) (node (node (lf 24740957888517) (lf 169328817504276) (lf 6778593321) (lf 109963645616186)) (node (lf 118209782161559) (lf 106115691405471) (lf 1040481) (lf 15033204832)) (node (lf 35736342749209) (lf 1794243) (lf 3244363) (lf 35736342749209)) (node (lf 58827831877675) (lf 1810525) (lf 10201366552) (lf 58827831877675))) (node (node (lf 927837191354318982) (lf 101717107875993) (lf 15906480301) (lf 117660629778496)) (node (lf 7969714099905612644488) (lf 4362592317) (lf 3547567) (lf 7969714099905612644488)) (node (lf 123705863905425) (lf 909391) (lf 3228003) (lf 123705863905425)) (node (lf 8707709976289488486564) (lf 140202833862875) (lf 126454307012636) (lf 8707709976289488486564))))) (node (node (node (node (lf 1204357) (lf 4228243499) (lf 140202699612375) (lf 102265856147496)) (node (lf 9731940489) (lf 1531963) (lf 140203907735787) (lf 139650862661696)) (node (lf 32437673631771) (lf 106115691421873) (lf 3162383) (lf 32437673631771)) (node (lf 1335331) (lf 123709085556937) (lf 3482023) (lf 1335331))) (node (node (lf 11074117765) (lf 97318524526761) (lf 1013431976714698912) (lf 105564659515436)) (node (lf 1677893651) (lf 4094124061) (lf 132507124990128) (lf 117661166649416)) (node (lf 85837127663781805736280084) (lf 1614019) (lf 3277083) (lf 85837127663781805736280084)) (node (lf 30239724199971) (lf 1761367) (lf 12214919222) (lf 30239724199971))) (node (node (lf 79791760605864921497911300) (lf 450611) (lf 15503769766) (lf 12214460470)) (node (lf 30238247673875) (lf 35738356244535) (lf 15839494332) (lf 14362001492)) (node (lf 12819112095) (lf 4899512329) (lf 3522871) (lf 12819112095)) (node (lf 101716168335525) (lf 119311374549144) (lf 17046757502) (lf 101716168335525))) (node (node (lf 95118293049477) (lf 105015777091751) (lf 16040960235) (lf 123157785346106)) (node (lf 7896026205551422750854) (lf 140200686117039) (lf 1729451533659799616) (lf 16107044964)) (node (lf 106113677910173) (lf 14832771277) (lf 3490133) (lf 106113677910173)) (node (lf 129205167055019) (lf 15101305051) (lf 94568469331996) (lf 129205167055019)))) (node (node (node (lf 1335431) (lf 16040468655) (lf 9371954918371161129118) (lf 109962437656616)) (node (lf 11879587985) (lf 94905178124558541550600218) (lf 140203907735727) (lf 14362894422)) (node (lf 10404369013426501148690) (lf 106115557171361) (lf 3293455) (lf 10404369013426501148690)) (node (lf 11476967587) (lf 132506252353737) (lf 3449251) (lf 11476967587))) (node (node (lf 13221798021) (lf 132503030849705) (lf 106993846205060452603936802) (lf 13892943916)) (node (lf 46730922074117) (lf 4094009373) (lf 1007699) (lf 131954818023496)) (node (lf 121508719730837) (lf 55531042021381) (lf 3309863) (lf 121508719730837)) (node (lf 100616656707747) (lf 1540278906820018198) (lf 13422878792) (lf 100616656707747))) (node (node (lf 110511187435657) (lf 3691405347) (lf 6913040425) (lf 123157516910646)) (node (lf 47832447000599) (lf 69823216705591) (lf 14093884496544365527102) (lf 16107044948)) (node (lf 14966579355) (lf 936859236700815496) (lf 3375425) (lf 14966579355)) (node (lf 6789194545579406164104) (lf 6241869851) (lf 102264782405656) (lf 6789194545579406164104))) (node (node (lf 918828892453707908) (lf 104465954168998) (lf 1941613) (lf 139650460008506)) (node (lf 1261025489527668744) (lf 140200551866543) (lf 3252619) (lf 139654083887216)) (node (lf 123708011454623) (lf 13758931085) (lf 3490135) (lf 123708011454623)) (node (lf 1053944578930204834) (lf 123709890863261) (lf 13087506460) (lf 1053944578930204834)))) (node (node (node (lf 873787397950718084) (lf 12819226791) (lf 6510338081) (lf 117659019165736)) (node (lf 1812127763) (lf 855787295844155546) (lf 8855513644349823500462) (lf 15435874371)) (node (lf 120407060603027) (lf 869299194305118368) (lf 3162391) (lf 120407060603027)) (node (lf 3020234789) (lf 8265082710607389065360) (lf 3359103) (lf 3020234789))) (node (node (lf 319495) (lf 132503030833321) (lf 13134568224772871192612) (lf 11543543852)) (node (lf 86321931657363) (lf 103916399599773) (lf 1666398938913718322) (lf 14362001487)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 3391797) (lf 8117414155484147122316)) (node (lf 127005875314855) (lf 122060287959190) (lf 15033491552) (lf 127005875314855))) (node (node (lf 7379454317793767399558) (lf 169328817618964) (lf 925797) (lf 139650191573046)) (node (lf 118207768879251) (lf 96114251522628260181950494) (lf 17114579134) (lf 126458199326806)) (node (lf 8191210140627843104918) (lf 12175328519692063703106) (lf 3293511) (lf 8191210140627843104918)) (node (lf 828759099802157192) (lf 14832853147) (lf 109961363914776) (lf 828759099802157192))) (node (node (lf 1302663) (lf 104465886920854) (lf 16175177933) (lf 12885549120)) (node (lf 119307280490633) (lf 7084410014100092207262) (lf 3350935) (lf 119307280490633)) (node (lf 123705863938193) (lf 8707854109071898083468) (lf 3277151) (lf 123705863938193)) (node (lf 90673421238057828838834188) (lf 1826911) (lf 117658213859356) (lf 90673421238057828838834188)))) (node (node (node (lf 4630585349) (lf 1450033) (lf 123710025113761) (lf 131952670539816)) (node (lf 10403111059) (lf 4362575931) (lf 132507192107217) (lf 17046683715)) (node (lf 837756402579759250) (lf 565315) (lf 3408153) (lf 837756402579759250)) (node (lf 94569275629730) (lf 5704933395) (lf 10470088732) (lf 94569275629730))) (node (node (lf 1368199) (lf 106114751733905) (lf 131407143297191) (lf 102266795671606)) (node (lf 85771907383428) (lf 12953559197) (lf 1941725) (lf 16107044943)) (node (lf 4228112407) (lf 8486430125394151096454) (lf 3522869) (lf 4228112407)) (node (lf 8486322024707295297670) (lf 123709622509769) (lf 15436144742) (lf 8486322024707295297670))) (node (node (lf 42334217805837) (lf 1499191) (lf 925769) (lf 12482895930)) (node (lf 118209782145171) (lf 140200686117051) (lf 1040449) (lf 126458870415456)) (node (lf 18143888220177) (lf 1925339) (lf 3260747) (lf 18143888220177)) (node (lf 102816082665643) (lf 51133398294557) (lf 126454038577176) (lf 102816082665643))) (node (node (lf 1187857) (lf 106115288604825) (lf 1080994218401956012) (lf 123158187999296)) (node (lf 7969822190145161576596) (lf 4362592305) (lf 3178761) (lf 7969822190145161576596)) (node (lf 123708011454617) (lf 1712335) (lf 3457381) (lf 123708011454617)) (node (lf 8707709976289488486540) (lf 123710025195679) (lf 131951865233436) (lf 8707709976289488486540))))) (node (node (node (node (lf 1335429) (lf 4228243495) (lf 140202699612319) (lf 105564391079976)) (node (lf 10805715085) (lf 94902964506261946789871642) (lf 132507192090799) (lf 13423370312)) (node (lf 32437539397651) (lf 106115691421857) (lf 3211535) (lf 32437539397651)) (node (lf 2617548835) (lf 132505178579145) (lf 3359091) (lf 2617548835))) (node (node (lf 13221601413) (lf 106114751783085) (lf 1013431976446263456) (lf 13087637548)) (node (lf 46730922074131) (lf 4362575917) (lf 1085498367919390896) (lf 123158724870216)) (node (lf 85837127663781805736230924) (lf 1630403) (lf 3490077) (lf 85837127663781805736230924)) (node (lf 56628540137507) (lf 52232641470487) (lf 12483354682) (lf 56628540137507))) (node (node (lf 110510650499205) (lf 483379) (lf 130857387475110) (lf 13893025846)) (node (lf 47830433718291) (lf 35738356244527) (lf 2089087) (lf 15033172052)) (node (lf 14966595743) (lf 119311039013063) (lf 3359035) (lf 14966595743)) (node (lf 101716705222823) (lf 123159866572952) (lf 92369177608216) (lf 101716705222823))) (node (node (lf 918820095555379332) (lf 105015777091735) (lf 15906726059) (lf 12483067962)) (node (lf 1253401) (lf 140200686117023) (lf 3162371) (lf 17046683748)) (node (lf 123705863954589) (lf 15906513101) (lf 3539285) (lf 123705863954589)) (node (lf 837765199746654370) (lf 123709890977949) (lf 100066027552796) (lf 837765199746654370)))) (node (node (node (lf 1335443) (lf 11745452199) (lf 9371950412022486253726) (lf 11274936360)) (node (lf 14027071633) (lf 105016045559979) (lf 140203773485287) (lf 15033983072)) (node (lf 102815008792731) (lf 106115557105825) (lf 3326223) (lf 102815008792731)) (node (lf 11476983971) (lf 123709085524113) (lf 3187075) (lf 11476983971))) (node (node (lf 7231862348606289805445) (lf 132504104607919) (lf 6778806341) (lf 11543412780)) (node (lf 5704458261) (lf 106115557187757) (lf 1007667) (lf 139651399532616)) (node (lf 8117288054694580748428) (lf 112163609419970) (lf 3440941) (lf 8117288054694580748428)) (node (lf 127004935774371) (lf 1540282755446259734) (lf 1106004) (lf 127004935774371))) (node (node (lf 110512261177481) (lf 3691405331) (lf 925799) (lf 12214632502)) (node (lf 47832447049751) (lf 69823216705583) (lf 140203773386943) (lf 17046683732)) (node (lf 12819095703) (lf 972888033719779464) (lf 3408193) (lf 12819095703)) (node (lf 828759099802173604) (lf 6107586587) (lf 105563317338136) (lf 828759099802173604))) (node (node (lf 9961593105864873607174) (lf 104465954168982) (lf 16175177963) (lf 12885450816)) (node (lf 101715094462613) (lf 140200551866527) (lf 3285391) (lf 101715094462613)) (node (lf 106113677893785) (lf 15906611405) (lf 3539287) (lf 106113677893785)) (node (lf 1053944579064422562) (lf 15101304989) (lf 109961632350236) (lf 1053944579064422562)))) (node (node (node (lf 1089541) (lf 16040452263) (lf 123710025212113) (lf 123156577386536)) (node (lf 82814444134824463330082835) (lf 103366643761306) (lf 9372026984762365821102) (lf 15436636262)) (node (lf 120409073885339) (lf 869299194305052832) (lf 3293463) (lf 120409073885339)) (node (lf 6778363941) (lf 8855378520966094717072) (lf 3383707) (lf 6778363941))) (node (node (lf 581639) (lf 106114751766673) (lf 1892455) (lf 126455380754476)) (node (lf 86321931657349) (lf 12685107373) (lf 8523833403) (lf 819279)) (node (lf 8117414157133615890572) (lf 98531217785703672605851654) (lf 3424565) (lf 8117414157133615890572)) (node (lf 127005875298467) (lf 118761685827734) (lf 819207) (lf 127005875298467))) (node (node (lf 1155085) (lf 169328146415636) (lf 827465) (lf 105565599039546)) (node (lf 100615985504407) (lf 106115691405495) (lf 140203706269886) (lf 131955757547606)) (node (lf 1318945) (lf 1794253) (lf 3342663) (lf 1318945)) (node (lf 32438747504683) (lf 14967070875) (lf 10201194520) (lf 32438747504683))) (node (node (lf 1433759) (lf 106115288719529) (lf 16175177901) (lf 13893107776)) (node (lf 119309428007061) (lf 9371806279240076607646) (lf 3449251) (lf 119309428007061)) (node (lf 123708011454621) (lf 647239) (lf 3318163) (lf 123708011454621)) (node (lf 90673421238059478307602444) (lf 105784551419033653416149022) (lf 123155772080156) (lf 90673421238059478307602444)))) (node (node (node (lf 11074084997) (lf 35737416622125) (lf 123709622460577) (lf 139649252048936)) (node (lf 84672462880915) (lf 35738222026797) (lf 132507191877809) (lf 17047249022)) (node (lf 981871590655615122) (lf 581699) (lf 3490073) (lf 981871590655615122)) (node (lf 94569074278532) (lf 1531274456545771540) (lf 11274616839) (lf 94569074278532))) (node (node (lf 1630343) (lf 132504104607913) (lf 15973802182) (lf 105565330604086)) (node (lf 85772108734596) (lf 12684992669) (lf 1941693) (lf 16107823216)) (node (lf 6375858207) (lf 8486466157489704943750) (lf 3359031) (lf 6375858207)) (node (lf 1384489) (lf 123709622509721) (lf 16107044871) (lf 1384489))) (node (node (lf 9887797112474236461060) (lf 1396149973036711974) (lf 925737) (lf 13893058618)) (node (lf 118209782210711) (lf 106115691372719) (lf 925793) (lf 131956428636256)) (node (lf 35736342732825) (lf 1053962173398220994) (lf 3342667) (lf 35736342732825)) (node (lf 102815948431523) (lf 53332555767837) (lf 131951596797976) (lf 102815948431523))) (node (node (lf 1140957193) (lf 105565532897432) (lf 1957999) (lf 12885721152)) (node (lf 7969822190145161576584) (lf 4362592289) (lf 3211529) (lf 7969822190145161576584)) (node (lf 123708011454609) (lf 1695943) (lf 3211631) (lf 123708011454609)) (node (lf 8707709976289488437388) (lf 140202833862871) (lf 139648446742556) (lf 8707709976289488437388))))))
set_option maxRecDepth 524288 in
private def p2218846 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142e285806e8a3314642a5858289d313a4000480188b2117c3724739851614cc2a3c5970a8d023604687388fff037413747fd87f613522c3c38d077a10822bfc5970b0d156611d822900f5077e0ef829086ab0d5424085590b2215fa3fdc3d309a912ce25982548ff300ec01e82748fef123425347f5856a1fce0f082908fe3121426947e588ca134a287c2b10fca0b74158850f0f1d1fbe24484a48a5301bc282858f0a511fb6039807105ed1fae24784d28b030e041be842687730ce41dc450b8b02142a387c23902e61c3a3f4c33306991f6e1ea82928e1f0e4438747d58faa1f6a198c32506611f9e15787e585ba0c5a3f1c48909511f8613e831a8fbf0ce41d947dd87320e7a3adc26f04da035c3ad47db895212ac1b7846506bd1f6604c802901790da61b4836506911f5e17082df00f51f4e3e9846108a2186a3eac325064e0d223e9c60d08a61aaa39ac23d0e691f4617882f300f51f3e1c784268f9b0e0c1be84a88f970e641d647c98366124c22047c788d207a23e2c1b3091611023e1c2410f83013c0e947bf89121102273c58f09ce00023dec2c304bd1eee244843e8e6f09dc39b47b984620c4a3dbc2550e2a0e7a033c37100cd157e2af83548f6b02bc3d9c0ed0a6a09523d8c247053a09523d7c24504c51eb605780ec8f5701441a74521895a0e7a276c0c9018a13b2259c4b3073d08de0668260844f08dc113807a89f713ec29045078a0e01ba3d4c53501d91e9616183188f4308240f54799836a09b22adc55b06a91e4e27086ec8827104c07443a381620f7c1d1479186561c921d1c32b07451e0606d826e8ed702bc1d04713857a05bc262870986e604da37dc387047e12aa078c0f1039917ce1e1876a8abb06b413644ef86aa13bc2ae451f8af2147a2f7c16b0e2517b6057825a8ad3165c2b441a185ae0a4a0cec19d000e06822a4c179047a09f418c42d580de0b5428585810a91178e0a3859d811a01ea1a3c5ef0f2217dc38483bd0be617b42ce85e30f4a0d1c19f87a10f461e622f1c7910bee1c243c085ff09b213742fe85eb0bf20e342f685f30df6167422c84490bc617ec2c6823f095212ac245847506be1e4c38584248f2717cc2ce83fd083601ec027809300da009c012834d087a07423c0c7910bee17cc2ce85f908aa116422485fd0bc617ec1c6878109121bdc26984d102a601ea384c7990f2217dc2f985ed0b3a0e3438487930bd613742ff87a70df61084214840307f608341af847509451e9e24287a28f2717cc2f6859d047e1e3c2f1816d08a610a42fd86fb08de120c2514709895212ac23287930be617b42ce848b091217fc26e85eb0df6108421481470e111e663cc85fc8f4b1e4c3d0843e8f4711bc25147a18906123c2fe84d90bfd1e7e1fc83b28f3b035c03d479b87f61342116c22d00f51e463cc87910bf91e6622a85f88f2f06d422247918f22138c2f54795867210fa3c8c79109b617fa3c8c79109121e4e2fd84490bf11e4626985f30b3a0b94173807b0f1e12a41c885ef8bf2115c2f7478f848608bc03d478d872201ea3c5c393084d1e2617184d4841b0234106807a8f0f091c14e8252892f119424b821904260a42206c14d07ae10323c2c39907551e0e25b82888f03123411684a88eff085c10681d28efb0b34130477b82fa0c6a293c1dd0a4d1de6166828a8eef0ce41dd452785d20a4227cc4f90a4d0bbe17682ef00f51dd61ff84d48ee70b34342473b85b21cea3b8c1dd05b20a423b7c1410e9f0a4c14b81450e9d1db624684d28ed70e14214476987de05c43b3c38d078610a23b2c4e309c21b7a3b1c2a7053a188a3b0c3150ebf0b94173807a8ebb074c0c581d48eb706c403d47598e2a0e823abc2b905251d56175826e8ea708b40e9475185860a4a3a7c21100f5153e2a7825a8b1b08d42c6474d8912134a3a5c14709a91d2619c83b68e8f0b8c1374745848a095a3a1c2e309a51d0600a873f864a0c9c1a7473d848a097a39dc2db00f51cde0d887368e73082c0a2807a8e6f0b7c1354585845606c40e945318b0a14c239ac22b00f51cce0ea81d30316067a398c2dd0525145e16e84d489e313c428b472f86a20d3c1b183308e5b0e34255458d88ee12aa29bc3390889148e2c885228a5f14dc2c6852e8e571cac11882350d051cae312823f0c71153e37a854e8e530f7c1d1468b8d160052393c38d06a11c961cc83a08cb319642d380148e470f0c0be80fe8e4308fc252471f847e12a228ac58f0a291c760a6811e8a7f03a429f85970a351c6e16686428a8b13ec2a245958b2e165238cc149013a038238bc14b07b114f627d853c8b2703ac29ac5350b26147238ac5650a751c4e0bd807a8df30b8c37c45878b0e12d2388c06f008a14142c784fc8a1f043c14944f580de13d4287415582060552387c06101251c360cb82528e1705b4384c17f00f51be613e82e7047e01ec02586f88acb13e42b241fd83fe07f40c681ee8e0f0e4c212470589a21224355870388921aa2380c5970a7d13b6000806f09d2164428344eb800213b4275457d8b0a15f237fc24504a91bf617182eb0581158e2c985628df70f941f5835e8df3074c0ea818b037913de27b85368def0e4c12084a88deb164c29a46f382ea059c03d46f18892116435581b50c191bbe0da81d2889f1bbc371844f0dc91bbe22a84490dd1) (ReplayFast.packedGroup 6 0x188c2c5870b032e0f94378876f07ba173433183f507fa02a4330807b04b60e640278533012615a4036802709d51dee13e82bb04621dea420c8250e9a1e3c172878c907f124c17284d28d271a4c41ec4490cd120ee22c86048d2720dc271866509c21374335838d0d2520e613d86ee906f115c32d451389c219aa279c51309e520d60da827b04d91a4e32f866d09121e9c26884a307f61a4a419c489104d20ae0b9882a9063120c3ca482f89061292416c333102520ae0b2807a90531d7c26947fb871a12a23f8c7fb0cb61fc432b84e109c619ac332838d0cce11643b1858d0c091fee22b86668fe320ac414829b0fe21fec11f860508b2199a414c29b0cbe169c25e88290cd6199c22484590cd2181411f87c50f1a19b426d86650e160f7418b831b02a609dc17b478d8fc620943c647fb898a1fec255482b8cd620a622a86668fe31fc414d87a708de19b426284ab09ba136c32b866504720fbc31182ad0bd11fc632f85a7071a0e4433284db09c619b432b875f0fe11fee32f85a7070e0e341c8858b0cca136c336875f0ff51f860b787e0841b0b8c18a8313102e083205fc3d30ff602fc268482787fe1342412c48909a2054c269482382220f62410c24504a5207e11a84a48b27033412280af0b26189a40ec1c101d5206e0a880e0815b029c05684e8903302a40af87a98f52096a40bc14304dd205602081d28a7f066c03281ff03f2119c0f74505836e09d2281c53f0b21017e282850300bd204e1cc83a89023091405784130c4d02fe1728494817302e400280be901f05cc11e831a901b02bc2d0480b8afe14ca404c3ab0a3603a2403c16101d1063e107818e8333066412b480580360074402411382260a4a286c2370a1a1eaa0c7c18f03d108b6120822c900b1d6412b47f3871a0d4a3f4c4230852100c40247d581520a9412a479d84f21f5c136826f03721e72126c24d049e13a23e6c2eb0fe1150e24884d28a1b14342a1477d8dc21abc36c876f871a0ef421447678d4e0ce436842cb8496032416546b3890a13422afc4ad097212ec1b0855e85970b2c130405b8d66016a3adc57708ea1a0a37cc38908491a7e23b847b0c831afc009800900220052294c6e50d7211d400980090c81142623b86e487bb0e3421243ad848e189a1cfc3ad073e0f461e88361873e0d841d043d189de15cc1f14109873604241ee83ad07a10f2e190831d07410eb61cd83cb073d0dfe05787b082c714a40b1422787420cb427440c38c220024009801106fd017615d822680b700241d64059832a17b429c85310a7601640fb81f300ba016c061422786360c54170822689d71fa41d440c3815e091c0ec81d703b6156c2af84eb09ea0e7408380c30a1115de33b85768d37057c2fe4697806600c4075469388ea162a347c0c101d5191e04c80e28af3191c0098009002215e228dc5690a351a3605583df073d1a2e268821909a914462798511063d104e06683990a6614ec2b4851f0aca1eac209839e8b1700242c546878296054c1ec46718576150623b84c4818b150412b4097873a031404b4059844601640fb46598c5a18e423a85d38012174a320c0110aa515de0098011001215da313c0af04a9182e06085848ba70044009835e8b6b015c0fb458b8026004432c43ad8026162a155c2370f560b0c1fa84d48543150c28683ac853f0a842f2829f0bd10a8615082ab0c4516be247843e8b5b1b6c22c86168b570e4c2144311872612aa157c2d7055e09e4188822701ae09ba2d1c7f300211686122859104aa150637a854085330bac14c459b8b1e0a4a2cbc2eb0521164612282608b1f046c1ad458b802215c203cc2e50df101d603a8078802b170400a45898b6a163a2bdc59b0b1515e62d285888aef16ac2bd45718b5e1a2a2b6c5b30af115562de85768aa716e42b8454b8b8a15b21bfc5a10aa90d7e2d18552867f16b42a54327807e0c9a19ec37f067d0cee1bf833a866f0dfc19e431f86ee0c7c19b401380260d7a004c00906bd0046008835e802b1a6c00a458f8d1e00522c5c5d30029162632080148af719c400a45798d1a00522bbc697002915c634980148adb1a7c00a45558c1600522a9c6270029152e343801486b70d6c00a4327864e0052192c325002900062a580008a03152c280406f8aee01ba295c5770aa90c8e2c583228a27162c29545118b16154a274c59109d114162c785048a1315e4284450d8af215b21e8c59707a1025e2cb8096896b162425a43238af60c8a1e8c57107a1025e28880968a13144c04b406f8a1a01ba282c50500dd13ce284806e800313cc000473f84f61d6a276c7cd0fa90dee01984ec86ab0dec1aa44978706125a03cc0790edd1cbe39f872e8e2300c4388471387e21c4a378c17d0ecd1616125877c885b09dc2c241ab88ae1bc201ac03503550c8e191842c89030dec24043f786f20fda022c03100890cde01b833681a700cc06940d180660342106c3830419178e1c085e280a700e40294055807201521cbc37d072d0e561be839481c700ec07140e580760392070c03b01c106ee01e81ba892b0e0c24a41bd807a06f2197c325065d103e1c0840e88170e04205433f864e0cfa19dc327067512661c18498867b0c9c19e47c784261f1a206c38108191c6601d8718900b0e3c03d480385c60c623d5c399019a0eaa2c1c3390f55)) (q (ReplayFast.packedGroup 6 0x88619c8726843f112422c84570d5620d430641a784be09840d481a706f5020e3d480e90606032c0418221043e1c42052c0a5012a03a2361c3990d860dfa233c467052d231e05485a088f311e425548c5805a0c92308c4770c2115e623a85788e07114438148c386521c9243dc05107861c9a330c1b504e90d2e1de8336807300e41a544f18a5a13c4068403181620aa437f4019806200621b3c36506ce1312110c2a70441174613b8660803301fc00c45838782160a1e7c17b079d144615c85d0806f00dc288424d849a098242ec15f015603a202fc4ad00bd1f3e1f3839e8de3091431346898022002443d461187de0afc262454f831200d2290c4a9095611bc24c43e3869a0ef419e43d1845a0f440d881ce87a308b4378807a879f0f0c3e7439d87321842086c3cf073a043206ec0dd0769017e1e885208033006402f439b88ea1312110c221032a153c181410b87360e7408543cd86c20f341f145d187d22172190c4ff00890c76190831d0d121dac2e84759822e0fa41ec4187830e00d20ccc05101f502ce059832d0eb202cc0cc4541857e1502460c46f00b522fe05886fe8003000418f48bd832e096a3c3c2470f0d202e22486da8f0f202c3c344b38dea158c25948a187e2152a0f9c2a703e500e601c88a091770aa42f248b987be02c43ee48b787ba199a2d8c5b10cfa136c34245b189c61374370452b8a5614b2288c3770a2100ce01980370f9616c2174c1b905d209d245ac01f005a0d32459c549107922c62a4840988121352454c009002622a23f1c3910fc51026204807a915f090c2554661836a19840e948ad82f205a403d48ab880a1342454c0110af5229e00480110026154a41ec27b1079229625188a38122129241ec83d0f1e1cfa450c04d00f5227e1fc854a913b1384374489b89c21b3244cc4e10dad225644a82a9053a17a244bc4550db5225632b82a50bd5224e26f8682902f0af440b4891845a1e32447c8890dca223622b86ac91170bac13a488988ba1154354488789c61a122b6c0090022004c2b64589802200240098588910b118422c86a89107004400980090aa922061c6887e8fbf0ef43ef487f8912128a43ec7bb100121ee009833e8eb71a0c237875a90f311d41c384a290ef138c370487588b21b9a439c78f09aa134c2048871891a01ea106c20d0e852196087840a90931b841f785fe9037206c1d9437d86fa21c239ac37d0e69210e1be88428b3b0df42ce466386fa198a330c37d0cc121061be8848902f0df440b458b86fa162a3c6c37d0f1920ae1be882a8faf0df4420479d86fa1e72116c37d045901761be805c80130df4004401186fa00422d1c37d0b45004e1be8012855f0df415747d186fa1f5a046c37d01191e3e1be87d085df0df4177475f86fa1d7a287c37d0a1d1cfe1be873e8ab30df42ac476186fa1e3a2f7c37d0bdd1c2e1be870a8e9f0df43a7473b86fa1d8238ac37d0e7501e61be807880f70df403d46f386fa1bca361c71506570cac3b546bf86520d322abc2ad0dfd000600085568d730acc1494677819a2032308c3350751166e2cd829286fb21cc1be438387de0ae42624381849621921bec37d08b21ae21bec6110d7e0df41c183810e3e19da1c0c4dd07021b0a0f9c221032a07ca439c38109b21b0a438c2b1101e1cec424486f90021872436c13d01d1141636480af0bb506de003800f01de02ea079c1b7001e141413680f301c5184e30984590d9121ae29a80e889cf139c27e4869848a08da433c131026a021c0344865859a097a431c2dd05210a5616c829490c312a41b384a490bf115c321485d822e04ca3d0c46f0989079616c81e5052107ae0f587a104220c5a42dc4490ca1216608b829290af119c148457988de15e2427c3ff077e108a40cc48d094911c60f08471090611aa402c3df01620e643db439f822e0f62053c3cb073d025e05380968237002c08d4059855a01621cfc379073d02fe1ae80be8fd302cc40245818b021fa2084c4bb0211205e13b884e8a7f001c29f47d58552206234fc2f3102d093e12387d4812f093c04b46598c5a196203ac07100e918b6239869e8a13142431a45d38c5a174a19ec03f06790cde01f83368a971b0c004854a818b091405780c504c5215611b85450969214e1e9840e906f0a7416285a08a971b0c00980110a95166e16c8297031a07a208dc11b001e00141ae859b106e0a5a428c2d704d914de0da8536909f212440787d6867700fc19d484d83620ba4136484b87e213123dcc2bb0f7121261898315045620aa423c1af0881211606e83ba90870c6c18982e5105520ee1ac883a907b00ec01e82708d27073c00f81d2813b0274349483b86ba0fca1b5c36b066120de10881e890530b5c189481d834620523fdc2e50ed91fc623284988de3013c0ea46938292038a010c02106610e8e37386af07461b3a2cec1410b39111e19c84468cc7000c00f802501261d7a1c0c3830702134232fc81d04c5169e171831287bb0f7441e44eb88ea12aa1eec6930cae20ec1ee866509be19ac11f84db0cda197c2d384eb106d198613e823d04561f5c03d827381ae09ca2c5c23f04ee06d437787c300a21f5c18c82730286060a275c7e309120e4441443dd8d26195c41d81230cbe169c22b844908aa196c334866b0fe20e3411f872d0ff6163423a846f0916) (ReplayFast.packedGroup 6 0x2bc1f6803309aa134c1fa84e10dd2047c335837f0a6615a440983330f2e21ba08fc3f507320be4073811f0182027440487570d3502ce019844904a100ce1f684e3058e00cc22586dd09121d3426882eb07ea0bf41bf839d0a6500ce09783ed0732138c05782c70076039c225815b00fa00cc1bf82470d86017e299853b016615a42b28377063a1c94217845908661e1c2af805f0a0201143ea4033858e04bc225803305d6056c24d803b01ce0f7433485e909120fbc0ba84d10b560fec1e2888108ea0b520adc343007a1efc2de4033889604bc24d80af07da00cc27182c70076006417c80e70ff21354438874d035a0fd403e86950d76057c0ad85fb0c2218dc0cb85ed0a6614ec2a385690aca0bec3c28669018220d2225c449025f138c36d849b058e112c09785b90dc61e3c244839309a20fec0fb84a288970fb405782c7007610dc19e85b906860e4c09782eb0cce0dfc29d85650e4a114419484530d520d340278618825f0b1c2dc8343072601c424d83ed09c600ec17c80e70ffa134c0d681f7090a055c0af886d114e17e404e864707d604ba1f6c03b1132138c01d86d10b660b1c1a186d30892116436a861509121bda1cec7bb0ad220b2163c03b00320e7427082c6873b00ec00c839d0cee1694327844908ae116409f86430c0620943e48890873b00ec00c864b0de214cc1ce870109c21cf436b81a308921efc36a43cd86661afa1cec6d30cee193a01dc03b0eca00ec1ff888f0fbe113a128c4e10dc900ee01d84e30db6094424484570f2a1a9a128c4e30076233a021c07b05de1db201dc49b074a006426e841107fe20cc41384d505fe12340a780c1007601ec05785a100860f3417584490cd20dfc29d851f10ba03a4128815707390f3600c80af0b42216a021c3ff10660bfc06084d50d66193c17580430cce217429a837e873b0fbc3834043904e12341ff85f90b721bcc43980430e0e0f9c453413f827e1b521a5c391095502363fe87eb0c81022e046808b03a50d0e3c7887085ff0bfc1dd4083865a020a17fc34b07690bf6271866485f7091c02f82890516075c28585250ae6042c1e687b680bf12e425d805e85ab11bc0fb80130012004419384490f761552163c6530cee1b5a14cc21905e9089e12282470c7908861fa850c840b162423786de83ef14a423786e48357051417a413f8cee194209ec2eb04d902b6056822680870fb437c401985f6137409f86e70442195427181ab09ba04fc11086550dce0b0c236801905fa1384376847708de11d431d80430a95006626e813f097e11b411084e30dc21954057820507320e9409e86e70d820b0c07385ff053219b4163837f0a7614e428f85650a620bfc17e84e10f5a1dac1b086ed003210cc30881f70c750a6642c82930522215c04e854b04ea11ec0c74221840a033428d4195848e1eda021c197079217b4021853b0c3e147c42e84490329081609f84dd0db20b0c110820505360aa4153829d0bfe18ec33687f510b2152c23d884a840b04fc26e86e709c61b840d584bd053107ce27086110dd906ae09f84dd015e0be416180e70dc207cc26283db109212cc0af84e10a3a06ac37641f3827e137405782f9058607cc2ff815f09c21bb410285ed06fe065c33682b70c750816073853b0a3e06ae07480c1035507ce05784dd027e0b0c1c1866d06fe14ec28f82ff08b21124074861f032b1bac0608660808702bc26e813f0d3a1b042e1819500b207cc2f687d5040a14ec021851f05a906ae4368275071a06ac373429989ba04fc14c84e10dda11bc44f86e70b0e0c4622b86ae853311d43c94221827e137436c86550dce21dc26e813f058a19b4161822105360aa41538751052217fc31d81e10706045c23d854a84430914057813f09ba0bfc27087b30dda010422b84490d5e1bac1de8220827f0bfc09f41cb8a661c042b482aa827f0bec4688399015e0b0c17c80e7119a138c27088d509aa134c1fa8809018206b43b2811f0cd60dfc12385330a761ecc2b485650082204c392833306860ca446986ac823f100c3fe83a5027e1d54445833d0dd20a0c0e581b1092a0d64234846505320e0c08f800506621b94469844b0d5906b626a874d035a0fec46741ad81ce0be41d280af073213541fa8809018220d43a684d3090a06b433286dd0b120dfc23a853310da15a41c3839d0d4d06b63a687f904de09d44388283035a071c18884750a52002400884490aa920d626984d511161fe446b83d7106a0a4a46bc7550506222c0e384d3090a135446b886d11b2102c2c4814d06ce20d614c82b710692366188887091af11dc41a84bf0b2d235616186530e9a1944224864e91a70d3420c834e91a3234416184e10dae1d3436a84490da5234627182c30eea1d943a688cf90161b72436c26f04ea0a0c0e384aa8a5f0a0c137451b85f602bc37882ff10d511e62348213092904961ef812485ab04e416a423b871608ec23c41f3832a07cc29785ec86ef0de41bb4033874a00cc28d8696827f19841418754827b04fc09e4139827221b209ec139027a2022466c0af0de2232e066886a919314cc2b487aa86ef0ddc40986b490e31354269840310e104be031812e86f708b41bd471d87ae1c7241ac469031d1c9e1fa87aa84a317fc2fb85fd0bf620cc2fa41d984a207643c1437b809e024a130c3e509d9))) (q (q (ReplayFast.packedGroup 6 0xe3432884ab08de11d444183e500ee055c3d68041042e0f8c3f94077805a1b741c6876f084a1c9c36a404982e61b2c2ee80190d020124227829b005a1b742de823f040e0c6c1b6870b0bf60b641d440498dc6177400c8681005a1b742de84570d56113c11f838d09560cd42c6871f08ea11bc29d88830a3e0f94024807706321dbc161813e80ef055c38587ad00821dfa024c23f005a1b742de81f3080e12643e88077085a15741e88049033d0cd62ee80190d0200b436e85bd0de20eb4328866905ae21343858318805b00b426f86e8855f22b4157428385060a040fac2d70521077622c861a805b00b40b9c61b08b21b8a045c2b100ae05cc41587150669015e18a831b04861c52016c4e30d0210442de823f005a0a6c03c86ab011619a402b85fb055a18dc338847710760d2c25287710086126202bc5bd09c61a04016829b047e022c33480790d560df402b83170a1e101c38a408b89c61a04016823f054a0a8c2fd86370a8211dc1f483f1094a220c24283ae80f3115c371407584fa05e202bc4e30d0209f4016823f08220c2402b836500ea19a415186370a8211dc1f483f1094a121c441407589c61a04016829b047e216414881e50426218444140578b7a138c340802d053608fc41585fb055a0a9431b866908ee0d2c03a807a805b00b4328824509c61a0411f86e30d7616f426d86eb00f2177404582bd05660aec2fd86690c6e02a40b0824f032e00cc09a87b30a72115c36a80c90a621aac3fd818300ae0c1c21941838ebe102202bc1bf00fa01c41c8834b06f611b423a805700da07d400b81d70e21022e03c85dd09b61bac0168651048a138c340823f0dc616f4045831705860b74173875f0cd2060c2fd80a902c2093c3d9853300821c0439e845703461aac0e8839106960dec331858d08ea01b20c1c5bd0dd608fc18b875f00fa0b7433482e7058609140df86bb0b761b2c22b8627101a1aac29985390192013c1c8834b06f61c04298870f08da015c39e8637032e07d40eb81dc8117022c03c84db0dd6138c34084110b7a0c2421981830bf61db4415418382461d2c0c1443382ae01e42ee84db0dd600b432884e30d0208fc0b9808f0bf602a401986d509a61354242840509d6220a045c0790bba136c375802d0ca2138c340823f0b7a210c189831b0bf60b0c3af80a90dfe14cc380873d0346022a03cc4e30d0208fc13e84db0dd616f403c83190eda22b220bc2bd0fc100b601683ed8dc60ec622b86aa805b1044271868104ee0fb426d86eb047e200c2d382e30d3e15742de83d1057a1ee40c1819f09aa013c1c8802d116a0d4c1d8833c880f0e4403984a90fe20d2a1f6c4e30d020fb417183ae87db138c34088b3075d0f3e1598828875f136c37543a9854a19a21cec45908ae186c43d86aa86cb01cc03b8182812f041c04b43218192056407440bf87fe16f40be83cf109e109c3af80bf06ca0c844414383847e186a1b6c17706350cd6117831284c70c6c18a82e10e69081e1898315045e1c2a0eec4f30a9d061e0ee8132827300dc1d7400187560ea4063800081df0ecc3cf84050b6101be07b80ef076d009e013836d0661006e06680af048a15842b387010ad214f427d886904c61f2c12b80eb01d204e4103865f00360204388806f066a14b40c3437f848e12dc2bf40d581aa0eda0bcc31b062605e438a437785720b74398885910ca1352190c4d50a86105c2c0431d819a231a180c2a7117907060668836830f07040c342538536094c12d82470152195c15c85ea80870bbc02184d5029a0a4a10bc4a909560dac003802d03a2085c0de42fd859a168217dc5330ad2204a16ac29108f2134a15ac39109510a5612381970546094a0eec2b51056077414a428f851e08440f342c786ae0d7423e429d87f60f94383426d8aaa08ee224855281c7050c07141f3847e200c0bf83428317062c13641ad82f622b42d8415b80e608cc29f413590d61bfa097c0c10b4102ce0cb88208067232c37f401989ba006401984e3054e18ec15485ff03e61b8200cc03305f200640598894823f101c41140ad815a0c82059c4e1003200cc05984e3053a1992059c7630c220a743354019803200cc14d82eb0ff2047c097813509c202ca09ac52705d60a4c26a83d7029a1c7403d823b0b4500660198301003200cc08f82a909c617da059c2a90bf900662708033023e006415485e70bfa02cc0578502825f0a9c45d411f8066138c270812f023e1b7c23b854107e20fa42c481e1090a11aa08fc383023e18b2097c12f054e18ca097c383023e0a9c04140b3818203342fa88330165047e1fd87ce81670ffc17f4087826a021c09840838c5a1964237863880bf0334281403b880a0ed2019c4dd00661b9c22c861f0f26137401984e30dc21b9c22b86af071a006402f85ff02be02bc36080830b1a18ec0cb85ed0a7613dc28f85650aa2112437585370075020e01984dd015e006417c80e70caa09fc37882450a6613dc3d987010aa2010439e8303034608740e9405f8dc21b9c2e283ef0c2218ec0cb85ed0a6615a422c844908ae187c37586af0f8a0e3437984250efa0fd433b88130caa0ccc3cb403b8db2020c392403380661d94019803b058e02bc1f682510732138c07380b305d6223c1a0811f00fa144c1bf824700bd047e3c784e10b8102ce059803b058e) (ReplayFast.packedGroup 6 0x105c289817907c6193228cc24306260b7c279442d856601d21f1c27d07c61a9c228844308f2012c17743e3847e09f402883e3085a101c279851785de0c620bcc27d047e105c2fb81790a261b843638245117e14641598665059a145a28cc23f04fa0c4c161851682f30a6c15281790cc9145e299870104be068c0e980510d4e115c36d45138db6115c224837d0d4d143e15688bc8a0309e440142af837e16b2121c279062a0c6c12182ee84c703342c2403d8cd60abc01e40038006098a27dc003102d07ce00181f2827f000c09f408b8006022a02bc00300ad01d600180748307000c0c141ad800606b2021c003008513de00188c482f3000c0bc437b80060dea1e8c00307a113ce00188ac841b000c10644eb800622c2221c0030885135e00187348977000c2ce44b3800621021f1c00307c50ec600183b0893f000c415437d80060df21b6c00306d908b6001822c80bb000c02e43778006163a192c00306490d6e001835a86df000c3a042ef80061f4216ac0030f1d084e00182ee83bf000c3af41b780061cfa0c3c0030ec104f600185e28227000c385408d80061d3a03dc0030e7501be001871480cb000c03d403d8d9a1a0c16e813d011a17f400182dd02261f9403281b7030e1b9423e803d06e6218c16a87c708ae084c00386ad10560a7418a813700de02ea0dbc36f07d219020c3c00305ba1f941bb847d02ee0dcc1b38315062e04dc214842501ee100c39a828080cb000c0ef862d002a045c1f48065030d023634182dd027a194c091808d055a18e428484b30dae116430e872b0f72127c1ef86df0ee206da046c12305ba22fc29d856509661b5c45c86df02e6023423d812e89670b7428b812f080a18b2157c66b05661a0a09ec68305661a0c42b81a1027a07c43c483d70cb106de001870b0fcd04f600181a10b2e215c0c7888b027a0274428851705aa134c097840507da12f43e3882b0c8206dc384413d800609e409e88570b2e063c10782ae893f1af42df827d0bbe02ac00d87dc893302a44034495803215c21dbc81b076d124e1fa84cc886f123417284d6880f10dc203402d905e00b216ac43705a9123e3df802c811b0234016448b907200b2244c4370a41120e330802c8903211c01644798f3200b2174c2e9005911c63f1802c889f1fac016444b90fe00b2223c881005911162c1802c88871744016444190fa00b2079c0f300590ee61dc802c887f14dc016443d88e200b2219c77700591026223802c87db20fc01643e38b1600b21d8c78d00590ebe3ca802c875320c4016439d8e9a00b21c1c82500590df63eb802c86db1e7401643658ece00b21a1c7ef00590cf62d7802c86731f1401643378f9200b219ac79700590c7e3dd802c85ff1d2401641b9837200b20d9c1b300590bae21e802c835f06bc016429d867200b2136c48b005908d6249802c8453123c016421f890600b20dac1b5005906ee21b81ba837b10dc0de4217888600b2103c441005907ee222802c83bb10fc0164173886e113a068c489005902fe21b8336807f1bbc016403d85ba134a006c3990017091415480b10f6d000e001800b001a00fc01e844504d9025605781970e8901e618b831504620a0203bc2a5117d00d618f852b006901260f781fa805b01dc3408049005a1b7403c86370ef605ca03cc0790d9602c42fd80a1005a1b7402480770d0205f43718095077e0af41f78713098a108c1fc888308de02fa04ac6e300f21b2c05885fb014200b436e804900ee1a040be82bd07de1c4c0988137012a0f0c1d84095805a1b7402480770d0205f42de8429084602241eb814d00f6220c20782e50a8501e601686dd0dc6012403c833d073a113a03cc049005a1b741df86e300ee1a040be80bf00f2081c01686dd009201dc340817d0b7a10043b0831904fa077203cc6e3017e01e4263849b009200b436e83bf074a01dc34085bd042e0fd42008761012a01cc1c98520812b0b0c371819700ee1a0402480e70b7a1f4438a807b0ca2089c33482010e8a0a8c25b85330b42151c2ca828b0512133404a813b03b6120428c80d0842f00b436e804900ee1a040be8207884e0e3419b839c80f3012401686dd077e01dc34085bd0dd60ffc3ba80790ebd02fe024802d0dba0efc03b86810dd2136437580bf076107ce13e82b302f20c5411e8714825f134c26a812f0f8e0a42097c00f0e3a0a4a03cc17b0f1501de03b889d005a1b7415386cb09ba1bac03c81f30bf602c410b8651040e1dd41ff82ff058604ba10bc02d0dba01242de834305d61f340bd829d11060fac2f9821f0dc5081e19e802d0dba081c02441f3809200b436e876907d901e60f9889d09ba00b436e80790d561bac03b81f105f201243b4838d058213141f583e50f4e220a0f9c89d009200b436e85bd08de11d4441813f09ba1baa09fc3e507f61e6c246849d0bde109203bc89d09ba1bac31b802d0dba11dc02485bd00ee17bc09f81f309560e3419b8207873a1b8a0f9c049005a1b742de82350ab2127c3e984030786109a09fc4a5094608d41c687d280ef08a440c40498d960fb409f80770bba006434080af00921b8c22786710c6e065c3a2865104ee077209fc02d0dba177400c86810dc612f4227845907061cb203bc44f0bba14ec28f85330ad200b436e80190d020124371845908ae186c3558277047e)) (q (ReplayFast.packedGroup 6 0x1b9c04584c50d9e11d42a5829508ae14cc3578569070a03d42f080190d0a13ec09f83e70caa1c9c3be40f582e20f0c1f7408781160d4c15c84c508ea152c08b811b010e21641cf829702a6063c108822d00ca07a41c78175000e06341f780bb01ee03d40e6408b86a6150431d88750c3e13b404582b90736152a045c3530c7613b415c802b022e131434287570412022c043830902561442276c6e70cda091c151802b0d0a0af427d823f0d9e195420b85e108ae204437884490d5e1b642998339053a07ec380849f03461ef418b435387d22282015c02b0f25043e26b823d021e0d0a198c38506a501ce0d9875280571b9c43a861f09c61b3c00c85e108ae1abc1e1838500a20d4c03983ef007e08941f284ed066208b4015815101f501ce0b58073045a0194200c4a9089209b202dc4011136138c02d84dd0d9d016e02d86128803112436442db82ea01920b2c16505b60c5a02dc39d02f20e0c17a8401045a016a203c241080d146611f84ec8a270bbc0bf80028a170cec0ee4507877a0fe227ac16d02fe0192277c4751181121e1c2835080b708cc1c7806500b6121c23784a4899f04fc18b4471871e0e4c28b43e7827e0f9c1fe4467855e1352223c04f03a110061b284cf045a12a2043c117010d0da61f282250485058e06d827902fa03fc02682ef0f0100861c283bd053a044c20c83ef06a20da4010411382fe05b42004081848e095429987010596104c11b88cd0b260b2404081628037044c00d41a78226069a221c1130abd058e089816280b3044c02c4433822613ba214c11309e9109e089850a884b044c28344238226156a210c1130e210dce11983ee848713742bb416982d2090a095c12b00460dcc05d811b08ce004220fc5c90032189220ec16d00c9106e1c4817f007d106614e83bd069110461c781de881b0fec04783f888170abc3594403844a13121b1c38509550d3e1a8834f06c60022200c065030e09b4254437b878605f41f7408d84fa02320b4c27902d106b6038837a81ab0f0406a400384ee000a059c2a7016501ce03981ac878f10441e343f388220fca1cac41107290ffe208840a807f109c01f43fd884a00fa1fdc423007d0fe6210803e87df10a401f417b82f600fa0bfc17f007d059e0b3803e82d705ac01f416d82da00fa1f5c3f9007d0f9e1f3803e87cb0f9401f417d82fa00fa1e7c41b007d0efe1df803e877b0ef401f43c3878600fa1d8c419007d0e4e20f803e871f0e4c01f438d883a00fa1c4c38f007d0e161c6803e86f3100401f4365880600fa17ec3fd007d0bd61fd803e855f0ffc01f4233871200fa112c3eb007d087e1c2803e82e305c401f417582ea00fa0bbc3ef007d04fe0bb803e8227044c30784590d6d04d610f87a28227044c01f813f02690826159823f00e904fe089803f044a08cc35084df0d7a0df426d86c0826b138c33a4113827e044c26e8674822704fc11986a106f208242eb81350c8a044c12283bd0d6a1ac406680af0a1a0e6416182cd1012136432e81570d7a0acc130c23f062d04d611986a1044a08141574113827e08242eb82330d42191408984d90d7a0e3411f82610851044e122822502ae05b4089817709ae06cc2f880a90d620bd409a82ad054a18ac3b8865c826b08cc3508225026a233406082ff0d690bd60ab829b061a20543d942af89b21af2104c22504661a841e1805104fa05f43bd82090c8a1c8c08081f30c560304050865d05460bf2138c29d03f504fe11986a10d621b0411286b704e219d400c85d70786014427086bd088e1fcc237813f08ea00241b5427184661a84360822506fa115435e423388ae1ada112c4490d6d03c6119822500c9023627981b101e21cda043c087011a04c2104c051088508160da82770f860bbc23c41fd8ff601920b4c51902d2061a06ac29d01a905e606884d080cf09dc104402d847e11bc016403f807e19f4157861702f21d9426e86e108ee18cc36d80670cca115c22486a7073a0e0c109822d08e105e633e84dd0dc21b6c0bc844903970344024417988aa1b7a033c6c709ba1b8414a84570a661a9c2b484490eca03441ce838309a208b41fa83b1042a085c199881306c9012626984d1094a22940a9821304160b5417a403f8b5a05e436380af0a2608fc024864d09f609dc2fb83cf0cca093c29d851f101606d401f827100821a3a024c23f093602bc073825d048a072c370804908de11d423b82050db618cc22b8449032e1a9c3a285330e0215a42ca81fd00ce199408d84bb081a1b4411b84cb0f55103614e840d086512ee070814f02860c5a206c40d03f60e1e0c7829680cf12dc16682a300cd07f614d82b30cca12dc16680678702161433b81a301821b44204847f092610ca024c6db047e02bc252847f0956072c370845708921a9c10f826d06960e1c2c480490c66065c3a285330a761c042ca856500ce0a6c1598665096e0b342c28677099a030436883f50865019e26283db07a60f543ee83430da219943058432809308fc15d867107d20f541a181fd00ce001c0cd8048868701bc14941cb848a08fc05781cb0e8a1b6c0cb863308ee11241a141cb847e072c368880b093603441a1886111560812104c2b305ae0a440d080031052082425d41798bb20abc30b81790a27225c36f43e384fa0b0c12f81a303be012c0e94179847e) (ReplayFast.packedGroup 6 0x18a426f863908a20e7200fc01f009a02d4135818b02c6172400f81cd09be1d0c31c848d01f203420b1c163003e073426d87470c75058e07381630c62007c13581930182027431781cd015e09e412b825b048e0a6c0d0862284f314cc29d85690a3e1e1420a80e882c709ac15b843f033902d600f81cd05c6013626d863a803f073400f82e30c760b7c27a82e109b218e40c3812d0635007e026801f08ce18ea00fc26b009a062c3ff835f003e13dc1de84d9066218e2026c04d0b9209ac0c9862f0c620e6405a829b0bda0a1c299853b0c4615943b5816306fe10bc31a416382c618c431781cd0ad60e6431d878907ea0a341d54163809a17241358193016a1bd4317829b0bd904b60e682c305c60b5c1778305060e18ec16a8622816b073413d81cd012218e405a84d90c7502d610681cc81230c5413c8312809b0734026817d0786058c18a831b05c60b841778091016a214c1f7404d839a0f0c0be826b05320e2402683ef020203fc09687d885330734014860108a60db2135c1cd04d60b0c17182d705de18ec3118299060a0c1c16a430188c2180216ac29b096e18bc0e6824709b2136c15e86390bca0e3c05882550a66165425584a9098611fc24983fc85330734135827b85be0b84171863b09b2136c31c84f5030e0c6a135c62f04f60a642f280b104d50a6615e81cc84d709ec14d82870c46091c12a85330ad209ac14c863a84d7136413582bf8426180214cc29909be18e41ce82b7889218d214cc1cd0f120fd431784670c621e14146c0c10e8d0a1e15981cc84f70734189820d062a18ec26c84db0c7209e60b68186836f06d40db4273839a09dc228847884d7073417c872b04ee073c26d81b101c509a621b84f507f907360e6821388b218d2100c4dd0c75073630086250c5e137431d8635039a075622b8628839b107c0288455089218e441e8241091507261c283f88377121402440f984f200a427981bb0a0203e40c3419f80360caa0a1c40705dd038e071841d0631038e0bf831880a709dc135831901c605fc0a18005001e067c0e683d100a5070e17e83fc838306d423c81b784ee0b8417784d70f810666050835282eb0bd41f283fc81af01441e1848680bb0a1c257828c8097112433f403183e2067a014c175005209ec07c84d703a500a606b827b036213cc02e804b006209ec01481c30e6503e61708272811b1364372404b84f61cdc27980f8806309ec04681990062000c137830503a900c6018808d04f6012c0e48516835701441e180fe833300c406bc1b101ad00c6046800304f600c426b830504e5035e06b82690a920192046c511011905d602582ef036d05ae1e983fe823f0f742f440b389b21b9a050c4df006b136c376403184f60734046804b0a2d00560bd816b00c9002e27186cd0032002c2ef83c3111d002e00a84dd0dda138c00c85df0062002c32985210166020c05b84c4806300642ef80310bfa02c400a86e509ba1bb427181f1060214ec2b2888f02e621bc01a83db016e1f7419e829d0dad00d62628337006a0fe41f7836502f6019201ac367071211f4032846506ca1342018c4dd0dda138c0bb86cd0032177c0b883fb07de0d9429340158dca137437684e3002a028401a8031057e05dc15c86390cd60a5429985690d9a00642ef817107f60fd415786d70f0a03044378199111d00c600a85fd01621b3200ac4e3111e00c400a86e50356138c26e86ed023e0fd415782f50dae19040ba86cc83571ec4180866b056e18e20bac5330a7615a42b288130f221c9419986ad0652087c1a4411f89c6005405b84dd0dda0be407dc40d07f6134426a82d5042608640d540b7844a0f94320401589ba1bb400a81f1001602cc32940b582f60e2401f40b382e621bc11481b5040d005637284dd0dda18e418085330e02005405982c30dfa194c122825f034605cc1148206802b21bc3728639060214cc2b487010536137437682b90cd600d400a80b382e6113a01ac4e3111e00c61e1852c802b091c271817706b2137437680310dae02cc1fd83ef07ea0d9400a8389111d00561618247037e0b541cb80650ca60d0410081c10b42097c2ef80c100a203ec05a80b70d9a00544098185087600d2059c2c302ea05c416a85df046e194a018c2af07f61034268814509220192005c00b0c72097426e84e30dda1b3401885fd057e05dc26280b305ea047c1cf84dd0dda0be429b829909a114de26e84d50dd914b62ef80190d9906be0d78270877309c41dc81a301821eba005c00b0dae14cc38084dd09c61bb415784670586164406086cd0032177c295c3bf076914960b9888f077a0bfa005c4e309ba1b341cc80190bbe223c1e1800b0dda14941fd83650a55002e1ed817700160d1a295c6ed07de149e0b9886f111e0e2419b80648a4b00642ef86ed02f605ac0328173066e21ba290c6ed07ca0bd41fd840d02d61a2c03240b383ee02cc041451b87fa0fec1c283c48a270d5c11983fd02a6103a288c22b09e513b6098802302650e6e0be831886a709dc001851302da135c189429784ee08fc2898312811309dc0da8850810b0224042834c81eb01bc18b4087810e115c373408781ea1abc04386e710ea187c0c6c449005903d6015868481170e1407a408786a6022c1c280f50bc2150431d86cf003221d4342861f057a07c4043866d06a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3405782770ca6091417c81230b7e006c18b84d7047a08ac39582a30de2020429986d70e02151c0c186ed014212dc166858506f20a2c0608154803707e4087866b0236177c36682770ca6048c2df82c300761bb43f680a1096e05dc37284570d5a006c36b83bd07f60de4032821504321124204401b815e09141cc801b0a1a215421580a6807707e415e810f0cd6046c2ef86cd015e09dc32982f9024616fc0ef82e70076131404d86e500c2018c22b800508fa1ab41518465010211241d786d6807705dc1f883e90c82223c0b9833d04520a7401d409b898a04cc09b809b017604840ad82c6821f07e4158810f02ca04a418482dd00de02840bb84c50dca115c356804f0712024c1f783fd00c20ef4163840e82530ac414282f9099e0c5c050803d098a04a435c410f8562043a08dc11b04fa07e208dc00b0d060af400586830426002c34182bd00161a0c014816f029e02d408d86e503562232109c14f014107e60058682816b02d4216410183f2001207fc2c50ee5026607f80990201079e1f583fa81f303e42ef84550bb503761f580dd07b20fec0b6811c81f3176c07c8220836f0e1408940f981f2178426e85cf042619c400285db046e0acc2e682950a66165411c84dd0b9e08fc25b8385095211fc2248113040a0ff40f385ca8287050c0db42378bb608dc1c2823988ae175211bc5db0892084c262847501f2178426e85cf0ce2176c3d088a9046e08fc14b833902260c5c1fe815308ae0f5c03282f70baa166c1c38446846f176c110c4590b8d084e1108213026a08dc22985c6846f084c23780f90bc213742e7823f06c611442ea4221870a175422b85da81f3176c110847508de03e445442218bb61124024421387ca0894454420f88de11d4121405d85921c042a3873d040601720d2c2c9034a1cf2106c6d308b2185200ac3850029082e112813507ca229a100c3850786044c0e683d3007d07ce06680ea83cf0fd416684cc83ab0e6406682a1046d07361c2837a8397044c25583fd05fa061a0e4c59508460d542198323099a15d41bf83a707ed06f6009800900220c9a0ddc2ad1009066600c85da8327091c152880482e31d740de40e381c605c426a4015802a00fa0c5c24b059a1e0a0bdc239000905c61b284d682cf082c269416385ba1ee4097414f84fa020c27982e504560c4a096c3850831046e18a831b0fda053c105806481b31f1c0f3820f040d023e15d800481070c5418d82e709ad01d612788b6809b09dc106804d047e000c18982df05de023c244404d84ee08340cc40498706034425281870091010e1c180d10396135c252402382ce0b6a00fc8a30729003633c800d003e1b3436484490046192427d861280471a8c1be86cf04ba184c26d823f082e0df415e8177027e0e14130836306720ff4277815307ae0bdc09881330236008c05d401f88aa1b22006c4570d9100160b880050c62007c310804309b618d400686250c5e0914096829b08aa116422486390c020e1411f811306c60c5c18d8083058609f41f285c90442146a021c17b0c7500ee26884d305ce0ffa002c00500860ef2002c6350892084c300803b0bca0134096829b001a189400f829d054a188c17f83b70e3200141a1804f0e5d013601d85e5025a0134096829b001a189415f8075016b14440f9404d854a188a01dc0b5001a1894096829b07d2131416386350076172406c80b5001a1894096829b07d21314163863500761724045804d05fe1134300403b86ae003431280e708b2180411f816300760ed431d84db07d5058e096829b001a189400f87190976001404c8866816b04b414d800d0c4a010c05a81770c76131426c8082808718d426d80430c75036606c816304fa0afa0b1c00d0c4a05bc096829b0636135c15f412d8316007c310862f001a189431a84590c02064c31c872b02c618a409685330ad2112426d802106c60e14318808302260f941f783fd07860fd43d585c8825b00343128193003e188431a84590c021cac096862e832713640c5c63b02c618a40bdc635008700340218624825b22fc37885e5082e172205ac3bd055e119c20d81de80f70f5c0a683fe8087112422a837d0c71003631784e309c2003431184dd0c7618e400f862105f2107c05a85e500860a6c45f80b10a76159403d8635025a020c22b82f50c520f0c0e4412d89c218e426e863b0c6a04b422480d0825b137431d84e10c720be4024407b87b60f9411287dd0ba6102c3184043801a188c27184e109ba18e431d82f9083e010c1f28225010606ec2e9404380f605ec02140b5857202d2006c4e1056e18e400f8621001a0b14125854d0e02097c0d184dd091e18ea006c4e3001a087409683e5044a174c26e863b02e2138431c8083090a0e1425341718c52058e22b8634825b080427086390c6a04b407c8082825b18e431a828505f2131431782c1025a107a006c28505f2138c27086390c5e107c00684c10c6a0b04096c08b03a903e617a844902f1003617c801f0c42137431d862f083e138431c84e3058a0a1405a85e5053e0c0c0ab807b07b60f9411285d30816003431840b582ee05c403dc4c501060bd40ba849d09a1013615e816f04fa136c31d880f00f5007e0e6801f04ee0afa00fc1cd009a09ac00f83530339007e096801f0c5209cc180404d839a136c31d82e3003e) (ReplayFast.packedGroup 6 0x121404484d080b7016c33c4089890a0d94237846b09a608444528064806b02fc1dd4005800a00d40804057896210bc1d040018002181c27184dd08ae115400d860d10de11240698049070a05e43d1847502a900062cf8609055a02c40918197021a171c22b85ed08aa1834299853b10de11242b4856506fa006c26d81b7070a008409a861507321c943ee832d085e0f6c1bf83fd023e0fd415987ab0f0a000402b86030182061414182e9011104360868455025104360588123021a03f400d845708920df4306410d848e091408f8603056605a207ec2ad032e03f412c853b0aca112408684db039a0e14010820107b614643ee820c821b136c1e140fd832e0ab412c853b0aca14cc05e84570c1a136c1df86a504120e64392865b085e0dfa05ec0bd01df115c30640bd8052217c11f827d055a048c0cb874509b614cc0be839b0e020b0c39e85a10346030434981cf01fa02f400780308117006c26e86830116116426e80b1014a181c028850f0a76159422484db018e0f0c19888c30cf5022e00d84db0115031e1e0805107520a7406380ef069d022e1a384dd0d0605dc04580a588ae19ca01fc0b10a1d00ae1f78853007d006e01585e10036043437640a187ca079a015c02b02d5021e15381248057021c0df810f048a1b9c086812900561a140be827d047e0c6c18c829b011e0b0c38685330e02164406081ab0621021e37380a10d9e043c04383470162138c34280b50cda064c15286d9117e14ec2b28449074602943944125855a00341a3410f80561a1432a88750c3e00a42f0801b0252043622a86e681ab04fc1a340d38892115406881288123056c04840c780a206bc06a836e814b0ca422240a391921bc203fc3ef07fa0fac1e2401b8dce21d430f801b010e17fc0af868502c201fc1f28225031a152a03fc01b010e17fc0b086cf10ea187c0af868502ae01fc13082c3052e195405b82ad08ae19dc3be407f8d9e21d430f801b010e17fc0af8685047e05840ab82b308ae19b435783630892130c102877d0076195202fc0c7014603a200dc07f0536021c2ff82a9055a0a94342817b007a02dc33686e700be006c1f2854b0892043a00dc07f0536021c2ff82a90d0a0ab40bd803d016e017c00d83f280bf0d9c255401b80fe021c2ff82a50cda0aa4342829b055a00f443a861f00ce195405b817b0152039c3ed83d3058601bc02f850306961b64060801a80ff059444380870bfe02a443a861f02ca1a742e1816f0a6614ec380851f09f2159436784990f5a0494346872907be22e4052813b068a0074093807f008a108427f84fd0a4613a428a810d034a034a0b7c0a9049e1bfc33680670ca905960b2816b90ea187a0b2c6cf00321a1437384570d5e112401082050db2233432a4163817e0ce2040c0af0101056e037817f00ad05661a88349008e0daa0aac2f5018505360b881d2825f0e640cf412b8da620442ed412980161872090c013024103c607886c88243004400484950af503c60cc867e81b307c406c400d83e20032029c1f100a500160788004823707c4095410f887a0012084c81f0009041e0f8828e820b07c443340e38a820012067c1f103d502de338800481571634002406180c20012036c1f100d9029e0f08004812f11cc002406b83e201aa034c1f100d102260f881e8810711ec002407983e20672031c1f103d900f623b8004806b066c002401b878e0ed2005c00b006a05cc34182b3050a006c03180a1007a0b7435c84c502c6135409783d5029a05ac11883f306e207fc0e28271111d018e01a81730d0602243298245010601e416182d900de13d411e86e5111a1b3403185df02e6013c1c48093004e106404286d70666075203cc03500c605cc04482b3012e0a4424b8857040e06cc0c784f500f1025e01a81730566131405b829103ca11a427a8315062e071c1034083806a1a0c1598173050a00f416e84c5089e02da031c035001602d4341403583f20be4335801b0bfa06fc34c85bf0d9a00d41258173054a02c412a85330a761c042a385690aca018c16581090106025c05382cd0b0a0c7406085250dad029e17c85bf0dda13941f682ab0b321b5c213807d0305025e12582c904be080c0c5828909ca12b425c859906c210ca041c24b01620a9412a85330e020b2c04b853b0aca13e41ef872902c21ed40938345003a01fc2108045034a139a031c6cd0cd600d4125801b0bfa02c415282550a661c040b981f90bbe020c26d81930dda1b5c0a783ed00c613aa041c1f90bbe09f4366866b006a092c00d85fd01620a9412a853b0aca14cc38081730d32020c36b83990e4a04241b0809b0dda053c1f6806301c5026e2a38701096e0b341c0858503160dfc1018189019e10bc23181c88107177c366866b006a092c00d85fd01620a9412a85330a8e1c040b981f9037e0e9404186ed096e0b341c0858503160a2c101854f020a041c2784083829e119c031c30507c500ee1cc80ab04960a94019831d0b2605740ac82c90fd2108201ac1f90ca609dc44781730381006e0fc801b057a00d409f81770966203c18d86e50462135c22b814b02a61ab409984ed07fa087c0344035806a006c08d85df00761b3400c8683057a020a01dc00b00361a0c24f82bd05ca12ca00dc1f90036127c09f80a102e60fb200dc1f9057a043c335811b0bbe)) (q (ReplayFast.packedGroup 6 0xc5c06782ef04ce099404f819106b6011c04980270109003600a801b004603e400483e5001e02dc17c83c906ae126c15e813f001a1314018838507de0ff41de83f505fa0f5c0c38021026204cc18b802702360b0c3f68297009201a4199808480d31164302861505460bec1d6404981f21a4428286d30732199c25b82a3048e0eb4299853b0a8e15a42b2801103b21e0c3c2836103ae076c06581c8806300241f2800f057a04fc02484c5004602dc1ab801500fe0e3c2508021062e0f5c08b8111022a0bbc28d82f701c20a040b183ba804700241f2800f02fa073401183bf067600c415e84c5009203dc09883d707ce017e24e870303b900c6018834680970bf438b4049801e00241f284c50636061c25081c28087003c1598090806300241f2800f039a02dc00a801b0062010c1ee8247110a115c35180b101f9010e05a8613110a0002018c00907ca003c05b801500460efc0e683c90036126c36486a90da600c433380b508c21862018c39901621a441568247032a095423083e10a6614ec30c856500521c94228809b0c9d00b610a870303f5008e00483e5001e02dc0be81cd01420fec17e835707de0e3c1eb802100ca0cec00a801b00461aa423084510c3209b40d9821680470d1c06b80b108b202f2010c2bd026613b403440138cce1b4c131864e801f005400d849b0026137433c800f01160082007c00f002a006c26e863f0cf216a4009802d01f209fc22c8607004619ec066812f0ce6037c01e8197011220740624023802a006c00483e5001e137431f82450cf20fac06183d90eb2038c0818657096e0a8c1d680ff0e71003e00a801b09ba005400d8013001e008601e80df0149003e06d8679002a006c00483e50026008401683570936022c1e28043070a100422484590c0e06d401182fd07ae0f3c03281ad088e0094018806d001e12fc05d81048047005400d800907ca004c33c849b011603e406d867b08b211240168021078a0e142008341015e065c1cc85a90cde146c0ab809d00460d1c156803f0f5214cc29d853d008215a428f856500be1c9402b8329065a0d341998813009213240a284b500ca092403e80ac8093120c2974021802a006c0098021007a037c02540218156039c06d8015003600241f2804301a60e141fc83ef07ea0bf4078834703020084069801309ba19ec01f85330ad220b40ac404381b6005400d80df00920cec19a804281e3002417e80150036004c06d802d01a60e1401584010045035e22b86a2815703e400a849b01ae037c01e80ab0035037e1c2802d0955036e00483eb01be03e406d852a81bf005406180df00120f941f583fb07f20ecc0118385017e09b40dc82068187039c00483e507d60f6407883fb0282030a078c01501bf0ef406bc01b01a7012c00940c387f610340c040a38776211406f811c813b02741ec402d802a006c00483e50026028c06184570ce600b41c281c30459030e26e801a8157004c26e808b0cf1028e00483e5002a006c0518141028e0f62051c22d00871374016c67f08b2181a004c015003600241078009002a006c0108009002a006c26e804306d2131414d82430466004c016849b0146181c05584ab032e022c10e822d08ae03e433980af04a614ec29c85650a62030c392867b053a0ef41bc83b281870ca421885b506e9028e0048015003611640094043802a006c0048013005a010c025c4dd014900b600a801b001200b2024c015003600b622480128043137433c401389ba19fa004c0090022002400982250042116422b80c300861832010c20b0c320e1444240138012184c00a849b002607dc30c84c5110a0a6c1c281b7008600840e683fd0956229c28986d301f20fd420781510616028c137864e80270024309801508b2115c3068385036e010c01081cd07fa030c289861501f20fd4207815108ea100c255829b061609bc05186028023112422986188013126c024802d009611d429484ef002600240088325064e00f422b833f025a0cd41c280d70ada15e41a680f9008202260cb8245015e095c29a81f280970124016823f007212ac11980d3114d012624d8451089207dc01c86a880870e1409a4039847e0d8a00ac089002a00e402182f50091010e021801504d2104426a404988ea126c294845708920df43444043897a00e60258015007205f4044817500920894009800900220c9c02180c308a61102021c0110012004c02140498092005201cc015009600e4024c26906ca061c25540398096005401c84f502ea012404482250026002400880c3008708ec021404b80960052024c0150092012e1c781df09aa0d940fe404980920054044803909ea05d402582250d12116c453404b84d20fbc15783c480930e14229844a807308bc3fb40158092012c00a822504660dcc07d8101027a12aa00ac0f1009601240448577002600240088121064a0c9c00a8365114e034c1c28039020312340b384a6802b05e404480f10aee048402484d1091a0054228868881f7012407d40f1809203c2025c04b089211d40248089114e03c617a83e501f5012e23a808902f20bd4009800900220c9c18f40498112126c02582f5009211d43ad852902420f0c069c4570d11012602583b1009203c4224844a809301241e187028097034c025817881a705e402d801901f20f0c22887048113) (ReplayFast.packedGroup 6 0x24400817309b2186402a848100b211ac01f80d880131b2400488a700f6008426f86e5002a004437d8702804301ac00084030dca0acc33380210c9e00e422f861904ee05cc23c4021844a000401086e5111e117410f837b0bb600ec36980270a0d01ee26d800d80020232004c0910116002426283d300be012c26f86e5001a021a004c08f01160024364807b0c9e09140dd84df0da61b94021808700be0034025407b811600240488039003a010c03d83d30d921b4c35c84c501620f7c1cc866705360652048c4db011700041f286e5098a1364017805f060e012c1fe83891111021e3818087111d022601c8058810f00d400d405780ae135a042c059020e11aa040c03500b1011e023805880ff009c00d404b809601240324079824215da00ec03900bd005600e803500b2012c0c3804900ca0ad400d80150086142a00ac01d006a016402581870092019403c8015037a077200ac001003a00d402c804b030e01240328079056a11bc00a407988ea0e2c253400980de0024262406b80de01ac262407580de1312039c03f08aa19fa036c12300d901c60bb834680c301841a3406f857a0d1a035c3f1068d01a608b834680c704541a3401b89a2006a02fc4d500350166269801a80af0d9400d40558452006a029c2ed0035012e173801a80930b9400d404785e2006a022c2f30035010e202801a808308d400d403f85ba006a01cc2e3003500de242801a806b034400d401980320202019c241056900c6005886e805f0bd400d402d805a0be427081f8805b138c000402b814e11aa013c2af003500963728023098e02ca011c14f0035007e00f867e80430004400401f89c60004128401d89b6000200ac01f0945004e09b8346801f09b410a8216801b0e44457400987d20d1a000c02300120f94007801d00020f1419d8013001a0acc03784c505260f5c02f83f8801b0074000833b001e003427a801504da077200ac01d0e05003600483e500260034262801d00020cec01183c500be0fba009c01d004600041e2800f002a01c41c7817f005500360008013003a0cec011800907ca003c00683070a360bf401680648027008c007800907ca061c18782fd0a3500360008023003a00241f28013001a146c17e80650e0609b4252400d8536003c0ab84f5061a003400483e50002008c137809d071a12aa009c29b0002007400483e5001e02dc1ae802102ae05b427a830d001a1c0c079826d0372018c10d400d8002005400d802301f20074006834701521c0c03a82270a661ecc38080410026116422b80730c19008600e80010676008c1e2800907ca003c1f7851b0632127417e80650e06085c0d981b90501000600e800d068e005400d802301f200241f2800f07d60f640818021071e0094250849d00021c641da8393005e00c414d802680630c5c0a582f7042a00d4103402f856603d2000c00d00120d5c1f2800f016e00841c7806b07d60f6400e832f004602e400082b3023207d4033806503c601e402a802f06ed0006010800f004a128400483e5003a00341a380b701ba11c413b88850c26000430c4025803a009444280ef0c31009600e8023001a00241f583e507b2003c26282b3004a02fc14d8021071e040c1a38015003603e439082eb06720194025814904ea009e03a82270a66151c01386670c9e12dc3bc402787ba115c25b871b051500961dd80a30e31008600e800907ca008c03f800f0e06044a00ec00907ca0e1400e83eb0a0d0076007801d007200441c2800f00120f940e5401d88da0084013801c804311b40128385001a0d1c00a801b004600241f2800f016e0f2424d8021008600440db83fd07ea0bf402381870f4a0122013c385004600241f2800f016e005411f8205028612240d88052804b003c36486130892081400ec00907ca003c01180f9001a0d1c05480b7003a147437a80250a1e193a012c00907ca003c01180f9001a0d1c0548557016d00761a0800907ca003c00a801b004603e40068347015202dc00e86c90d8a192404380310892143c1908033063a14cc0ae84cb05a615a409c401d804e0104007823f037e0e141a0800907ca005400d802301f200341a380a9016e009400e864f007e112429981b70ad20ff41fa82fd006e1e1200ec697019a0c84074815702ba0ff41fa87ab0ade15ac2a2856307961c9400e8045084213fc169824c804b003c1c2871f047e00241f2802301f200341a380a9016e0d5c32586d3055a22fc0cb8449080214ec29c81b70aca15f41fe805705fa10d40328329035a0d3403682eb004a111a013c00f070a1c7c11f800907ca008c07c800d068e02a405b835701da03ac0ab83fd07ea0bf401880370da611242008065035a013c013806d069a009417581d0806f0e64066864f007e14cc29d84010ad2159403288130ed6013c1e640318d8a03343244021804600241f2800f004200c428d4021802a006c01180f900120f9400780b708da184c1a0800d068e0f2424d83f500420acc02385b70d22012436986190cce01d416882cf00b214cc11180110ad200dc409404788b20002010c00907ae008c1f2800f0502068417e818707ea005400d80b70792126c010804905860c5c018c011036d008601180f900120f941eb800f0502068417e818707ea0e1400680b9016e01a41998021080213d2010c07906ba))) (q (q (ReplayFast.packedGroup 4 0x110c29180930afe0a2c036810a801b0014004800d055a004a006c29b0012006415186670046126c00681f6804700dc0024019800a0024009c4df0a11003601f80690525001e0088009097e008a002c009097e000437284d9000a0004008802506a6193c2ed86e5037e16dc36486f10a661c0422e888f02e6001c333800d0da600ec00c400d877a009c1dc40078052001c02084f4800b000400280110dca0a8c156866701aa1364003c2f900e6017c02b8316800b00441a9864f048a000401285db00121a442db80970106229c1f286c90a0a0034017800500be0f6437f82c3007e012c08185330a761684333807d00ba151c2b280c90852110c1454005805e017c1ec8687007e012c024866702fe0a940318061002602ec00381ef000900a601f80588043010c36940118c322004008801480131b240108009000205f4372802b00aa009405a802904fa1304333864f00ee14cc380845d0d520f0c02881ab07f60264060815101ca161401340558012000440086188013002401bc4df0dc9008601086e500130054000800909b6004401b87208043137c010802b80e201d2010c49b00120084262808f08be05cc26c861900aa120404240218bb60084260849b0d92002426c845d100205cc30c805506a601fc015864f0da600ec33340218936) (ReplayFast.packedGroup 3 0x6c33d83f502a60194029800f0cae0ccc17d8294800b00740018005001600f4224800c803b001c01686068033010c03c4017806a21e2009c0010023000c22a8030801b00d40844009808a0192003c4590005001622a8003803e000c26d800480071b24006800500220024003864f00ce007433382470006137c03781f7100a0082001c0390112007413b8003009a010409e8312800f001c2ed80af00320034002801100121a442db825d048a1bc409584df0a6614ec37281f70e02151c2b28015047e11d4021805f00361c0c161803f0096012424e85a10e7a199c03e804f019210e40d481a7029a10a421280170612)) (q (ReplayFast.packedGroup 2 0x4a400084db0007000c00980050012005422c84df025100262248002800b004c005802d000a0074001801100b6115c339800d0c7e112401a80810066011c004400d8b9e115c33980af012a11242098035002e19ec00d83a90031002e01680131126016c0018005005a007422b8673089200d404080c70066) (ReplayFast.packedGroup 0 0x184d9000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2218846 : (runProg 6 (evenMask 217) (s2218846,get4 s2218846 0) p2218846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h26 h28 h44 h52 h60 h64 h122 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2218846 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1129,Z2415,Z3980⟩,⟨(R u7 Z339 7),(R (R Z1444 u90 90) u124 124),Z2829,Z4074⟩,⟨Z598,(R u64 Z1622 64),Z3359,Z598⟩,⟨Z805,(R u101 (R u71 Z1999 71) 101),Z3823,Z805⟩⟩,⟨⟨(R u65 Z65 65),Z1193,(R Z2482 u128 128),Z4000⟩,⟨Z440,Z1503,Z2901,Z4103⟩,⟨(R Z651 u69 69),(R u37 (R u1 Z1677 1) 37),Z3439,(R Z651 u69 69)⟩,⟨(R (R Z916 u90 90) u114 114),(R (R Z2141 u44 44) u58 58),Z3900,(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z141,Z1227,(R (R (R Z2642 u113 113) u116 116) u123 123),Z4037⟩,⟨Z493,(R Z1547 u90 90),(R u126 (R u122 Z3203 122) 126),Z4130⟩,⟨(R u71 Z733 71),Z1818,Z3574,(R u71 Z733 71)⟩,⟨Z973,Z2258,Z3932,Z973⟩⟩,⟨⟨Z287,(R (R Z1364 u28 28) u59 59),(R u60 (R u52 Z2667 52) 60),(R Z4056 u106 106)⟩,⟨Z540,Z1585,(R u64 (R u60 Z3282 60) 64),Z4152⟩,⟨Z771,(R u37 Z1910 37),Z3707,Z771⟩,⟨Z1058,Z2347,Z3959,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1158 71),Z2427,Z3985⟩,⟨(R u71 Z364 71),Z1469,Z2837,(R Z4085 u106 106)⟩,⟨Z609,Z1638,Z3385,Z609⟩,⟨(R u1 Z823 1),Z2051,Z3841,(R u1 Z823 1)⟩⟩,⟨⟨(R u65 Z69 65),Z1212,(R Z2487 u128 128),Z4005⟩,⟨(R u26 Z452 26),(R u26 Z1512 26),(R (R Z2910 u116 116) u128 128),(R Z4108 u114 114)⟩,⟨Z682,Z1712,Z3469,Z682⟩,⟨Z935,(R (R Z2191 u44 44) u59 59),Z3909,Z935⟩⟩,⟨⟨Z183,(R u57 (R u26 Z1244 26) 57),(R u60 (R u52 Z2649 52) 60),(R Z4041 u106 106)⟩,⟨Z499,Z1564,(R u64 Z3214 64),(R (R Z4134 u106 106) u114 114)⟩,⟨(R u71 Z742 71),(R Z1865 u116 116),Z3610,(R u71 Z742 71)⟩,⟨Z1002,Z2276,Z3941,Z1002⟩⟩,⟨⟨(R Z296 u69 69),Z1384,(R u101 Z2742 101),Z4060⟩,⟨(R (R Z569 u28 28) u44 44),Z1590,Z3319,Z4158⟩,⟨Z790,(R u101 Z1936 101),Z3716,Z790⟩,⟨(R Z1072 u69 69),(R u126 Z2365 126),Z3964,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1169 71),Z2435,Z3989⟩,⟨(R u71 Z370 71),(R (R Z1495 u89 89) u125 125),Z2847,(R Z4091 u114 114)⟩,⟨Z629,Z1653,Z3401,Z629⟩,⟨(R (R Z859 u89 89) u113 113),Z2056,Z3868,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1219,(R u52 Z2553 52),Z4009⟩,⟨(R u26 Z459 26),Z1529,(R u57 Z2926 57),(R Z4114 u106 106)⟩,⟨Z701,(R (R Z1763 u106 106) u114 114),Z3531,Z701⟩,⟨Z948,Z2201,Z3923,Z948⟩⟩,⟨⟨Z187,(R u57 Z1253 57),(R u60 (R u52 Z2655 52) 60),Z4045⟩,⟨Z515,Z1569,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4140⟩,⟨(R u71 Z749 71),(R Z1869 u116 116),Z3616,(R u71 Z749 71)⟩,⟨(R Z1019 u116 116),Z2299,Z3946,(R Z1019 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1391 u89 89) u123 123),Z2783,Z4066⟩,⟨Z577,Z1597,Z3326,Z577⟩,⟨Z797,(R u101 Z1940 101),Z3733,Z797⟩,⟨Z1076,(R u126 Z2375 126),Z3969,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1175 71),Z2466,(R Z3993 u114 114)⟩,⟨(R u65 Z415 65),(R (R Z1499 u89 89) u125 125),Z2858,Z4095⟩,⟨Z641,(R Z1657 u128 128),Z3430,Z641⟩,⟨(R u26 Z884 26),(R u57 Z2067 57),Z3890,(R u26 Z884 26)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1223,(R u52 Z2598 52),Z4013⟩,⟨(R (R Z489 u90 90) u106 106),(R u126 Z1536 126),(R u57 Z3123 57),(R Z4121 u114 114)⟩,⟨(R u7 Z713 7),Z1799,Z3568,(R u7 Z713 7)⟩,⟨Z961,(R Z2221 u123 123),(R Z3928 u114 114),Z961⟩⟩,⟨⟨Z261,(R (R u26 Z1313 26) u58 58),(R u60 (R u52 Z2662 52) 60),Z4052⟩,⟨Z526,Z1581,(R u64 (R u60 Z3269 60) 64),Z4146⟩,⟨Z759,(R u101 Z1892 101),Z3663,Z759⟩,⟨Z1028,(R (R Z2325 u105 105) u125 125),Z3953,Z1028⟩⟩,⟨⟨(R u71 Z331 71),Z1426,Z2795,(R Z4070 u106 106)⟩,⟨Z593,Z1606,Z3337,Z593⟩,⟨Z801,(R u37 (R u7 Z1973 7) 37),Z3763,Z801⟩,⟨Z1123,Z2409,(R Z3974 u114 114),Z1123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1141 7),Z2418,Z3982⟩,⟨(R u7 Z340 7),(R (R Z1446 u90 90) u124 124),Z2833,Z4075⟩,⟨Z599,(R Z1627 u28 28),Z3372,Z599⟩,⟨Z806,(R u101 (R u71 Z2000 71) 101),Z3825,Z806⟩⟩,⟨⟨(R u65 Z66 65),Z1194,(R Z2484 u128 128),Z4001⟩,⟨Z441,(R u26 Z1505 26),(R (R Z2906 u116 116) u128 128),(R Z4105 u106 106)⟩,⟨Z652,(R u37 (R u1 Z1678 1) 37),Z3443,Z652⟩,⟨Z917,(R (R Z2143 u44 44) u58 58),Z3902,Z917⟩⟩,⟨⟨Z158,Z1228,(R (R Z2643 u113 113) u116 116),Z4038⟩,⟨Z494,Z1553,(R u126 Z3204 126),Z4131⟩,⟨(R u71 Z736 71),Z1822,Z3578,(R u71 Z736 71)⟩,⟨Z997,Z2267,Z3937,Z997⟩⟩,⟨⟨Z288,(R (R Z1365 u28 28) u59 59),(R u37 Z2719 37),Z4057⟩,⟨Z541,Z1586,(R u64 (R u60 Z3283 60) 64),(R Z4153 u114 114)⟩,⟨Z782,(R u101 Z1932 101),Z3708,Z782⟩,⟨Z1060,(R Z2353 u62 62),Z3960,Z1060⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1163 71),Z2430,Z3986⟩,⟨(R u71 Z365 71),Z1470,Z2839,(R Z4086 u106 106)⟩,⟨(R Z621 u5 5),Z1643,Z3386,(R Z621 u5 5)⟩,⟨(R u65 Z840 65),Z2053,Z3854,(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z70 65),Z1213,(R u57 Z2493 57),Z4006⟩,⟨Z453,Z1514,(R (R Z2911 u116 116) u128 128),Z4109⟩,⟨Z683,Z1726,Z3501,Z683⟩,⟨Z940,(R (R Z2193 u44 44) u59 59),Z3910,Z940⟩⟩,⟨⟨Z184,(R u57 Z1248 57),(R u52 Z2650 52),Z4042⟩,⟨Z500,Z1565,(R u64 Z3221 64),(R Z4135 u106 106)⟩,⟨(R u71 Z745 71),Z1866,Z3613,(R u71 Z745 71)⟩,⟨Z1004,(R u37 Z2278 37),Z3943,Z1004⟩⟩,⟨⟨(R Z297 u69 69),(R Z1388 u89 89),(R (R Z2748 u113 113) u125 125),Z4061⟩,⟨(R (R Z570 u28 28) u44 44),Z1592,Z3321,Z4161⟩,⟨Z791,(R u101 Z1937 101),Z3718,Z791⟩,⟨(R Z1073 u69 69),(R u126 Z2369 126),Z3965,(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1171 71),Z2439,(R Z3990 u106 106)⟩,⟨Z386,(R (R Z1496 u89 89) u125 125),Z2850,(R Z4092 u114 114)⟩,⟨Z631,(R Z1654 u128 128),Z3408,Z631⟩,⟨Z864,Z2057,Z3875,Z864⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1220,(R u52 Z2557 52),Z4010⟩,⟨(R u26 Z460 26),(R u126 Z1530 126),(R u57 Z2928 57),(R Z4115 u106 106)⟩,⟨Z702,Z1765,Z3563,Z702⟩,⟨Z950,(R (R Z2217 u105 105) u123 123),Z3924,Z950⟩⟩,⟨⟨Z189,(R (R (R u26 Z1310 26) u28 28) u58 58),(R u60 (R u52 Z2656 52) 60),Z4046⟩,⟨Z519,Z1571,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4141 u114 114)⟩,⟨(R u71 Z751 71),(R Z1870 u116 116),Z3645,(R u71 Z751 71)⟩,⟨(R Z1021 u116 116),(R u101 Z2304 101),Z3947,(R Z1021 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1392 u123 123),(R u126 Z2788 126),Z4067⟩,⟨Z578,Z1598,Z3327,Z578⟩,⟨Z798,(R u101 Z1941 101),Z3746,Z798⟩,⟨Z1098,(R Z2377 u106 106),Z3970,Z1098⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1177,Z2468,Z3994⟩,⟨(R u65 Z418 65),Z1500,Z2859,Z4096⟩,⟨Z644,(R Z1658 u128 128),Z3432,Z644⟩,⟨Z902,(R u57 Z2070 57),Z3896,Z902⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1224,(R u52 Z2604 52),Z4016⟩,⟨(R (R Z490 u90 90) u106 106),(R u126 Z1541 126),(R u57 Z3124 57),Z4122⟩,⟨(R u7 Z716 7),Z1813,Z3569,(R u7 Z716 7)⟩,⟨Z966,(R (R Z2222 u105 105) u123 123),Z3929,Z966⟩⟩,⟨⟨Z264,(R (R (R u26 Z1314 26) u28 28) u58 58),(R u52 Z2663 52),Z4053⟩,⟨Z529,Z1582,(R u64 (R u60 Z3270 60) 64),(R Z4147 u114 114)⟩,⟨Z764,(R u101 Z1898 101),Z3665,Z764⟩,⟨Z1032,Z2329,(R Z3954 u114 114),Z1032⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1428,(R u126 Z2799 126),Z4071⟩,⟨Z594,(R u64 Z1610 64),Z3339,Z594⟩,⟨Z802,(R u37 (R u7 Z1974 7) 37),Z3769,Z802⟩,⟨Z1124,Z2411,Z3975,Z1124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1143 7),Z2420,Z3983⟩,⟨(R u71 Z361 71),Z1447,Z2834,Z4078⟩,⟨Z602,Z1634,Z3382,Z602⟩,⟨Z811,Z2048,Z3830,Z811⟩⟩,⟨⟨(R u65 Z67 65),Z1209,(R Z2485 u128 128),Z4002⟩,⟨(R u26 Z443 26),(R u26 Z1506 26),(R (R Z2907 u116 116) u128 128),Z4106⟩,⟨Z675,(R u101 (R u65 Z1692 65) 101),Z3446,Z675⟩,⟨Z928,Z2170,Z3906,Z928⟩⟩,⟨⟨Z164,(R u57 (R u26 Z1239 26) 57),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4039⟩,⟨Z496,Z1554,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z4132 u106 106)⟩,⟨(R u71 Z739 71),(R u52 Z1834 52),Z3579,(R u71 Z739 71)⟩,⟨Z998,(R (R Z2273 u106 106) u124 124),Z3938,Z998⟩⟩,⟨⟨Z290,Z1372,(R u101 Z2729 101),Z4058⟩,⟨Z545,Z1588,(R u64 (R Z3288 u62 62) 64),(R Z4154 u114 114)⟩,⟨Z787,(R u101 Z1933 101),Z3713,Z787⟩,⟨Z1064,(R u126 Z2358 126),Z3961,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1165 71),Z2432,Z3987⟩,⟨(R u71 Z368 71),Z1471,Z2841,Z4088⟩,⟨(R Z625 u5 5),Z1644,Z3388,(R Z625 u5 5)⟩,⟨(R u65 Z843 65),Z2054,Z3861,(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z71 65),Z1215,Z2511,Z4007⟩,⟨Z455,(R u26 Z1517 26),(R u57 Z2924 57),Z4110⟩,⟨Z697,Z1732,Z3505,Z697⟩,⟨Z945,(R (R Z2194 u44 44) u59 59),Z3916,Z945⟩⟩,⟨⟨Z185,(R u57 Z1250 57),(R u52 Z2651 52),Z4043⟩,⟨Z503,Z1566,(R Z3237 u59 59),(R Z4136 u106 106)⟩,⟨(R u71 Z746 71),(R Z1867 u116 116),Z3614,(R u71 Z746 71)⟩,⟨Z1017,(R u37 Z2285 37),Z3944,Z1017⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1389 u89 89) u123 123),Z2753,Z4064⟩,⟨(R (R Z572 u28 28) u44 44),Z1594,Z3322,Z4164⟩,⟨Z794,(R u101 Z1938 101),Z3722,Z794⟩,⟨(R Z1074 u69 69),Z2370,Z3967,(R Z1074 u69 69)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1172 71),(R u64 Z2445 64),Z3991⟩,⟨(R u1 Z398 1),(R Z1497 u125 125),Z2855,Z4093⟩,⟨Z632,(R Z1655 u128 128),Z3422,Z632⟩,⟨(R u26 Z875 26),Z2059,Z3880,(R u26 Z875 26)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1221,(R Z2566 u58 58),(R Z4011 u114 114)⟩,⟨Z467,Z1534,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4116⟩,⟨Z703,Z1773,Z3564,Z703⟩,⟨Z952,(R (R Z2219 u105 105) u123 123),Z3926,Z952⟩⟩,⟨⟨Z192,(R (R (R u26 Z1311 26) u28 28) u58 58),(R u60 (R u52 Z2658 52) 60),Z4049⟩,⟨Z523,Z1579,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4142⟩,⟨Z754,(R u37 (R Z1888 u5 5) 37),Z3649,Z754⟩,⟨(R Z1022 u116 116),(R u101 Z2311 101),Z3948,(R Z1022 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1393 u89 89) u123 123),(R u126 Z2793 126),Z4068⟩,⟨Z587,Z1600,Z3328,Z587⟩,⟨Z799,Z1957,Z3754,Z799⟩,⟨Z1101,Z2382,Z3972,Z1101⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1182,Z2470,Z3995⟩,⟨(R u65 Z424 65),(R u26 Z1501 26),Z2888,Z4101⟩,⟨(R Z646 u69 69),(R u37 (R u1 Z1666 1) 37),Z3433,(R Z646 u69 69)⟩,⟨(R (R Z912 u90 90) u114 114),(R u57 Z2074 57),Z3898,(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1225,Z2639,Z4034⟩,⟨(R (R Z491 u90 90) u106 106),(R u126 Z1542 126),(R u126 (R u122 Z3201 122) 126),Z4124⟩,⟨(R u7 Z722 7),Z1814,Z3570,(R u7 Z722 7)⟩,⟨Z969,Z2254,Z3930,Z969⟩⟩,⟨⟨Z267,Z1341,(R u60 (R u52 Z2664 52) 60),Z4054⟩,⟨Z535,Z1583,(R u64 (R u60 Z3271 60) 64),Z4148⟩,⟨Z769,(R u101 Z1901 101),Z3666,Z769⟩,⟨Z1051,Z2336,Z3955,Z1051⟩⟩,⟨⟨Z334,Z1437,(R Z2802 u114 114),Z4072⟩,⟨Z595,(R u64 Z1615 64),Z3351,Z595⟩,⟨Z803,(R u101 (R u71 Z1988 71) 101),Z3780,Z803⟩,⟨Z1126,Z2412,Z3976,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1146 7),Z2424,Z3984⟩,⟨(R u71 Z362 71),Z1468,Z2836,Z4080⟩,⟨Z605,Z1635,Z3384,Z605⟩,⟨(R u1 Z814 1),Z2049,Z3833,(R u1 Z814 1)⟩⟩,⟨⟨(R u65 Z68 65),Z1210,(R Z2486 u128 128),Z4004⟩,⟨Z444,(R u26 Z1511 26),(R Z2909 u128 128),Z4107⟩,⟨Z678,(R u101 (R u65 Z1698 65) 101),Z3456,Z678⟩,⟨Z932,Z2183,Z3908,Z932⟩⟩,⟨⟨Z180,(R u57 (R u26 Z1242 26) 57),(R (R Z2645 u116 116) u123 123),Z4040⟩,⟨Z497,Z1555,Z3211,(R Z4133 u106 106)⟩,⟨(R u71 Z740 71),Z1849,Z3589,(R u71 Z740 71)⟩,⟨Z1001,(R (R Z2275 u106 106) u124 124),Z3940,Z1001⟩⟩,⟨⟨(R Z295 u69 69),Z1373,(R u101 Z2736 101),(R Z4059 u114 114)⟩,⟨Z546,Z1589,Z3317,(R Z4157 u114 114)⟩,⟨Z788,(R u101 Z1934 101),Z3715,Z788⟩,⟨(R Z1070 u69 69),Z2359,Z3963,(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1167 71),Z2434,Z3988⟩,⟨(R u71 Z369 71),Z1475,Z2843,Z4090⟩,⟨Z628,Z1646,Z3390,Z628⟩,⟨(R u65 Z849 65),Z2055,Z3866,(R u65 Z849 65)⟩⟩,⟨⟨Z87,Z1217,(R u52 Z2544 52),(R Z4008 u106 106)⟩,⟨(R u26 Z456 26),Z1528,(R u57 Z2925 57),Z4113⟩,⟨Z700,(R (R Z1759 u106 106) u114 114),Z3530,Z700⟩,⟨Z947,(R (R Z2195 u44 44) u59 59),(R Z3922 u106 106),Z947⟩⟩,⟨⟨Z186,(R u57 Z1251 57),(R u60 (R u52 Z2652 52) 60),(R Z4044 u114 114)⟩,⟨Z512,Z1568,Z3257,(R Z4139 u106 106)⟩,⟨(R u71 Z748 71),(R Z1868 u116 116),Z3615,(R u71 Z748 71)⟩,⟨(R Z1018 u116 116),(R u37 Z2294 37),Z3945,(R Z1018 u116 116)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1390 u89 89) u123 123),(R u126 Z2781 126),Z4065⟩,⟨Z575,Z1595,Z3324,Z575⟩,⟨Z796,(R u101 Z1939 101),Z3724,Z796⟩,⟨(R Z1075 u69 69),(R u126 Z2371 126),Z3968,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1174 71),Z2463,Z3992⟩,⟨Z410,(R (R Z1498 u89 89) u125 125),Z2856,Z4094⟩,⟨Z635,(R Z1656 u128 128),Z3428,Z635⟩,⟨(R u26 Z882 26),Z2060,Z3881,(R u26 Z882 26)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1222,Z2594,Z4012⟩,⟨Z477,(R u126 Z1535 126),(R u57 Z3118 57),(R Z4120 u114 114)⟩,⟨Z704,Z1788,Z3566,Z704⟩,⟨Z958,(R (R Z2220 u105 105) u123 123),(R Z3927 u114 114),Z958⟩⟩,⟨⟨Z247,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u60 (R u52 Z2661 52) 60),Z4050⟩,⟨Z525,Z1580,(R (R Z3262 u123 123) u128 128),Z4143⟩,⟨Z758,(R u101 Z1891 101),Z3651,Z758⟩,⟨Z1025,(R u101 Z2317 101),Z3949,Z1025⟩⟩,⟨⟨(R u71 Z330 71),Z1425,(R u126 Z2794 126),Z4069⟩,⟨Z588,Z1605,Z3333,Z588⟩,⟨Z800,(R u37 (R u7 Z1971 7) 37),Z3756,Z800⟩,⟨Z1102,Z2404,Z3973,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1184,Z2479,Z3998⟩,⟨(R (R Z436 u89 89) u105 105),Z1502,Z2895,Z4102⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1672 1) 37),Z3437,(R Z647 u69 69)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z2140 u44 44) u58 58),Z3899,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1226,(R (R (R Z2641 u113 113) u116 116) u123 123),Z4035⟩,⟨(R (R Z492 u90 90) u106 106),(R u126 Z1546 126),(R u126 (R u122 Z3202 122) 126),Z4125⟩,⟨(R u7 Z725 7),Z1817,Z3572,(R u7 Z725 7)⟩,⟨Z970,Z2256,Z3931,Z970⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1363 u28 28) u59 59),(R u60 (R u52 Z2665 52) 60),Z4055⟩,⟨Z538,Z1584,(R u64 (R u60 Z3281 60) 64),Z4149⟩,⟨Z770,(R u101 (R Z1904 u69 69) 101),Z3670,Z770⟩,⟨Z1054,Z2342,Z3956,Z1054⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1443 u90 90) u124 124),Z2806,(R Z4073 u114 114)⟩,⟨Z597,(R u64 Z1616 64),Z3352,Z597⟩,⟨Z804,(R u101 (R u71 Z1997 71) 101),Z3820,Z804⟩,⟨Z1128,Z2414,Z3979,Z1128⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2218846 ok2218846)
