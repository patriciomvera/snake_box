import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139653278580836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 5973286937) (lf 3293511)) (node (lf 1187975) (lf 101717107974297) (lf 15906676933) (lf 12214255623)) (node (lf 84022336846697872777953286) (lf 11806208975238779502624) (lf 13503584176538449985582) (lf 13087637548)) (node (lf 53328528777241) (lf 13758931085) (lf 1040509) (lf 1966144))) (node (node (lf 2483200005) (lf 12819243183) (lf 14967070875) (lf 3539285)) (node (lf 14026940553) (lf 68723839311931) (lf 1071984270166769830) (lf 15301927012)) (node (lf 10330573015638421454856) (lf 125907571875973) (lf 132507192074417) (lf 13087703092)) (node (lf 1351717) (lf 132505178579089) (lf 3326211) (lf 1966275))) (node (node (lf 1122439) (lf 16174686353) (lf 123710025162911) (lf 3408231)) (node (lf 46731190509587) (lf 103916399665309) (lf 1080992019110461640) (lf 10201194520)) (node (lf 102814874558611) (lf 8486466157489704943750) (lf 2072805) (lf 12214460470)) (node (lf 15369281669) (lf 12544200349672429731860) (lf 3326223) (lf 14362001487))) (node (node (lf 13490135177) (lf 1499191) (lf 1013431976446263456) (lf 3449251)) (node (lf 99516339658901) (lf 35738356211743) (lf 132507057873125) (lf 109961632350236)) (node (lf 4228128799) (lf 8560262138234951729288) (lf 206716105719896) (lf 123157785346106)) (node (lf 15637733541) (lf 1777753) (lf 3424565) (lf 138552693194836)))) (node (node (node (node (lf 1597573) (lf 16913399932) (lf 1597573) (lf 1597573)) (lf 90673421238059478307602444) (lf 123709622509769) (lf 3490121)) (node (lf 1433735) (lf 1531963) (lf 1892455) (lf 1105984)) (node (lf 100615985504407) (lf 811075) (lf 140203907735783) (lf 116559775957036)) (node (lf 123705863954589) (lf 647239) (lf 1024097) (lf 13423370312))) (node (node (lf 11074084997) (lf 16040452267) (lf 53332555767885) (lf 3490135)) (node (lf 7674638256168252833928) (lf 68723570860077) (lf 57731273498697) (lf 16912449543)) (node (lf 6789122479188201341064) (lf 7822338331541218279556) (lf 1085498367919587504) (lf 116560312827956)) (node (lf 29140078338053) (lf 132506252353681) (lf 3514795) (lf 13422420040))) (node (node (lf 1122313) (lf 3557187603) (lf 140202699579551) (lf 3244397)) (node (lf 29138736029701) (lf 139100906021021) (lf 7449960547) (lf 125354526933016)) (node (lf 981886983952621714) (lf 57729259986953) (lf 1876149) (lf 123157516910646)) (node (lf 56628540203047) (lf 14295802005) (lf 3408153) (lf 15435874383))) (node (node (lf 86321394720901) (lf 11437512784544503578662) (lf 6778806307) (lf 3187075)) (node (lf 117110136316053) (lf 105015911309471) (lf 139104127639725) (lf 117658213859356)) (node (lf 10805829787) (lf 1794253) (lf 8255135803) (lf 138550948364346)) (node (lf 15637880999) (lf 48934106603545) (lf 3359031) (lf 126458199326806)))) (node (node (node (lf 1597587) (lf 8707655931444491223180) (lf 123709622493337) (lf 3342667)) (node (lf 1140957193) (lf 104466222637226) (lf 108203214782563847118798918) (lf 647175)) (node (lf 118209782145171) (lf 55531042054213) (lf 140203773485231) (lf 126455380754476)) (node (lf 123705863938193) (lf 1695943) (lf 3162371) (lf 14228676692))) (node (node (lf 11074183301) (lf 35737416622125) (lf 68725718556701) (lf 3244383)) (node (lf 10403094675) (lf 35738221912093) (lf 15638257893) (lf 94568200896536)) (node (lf 7969822190145161576584) (lf 1630279) (lf 974947) (lf 126455917625396)) (node (lf 10773348923200854310916) (lf 5704933395) (lf 3211529) (lf 123158724870216))) (node (node (lf 9740205138888510980100) (lf 3959840803) (lf 53332690051105) (lf 3482023)) (node (lf 46732801187861) (lf 139100905906333) (lf 16040943787) (lf 139648178307096)) (node (lf 103914654638235) (lf 99135754527523827993837576) (lf 974951) (lf 138550679928886)) (node (lf 15503515811) (lf 103367511432038939215151126) (lf 3522845) (lf 16913129596))) (node (node (lf 112711552868493) (lf 105015777091735) (lf 57731139264581) (lf 10200743943)) (node (lf 1237015) (lf 140200551833775) (lf 139104396091597) (lf 16107405340)) (node (lf 10671579287) (lf 1053962173398220994) (lf 2089087) (lf 13422362688)) (node (lf 1044931881714614408) (lf 5973401625) (lf 3359035) (lf 125359358771296)))) (node (node (node (lf 872488965) (lf 3288719399) (lf 977398781112287384) (lf 3375445)) (node (lf 10805715085) (lf 1548349) (lf 130857454854342) (lf 14362001415)) (node (lf 1253401) (lf 97926090784102505085681668) (lf 132507192107241) (lf 100067638165556)) (node (lf 2617548835) (lf 123709085556937) (lf 3227907) (lf 15033983072))) (node (node (lf 73735) (lf 16174686383) (lf 123710025195735) (lf 3391845)) (node (lf 15944596496403) (lf 68723570810925) (lf 132506789388489) (lf 10201071640)) (node (lf 10404368998033204142098) (lf 98531217821735768159698950) (lf 811091) (lf 102266795671606)) (node (lf 12148121765) (lf 46734814781461) (lf 3162383) (lf 138551887888456))) (node (node (lf 10268778629) (lf 1387137825643986964) (lf 123709958062288) (lf 3252619)) (node (lf 117108257235091) (lf 1564735) (lf 68726792429645) (lf 102265050841116)) (node (lf 846764701413228684) (lf 119311039013061) (lf 7986798679) (lf 109963645616186)) (node (lf 127005875298467) (lf 999917878962077846) (lf 3457325) (lf 123159530176596))) (node (node (lf 918828892453707908) (lf 104465954168982) (lf 13134568226422340206660) (lf 11543085063)) (node (lf 47830836387863) (lf 4362592317) (lf 139104127393965) (lf 100067101294636)) (node (lf 14966841503) (lf 7315628109) (lf 17114710206) (lf 14362001472)) (node (lf 32438747504683) (lf 5973385289) (lf 3440961) (lf 139653010145376))))) (node (node (node (node (node (lf 1106053) (lf 16108011622) (lf 1106053) (lf 1106053)) (lf 1053937981860438178) (lf 123709622509781) (lf 3342663)) (node (lf 1302673) (lf 12416639129) (lf 130307497435301) (lf 12214919222)) (node (lf 84023517438318590189256710) (lf 565315) (lf 132507192090855) (lf 109962706092076)) (node (lf 35736342700049) (lf 15906480269) (lf 8523849825) (lf 16912449600))) (node (node (lf 4630683653) (lf 16040468655) (lf 14899962010) (lf 3359063)) (node (lf 11879587985) (lf 33539064504365) (lf 130857387475110) (lf 15436144742)) (node (lf 10330573015638421438472) (lf 117111747289221) (lf 132507057856721) (lf 109963242962996)) (node (lf 29140078338083) (lf 132506252353737) (lf 3350935) (lf 16912449603))) (node (node (lf 1237127) (lf 3691421747) (lf 140202833862815) (lf 3457383)) (node (lf 46732801122323) (lf 139100906021045) (lf 1925227) (lf 116558433779736)) (node (lf 120409073885339) (lf 1646665) (lf 2072789) (lf 13893025846)) (node (lf 8412526040113556504708) (lf 12544182333624451366932) (lf 3211543) (lf 15033172047))) (node (node (lf 1155085) (lf 30239992635415) (lf 123709555343520) (lf 3473785)) (node (lf 117108525703317) (lf 69823216705591) (lf 139104396091627) (lf 10469629980)) (node (lf 4228112407) (lf 8560262142083443769480) (lf 8389615675) (lf 125356808634426)) (node (lf 12416589991) (lf 53332287348821) (lf 3473717) (lf 139652204838996)))) (node (node (node (node (lf 1204359) (lf 17047617662) (lf 1204359) (lf 1204359)) (lf 130303739125925) (lf 123709622509721) (lf 3195211)) (node (lf 1433759) (lf 94905178124558541550665770) (lf 57731273482311) (lf 1597575)) (node (lf 118208171548823) (lf 1614019) (lf 132507192058031) (lf 117659287601196)) (node (lf 123705863954585) (lf 778319) (lf 1024065) (lf 647235))) (node (node (lf 10000375941) (lf 12819226791) (lf 68725987057749) (lf 3539287)) (node (lf 1204243) (lf 35738221977645) (lf 7047274569) (lf 16912539772)) (node (lf 7969714099905612644488) (lf 8412634141899923931268) (lf 1085498367919390896) (lf 117659824472116)) (node (lf 55528894341157) (lf 8855378520966094717072) (lf 3547567) (lf 13893173320))) (node (node (lf 40133852209157) (lf 3959873587) (lf 8265145767599913156766) (lf 3285391)) (node (lf 46730922074117) (lf 103915996946589) (lf 7449960491) (lf 126454038577176)) (node (lf 1286173) (lf 57729259970569) (lf 1745077) (lf 125356540198966)) (node (lf 10846928735012479320070) (lf 118761551593620) (lf 3490073) (lf 1966159))) (node (node (lf 95117487743109) (lf 11437512784544503578646) (lf 7181492323) (lf 3219847)) (node (lf 99516339626117) (lf 140200551866551) (lf 139104396091621) (lf 123155772080156)) (node (lf 10805829783) (lf 1925325) (lf 2072701) (lf 139650460008506)) (node (lf 15637717129) (lf 6510288983) (lf 3408183) (lf 16107880534)))) (node (node (node (lf 1597603) (lf 8707709974640019669132) (lf 119311307448473) (lf 3178833)) (node (lf 2214731785) (lf 104466222637210) (lf 108203214782563847118798886) (lf 1105999)) (node (lf 118209782210711) (lf 55530236715013) (lf 140203773452463) (lf 16107536428)) (node (lf 123705863905425) (lf 1827023) (lf 3187075) (lf 14362001475))) (node (node (lf 13221666949) (lf 1369121227842879504) (lf 105181121531399715726917660) (lf 3318163)) (node (lf 10403111059) (lf 68723839311917) (lf 132506789404873) (lf 98966247473176)) (node (lf 7969822190145161560200) (lf 56630687899719) (lf 974931) (lf 16107601972)) (node (lf 11611185315) (lf 6107619411) (lf 3326217) (lf 125357748158536))) (node (node (lf 84122371432581) (lf 1482805) (lf 123710025179345) (lf 3359091)) (node (lf 46732801122309) (lf 851282596235411612) (lf 130857723322538) (lf 94568469331996)) (node (lf 6936696433977169445004) (lf 99135754527527676485877768) (lf 974935) (lf 139650191573046)) (node (lf 12282355879) (lf 103367511405016791359471638) (lf 3178789) (lf 17046683727))) (node (node (lf 95118293049477) (lf 105015642742935) (lf 59930430971973) (lf 10201653272)) (node (lf 30238247673875) (lf 140200551833759) (lf 139104396091565) (lf 138548935098396)) (node (lf 12819095707) (lf 7315529805) (lf 8523833439) (lf 647232)) (node (lf 1044936279761125512) (lf 53332287332425) (lf 3277119) (lf 126458870415456)))) (node (node (node (lf 1409359877) (lf 7449485359) (lf 1794139) (lf 3391829)) (node (lf 14026940557) (lf 35738222026805) (lf 130857454854310) (lf 14362402902)) (node (lf 18143619768341) (lf 117111747322053) (lf 132507192107217) (lf 102266661453876)) (node (lf 11208532131) (lf 132505178579145) (lf 3252619) (lf 15302418532))) (node (node (lf 188423) (lf 11879686289) (lf 140202833862875) (lf 3457381)) (node (lf 29138736029715) (lf 68723570810909) (lf 16175145189) (lf 10201096216)) (node (lf 87421711769747) (lf 127008023060679) (lf 811059) (lf 12214337590)) (node (lf 11611185285) (lf 48933972254741) (lf 3211535) (lf 139651399532616))) (node (node (lf 10268844169) (lf 11363464594523139899412) (lf 1013431976446263456) (lf 3375481)) (node (lf 99516339626131) (lf 35738356244535) (lf 68726792429613) (lf 10469507100)) (node (lf 846763051944411276) (lf 8560262142083443769540) (lf 7986798647) (lf 13893058618)) (node (lf 127005875364007) (lf 122060287959190) (lf 3244337) (lf 125358553464916))) (node (node (lf 253969) (lf 101167352037526) (lf 13134568226422340206628) (lf 11543830572)) (node (lf 47832447000599) (lf 4362592305) (lf 9298240007368016167116) (lf 102266124582956)) (node (lf 1318945) (lf 14027432133) (lf 17114579134) (lf 15033172032)) (node (lf 102816082665643) (lf 48933972287513) (lf 3522881) (lf 126459138850916))))) (node (node (node (node (node (lf 1204357) (lf 138553901154406) (lf 1204357) (lf 1204357)) (lf 1053944579064422562) (lf 119311441764553) (lf 3375433)) (node (lf 1433745) (lf 12416622745) (lf 15369543845) (lf 12483354682)) (node (lf 100615582834835) (lf 581699) (lf 140203907735787) (lf 11543371820)) (node (lf 53330676293657) (lf 1062963875027648652) (lf 1040481) (lf 17046683712))) (node (node (lf 4630814725) (lf 11745452199) (lf 53332555817045) (lf 3408215)) (node (lf 14027071633) (lf 33539064504349) (lf 1908841) (lf 1966087)) (node (lf 88520954929301) (lf 125908377182341) (lf 132507057660081) (lf 12080242740)) (node (lf 55528357404707) (lf 123709085524113) (lf 3416479) (lf 16913031292))) (node (node (lf 1368199) (lf 3959857203) (lf 140202699612375) (lf 3539303)) (node (lf 29139004497941) (lf 103916399599773) (lf 7449976939) (lf 117657945423896)) (node (lf 981871590655615122) (lf 48933166964805) (lf 2072757) (lf 116560447045686)) (node (lf 1368103) (lf 12544200349672429617172) (lf 3277079) (lf 15301640271))) (node (node (lf 9887797112474236461060) (lf 34638307581975) (lf 6913040483) (lf 3506553)) (node (lf 99516071190661) (lf 96114251522628260181950494) (lf 132507057873069) (lf 13892812828)) (node (lf 6375596055) (lf 8560262142083443753096) (lf 8523833403) (lf 126456320278586)) (node (lf 15637815463) (lf 48934106603593) (lf 3506485) (lf 123159664394326)))) (node (node (node (node (lf 1335431) (lf 139654889193596) (lf 1335431) (lf 1335431)) (lf 130303739076749) (lf 119311441666201) (lf 3244363)) (node (lf 927837191354318982) (lf 94905178124558541550665754) (lf 57731273252903) (lf 13422362631)) (node (lf 118209782161559) (lf 1630403) (lf 140203907735727) (lf 123156845821996)) (node (lf 88521223381137) (lf 909391) (lf 8389402689) (lf 1597519))) (node (node (lf 11074117765) (lf 16040583343) (lf 53332555767837) (lf 3277149)) (node (lf 1543675923) (lf 35738221977629) (lf 7047258185) (lf 17046757502)) (node (lf 7969822190145161576596) (lf 8412670170696942895236) (lf 1085498367650955440) (lf 123157382692916)) (node (lf 55528357404677) (lf 5839167571) (lf 3383707) (lf 116561655005256))) (node (node (lf 40133852274697) (lf 3691405347) (lf 9371954918371161129118) (lf 3309935)) (node (lf 46732801155093) (lf 139100905971885) (lf 16040960235) (lf 16107372568)) (node (lf 85837127663781805736280084) (lf 99135754527527676485877828) (lf 138553767657652) (lf 126456051843126)) (node (lf 10847144907794593103878) (lf 1761367) (lf 3522841) (lf 1966287))) (node (node (lf 95118293082253) (lf 11437512780695877238806) (lf 6913024035) (lf 3416479)) (node (lf 117108525670533) (lf 140200551866543) (lf 132507057823949) (lf 125354795368476)) (node (lf 12819112095) (lf 1794243) (lf 16980484285) (lf 548928)) (node (lf 828759099600830600) (lf 5973401673) (lf 3506487) (lf 138552827412566)))) (node (node (node (lf 873787397950718084) (lf 8707709976289488437388) (lf 123709622395033) (lf 3244369)) (node (lf 3288473609) (lf 103366643761306) (lf 108203214755541699262988326) (lf 1695879)) (node (lf 6715326495144419672198) (lf 55531042086981) (lf 8855513644349823500462) (lf 138550008840236)) (node (lf 725166411895472272) (lf 1958095) (lf 3195139) (lf 14362894422))) (node (node (lf 13221798021) (lf 11879702701) (lf 1826911) (lf 3514795)) (node (lf 84672462880915) (lf 68723839311901) (lf 16175145191) (lf 100065759117336)) (node (lf 1269787) (lf 98530627489893313900199942) (lf 974899) (lf 138550545711156)) (node (lf 12148056227) (lf 5839151123) (lf 3178765) (lf 126457259802696))) (node (node (lf 9731907717) (lf 1387141674136125476) (lf 123710025179297) (lf 3391859)) (node (lf 86321931657363) (lf 1135011022429913260) (lf 1941613) (lf 98966515908636)) (node (lf 720662262378037388) (lf 99135754527527676485861384) (lf 974903) (lf 12482773050)) (node (lf 15503581351) (lf 103367511432038939215052822) (lf 3211559) (lf 17047347326))) (node (node (lf 112711552966797) (lf 855785096552431766) (lf 57731139018789) (lf 10469212167)) (node (lf 47830433718291) (lf 860289795624386718) (lf 132507057627309) (lf 139648446742556)) (node (lf 14966579355) (lf 6241755205) (lf 140203773386943) (lf 1695808)) (node (lf 1044936280432230536) (lf 6510288981) (lf 3350935) (lf 16107962464)))) (node (node (node (lf 2483101701) (lf 4228243495) (lf 6376104027) (lf 3473749)) (node (lf 10805715081) (lf 35738222026797) (lf 1071984270166769830) (lf 15033171975)) (node (lf 10330573015638421454868) (lf 112713432342661) (lf 132507192107185) (lf 12080119860)) (node (lf 11476983971) (lf 132506252353741) (lf 3260675) (lf 15435874371))) (node (node (lf 319495) (lf 16174686381) (lf 123710025195679) (lf 3506533)) (node (lf 46730922074131) (lf 68723570745373) (lf 15638241481) (lf 13087473688)) (node (lf 102815008792731) (lf 7896134315035445444742) (lf 679987) (lf 13087719478)) (node (lf 15369347237) (lf 51132995510293) (lf 3260687) (lf 14227767375))) (node (node (lf 110511187435657) (lf 1387141674136010772) (lf 123709958062240) (lf 3408249)) (node (lf 117108525670547) (lf 35738356244527) (lf 59930162339885) (lf 10469531676)) (node (lf 846764701413179532) (lf 7969930299079227113608) (lf 7986667575) (lf 116560715481146)) (node (lf 8486322024707295297670) (lf 118761685827734) (lf 3375413) (lf 126458065109076))) (node (node (lf 647185) (lf 104465886920854) (lf 13134550210374361710628) (lf 12080021511)) (node (lf 47832446984211) (lf 4362592289) (lf 8855504637150434525356) (lf 11543248940)) (node (lf 35736342749209) (lf 15906513101) (lf 140203706269886) (lf 15301640256)) (node (lf 129204361732267) (lf 5973385241) (lf 3547567) (lf 16107995236))))) (node (node (node (node (node (lf 1335429) (lf 139653412798566) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 119311441764505) (lf 3457353)) (node (lf 1302663) (lf 101717040857240) (lf 1062977070777794724) (lf 524295)) (node (lf 118207768879251) (lf 680003) (lf 132507192090799) (lf 13892943916)) (node (lf 88521357631641) (lf 663631) (lf 1040449) (lf 13422362691))) (node (node (lf 10000343173) (lf 12819226795) (lf 51133398294557) (lf 3473751)) (node (lf 14027202705) (lf 68723570860085) (lf 7047274597) (lf 1966215)) (node (lf 119307280507029) (lf 8412670172896167502018) (lf 1085498367919587536) (lf 13893009460)) (node (lf 55528894275619) (lf 132505178546321) (lf 3449251) (lf 17047249022))) (node (node (lf 1630343) (lf 3557187619) (lf 140202699612319) (lf 3178861)) (node (lf 46731190542357) (lf 139100906021037) (lf 8255283307) (lf 123155503644696)) (node (lf 981886983952629915) (lf 40136939708425) (lf 1876181) (lf 117659958689846)) (node (lf 56628540137507) (lf 14564368581) (lf 3375385) (lf 15302516836))) (node (node (lf 9887797121270329483268) (lf 11437260579116744491030) (lf 7181475939) (lf 3539321)) (node (lf 117108257235077) (lf 105015911309487) (lf 139104127639781) (lf 116558702215196)) (node (lf 6375858207) (lf 12175328519692063703106) (lf 8255266875) (lf 16107651130)) (node (lf 12416508041) (lf 5973401685) (lf 3522869) (lf 125358687682646)))) (node (node (node (lf 1335443) (lf 6936768500368374268044) (lf 123709622493385) (lf 3260747)) (node (lf 1187857) (lf 105015911211163) (lf 56631493189671) (lf 13422878792)) (node (lf 100615985488019) (lf 1613893) (lf 140203773485287) (lf 125355869110316)) (node (lf 123705863938201) (lf 1712335) (lf 794689) (lf 14227767363))) (node (node (lf 13221601413) (lf 1450033) (lf 51132995575837) (lf 3211615)) (node (lf 10134659219) (lf 68723839311925) (lf 132506789404901) (lf 85772107743256)) (node (lf 7969822186296669536392) (lf 8412670172895966150788) (lf 1085497268139327664) (lf 125356405981236)) (node (lf 55528894275589) (lf 6107603027) (lf 3178761) (lf 117661166649416))) (node (node (lf 9739988966106397196292) (lf 3691405331) (lf 1843297) (lf 3342703)) (node (lf 46731190509573) (lf 139100905971869) (lf 15906726059) (lf 138548666662936)) (node (lf 85837127663781805736230924) (lf 99135164195684672269221896) (lf 1040503) (lf 16107618358)) (node (lf 12282290339) (lf 103367511432038939215151174) (lf 3277083) (lf 16912449615))) (node (node (lf 112710479126669) (lf 11437512784544503480342) (lf 1876069) (lf 3383707)) (node (lf 7822230218758660702340) (lf 140200551866527) (lf 132507057823917) (lf 126454307012636)) (node (lf 14966595743) (lf 1925339) (lf 16980476092) (lf 1597504)) (node (lf 1044936280432230564) (lf 48934106505241) (lf 3522871) (lf 139652339056726)))) (node (node (node (lf 1089541) (lf 1433647) (lf 1008925627905638600) (lf 3342673)) (node (lf 5435957257) (lf 104466155389082) (lf 108203214782563297027211302) (lf 14228185172)) (node (lf 7895918115861830975622) (lf 55531042021381) (lf 9372022478413690945710) (lf 139649520484396)) (node (lf 1335331) (lf 12396644407632502292496) (lf 3219847) (lf 15033172035))) (node (node (lf 7231862348606289805445) (lf 132503030849709) (lf 105785658228184424664121374) (lf 3375461)) (node (lf 1220629) (lf 33538661785629) (lf 15638257865) (lf 102264782405656)) (node (lf 32437539397651) (lf 98531217785703672605851654) (lf 1007699) (lf 139650057355316)) (node (lf 15369281699) (lf 1744981) (lf 3244301) (lf 16107765832))) (node (node (lf 110510650499205) (lf 1387141674136125460) (lf 123709622460577) (lf 3539315)) (node (lf 99516071190675) (lf 1135011022027194524) (lf 59930565189677) (lf 100066027552796)) (node (lf 846764701413228692) (lf 128107668906183) (lf 8523800663) (lf 13087752250)) (node (lf 15503646887) (lf 122060287959238) (lf 3309863) (lf 117661971955796))) (node (node (lf 918828891648401540) (lf 104465954168998) (lf 59930162274341) (lf 10470088732)) (node (lf 30238650343447) (lf 1144019320927797406) (lf 139104127590605) (lf 98967589650476)) (node (lf 12819095703) (lf 7315497029) (lf 17114710238) (lf 14227767360)) (node (lf 1044936280432214152) (lf 53332287332377) (lf 3375425) (lf 138553498501216)))) (node (node (node (lf 4630585349) (lf 7449468967) (lf 6241869851) (lf 3490133)) (node (lf 11879456905) (lf 35738222026781) (lf 127558852591782) (lf 15033491552)) (node (lf 10330573011789929414664) (lf 117111478853765) (lf 132507192074449) (lf 12080144436)) (node (lf 93469629776035) (lf 123709085556881) (lf 3285391) (lf 15436636262))) (node (node (lf 581639) (lf 132503030833297) (lf 140202833862871) (lf 3359079)) (node (lf 29139004465171) (lf 103916399665325) (lf 16175145161) (lf 109961363914776)) (node (lf 120407194837147) (lf 8486430125394151096454) (lf 13651140118577370775602) (lf 109963377180726)) (node (lf 12148056197) (lf 12544200349672429731908) (lf 3293455) (lf 14228774996))) (node (node (lf 13490069641) (lf 846777897163456660) (lf 123709957996704) (lf 3424633)) (node (lf 86321931657349) (lf 35738356211759) (lf 13429788191944845393964) (lf 13087506460)) (node (lf 2214846487) (lf 8560226109437932765320) (lf 860249) (lf 117660227125306)) (node (lf 11879637157) (lf 122060220711062) (lf 3391797) (lf 16107864148))) (node (node (lf 9961593105864873607174) (lf 12416639157) (lf 13134568226422339960868) (lf 12080701492)) (node (lf 47832447049751) (lf 4362575905) (lf 1957999) (lf 11543273516)) (node (lf 35736342732825) (lf 15906480325) (lf 140203706269886) (lf 15435874368)) (node (lf 102815948431523) (lf 6510288921) (lf 3178821) (lf 138553766936676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203e3fe84a71005 0x20463eb83eb0fb1 0x204e1f583ff0d89 0x205625a81d703e9) (w 0x205e25381d70f69 0x20660c881890119 0x177a40dc23d0a51 0x207e32e881d8cda)) (q (w 0x1dc2410c66d0cb9 0xea404648238b16 0x208e41187b8904b 0x168600085a30b41) (w 0x209e1d482410a59 0x1782414c48303ed 0x19742b045a78b4e 0x166432c860c8bc3))) (q (q (w 0x186a32cc00106ce 0xbac169482b8cda 0x20be078826a905b 0x95a2fdc5ab0bf5) (w 0xea422c48318486 0x15841f0858f0f62 0x1c0c0d587b29067 0x18ea41ac4f309d6)) (q (w 0x20e62f188378ca2 0x20ee000859b0b31 0x53403381370b6e 0xbac39f4067829e) (w 0x4de12282430eb2 0x1fc2ca866b0b75 0x19bc2f4414d8002 0x16de337863e829f)))) (q (q (q (w 0x1d642b3856906cd 0x1fc047808d05de 0x165c2cd85bb0c1a 0xc5400085950b32) (w 0x1a3423d8479035e 0x1a3c3d587a90f0e 0x164c32384de8b2f 0x41df859106f2)) (q (w 0x11de0d581af08ee 0x9542c9c2990add 0x165c26a84c708ee 0x3f407f81c9038e) (w 0x18e413582690a7e 0x17a432985df0c36 0x196c32e85ad0b4a 0x1a341f383ad0ac2))) (q (q (w 0x119416c856b0f0e 0x3f612184a70aa2 0x1584135814f0cb5 0xf5c1ef83e101e2) (w 0x143412180fd0f5e 0x1a3c3d58789067e 0x154416c85430f5a 0x15dc28487b5094e)) (q (w 0x151439185410f66 0xb4410a40fd8af6 0x1c0c370824100da 0x68441a81ab01a2) (w 0x16942ef825504ae 0x91414d88330cba 0xbcc3b88759011a 0x129c07e873f05d6))))) (q (q (q (q (w 0x1eb43d987230aa2 0x150c2a085450af6 0x1ed4286868f0f56 0x117a07ec5770a12) (w 0x16a430f44778752 0x3f607e8822898f 0x165e120805b03e9 0x179c2b085ab0ccd)) (q (w 0x7760ce81dc8b33 0x17022cdc1ab04a9 0x8522d1c07f0b46 0x19a42d745a980da) (w 0x16b603f80510b72 0x2322e0c6530a7d 0xf9c3d7461f8326 0x162c3dc463f8f5a))) (q (q (w 0x1eae26385e48c8f 0x177e2ef866d0b91 0x1eba419c5ab0bcd 0x5cc211483587e2) (w 0x5c40598114907b 0x21062db865a907f 0x197a421c4b10935 0x12ec3db465f8cc2)) (q (w 0x17be2d585ee8cc3 0xd9c2dd866b0c15 0x19bc2e3484580fe 0x5122f4c11d0bd2) (w 0x152c3f0484782ea 0x19843d948498a8a 0x212e1fa83c48cc3 0x1d5e3ab86850029)))) (q (q (q (w 0x213634b87bf0119 0x213e23284a708f9 0x14fa428c3a306c5 0x1e4400a4853875a) (w 0x2156415865c8f23 0x10b442548578786 0x104c06c812e9097 0x1bf411e878090b3)) (q (w 0x217642a856090b7 0xf9c42fc3ad0785 0xd841bd832e90c3 0x66c0e1486386c6) (w 0x212a432c1f703ea 0x18e2425c3f510ba 0x208431c48678cda 0x176632885d89043))) (q (q (w 0x2322e8c5ab0ba1 0x21ae110886982da 0x18ee31d86510c39 0x21b62aa824304d1) (w 0xd8241cc83908f9 0x54437c30b061a 0x21ce121825890e3 0x9ea43ac83304b1)) (q (w 0xcec1ee4877839e 0x21ee284857890f3 0x1d8243ec5411011 0x75c0f9487f858e) (w 0x220e17982789103 0x221611e84f30a5d 0x232443c1b703e5 0x6f40fb4889844e)))))) (q (q (q (q (q (w 0xabc38a488b847a 0x1eac1e1488d8556 0x22460e9808c911f 0x66e0fa819b03ed) (w 0x224e155829b0df5 0x118a44ac58f0fe9 0x225e0c783a3082a 0x4aa44cc39908c5)) (q (w 0x9e2209c41301c6 0x5b4444489b85d6 0x1bd2444c293052a 0xb64149489d8b0e) (w 0x22860ff8294913f 0x15ea171c2e30f09 0xbbc04648a3887e 0xa743b448a585da))) (q (q (w 0x22a61738290914f 0xd9a455c2bf0525 0x7ec454460b8c16 0x4f417482929153) (w 0x22be454808d115b 0x22c628682390a59 0x22ce12b853d0785 0xd3245ac0cd07f6)) (q (w 0xf4204bc351012e 0x132423c48b7875a 0x12dc19e44c5898a 0x19ac2ca44c98682) (w 0x22ee232847a9173 0x22f6122829b04a9 0x117422c816d1049 0x19dc2bb857b0a1a)))) (q (q (q (w 0x10fc37883e10dca 0x22fe1d3808c904b 0x1bac460c58f0db5 0x1b6a412c8251187) (w 0x231e37988c58b16 0x1ba41f386e70a86 0x14ba412c561104a 0x161c36d48c9897e)) (q (w 0x209641288cb8dea 0x10fc37885090aed 0x1544377854f0dea 0x230c41285530dd2) (w 0x230e1878860904b 0x232466c1d7093d 0x10ec2bb48cf8472 0x234e21c83d691a3))) (q (q (w 0x141446ac4e30a4d 0x15dc0bc808c91af 0x22c428488270af2 0x129c37886ef0746) (w 0x1b9433b85410dda 0x209446086eb094a 0x15da465c8c71196 0x126419e88d9887e)) (q (w 0x1b6c2c386f50a12 0x129437286df0cee 0x1bbc37888c10dd6 0x209446586e10956) (w 0x5bc051808c8dcb 0x16f432585f2904b 0x188a172c07f05ca 0x33412e45f38cde))))) (q (q (q (q (w 0x230640f82548c47 0x187a465c10d04f5 0x804109461f8316 0x18d42e548db858e) (w 0x47446ec6650b97 0x8940ce820491bf 0x238e03a821491c3 0x167e1b3859f0c1d)) (q (w 0x2262307c1cf04ed 0x13c44054899882a 0x239e2c787f891cb 0x23a6086828304f1) (w 0xfe4475c4ab0ac1 0x20e445e48ed8aa2 0x23c606683c291df 0x15ba479c07502b9))) (q (q (w 0x154440348f585a2 0x23e6086827891ef 0x217a47dc3110789 0xfcc47d48fd8622) (w 0x11f429c83c291f7 0x34421688fa91ff 0x1146228811c9203 0x194a481c10d07b9)) (q (w 0xf0c42986190cde 0x194e23283ad0ab2 0x23fa429c46508f1 0xd9a31cc61b0c72) (w 0x15543a9460d8c1a 0x241e088827a920b 0x14cc23e863b0785 0x169432e85610a62)))) (q (q (q (w 0x21541e045318c72 0x16962a983ad0ac2 0x158231cc58f0f09 0x13e447148558cb6) (w 0x18e631c87f89213 0x6ac460c8c10ac1 0x243623284909217 0x1fa487c5df0245)) (q (w 0x16ac2e645bb8b76 0x124427f852a8b57 0x244619984948b9b 0x244e07d855d04d5) (w 0x214a48ac53d0781 0x71413d48538622 0x3dc079814c922f 0x246629b83c081ef))) (q (q (w 0xc441e1863b08f1 0x48a48dc3ad07ca 0x314091491d819a 0x9e41158868923f) (w 0x79c13e486984f6 0xa9412b492184f2 0x90c1364923818a 0x91414d8256924b)) (q (w 0x48c2ef8256924f 0x24ae266852c9253 0x1e121b3c61106cd 0x1eac1e04611855e) (w 0x142424c492d84ae 0x24c607883d2925f 0x24ce0eb806103e9 0x24d633485910001))))))) (q (q (q (q (q (q (w 0x24de036818d02b9 0x24e628484b30935 0x24ee120805f03e9 0x24f60ea850b0935) (w 0x83a49fc1ff033d 0x80a4a0c1b303fe 0x1a14046494389a2 0x10c02383de928b)) (q (w 0x14d4299892c928f 0x252e1f385609293 0x25360ea85130935 0x1dea4a7c3ad07a5) (w 0x16c05449518b12 0x25563d0837092a7 0x4c24abc5f30cb5 0xbcc0464959821a))) (q (q (w 0x9cc0f6495b85e2 0x257e2aa874c92bb 0x224247bc54f11ed 0x224613c82770212) (w 0x11f24b0c3ad0781 0x20ba1dcc5390772 0xcec1eb482f85b2 0x1414272852a92c7)) (q (w 0x259e02f80a892cb 0x25a625985090a59 0x1d1a197c30b065d 0x1f924b5c5530aaa) (w 0x1b1a4b6c3f507ce 0x24124b7c3f507fa 0x192c2de49058a9e 0x25c628785788b7b)))) (q (q (q (w 0x25ce27781bd090d 0x1c4a4bac5090a51 0xee41df49778976 0x25ee32e88ec92f3) (w 0x15e24bec4ad0ac1 0x804148497f8a0a 0x4ca4c1c2c51303 0x1d6c4a2498580c2)) (q (w 0x261e08683d8928b 0x9f24c4c50d0a55 0x95a4c5c043008a 0x19b42f3861b122a) (w 0x179e333865d0bfa 0x17f61f383fd0d89 0xa4230dc23b0119 0x8dc046491583fe))) (q (q (w 0x19bc2e04237847e 0xe8c20484588b83 0x174a4c7c43f131b 0x40d885910cd2) (w 0x264608882788b23 0x21aa4c9c53b08f5 0x19bc2f8486b8146 0x19be14685dd0be3)) (q (w 0x198e331883708fd 0x24cac05503d9 0x12940fa45958b2a 0x445c85c2932f) (w 0x16f62de807e8b87 0x22e61d680fb07a1 0x11724ccc33b0931 0x1194249499b887e))))) (q (q (q (q (w 0x20fe021883e933b 0xcfa114c2291285 0xe5428b433f861a 0xcf6186833c8a2f) (w 0x112a1a0c30d0681 0xc2c196444b8726 0xcae185832a865b 0x1132193c30b064d)) (q (w 0x25b4408444d8726 0x14561ca85149023 0x4520eec22503b9 0x10c08b41158086) (w 0xe3e1c783aa822f 0x2092194c30b0651 0x12d449e43ab8726 0x40e01d8102904b))) (q (q (w 0xcd21cbc387072d 0xfc19b4335807e 0xce601f8338866f 0x142027c039009d) (w 0xc0c18c40518072 0x10de1c584368633 0x732280c38d0a01 0xec08041cd807a)) (q (w 0x72e01e81ca8203 0x222a40bc4ad102d 0xc34264488b8976 0x22ee25388ba8993) (w 0x24ea46dc4e911b5 0xff448e493b897e 0x22e61f488b8923b 0x218a2d6c0390b59)))) (q (q (q (w 0xf9c2d2486390de 0x3de01d80f68b4b 0x2437c2831121 0x16e403f40018b3a) (w 0x1fe2df807e8b3b 0x14fa2dcc6550a7d 0x1944303453f8cae 0x181e32886428b7f)) (q (w 0x18a2304c6350c11 0x19b42dc46298c6a 0x1676334859c8b73 0x182a2cac66b0b29) (w 0x192c000460b8cd6 0x180631986008003 0x16ca03fc63300fd 0xc2c00a45b38bea))) (q (q (w 0xc3618680148617 0x521b6c36d0029 0x1e2400a45f58f1a 0x18d638080148c67) (w 0x52321c7a70029 0x1b7c00a464b8f36 0x19563cf80148ca3 0x5232bc7950029)) (q (w 0x1dbc00a46698e42 0x19b639e80148cd7 0x5235ec6bd0029 0x1e6400a46df8f4a) (w 0x563d080148e03 0xdc2008c01106e1 0x4c1b840098012 0xdc634583708027)))))) (q (q (q (q (q (w 0xcda19ac3050669 0xc1419c4337860a 0xcd61c483348673 0xce219bc389066d) (w 0xe4419f43398712 0xcf61c8833c867f 0x7721a0c3910681 0x11c18641dd808a)) (q (w 0x17d634985f4861b 0x13221b8c69506e1 0x1a3c31943918722 0x18ce33d86348993) (w 0x192a31ac6ad0c85 0x19dc32846438d42 0x194635186548c97 0x1e4232ac69b0cad))) (q (q (w 0x19fc33446578d2e 0x19ae344866a8cd3 0x1af2336c6830cd9 0x1aac36f46778ce6) (w 0x1a4e34f87008d17 0x22e200ac6a70029 0xb1445746958aba 0x183426c81b08d2f)) (q (w 0x6c649a883b0ba6 0x9aa26cc0110cad 0x15405445d38486 0x1b7e17582908d7b) (w 0x1b1214bc2eb052d 0x1afa380c3ed0802 0x17aa380c701106a 0x174c12b85eb903a)))) (q (q (q (w 0xfc432a47218486 0x2604008473d8cee 0xd427d82148edf 0xb142d444fb864a) (w 0x1e261d4852e8b53 0x5323c6c3a908c5 0x1e463cb87c30d3a 0x1e56162806d041d)) (q (w 0x1bea3ccc50f0931 0x1b623cdc29f0562 0x1e6e3cd86d3053a 0x1e7e2f6862907a5) (w 0x1d5a26cc01309b1 0x8223d0c0130022 0x4c319406380c6 0x36c0a447a58022))) (q (q (w 0x95a3d3c15d02b2 0x159c1454835819a 0x44004866a9123 0x2433448af8026) (w 0x190a45cc0130022 0x243d2493d8022 0x1c1e383871309e2 0x15ba2f5c5eb04b1)) (q (w 0x243d047a589e6 0x1a5422883c08f43 0x250e232849488a3 0x17cc2e584c708a1) (w 0xeb41fb85dd0bca 0x8b42bd43f781f6 0x17cc2e344518aee 0x24008866c92db))))) (q (q (q (q (w 0x1baa3a1c7430026 0x45a4cfc18502fe 0x3c408f40af815e 0x1c9e39388b89343) (w 0x47a45cc4f10f41 0x1bc24d1c03b0072 0x1dd445749a582fe 0x714078827c915f)) (q (w 0x136600484d8934f 0x3ba4d4c1c50935 0xc5c2ca40b18162 0x33449349ab8786) (w 0xebc20e83c0935b 0xc1c18183c2883b 0x167c3168432935f 0xf041ba83c28b3f))) (q (q (w 0x1c622cfc59f06eb 0x91441a49b18aaa 0x26d61d1845e9367 0x24f24dbc553116d) (w 0x1f1c27880130012 0x1f344aa47c78ffa 0x13de27584f70f9b 0x24f627984f90f99)) (q (w 0x1e024aac39d08bd 0x1f1a4dcc8af09e2 0x1efc26c47c789ee 0x24008868a89b3) (w 0x1ffa3dfc7d10026 0xdd41b347d18a92 0x26ee29b85670ad2 0x26f61838303077d)))) (q (q (q (w 0x1bac06d80eb0d25 0x270620087ac937f 0xa9e15082a70e39 0x126a0fec1fd09a5) (w 0x11a441d41d983b2 0x14142bb460d8c1a 0x271629c84949387 0x16e24e3c46708f1)) (q (w 0xf0a128c25108d2 0xcec3f245b98762 0x102423149c98f62 0x1fe43dd87ef0746) (w 0x217e1f4885e9397 0x19b636b80eb0cd9 0x12422f6c6290bd9 0xbac4bf49cd89fe))) (q (q (w 0x273e21f83d692ff 0x2746126824f0b29 0x53607c80f50299 0x274e1d983b50cb1) (w 0x9624eac3a306c9 0x20ac45a49d7911e 0x90446748b5903a 0x80e0ce8202919f)) (q (w 0x17b648985ed0d29 0x1a2a4ecc1410525 0x275a4edc9d9122a 0x9624ebc01d003e) (w 0x9447849dd835e 0x172440e882b04b2 0x32606489d70246 0x95a101c2250405)))))))) (q (q (q (q (q (q (q (w 0xa8438d42258f56 0x27342bb45c9855e 0x275e0c0811c939b 0x277e1e8896d0239) (w 0xefa4f0c5c10bb9 0x1c8231dc4790c76 0x20ac31249e3819a 0x149c111851693cb)) (q (w 0x16dc24842238a5e 0x279e29c84908a2f 0x1924f4c3ad079d 0x174a032c59d0b6a) (w 0x142425145b58bd2 0x2b605681008bd3 0x85410784cf0409 0x7d2080c1bb00e6))) (q (q (w 0x264c12a42058092 0x243e487825c93d7 0x27324f6c0c502fe 0x181c30e49cd886a) (w 0x2f4065859493df 0x3ec199894e817b 0x14f41e949f18ab6 0x27d6317843693e7)) (q (w 0x23b24fbc24304a9 0x17c1af49f98cb6 0x27f6410856093f7 0x12fc29649ff9176) (w 0x280e2c587549403 0x15e2502c13f0845 0x281e284857702f2 0x238a45fc969117e)))) (q (q (q (w 0xcc44f44a09847a 0x2836281849a9417 0x2362507c5031331 0x1dac3b08a118a12) (w 0x2182509c5870b1e 0x69c41d4a158622 0x1d94509875e942f 0x284e2b085510aa6)) (q (w 0x286612a853b08f9 0x15dc293843b1171 0x1d6c3b5850911ae 0x280c3b485871173) (w 0x1d9c1d184650eca 0x280e2c7876091af 0x11943b284b711ae 0x286e25a892e91af))) (q (q (w 0x1dac28488d9067a 0x163c2c387670ec2 0x11943b288d70d0a 0x13cc11e89748d0b) (w 0x1da43b3876b096a 0x9da46bc58b0b0e 0x1d924bac1d70506 0x235e0d586fb11ae)) (q (w 0x86610d82190925 0x1974419882b1165 0x34418883f90cce 0x1da210dc2ad11da) (w 0x1d74459c58b0a86 0x1d6446b821b143b 0x1d641fc8a1c8437 0x284e509876691af))))) (q (q (q (q (w 0x1d7435b84110795 0x2dc06880c5061e 0x20cc433825d08fa 0x235c50986670cba) (w 0x1a14156858f0ec2 0x86e10d8759095a 0x5ae099816b025d 0x4c2342c2831029)) (q (w 0x220246bc2830212 0xe8c45c48818506 0x162c2c387690ece 0x86c25b858f0ec2) (w 0x275403086b69173 0x284c18783e107fa 0x207441b865d109e 0x1bec0d5825d0bc6))) (q (q (w 0xe8c25384bf110a 0x1d842c587690ece 0x34445c87650b1e 0xab410d88b30eba) (w 0x1ade410847a8437 0xc6649a85ff0631 0x17fe18883f90a61 0x22ce086840707b9)) (q (w 0x183245cc10510b1 0xadc485446788ce 0x1d52306c5550486 0x1adc2b0421b8436) (w 0x11e235bc5350a76 0x1692485c3c30a72 0x155446045a581a2 0x102c08a49d58486)))) (q (q (q (w 0x195421f83df07ae 0x4560088013061a 0x67e113822b033d 0x128625b833b0941) (w 0x127a509c0c504ad 0x28760e081b7061a 0x287e15d82ad0f05 0x7ca30dc2210c35)) (q (w 0x96a04fc1ef013e 0x9c09849939326 0x10ec2bd4027825a 0x5c60b881169443) (w 0x7da511c05f03ed 0xe4c2bb4a2580c2 0xb2c12f4393872a 0xe5628685788597))) (q (q (w 0xcba102c1c50409 0x8a42bf4a2786fe 0x28a61bf852e8453 0x5c2515c1c103ed) (w 0x68c41d41718166 0x28b60eb827a9077 0x7da4e2c9c507a5 0x8ec02a8a2f8376)) (q (w 0x74c17882769463 0x10c022827a9467 0x18a6314863c946b 0x9da51bc2eb0af1) (w 0x244251cc27b02ee 0x56a488c4a908ca 0xf7a51dc2c50282 0x12a44a14a3d8222)))))) (q (q (q (q (q (w 0x74c17382769287 0xcf6023833c85cf 0xf6a51fc4b1093d 0x26521abc3df06ae) (w 0x75c51f49958376 0x16dc4f383d2947f 0x82c1c249e78be6 0x15ba105c06b006a)) (q (w 0x1162520c2d109d2 0x4431a4a43874a 0x11f2522c7d50026 0x2112189c313035e) (w 0xb6c39048458462 0x80414a4a478536 0x12405b812e9493 0xf4c1a883c301e2))) (q (q (w 0x18f42f98609098e 0x12a4188847d0c6e 0xf9419983ad08ca 0x12544f783c28c7b) (w 0xeb419983e50622 0x17bc29f49ef88ca 0x17ac13645ef9226 0x29122f5c243019a)) (q (w 0xcfa522c7d50012 0x11c1a0433f808e 0xe4602383908683 0x13da3adc75b0f41) (w 0x13a449e44e789ce 0x1e862598a0e89ef 0x26da383c4f70e0d 0x12a4429493d87ce)))) (q (q (q (w 0x265611d899490a7 0x2822491c2451245 0xf944f849b789ea 0x28262588a1c93e3) (w 0x274a434ca3510d1 0xb144ed49d3860e 0x27b615689ec93b7 0xc62003c0070201)) (q (w 0x15644f341018606 0x53601d814c8633 0x13ea31ec5590c79 0x11c24e44fb805e) (w 0xc8c27d49e7808a 0x283e0a1842289f7 0x1efa50ec14302b5 0x24fa525c4f509ca))) (q (q (w 0x13843df493f8366 0x15043a84a4d89da 0x138c3a14a4f8b16 0x133e267829094a3) (w 0x83a529c1430525 0x16243a84a5583f6 0x193603f864c94af 0x15ba10ac0730429)) (q (w 0x21d43334a5989c6 0xc441fc890a90eb 0x296e41b88ba9217 0x14a252ec65f0ac1) (w 0x228252fc52d06fa 0x1da450c2c50286 0x29860ab815b0132 0x298e27c84e90025))))) (q (q (q (q (w 0xa540cf81730119 0x3416281b30f2a 0x8342694a6583fe 0x1a5c17b819f045a) (w 0x4c452829502e6 0x2284162807500da 0x244a0cfc1ff001a 0xb140ac420d8486)) (q (w 0x344358a64852b 0x5cc30d894085ef 0xb1400682f7052a 0x20844274295833e) (w 0x186e40f825c85ef 0xa5616282951229 0x245249fc1d1127d 0x1cea0cfc2c5033e))) (q (q (w 0x170c0564941855e 0x4ca056c0d30186 0x6cc10945c387c2 0x67e16281ff033e) (w 0x67c5318a4b1011 0x155c395419f9142 0x84e2ef811c83ff 0x99e137853504cd)) (q (w 0x232137c1630239 0x178a2abca3905ce 0xe4c3ea48a194b6 0x15821c9c7750b0e) (w 0x198e1fc83110cc6 0x8523bac59304b9 0x7a413c42158376 0xb242b747d584fa)))) (q (q (q (w 0x298e082827a94b7 0x278a532c333079d 0x34449349e381f6 0x29a618888f094cf) (w 0x2332535c17b0239 0x2032536c4b70676 0xabc36d46118c22 0x1bf250fca1f0de6)) (q (w 0x29be44687830572 0x29c639d855b0efd 0x1dfa4a0c9410ea1 0x2062539c805055e) (w 0xe4c04648198726 0x1a5e1c98696811b 0x187a444c3931111 0xe4c434461f8726))) (q (q (w 0x8de1c9823690d3 0x2292437c39310dd 0xe4c4ad48a58726 0x21ae1c9886a92b7) (w 0x1dba009c3930025 0xe4c008476f8726 0x261c980088023 0x22fa467c393119d)) (q (w 0xe4c08a48bf8726 0xa561c98294822b 0x155a0cfc393033d 0xfec53443938726) (w 0x20142ad875087f7 0x29d6284849a8aaf 0x9d23d5c7ab07f5 0x10ac4a44a77808a))))))) (q (q (q (q (q (q (w 0x10c53b442b819a 0x1e0c21587769293 0x1ff41fd87b68857 0x29e6286808c94ef) (w 0x256c2bd85790892 0x13c41cd852694f7 0x1e0427189b894fb 0x29fe00984c89373)) (q (w 0x149a540c4b3125d 0x258a541c5090966 0xe8c54149638812 0x4c0048650950b) (w 0x4c1854a878022 0x4c3494a898022 0x1952545c0110012 0x2a3600480110026))) (q (q (w 0x18e2230c40908c1 0x5c413e46398a9e 0x2a461648292951f 0x2a42549c1d30119) (w 0x1ba43af82eb151e 0x9f2547c2ad0536 0x12b43db4a9585d6 0x75c5474a978ffa)) (q (w 0x15444b587e90fda 0x233c45f4a8f8aa6 0x281c178833d1533 0x25ac0eb887b093a) (w 0x279e25a850913ce 0x13cc00481c303e1 0x14b42948a5f0142 0x29ec2bb8241088a)))) (q (q (q (w 0x2a6e2c787f68143 0x12d428481d70935 0x163c3a44a9d8c72 0x1fca54ec555153a) (w 0x154444a8a9d0b1e 0x2860ec80a0953b 0x76654e85430f05 0x14243c04a9d8b16)) (q (w 0x76454e8950953f 0x15442a987e883b3 0x154c547877892a3 0x2a762c78780951f) (w 0x2a863aa82a50db5 0x2a8e31c887b1539 0x14242a08a0d0141 0x2a3c1298a9d096a))) (q (q (w 0x18e40eb81190ad6 0x19ac14d87568143 0x2840058003001a 0x286551863905d6) (w 0x284506c58f0e75 0x16243c140a18aaa 0x1da2551c58f153b 0x2845514aa58536)) (q (w 0x8ec48480088143 0x194434b81430376 0x26044ec898b0526 0x1c443b2819f05d6) (w 0xab4155829b0dde 0x1dfc3a68a730b1a 0x154431c82990142 0x155450640a18aaa))))) (q (q (q (q (w 0x7642c78776833f 0x163c53687788b1b 0x1df20cfc19f0aa6 0x14cc1fd89098a82) (w 0x26040cf87709303 0x20d42c785e5098e 0x67e05085350b1a 0x7640cf858f0855)) (q (w 0x1dfa050c0a107fe 0x1544050819f8b1e 0x76625a8a748143 0x1fcc3a481d70fea) (w 0x15542a886390142 0x236c1cf8a448143 0x50431a81bb0d7a 0x8ec03681590286))) (q (q (w 0x1dac49f86970322 0xaac14d86f50e2e 0xa643568785055a 0x56400380b08857) (w 0x29c04d84fd02ba 0x15bc2a0845f073e 0xa6c36c409b9032 0x163655080b1855a)) (q (w 0xbc4175809b12b5 0x143c284858d128e 0x150c451857705d6 0x15ac2158a8f087e) (w 0x2842a7811904a6 0xabc547409b8532 0x1e0a215c5530ef2 0xabc3aa4639954a)))) (q (q (q (w 0xa9e1298639054e 0xa9c31cc2eb1145 0x46404d86110856 0x1d0a04dc0a10a9e) (w 0x143c52d84f9141e 0x15dc36b86f90e72 0x10fc15682ab0536 0x4642aa842b0e76)) (q (w 0x10ae04d89050142 0x26c21585551281 0xa6c31c87648137 0x254405085510efe) (w 0x257a215c09b11ee 0x26e04d842b0aa2 0x29b440083fb0f75 0x20d42f284c70a82))) (q (q (w 0x14cc29a85430fc6 0x153c2a987ef0136 0x154c4f387ea8857 0x12dc19d849e8c73) (w 0x14cc2a08a7691b7 0x10fc46d85770a12 0x179426380a103ae 0x14243ef8535106a)) (q (w 0x150c31c843f0aee 0x10ae04d80a10856 0x1e1431cc58b1019 0xf2a46dc42b0a9e) (w 0x14243f5493f816e 0x257e284849c928f 0x75c24d84b50f01 0xe4424d4981953e)))))) (q (q (q (q (q (w 0x154c4a383918946 0x251c46c80a0928f 0x20224a3c8db03ae 0x10ac4a3858b0a12) (w 0x10ae46d898111b6 0x270246dc58b0fd9 0x162c404494787fa 0x150c2c587509303)) (q (w 0x270621585550e76 0x10ac2aa8a4f0e75 0xd6c1cc874293cf 0x12dc19d88d30f32) (w 0x1d2c1fd873f0812 0x131c478830f13ce 0x1d141fe88350bca 0x24144e0855512d6))) (q (q (w 0x28429985350856 0x162c402442b8136 0x15443bf85410e87 0x154440149c18856) (w 0xe8c22c49e78856 0x100c1eb833f13ce 0x28447b8951087e 0xe8c40149e78856)) (q (w 0x1ed4204843f08b2 0x20d42f284c707f6 0x27043fd89e70fba 0x10ac4a888f70aa2) (w 0x28429985350136 0x28621c8a448137 0x7b2215c9370d2d 0x9c097886b0062)))) (q (q (q (w 0xa0c516402780b2 0x17602e808c8a67 0x15f2029c0530265 0xb6427f8535886a) (w 0x70403480369383 0x221e0e7888693cf 0x283651a895b10dd 0x14a2215c2c50855)) (q (w 0xf6a053c527014e 0x293e086840b087e 0x2052539c5130721 0x2408a4a77919e) (w 0x440098642822b 0x6340464a8f8012 0x2a860088676953f 0x206a552c4450aed))) (q (q (w 0xe9c4b4481b896a 0x2aa60868532954f 0x1fbc04d86d1120a 0x2a6a555c54f0aa6) (w 0x4c5504a9b8b16 0x163c35c4aa18012 0x163c3f24aad8d8e 0x154c5548aaf8ef2)) (q (w 0x14a2554c09b155a 0x233c52f8aa514a2 0x1a0c28484b5140e 0x1554554896b0e9e) (w 0x25c0274a519556 0x50405a4aad86a2 0x1d245288a569563 0xe42528c5551552))))) (q (q (q (q (w 0x154c3f581d70a12 0x26c3664a579556 0x2aac5288a571422 0x434141827a9553) (w 0x9ee0eb8a571552 0x9ec4b58a110e9d 0x9ee2aa8aab14a2 0x294613d8551033d)) (q (w 0x25442aa8a4f0e99 0x1fcc47b809b0d96 0x26e13d855114a2 0x7fe04d81ff0e6d) (w 0xa6014803506bd 0x9ee06a80df0cad 0x23de06a80df0ca9 0x293e06a80df0d15))) (q (q (w 0x17262e482a70e69 0x219c415897911f5 0xa7437b48fb8622 0x1bda449c8930e36) (w 0x223644687350566 0xb9213dc0e304f5 0x253c34c42e5843a 0x175a34cc03b007e)) (q (w 0x37c33446018c02 0x294610d876292f3 0x295e2c785870ff1 0x1dec554c5850f09) (w 0x3444b04a5794ae 0x3943354961885a 0xab43694aab81ae 0x2ad62c6871a9567)))) (q (q (q (w 0x17255bc4f10e4d 0xccc370405d8082 0x169621685a49573 0x9d24f0c9e11179) (w 0x2a7a13ac9491526 0x2a7e0948a93830e 0x2aee02d818d0251 0x2a7e02c80df153d)) (q (w 0x2af60da81bf0ca9 0x2afe0da81bf0cd5 0x72a560c0d50d25 0x2b020e5c5950baa) (w 0x74c0f64ac181be 0x2a7c11a81bb1587 0x1ba2562c00300b2 0x1b52563c72b055a))) (q (q (w 0x232564c29f0536 0x6cc0f682350476 0x2b361bb81009597 0x4bc096809d10d1) (w 0xa7c55a4acf821a 0x2b461d38362956b 0x2782569c2c70ded 0x29443449e1848a)) (q (w 0xc8443881050262 0x12f4443836306c2 0x14c256ac0610506 0x2b4256bc3110356) (w 0x28244404ad1897e 0xc32258c1d70962 0x4ba42cc85901ce 0x972440c0d7020a))))))))) (q (q (q (q (q (q (q (q (w 0xc444274a098356 0x23b418882f695b3 0x1c3c188870285ef 0x2b760a1815695b7) (w 0x20c256fc02f0655 0x29240084ae181a2 0x138c26c4a498282 0x2b9608583d895c7)) (q (w 0xefa573c2d10f49 0xa8437d4ae98c32 0x8d452a4aeb8e2a 0x2b761648adc94ab) (w 0x27722dcc0c30b71 0xc5c44789dd81a6 0x184095488f81a6 0x2bbe0cc81cc95db))) (q (q (w 0x97a578c4a71219 0x12b42624af38372 0x2bde41c89f695eb 0x89606182250b71) (w 0x1b0a165c0e10595 0x1aea4b7c3ff12de 0xc1c181878f11e2 0xc1e0cc80f68607)) (q (w 0x1423c7c4f30fe9 0x29a42ca8af98b62 0x29a629e82470492 0xf12421c1d71085) (w 0x107c2194afb862a 0xec409c441f86ea 0x8fc2d44139875e 0x16cc30b44338d2e)))) (q (q (q (w 0xd5425583388b53 0x640324339869e 0x28e446781ec8033 0xd3e2cf891880cb) (w 0x14ba2cfc0eb0d15 0x9fc3a8461789de 0x167e2cf86f29233 0x9e257ec1830b75)) (q (w 0xdb40a24aff820a 0xa4c1488109033a 0x384072827904ee 0x67657f894904be) (w 0x6e40da81bf0c65 0xeb41f383c09293 0x27be25489ee8783 0x2c061d683e514c9))) (q (q (w 0xc1618283090921 0x1eba165c1b90595 0x2142581c33f130e 0x6d43454851897e) (w 0x25e606a8978836b 0x245e2db89171285 0x12fc4678a230119 0x43c09d80b49287)) (q (w 0x250c0e981ee821f 0x222209dc4bf119e 0x5040ab4a2380da 0x56640c8158960b) (w 0x167e37980db0b3d 0x15ba0a9c28f02a5 0x2453f4b0789f2 0x90c41a4a7f8022))))) (q (q (q (q (w 0x2bf60be8afc9613 0xccc2f98931122d 0x23f61d688fd0c32 0x25221a7c537069d) (w 0xb2a0cec19d15fe 0x2bac36c82cb850a 0x47229bc2a10b92 0x9aa48bc17f018e)) (q (w 0x44c046493193a2 0x92412b41138086 0x2b4a4e8c0c31293 0x16c0f642c38586) (w 0x203c4998a9695a7 0x2b7a499c283094a 0x13ac5264adf8702 0x292e2798a4a949b))) (q (q (w 0x25e24b7c44f12dd 0x26c2e9497981c2 0x29261628a488ba7 0x220255ac14b1569) (w 0x156448848818502 0x2b4602f8ad09223 0x17aa57fc5591601 0x15644f745eb8136)) (q (w 0x291e04d8a4693df 0x279a4f1c55d13c5 0xa0c506405580aa 0x28360068aca93cf) (w 0x89254fc003153d 0xb1458242258492 0x230604d88c09597 0x16d2390c09b0e41)))) (q (q (q (w 0x28d41c945b58136 0x9e00180268727 0x62184c30908cd 0xad429b40198122) (w 0x119e04d89e08123 0x17ba032ca3500c9 0xe453445378aba 0xdf61be856e8bdf)) (q (w 0x621f1c3e312c1 0xacc04840198072 0x24625686628073 0x20c2331c3f311f5) (w 0x1b5247dc0d1055a 0x151439749618b1a 0x1741ae49e18a82 0x4460888ab080bb))) (q (q (w 0x28b21aec409067d 0x75c13e4a2d84fe 0x29a620a8850946b 0xf424a4ab180c2) (w 0x6fc0da403f807e 0x12ac25387b2836b 0x14e0738052837f 0x66a01ac0350615)) (q (w 0x244a580c4bf119e 0x13d429749f393e6 0x2c2e076815c960b 0x27ca586c0c50e41) (w 0x27ce07d814f0be6 0x16762ce8613072d 0x54e03681530f29 0x108a0acc07502b1)))))) (q (q (q (q (q (w 0x1e92309c3df107e 0x247c37542cd859a 0x1eac4d64795933e 0xafc36947ab875a) (w 0x8c42d642bf8582 0x47418080f9012a 0x71c07b4095921e 0x3de134826b0392)) (q (w 0x1ed20e3c5170cb5 0x8c625384ad12ea 0xb0637b82c30f49 0x296c5298a59156d) (w 0x145e39986d50592 0x19da41fc33b10a1 0x28b2428c00b0006 0xde41df491f81e2))) (q (q (w 0x2b9c37b497588f2 0x6a412e499f8daa 0xacc4534a2d81a6 0x267c39948a795d6) (w 0x28ec03a8a48933f 0x56c511815680eb 0x28ec5118aca95d7 0x1d8a06dc00b01b6)) (q (w 0x188c37d81ab0a82 0x1d9c36c871b15ce 0xc26184847c9447 0x1bc43778a110dd1) (w 0x1c2a51dc6f50dd6 0x2b2e38b870d1146 0x23ca587c4d10405 0x4563a481150cda)))) (q (q (q (w 0x228c32a80eb02b9 0x4544c5869700da 0x4f448a82910402 0xafc52989d90526) (w 0x3ac4df815c81d7 0x4544c5869700da 0x4f456589150402 0xa441498a5313b2)) (q (w 0x26dc00a40eb857e 0x262c40c80ea822b 0xafe210884681d7 0x552336c8cf12cd) (w 0x110c53c484780de 0x1062479c57b0af2 0x27a43e04915897e 0x206423b49678712))) (q (q (w 0x1e343368418936f 0x23cc40c89bf80de 0x14342bd84431146 0x84a53cc39d0af2) (w 0x2c241f48acb81f6 0x58c4ef4b11819a 0xd2419a416382c2 0x1e4219ac4970926)) (q (w 0xcd429c846d0192 0x24a408e826501e6 0x16dc12180cd0136 0x2c242f285cb0bba) (w 0x1a743e185a30c06 0x3ce52980088193 0x99650a89e515fd 0x58a0b0c16104dd))))) (q (q (q (q (w 0x25b44d1416382ce 0x59e1f483cd0d32 0x2c12137c38b12cd 0x1caa19ac3a1047e) (w 0x228c1a4c7ed0a8a 0x163c2a287f6892f 0x1e462c7872c8d3b 0x162c24b858b0d3a)) (q (w 0x228c3fb449785b2 0x163c2c587ed05b2 0x17cc25388548d3b 0x142434a87c3900a) (w 0xfa42bd8579086a 0xb6440488558aa6 0x162c2a487ff0ea2 0x14144df87be92cf))) (q (q (w 0x6441d485791442 0xf341db88f30106 0x9e24b6c8090d56 0x268e16c80f11232) (w 0x268a4b6c96d1535 0x259e2c5896704c2 0x10d428487c3116d 0x259c2a9857b0af2)) (q (w 0xb6440485490ffe 0x162c39a83e90b16 0x245c28b47c3892e 0x10d434a862b0b56) (w 0x145e07d83e90af6 0x151416d871b05b2 0x1c9a34ac4970f86 0x288433f850514f2)))) (q (q (q (w 0x259e1db87330af2 0x9f40f481e30f11 0x141439384f104f2 0x277c078873311e6) (w 0x259c36a817f018e 0x28842bd8579086a 0xfa41d682d90232 0x154c34a87190cfe)) (q (w 0x1e4424b87c30a8a 0x1d4224bc7c30a8a 0x8ec35e469585b6 0xbf410947c3873e) (w 0xbe41fe80cd1612 0x84c07d869c8427 0x259e2c58751092e 0x1a724d1c8a31535))) (q (q (w 0x162c16c811912da 0x1da43d587b892db 0xdfc14887ff06be 0x14bc16b8b0f09da) (w 0x24840f481e3066a 0x1efc078827904fa 0x142428289df0682 0x288447983a9086a)) (q (w 0x1fdc4c0857b0af2 0x5fc2c783cd075a 0x259c4b686f30d3a 0x33404d825305b2) (w 0x162c1fe86ab092e 0xe8410588e285af 0x2345298a4b046e 0xa4c09e829103f6))))))) (q (q (q (q (q (q (w 0x23404780c88d3b 0x112427f850d0fe6 0x22542bd857910f6 0xb7c16c88a30d3e) (w 0x1d2417c849705c2 0x14ba064c2d91146 0x9e413e81e903c6 0x150425387f083d3)) (q (w 0x26c2e586650ac2 0x47407881e885bf 0x2a2c27883a105be 0x29ec22285050fe6) (w 0x22542bd857910f6 0x228c34f8497019a 0x163c06482d905ae 0x129c2a087e68193))) (q (q (w 0x1fac2b0887b0fd2 0x26c584881d0cba 0x3c446f85608743 0xe743f381e9094e) (w 0x2a343f4854109e2 0x28843f585050a12 0xe843a38aaf0af2 0x125c066809b05b2)) (q (w 0xbf417c80c905ae 0x114c1b040c987fa 0x26b417243a186be 0x199c2db88330926) (w 0x129c23285610cb6 0x13fc04785410e96 0x59c2c3857911e6 0xfa404d83ad02c6)))) (q (q (q (w 0x1a0c3a08497019a 0xb643a7887b0e9a 0x1adc46042e585ae 0xb9617287488893) (w 0x13cc587856d0dbd 0x1d063c488f28dbf 0x237e14b82c7161d 0x112c545817506fa)) (q (w 0x15ec36f81e90e82 0x78c3ea85790a0a 0xa4a36fc89b152a 0x262c36f842111be) (w 0x1b7e2bc857b152a 0x194412284a71181 0x24008875b0356 0x1e2427887070f8e))) (q (q (w 0x1f5447981cf03c6 0x21ec4c5827904fa 0xe6c57f87b083c7 0x13c42ee81e90be6) (w 0x1d843f98a8b135a 0x21ec2bc850503c6 0x10d44ef80f10dbe 0xeb404d83e90af6)) (q (w 0x17820f1c3cd019a 0x26b43f8881d094e 0x10ec3b087f30a82 0xf3443d86df03c6) (w 0x15ec21a89df01e2 0x3341d6809b07d2 0xe844f787b683c7 0x142a0832f0ffa))))) (q (q (q (q (w 0x133414b8a5b028a 0x74c28a836b09a2 0xd0440181e7038a 0x28d444d8a950faa) (w 0x110c51083cd076e 0x12941d087b6828b 0x15841988347061e 0x197402489e910be)) (q (w 0x207449485f3098e 0x26b412285dd0bca 0x78c44a81450ece 0x15e421a89df01e2) (w 0x2c442c782e50af6 0x125c066809b05b2 0x3241f483ad05ae 0x20fa064c2fd05f2))) (q (q (w 0x129c3dd88070812 0x202c2b08049095a 0x207417e865d1252 0xff406485871612) (w 0x29120f3c243019a 0x80452d814309f2 0x227c14886f50e2e 0x79c14c82ad0556)) (q (w 0x1dac2c5880d05b2 0x239c2c380c905b6 0x150448287371002 0x162c40687530a8a) (w 0x79e06485870fde 0x12b42b088211215 0x1eec256885d052f 0x13542758801131a)))) (q (q (q (w 0x239440584e30142 0x161c2c580c9101a 0x150440040a187fa 0x9f41d1881705af) (w 0x3c451a42e583d2 0x129c08e8347900e 0x179446085cb05fa 0x1c5c4d682450356)) (q (w 0xb6452d82d10ed6 0x161c2c580c9101a 0xb921d0c0cd07fa 0x197408e856101e2) (w 0x26c2f2881d0b96 0xb1c38b42e58e6e 0x188c4d681ab0ed6 0x1bd40bf880b05ca))) (q (q (w 0x162c40682d90742 0x161c39b80cd07fa 0x20343fc856f0192 0xb9606485870b16) (w 0xb921d0cae71015 0x20042c787f90142 0x1cdc066809b0a82 0x161c2c5880d0a8a)) (q (w 0x2c1c52240a18192 0x1c5c3b5898314a6 0xab4155829b0dea 0x151439b80a10532) (w 0x162c40682d903ce 0x28606485870fde 0xd1a0f3c5451019 0x172c41b89171176)))))) (q (q (q (q (q (w 0x6ac31185e50bc6 0x125e122892c868f 0x1cdc05080fb0425 0x161c2c5880d0a8a) (w 0x13e410142138192 0x133c0b88a4504fa 0x80e52982930522 0x11d457382090e2d)) (q (w 0xdd42b0880b0032 0xbf417d891d11e2 0x172c26385d90cba 0x26b42f285e3103a) (w 0x1bd4101876b05ba 0x20043e982d90232 0xf340ff81630a82 0x33405083ad07d2))) (q (q (w 0x151439b82130ea6 0x324406856d09aa 0x1c5a00cc5870b16 0x6440584f3068e) (w 0x2841f482d909aa 0x150440085450e6e 0x84c3a9858b101a 0x163c17285870192)) (q (w 0x150440082130ea6 0x162c064880d0a8a 0x236a00cc2f90b0e 0x162c37940a19346) (w 0x58e21f89b68193 0x5cc4aa84230f7d 0x8b428282f51032 0x228c21f86ab0aee)))) (q (q (q (w 0x26d420c845c83ff 0x82625f88268407 0x1584109c4a5104d 0x15d41e885f30cb6) (w 0x1bc3d342dd886a 0x12e4293406f86d2 0x2f44d542e589da 0xbe61758276817b)) (q (w 0x10da17dc9b71149 0x50406d42fd82ca 0xd1e047805081b7 0x136026804b01ed) (w 0x12e639889e30e99 0x11861d1843f08c1 0x20143ff85091085 0x27ea267c8ed095a))) (q (q (w 0x110c1e7808d0662 0x217c187845f086a 0x206423087ed075a 0x133c3dc83a31162) (w 0xff42b084a50d56 0xf3e2f984c70cba 0x27ca267c16d05e9 0x138c3fe44d18aba)) (q (w 0x1fd2273c4e70f8e 0x1baa28aca8b09c6 0x111430947418b1e 0x90c12287388c27) (w 0x1d6e11682f48e73 0x1dae3a789e30fd5 0x1b5c584881f0dc9 0x1f1e25285608f4f))))) (q (q (q (q (w 0x1f9240bc42915f5 0x26b4511482193c6 0x2a04328483f84a6 0xa5c18684a70992) (w 0x4c00480110ac2 0x210e27184d509ce 0xd3e2b38569069d 0x18b409c841f1259)) (q (w 0xa340fc85bd0b9e 0x4e6122834f0516 0xf6a026c04d0245 0x16ac02641f986ba) (w 0x23b432d8667029e 0x1ee2026c55507fa 0x64026828b931e 0x1e8c3e780c702fe))) (q (q (w 0x124c1318916809b 0x199c146c5b70b56 0xff447684ab0cb6 0x134145853b0aaa) (w 0x284440288d909fe 0xd7623087b88517 0x1294246895f1009 0x99c1988561038a)) (q (w 0x172c0a784d10cca 0x1d4407d89170b8e 0xff400c87ed1302 0x25220fc58b12d6) (w 0xd5c19f4095862e 0x7e41ef435787be 0x16f64ad88f283f3 0x11622e3c6ab119d)))) (q (q (q (w 0x1e242958575122a 0x173e1d483b70232 0x246c3dc84bf13f5 0xdfc3ff8465094e) (w 0x1c52316c4d509da 0x292c07c84c3108a 0x1aa421d82dd0f7e 0x23c2a987a30f9e)) (q (w 0x246441487fe8987 0x26b42b08735094e 0x188441588330cba 0x10641af830f10c2) (w 0x80c22c8519013a 0xff41db81190aee 0x1e261d487ed0aa6 0xc042528a5d0bf1))) (q (q (w 0x1e242ba84c30a5a 0x18b41d68427085e 0x154c04185c70b9e 0x1fb41d4801902fe) (w 0x130e06383fd0b16 0x171e256885d1429 0x2344ad85130af1 0x173e1d388c88a27)) (q (w 0x1fa2316c8210e59 0x18b43a444b98972 0x7fc35582fa8c5b 0x228c286858b0de6) (w 0x13217dc43f11b2 0x158432d8667051a 0x20141fe8465094e 0x162c3a885570ffe)))))))) (q (q (q (q (q (q (q (w 0x284446c82fb09fe 0x151454d85490a8a 0xa364208560809b 0x13602685451301) (w 0x1a8440c847714f5 0x2364286843f0dda 0x1bcc0c8845e85f7 0xcc41ef80f1122e)) (q (w 0x199c2db85ab0922 0x119425385610cb6 0x201427f83a90aa2 0x10fc50888d90b7a) (w 0x13454d83fd0d56 0x15142c585490ffe 0x1362a2858b1012 0x16ac48b89b70da9))) (q (q (w 0x1cbc25385610cce 0x1cd439885410aa2 0x15043a5455787fa 0x5ec1ae47898ea2) (w 0x172c32e811d11da 0x1da44d685e5103a 0xd7606683fd100a 0x1d8c48b85df1359)) (q (w 0xbac1ae854105f6 0x3c42bd83fd0f12 0xbee21f8a1103f2 0x1e9c2b088dd122d) (w 0xff43a689b7094e 0x1c8404d850d011a 0x17ba1aec019019a 0x20d4311811f035e)))) (q (q (q (w 0x20cc2d5882b060a 0x196c333865d0b6e 0x26c1fe84a70ac2 0x5ec23b4305819a) (w 0x26b42f285cb023a 0xd7417583050eca 0x155c066872105f6 0x3c4021808d011e)) (q (w 0x7e427f850d02ee 0x10fc50888d90af6 0xff42c5804d0032 0xbec026879085f7) (w 0x234452839486bb 0x129c2cc8b08872b 0x26c1fe87f30e92 0x1c3457387948aaf))) (q (q (w 0x188c0d781ab0bde 0x1974419882b106a 0x29ec2b0808f0cce 0x1fcc16f8557094e) (w 0x1fc434f879707fa 0xbec2c587f70a82 0xb7e1ae809b0b1e 0x53c25a89a910d9)) (q (w 0x1ec22abcb090bba 0x158425284ad1332 0x280c4d6881d0cba 0x21ec2ab874905d6) (w 0x15043f882df0a12 0xd7404d858f0fee 0x162c00c83fd05f6 0x1d34047830485bf))))) (q (q (q (q (w 0x10c0bb8721011a 0x33400c81f901e2 0x14f41fd813685f7 0x1974419882b106a) (w 0xff454b85610cce 0x290c08943058136 0x10244b183db05f6 0x15dc27f822d060a)) (q (w 0x15043fe843f1146 0x1342c587331012 0xb7c2c787f505be 0x1f9c4f1874a809b) (w 0xf444d384928227 0x10d427f85f30b6e 0x2be216fc57b0af2 0x158400f85950696))) (q (q (w 0x196c08f8861135e 0x93c12685ab1056 0x18ac31285f30306 0x641e889df0bda) (w 0x59c07d83ad07fa 0x27843e88734803f 0x80c2d58a6a849b 0x201425385610cce)) (q (w 0x7c21a85770a12 0x3ec1fe83b70232 0x22941a38120803f 0x7242d8876915fa) (w 0x99c49889f10496 0x53c2f985ab1226 0x129c2b0865b0cce 0x1f3c35483fd0032)))) (q (q (q (w 0x48607d86ab0f46 0x17b41ca824b0ed1 0x281c2bb843505ba 0x32c09088050a12) (w 0x1d4407d8855003e 0x25ac1fe80190d56 0x92c2f6401f875a 0x15ec28b84350e36)) (q (w 0x24ec45241218032 0x92c0e287230e36 0x17cc489826713e2 0x129c2b0865b029e) (w 0x93e07d867f07fa 0x1c6c2b082131149 0x17b42f9824b0cb6 0x14242bb843507a2))) (q (q (w 0x3ec090824f0e62 0x151433f82870e32 0xff400c8119003e 0x9341a483ad12d6) (w 0x20242a28732803f 0x1342c5801f0243 0x99e2a28a9a849f 0xbee2c780190c5a)) (q (w 0x12b43f489390f5d 0x15843f581c5094e 0x44c0a7865d10da 0x2c242a085dd103a) (w 0xff400c87470fda 0xbec127858b12d6 0x71449d4113809a 0x158432d85b70926)))))) (q (q (q (q (q (w 0x99425384650e7e 0x23cc21a84ff0e9a 0xff42bd857910f6 0x4641298287019a) (w 0x44c4f186830f12 0xbec2c58019049e 0x250a1a3c04d12d6 0x4dc0d082ed05de)) (q (w 0x20d43118a150e72 0x199c32e88331056 0x4641298287019a 0x278c341858b0f12) (w 0x13417d824f0226 0x2a621a3c3470032 0x12e439f8a07129a 0x158425284a7095a))) (q (q (w 0x1e2412983fd068e 0x93c08989e30d06 0x25ac17d858b0032 0xbec127876b009a) (w 0xd22089c04d0032 0x932127c04d0b16 0x15d410442fb8b16 0x1bcc40c83478406)) (q (w 0x1da43dc85bd0986 0x9841db81190d56 0x13424483410b16 0x196c16f82eb05e2) (w 0x285408983ad08ca 0x158432e882b0782 0xd2e2a983fd094e 0x168c0a689bb04a1)))) (q (q (q (w 0x47418080f90432 0x26bc23283ad0032 0x5ec1a3435d9056 0x1c6c2de808f06ba) (w 0xd2c2a2867f0e46 0x4644308a15062e 0x16ac2fd85b7076e 0x9bc32e882b0cce)) (q (w 0xbac02685f30d32 0x11942b0865b05be 0xeb41fe82fb094e 0xd1e089824f0aa6) (w 0xc542498199109d 0x159c2b4860b0a02 0x168c2dd82510c9e 0x154c1d680f9029a))) (q (q (w 0x3e64338465094e 0x53635588190405 0x46c07c82190601 0x23c0a682dd01f3) (w 0x1aac3b486f30b7a 0x161c1db81190f46 0x16dc32e858b0032 0x1a6413786670bf6)) (q (w 0xbac178804d0be6 0x11942b0865b05be 0x154c1d683fd094e 0x46e06580c70226) (w 0x80c21a80f9116d 0x1b542de8819011e 0x151433f871f0e36 0xd1c06380cb0236))))) (q (q (q (q (w 0x9bc34c82f105d6 0x17cc2db82df0bf6 0x158432d86670cba 0xedc08c84a708ca) (w 0xff402680190b0e 0x93c2a983ad0226 0x151439840cb85f6 0x247c16e40f9900a)) (q (w 0x46e2a286ab0b7a 0x15dc2bc8553075a 0x2a04391414d8a12 0x20ac4f48a150662) (w 0x158432d865d0be6 0x53433f85bd0426 0x14242bb84350aa6 0x15dc2a9811a829b))) (q (q (w 0x282a08dc5090af2 0x196c101ca810be6 0x84c3c685610832 0x19fc36a85bd1032) (w 0xbc40a680c70236 0x14242bb8579086a 0x4642c580cb01f2 0x44c1fe804d076e)) (q (w 0xbec1278553075a 0x32c133872c8197 0x162c09040cb8b1e 0x1b7a065c0cb0237) (w 0x1d7c2f782eb1342 0x20d431189ad035e 0x197441985ab1056 0x1e4c06683fd0cce)))) (q (q (q (w 0x1a6c08985bd011e 0x1f9c065858f0fca 0x1342c587ed0a82 0x1ebc28482088243) (w 0x158425384ad0fd2 0x1fb42a087e70242 0x44c1fe85bd0b16 0x163c02687e50d36)) (q (w 0x1343f580cb0136 0x5fc42386f28243 0x5c405789df02f6 0x14140f487bf01e2) (w 0x15ec2bc8a4d086a 0xff402681191442 0x4841d680cd0136 0x32c12983b70a9a))) (q (q (w 0x1aac2de83a90106 0x1bca0a6c1130b16 0x17742f2881d079e 0x1da44d684970986) (w 0x1aac2de814d05d6 0x26c089826107fa 0x4841d680cb019a 0x13424483410b16)) (q (w 0x5c40578846829b 0x5fc0f48a8f0dda 0x78c273850502f6 0x13408c8a210af2) (w 0x20c09080cb0b1e 0x150435085bd0752 0x27ec3d940af8226 0x1584476830f094a))))))) (q (q (q (q (q (q (w 0x2074263865d10c2 0xbac3b189ad0bca 0x1a842de83a9015e 0x12241a0814d0a82) (w 0x26c08983fd009a 0x53609080cb019a 0x15dc293843b1499 0x16f425785090752)) (q (w 0x7a6355854d100a 0x139c32e87c70a4d 0x15dc4d6843b103a 0x256c28487630752) (w 0x2bc35087fb05d6 0xedc0a681e90a82 0x26c129811307fa 0x1fda057c58b0196))) (q (q (w 0x163c05787f10a82 0x86c51140af8b16 0xb7c41982eb135a 0x11942b0865b0cce) (w 0x26c08983fd094e 0x11bc2a68121075a 0x32c12983b7015e 0x1d9407886de829b)) (q (w 0x17cc2638139116e 0x188c2ee85e50be2 0x1bbc57387110356 0x1e743e4817f02fa) (w 0x21ec0f18435011e 0x644c5857b11e6 0x163c08983fd009a 0x26c066812102ce)))) (q (q (q (w 0x2bc237854d0b16 0x5340658253076e 0x1eac49c84c88273 0xc00680450d46) (w 0x59e2de89450016 0x197454284f11085 0x179440e8419098e 0x15dc41f878d0876)) (q (w 0x1d9436c85090322 0xff402681190436 0x11bc2a680cd0136 0xbac0b38253076e) (w 0x53409c82f305e2 0x44c0658121015e 0x16cc02889ec82fb 0x11d423389bb069e))) (q (q (w 0xc0c430856108e2 0x17cc263865d04de 0x17742f2881d111e 0x26b412287ab00a3) (w 0xbac0b3808f02fa 0x53409c82f305e2 0xff402683b70232 0x26c2c780cd0226)) (q (w 0x162c09083ad0196 0x80c3d84139815e 0x280c4d687ab0bba 0x21ec2bb82eb086a) (w 0x4e40a687f30a12 0x163c08983fd015e 0x2be09080cb0136 0x20cc17589ad0ecd))))) (q (q (q (q (w 0x158432d866705be 0xeb41fe84a708ca 0x2bc4c085410ffa 0x44c065809b0242) (w 0x277c54889a48273 0x4640a280f102e2 0x23320a2c435075a 0x27a42b08331094a)) (q (w 0x177440e85f30cba 0x200c0a28767135a 0xff42bd8579086a 0x33409080af1302) (w 0x13408980cb0136 0x1a9c4ad41398272 0x26b41228050828b 0xd0c0a2808f0ece))) (q (q (w 0x46409c82eb060a 0xeb42c783fd076e 0x26042a087fd0ad6 0x44c04d80cd0242) (w 0x1fd405780cb009a 0x217a026c58f015e 0x18e2028c7ef012a 0x233204ac04d0b0e)) (q (w 0x278c4f487530662 0x206422f89cb086a 0x201c3dd88250746 0x158425284a7095a) (w 0x177440e85f30cba 0x2b9c38b81ab0c46 0x150440083fd0d5a 0x1fe42a287370136)))) (q (q (q (w 0x7141178996815f 0x12443683010ac2 0x24a40a785f90cba 0x90c2ee85a7103a) (w 0x4643a982871612 0x33404d83fd0032 0x161c04a85450e6e 0x22d432e40cb809a)) (q (w 0xff425683110ac2 0x29b402841138136 0x19742b084a7100e 0x20742e584c70bf2) (w 0x6ac31185e50b4e 0x32c25f88850e2e 0x5fc06683fd0fa6 0xe8c00c80af0dea))) (q (q (w 0x150440081130f76 0x1cdc04d858f0ff2 0x161c02680950a8a 0x1362c3804d1016) (w 0x276452482ed02b1 0xbb40b140518282 0x3ec2da4095914a 0x1c1c2718712815f)) (q (w 0xacc31940cb89ee 0x2c001800d0d56 0x4e62c5859e8243 0x5160ad809902ad) (w 0x268a0a6c58b0e69 0x162c4c0801f012a 0x5661148290812b 0x48602681210129)))))) (q (q (q (q (w 0x183c08b843f02b1 0x226c17588ad13b2 0xa6408c812104fe 0x52c09c4121809a) (w 0x4541b84139852a 0x294c10080950006 0xa6406d82950522 0x25609081b9009a)) (q (w 0x23440c823b02a5 0x54e21f81f8822b 0x4540acc58b0d55 0x4e404a82ed05de) (w 0x4840dc804d0532 0x45c1e680ea812b 0x226c51982eb115a 0x36c04a826104fe))) (q (q (w 0x161c08c8121040e 0x113c0a5804d0532 0x10ec50740959536 0x25604a814c81b7) (w 0x6417f80af0141 0x1344a080cd07fa 0x14407740a1812a 0x10fc5078995022a)) (q (w 0x21cc3f681c50342 0x53c419820d10da 0x94c08c865b0cce 0x1aac45282ef05da) (w 0x209c2ba89b680a3 0x1442b08981094a 0xa1c05082ed114a 0x641db81191282)))) (q (q (q (w 0x26c12983fd0532 0xabc3558a6f019a 0x1f0a028c04d012a 0x276c40c800900da) (w 0x22a44c1869714a6 0x29bc14c805105d6 0x13404a82af0d56 0x7fc40440519536)) (q (w 0xa9c2c58981003e 0x7e54d8051009a 0x10a421283bd0611 0x1efc21d845e80db) (w 0x8fc1d4806f12ca 0x26042de80830322 0x7c2c586ab1536 0xa6402885c9114e))) (q (q (w 0x28440a9401f809a 0x14607880fb0dd2 0x1bcc07d828b0fd9 0x1be00f858b1012) (w 0x28443dc88ed1009 0x172c332841f131e 0xff4404806f122e 0x7c2c587510de6)) (q (w 0x268c0b8406f9536 0x22ac08c827f1136 0x1c54037873505d6 0x287c2c586f30562) (w 0x37c04d003e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(3,56826376503412194704334981),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,131952268165252),(12,46733606772761),(15,9408974471015336255513),(19,65289041744179733653012613),(20,8560226109437932511365),(26,887299847174111366),(28,9297996766801333592125),(31,13208400238713586335751),(38,46733606748185),(39,1188963496839159812),(40,631422266117913146555946442775),(41,65289853400915678338359429),(42,8449491577607535337605),(46,534852968530387177594783252633),(49,90674638939347722522959908),(50,8892159406475895406728),(51,212522434562944746281378621978594027842483066687766532),(54,3969674219586561100392815582411545615609675780),(55,9408974487508010672153),(58,8043622684385975894163),(63,14942214005766452543494),(70,95668115996806),(72,4353918045686252249124),(75,99135754527523827993837585),(77,974901),(79,1044936279761125521),(83,1085498367919587473),(86,14124386227962115924295612256487645190),(88,837755296960454709),(94,534980375038277396597455464525083279769606),(100,138548934615068),(101,139104127500332),(109,1148541614735974557),(121,70729687574825176061419653),(123,421969743184182849975524084990973204103172),(124,126452159529012),(126,1148550411030429768),(128,207996898847158477818741964804),(129,10256777031044749778962),(135,824246153520513171),(136,7932942225441276723347),(137,3726625148993857298457),(141,16106659892),(155,9408740302525538148403),(157,72845197051661986773057670),(162,846763051944411281),(167,3383607),(172,16912539713),(176,10330573032681254363156),(181,7969822189595405746312),(184,117658147291287),(205,1044936280432205960),(206,470474041341877438549148770348),(207,15435874401),(216,1393944955634238029669111417706056277599240196),(218,1135006622973837436),(223,125357748199527),(227,113945612425733335698653254),(229,163424407381511107640194809860),(230,1324114368627269666),(236,140203907670182),(238,126456052408487),(243,139650124464252),(252,1035951624253268118),(254,1071986469458272429),(258,1044936280431190025),(261,62871706564247692854304901),(262,11437373172956055117849),(266,8707709976289488380037),(268,108203214755541699262816303),(269,837725059920863261),(273,76775681939150651088748752),(274,3247009800328629886995),(280,7379553414028603498597),(283,1085464828586475654),(294,8322318388),(306,31133566520765790011596820),(314,7010591510956984156304),(317,729669461565677652),(326,197370256883800),(330,102815948365981),(331,841834894010688850359902347284),(339,138550947848245),(351,122606016749714),(352,9335137971623646625836),(353,1139514622123343916),(357,99517413433497),(358,139104395632813),(363,139654956302436),(369,1143949493952536631),(370,8892402626147359760585),(371,102816686727343),(379,463926292661215268),(380,1148520721666203814),(382,12913288357932669026327),(387,12961311734124079178390182511727738884),(389,887298196832829572),(390,109412279795844),(393,107598235323386771469148165),(396,1022571721747150195846537592854),(403,1026937276964864197),(404,954875284611965060),(405,1026932878649892996),(406,1026937276696404100),(407,1026937276964839556),(410,1085495067303846033),(411,179227241021511),(412,812187196472522363137763606536),(414,14362935495),(415,15436677319),(416,15436792007),(420,117656066375732),(427,1049465171914449046),(435,15053020595190753755202),(438,986377388634980484),(440,128657491853447),(442,12544182333624451440660),(446,139102248345788),(455,1080978823225868432),(456,130857387606182),(457,842274297670320272),(458,9408924947917009191046),(459,1513262256791060496),(464,1144053405184139390),(469,1004400035360940166),(476,107598235323379625314517013),(497,12544222867120810532893),(507,93393098625440303915671572),(509,102762421292397422382063641),(521,64382716206258897103798408),(526,12544213862120780636180),(533,56524034354523949080150150),(537,596758432458817093040629588102),(539,12913288357932669026334),(548,32644834507274264206811172),(549,1008928926708973726),(550,1144037465621479582),(552,17114579119),(560,9408924968811555791008),(571,1085491220153893009),(592,1071983719337238694),(600,8523427186984063484040),(610,13134581738870691110980),(611,3514709),(612,900808995714924616),(615,860289795624386721),(616,124824837894019089818902553),(620,1053962173800874068),(627,139104127500388),(635,139104127500461),(637,5111761502069097577110358390579333),(640,1648386740300103726),(649,9408879909721712230534),(650,9335119977568653639776),(664,31435797948646748888268820),(665,127005875183766),(666,140203706007647),(667,302086991478316143573624832025),(671,15938536383717355175986),(710,102265050865717),(712,247607956756579826726766428164),(713,16980475965),(714,14499438098204019703812),(715,8892375579807764914321),(716,169882466189400),(717,11363649245956354228269),(718,237708971168674583382570696710),(719,9297974253752610160668),(720,15089733908562725355524),(722,3837359664329902170141),(724,2760969),(725,3547417),(726,23576710020813959689478148),(730,217896187293811511616619069460),(731,3383655),(732,12544182333623511719955),(734,9408924968809407840390),(735,3481929),(736,15237560108916392214578),(737,6789122479188067024985),(739,35667038317299051652522004),(741,3514649),(742,59487841456460034544122383587886252102),(743,1085497266058690705),(744,3547421),(745,1396149973036736534),(748,3481901),(751,2531609),(752,228706338275416),(755,113944653095951862753304596),(756,1148550411634393254),(757,25691703047370651400871958),(758,28412966877252667945926681),(760,3383611),(761,3383639),(762,89070240825423),(766,117657945448533),(767,3837377677628094578708),(768,2679079),(771,3481959),(772,3514697),(773,14499618272979467206722),(774,31435797948630255207292957),(776,1144052852273422389),(777,9408825884121054494872),(779,8892375604549595300013),(781,1697890048424574996),(783,1013405584475758726),(785,11363577188362316185625),(788,2924887),(793,774708206148550700),(794,1144003375592931454),(797,2190757759251544686370865824809028),(798,4381456082568430915963916080717860),(799,963886881912332360),(801,1026909785281298532),(803,138551887462465),(805,729668911339962396),(806,13540261456164526620678),(808,1035916984536039526),(809,2474709017822220544144454808125460),(810,963859390498111574),(811,954852191243370580),(812,2150158270771006118228631549427716),(815,3449209),(816,128106527227976),(817,1032473428561996332260836057124),(820,810737003167514676),(821,89070240825408),(822,596749970494485033661232152710),(823,93394020850040255082283034),(827,729666712316706840),(834,8892371075659052818568),(837,1134996176338190460),(841,1008895386771816544),(842,9297978736455878959163),(846,40047151737463380605491981533901267068),(859,3984965149813752881188),(862,7674638256168252833925),(882,25234210844),(896,117661167190105),(912,2287666511357753344020),(915,1053962173263806516),(926,7895936130260004798553),(928,123155771826204),(929,138553900974145),(939,837758600931737658),(941,1076465326785740958),(951,65893984296366659362726035),(954,11364333889856737673236),(967,1139541012886429792),(968,123157382438964),(972,1148547113166889158),(973,837764099160416317),(975,93998336303003415255498774),(976,1085496718316462281),(978,139104395690157),(991,1135035763589218428),(998,131957100593356),(1002,128105856819350),(1031,131956832239721),(1032,123159665344601),(1033,117657945514073),(1034,8892371076209278582920),(1035,102762421346443917250895892),(1037,1085498367919579309),(1038,3416373),(1039,3088693),(1041,16913072200),(1042,16175128751),(1045,3416405),(1046,77076068507949713904205980),(1047,11437841596249796960306),(1048,1387141674270367764),(1049,3547445),(1050,11363577188362316300313),(1051,3481957),(1052,11400556267445663858724),(1053,982944340424173133789904551940),(1054,122060489089183),(1060,12147720276),(1061,35667149038294789903327252),(1062,954858789118541908),(1063,1603338098971279396),(1064,89070643503128),(1065,13134568225872584286281),(1067,13909241395078958186516),(1068,4320650957624447180485462869581960),(1069,11878793260),(1071,12544177830023884120084),(1072,1531271707766587412),(1073,574473094970082794893887996036),(1074,574473093789347045242760659076),(1075,3416421),(1076,828762947555868816),(1077,105015240040582),(1078,1396149973036736550),(1079,855784544783171718),(1080,574469467638996418572978274436),(1081,1387138925356941332),(1082,1697886199932551188),(1083,101167352012950),(1084,1040450275608436886),(1085,140203907670206),(1086,16108003452),(1087,9335061411529023553594),(1088,7969817698090406273160),(1089,1148519072331456662),(1090,1139543212446843053),(1091,8560320675683251806344),(1092,6936818033366131671174),(1093,1085493416627118216),(1094,1135006073687121981),(1095,30528623955077411402825733),(1096,94904624722236330264117290),(1097,837768498280669245),(1098,16107962433),(1099,1085491218744582297),(1100,1013422629590401177),(1101,1148520721666203798),(1102,139648446242844),(1104,1391671665398423588),(1105,140202833797310),(1106,1148522920890466438),(1107,1135009372222005309),(1108,846779546565206189),(1111,128657491853376),(1112,1148550411701584047),(1113,968391031162069145),(1115,103367511432038939215175702),(1116,64382716314359581811826824),(1117,1603340847884836900),(1118,1387144423317872676),(1119,77077913371518164545159302),(1120,3837319117087701352484),(1121,1531332181040472084),(1122,10470006812),(1123,16912711708),(1124,1085497266528657584),(1125,968375087236694169),(1127,132503030710406),(1128,140203706294491),(1129,1013430327178879174),(1130,9335137999664885596368),(1131,7969817686545936883848),(1132,140203706294487),(1133,138552827101249),(1136,128655344099495),(1140,118210252169369),(1141,1693418337990279241),(1142,206715098931273),(1143,257522057164172485525500239908),(1146,139104060022941),(1147,7895936133009253769302),(1148,968378385838825625),(1149,11363577191111229612061),(1150,30575955876195516170318633801873956884),(1151,7221379649562506678158901750562836),(1152,102762421346442267177951261),(1153,972895730301067417),(1155,968375087236694163),(1156,16979361856),(1157,881516070650823149021578207252),(1158,108203214782563847118823494),(1159,217895582757038166813528195080),(1160,13208332683068834390054),(1161,11437373172956055093273),(1169,1387141124380139545),(1170,11437512780696078565398),(1171,1387144423317872660),(1173,8892398125847877910704),(1175,1148550411701772486),(1177,8855464076712751603817),(1178,14351864145614343290884),(1179,6936754980772258152593),(1181,1085478023464272017),(1182,1540282755446382614),(1183,118761551593493),(1185,72845197051657038970732678),(1187,116561655046169),(1188,1387141674135879699),(1189,1693418338057379925),(1190,140203303690415),(1191,103367511405016791560798230),(1192,15436791927),(1193,7674638256168789745804),(1195,3088727),(1196,65289927187904618030112904),(1197,1148522920622030982),(1198,57732997112673168046350472),(1200,837768497206894620),(1204,9408924972109620912304),(1205,14362787959),(1207,116558433886297),(1208,140203505017022),(1209,1085495068914647213),(1210,59157542089216055076426124762620207172),(1211,128108473974828),(1212,729669461565677620),(1213,228705331486793),(1214,1693418337856061513),(1215,1148550411902738615),(1216,16913399873),(1217,1058450378587480221),(1218,7969898764533436194964),(1219,8191327264457341984921),(1220,9408924974858399776943),(1221,12752183431),(1224,968378385838825619),(1225,7221300422609028972433429892464660),(1226,828757450333233285),(1229,1148541614534877344),(1230,108203214782563847118823462),(1231,1139509665261256732),(1240,100067638698036),(1241,11363577188362718978073),(1244,139104127500352),(1246,1531274456747122755),(1248,140195182403647),(1249,140203907703006),(1250,59489889687644719326815724927050891286),(1251,13134568228071808999492),(1252,8523404677778193956936),(1254,886442141503232741825787453510),(1255,1148541614534877382),(1256,1387155418501259283),(1257,262469585527588075253608267780),(1258,3837319117087835594788),(1259,84628386437707053687554068),(1262,11363649259700249575429),(1267,140200014717072),(1268,103367511432038939215175750),(1269,881506399244266231986502672420),(1271,31133566489239492302782484),(1274,14462814860124271362078),(1275,1387141674270367780),(1276,226506308231241),(1277,8560226109437932765329),(1278,196270745256024),(1279,35667296643782474791059492),(1280,1085498366040285360),(1282,122060488827037),(1283,140203907670175),(1284,11363649245956354187284),(1285,103370499912668569821438037),(1286,6789181033131055235208),(1287,122060489056413),(1288,1148550411634614487),(1289,11363464594523139842073),(1290,12544240881519320178708),(1291,982954919004746136508650536964),(1292,881506399096678750456002289700),(1293,140203907670214),(1294,8080520683829603762316),(1298,8560194574893215678617),(1299,1067478470241067140),(1300,8892375593004522053808),(1301,8560320675682781823109),(1302,11363577188362316259333),(1303,8560118009301302313093),(1304,1044936280230731909),(1305,140200082071727),(1306,127006345191574),(1307,140203705983159),(1308,101167352037535),(1309,5755951660631964958748),(1310,999917328065290387),(1311,127008962560183),(1312,139103992914077),(1315,2398342472200383283220),(1317,1085497816955330684),(1318,1085497817693896828),(1319,9297888682611179692156),(1320,1026922973514604573),(1321,986392784616775837),(1322,6936818041063988297868),(1323,2080992),(1324,139104396075196),(1325,139104060137629),(1327,1085498367650930864),(1328,61662153550823260607905924),(1329,828762947891437715),(1330,846786653983331405525146026057),(1331,11363577191111498047517),(1332,8892344063958369640584),(1335,138550008324149),(1336,126456051982400),(1337,1148544912935215270),(1338,1148550411701772454),(1339,72846303856306408943321222),(1341,9408924963311849701510),(1342,9335137999664684048585),(1343,1053962173263970376),(1345,9408924974859943542985),(1346,9408924974859943682249),(1347,1053968771273293926),(1348,8634058123378244501636),(1349,1053965472738410592),(1350,1053962173935091798),(1351,1053967671761666148),(1352,1139515171880018074),(1353,783714856385847430),(1354,1148520721598955670),(1355,131956697792617),(1357,16913268801),(1358,16912228416),(1359,6789185531782209126533),(1360,1053962173263577112),(1361,2064481),(1362,140203706245335),(1363,9408924972109150945425),(1364,17046446144),(1365,815240603264786496),(1366,6653284013773808845578436851466244),(1368,1085491218744918169),(1369,6346382558636177530924),(1370,837768491099987997),(1371,76473450488750592482508852),(1372,7379400247656378327068),(1373,6789108968389319229585),(1374,963869837133758550),(1375,99516876472384),(1376,8264871014483444801632),(1377,6789226074625692434568),(1378,55617339989812977199136901),(1379,7896017197248293642301),(1380,810733699196231739),(1381,93392766584030482925821972),(1382,269896318663066720822047588356),(1383,7969961814929762885780),(1384,1085486270942593169),(1385,6789194543930004414609),(1386,69218973071709751813021830),(1387,257522056795314169642618298388),(1388,13134545706773861965860),(1389,8412616112100734443564),(1390,9335038892430503157908),(1391,125357748953229),(1392,11363577188362450542621),(1393,76473450488741795987030100),(1394,8191327264457341788313),(1395,139104395567261),(1396,15200531496286605164612),(1397,56826413383380196117348486),(1398,7969898751338826875028),(1399,1324114368627269669),(1400,13208400242012121243718),(1401,846777897163530388),(1402,13134581738870489555012),(1403,257522057164172482776452735012),(1404,1765450637421649924),(1407,12618036868861838139465),(1408,72845197051650991253946502),(1409,569519521424157798756376035400),(1413,7859159740101682102405),(1414,18740564061042715864014870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25615a82a10db1 0x2543b4829f0de5 0x7e026801f00de 0xaac393406f8a8a) (w 0x1ccc1558712812b 0x13c404a80ca8143 0xa6452d80db14b2 0x1c34155872c812b)) (q (w 0x13da04ac0a1012a 0x1fd2050ca5b01b6 0x163c04a80a115ce 0x25600f804d00de) (w 0x28615882ab0da9 0x2be0508ab30ded 0x267c02880cd0b69 0xb0439940518de2))) (q (q (w 0x13400f80950142 0xab402886d681b7 0x2841fe801901b6 0x7c026809500de) (w 0x21cc4ee830680a3 0x174c12180cd10da 0x1b8c36b86d50dda 0xab437840db8dba)) (q (w 0xab43c840eb8e66 0x13404a806f0e82 0x72451d405180a2 0x1b5406d820d10da) (w 0x199c0a788330a8a 0x1b9436b85410cb6 0x1440bf8183030a 0x161c00f8019012a)))) (q (q (q (w 0x2cc3ea83348033 0x5d415f808d0ede 0xbac149857b0842 0x25405780eb1152) (w 0x13414c82eb1316 0x1d9a00cc06f0032 0x52c4cf8ae70536 0x7c0268893040e)) (q (w 0x2be200fc06f0032 0x111c5024051817a 0x1bc55a8960812b 0x660268019003e) (w 0x79a00fc27f15e5 0x1be00c85870b16 0x1842057c1af142d 0x1c5c15686f50742))) (q (q (w 0x6402687370556 0x20c200cc06f0b0e 0x100c4e7404d9596 0x2ce0cc859080df) (w 0x1c8205ec1ab13ed 0x6dc0f740db81e2 0x4560eb85e881d7 0x83a08bc4031335)) (q (w 0x1cc01b84fb0402 0x13b42974121858a 0x5362c587e08273 0x54e1c6864d0a01) (w 0xfb42a8828d1221 0xccc255849482c7 0x64c52b41678aa6 0x1944253864282fb))))) (q (q (q (q (w 0x1bf415487548307 0x29ca0c2c8a70f06 0x1b4331419983aa 0x197406180d310ce) (w 0xfcc25685610a62 0x185a036c09b0622 0x73c50640c38976 0x12b420088c083ab)) (q (w 0x7a621d847683c7 0x1e020ffc3ed0ac1 0x16043c142038976 0x84e200897c8413) (w 0x256a114c3ff0ac1 0x95211fc2771276 0x93e12281ab0546 0x96a128c3a70a59))) (q (q (w 0x27041ea42679072 0x3ec2f984d10632 0x17742f989e884df 0x15ec0ba829284ff) (w 0x1b6a145c8a5072a 0x91406287550592 0xa3614c825504ba 0x2822149c0fb148d)) (q (w 0x154c39542a98556 0x3ec58642b58136 0xc7c18d8a88857f 0xb760a18aea8583) (w 0x2bba083c10707b9 0x16b403f83330bae 0x58410e801d0126 0x253c12c811f023a)))) (q (q (q (w 0x20cc2d5820d04da 0x1864310814f0be6 0x3ec06682430136 0xbc1c0832e803b) (w 0x234c2228a5680ff 0x2164097409387ae 0xa0c08688b310ee 0x7ca0b0c061080e)) (q (w 0x25220f9c061096e 0xccc13740bb8176 0x22106c5510956 0x201a137c4e109da) (w 0x1cc58542df8b0e 0x1ed4230880685f7 0xf9c1fc85870fd2 0x41455d89e685ff))) (q (q (w 0x2b4c4f343038506 0x3e2182c283039e 0x3e63bf82530b16 0x1ed20bac1750895) (w 0x1f72183c4ad1562 0xbac47443098a86 0x294c47481748633 0xbac1648a910af6)) (q (w 0x3ae0e780ea82eb 0x78a18dc0591455 0x256218fc4ad0d6e 0x643bf4335881a) (w 0x1d0c2a187dd0d96 0x143446c43478efe 0xf9c30f87e90697 0x67c3f986a305fe)))))) (q (q (q (q (q (w 0xc1c3fd42ff868e 0xe8c19f83078a82 0x1584252823d0a5e 0xd1c398809b05fe) (w 0x1fcc27985430fba 0x207432e80f9033e 0x150c3ee80d1124e 0x3e43988ae70dde)) (q (w 0x200c2c388070e22 0x146c30f845e869f 0xb7c21d88d10a1a 0x1a8c27184f1150e) (w 0x200c1a3819f0fe6 0x23041fc830885bf 0x6ac14d8245095a 0x1d941a785410ff6))) (q (q (w 0x15ba184c0f90e62 0x81c1a3889705a6 0x1ed407c8765069e 0x200c0cf87f30612) (w 0x6ac04842df85be 0x13ac44b87fb0f6a 0x1fcc07c87310136 0xc2626a8347033e)) (q (w 0x207432e83070ac1 0x1fcc1a3809b15c2 0x3e43988341033e 0xc261848a5a860f) (w 0x1fec3da823115ad 0x7a454385411132 0x16f4175897f0326 0x1bbc06883470d46)))) (q (q (q (w 0x1cc40cf87f30612 0xb6406d41e981f2 0xc1c451843f03f2 0x1bbc06881e90e9a) (w 0x201c16f82ff0612 0x1cc415587dd0b0e 0x200c0cf87f301f2 0x1e9440140db8a86)) (q (w 0xb7c06d8711058e 0x19aa06dc77f0e86 0x2c00180f98b0e 0x7a6356819f801a) (w 0x150c0fcc1590d11 0x1a4c2c786888463 0x18d404089e685bf 0x67c33580190ce6))) (q (q (w 0xc11886570d06 0x7320cfc00d0016 0xdc2118c3370c02 0x1aac56e8a5b09e2) (w 0xbfe344858b0d4e 0x1cf2183c50911a1 0x6ac4ea83e10256 0x151435081830cfe)) (q (w 0x1aac45185410bd2 0x162c14e86350d4e 0x1d5c33582f50b0e 0x10c005867b05fe) (w 0x114020800d0006 0x9840448087008e 0x2b9c35542ff833e 0xc26344858b0d4e))))) (q (q (q (q (w 0x162c34442ff85fe 0x5541648148866f 0x1aac520807702ba 0xbfc1b5836f066e) (w 0x21c04080030016 0x21342a186aa80ef 0x214433580190b16 0x34001800b031e)) (q (w 0xbfe04480870102 0x158433983e704f5 0x197434d81831226 0x228c2a085e9029e) (w 0x18d435385dd103a 0x19fc2c382db124e 0x114167866b05ea 0x9840448087008e))) (q (q (w 0xbfc03b80b70aaa 0xc00587570496 0x1160fc819f001a 0x11416481590cd5) (w 0x11600680030016 0x24434788970d4d 0x150433f86a10356 0x151426a865701de)) (q (w 0xcdc355856f0a86 0x155400680030016 0x11417f8077033e 0x149a022c3090cf6) (w 0x6ac439407789c2 0x11416f4159819a 0x11600680030016 0x20400c85431099)))) (q (q (q (w 0x29a2040c089010e 0x1a6a020c0470082 0x15841f083ed07ba 0x19cc020868f095a) (w 0x2f440e865d0102 0x67c2aa80470086 0x192c156858f0d3e 0xc005800d008a)) (q (w 0x1a6c32e894a8083 0x2b844518183103a 0xb1c32b82f51436 0x18cc279856f0a86) (w 0x22404380470082 0x9842a086a10aaa 0xab42c7869f033e 0x34022864b0cd6))) (q (q (w 0x19fa001c0030016 0x7a435380030a8a 0x166c0d588a08007 0xc0fc400b8486) (w 0x3625780da8007 0xcfa020c81501b5 0x122426040438912 0x11e2448340808b)) (q (w 0x203a040c50901b5 0x126406d40878912 0x60e24f80da8113 0x36a0cfc49b01b5) (w 0x128c06d41e9893a 0x77624481dc83f3 0x36a13dc4b301b5 0x12d406d42cf896e))))))) (q (q (q (q (q (q (w 0x75e0eb80da85bf 0x36a17fc50301b5 0x142c06d43098a1e 0xcee19d80da866f) (w 0x36a0e8c1d101b5 0x21e406d41db83b6 0xd0649780da867f 0x36a1a3c96901b5)) (q (w 0x209406d434f929a 0xdc63cc80da86bb 0x36a1c0c9c901b5 0x21ec06d4395940e) (w 0xf063d080da877b 0x88a1e7c8bf01b5 0x128406d42238912 0xe461c880da87ab))) (q (q (w 0x29c21eec53301b5 0x284406d43f38912 0x109654280da883f 0x36a214ca8301b5) (w 0x29dc06d444792e2 0x119e40d80da8897 0x254223acaa701b5 0x12c406d44778912)) (q (w 0x12662448b02892f 0x36a24dca3f01b5 0x1a1406d449d946a 0x45608a80da893f) (w 0xd5a250c51301b5 0x29d406d43578912 0x7660ec80da8913 0x36a0f9c1f301b5)))) (q (q (q (w 0x286c06d41998332 0x36e18380da8947 0xc1e16f81d70305 0x12be25f83a713f5) (w 0x195a258c58b0d15 0x1a2c259c0190a86 0x3144eb44b58b16 0x101620283d6896f)) (q (w 0x23aa25cc3fd0ac1 0xc04644c187da 0x130e0018888811b 0xeaa268c0030c3d) (w 0xc11b43ab8006 0x1386001886e846f 0x256a276c0031149 0xc43544f78006))) (q (q (w 0x140e001887089f7 0xc2a1b6c00306d9 0xc467430b8006 0xf3e00183ce8a13) (w 0x112a285c00314f5 0xc215444b8006 0x143e0018ad48857 0x4ea219c0030865)) (q (w 0xc4a1413b8006 0x145e0018b008a27 0x2baa293c0030cd9 0xc25045338006) (w 0x1536001869c8943 0x8fa01ac0030069 0xc549423f8006 0xb0600182c08aaf))))) (q (q (q (q (w 0xa2a16ec00305b9 0x16dc4e240038006 0x18a4429428b8be6 0x168e1998559129e) (w 0x23212dc2a504b5 0x75c0f945a78212 0xadc50441f38506 0x199c41987748b5b)) (q (w 0x88427b82f48b67 0x14a4053817909da 0x1fd2053c5790aee 0x20444f445b589d6) (w 0x2a2c55283310702 0xf3c11581e909c6 0xe542bb8509086a 0x1fd42788081077a))) (q (q (w 0x17cc41b88bb059e 0x2442ee85e30f62 0x161c3fc81ab049e 0xe0626a87d90136) (w 0xf3e1c0878f0e19 0x13a427c82dd1515 0xa274c7f70592 0x2a2c27e8143028a)) (q (w 0x13e41b7851489f3 0x13c43fa436f8592 0xf3c3b084e906de 0x1fe43fb85b50fe2) (w 0x1bac05b877b0b0e 0x29a1b7c7d901a2 0xb7c05343cf894a 0x5d43a444f98102)))) (q (q (q (w 0xaac45e80bd0ec2 0xeec2b041758356 0x207441b865d109e 0x13e425381750bc6) (w 0x15043f881ab0fea 0x1fe400c86c70e1a 0x1bac04d877b0b0e 0xdbc47a87d901a2)) (q (w 0x1f643fb80d10dd6 0x1d2418c876082eb 0x2a2a18cc243048a 0x24c4318361063a) (w 0x13fc28284910662 0xf8403084bf014e 0x197447685610f62 0x95c2ee881d0b6e))) (q (q (w 0x129c00c86c70632 0x1fe427c87f108ca 0x1f6404d877b0b0e 0x249c43f870c863b) (w 0x199c2d988330356 0x129c18e88110ac2 0xa6427c85410fe2 0x26c3bd85870ff2)) (q (w 0x13a218ec56f0fea 0x1d8438682951582 0xab414d82ab0dd6 0x1f643bd80190d8e) (w 0xdbe3fb8175063a 0x2a940d588bb0101 0x13ac27885150fe2 0x20dc3c7870d0fea)))))) (q (q (q (q (q (w 0x1b1c18c82570bc6 0x1f642c387f90032 0x142423a431989aa 0x1ec41de839509da) (w 0x1d842248091094e 0x1c343f883810356 0x161c3fc84f309d6 0x225426a87d90136)) (q (w 0xc741b783191022 0x150c3fb877b02ea 0x10c45940918fee 0xb7c0f4416182c2) (w 0x2442a2872c82eb 0x2042bb40918fee 0xc7642b85608633 0x2a6a1b7c33b020d))) (q (q (w 0x2a1c0c77b0ad6 0xcf21ddc2b909b6 0xa0c08a844b00c2 0x2461c0809088eb) (w 0x28921c0c8e10421 0x41444d44e9897e 0x51426181568a2b 0x8ec11a808c828b)) (q (w 0x16d612288c08987 0xe361c4838d0921 0x1dca2ddc3ed14c9 0x151c3de85bd8032) (w 0x175e2c787728b93 0x134423045e98122 0x1dca2f7c3a31162 0x17bc3e985fb8b0e)))) (q (q (q (w 0x1841d18363008e 0x1ef22f7c4bb082a 0x1ea447686018a8e 0x17a42e486c10bde) (w 0x17bc2e486c08c1f 0x16043e745c98bd2 0x12ac2e487a88bd3 0x183c32d85b7071a)) (q (w 0x45c3e045c98136 0x45e47684c10f7a 0x1f022e4c5c90f95 0x150c23087bd07ce) (w 0x45e3e981170f52 0x1b043e0834b09a1 0x1ef21a5c01907ce 0x1f4c08b834b0a86))) (q (q (w 0x161c2b087cf0122 0x196c3b9858b0b1e 0x1f14253838d0b6e 0x45e3e5809b0b92) (w 0x45c23285410f89 0x1f3a1c6c5e90697 0x1dca230c2b90a82 0x134657387cf055e)) (q (w 0x134437182ad0ee5 0x1302230c4610e0a 0x13a268c5bb12ae 0xd4c01085950b62) (w 0x182412b883513a2 0x199c33288c11066 0x1bc3de88ed07f2 0x1ea425584d10f82))))) (q (q (q (q (w 0xe241c3809b0086 0x1e2c03e86910716 0x118423685390a76 0x1f141c687d30f96) (w 0x1b02037c11708ca 0x1f2c03785bd0bde 0x180408b84650f8a 0x1be08b84650f8a)) (q (w 0x2441a585890f9d 0xcf41a0406f80de 0xb7c2fd87d3083e 0x2441a1806f0f96) (w 0xcec0c1407d8bae 0x4400485f4822f 0xbfc46a41838026 0x138c27881828683))) (q (q (w 0x1f4c3e5842501b6 0x36e2eb80910b0e 0x2420c1c40f0121 0x644048434b8822) (w 0x63e0c780908323 0x2421a9c3990121 0x10fc0484387873a 0xe2e21d80908713)) (q (w 0x2421c6c43d0121 0x110404843998886 0xe8e1d18090873b 0x2421d2c3a50121) (w 0xe7c04843a98752 0x103e22b8090873f 0x242208c4530121 0x10240484415882a)))) (q (q (q (w 0x102e20580908813 0x242201c4030121 0x10e4048441f88aa 0x62e0c58090884b) (w 0x2420c4c1890121 0x118c04841938326 0x10ee22c80908873 0x24221ec45d0121)) (q (w 0x116c048443f88be 0x1106227844c8123 0x25ca20bc44f082d 0x15ac01c44438976) (w 0x2f615580bc8073 0xdba172c39b05c9 0x20c293436f881a 0x58e25481628737))) (q (q (w 0x2992226c5590981 0xa040ce444f8ab2 0x72e01e81ca833b 0x1b2140c55909a1) (w 0xfbc106406d80fa 0x114e2ac88fc841b 0x14b207bc55b01ed 0xe242bb4455866e)) (q (w 0xd841bd800888af 0x74408b436186c6 0x36e06d8772822f 0x1c920e8c389130d) (w 0x1ea403e84598a8a 0x196c226407d81b6 0x116e1d1852e81b7 0x1be03e806f08b1)))))))) (q (q (q (q (q (q (q (w 0x1f61d184150875 0x10ea22cc3ad0501 0x10ea22ec43d014a 0x16dc06d445f870e) (w 0xf04160835a81b7 0xe8c0c184250676 0x118e1d1835a88c3 0x10ea260c3990af9)) (q (w 0x162c3e744d18712 0xf5a037c77300de 0x1bf2293c3890816 0x9b22adc6b10032) (w 0x3ec2e083d3091e 0x53c2aa83fd075a 0x1474260426d8be6 0x4c00480f8891f))) (q (q (w 0xe1c21c40f98022 0x14761fc85608983 0x15ae06688750971 0xd9a0d8c06f0361) (w 0x1bc305436780de 0x172603789d28b7b 0x167207bc06f01ed 0x1bc32c459d80de)) (q (w 0x76037801c8baf 0x1582037c2ff00ed 0xdcc26f40778b66 0x101413d846089bf) (w 0x108422044058676 0x5160a181448883 0xe642ba85090a59 0x17e02f81f088c3)))) (q (q (q (w 0x116a2f4c3890af5 0xea4295445b897e 0x17d61d480908bdf 0x136428384e30a51) (w 0x141e1c383a9011a 0x14a22fdc3a306c5 0x13c45714529897e 0x182e11b852a8c03)) (q (w 0x1342307c4090875 0x119a268c3e112de 0xe241eb46118102 0x187e11e88c88c2f) (w 0x18863bb858b1091 0x232a314c5870eed 0x105421c462b838a 0x118428485068c5b))) (q (q (w 0xef418c83950716 0xe562c387e305be 0x232283c38b0631 0x42409446398322) (w 0x13640fe82f48c87 0x15dc2bc838b0732 0x161c3f1852b070e 0x1f84279858f047a)) (q (w 0x15ea0fec7df0b16 0x2341c5842302e6 0xbd61c383a909b2 0x192e2bd84cf087d) (w 0x71e2268333038d 0xbd432583890fae 0x14142a087db08ca 0x26c0fe84ff0a1a))))) (q (q (q (q (w 0x161c3f186210e52 0x8f422d87ad0956 0x162c3f084f30b1e 0x12ac0e341fd8fbe) (w 0x7544ca84b2838f 0x9c4139809d0d86 0x20c21f8a3d021a 0x142c2f4838906ae)) (q (w 0xbd444281c70fae 0x14142a087db08ca 0x1ca404d84ff0a1a 0x116c02187ad0c42) (w 0x9c63f184f3047a 0x14ac2bc83a909ed 0x8f427981fd04e2 0x162c3f0858f0fbe))) (q (q (w 0x27520fec5870fc6 0x1f6c1f682718356 0x13dc2a087d70e8a 0x1ca42bb85790712) (w 0x1eb41d487e30c42 0xe8c3d684ab0746 0x1d7431087290536 0x162c3f0858f0fbe)) (q (w 0xbd60fe87090b0e 0x18041abc5090a55 0xbd42bb838b0732 0x162c3f0858f0fbe) (w 0x118a17ac5870fc6 0xd143d68463897e 0xf8418784910662 0x177446088ef0b6e)))) (q (q (q (w 0x129c232824f0356 0xbd427f85410fb6 0x162c3f081fd0e12 0x91404d87df0b1e) (w 0x1884394875d0536 0x163c1ca814c83fb 0xf740828496829b 0x7f40a687de85eb)) (q (w 0x1254141862a829b 0x18dc57b85b70ea6 0xcec155884f08ca 0xd8c38b830f0662) (w 0x12fc030888506ca 0x1b443dd87ef0746 0x1f8c00c83f907ce 0x20342c7809b0a86))) (q (q (w 0x7f62af83e10b16 0xd162c585411019 0x1eec1fc85430fc5 0x1c5c11e84f308b6) (w 0xd1440081fd0356 0x7f62c5880d0b1e 0x34419b84a70a61 0x142404686f50a5a)) (q (w 0x10e40c5817d031e 0xd9438b830f0356 0xe8c25f8061110a 0xaac50c43458fc6) (w 0x249c10d43958356 0x15bc37a82c701a2 0xe5438b84f30742 0x199c32e883310ce)))))) (q (q (q (q (q (w 0x26c25683110ac2 0x20340fe85430fc6 0x10541a243a18b16 0x6436883a10f76) (w 0x20342c785430fc6 0x203416b81fd0b16 0x35431a41fd8b16 0x8c12e42d781be)) (q (w 0x43c0464023804a 0x9608280d51576 0xd2a087c58b0f09 0x6942eb43458b1e) (w 0xec406783b90743 0x219c1df83c5075e 0x10bc1b340cf9056 0x3041df85a1084e))) (q (q (w 0x271c29c84690042 0xc4423c890b08fe 0x79a060c3f9095a 0x135c1d0410f821e) (w 0x5f443441e789ba 0xd921d0c335021a 0x54a1d7c4bf0746 0x25c0b2821f098a)) (q (w 0x2bfc4a789110922 0x17cc2db88670c12 0xc4432d865d0cca 0x202a0a9c33308ca) (w 0x179c25c41fd83fa 0xaec04d843107fa 0x7f439b42bb818a 0xe8c0c7862c8773)))) (q (q (q (w 0x1e1408783b8877f 0x10be04d89248773 0x1e2194c3870651 0x16c054852f0706) (w 0x136c18f43838752 0x10544c244978356 0x60c1d184388967 0x10f41d184188baf)) (q (w 0x2f4065462b887e 0x1144046462d89ce 0xe2c21e845d0316 0x21c0cc44519016) (w 0x64c0c5808d10fa 0x1b342aa85611016 0x66404646358032 0x10e40438a97074a))) (q (q (w 0x10f41cc880b10fa 0x15542b0880b0c6a 0x1b3443e8a97082a 0x1f7c1f380190ac2) (w 0x161c2c589810a86 0x19742aa83cd0b1e 0x102419f4199903a 0x23219fc087152e)) (q (w 0x117421e863582da 0x21f419f856107c2 0x174c078880b0712 0x17a42bb82d9045a) (w 0x163c2c5880b0712 0x17740a785550b0e 0x6643f5881d0cba 0xcfe1fc87de8333))))) (q (q (q (q (w 0x174e36680190fbd 0x192e2c3857b1015 0x15da326c5430fbd 0x161c405864b0eb6) (w 0x18b41c58095141e 0x23ec37882d10ade 0x260440585430fbe 0x1c4c13085870b1e)) (q (w 0x15044c040958332 0x18b61f3864c8333 0x15dc0b685110119 0x14461c4843d08ba) (w 0x13dc36689130e9d 0x192e16c8191031e 0x65c460848d0461 0x1f7c00a83e713d2))) (q (q (w 0x4ac20980d501be 0x9a436680f100c2 0xd0c10b82930e42 0x13dc1c7808d0e9e) (w 0x5616c82450136 0xe943db8a9703fd 0x10e421a8399002a 0x14443f5864b087a)) (q (w 0x6642c3880b0136 0x56122858f06d6 0x4ae20a81830ba5 0x163c1f088c1152e) (w 0x18b42b042178332 0x17a422387eb010e 0x91410b80150463 0x163c04d82c90ece)))) (q (q (q (w 0xa642c3880b1302 0x17742f9814f0356 0x1c4c154881d0cba 0x8c200ac1990ffa) (w 0xe9421c42318136 0xfb436687b70326 0x2432149c74f057e 0xf6427f83090662)) (q (w 0xa4c3f583890aee 0x67a149c09b0abe 0x230425280870612 0x85c07881c50526) (w 0x1d3c121872104d2 0x8c416c882d09da 0x197400a86f105a6 0x177440e814f0b6e))) (q (q (w 0x94c38981ab0552 0x202c4c0858f0136 0xa640cc87fd0b0e 0x75c19d8390802b) (w 0x21c54b83710612 0xe940484231894a 0x13dc2f442938326 0x1fac3db83890526)) (q (w 0x641f383f90d9a 0x15841f085430fbe 0x249c40e865d0462 0xb1c04a87670e9e) (w 0x163c04d8015040e 0x6642c3880b1302 0x8c60c98438802b 0x1f341f8839f0d9a))))))) (q (q (q (q (q (q (w 0x11741c4838b0fd6 0x18b43f542bf87c2 0xcfc3db43098712 0x23219fc3530a86) (w 0x62c2f48aa5045a 0x641f386cd0fd6 0x19342c3880b0b1e 0x10f421d833f0f9a)) (q (w 0x202c1f082bf0612 0xafe2c789810b0e 0x13dc276822d099d 0xcfe2bb857b0613) (w 0x202c1b8c45d087a 0xd6a1c7c58f0b0e 0x1edc18784a506a6 0x285443085610662))) (q (q (w 0x17cc263865d13d2 0x26c2ee85e5103a 0x1d9c163871286a7 0x19321c8c9270552) (w 0xe2c3f587cd06a6 0x202c1c784350712 0x1ff41c8858f0b0e 0x66400a82bf1302)) (q (w 0x19742b08a970256 0x5415f8391103a 0x1ff44c0858f0136 0x91410b40158332) (w 0xb2438987670356 0x6643fe898105a2 0xd2c366412b8532 0x1bc406880c50fbe)))) (q (q (q (w 0x4ae00a858f0256 0x260437880d10c99 0x2bb454b4217802a 0xf9c49e88c101e2) (w 0x10f421a83890fd6 0x1f7c00c86cd031e 0x93c2ee85f30a86 0x1c4c3b381ab048a)) (q (w 0x4ac10b82d10592 0x163c14c8015016e 0x1ff42c3880b1302 0xe9404640158332) (w 0x12940438a97069e 0xf9c15581ab0892 0xe241c587eb0196 0x63c21e84390732))) (q (q (w 0x15bc00c84d50d9a 0x26042c785430fbe 0x6643fe85871016 0xe642bb412b802a) (w 0xe9427e808d099a 0x64c046421786fa 0x10ec21c8399057f 0x21c2b7834f042e)) (q (w 0x42c1ed4087894a 0xa4c2bb822d011a 0xf9c3f583890bd2 0x21e04d80870ac2) (w 0x21c3db8a970a39 0x81c154881d0cba 0x202c4c0858f0136 0x540cc87fd0b0e))))) (q (q (q (q (w 0x1b3409586f101a2 0x32c2b740878032 0x64366808708a2 0x542c389810b1e) (w 0x128409f80ca810f 0x24dc0ab856f0e9e 0x1bc43898095031e 0x219c05b80d1072a)) (q (w 0x19740a9831d1066 0xc442b083ad0cce 0x102c3db8a970fd6 0x21c36683e1082a) (w 0x542a187df0032 0x260440581990ffa 0x26c35285870b1e 0x1174184843c802b))) (q (q (w 0x21e20585e90aee 0x2560c9818b0119 0x1b62085c4030c2d 0x1054098412b8436) (w 0x12ec397413f80c2 0x161420541578e66 0x39c32a41998262 0x91412d421781b2)) (q (w 0x96e01686bc845b 0x1422022c3a90089 0xa0c0e780eb1472 0xc262c387708527) (w 0xd3e02d89e70f76 0x64a1a2c345025d 0xe0a1a9c1290b1e 0xd4c06a858f0326)))) (q (q (q (w 0x1eec44189e70a12 0x1dc400281050b0e 0xa0c252834f1116 0x12ac3db84a70f66) (w 0xe0e27b857a86fb 0x163c3dd826f071a 0xe3e0198587090e 0xe3c094858f0315)) (q (w 0xc6c12085090212 0xd3c1be84c90382 0x1edc3b887b30526 0xa0c25284ab094e) (w 0xdf602c8a2e869f 0x279c1c7c5870f75 0x64c1d4825a8723 0x13242c7825b8482))) (q (q (w 0x16c12081f70336 0xe7e14187710722 0x64a1c8c05b0721 0xf6614181290b12) (w 0x104e3b885450c8d 0x64c1d481270871 0x163c0fe89e710ee 0x111e3b882830b0e)) (q (w 0x163c46081930b85 0x1dc44f38277026e 0x111c1c784518506 0xd3c0d987030556) (w 0x1eea223c1a10ee2 0x1c0c155830908a2 0x111c26481bb0062 0xd3c0d081e103d6)))))) (q (q (q (q (q (w 0x1dc42098723073e 0x150c1c4863e83d7 0x162c2c787b901fa 0xc260d582ab1182) (w 0x17cc49e843501f9 0x111e1f385610cb6 0x40441988670729 0x158426e86670cba)) (q (w 0x4060d582ab0892 0xf841f5819300a5 0x3c422387ad0202 0x279c47c82790f5e) (w 0xc241238249026e 0x1a341a785510506 0x4ca029c0170ee2 0x1eb4073816b057e))) (q (q (w 0x4061f083e707d6 0x5841c483f50f59 0xf8408087af0932 0x1d62080c0590506) (w 0x2a7c44d86e114ce 0x58408687ad057f 0xafa0b0c7710506 0x22da15fc7710506)) (q (w 0xafc07882730a6a 0x6c43dc42bf83a6 0xf441da83b30a86 0x13140d3857f086a) (w 0xdc1878a1908f2 0x424139808d00d6 0x11943c3868d01e2 0x1ebc27f8703002e)))) (q (q (q (w 0x1eb4073834501ce 0x197443385f3057e 0x196c2db849309fe 0x5843d781c508ca) (w 0x4042b086671066 0x7b40e98551069e 0x1640298703047a 0x852035c7710506)) (q (w 0xabc37087b909e6 0x8f40358299055a 0xe3c3b880530e06 0x104c391839f0cc2) (w 0x279a029c1eb0ee2 0xe3c035c3050482 0x1dc40f580530992 0x8d456140538f6e))) (q (q (w 0xea4275852e8203 0x162c2c782410f72 0x1eec4f387b70cc2 0x5863b8846f0b0e) (w 0x35c39181370611 0x163c0c987b70252 0x161c3dd89e704f2 0xd3c14181610f66)) (q (w 0xe4402981050ee2 0x16c1ec41378ee2 0x2d40e98173011a 0x15143dc8a6304f2) (w 0x586082828301ae 0x9e4295857501f9 0x279c279823d0752 0x162c0fe87b90f6e))))) (q (q (q (q (w 0x58439185870b1e 0x14c08281370e06 0x1d8a029c2830ee2 0x2dc06a89270256) (w 0x4ac25d84608257 0xea43338833087e 0x5340c9801511da 0x9e41a980d90b1e)) (q (w 0xa0c02d81fd0a2a 0x1642095c10500a6 0x4de0b3891108da 0xa0c46581d30049) (w 0x4ac4f381fc82c3 0x6c610f81ca8257 0x1fb447685430fad 0x95c40e858b0cba))) (q (q (w 0x162c2a187ec8397 0x7f602d89e683d7 0x1f5a10ac4ff146d 0x196c47681eb83d6) (w 0x71410a84930b6e 0x14ec122875f05f2 0x7aa10ac5510506 0xab402981cb01a2)) (q (w 0x7ae029834f042a 0x7ac2c7840b03a1 0x16c04641d18086 0x1de42c387ee83d7) (w 0x8540e88778842b 0x1ba211ac5490e56 0x85c192805503a2 0xcf424d82150ef2)))) (q (q (q (w 0x5202ac5490e56 0x25742bd42178482 0x105c10b86bd0822 0x16410a87790506) (w 0x155c2a4872b0382 0x8d43748069010a 0x2aec099833d0936 0x8d4374855711ee)) (q (w 0x126c141808500aa 0x85202ac059067a 0xc0a02ac05513ce 0x4ac395406991ee) (w 0x15432a8549042f 0x126c10a85710ef2 0x1943f54055867a 0x73c0db81fd046b))) (q (q (w 0x15610a828300aa 0x90428984830a5d 0xd644f38a330106 0x11c2878283097a) (w 0x9ce10a806105ea 0x1fac13984af13cd 0x15403082f5008e 0x163c20a4055842a)) (q (w 0x12bc02381d684e7 0x85414189e7047e 0x11d43f5423f8fd6 0x8544f38083057f) (w 0xc162c787788607 0x1fac28481f704b6 0x96e02d80830506 0xa0c0cd82410fd5))))))))) (q (q (q (q (q (q (q (q (w 0x66e10a89e700b6 0x4a40c9854b082d 0x2194082888101ae 0x142402d82830caa) (w 0x8544f380830fd6 0x279c02a819b04b6 0x6e410b419b842a 0x8ec51881f70caa)) (q (w 0x16c181819b03aa 0xa0c11f89e70106 0x85e10a85710ef2 0x1952034c0690429) (w 0x279c51c899503aa 0x8541418a6303fa 0x8fe0d5834883ab 0x1f5c47b834b0795))) (q (q (w 0xd240e882f70dd2 0x1ebc10a8779047e 0xf841e587d6847f 0x72c4608311016e) (w 0x1d7c395824511de 0x1ac17c81a1157a 0x162c11f800f039e 0x8543bc82830b1e)) (q (w 0x1f9c16f8465094a 0x1fac25f87af00aa 0x6cc03541cb842e 0x10cc168800680d7) (w 0x7f432a86e90202 0xd24279812b03a2 0x1de4141858b0fda 0x854035823d0ae2)))) (q (q (q (w 0x6ec5318654800f 0x1c2c035800703c2 0x1fac16f84bf0396 0x1ae10a8283042e) (w 0x8f402084e9000d 0x8540fe87eb0506 0x1e03580350e16 0xdac1bf80710701)) (q (w 0xcac45c832e8083 0x24cc4774101800a 0x7840dc852f0e56 0xdfc1bd80410342) (w 0x16c11d84650202 0x298c4f3875f03ae 0xa0c38580070a2a 0x1543f382150ef2))) (q (q (w 0x1faa003c06b061e 0xdfc0f081df0a5e 0x279c02d810106f6 0x1ac1418055042a) (w 0x6ce06c80b48257 0xcb409dc13b0fd5 0xda40a3812b0366 0x279c441805b0202)) (q (w 0x14082851500d2 0x1ac02a82150506 0xd4141813a80d3 0x279c041806b00d2) (w 0xea40544101842a 0x74418286e9031e 0x236a095c2150ef2 0x4ac39587790a8a))))) (q (q (q (q (w 0x4040cd81e50fd6 0x75c003820713ce 0xc2c017821503fa 0x8d2003c06b00d2) (w 0x1c53181fd006a 0x1e03582150506 0x8541418a39057d 0x1caa01ac007039e)) (q (w 0x1940d08abd11de 0xd423284a70fd6 0x73c0fe82f90ebe 0x1ac1878007001e) (w 0x1de414180550fce 0xa743854007842a 0x73c17c81d50ebe 0x1c10a87790506))) (q (q (w 0x1ba4165870a806b 0xa6c14f829d0e56 0x2b1c47b842a80ab 0xbac14c870b033a) (w 0x1c02a875f006a 0xd2201ac2150ef2 0x1c01a82ab0566 0x25e455d40078ef2)) (q (w 0x161c16b40358daa 0x2274141810d10ee 0x16c44d817d0252 0x23a417482e7011a) (w 0x1cda02ac283021a 0x15415680658b0e 0x156141810d1136 0x2c40b08ac50ead)))) (q (q (q (w 0x21dc02a871b1126 0x1da202ac283021a 0x43c44d85450072 0x43414180550b0e) (w 0x1c542cf801e8073 0x2b1433440558a8a 0x154564889302c2 0xa6c14f82a1053a)) (q (w 0x43443b80390512 0x19aa01cc2990506 0x163437e8161158a 0x43443b82890546) (w 0x66202ac0390506 0x1e14046805b02fa 0x23a444d82e705d2 0xa0c38e80550eaa))) (q (q (w 0x1b6a02ac039021a 0x61455f82bd0222 0x2aac00f825f0dfa 0xe402a85450f06) (w 0xa0c08688770532 0x110444d8146803f 0x2d451e81730842 0x2b3c205810d004a)) (q (w 0x151454e40258506 0x2aac567840b0073 0x156141810d10ee 0xdc37e8041064d) (w 0xc4413381a10356 0x1ddc3b8877d08ca 0xc6a01bc755048a 0xd3c44d80370406)))))) (q (q (q (q (q (w 0x75c27d817d0132 0x7c46588f910d2 0x1c74068840d0252 0x4bc203877700aa) (w 0x1b6c086828300b2 0xde141810d153e 0x22c13a82f11551 0x4bc2058037010a)) (q (w 0xde086828300b2 0x75c20680430049 0x241c4c88acf03a6 0x43443b80370cd6) (w 0x13c19c40258506 0x192430185b109be 0x69c05785a10b2a 0x11e418984c50356))) (q (q (w 0x16fc41b8493109e 0x119430c861d0b6e 0x242404d83111202 0xd3c04785890f06) (w 0xf842058179011a 0x1dc4021890307be 0x1db4343810d0232 0x74c0e289910156)) (q (w 0x1b6c141890703ae 0x9406c877701aa 0xde00380550e3a 0x12f40fb848506c9) (w 0x6bc0d380668083 0x20ac11688170356 0x191432088330ba2 0x1df42538465092a)))) (q (q (q (w 0x1d5421683f50082 0x23c0c980a50662 0x21a427d81071136 0xcd420683a102f6) (w 0x1b6c3bb803700c2 0x35406c81c503ae 0x43414189071322 0x26c3b68687003e)) (q (w 0x9405b80550e3a 0x13a43c0401f800e 0xc447c828309f6 0xa0c02c8335004a) (w 0x75c02189028063 0x19ac01888e9004e 0xa0c0868877003e 0xc444254027800e))) (q (q (w 0xd3c3b880df0db6 0x15438e809b0062 0x7c33580e70eee 0x2dc141810d10ee) (w 0x1c013840b004a 0x102c2c487831212 0x4341ee8007004e 0x1a00fc58f000e)) (q (w 0x64c098402591d2 0x10c4c3402780b6 0x21a4046813f02f2 0x232c0e981d7004e) (w 0x1c08682830816 0x1cca003c01f004a 0x1cca00fc1f50482 0xc6c33440258896))))) (q (q (q (q (w 0xc614185090526 0xa0c18d80eb0cd1 0x6dc04f89e6806f 0x298c33481570506) (w 0x106141873708de 0x1ccc0ab85090271 0x1e4054405588de 0xea4284888b00aa)) (q (w 0x64c01a814b0e66 0x41444189e700b6 0x1cdc02081cf0cd2 0x17ea01ac58f0506) (w 0xd2020c061082a 0xbcc24740358b0e 0x4a40198065090e 0xdc01881090316))) (q (q (w 0x163c141873302ae 0x70402c800508de 0x16f44fa4031806a 0x1cd2019c375083a) (w 0xd639b85810a86 0xa0c099819313ce 0x28ca01bc58f0696 0x4b201ac0350506)) (q (w 0xd404681090316 0xd2c141803700b6 0x279c03240358b1e 0x4c202ac05b006f) (w 0xd2c141802710d2 0x92013c0550b1e 0x15414180270212 0x19a40e7801e804b)))) (q (q (q (w 0xa0c01a80e701b2 0x11200fc03700aa 0xd2c21c4045874a 0xdc012801f008a) (w 0x163c01a8027024a 0x714531401f8062 0xac4f788770cd2 0x1c14180b7024e)) (q (w 0x135430385cc804b 0x3c41e985a30c4e 0xccc11880250252 0x12bc39183e50952) (w 0x156423280a900fe 0x11d428483a9008e 0x1cbc1e682830e66 0x1cdc0038729075a))) (q (q (w 0x20c018801f0b0e 0x163c01b819300b6 0x9ec19e81f8803f 0x10fa012c4890102) (w 0xe9c01440278716 0xae25f80408053 0x144c046802910c9 0xfea014c4bf0a12)) (q (w 0x161c37e401d803a 0xd62c587148063 0x1bdc2a280378dfa 0x11616781168083) (w 0x1c5a02ac3a30875 0x150c01b40678b0e 0x1a60598136806f 0x1c4c4f38241093d))))))) (q (q (q (q (q (q (w 0x162c37e406b894e 0x2744069806880ff 0x199c2db8833124e 0xd3c22688c10cb6) (w 0x19e4381833d0936 0x94c37e88930dfe 0xf3402086fb048a 0x1c242ad800707ce)) (q (w 0x143a034c70f006e 0x18417a804704e6 0xf3437e870f00d2 0xdc384855b000e) (w 0xd9c18a897480d3 0x16842e085690ace 0x219c0f989d108ca 0x6840d388331056))) (q (q (w 0x230432d86670cba 0x19e4030806b0ac2 0xeb4447809b0dfe 0x1c1f38041048a) (w 0x454389406b8ab6 0xcf4256856102a6 0xf9c034806b0e06 0x156c38b8007079a)) (q (w 0x224c01b87090b0e 0x26c12986790df6 0x19a01bc6fd0082 0x1ae0eb806985f2) (w 0x2a60b181b1038d 0x1a2035c28300d5 0x1bf40358163038a 0x1a60038283006e)))) (q (q (q (w 0x28cc04180290e25 0xa0c020825313ce 0x1a4381806108de 0x10600383cd008e) (w 0x91c12480231599 0x8e12a8a1913d6 0x10637e804100cd 0xb3c1c985970e25)) (q (w 0x1a4381804103ae 0x18ca020c283006e 0x16c04f88870382 0xdc1418a630726) (w 0x1c3c4bb80410e1e 0x25dc38740698082 0x90418d406b8082 0x1c5c28a89e70c66))) (q (q (w 0x73c03587130062 0xa0c020870f00d2 0x150c3844031806e 0x1c54018855b006f) (w 0x26740eb403180fe 0xf9c3854041838a 0xdcc1aa40698712 0x54c226406b86ee)) (q (w 0x10bc10e81cc80ff 0x90c07d8913041a 0x10d41404083829e 0x129c4fe884e813f) (w 0x9c28d85768163 0x2ce2b780cb0716 0x5ec05940b5831e 0xa2405a879b0602))))) (q (q (q (q (w 0x156c389858f05b6 0x161c38b85430e12 0xc437c858b0e2a 0x1c2c03f870281b3) (w 0x21c1d183e1094e 0xe2c013843d0632 0xc437c85550cf2 0x1c5c2a0870f0ab6)) (q (w 0x17140af810280ff 0x53c000815304d6 0x196c0d781a709f2 0x12b411285611182) (w 0xefc3818adb07f2 0x32c2a286f705a6 0x5ec2a0870f00fe 0x156c06c82990602))) (q (q (w 0x1c5c2a187090032 0x1c542c785870e26 0x155437f86790b16 0x1be416d824b0512) (w 0x1ec081407f8062 0x86413585c50466 0x42ed846502a6 0x2bc27c814f0b6e)) (q (w 0x230432d81af034e 0xfe425682250ac2 0x156c1df870315b6 0x1c2437b82d30032) (w 0x15bc2a182990a8a 0xa242aa86ff0cf2 0xc437c82db0496 0x1c4c2a0870f0ae2)))) (q (q (q (w 0x54c01587028003 0x1c2c02383e70ac2 0x155433c855b010e 0x129c2b880310df2) (w 0x32c1c580370632 0x1504387800100f7 0x6033807f0e26 0x2033c0050291)) (q (w 0x1c3a000c0350b1e 0x13ec04840358a82 0x17a41d1845b00ff 0xfe438587030712) (w 0xf842a1870907ce 0x129c2b0807b01b3 0x161c3898717006a 0x17e432f85550b1e))) (q (q (w 0x1be4000858b0e2a 0xe2401240358062 0x163c2c387170632 0x17dc0a78269038a) (w 0x416d824b0aaa 0xd438980310df2 0x9616480b48003 0x156c05981930005)) (q (w 0x1c542c387130e2e 0x437d858f0b16 0x15dc03485608007 0x207432e8555079e) (w 0xc437c829915c2 0x9436980030586 0x163c00086fb0ab6 0x1c542c387170e26)))))) (q (q (q (q (q (w 0x3642b040358b16 0x155401a8081094e 0x1504387881d0cba 0xc437c829915c2) (w 0x9436980030586 0x1c5c00086fb0ab6 0x1c5438985870b1e 0x1f438140358b16)) (q (w 0x135406580c10716 0x20dc2a0870f006a 0x2b842f285e3098e 0x1b4c00182990586) (w 0x1bfc33c855b004a 0x1c5c38980310df2 0x163c00086fb0b0e 0x1c5401b858b0e2a))) (q (q (w 0x214c25140018b16 0x96170826a8007 0x14a2000c0010df9 0x33414b403190b6) (w 0x84c32e882b0802 0xde0d5847e806b 0x264a034c5430eed 0x199c32e883310ce)) (q (w 0x1f61d1832880f7 0x29a059c1890c71 0x26f406740a78102 0x135c41584ad0622) (w 0x5942dd40b589ba 0x100c1eb40cb87a6 0xfc2c38152819f 0x366232865b0b6e)))) (q (q (q (w 0x13742e480cb0b39 0x124423c834d15ea 0x16dc4338609007e 0x196c32e86650be6) (w 0xfb42328551095a 0xfb42c785610666 0x1194248821f034a 0x244419984ad0aa2)) (q (w 0x1824332844c807f 0xfb4256803f012e 0x16a4556403f8666 0x36c01f40cb872e) (w 0xfe1f685510162 0x154401f81ad0161 0x248c528403f87da 0x39e110857881b7))) (q (q (w 0x2ada075c2ed0521 0x64359410189c6 0x273457f41038e52 0x156419985f30b6e) (w 0x43e04a80908213 0x40e20a81830205 0x2088c58b0e39 0x643eb4117837a)) (q (w 0x6436441258d8a 0x24008830c824f 0xfa43cf412b8026 0x4be1d680fb1226) (w 0x47e07d83e9023d 0x1c8a098c01f0e31 0xe24081872b02a6 0x1cdc33e843f0872))))) (q (q (q (q (w 0x40427c4137894e 0x14aa09cc3190716 0x15e41c584fb0202 0x4dc04a850d0aee) (w 0x1cbc09c85510ae2 0x40600c86b30a82 0x1cac043c389010d 0x4041d1872302a6)) (q (w 0x15c433e80190d66 0x150439784a70aa2 0x150c39441018272 0x15442b041018202) (w 0x1cdc39a87330272 0x4de2c3858b0b1e 0x1cd42c781390e65 0x150439741398b16))) (q (q (w 0x162c39a8139094e 0x163c080813700ca 0x43e1d1810e8203 0x40209bc55115e1) (w 0x43a09cc72907f2 0x1c8c08083e107ea 0x1c7400c86b30272 0x15dc28685430e52)) (q (w 0x4e627780008203 0x1c04023881308c5 0xb34000413b87c2 0x138c27880f8827f) (w 0x5262c586b8828f 0x1b3a0a5c4f11541 0x26c35981490a8a 0x13e4271814a82af)))) (q (q (q (w 0x4520a5c081154a 0x4561a1814b067a 0x45608a81490d9d 0x13c1aa806b072d) (w 0x165404786150b62 0x16e4001850b015e 0x20ac43386090d8a 0x69c32e866502a6)) (q (w 0xfe417b88ed035e 0x19c435d85430d86 0x10c255857102ae 0x1ae42c78343022a) (w 0x1b0a001c1490d9e 0x1b3c00183110a86 0x150436440038292 0x5243678003009f))) (q (q (w 0xc2a286b28007 0x1afc001c1490d9e 0x15435f406b88b6 0x2be2b088ed07c2) (w 0xe242f4840900fd 0x1584253804e80ff 0x10a4297807f0bfa 0x13e2027c6d10746)) (q (w 0x13442fe407f91da 0x13c2528561022b 0x1b4403f86bf0746 0x454361404f8d86) (w 0x4561c3835680ff 0x148422d82810d7d 0x1b0c1d681150102 0x1b1455084f10a86)))))))) (q (q (q (q (q (q (w 0x10d41c4838b0732 0x1ad44198ae08293 0x2bc03586af0cce 0x151408082990166) (w 0x150c2b7843f0d86 0x148428685190a3e 0x52418c85770aa2 0x14242f7406b894a)) (q (w 0x89c1cc80af811a 0x141426989c30af2 0x1ae035814989c6 0xe642bd84fb087d) (w 0x52e035852f0a12 0x2b9c4198ae10d5d 0x9c402780010cce 0x1afc1fc80030d6a))) (q (q (w 0x1544253814b0746 0x1b0c2a282990d66 0x15c42a1856f014e 0xe2a086c900d6) (w 0x13e42981090c6d 0x146c23d807f13f9 0x154425385770356 0x11942a185450202)) (q (w 0x4550838b0632 0x135427884f309c6 0xe2a086c90006 0xc441e2882b12f5) (w 0x1b442c386b880d7 0x1194027407f8006 0x1fe03f86cc809f 0x152053c6210e51)))) (q (q (q (w 0x25426041018716 0x55e1df87708297 0x1cea0afc2db05c5 0x83c0004161800e) (w 0x5f60fd800082c7 0x46e3c080150235 0x248c0c2c81f0971 0x122c2b041898136)) (q (w 0x4bc13685370cb6 0x4be1d683e70aaa 0xb520ccc465038d 0xb14000419b840e) (w 0x69611e8000833b 0x20d9c23b0001 0xb1c00041b98376 0x6f627980008377))) (q (q (w 0x20e5c4f50001 0x81c0e141cd89ca 0x1c603880008387 0x20e8c2110001) (w 0x1cc00041d585a2 0x77e100800080e7 0x203cc20700f1 0x24dc00041e1910a)) (q (w 0x7ce11b800083cb 0x20fbc20b0001 0xa5400041f99496 0x8061038a6e83f7) (w 0x224a101c2071119 0x2b9c000420b840e 0x83e2998000841b 0x2108c4430001))))) (q (q (q (q (w 0x484000421594aa 0x85e2a680008243 0x2982061c0c30001 0xb740004219840e) (w 0x87e17d8000843b 0x2110c4670001 0x130c00042259306 0x8c63088000845b)) (q (w 0x203ac0750001 0x182c00042338c3e 0xa61038028846b 0x1d2000c37d0001) (w 0x49c3be4145828a 0xc440848ae8824f 0x19da103c3ad08ca 0x8de0088009096a))) (q (q (w 0x1ad2093c1270fb5 0x8ee39d87450032 0x8f604d82130d71 0x7211bc013046d) (w 0xd3200ec3ef075a 0xde430280970196 0xccc1038109009e 0x12a4188846507ca)) (q (w 0x25e27d852a809f 0x32e35f80190f59 0xd8c1ad8057144d 0x1b3c00c87e080af) (w 0x9607f8024840f 0x8a07fc1a508b5 0x47211fc83310ce 0x1bc205cc0f50172)))) (q (q (q (w 0x2b401940f58056 0x253c0b2846d08d6 0x2ae41a782810212 0x154436e86750dc2) (w 0x1974415865b0be6 0xeb41f386f50dca 0x6435786d7000e 0xf3402380f50db6)) (q (w 0x1b5c00c86af000e 0x1b6c2c786db0b0e 0x23142a286f28067 0x1bca019c0330daa) (w 0x1ba2056c8c50a82 0x10c1fc81530a4e 0x1abc2a886750dc2 0x1b942c386f50032))) (q (q (w 0x2b437684a70db6 0x1bc40de80fe81eb 0x2b4376859b01ea 0x1b9433388330486) (w 0xce46286f30066 0x1bcc01985450da9 0xce36d858f118a 0x28414c81bd0add)) (q (w 0x1bcc36d85450066 0xb641484033918a 0x2860e281dd10da 0x7b2019c0330de1) (w 0xa0c4f381fd0366 0x76437840ad83ae 0x1b5c16d8269038a 0x93c45e81a1015a)))))) (q (q (q (q (q (w 0x196c333814f1066 0x161c35786f50dca 0x26c12286db0032 0x15142a086d50dda) (w 0x1bb2056c6d90066 0x6f427c40f58a82 0x2f42c386f50de2 0x1b9433388330066)) (q (w 0x3d436d85450daa 0xbac1de86f081eb 0x1b5c01985870dea 0xce36d80ad01ea) (w 0x2b607280590265 0x140a019c033118d 0xb3c030804506de 0x39619e8306808b))) (q (q (w 0xcc37385430191 0x12fc12840338db6 0xea4040852c8193 0x3d625284a70236) (w 0x42625380810235 0x4cc096805b0b4d 0x12b4138405b812a 0x4ce1558068825b)) (q (w 0xca090c0ed0241 0x63c01940e381c6 0x63e06885ac82cb 0xc1a0d9c5870411) (w 0x4b4556873b0662 0x15bc2ca82990b62 0x11f426a80d308d2 0x16e456c803711fe)))) (q (q (q (w 0x199441588670c12 0x1a1c3b681ab0cba 0xc1a01bc311095a 0xdc2b040d388ca) (w 0x4641df8771095a 0x161c3c081b30136 0x24c1b040378066 0x12fc1e0833b008a)) (q (w 0xda022c40d00c2 0x55a01bc3b90b0a 0xcc01b83f507f2 0xde1dc85870f02) (w 0x6ac3b884ad0bfd 0xebc46187788127 0x129c2c28045082a 0x2074263865d0ac2))) (q (q (w 0x26c03085ad0bca 0x55e2c380d10126 0x99a0ecc81f0b59 0xd942538465061e) (w 0x12fc03080450486 0xf9c1d1877902c2 0x24c0ab83e107ea 0x1e0401b80d1056e)) (q (w 0xde0d583b90b0e 0x24e29c84710785 0xd1a0abc5070771 0xf9c22941fd8746) (w 0x2d605a80c08413 0x852060c3330515 0x26c4d842158372 0x44608887348493))))) (q (q (q (w 0x58a128c58b0ffd 0xee20b1c22d0372 0x162c36741b98b0e 0x130407383aa845b) (w 0x2ba12dc4f10a56 0x138c2698579044e 0x13c408a40af8732 0xe6422b80af151a)) (q (w 0x1dda057c5770716 0xc4401f4115829a 0x32e0658770829b 0x45212fc33f087d) (w 0x2c09342678a86 0x150c31087290e8a 0xcc158826705d6 0x6f411b80270166))) (q (q (w 0x52426a84eb09e2 0x2e12f80850632 0xa640dd80f504e1 0x15bc3a2812709f6) (w 0x1ca41758541087e 0x2c2a181150c42 0x10fa005c25f07c2 0x97c00580278326)) (w 0x17 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8560118009299960111148),(1,9408979020798948540440),(3,12282175574),(4,128657491853445),(5,42374274412028119646791794843827470401),(6,132506789388390),(8,128657491853459),(9,128657491853475),(10,16106659893),(12,5704785945),(14,250090185208498719257721511942),(15,824257698123489332),(17,59156893052108737706391653046831841286),(18,93696104843584061894443039),(19,999913476754382944),(20,40047618260121967662090205043992100909),(21,1085478024403689568),(24,8892402629995179540524),(25,1277980),(26,35667296630261778424963097),(27,9371635095718481797165),(28,12147499072),(31,31133566489232894897692717),(32,108205613116006305171832933),(33,13423403111),(34,1085485721186410598),(35,14362927207),(38,217903743264660562530653118484),(39,5172269495108187858434618917322756),(40,254427431736997729691716607450118816051065502713298948),(41,900820541056540744),(42,1085489570484133984),(43,4807505549160415973274240935313553),(45,65288783485263500138414176),(46,534852968530387177594783252633),(47,8560194570494498078865),(49,90674638939347722522959908),(50,139650056855604),(51,981886983952621701),(52,16979230784),(53,31133566511759140512669716),(54,30528955996465790372315142),(55,8892389116999154401382),(56,112709673787436),(57,86321126219820),(58,8043622675589278883884),(59,626468990855659706359033921556),(60,918820095353978925),(61,933439434455683986144513785876),(62,8892285521561193054304),(63,139098422247448),(64,140203907735654),(65,8377363152123470751386303740526617),(67,140202162200672),(68,130857454583910),(70,11678236816),(72,999917878492004448),(73,102762568938416952952135700),(74,95668317397088),(75,8892402629995650343073),(77,974901),(79,1004359347591594057),(80,767579650770359688524355526709),(83,14227767348),(84,160630393045894718059925197096458960125956),(86,7969822201690503454853),(87,9408979020804719902806),(88,4353895527688316682276),(89,95668317429856),(90,4650189992478368913418629255229568959832629254),(92,84628054391811776824156179),(93,1387141674135920659),(94,11363649248705267540013),(96,8376927351593282970459234548105238),(97,1085493418237755436),(100,1085498365570318481),(101,116561655562312),(103,999917329072046176),(105,1085476374129188963),(108,62642262883220053145554774862628200513),(109,11364221272378262659097),(113,117108257234972),(114,1085485171363733606),(115,140203705901231),(117,1148521271623278762),(121,70729687574825176061419653),(123,6287802012729674287392267459231748),(124,128657491853439),(126,1148550411030429768),(127,1085497266058035244),(128,9408924965513088016480),(129,8006792250477536354356),(131,972895730300821651),(132,140203772420197),(133,1148536116775272544),(135,72845971959038166925779040),(136,16912908340),(137,3726625148993857298457),(138,14228602964),(139,15369281580),(141,240),(143,84628017489329074265554952),(144,41875550172948706909003241365525536812),(146,963886878691082305),(147,125358553890916),(149,128657491853511),(150,30528623901022121380716589),(151,302088502635604172658975326233),(152,810732049928732724),(153,1139456889307177005),(155,1612349146651205702),(156,132507057823788),(157,8892294521610602078297),(159,139104395632684),(162,6936818031166705786924),(163,1139543212782469247),(164,1148557009375551584),(165,8892303533759135948896),(166,31133566489239492303003693),(167,3383607),(169,513166747051290671220402105835452795265030),(171,1085487915176083552),(172,93091014735465544235196441),(175,139642205069367),(176,84118411411510),(177,6936741470522259316780),(178,88520954478620),(179,13208332681419566948390),(181,7969822189595405746312),(184,117658147291287),(186,1085498365368909926),(190,102816082649132),(193,119311307448416),(194,1391677163023540249),(196,3837305605739063255065),(197,88521357598816),(199,11363649259700249534493),(200,88521223315552),(201,88520954880096),(204,4353927053986092474441),(205,1135011022429913133),(206,103916399468588),(207,130857454321766),(210,16174686252),(216,33550126707739511895506948),(217,2064511),(218,1135006622973837436),(220,2080833),(221,139100906020908),(222,139104396091436),(223,125357748199527),(225,8412526036265064235053),(227,4353927053985891147849),(229,132507057627180),(230,132507057872940),(232,8707655929794820931628),(234,139100905775148),(235,12282290278),(236,13909299924279444611092),(237,100617059360870),(238,100067035111527),(239,129205167022124),(240,1139543212446842924),(241,30528070440149266311970841),(242,6936682920978861400108),(243,2211032737889233837254991509766148),(244,1071984267951915110),(245,95668116070537),(249,132503030710316),(251,62871706555237193722404908),(252,1085497816954929196),(253,102815277228076),(254,9408924955614798200928),(255,1693418338057379913),(256,138542559174701),(257,1135006066506440749),(258,1044936280431190025),(259,1135023664531472449),(260,455617246613751501028613234708),(261,837768491099988013),(262,139104395436076),(263,6936818031167108448300),(264,132506520682540),(265,1693418337855938585),(266,6936818041061773451308),(267,4888568327327072827810047698370604),(268,61662153483267616527122477),(269,837725059920863261),(270,8080520683829603762220),(271,7859159740101682044972),(272,1085498367918522412),(273,76775681939150651088568423),(274,1058450378587349036),(276,1693418338057461785),(278,138548666179608),(280,1148550411969151020),(281,1085497266528657452),(282,8892402629995650072620),(283,1053962173263577153),(285,116560447602742),(286,13872636146103179804725),(287,71952923294185351015167006252420333574),(292,12215287927),(294,8322318388),(295,1387164214527172653),(296,138553766740033),(301,5172640919437616646907619677151328),(303,1148539964729983072),(306,31133566520765790011596820),(311,1085497817693896837),(312,31435797948633004120645677),(317,132506789159014),(319,93393873420218248523849798),(320,463922444504809545),(326,93096623014043260987670553),(329,8892375604547917471897),(331,841834894010688850359902347284),(339,138550947848245),(340,11363649248705133256724),(346,14362771575),(349,4612154439521435623449),(352,1053962173867958469),(367,16175145062),(370,1085498367449604297),(379,463926292661215268),(382,12913288357932669026327),(383,132507192090726),(387,132504440201318),(389,108312768168068),(390,109412279795844),(396,140203907596390),(397,8560320675682781962373),(398,35667148997762394196836372),(399,267425577109543161499457191961),(405,1026932878649892996),(411,132507191599206),(413,118210990497894),(414,14362935495),(416,9335137998015416631398),(421,119311307055200),(423,900820541056557159),(427,1085498367919390878),(430,16174669926),(438,120407396073604),(440,140202632478816),(449,140202632208528),(451,132505178579040),(452,140202699579488),(453,140202699612256),(454,122610244640864),(460,140202699120736),(461,8892267502762154139788),(462,122609976205408),(465,132505178546272),(468,132505178087520),(469,122607426191521),(471,8892303531561588949088),(476,2080894),(477,4612149944718035689517),(478,140203907334246),(480,1085496717242605670),(490,1071974922304405606),(497,12544222867120810532893),(505,100063544926272),(507,93393098625440303915671572),(513,119311441764448),(514,8892299034559366611040),(516,119311441666144),(517,119311441272928),(519,119311038685280),(520,122610110832736),(522,119310501748832),(523,977398781112287329),(527,122610110439520),(530,122610245099616),(532,9408924974858399981670),(535,1396146124611698710),(539,12913288357932669026334),(540,118761215754336),(541,122060287901792),(542,122060287508576),(543,122059750637664),(548,32644834507274264206811172),(549,8892159406475358306406),(551,103366958029716727928602697),(554,8892375593002575716454),(556,463922444504834121),(557,1085497266058690656),(558,122060287385696),(559,1085489570484166752),(560,77077913376033860948058208),(571,14362271847),(587,309515538445246090846027489305),(590,104465886789734),(593,140203907399782),(599,1085478024404041873),(600,1134996176338190401),(601,7416419867933875011680),(602,729663412841750553),(603,84628386437720248095547414),(604,1693418338057363481),(608,1085486271210717280),(611,3514709),(620,1053962173800874068),(624,104465886814352),(627,139104127500388),(628,8892235968219987607705),(636,140203907711078),(640,1648386740300103726),(641,70125667436400930001584260),(643,1148550410828300384),(644,16174686366),(651,8892235968219115143304),(664,31435797948646748888268820),(671,15938536383717355175986),(693,35667148984234000980934681),(713,16980475965),(714,14499438098204019703812),(716,169882466189400),(717,11363649245956354228269),(720,15089733908562725355524),(722,3837359664329902170141),(725,3547417),(729,13909984572028655796244),(730,3837319117088104030244),(731,3383655),(739,35667038317299051652522004),(741,3514649),(743,1085497266058690705),(747,1085484621674840160),(748,3481901),(751,2531609),(752,228706338275416),(755,113944653095951862753304596),(757,25691703047370651400871958),(758,28412966877252667945926681),(760,3383611),(761,3383639),(762,8892330561403274535008),(768,9335137999113988767828),(772,3514697),(774,31435797948630255207292957),(775,999917328736526432),(777,9408825884121054494872),(781,1697890048424574996),(785,11363577188362316185625),(788,14228119636),(789,72845971950037014045458528),(794,105015038714000),(797,2190757759251544686370865824809028),(798,4381456082568430915963916080717860),(801,55617339931267281554931848),(809,2474709017822220544144454808125460),(811,954852191243370580),(821,89070240825408),(823,93394020850040255082283034),(837,1134996176338190460),(842,9297978736455878959163),(859,3984965149813752881188),(896,117661167190105),(991,1135035763589218428),(1038,3416373),(1039,3088693),(1041,16913072200),(1045,3416405),(1047,11437841596249796960306),(1048,1387141674270367764),(1049,3547445),(1053,982944340424173133789904551940),(1054,122060489089183),(1061,35667149038294789903327252),(1065,13134568225872584286281),(1069,11878793260),(1071,12544177830023884120084),(1075,3416421),(1081,1387138925356941332),(1088,7969817698090406273160),(1096,94904624722236330264117290),(1111,128657491853376),(1112,1148550411701584047),(1120,3837319117087701352484),(1131,7969817686545936883848),(1142,206715098931273),(1159,217895582757038166813528195080),(1171,1387144423317872660),(1173,8892398125847877910704),(1178,14351864145614343290884),(1183,118761551593493),(1187,116561655046169),(1191,103367511405016791560798230),(1193,7674638256168789745804),(1205,14362787959),(1216,16913399873),(1220,9408924974858399776943),(1241,11363577188362718978073),(1244,139104127500352),(1256,1387155418501259283),(1258,3837319117087835594788),(1268,103367511432038939215175750),(1276,226506308231241),(1279,35667296643782474791059492),(1280,1085498366040285360),(1285,103370499912668569821438037),(1287,122060489056413),(1289,11363464594523139842073),(1294,8080520683829603762316),(1300,8892375593004522053808),(1302,11363577188362316259333),(1307,140203705983159),(1308,101167352037535),(1318,1085497817693896828),(1319,9297888682611179692156),(1327,1085498367650930864),(1331,11363577191111498047517),(1342,9335137999664684048585),(1343,1053962173263970376),(1350,1053962173935091798),(1351,1053967671761666148),(1354,1148520721598955670),(1358,16912228416),(1361,2064481),(1366,6653284013773808845578436851466244),(1384,1085486270942593169),(1388,13134545706773861965860),(1391,125357748953229),(1392,11363577188362450542621),(1394,8191327264457341788313),(1407,12618036868861838139465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479771 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2c00c802700fd 0x151438e400b84be 0x129c3aa8189004f 0xc18c85410efa) (w 0x12c07b40f58066 0x1024249877104c6 0x3ec057877909fe 0x16dc2d5811d0246)) (q (w 0x158432d8667029e 0x31c07a82eb0476 0x23c16c83e1076e 0x129c23285510eda) (w 0xc18c85410efa 0x64c05980690066 0x214005843f02f6 0x18aa005c57b04be))) (q (q (w 0x184c005840f0a86 0x10c1c38149046e 0x12e18c800b0746 0x11940e386130ef1) (w 0x1df4457877107e6 0x10c1c381490096 0x2c2a083190746 0x12c27f85768097)) (q (w 0x1a60a68a8e8097 0x108c5468199151d 0x13fc286808d02e6 0x3f423b857b0aee) (w 0x15041c1804b0816 0x2c1c383a90746 0x2b62005c1490632 0x1894433804f0042)))) (q (q (q (w 0xca010c26515fe 0x199c0ea883314ce 0x91446085610356 0x1d643b88723094e) (w 0x151421a83e10042 0x105408c856f0532 0x454005838908ee 0xa043d9404b8a86)) (q (w 0x150421a83ad0096 0x150c08a84150016 0x1c40f989528097 0x914460808d0356) (w 0x1d7c39584ab0a1a 0x1f9c3d78a8d015e 0xe241f081490096 0x104420f838b0732))) (q (q (w 0x15bc14c85450a82 0xbda025c4150016 0x1ebc39587d70356 0x34403b404f8fce) (w 0x8439184a70356 0x11dc08c843507c2 0x6ec02782c90066 0x151420a856f0096)) (q (w 0x2c1c485410a86 0xa0429e88c080e3 0x1ca43d684ab0356 0xa6421a83e100e2) (w 0x15bc02581bb009e 0x15042a18545082a 0x1eca038c00b0712 0x13c03887db08b2))))) (q (q (q (q (w 0xe2421a804b0376 0x15142b785430a82 0x12e27c84150016 0x15842d981ab0465) (w 0x1c743bb84a7019a 0x1584062861a809f 0x6ec25380330356 0x6408181150592)) (q (w 0x49c2148477009e 0xa6402580030832 0xf842a1856f0a8a 0x2c2a084110712) (w 0x180403484a28007 0xc3420a834b14fe 0x240088a8d046e 0x13c40de89b90026))) (q (q (w 0xe241c585410006 0x128a001c1490016 0x4c0048011061a 0x13c40a483190716) (w 0x12e2a889fe8017 0x2a3c027c38b06e1 0x13c427580030292 0x12e253804a80d3)) (q (w 0x1c600584d500d2 0xfb41fc80870fad 0x150c4a3807f01fa 0x2a341f68a7e80ef) (w 0x52403b83890716 0x150c26c407789e2 0xe241c58a8d07ce 0xc0a4807700aa)))) (q (q (q (w 0xc34015407789e2 0x4c0048011046e 0x3f2042c1490202 0xe2c2a180a710a6) (w 0x150c4298656810f 0x4c004801114fe 0x19744338085010e 0x52403881ab0ac2)) (q (w 0x6f427884d50006 0x154403b8069094e 0x13c457400b8016 0xc0a484f10016) (w 0x13e001804e8017 0x14aa034c00306e1 0x27a038c50d01ce 0x2c27c4077875a))) (q (q (w 0xe8c038805c810b 0x29fc010808480bb 0x2a342a08a8f00ba 0x1a421a83890732) (w 0x136418584b5061a 0x4c0048011046e 0x150c0018149115e 0x492008c04f0016)) (q (w 0x1c040a94013838e 0x1ddc38e8779047a 0x11dc2b880130d0e 0x129409380cb08ca) (w 0x234297804715a2 0xe2427f8081012a 0x1c40b783ab0a8a 0xe1c260806904b6)))))) (q (q (q (q (q (w 0x2c2a180110a82 0x15ac09940038006 0x154c1f884490d6e 0x3342d9400b8356) (w 0x9ec1a040118972 0x207c47640138746 0x47a010c0d11062 0x90c06682590bbe)) (q (w 0x161c3be404f8356 0x6ac008807e80bb 0x1a61dc854f006e 0x91403f865302c1) (w 0x843aa85650312 0xfe418882990376 0x834019856f01a2 0x9c00183b900d2))) (q (q (w 0x18a42c380718ee2 0x6fc271854300ba 0x172042c0030772 0x13c40df858700e2) (w 0xc1dc808501f2 0x1c42a1862880e3 0x1c72038c0030772 0xee402e858700d2)) (q (w 0x88a043c629010b 0xee407c84f1097e 0x27e03883a30006 0xee402e84a7010d) (w 0x2be07f80a78006 0x27c27180ff00e1 0x150c02e84a7010e 0xc1dc809f09c6)))) (q (q (q (w 0x21e0d681e680e3 0x1c62a0854500e1 0xfe441588670169 0x15140428220813f) (w 0x1dc402e84ad05fe 0x1c400986290b0e 0x4e00183b90a82 0xc3c23980630709)) (q (w 0x10241ce83d680c7 0x18c42f87790676 0x17942f184c70bb2 0x1fc3b880cd051a) (w 0xdc1178509095a 0x78429780690356 0xe1c02e807105be 0x4c2b7829901f2))) (q (q (w 0xc1dc85870e3a 0xc1dc86290a82 0xd2c0a540138a8a 0x51c2a1801280c7) (w 0x108a009c0030772 0x4c284816902de 0x1c7401b877680d3 0x692038c05d0b0e)) (q (w 0x161c38e8777006e 0xc1dc854100ba 0x1422042c54300fe 0x149405ac43f071a) (w 0x1dc41d180b48197 0x6e438e87770226 0x17404280690532 0xee400985410a86))))) (q (q (q (q (w 0x32c2b740858006 0x15140098069010a 0x2160b8842280d3 0x652032c0650e39) (w 0x1dc205ac43d08ba 0x18a42c380cb8226 0x10241dc805d00ca 0xac415b871c81cf)) (q (w 0x32c03240f581ce 0x19631482990b0e 0x102407a81bd0ade 0x150c02e80330a8a) (w 0x32e00183b90a82 0x32c21e81690169 0x46400984250846 0x15bc291819e816b))) (q (q (w 0xe8c021833703b6 0x10ec1eb80b302a2 0x4c2128423087a 0x1dc426a80348197) (w 0xa64105856f0e3a 0x1024073805d022a 0x8340a180cb0806 0xee42a78541016a)) (q (w 0x109421185450006 0x102c1ed40cb8026 0x1094065807f021a 0xc4418e40cb8026) (w 0xf9c2e340e7895a 0x1ddc3bc877101a2 0x150c02e85870e3a 0x3d61dc854f0a82)))) (q (q (q (w 0x150c057827b0a5d 0xe8c2a280690a82 0x150c03883b8815f 0x3d405781bd00e3) (w 0x151400185410066 0x83207ac07f0196 0x150403f80f500e2 0x1dc2038c5450006)) (q (w 0x153c2c3871d006a 0x12b4005403580ba 0xd439487d70f5a 0x129c22a403580ba) (w 0x2c38e40f5894a 0x2cc2c3877901ea 0x1a401a83a30872 0x17403880cb0a8a))) (q (q (w 0x3de00183b90a82 0x150405780a701c9 0x15a053c0cb0a8a 0x177425285f31416) (w 0x1c743bc818f0016 0x1742a7858707fa 0x65431484d5006a 0x10d41c680f70066)) (q (w 0xd41d1843b0872 0x4c2a080a709aa 0x32c2a280030772 0x19201ac0710232) (w 0xd40de856f015e 0xc1dc854100ba 0xd62a180710a8a 0x234123808f00a1))))))) (q (q (q (q (q (q (w 0x12742b9816d0a7e 0xc5c1af833113d2 0x2e442f8093061e 0x1242f985cb098e) (w 0x243c2ee85e51066 0x2cc01982b7031e 0x153c315817b010a 0xeb4343876d07c2)) (q (w 0x12941a180cd0356 0xd420c83a301ea 0x135400584a700d2 0x1fc0658779014e) (w 0x151438e8777006e 0x4c2a0854300ba 0x862028c0030772 0x1e4007856d01de))) (q (q (w 0xe6c02f802d0386 0xe34210841f011a 0x3d425381d700a2 0xe8c26a800b094a) (w 0xdc03f8419014e 0x17401a806906d2 0xc1dc80130a82 0x150c3bb85450e3a)) (q (w 0x39a005c0cb0ef2 0x2bc019877101a2 0xeb400581bd041a 0x153c38e87770ef2) (w 0xd41f080cb0a8a 0xee42a0854300ba 0xc1dc85870006 0x26cc0af866e8017)))) (q (q (q (w 0x4d43aa85650546 0x2d42118a0f041a 0x1cec1218777084a 0x4c00585870e3a) (w 0x3e2a280030772 0x6ac02782050bd5 0x1dc405784bf037a 0x3c3bc80fb003a)) (q (w 0x174034807f050e 0x1cec3bb871d0d0e 0xee42a085450b0e 0x1662007c00b0006) (w 0x1dc457084ad07f2 0x15bc05780330532 0x3c01b81bd041a 0x161c38e87770e76))) (q (q (w 0xee42a2854f00ba 0x150c00585410006 0x2e25681fe8007 0x188a007c38d1079) (w 0xbcc2be4013830a 0x8fc32e401d8732 0xc3db402d8cce 0x1ee201ac82307fe)) (q (w 0x293440440378006 0x8ac0f4404f89ce 0x5740194051866e 0x1761c483b880af) (w 0x1f8202fc0030235 0x1962c7858b0006 0x46a034c17d01d5 0x118418c406580ca))))) (q (q (q (q (w 0xca038c3bd0746 0x7740e84079833a 0x23e16d8268810b 0xec01e842f0d01) (w 0x274441d82548077 0xe1c514403d945a 0x85c11280f28127 0x3b406e868a814f)) (q (w 0x5a410a808c815f 0x1a2c039815b043e 0x7ec10380af028a 0x29c0fb8120816b) (w 0x28740ef828f0f7e 0x2bc0a2868b00e6 0x294051816303f6 0x56c0b480b5013a))) (q (q (w 0x5143458073043e 0xabc14c8207015e 0xab401982a703f6 0x293c0f2409d8556) (w 0x5f40b140a383f6 0x4f4345808d00e6 0x28c10781fb0282 0xa9c0fd809d149e)) (q (w 0xcc15782ab0532 0x83400a4073855a 0xaac156803300e6 0x374076836c80e7) (w 0x15204ec1fb043a 0x162c3f688090712 0x10041f880350147 0x129c0fe403587c2)))) (q (q (q (w 0x29610985610f72 0x2a5427f81090081 0x4743a880f1146e 0x20cc2d5883101b6) (w 0x29432d86670b6e 0x1cc04d8035034a 0xee42c5817f018a 0x163c00a80030b0e)) (q (w 0x42400e8508806b 0x1342b080a50ea2 0x1ee40c180a307e2 0xaa440e865d0426) (w 0x541dc8003006a 0x26c2c5858f0b0e 0x31400c806500e6 0xd6128801d82fe))) (q (q (w 0xd43fe858f0005 0xc3fe401d803a 0xd62c5858f0ffe 0x13600c854300c9) (w 0x2cc0f981f91311 0x1542eb83990716 0x2a202ac1830746 0x10c08587ed0106)) (q (w 0x1ee4109865b08ca 0x1e8c2ca85d50136 0x7e411840838d52 0x20cc05d80830a0e) (w 0x84c0d781a70cce 0x260402a87b903c6 0x194039809b048a 0x13400e80330032)))))) (q (q (q (q (q (w 0x2ca02ac58b0372 0x1d4345821f00d2 0x6740fd809d015e 0x6403280550ed2) (w 0x6e4026801d0066 0x13601a858f0b16 0x129c27f81c70045 0xee417583bd146e)) (q (w 0x6ac00c809b0b0e 0x1da405e87510d52 0x163c001858b049e 0xd42cd853b002a) (w 0x19744338073009a 0x12b420287b88047 0xf2c187847d0162 0x219c01187ed0806))) (q (q (w 0x6ac2c5809b0cba 0x163c001801900ca 0x14ec15480b7002a 0x1cc02680350b36) (w 0x129c03883b88047 0x15842c387b9094a 0x162c04d80230426 0xd400a858f0006)) (q (w 0x175c45880b28047 0x1ee425283b90746 0x197410985610b0e 0x162c04d8023103a) (w 0x74019801900ca 0xd400a858f0006 0x1ee405181b8803b 0x741f0840107e2)))) (q (q (q (w 0x162c00a858f0006 0x761c583b8802b 0x6403285470029 0x8e02f8782802b) (w 0x13a026c0650eed 0x9042e7404f88de 0x1960d280c280ab 0xa4a006c00d00dd)) (q (w 0xa1405640698976 0x1c612080c880df 0x16a03ac415021d 0x1574012405b8506) (w 0x20e125808e804b 0x71a047c401063d 0x1564060409d8ab2 0x2961fc82968147))) (q (q (w 0x282053c55901b1 0x26c00840a184c2 0x2a617583b88023 0xee2040c0810771) (w 0x14341dc40ad8a0a 0x2c622283b8815f 0xee2059c2f30771 0xbbc1dc40b585e2)) (q (w 0x2ee17683b88173 0xee2060c3990771 0x15e41dc40c38afa 0x32e2bd83b88193) (w 0xca06cc5770771 0x35401940dd81c2 0x386164803281ab 0xca072c18d0065))))) (q (q (q (q (w 0x61c01940df81be 0x3ae0c8803281cf 0xca076c1d50065 0x125c35c403382aa) (w 0xf840c1834b0ee2 0x2bc1ab40ef8572 0xe1c22f80630182 0xd0c047832b0d72)) (q (w 0x8e41d540f38efa 0xe8c22d85d70876 0x1de2079c0f30ee2 0x119427f80f5813a) (w 0x117c16f852b00ba 0x1dc41958093070e 0x1df43c080ff10b6 0x142449582c081ef))) (q (q (w 0x12fc21d816f003a 0x16a07cc3a30bae 0x4b435c873b016a 0xfb406482b9092e) (w 0x243bc84cd039a 0x16242c0801d00ba 0x146c21d40098f02 0x2419540fb81b2)) (q (w 0x152c38e80f90ee2 0xdfc1e485470efa 0x16243c083c701f6 0x25c21c40098b02) (w 0x324113808d0752 0x18d204bc0ad09a6 0x1174065843d015e 0x136c07940f981b2)))) (q (q (q (w 0xc8c07b82b90356 0x740608097115e 0x16041e3800901f2 0x152c38e87810b12) (w 0x232004c5470efa 0xe142958099015e 0x25c45783870982 0x12a04bc0c1003a)) (q (w 0x2bc04080630276 0x1cec05a80628133 0x1ec3b883bb047a 0x297c25284bf05be) (w 0xae40d580990192 0x1e042c485810396 0x151c3be854b0e3a 0x1cea031c4d50012))) (q (q (w 0x16041ae80b50776 0x1df42a5871d0f02 0x25435c407b8a8e 0xea43b88439011e) (w 0x3bc03d808d00e2 0x73406482b90356 0x1e042c48581099a 0x151c3be854b0e3a)) (q (w 0x3bc49f407b89aa 0x1ec45781cb00c6 0x151c3be854b0e3a 0x142402e801d0012) (w 0x16242c080c10f02 0x1ee232809c80c7 0x8d4047c4ff0102 0x25c3b880ef0822)))))))) (q (q (q (q (q (q (q (w 0x1e04284806308b6 0x151c3be854b0e3a 0x1743bc80c10012 0x322004c5890b02) (w 0x1ec3bc4063815e 0x100c27f80810ee2 0x7407c80d90306 0x1dc203dc5470efa)) (q (w 0x117c0c1840301ea 0x2b404088af08ca 0x151c3be80d909fe 0x16242c0800900f6) (w 0x142450040098f02 0x162406083a300f7 0x25e2c08781015a 0x1de02e80770ef1))) (q (q (w 0x1dc04cc2df0111 0x2b404b8771067a 0x16242c0805d0f02 0x26203bc009009a) (w 0x17419e87810102 0x1dc414085890b02 0x1743bc83ad086a 0x16242c08009009a)) (q (w 0x12fc04984ae812f 0x1e04057808d0a12 0x7403b88af0182 0x160402e8047012e) (w 0xe1c060807b0b12 0x160400e8077115e 0x24e04b85890f02 0x25c049808100f5)))) (q (q (q (w 0x30403b88af070e 0x1e042c48581003a 0x1024097877880ef 0x1d54048824b0ac6) (w 0x2cc05c816d0e76 0x3ac21f409185b2 0x25e1d1860e8127 0x1df425384650c75)) (q (w 0xeb4257830f0902 0x135404b8779008e 0x234049843100aa 0x1d435c83fd0122) (w 0x2402685890746 0x36404080af0196 0x1562c0878100ee 0x16241e684190875))) (q (q (w 0x46402a80770012 0x1524035877c8123 0x10c406382bb0e3a 0x12ac004804d07f2) (w 0x36404080550ee2 0x24c2c0878100ee 0x1de41ef8177011a 0x2bc06585890122)) (q (w 0x36404080550086 0x262c0878100ee 0x2435c8095087d 0x1dc06c80af0b12) (w 0x232004c5810f02 0xe1c1d488af001e 0x32c05780ad0012 0x16243c0807701b2))))) (q (q (q (q (w 0x35433540098b02 0x93c3aa400f81be 0xa6450980ed01c2 0x1ae07183ca80ab) (w 0xf6a03bc0a90191 0x5d2048c40300ba 0x4ac04440938102 0x2b611b88ae812f)) (q (w 0x31e16f81d703dd 0x33a04bc157012d 0x17406c40cb80ba 0xd601a877c819f) (w 0x178206ac0b50191 0x27e25683f9013e 0x15e0358adf00ad 0xcf206fc0810191))) (q (q (w 0x1da2044c089019e 0x4dc04040e18d2a 0x32c061833109fe 0x21c05240eb80ba) (w 0xc7432e83b11056 0x12b421385310ac2 0x1ffc1fc809f0622 0x1aa427485490f72)) (q (w 0x1f8406e80b70f46 0x21e06b81b501d2 0x10f41d6840b0fd9 0xfe418884ad063a) (w 0x62c03a87b9049a 0x21c28482390182 0x3a43f080b704a6 0x102c0608ae4810f)))) (q (q (q (w 0x163c043811a814b 0x1d42043c587050a 0x35e2a98555000e 0x21e06b80870f05) (w 0x9e206bc0b504ed 0x26c00940dd8152 0xd2c07180568027 0x3c40e280a280af)) (q (w 0x28e05480dd04ee 0x1d206ec10d0121 0x2ec03140758182 0xad406e824880c7) (w 0x1e4033803281d3 0x2b7c19580c1003a 0x175c260843d00ae 0xd2c03580e302ca))) (q (q (w 0x304031808c8067 0x18e21c843d0752 0x1b3a033c0b50185 0x22c03a406b80fe) (w 0x19e057806680eb 0x10ea03cc0b30119 0x8d400ec1f9003a 0x1ee41d1807500ff)) (q (w 0xc06787ed07da 0x22c2da821a8117 0x175c3dc40c180ee 0xc057808f012a) (w 0x30e26585008007 0x24a077c0810441 0x15540b040f383ae 0xcc08d40f58aa6)))))) (q (q (q (q (q (w 0x35e0e980d68067 0x5d207bc0090045 0x1d403d40fb83ae 0x3fe1d1808101fb) (w 0x29c110815703f1 0x29e2b083e7011e 0x116a080c7b9095a 0x69420a83a3003a)) (q (w 0xf9c08d8101003b 0x4064b5858b0fda 0x12b41f38553014d 0x162c08d801d0f72) (w 0x29e0268101000e 0x64080c58b00d5 0x13fc0204103809a 0x29e05381028213))) (q (q (w 0x292085c1930be9 0x2bc040808d0086 0x46c00e80cf0216 0x29c2c5840b00ba) (w 0x64080803501ee 0x3f200cc0f7009a 0x162c07b40a58746 0x1ee425380fe814f)) (q (w 0x80c09682710236 0x26207ec7510222 0xcf401f811b011e 0x2663f683430622) (w 0x46c1d180af00f5 0x184259816b012a 0x21c04c87b9082a 0x1fb41f380fd050a)))) (q (q (q (w 0x23c19e80fa80f7 0x112a043c34305ee 0x1840158075008e 0x6ac08d80870f72) (w 0x7e14187ed003e 0xcf401f83070235 0x260201fc3430622 0x220446b868b0a2e)) (q (w 0x1ee420a806100de 0x7c06b8095007e 0x29c3f6807b0506 0x46a00fc03501ee) (w 0x7c205805d01f2 0x3dc0818019009a 0x7e019801980be 0x2e404683a900fd))) (q (q (w 0x2242019c0c90176 0x72404e85010186 0x20c0e2809308ca 0x193c019876901c2) (w 0x20cc12b80bf0b42 0x69c0d7814f0be2 0x15844ea865b0cce 0x1fb419e83ed011e)) (q (w 0x90c039855504c2 0x12b435487a30236 0x10c04040338f72 0x7401980cb019e) (w 0x29c39a801f0236 0x641a580f7006a 0x18c0cd8056803f 0x641a581650bae))))) (q (q (q (q (w 0x24441780ea8067 0x2943dc403f8aaa 0x1fb41f6800300af 0x16dc2c580fd007e) (w 0x90c08d85dd029e 0xd400f8111017a 0x7e07b82610032 0x16a01fc54b0031)) (q (w 0xa0c1a580e301ae 0x27405f81b080b7 0x20cc063892702ce 0x6840d381af0b6e) (w 0x1584060865b0cce 0x1dc25680d30436 0xc3dc833d0116 0x16c08d81a5003a))) (q (q (w 0x1d44141800701ba 0xd2c01a80a70f46 0x4c4039801901d2 0x7607b803f003e) (w 0x207432e800b00ad 0xc03b821b049e 0xcc2c58751000e 0x7c098801d0236)) (q (w 0x3dc01a803f01d2 0xe07b822d0032 0x64053854b0e69 0x17c07b8003002a) (w 0x20413d8a7c8007 0x6605880ac8017 0xa00eca9d0005 0x7600e801f8b1e)))) (q (q (q (w 0xce07280e70119 0x6f401fc0ed0add 0x12fc05081f080af 0x53c3b8875500c2) (w 0xc4414c82a50342 0x212c2f385b30cb6 0xfd421680d10ac2 0x13202dc4a70136)) (q (w 0x15c02d80638a86 0x3bc09f871d10b6 0x7d202dc11b037a 0x18425f80310212) (w 0x186410485b70ee2 0x129c04d83e301a2 0x15c031828301de 0x216c02d873b02c2))) (q (q (w 0x46c09f871d037a 0x68405081ec8063 0x36c09188730092 0x15c02a8181018a) (w 0x216c1308243050e 0x20cc32d814f07fe 0x26c11486670b56 0x3bc253813f0e3a)) (q (w 0xc435c811b037a 0x1260018035003a 0x3c427f804104f9 0x36c25b80a900ee) (w 0x16ac024873b007e 0x196c33385b71066 0xc435c83ff0452 0x1c74077809b094e))))))) (q (q (q (q (q (q (w 0xd408d813f037a 0xc2c7801d0006 0x275426a85928063 0xfe0d584a70096) (w 0x1d54198827f049d 0x5e404680bb00a2 0x1c406c8779086a 0xfc04080df008a)) (q (w 0x1a1c0368771097e 0x1061fa81ab01ea 0x1160e78a390a2d 0x12606f80b30895) (w 0xc405980b50051 0xcc321802880a3 0x11c02880c9015e 0x184022800f0092))) (q (q (w 0x3e141801f0062 0xcf420b863d01e5 0xa0c1e6800f0ee2 0xc020873b02c2) (w 0x7c38e81ab003a 0x1e0402680350062 0x151400e8543003e 0xf0400c400f803a)) (q (w 0x204005877901b2 0xffc0ac803f07ee 0x1a1c0368771019a 0x42005c6b90356) (w 0x46253804b09aa 0x37c03880d500f1 0x2c39d80110102 0xffc343806d0ee2)))) (q (q (q (w 0x1e0403186b90356 0x7c00e8031006a 0x7c0138003001e 0xfd4031400b803a) (w 0x1c7400584a70c1a 0xd40018031003e 0x16940168560801f 0xc007816107d6)) (q (w 0x6ac07a83430d0e 0x2c018871d056e 0x3e00f8035094e 0x3640bc835d0119) (w 0x3c04080df00e2 0x7c0018a9d0236 0x7c0018a9d0a8a 0x1584009802c801f))) (q (q (w 0x154425381ab056e 0x1ae400183ff004e 0x2c3438343001e 0x2a7400f80350062) (w 0x132008c01f0006 0x150c12587790bda 0x8ac39d875507aa 0x10d404680b50176)) (q (w 0x1c406c82d902f2 0x2a7408d808101be 0xc00786b90022 0x10b404f400f803e) (w 0x2c0188003006a 0x3c3b8876d0d0e 0x1e0c031801f01ea 0x46001801f0b12))))) (q (q (q (q (w 0x1ae406281d90479 0x1c7401c80028027 0x3c3b880110026 0x7c01a80310016) (w 0x8a005c5850007 0x160400580030b0e 0xdc3db40038006 0x3e02f87348017)) (q (w 0xa008c5470005 0x152400140138a82 0x7625d80028033 0xa00fc1390005) (w 0xc840014023890e 0xa60e08002804f 0xa016c1b70005 0xb9400140318422))) (q (q (w 0xd603280028067 0xa01bc26f0005 0x3400140398636 0xfe0348002801b) (w 0xa020c1170005 0x7408d4003809e 0x1161878022803b 0x222024c0131545)) (q (w 0x3404b404b8102 0xb7c02583a30066 0x1240d9811b0102 0x253a006c04900be) (w 0x1e0a019c9e905fa 0x12e00980098012 0x12c0358015001d 0x64025858b0092)))) (q (q (q (w 0x97200ac119001f 0xd4455681a90036 0x440264015802a 0xbc04281f08037) (w 0x3c006804100b2 0xd603e8034805f 0x6940188aa3005e 0x4408d801f003a)) (q (w 0x4185401f8026 0x6940188283007e 0x46c00f800f003a 0x105401383ae8003) (w 0x11a00fc00f00b2 0x1054015843b00ba 0x9e007800d0746 0x1054030801f0a05))) (q (q (w 0x53c4fc401f801e 0x3400d803b0d1a 0x102c02e843c8057 0x8a017c00f02ca) (w 0xcc187841b006e 0xbc3f68333002a 0x274431889350b5e 0x17cc4198609007a)) (q (w 0x196c33386650346 0x90c00b802913aa 0x12ac1fc88ed0042 0x2c3d187510d16) (w 0x154400f802b0b16 0x742c382010236 0x11200bc00d0036 0x16bc20d80150006)))))) (q (q (q (q (w 0x113c3188935086e 0x27441d68333004a 0x20cc30487ed007a 0xbc0d4814f0be6) (w 0x275432d86670cca 0x12ac1fc88ed0042 0x1e8c3a8800b0486 0xb4013802b0b16)) (q (w 0x46c00e8017032e 0x6c00685870402 0x408880090b1e 0x90405984e08003) (w 0x160c33580390a12 0x46c00e8283007e 0x5e00787830002 0x8e428480950c85))) (q (q (w 0xfc33580590072 0x5c007801d0506 0x12c200bc0010236 0x254078812900b2) (w 0x10d42f98067129e 0x158414083330cb6 0xeb41f3834f00a6 0x1c141803f004e)) (q (w 0x3c2c785870aa2 0x400b800d0036 0x1da200bc0130236 0x28c419858b124e) (w 0x14c2b0865b0cce 0xa0c01383e7069e 0x3400d8551000e 0x4442c38007801e)))) (q (q (q (w 0x46c004858f0002 0x60098017016e 0x4600880350061 0x5e007840b020d) (w 0x400280110235 0x8a002c0090b1e 0xcc187841b0006 0x16542d7862f002a)) (q (w 0x17cc4198609126a 0x19940d081a30352 0xccc460865b0cce 0x90c25583f911da) (w 0x1e8c3a8800b0fda 0x10c2c5802b002e 0x46c2a8801d004e 0x3400d85870156))) (q (q (w 0x400282030222 0x4a2001c0090b1e 0x9e40b280b303d6 0xa0c05b80d101ae) (w 0x161c00d800f000e 0x163c00181050222 0x3c000811b0012 0x190026)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h28 h56 h58 h60 h64 h84 h96 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4157,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,(R u60 Z2243 60),Z3649⟩,⟨(R u71 Z319 71),Z1423,(R u122 Z2584 122),Z3905⟩,⟨Z514,(R Z1627 u28 28),(R Z2830 u56 56),Z4004⟩,⟨Z771,(R u101 Z1938 101),(R u64 (R u60 Z3265 60) 64),(R (R Z4075 u56 56) u96 96)⟩⟩,⟨⟨(R u1 Z43 1),(R u71 Z1163 71),(R u101 Z2317 101),Z3715⟩,⟨(R u71 Z367 71),Z1504,(R Z2645 u123 123),Z3928⟩,⟨(R Z571 u28 28),Z1754,Z2892,Z4021⟩,⟨Z864,Z2053,Z3327,(R Z4096 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u84 Z1227 84),Z2415,Z3786⟩,⟨Z447,Z1532,(R Z2694 u124 124),Z3949⟩,⟨Z631,Z1817,(R u122 (R u121 Z2977 121) 122),Z4039⟩,⟨(R u84 Z906 84),(R Z2140 u58 58),Z3390,Z4116⟩⟩,⟨⟨(R u84 Z187 84),Z1341,(R Z2486 u128 128),Z3861⟩,⟨Z478,Z1559,Z2780,Z3968⟩,⟨(R u7 Z713 7),Z1868,(R u60 (R (R Z3076 u28 28) u58 58) 60),Z4058⟩,⟨(R u84 Z1000 84),Z2223,Z3566,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4163 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1102,Z2254,Z3658⟩,⟨(R u71 Z328 71),Z1447,Z2594,(R Z3910 u96 96)⟩,⟨Z525,(R u37 (R u1 Z1678 1) 37),Z2837,Z4008⟩,⟨Z788,(R u37 (R u7 Z1971 7) 37),(R u64 (R u60 Z3276 60) 64),Z4080⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1171 71),Z2340,Z3722⟩,⟨Z386,Z1509,Z2650,Z3935⟩,⟨Z593,Z1760,(R Z2907 u128 128),Z4025⟩,⟨Z881,Z2057,Z3337,Z4103⟩⟩,⟨⟨Z141,(R u57 Z1245 57),Z2427,Z3813⟩,⟨Z454,Z1536,(R u37 Z2712 37),Z3954⟩,⟨(R Z651 u69 69),Z1828,(R u122 (R u121 Z2981 121) 122),Z4043⟩,⟨Z935,(R u122 Z2163 122),Z3433,Z4122⟩⟩,⟨⟨Z284,(R Z1363 u28 28),(R u57 Z2497 57),Z3866⟩,⟨Z482,Z1591,Z2788,Z3972⟩,⟨(R u71 Z733 71),(R u101 Z1891 101),(R u57 Z3124 57),Z4063⟩,⟨(R u84 Z1005 84),Z2227,Z3572,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1125,Z2262,Z3670⟩,⟨(R u7 Z335 7),(R (R Z1495 u89 89) u125 125),Z2615,Z3917⟩,⟨Z535,Z1726,Z2847,Z4012⟩,⟨Z799,(R u101 (R u71 Z1997 71) 101),Z3317,Z4086⟩⟩,⟨⟨(R u65 Z69 65),Z1184,Z2348,Z3753⟩,⟨(R u65 Z418 65),Z1514,(R u84 Z2677 84),Z3941⟩,⟨Z597,Z1765,(R u57 Z2920 57),Z4029⟩,⟨(R Z887 u20 20),(R u57 Z2074 57),Z3352,Z4107⟩⟩,⟨⟨(R Z164 u20 20),(R u57 Z1253 57),Z2439,Z3830⟩,⟨Z459,Z1546,(R u101 Z2742 101),Z3959⟩,⟨Z681,Z1842,(R u60 (R u57 Z3001 57) 60),Z4048⟩,⟨(R u84 Z947 84),Z2193,Z3458,Z4129⟩⟩,⟨⟨Z289,Z1373,Z2544,Z3895⟩,⟨Z493,Z1597,Z2793,(R Z3976 u56 56)⟩,⟨(R u71 Z742 71),(R u101 (R Z1904 u69 69) 101),Z3211,(R Z4067 u96 96)⟩,⟨(R u84 Z1019 84),(R u60 Z2233 60),Z3589,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1135 7),(R Z2273 u124 124),Z3707⟩,⟨(R u71 Z362 71),Z1500,(R (R Z2641 u113 113) u123 123),Z3923⟩,⟨Z546,Z1734,Z2886,Z4017⟩,⟨(R u1 Z814 1),Z2048,Z3321,Z4090⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u84 Z1215 84),Z2409,Z3776⟩,⟨Z441,Z1518,Z2685,(R Z3945 u96 96)⟩,⟨(R Z621 u5 5),Z1791,(R u57 Z2926 57),Z4034⟩,⟨(R u84 Z901 84),Z2126,Z3382,Z4112⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1312 u28 28) u58 58),(R (R Z2482 u110 110) u128 128),Z3854⟩,⟨Z470,Z1553,Z2770,Z3964⟩,⟨(R Z702 u110 110),Z1855,(R u57 Z3013 57),Z4053⟩,⟨Z958,(R Z2218 u105 105),Z3531,Z4133⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1390 u89 89) u123 123),(R Z2562 u58 58),Z3901⟩,⟨Z500,(R u64 Z1610 64),Z2799,Z4000⟩,⟨(R u71 Z751 71),(R u37 Z1913 37),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4071 u96 96)⟩,⟨Z1025,(R u60 Z2237 60),Z3616,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4158 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1072 u69 69),Z2250,Z3651⟩,⟨(R u71 Z320 71),(R u84 Z1428 84),Z2586,Z3906⟩,⟨Z515,(R u37 (R u1 Z1666 1) 37),Z2833,Z4005⟩,⟨Z775,(R u101 Z1941 101),(R u64 Z3267 64),(R Z4077 u96 96)⟩⟩,⟨⟨(R u1 Z44 1),(R u71 Z1165 71),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3716⟩,⟨(R u71 Z368 71),Z1505,(R (R Z2646 u113 113) u123 123),Z3930⟩,⟨(R Z572 u28 28),Z1756,Z2897,Z4022⟩,⟨Z869,Z2054,Z3328,Z4099⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1239 57),Z2418,Z3789⟩,⟨Z450,Z1533,Z2700,Z3951⟩,⟨Z635,Z1818,(R u122 (R u121 Z2978 121) 122),Z4040⟩,⟨Z915,(R Z2141 u58 58),Z3424,Z4118⟩⟩,⟨⟨Z247,Z1355,(R (R Z2487 u110 110) u128 128),Z3862⟩,⟨Z479,Z1566,Z2781,Z3969⟩,⟨(R u7 Z722 7),Z1869,(R u57 Z3112 57),Z4059⟩,⟨(R u84 Z1001 84),Z2224,Z3568,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4164 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1109,Z2256,Z3663⟩,⟨(R u71 Z330 71),Z1469,Z2597,Z3914⟩,⟨Z526,(R u101 (R u65 Z1692 65) 101),Z2839,Z4009⟩,⟨Z791,(R u37 (R u7 Z1973 7) 37),(R u64 (R u60 Z3277 60) 64),Z4081⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1172 71),Z2341,Z3724⟩,⟨Z387,Z1511,(R u60 Z2655 60),Z3936⟩,⟨Z594,Z1761,(R Z2909 u128 128),Z4026⟩,⟨Z882,Z2060,Z3339,Z4104⟩⟩,⟨⟨Z156,(R u57 Z1248 57),Z2430,Z3823⟩,⟨Z455,Z1543,(R u37 Z2716 37),Z3955⟩,⟨Z652,Z1834,(R u122 (R u121 Z2982 121) 122),Z4044⟩,⟨(R Z938 u20 20),(R (R Z2165 u105 105) u110 110),Z3437,(R Z4124 u56 56)⟩⟩,⟨⟨Z285,(R Z1364 u28 28),(R u57 Z2499 57),Z3868⟩,⟨Z483,Z1592,Z2790,Z3973⟩,⟨(R u71 Z736 71),(R u101 Z1892 101),Z3158,Z4064⟩,⟨(R u84 Z1012 84),(R u60 Z2229 60),Z3574,(R Z4143 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1127,Z2264,Z3689⟩,⟨(R u7 Z339 7),(R (R Z1496 u89 89) u125 125),Z2616,Z3919⟩,⟨Z538,Z1728,Z2850,(R Z4013 u56 56)⟩,⟨Z802,(R u101 (R u71 Z1999 71) 101),Z3318,Z4087⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1205 u20 20) u56 56),Z2353,Z3756⟩,⟨(R u65 Z424 65),Z1515,Z2679,Z3942⟩,⟨Z598,Z1773,(R u57 Z2921 57),(R Z4030 u56 56)⟩,⟨(R u84 Z891 84),(R u57 Z2076 57),Z3359,Z4108⟩⟩,⟨⟨Z178,Z1288,Z2466,Z3833⟩,⟨Z460,(R Z1547 u96 96),(R (R Z2748 u113 113) u125 125),Z3961⟩,⟨Z699,Z1843,(R u60 (R u57 Z3002 57) 60),Z4049⟩,⟨(R u84 Z948 84),Z2194,Z3488,Z4130⟩⟩,⟨⟨Z290,Z1384,Z2553,Z3896⟩,⟨Z496,Z1598,Z2794,Z3978⟩,⟨(R u71 Z745 71),(R u37 Z1908 37),(R u64 Z3214 64),(R Z4068 u96 96)⟩,⟨(R u84 Z1020 84),Z2234,Z3610,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1139 7),Z2276,Z3708⟩,⟨(R u71 Z364 71),Z1501,(R (R Z2642 u113 113) u123 123),Z3924⟩,⟨Z547,Z1749,Z2888,Z4018⟩,⟨(R u65 Z840 65),Z2049,Z3322,Z4092⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u84 Z1220 84),Z2411,Z3780⟩,⟨Z443,Z1519,(R u84 Z2686 84),Z3946⟩,⟨Z626,Z1799,(R u57 Z2927 57),(R Z4035 u96 96)⟩,⟨(R u84 Z902 84),Z2132,Z3384,Z4113⟩⟩,⟨⟨(R u84 Z184 84),(R Z1313 u58 58),(R Z2483 u110 110),Z3858⟩,⟨Z472,Z1554,Z2771,(R Z3965 u96 96)⟩,⟨(R Z703 u110 110),Z1865,(R u57 Z3014 57),Z4055⟩,⟨Z961,(R (R Z2219 u105 105) u123 123),Z3547,Z4134⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1391 u89 89) u123 123),(R Z2563 u58 58),Z3902⟩,⟨Z503,(R u64 Z1615 64),Z2800,Z4001⟩,⟨Z758,(R u101 Z1932 101),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4072 u96 96)⟩,⟨Z1051,Z2238,Z3619,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4160,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1075 u69 69),Z2251,Z3652⟩,⟨(R u71 Z321 71),(R u84 Z1434 84),(R u122 Z2587 122),Z3908⟩,⟨Z522,(R u37 (R u1 Z1672 1) 37),Z2834,Z4006⟩,⟨Z777,(R Z1957 u110 110),(R u64 (R u60 Z3270 60) 64),(R Z4078 u96 96)⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1167 71),Z2330,Z3718⟩,⟨(R u71 Z369 71),Z1506,Z2647,(R Z3931 u56 56)⟩,⟨Z573,Z1758,Z2901,Z4023⟩,⟨Z871,Z2055,Z3331,Z4100⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1242 57),Z2420,Z3792⟩,⟨Z452,Z1534,(R u37 Z2703 37),Z3952⟩,⟨(R Z647 u69 69),Z1820,(R u122 (R u121 Z2979 121) 122),Z4041⟩,⟨Z917,(R Z2143 u58 58),Z3427,Z4120⟩⟩,⟨⟨(R Z269 u5 5),Z1358,(R u57 Z2490 57),Z3863⟩,⟨Z480,Z1579,Z2783,Z3970⟩,⟨(R u7 Z723 7),Z1870,(R u57 Z3118 57),Z4060⟩,⟨(R u84 Z1003 84),Z2225,Z3569,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1121,Z2258,Z3665⟩,⟨(R u71 (R Z333 u69 69) 71),Z1470,Z2604,Z3915⟩,⟨Z529,(R u101 (R u65 Z1698 65) 101),Z2841,Z4010⟩,⟨Z795,(R u37 (R u7 Z1974 7) 37),(R u64 Z3280 64),Z4083⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1175 71),Z2342,Z3746⟩,⟨(R u1 Z389 1),Z1512,(R u60 Z2661 60),Z3938⟩,⟨Z595,Z1762,(R Z2910 u128 128),Z4027⟩,⟨Z883,(R u57 Z2067 57),Z3341,Z4105⟩⟩,⟨⟨Z159,(R u57 Z1250 57),Z2432,Z3824⟩,⟨Z456,Z1544,(R u101 Z2729 101),(R Z3956 u56 56)⟩,⟨Z675,Z1839,(R (R u122 Z2998 122) u124 124),Z4045⟩,⟨(R Z940 u20 20),Z2170,Z3439,(R Z4125 u56 56)⟩⟩,⟨⟨Z287,(R Z1365 u28 28),(R u57 Z2503 57),Z3875⟩,⟨Z484,Z1594,Z2791,Z3974⟩,⟨(R u71 Z739 71),(R u101 Z1898 101),(R u122 Z3202 122),(R Z4065 u96 96)⟩,⟨(R u84 Z1017 84),(R u60 Z2231 60),Z3578,Z4145⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1128,Z2267,Z3691⟩,⟨(R u7 Z340 7),(R (R Z1498 u89 89) u125 125),Z2618,Z3920⟩,⟨Z540,Z1729,Z2855,Z4015⟩,⟨(R Z805 u96 96),(R u101 (R u71 Z2000 71) 101),Z3319,Z4088⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1209 84),Z2382,Z3763⟩,⟨(R (R Z436 u89 89) u105 105),Z1516,(R u84 Z2680 84),Z3943⟩,⟨Z599,Z1787,(R u57 Z2922 57),Z4032⟩,⟨(R u84 Z892 84),(R u57 Z2080 57),Z3372,Z4109⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z1310 u28 28) u58 58),Z2468,Z3835⟩,⟨Z467,(R Z1548 u96 96),Z2753,Z3962⟩,⟨(R Z700 u110 110),Z1844,(R u60 (R u57 Z3003 57) 60),(R Z4050 u96 96)⟩,⟨(R u84 Z950 84),Z2195,Z3500,Z4131⟩⟩,⟨⟨Z293,(R Z1388 u89 89),Z2557,Z3897⟩,⟨Z497,(R Z1600 u96 96),Z2795,Z3979⟩,⟨(R u71 Z746 71),(R u37 Z1910 37),Z3257,(R Z4069 u96 96)⟩,⟨(R u84 Z1021 84),(R u60 Z2235 60),Z3613,(R Z4149 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1146 7),(R u37 Z2278 37),Z3712⟩,⟨(R u71 Z365 71),Z1502,(R Z2643 u113 113),Z3925⟩,⟨(R Z569 u28 28),Z1751,Z2889,(R Z4019 u96 96)⟩,⟨(R u65 Z849 65),Z2051,Z3323,Z4093⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u84 Z1221 84),Z2412,Z3782⟩,⟨Z444,Z1520,(R u84 Z2689 84),Z3947⟩,⟨Z628,Z1813,(R u57 Z2928 57),Z4037⟩,⟨(R u84 Z903 84),Z2135,Z3386,Z4114⟩⟩,⟨⟨Z185,(R (R Z1314 u28 28) u58 58),(R (R Z2484 u110 110) u128 128),Z3859⟩,⟨Z473,Z1555,Z2772,Z3966⟩,⟨(R Z704 u110 110),Z1866,(R u57 Z3015 57),Z4056⟩,⟨Z969,(R (R Z2220 u105 105) u123 123),Z3563,Z4135⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1393 u89 89) u123 123),(R Z2565 u58 58),Z3903⟩,⟨Z509,(R u64 Z1616 64),Z2802,(R Z4002 u96 96)⟩,⟨Z764,(R u101 Z1934 101),(R (R Z3262 u123 123) u128 128),(R Z4073 u96 96)⟩,⟨Z1053,(R u60 Z2239 60),Z3620,(R Z4154 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4161,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,Z2253,Z3656⟩,⟨(R u71 Z327 71),(R (R Z1443 u96 96) u124 124),(R Z2590 u113 113),(R Z3909 u96 96)⟩,⟨Z523,(R u37 (R u1 Z1677 1) 37),Z2836,Z4007⟩,⟨Z785,(R u37 (R u7 Z1962 7) 37),(R u64 (R u60 Z3271 60) 64),Z4079⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1169 71),Z2336,Z3721⟩,⟨(R u71 Z370 71),Z1507,(R u60 Z2649 60),(R Z3932 u56 56)⟩,⟨Z576,Z1759,(R Z2906 u128 128),Z4024⟩,⟨Z873,Z2056,Z3333,Z4102⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1244 57),Z2424,Z3810⟩,⟨Z453,Z1535,(R u37 Z2708 37),Z3953⟩,⟨(R Z649 u69 69),Z1822,(R u122 (R u121 Z2980 121) 122),Z4042⟩,⟨Z932,(R u122 Z2157 122),Z3432,Z4121⟩⟩,⟨⟨(R Z270 u5 5),(R Z1362 u28 28),(R u57 Z2493 57),Z3864⟩,⟨Z481,Z1590,Z2784,Z3971⟩,⟨(R u7 Z725 7),(R u37 (R Z1888 u5 5) 37),(R u57 Z3123 57),(R Z4061 u56 56)⟩,⟨(R u84 Z1004 84),(R u60 Z2226 60),Z3570,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1123,Z2260,Z3666⟩,⟨Z334,Z1487,Z2610,Z3916⟩,⟨Z531,Z1712,Z2843,Z4011⟩,⟨Z797,(R u101 (R u71 Z1988 71) 101),(R u64 (R u60 Z3283 60) 64),Z4085⟩⟩,⟨⟨(R u65 Z68 65),Z1182,Z2347,Z3752⟩,⟨(R u65 Z415 65),Z1513,Z2674,Z3939⟩,⟨Z596,Z1763,(R Z2911 u128 128),Z4028⟩,⟨Z884,(R u57 Z2070 57),Z3351,Z4106⟩⟩,⟨⟨(R Z162 u20 20),(R u57 Z1251 57),Z2435,Z3825⟩,⟨Z458,Z1545,(R u101 Z2736 101),Z3958⟩,⟨Z678,Z1840,(R u60 (R u57 Z3000 57) 60),(R Z4046 u56 56)⟩,⟨(R u84 Z945 84),Z2191,Z3446,Z4128⟩⟩,⟨⟨Z288,(R Z1366 u28 28),Z2541,Z3881⟩,⟨Z490,Z1595,Z2792,Z3975⟩,⟨(R u71 Z740 71),(R u101 Z1901 101),(R (R (R Z3208 u110 110) u125 125) u128 128),(R Z4066 u96 96)⟩,⟨(R u84 Z1018 84),Z2232,Z3579,Z4146⟩⟩⟩,⟨⟨⟨Z35,Z1129,(R Z2270 u124 124),Z3696⟩,⟨(R u7 Z341 7),(R (R Z1499 u89 89) u125 125),Z2620,Z3922⟩,⟨Z541,Z1732,Z2858,Z4016⟩,⟨Z811,(R Z2035 u56 56),Z3320,Z4089⟩⟩,⟨⟨Z87,Z1212,Z2406,Z3775⟩,⟨Z440,Z1517,(R u84 Z2683 84),Z3944⟩,⟨Z605,Z1788,(R u57 Z2924 57),Z4033⟩,⟨(R u84 Z894 84),Z2117,Z3375,(R Z4110 u56 56)⟩⟩,⟨⟨Z180,(R (R Z1311 u28 28) u58 58),Z2479,Z3841⟩,⟨Z469,(R Z1552 u96 96),Z2760,Z3963⟩,⟨(R Z701 u110 110),Z1852,(R u57 Z3011 57),Z4052⟩,⟨(R u84 Z952 84),(R (R Z2217 u105 105) u123 123),Z3505,Z4132⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1389 u89 89) u123 123),Z2560,Z3898⟩,⟨Z499,(R Z1604 u96 96),Z2796,Z3999⟩,⟨(R u71 Z748 71),(R u37 Z1911 37),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4070 u96 96)⟩,⟨(R u84 Z1022 84),Z2236,Z3614,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1148 7),(R u37 Z2285 37),Z3713⟩,⟨(R u71 Z366 71),Z1503,(R (R Z2644 u113 113) u123 123),Z3926⟩,⟨(R Z570 u28 28),Z1753,Z2891,Z4020⟩,⟨(R (R Z859 u89 89) u113 113),Z2052,Z3324,Z4094⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1224,Z2414,Z3784⟩,⟨Z446,Z1531,(R u84 Z2692 84),Z3948⟩,⟨Z629,Z1814,(R (R u57 Z2929 57) u58 58),Z4038⟩,⟨(R u84 Z904 84),(R Z2138 u58 58),Z3388,Z4115⟩⟩,⟨⟨(R u84 Z186 84),(R Z1335 u89 89),(R (R Z2485 u110 110) u128 128),Z3860⟩,⟨Z477,Z1558,(R Z2777 u56 56),Z3967⟩,⟨(R u7 Z710 7),Z1867,(R u64 (R u60 Z3069 60) 64),Z4057⟩,⟨(R u84 Z997 84),(R (R Z2222 u105 105) u123 123),Z3564,(R Z4136 u56 56)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u84 Z1422 84),(R Z2567 u58 58),Z3904⟩,⟨Z512,(R u64 Z1622 64),Z2806,Z4003⟩,⟨Z770,(R u101 Z1937 101),(R (R Z3263 u123 123) u125 125),(R Z4074 u96 96)⟩,⟨Z1054,(R u60 Z2242 60),Z3632,Z4156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
