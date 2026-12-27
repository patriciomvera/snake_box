import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2366294 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1531963) (lf 1153061709118554334) (lf 9518817198302440767492)) (node (lf 7748434236364146507923) (lf 114912455614661) (lf 3441021) (lf 7748434236364146507923)) (node (lf 14832378013) (lf 123709622509781) (lf 12215222316) (lf 14832378013)) (node (lf 828759099802157192) (lf 9003074083391570215076) (lf 15034024032) (lf 828759099802157192))) (node (node (lf 13221568645) (lf 864793395117523100) (lf 3178761) (lf 13221568645)) (node (lf 99516339658901) (lf 1794243) (lf 1695879) (lf 99516339658901)) (node (lf 88521357631641) (lf 1810525) (lf 13893009460) (lf 88521357631641)) (node (lf 12819226791) (lf 139104127639781) (lf 1884374) (lf 12819226791))) (node (node (lf 110512261111941) (lf 1581121) (lf 3424565) (lf 110512261111941)) (node (lf 118209782161559) (lf 1827023) (lf 15302066200) (lf 118209782161559)) (node (lf 15235063971) (lf 139103053717709) (lf 1753270) (lf 15235063971)) (node (lf 12550856883) (lf 2056419) (lf 12550856883) (lf 12550856883))) (node (node (lf 1302663) (lf 1459208065340948484) (lf 3391829) (lf 1302663)) (node (lf 7969822190145161576596) (lf 1531274456545656852) (lf 1491112) (lf 7969822190145161576596)) (node (lf 8412490009117514285188) (lf 9445746397716005191888) (lf 15302393920) (lf 8412490009117514285188)) (node (lf 105015642742935) (lf 17114816747) (lf 105015642742935) (lf 105015642742935)))) (node (node (node (lf 1335431) (lf 12550840493) (lf 1148555359906676926) (lf 1335431)) (node (lf 29139004497941) (lf 972891882211819716) (lf 10201653272) (lf 29139004497941)) (node (lf 10671579287) (lf 123709622509721) (lf 13423181868) (lf 10671579287)) (node (lf 1053944579064430763) (lf 130857387704486) (lf 2080968) (lf 1053944579064430763))) (node (node (lf 13221798021) (lf 35738356244511) (lf 3162383) (lf 13221798021)) (node (lf 99516339626117) (lf 5167947789) (lf 1867911) (lf 99516339626117)) (node (lf 88521223381137) (lf 53332555767837) (lf 15302295604) (lf 88521223381137)) (node (lf 4362477613) (lf 1135037413930401964) (lf 15436873824) (lf 4362477613))) (node (node (lf 110512261243017) (lf 175926223028256) (lf 3277119) (lf 110512261243017)) (node (lf 6715326495144419672198) (lf 123709085524113) (lf 94568469331996) (lf 6715326495144419672198)) (node (lf 95119098552483) (lf 1826911) (lf 16912924796) (lf 95119098552483)) (node (lf 12550824083) (lf 1859763) (lf 12550824083) (lf 12550824083))) (node (node (lf 11879456909) (lf 125908377215173) (lf 3490145) (lf 11879456909)) (node (lf 1269787) (lf 9003002018649834406084) (lf 1597608) (lf 1269787)) (node (lf 127005338443943) (lf 15504023779) (lf 1638595) (lf 127005338443943)) (node (lf 855785096552431766) (lf 208915598770268) (lf 855785096552431766) (lf 855785096552431766)))) (node (node (node (lf 873787397950718084) (lf 12953493661) (lf 141304157438144) (lf 873787397950718084)) (node (lf 46732801155093) (lf 972891882211803272) (lf 11543085063) (lf 46732801155093)) (node (lf 35736342749209) (lf 1008925627905638600) (lf 15302230060) (lf 35736342749209)) (node (lf 11068532859376786243596) (lf 16846266603) (lf 2080975) (lf 11068532859376786243596))) (node (node (lf 1237127) (lf 140200686117047) (lf 3162391) (lf 1237127)) (node (lf 6641530511650192507012) (lf 15906480325) (lf 2080903) (lf 6641530511650192507012)) (node (lf 7084274890716363292816) (lf 123709890978005) (lf 12483739706) (lf 7084274890716363292816)) (node (lf 97318390276241) (lf 1076488969238724782) (lf 16913301628) (lf 97318390276241))) (node (node (lf 918828892453707908) (lf 12953575585) (lf 3473729) (lf 918828892453707908)) (node (lf 18143619768329) (lf 14295916691) (lf 13892812828) (lf 18143619768329)) (node (lf 99517413531813) (lf 140202833862815) (lf 15302344762) (lf 99517413531813)) (node (lf 20669964308) (lf 16980549845) (lf 20669964308) (lf 20669964308))) (node (node (lf 11879587985) (lf 125908377182341) (lf 3457393) (lf 11879587985)) (node (lf 981886983952621714) (lf 9003002017000365523092) (lf 14228455508) (lf 981886983952621714)) (node (lf 6715398561535624495238) (lf 15504007331) (lf 1867971) (lf 6715398561535624495238)) (node (lf 101717107974297) (lf 141304224653533) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 2483134469) (lf 12148121757) (lf 3416479) (lf 2483134469)) (node (lf 117108257235091) (lf 12175328519692063703106) (lf 1491079) (lf 117108257235091)) (node (lf 53330676293661) (lf 16846135515) (lf 12215287860) (lf 53330676293661)) (node (lf 4228259887) (lf 15772442795) (lf 138552693194836) (lf 4228259887))) (node (node (lf 1188959098322862084) (lf 140200551833775) (lf 3391773) (lf 1188959098322862084)) (node (lf 100615582834835) (lf 778319) (lf 12215058456) (lf 100615582834835)) (node (lf 2885984291) (lf 123709890928845) (lf 1638582) (lf 2885984291)) (node (lf 12282405043) (lf 2056437) (lf 17047715964) (lf 12282405043))) (node (node (lf 647215) (lf 1630403) (lf 3178821) (lf 647215)) (node (lf 119307280507029) (lf 1744981) (lf 138548935098396) (lf 119307280507029)) (node (lf 125905424130181) (lf 1843297) (lf 13423345728) (lf 125905424130181)) (node (lf 12148056213) (lf 16443416757) (lf 12148056213) (lf 12148056213))) (node (node (lf 10134659219) (lf 127008023060679) (lf 3219847) (lf 10134659219)) (node (lf 10805813403) (lf 999917878962176150) (lf 1884328) (lf 10805813403)) (node (lf 828759099802173604) (lf 1099008066820260036) (lf 2080963) (lf 828759099802173604)) (node (lf 106115288703145) (lf 140204578824415) (lf 106115288703145) (lf 106115288703145))))) (node (node (node (node (lf 1106053) (lf 172627486793770) (lf 1153061709118554302) (lf 1106053)) (node (lf 1220629) (lf 110514274869385) (lf 3506557) (lf 1220629)) (node (lf 8117288054694580748428) (lf 119311441764553) (lf 105564659515436) (lf 8117288054694580748428)) (node (lf 32438613270563) (lf 1099008066820014244) (lf 1867976) (lf 32438613270563))) (node (node (lf 13221601413) (lf 1135012671697289372) (lf 3326217) (lf 13221601413)) (node (lf 99516071190661) (lf 1925339) (lf 14228185172) (lf 99516071190661)) (node (lf 123705863954589) (lf 68725718605909) (lf 116560312827956) (lf 123705863954589)) (node (lf 16040452263) (lf 139104127590605) (lf 16913186940) (lf 16040452263))) (node (node (lf 92919001391241) (lf 35738356162593) (lf 3473717) (lf 92919001391241)) (node (lf 100615985488019) (lf 1958095) (lf 15436283928) (lf 100615985488019)) (node (lf 15235113123) (lf 121510330736797) (lf 15033876576) (lf 15235113123)) (node (lf 12282388643) (lf 2056403) (lf 12282388643) (lf 12282388643))) (node (node (lf 927837191354318982) (lf 117111747322053) (lf 3424597) (lf 927837191354318982)) (node (lf 7969822186296669536392) (lf 119311307530437) (lf 12483625018) (lf 7969822186296669536392)) (node (lf 100616656707747) (lf 9445746397716005191840) (lf 15436611648) (lf 100616656707747)) (node (lf 855785096552530086) (lf 17114816731) (lf 855785096552530086) (lf 855785096552530086)))) (node (node (node (lf 1335443) (lf 12550840477) (lf 141304359002337) (lf 1335443)) (node (lf 46731190542357) (lf 936859236700815496) (lf 10470088732) (lf 46731190542357)) (node (lf 12819095703) (lf 119311441666201) (lf 11543371820) (lf 12819095703)) (node (lf 1417261) (lf 127008761233574) (lf 1884239) (lf 1417261))) (node (node (lf 73735) (lf 1432179320012783646) (lf 3211535) (lf 73735)) (node (lf 117108525670533) (lf 14027432133) (lf 1884167) (lf 117108525670533)) (node (lf 123705863938193) (lf 68725987057693) (lf 15436513332) (lf 123705863938193)) (node (lf 4362477585) (lf 1957999) (lf 138553498501216) (lf 4362477585))) (node (node (lf 6198790635083801870468) (lf 1441187619047604256) (lf 3350935) (lf 6198790635083801870468)) (node (lf 7895918115861830975622) (lf 941365585509941392) (lf 12215091228) (lf 7895918115861830975622)) (node (lf 99517145063587) (lf 123710025195735) (lf 2080950) (lf 99517145063587)) (node (lf 6863008549520194945170) (lf 1728691) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 10805715081) (lf 117111478853765) (lf 3514795) (lf 10805715081)) (node (lf 87421711769747) (lf 8117540287063797563540) (lf 1638568) (lf 87421711769747)) (node (lf 127005875314855) (lf 15772459235) (lf 14228676692) (lf 127005875314855)) (node (lf 855784546461073558) (lf 25502392428) (lf 855784546461073558) (lf 855784546461073558)))) (node (node (node (lf 1089541) (lf 16980123829) (lf 3187075) (lf 1089541)) (node (lf 46732801187861) (lf 647245) (lf 11543830572) (lf 46732801187861)) (node (lf 53330676293663) (lf 1008925627905540248) (lf 15436447788) (lf 53330676293663)) (node (lf 15906250925) (lf 16040943843) (lf 14363033684) (lf 15906250925))) (node (node (lf 1368199) (lf 140200686117039) (lf 3408153) (lf 1368199)) (node (lf 7822122132367603810436) (lf 13758931085) (lf 11275534360) (lf 7822122132367603810436)) (node (lf 8265006124671624773784) (lf 139103322218715) (lf 12886392896) (lf 8265006124671624773784)) (node (lf 106114751733905) (lf 1144045712696787118) (lf 2080996) (lf 106114751733905))) (node (node (lf 253969) (lf 9445602264933327044768) (lf 3506497) (lf 253969)) (node (lf 1261025489527685140) (lf 14698602707) (lf 14362574876) (lf 1261025489527685140)) (node (lf 125905692598437) (lf 140202699612375) (lf 15436562490) (lf 125905692598437)) (node (lf 169328347742228) (lf 16980549813) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 14027071633) (lf 7822338331541218279556) (lf 3482023) (lf 14027071633)) (node (lf 1286173) (lf 9003002018649834291348) (lf 1753256) (lf 1286173)) (node (lf 97318121824421) (lf 15772442787) (lf 1884227) (lf 97318121824421)) (node (lf 106115288719529) (lf 17249050845) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 4630814725) (lf 16980025517) (lf 3449251) (lf 4630814725)) (node (lf 99516339626131) (lf 1679555) (lf 12886007872) (lf 99516339626131)) (node (lf 35736342700049) (lf 16846151899) (lf 105565196386356) (lf 35736342700049)) (node (lf 12819243183) (lf 9224444023324234498218) (lf 17047388244) (lf 12819243183))) (node (node (lf 110510650499205) (lf 140200551833759) (lf 3457325) (lf 110510650499205)) (node (lf 118207768879251) (lf 909391) (lf 13087473688) (lf 118207768879251)) (node (lf 11208532131) (lf 139103322218709) (lf 1491023) (lf 11208532131)) (node (lf 12550840499) (lf 2007267) (lf 12550840499) (lf 12550840499))) (node (node (lf 9961593105864873607174) (lf 1728707) (lf 3342661) (lf 9961593105864873607174)) (node (lf 119307817394327) (lf 186923151433796) (lf 17046929436) (lf 119307817394327)) (node (lf 125906229502117) (lf 1585320401457348640) (lf 13893107776) (lf 125906229502117)) (node (lf 9002839869819446395028) (lf 17114833147) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 12013707411) (lf 7896134315035445444742) (lf 3375485) (lf 12013707411)) (node (lf 10537361549) (lf 972895731106496662) (lf 16912810108) (lf 10537361549)) (node (lf 792726454291169416) (lf 1099008066820260004) (lf 1638479) (lf 792726454291169416)) (node (lf 106115288703129) (lf 140204578824383) (lf 106115288703129) (lf 106115288703129))))) (node (node (node (node (lf 1335429) (lf 12819325099) (lf 1153061709118423230) (lf 1335429)) (node (lf 46730922074131) (lf 119311039013061) (lf 3539325) (lf 46730922074131)) (node (lf 4228112407) (lf 119311441764505) (lf 11543273516) (lf 4228112407)) (node (lf 58827831877675) (lf 131407143526599) (lf 1884360) (lf 58827831877675))) (node (node (lf 11074183301) (lf 1564735) (lf 3178765) (lf 11074183301)) (node (lf 117108257235077) (lf 1053962173398220994) (lf 1753223) (lf 117108257235077)) (node (lf 106113677910169) (lf 53332555767885) (lf 14362771508) (lf 106113677910169)) (node (lf 16040583343) (lf 139104127590573) (lf 2080982) (lf 16040583343))) (node (node (lf 110511187435657) (lf 1441187619047604256) (lf 3506485) (lf 110511187435657)) (node (lf 118209782145171) (lf 1712209) (lf 17046896664) (lf 118209782145171)) (node (lf 8338730055520019054755) (lf 139103053717661) (lf 1867958) (lf 8338730055520019054755)) (node (lf 12282388627) (lf 2056371) (lf 12282388627) (lf 12282388627))) (node (node (lf 1140957193) (lf 125907840344261) (lf 3490133) (lf 1140957193)) (node (lf 7969822190145161576584) (lf 121510330785989) (lf 12886278208) (lf 7969822190145161576584)) (node (lf 127004935774371) (lf 9445746397716005126304) (lf 138551351017536) (lf 127004935774371)) (node (lf 855785096552530070) (lf 17114816699) (lf 855785096552530070) (lf 855785096552530070)))) (node (node (node (lf 1597587) (lf 16980074677) (lf 141304359002305) (lf 1597587)) (node (lf 29138736029701) (lf 972888033719779464) (lf 1376263) (lf 29138736029701)) (node (lf 14966579351) (lf 123709622493385) (lf 116559775957036) (lf 14966579351)) (node (lf 11068532859376786292772) (lf 130857387475110) (lf 1884367) (lf 11068532859376786292772))) (node (node (lf 188423) (lf 106115691372719) (lf 3260687) (lf 188423)) (node (lf 117110136348821) (lf 14832771277) (lf 1884295) (lf 117110136348821)) (node (lf 106113677861009) (lf 68725718556749) (lf 138550545711156) (lf 106113677861009)) (node (lf 97318524526761) (lf 140203773485287) (lf 17047486560) (lf 97318524526761))) (node (node (lf 7379382255801213173892) (lf 175926222913568) (lf 3408193) (lf 7379382255801213173892)) (node (lf 1253401) (lf 14430150867) (lf 13087506460) (lf 1253401)) (node (lf 125905424130211) (lf 140202833862875) (lf 13423296570) (lf 125905424130211)) (node (lf 1482805) (lf 1126034062429536434) (lf 1482805) (lf 1482805))) (node (node (lf 11879456905) (lf 125907571875973) (lf 3285391) (lf 11879456905)) (node (lf 120407060603027) (lf 9003002018649834406036) (lf 1376335) (lf 120407060603027)) (node (lf 127005875298467) (lf 15369789603) (lf 1753283) (lf 127005875298467)) (node (lf 106115288719541) (lf 25502392412) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 2483101701) (lf 16980123821) (lf 3195139) (lf 2483101701)) (node (lf 46732801122309) (lf 745551) (lf 12080701492) (lf 46732801122309)) (node (lf 35736342732825) (lf 1794139) (lf 138550008840236) (lf 35736342732825)) (node (lf 15906218149) (lf 16846282987) (lf 15302557780) (lf 15906218149))) (node (node (lf 1630343) (lf 140200686117023) (lf 3424537) (lf 1630343)) (node (lf 1237015) (lf 15906611405) (lf 94568200896536) (lf 1237015)) (node (lf 8265006124671624741008) (lf 139103053766869) (lf 1491011) (lf 8265006124671624741008)) (node (lf 797232803100295312) (lf 663601) (lf 16913318012) (lf 797232803100295312))) (node (node (lf 647185) (lf 565315) (lf 3522881) (lf 647185)) (node (lf 1261025489527685128) (lf 14430134419) (lf 15302098972) (lf 1261025489527685128)) (node (lf 99517145063557) (lf 140202699579551) (lf 138550948364346) (lf 99517145063557)) (node (lf 169328347742228) (lf 16443547861) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 7674638256168252833928) (lf 8412634141899923931268) (lf 3449251) (lf 7674638256168252833928)) (node (lf 10477894764999764770828) (lf 119311441649815) (lf 15033761888) (lf 10477894764999764770828)) (node (lf 92919941079177) (lf 8634112179769926238370) (lf 1884355) (lf 92919941079177)) (node (lf 106115288719513) (lf 9445872513900345131228) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 10000343173) (lf 16980025501) (lf 3514795) (lf 10000343173)) (node (lf 117110136283283) (lf 1794253) (lf 1597575) (lf 117110136283283)) (node (lf 53330676293657) (lf 14967070875) (lf 13087703092) (lf 53330676293657)) (node (lf 12819226795) (lf 1941613) (lf 15034138720) (lf 12819226795))) (node (node (lf 92919001325701) (lf 7084410014100092207262) (lf 3522861) (lf 92919001325701)) (node (lf 100615985504407) (lf 1712335) (lf 13423018008) (lf 100615985504407)) (node (lf 11476967587) (lf 123709890928797) (lf 1695926) (lf 11476967587)) (node (lf 12148170915) (lf 2007251) (lf 12148170915) (lf 12148170915))) (node (node (lf 1302673) (lf 1859779) (lf 3162443) (lf 1302673)) (node (lf 6789122479188201341064) (lf 186923151433748) (lf 11544100908) (lf 6789122479188201341064)) (node (lf 125906229436549) (lf 1585320401457250336) (lf 116561118134336) (lf 125906229436549)) (node (lf 105015777091735) (lf 16980599019) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 14161191059) (lf 8486430125394151096454) (lf 3391869) (lf 14161191059)) (node (lf 14832345243) (lf 999917878962077846) (lf 2080936) (lf 14832345243)) (node (lf 828755251310133384) (lf 1062975421309026468) (lf 14228717652) (lf 828755251310133384)) (node (lf 101716973658265) (lf 140204578693311) (lf 101716973658265) (lf 101716973658265))))) (node (node (node (node (lf 1597573) (lf 9224227823600260169882) (lf 1153061708313116862) (lf 1597573)) (node (lf 46732801122323) (lf 119310502109321) (lf 3383707) (lf 46732801122323)) (node (lf 12819112095) (lf 123709622509769) (lf 13087637548) (lf 12819112095)) (node (lf 837765199746654370) (lf 130857387704518) (lf 16913072252) (lf 837765199746654370))) (node (node (lf 13221666949) (lf 35738356244527) (lf 3195149) (lf 13221666949)) (node (lf 117110136316053) (lf 6241755205) (lf 15033491552) (lf 117110136316053)) (node (lf 123705863954585) (lf 68725987057749) (lf 123157382692916) (lf 123705863954585)) (node (lf 1450033) (lf 130307497500845) (lf 15302656096) (lf 1450033))) (node (node (lf 110512261177481) (lf 175926223028272) (lf 3359035) (lf 110512261177481)) (node (lf 118209782210711) (lf 114912724066449) (lf 11275567132) (lf 118209782210711)) (node (lf 1351717) (lf 9298154428528259072156) (lf 1884342) (lf 1351717)) (node (lf 12550824099) (lf 1859795) (lf 12550824099) (lf 12550824099))) (node (node (lf 3288473609) (lf 112713432342661) (lf 3408225) (lf 3288473609)) (node (lf 7969822190145161560200) (lf 121510599237829) (lf 1376323) (lf 7969822190145161560200)) (node (lf 100617059377319) (lf 9445746397715736690848) (lf 17047224384) (lf 100617059377319)) (node (lf 828762948696850582) (lf 2072701) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 1597603) (lf 12953493677) (lf 141304358772929) (lf 1597603)) (node (lf 46730922074117) (lf 972891882211819656) (lf 1376391) (lf 46730922074117)) (node (lf 1318945) (lf 119311307448473) (lf 14362705964) (lf 1318945)) (node (lf 11068532859376786292748) (lf 16040960235) (lf 16913129596) (lf 11068532859376786292748))) (node (node (lf 1122439) (lf 106115691372703) (lf 3326223) (lf 1122439)) (node (lf 117110136283269) (lf 14832738501) (lf 16912539772) (lf 117110136283269)) (node (lf 123705863905425) (lf 68725718556701) (lf 17047126068) (lf 123705863905425)) (node (lf 106114751783081) (lf 140203773452463) (lf 1884388) (lf 106114751783081))) (node (node (lf 9887797112474236461060) (lf 12953575601) (lf 3440961) (lf 9887797112474236461060)) (node (lf 13745439023113) (lf 14698586323) (lf 13423050780) (lf 13745439023113)) (node (lf 125906229436579) (lf 140202833862871) (lf 14362820666) (lf 125906229436579)) (node (lf 20669964324) (lf 16980549861) (lf 20669964324) (lf 20669964324))) (node (node (lf 14026940553) (lf 125908377247941) (lf 3408241) (lf 14026940553)) (node (lf 981886983952629915) (lf 9002984002601856041108) (lf 1695912) (lf 981886983952629915)) (node (lf 127005875364007) (lf 15772475619) (lf 15033983072) (lf 127005875364007)) (node (lf 101717107974313) (lf 208915598770268) (lf 101717107974313) (lf 101717107974313)))) (node (node (node (lf 4630585349) (lf 16980123805) (lf 3350935) (lf 4630585349)) (node (lf 99516071190675) (lf 876623) (lf 1490951) (lf 99516071190675)) (node (lf 53328528777241) (lf 14967087323) (lf 17047060524) (lf 53328528777241)) (node (lf 3288719403) (lf 16040943787) (lf 15436775508) (lf 3288719403))) (node (node (lf 1122313) (lf 140200551866551) (lf 3490073) (lf 1122313)) (node (lf 1252017190627065862) (lf 663631) (lf 98966247473176) (lf 1252017190627065862)) (node (lf 8265006124671490523280) (lf 121510733455517) (lf 1597622) (lf 8265006124671490523280)) (node (lf 864788446912544912) (lf 1657385143260282928) (lf 2080998) (lf 864788446912544912))) (node (node (lf 647199) (lf 1614019) (lf 3547567) (lf 647199)) (node (lf 1261025489527668744) (lf 14698569875) (lf 15436316700) (lf 1261025489527668744)) (node (lf 125906229469349) (lf 8265145767599913156766) (lf 13087801408) (lf 125906229469349)) (node (lf 12416622757) (lf 16443547829) (lf 12416622757) (lf 12416622757))) (node (node (lf 1812127763) (lf 8412670172895966150788) (lf 3187075) (lf 1812127763)) (node (lf 10478164982626875818004) (lf 999917878962176198) (lf 1867944) (lf 10478164982626875818004)) (node (lf 6789194545579406164104) (lf 125909316706469) (lf 16913031292) (lf 6789194545579406164104)) (node (lf 101717107875993) (lf 141304358985951) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 11074084997) (lf 16979959965) (lf 3547567) (lf 11074084997)) (node (lf 86321931657349) (lf 1925325) (lf 1638535) (lf 86321931657349)) (node (lf 53330676293649) (lf 9224371956933029675162) (lf 13423247412) (lf 53330676293649)) (node (lf 16040452267) (lf 8389500973) (lf 1867990) (lf 16040452267))) (node (node (lf 110511187370117) (lf 9371810785588751483038) (lf 3391797) (lf 110511187370117)) (node (lf 118208171548823) (lf 1695943) (lf 14362542104) (lf 118208171548823)) (node (lf 12013838499) (lf 139103322218701) (lf 14228570196) (lf 12013838499)) (node (lf 12148170899) (lf 2007219) (lf 12148170899) (lf 12148170899))) (node (node (lf 1433745) (lf 1613893) (lf 3195211) (lf 1433745)) (node (lf 7969714099905612644488) (lf 186922681532436) (lf 12080971828) (lf 7969714099905612644488)) (node (lf 6641602578041397330052) (lf 1585320401323032608) (lf 14362869824) (lf 6641602578041397330052)) (node (lf 105015642841255) (lf 16980599003) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 10403111059) (lf 8486466157489704943750) (lf 3416479) (lf 10403111059)) (node (lf 10805813397) (lf 999917328870719638) (lf 98967589650476) (lf 10805813397)) (node (lf 828759099802173576) (lf 1099004218327990436) (lf 1753288) (lf 828759099802173576)) (node (lf 106115288604825) (lf 140203773386943) (lf 106115288604825) (lf 106115288604825))))))
set_option maxRecDepth 524288 in
private def p2366294 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdb41c04571837207b411881e28947163c0078007001a128a06ac115049a15c4226402d82320922015c02d005603521aec25b04ba0f3215cc2b705720d72153c2dd054e0b7a2adc4ef000e003c0068472884b085c2634299860e0bda0c8c191031a013c0c282990849126e2ad849a8c1b179c123448b800e122a302c60d03a116f62f382488ad70e8c1d085218a4215aa2bcc1e303ce042c2bbc079019515d629e800f000e003425045718b8a15be045832905b915b60ae85c686eb0e1c1c581a306e905060a083cc8ad7003c00680070929126e007800d000e126a2b4c09103a1155e1e382f68917003c006848a84e70dfc1bd82b104e514de1d6838687370eb41b7839a8a3b0f541b583cc840f070411b82068a0f0f542de44e9856a0ac417844cd8b6e05b423c44bb87aa0e02257c3b907860bba253c3bf07960bc2252c25705e100462538010894712bc2b44489891212ea250c4990a6d126e24d8556892b125428e449f894615aa24ec4a50a0d124e25684e88917122c26644878952121a23cc4b108f111ce247847288af124c22b444b893e112a152c4a10549096601a825884ff0afc13f427b857e09ea13ec2bf04f90a9624e82a4801f003c1524007800e0a92006c00d054900462b780108ad315dc00844bb8976004229bc5370021155e2ab80108a3b147400845078ada0042274c575002113362668010890f15c400844798af20042239c4e90021115e2838010889715a400842a18542004212cc2590021096e12d801085370a6c008425784ae004212ec25d0021108e2258422800311e4000442788f2109a21ec457087911c6239847088ef07dc30a442d800e18e2210c02b08410986024847684ab09541304039805600e205bc02d016d0ece1ea860485970f44316427384ae09ca025c02f00950136017804c857b0af416540cb8062032a064c03101910ec616183b082e300cc0b8427584ae09d21bac2c307650d5e12e837485830b041ab427f84b209fa13dc25904f509f612c827c882b09e4326405b885a016a000c4150001111e2438446833701c40cd46718c6a1562063c0c703c90c5e18c8317080919be018803303d519b61e281e28cd717bc1f6466981221102333c3ad080511b613c82fc885b11b4216427784ae09da1bec15306d20df230ac1e503c602f430a466581720372156c2af055a0a22116c22f045a018a2f5c1b30bd50e56203840505860f141ca81e302d60ec2331c2390476018a1a3c2c906cd0a7e14f83468cc3130c32e84bc87070e0c1dd837c8cbf01240be4137826e073a317c0410c5d19760b586348883074409bc441026e0fb232dc0b506920be232cc04702fd11761dd845c8caf05ac024817e8cab0dc41e645f183e617c22e7c1d10b9e0b72329c2f105d60b34189465186560fb2327c091087f035c21f81d08c970b3418182ec8bdb0cf418682ea8343079c0f281a10bd91886325862107d90bce11281ea85d70bac1de82f28c9b0124146464b864e0b722f7c62105b911d60b185dc886f17bc21b443588ea10d2215c42b00b519260b581e28c8f03140f3464581820bea321c11d01a503c603f80f08c8306a4126463f8182079231ec09105bd1646132837887bb0f6c2bc859107ba18f41d185b28c7b0f6c2d983db0af216441ee863d04ca162231ec3c107720de231dc16303c503c608480f088d711ac21b45c784da0dfa122c1e703c602d411280d3048a171c21a46398c5605640be837b06fe0ac401082728853049c21446378182079a31ac3690bd118ce1f585cb048d18b619a862c8c6304b40d981ff04a518be0ac817c8c5b0b3c178462b87aa0564314c27106fd0d2e1a5862785a60bda312c0bd00c5135616782e889a70dac1bc44cf89aa131c26b84cf06d2134c265827908bb05ac1c54413814a0bba14cc41308ba0a62311c0c10bf504de23a8480826704cc02e81368c431204231c47508c5187e134837888c3055c0ed4419849a113420c846105bd1876205861b869e101230cc23703c90f761ee83df0549185e0b181e68c2b059c03146138b9e0b7a308c1530301183e0a6817c8c1b179c126460b86d20de2304c15b0c0f0e941bd447f89f209e4279443988fe10e20eac24d0bce0752302c26906d20dfa301c23b03c9180615882af07e917fe0b5817c8bfb0f6c1fa420787ca081a2fdc27905f517e61ea826906fd17de0b181c303cd17d611884028be7004412b8259051917c60b3822d03d117be23584828337066c2f6c10700c510ee239843a8bd706bc03145e984f20e2a0bdc15302f5179e2df844c8bcb0c3c04c80e28b9b173421c45e382a214422b5c56b00211786168808088ef07f40ab817c886311dc21845df86e60f3222fc05b053210ac23c845e8bbb078c0f3810b0195176e19d82ec8bb3172c126445386b6114c234c46b08d111f61ad847d08fe119a2ebc2cd05f51756194811906b5174e1b483888ba30b3417b443f887e11fc21945cf883a1112217c32f07d910a609780628843016c01c842908ee108220bc05b082e10ba232c41b0901107620e84648b9b11fc22645cb889a172623f847c8b8f11d422744558002016c20a84790855107e20f84548b8b11fc23045c380ba017c11e45c186760fd21a3c2a3068d106e20d84408b7f11fc21f41238256048c03145bd84d20ba22ddc1a9048d) (ReplayFast.packedGroup 6 0x13cc23f82988037190c2788091019213f427984e109ca033427d83db0816186c11282370b9e006c190858c81ff070430c407988160f441a782cd06020cec16182f90a0e0d8c03c80ff016108860b685dc819313d4272864309e2047400a8091091a13b42b485cf08a216fc2228325049a11ac20e80670b3218f411080c9049a066408284168c87190c27d84f709f205c4275466387ca198a349c2cd07aa09a41818279051a0a24055829e8cc707041e6444189de0bbc1908083088105c61b483b3019e051c1ce81708c8713ac27e80cd039a11fc27c84f3059a0c0c17b83530c8613da285c11d06060b341e8826909de0bbc19080830a1611140e8464384f20c0c16683d104d213bc1778341068a14dc22a4625806200d417d457b806200cc0f4411f8afa15ec08f45eb86d2054c1bf45058352023a08fc5690836113c222846b012204742288643002a092408f824d084304140cc8420825700d41a7861b080204ac16341ab867a0b3427740478356011a23bc1ab0bd506ce0d581b283ff06ac0ff445583561892214c1ab0a09001e0d58006801b06ac006400f8356003a116c1ab0459066e0d5819a858f06ac3314291835611da0d0c1ab0341099e0d5842880c706ac03141238356048a020c04104ce115201dc03b04ce0b1c14846918c9a05e22ccc0910c850bae00e82ea88bb09e422e450785d2009c176404d86d21934216804c89df0c0c283431584da0c52251c59f074a143a245c59909b20d0c19b84a2857f0d1419a8341091506ae15f84ee823f047c0d5824c8d1f0e7c1f5468d829e0574345c2d104b5163608780128a7b02e40f342bf8a7a0afc2c6453d8b1a05ac29e468986e205b41c540ab84d602ac177442589ea13ec19484248cd30cd41a085748c5f09c42534195837a065211fc10b03c605140ce823e8bb707d40f2443b878e10ea1c6c04301b904ae02f812a84bb0eec12e42c3859a176a15fc2bf05860e32095c0350255011e0f9804684bb0f1c12e435b87b20d6a0d0c67d034110b6317842c8c470c2c3114475801211d2269c3d509a5176e1e885da8b230da42c844cd899a152a1cdc3e1073514de1b7853684ff00d413f427d806a09f22f4c0a306cf05540ed429f80de012a0d9c3310672003a0d7c3270cd104ae1d8827d05920d9c1b0812b053d065e0b58470818f06cc0cb404782d609e4023838b036606bc063404782d617a41e4816b008d134e13484d2818f0f2406345dd8cfa177213dc03504f5031e11680c700c50136327804d02f9097617482ed004e01e412e468783260e3c1d44475801611d2085c1e70216078a342c1c501951a0e16886810796076a340c14b02aa096a33fc2ef05da0abc13a467d806200cc0f341b782f2193c0db416782ce08e40f1467b82f2007c0bf4475838611d231dc1c30c75090e0b581e6821301fc08440478486078c0bf8047045906060ac81808407046419482028cf3157c0d4850e8aa3158c0d4851288ab09e4146435b85da0ba404e8256848700bc019817e840715441ad4197808e060209cc11f0486080c09c819708a9042608480ca8bb70c042ed4677869a0f8c202467581c200740724673864e0fb232dc1c304b1193e0bc806d02f9191e0e286468c9b0da40ac814d04b20e2a268c2370445122e268848a8c7309e41c6462d87c618b2312c00d000e02c20ffc1ff036606bc1168063017a07a2310c0c1060a175a30fc32b011211022ffc3af0466100a2e0c1f70bfd16fe22685bf03a116f61e885c085e7092405a82f286f3079c1e582f8862b0da41e7837881a30c540b584e2819f0f5430f40c9819e03442de81d0811f04741264085869e0bdc17e83c305aa032408584048003021404780008a9b0da40c88379028e097c2a64615864e188223ec47d07d9184e00e802502f915462a884668c1302442e745ef838605b40f5424b85f60bdc08680790191074e12581d3076d179e16682e88bb30dbc1e64021814a0bbc01080e28aa3171416e447186d20e2a228c11d0c9d074e2388450811b022c19785ef085d006e12485e70ad10056046801501ae10cc2df85c503a6006c31e4015802a005c2a6c61303a5142e235846901a6196c1ad450583ea08b40f181e502de1892232c1c3038a095a1f7c3d504d20dfc1dd83c705dd068e2ec83ee82e30fac23281ce8153068c0b8409b89ae02a404d4491818a0b542fd444385ae06fc1e6443b877a0de204dc4d70136124a18ac5510c6a1532110c45b04a907561b8816d071106560df84a083230da41bd40d58a161244282845e802712cc27884fb03aa035427584f709f2004c27284b309e213f41ee8615088a085c20e84c70ade13cc27084f50462186a009c369079e138c26f809109ce13b41208569088a110c20e843b08fe18f415384fd07ba138429b838b04be0fd40b6837f032a0e741d1814702be1374110855b002606a407983150322046c30240d589d613dc27c83690c12137406a821309c903560d483d309fa0f741fa821d07420e8c263855b01aa13d41a684f3060e0d8a0eac4fb03aa139420684fc8c130f3c30441d589f613dc27c83cf06d218e426f80910ad2111420e863d09fa097c205837f06f213d40a383a5023a07540d484dc8c7313ec27e840b09ea086c10e84dd098e06a406a462d85a60f3230ac4f10966084c2b484de8b1f)) (q (ReplayFast.packedGroup 6 0x16ca042c167076101e61838084808f05ac11881f3008207a40f183510d0901060b5823103e619b42024037806e16bc01b8547002a16dc2d0834f003603340e680410b6a011c2cb8569088a106c20e84810c7a0fac12f839d0706054c1cf8512808f0c0416683d50ba20be413e80c504d206ac27782ef06720cc4058845506d618aa020c0370a8e00542db85a1069e03340e683db081601e41e780890c36165c11c80910b9e0c841d883a107e900de01b8545006e010429f8569088a107431e825f0836120400d80470a920fac1ce837d073e1402023c037008214fc299801b0ad2111420e863d04be106c227854b008e0f3c11285eb0b761402044c3db08161002020c0370a9600542a0834f0602174413c8538806f00dc0448041003605ac00a810d069e045c2c38583003615f42b4844508361074240863d07d6097c1ce839f06fa1422086c01b0b46164c2b4844508361074240863d07d6097c1ce859f06fa0e7c287404180820f54044801b07f6167a020c089006e006c0b58015023e0d3c1808041059a0be42e88131075a0e142c182cd06020d3c17c80c50ba218ac0bd810d04b104c600a801b02d60c041668625071207541b7825d0662182a08fc43f0b4504361f181b30be9022600d816b0b4a0a642d94037803605ac00a8037008e08ec044810d069e045c2be801b002a05ac1a78117023e0f3c2c1411f8ad2111420e863d04be006c00a816b069e045c1ed858302d60da41bf81590c9a0afc0e04117860e09e42ab838a821b011c112855f0b2602442df85bb0b3e128c1e7854c8113011c00a80cd039a01e42bf840b07b616f41ce833b0abe0894186808907560ffc1b18361021e0b1416481d30262087c33c408987a20cec20583db08020e241a683c706de0ba43008374808f005420583db0c36100c33b83ad06ea0b0c2cf4037802a16cc18a8588802b00dc00a80470b2e16a404885cf064e0ca42da821709ad011e00a8425003602242ce854302d608c40f981e90062011c2c04089802a00dc044853f0122173c19383290a92085c2654089802a00dc212801b019a05ac11881f303d2078c01883bf038a022408680910b9e0c9c08b85a2821b164c08f804d0b29022600d816b084a005411881f303c60f140f48031016a10342ff8405021a085c23b806304a6043c0358177028e073c2678445011211ac0694117808e01342c14015803600542d4859d0a8605ac2d386350b01005601b81170b2e00542b1411f8c6a165208bc117006e14cc00a853e822f006c0b58117002a157c3388560802b15a4222841b089e11a4235811d08a216641268015057209240338420822f006c0b580370aba164c2ca8635023d00de0b885af02e2109401b85470b52045c2da82f30b41045e1ea801b03e608c431d85a1081a0f6c10b8325080a135c1a98089022e0744222846b01a602d40f283c9038a124c1388159000e0e841c0417182e200dc212801b019a11042a2824b0a71110600d80cd02d601040f986470c12160a1fdc0410b050bd61e4816b071619ec0d7424b80820f54166830304f209a412582ee82e300dc212801b0a8205ac11881f303c60efc1e283cb02f6167a01bc425003600dc2b1855f0a6601042ac4037806e05c417a43f987c2147217ac5a10b5e0bce2c283d5059a0c0c134844082e300dc179854502e214e2179c48b084a006c02082f307aa160a179c01b084a122c02085810036010408e8583003605ac166836908e205ec1c483c507c20f8c1fd82f304de07ac04182f5095d01060b582cd0606117424882790c72189417b838b0a6e0d4c1fc83c906e20d740208006891700dc00d854102d610fe2cf817104f611c201bc0370036158c299855f059a10942b283db07a215840bdc3690c560afc1e64037806e05ec2da85a90b0a142c2d7417b884a006c0bd85430b5605ac2c082cd060609e431285fb05ee0e2c29b835306e209741a085dc82f71094066817b0a9214e41e882cd060609e412582ed0a6e19a20bdc11d084a10fc2c1801b02d60b3418182790c4a17ec1c5853707920dc412e82f3011205ea21fc01b02d6109406683690c6a0f543158389057e0eb4179862d01060224137817b0ca50afe0b581af08e105ee16c82bf091500de2ce85a30afe168401b80830b3e0da413480cf05960e841d18374806f047400d85a10a8205ac2df843f0a0a023c01b859f0a1e069c0bd461984de0dfa179c1d1088a106c235844f05e6034a304c3d5009910962d985a5003616dc2a5816b053318d42c441c185aa0f320d7c1c50cb5006e00d84fd09e6138411881af081e0d3c30d83c3038106be0d784f1084a13da0d7c4f5035e0a62212c4f909e613d414c861f098e033434984ea853313dc00d84fd09c213e427d840d053213cc11883db080a0d4c2ad832509e21094304460b86720c040d98007001a09642e8429987c20a622fac30104de179a266c25f0c15021613c808485870f3c19f82c286eb001c006800f09390c562db83690b4a152c183863504f212441ba84cd07420c522eec00d000e003c008415f800e057a137c27104de1636152843b801a003c12b4417801a003c0038492864b0f541a082c3874617f214cc3ad0be903261b683cc803713f406484f3069e190c278801b0ad2111420d841d090218f41f5825f073a13dc21d81c189d6) (q (ReplayFast.packedGroup 6 0xb6a00cc18f031a0064027402b8056016c126844d0b921a3a02dc1a9005708040d3802b033206ac126402b835e0414197802b049a0acc226402b865e022c1158449056610cc01580d700ce016a129c253054e117a159c5c907d90a6628082210a2509de1a5857484bb14ac13c852480df154c11084e2809706e40f8863e804309a41ea815706fe0fbc1e0836d0041007e28382e904c6163200ec269051a0a24037804b003e00741f74253864619aa125c3430ab5091e0148256848702bc04e8488847f028c0ae81da844307bc324421f83de090a10bc1390a89050e1cc814306ad05ee0f781e4829b001c007835c828f05340a3417787aa05ea0a3c1c3028d006e1ea81768007000c00d409587b20082004c009012902c60fb80b08077070c01d421586161052061c1c5018502661b48098826f07c409b420383fa17a2011c2b3004506560dc819483ff07dc2d786570b0504e61b4813881a303442a941f5822a022c06941eb8b6219742c341e9835a018a0eac1570bc5069e10582090991044608881a683a3131c10c84dc835f045404581af085d073e0418112836b086426b41af886e034a0d5c5cb085d03ae30082768187030c07580808063055c0184117841a045a0d3c11b085503de08e808b065203da0d2c1ef09ed03de12685cd01ed066e0b581b682ef09a41d9868d05dd05c60df809703b505be1ec868282a70db42fc4149829e05742494023804609d2054c38b070e04ec05440e3839e13ca018c15d029e11ca017c1b903ee00bc09b8030805f012401e802f014e0f640ed814b02ae1a2c33f4031814e0f6407181db0bd200c40a5868104ae0bba0a3c1630c760db411f8205028904de04b80b901c504ae0b5864d0b8102162d7828d010a09b424941218b5e01240fb8085051e0a3413685f308ca02e407280730341045e104851482270304070c0e301c201ac0d040df879606bc3224099879e0dfa04ac14902ee06b40d880628123052c0aa80108113096c2524079808604a406e4047824204aa01fc02f008d00ee005822080430274057835c802b005401d85a10b6e130c2a380c1004216a41a7830905fa09f401f8117081e01e201fc34f01820c2417c83c305fa00d420580890c36069408982c6804300ec2d08547002a130c06085b700f208c40fa85db0af60efc1e283cb038a070c24980210b2e00fc2f88153007a049420680dd0b6a020c30a4079807616bc01d85a1002a130c03c80878616161203cc03b0b4200542618547007e03040fb85850ac6012407180e50106043c30281a70c221542036c1f701820c14310827d0092179407180a5035e185c249403f89f200ee036803b012200fc0b58147069e05c406081f706120de201fc03b0122005425984f301820d3c184846d09d500ee036803b02d6051c01f80c103ee05ba01fc03b02d6051c00a84c1002a037a01dc147007e024400a84b309f613d4060803b09ca08c42ed83cb0c4613aa01dc48d09ce13b400a84b3012200ec112823709c601e4278809909ed01e6339832708f612142e78137088e107c04a8087048e01e4124403b802a12cc01d84ea828f024400a84bf09e607dc0b58147046215ec0f181ab05e9051e279816b002a12fc2af819b044a051c13d84710b3d066e00a819b097d00fe01f806d8122150400a84b909c201b429c41538c62054c202406d861609e402484150a6e0a3c155857506a6189a01fc09107b605c401f840d046207d42ff857b042a049412981ab036a01b427980c101ca073e18584ea807f05c40e780c1007e07dc0b5816f83ce0f2c31180930b05008606083050c42008412c4093877e0f240b5842d057d00fe0e7817109ee0744048403b818217bc0e9809108fe0c2c3118621092211b41e584f108e60d241aa866f03d600fc0b780630076131c049820283a313ac019c30b0065073e0b8809109e6066c11c81d10b3d051e0b581f7009217040bf8147034e18340e741d182d607dc1b48471027206dc01a864d017200da0cdc4f302d607dc0e981e30c7602e41e483bf093a10b42cf4171802a12cc0b584bf0982037e31a84bc81330c1404c409f87c20f8c007403b813e037a019c0c104f2188c248863508da14dc169803302de05b41aa825b00c600ec00340df8252037a04cc2cd03360f541b480c10c420be40d783cd07c20fdc1fe81710bde02620cdc3d503a1024600a854b098a12c42d280c103d213f40fb816b03a6191c0cd8090806f07dc0b5803703a907a62d28015098a07a4185858883d3005426285a50a96030427e81f702d619d432381e7038611e20eac471035e079a0e9c1f702d607a20e8c271082506ce05e8602835705ac0ff417187aa0bbc176831704dd05661f0866682a70d54031409981320962092c12d024a018a034c069020504e61e781530c0d04c607080e7017e010c031412b8252018a08fc007001a003c243411781820c241a782fd05f20b341e1812a8227099c1a3410d87c609ba058c67d058e0a42042c1630c1d0106022804080f3044c09c4047808a018a020c12901cd00de01e81f702d607a40f382f50c26066c06e401b807a19d4071819b004a05da00ac01b002a00dc212840f008216842a3834f046207cc2028407078a0f840424041806e0054212840f00360334023834f008201e429c4047881e011c2a040918d22) (ReplayFast.packedGroup 6 0xa1c186828500c205ac0b9805900ea03ec2f081e1020501860f3817f021201a2020c263037201c433e80ad07b2076c00580d70276027c11d82c703ce0b3417180410195008e05681b907b201c40ed80290416005c0118275053a0aac0304071843a07bc00b8211037202b41ec81a501a20db40a780ed07860b3416780f109d609a42f6807081e30f6405681b9002e03b4167861881db0bc41fc810d079903460d280d1002e06e405683d901e20bc417683f904d209c412b826f020a03b42f08107018a0d3407a40f183720f641e383c305a20d7406ac15d0c5102ae0a7825a80c304040784017842206e41ec8345067a0cdc1a18061078e0f0c16682e50026005c0eb859f00e312ec1c7841108060354200401787b206e403083c305a20b3405681db0cfa167c0ae801680c30d0c19b81b900c20fe40068007001e0964249819701f101861ec80ad03720cdc1a18089015603f4005800d00e20f840ed811705ce018207ec08901fa124c2ef8012815702b41ec811b09d602ac18185a0823706e40f7836681fb0f8408f40898112047a038c0fd06860cdc19e81b9015a030c2f08071018a0b02030c3d9015a0bbc07e8343066e0cf41a282110372075c04f80290cfa018412b800d0bc20f8406283cd00b204ca08bc0fd067a08440dc80ad07b2030c2f0811b018a016408b41338822048e1c98400822f0cf408b409f813e050208dc23b037202b41ec82d105e20bbc08d8123018a03f42f0412383720cf405680fd0bc202e4189411b815a0f6416882f106860cdc00681b907c20f341c9833d068a0bbc1088303058210442004117880a0d1420841118766053c0ae825880c301840618256820301ac27b40f9866e092a044c3e10bb101c60dc83d90bc200340ee83e1079a0e4c204406b815a08440dc83d903de059c06881db043a03e40808047024605bc0aa814b0112178406180c5026a01c4035817f03c205ac02c8102820f0f8c18f410388220e5202cc2c106360a8c02c40f18372040c078821903ae07940f3867d058e04ec0b0817302ea01d2082c29d07c609d41bb83cc81eb06e40ed81f10625035e09d813f03c502de00a852280ef193c0f4817880430c34010406f8c76115a032c1570b4d01561da835e802f053c1ae4001802e00ac00b84fd002e01942dc800100de06e410e84db022a09242db844f00aa087a037c0170a95019600b802b002e041426d8001043201bc28b40538b6a0f4c295404f8b5e0f5c295403988a6092200bc04f011604540008249089a113c21c85c5086a0b7c15381f501ae005c12a845908b610c4211803900a6019405b807701e9041608a80010356092206ac23b0581013e00a80d5009e035428c40e9820e08f206ac0d5043a133a06ac0e901aa03de00a804e81d3006406ac0d501d213ec2d181eb0b6903a62678219000201bc0dc824103a207bc28881670a26055c0cd40d58a92132c10c800100de1402068c1b90cfa07bc247406f83520e7c3194055816a10d40fa4001800200ac000822500aa152c000c0150001016e0a58155090d01661ab83cc80af15ac2944013854a03a2000c225000214940828540800301bc02b8059044a0f7430e820101ee06e4000811d00b5000611280f707a60f7430e800105b2090406680d509ea087409980d1098e004c2ea808b06520d241af8405076a13e427b83f1099a106207bc3dd0c3a150c08e84e1043a132c04580f70a02085c2a340f789c206a420c85470a8a097c0ab809881a3034423340e9801a053206ac1b90cde0f4c1ee861d02f607bc31d80b5018a0d7410e815503b6020c069843301a3171426781b90ade016a037c0010a5a0004112854903720352033c3d70b5d015e02b8059809e146202bc0570a9e0344298405780ce01640008057041a06ec00082250b56045c10581a909b203dc074820704821044037840280cf0834000854880b306ec0008057044a019c30d80590816035627d82210b6901be1cb819f0762088427d4067841a168a02cc00100ae089430d840b0a91015e1ed83e50aa900ae00a852e80030054000802b009f14ac26f85290a3e09740cb402b8002006600a85188003089402783c50002019c2a54001809e0ee41e2822507c60f8400c802b044e08a402b84f909da139c246855b09ee13ac0008591074e137202bc1ef03ca02d40d780568057013c1e28225003200ac0374019809e0f841f183b90782006411382290aea14ec29a84970a8a0004280815b074e0dea027c225009e152c02ac1b900cd013e112804f00aa089c1148059022a015c27684e7091a00040e840578372088402b85730b1612ac000405981aa093422685c9011a0fac1cf8058820b06e42d0822109e5035604681a900b3074402bc1b9044206d414c40558056013c11281b900dd013e1f382250482013c2a1811d064e041423e404f8a8208941a784090032089c114853b0a6a125c2a283d7000214042708547075a17ac29c8265060e09e413b400183520e7c1f58485083e093408a8000803300ac298400187d612042318485087a046c08884270002063c0278018800306140c1800104a500ae0158297052a0a4c02c805700aa0aec15b818d041203520c6c1a9073e0edc23785c907d504161a48411080900ae01581150416133a033c5b7044213f202dc5a9044213d2027c32d0552)))) (q (q (ReplayFast.packedGroup 6 0x2ec1bf82b10afa060c03e83a9071e05cc29f407d87ae055c0c081db02e2013c2e383dd043a02cc03e817b0a7d060e0f7853e82e3013c1eb815703fa171c32f817100fe127a0bcc1b90365054613d8052827305e4278859502a204e20bcc5950a7e13c40ad81ef032601740bc418187ae0f240df81bd0b8e127a0bfc04f02ae0f5c130842d04e505ee0dc83cc827b09a409e82cb001901d6166807482ef002c02e864704f505ce02e80ec82bf003c0af415d814208640a0c4b50002140a048c1b902ae0242098c15702e103f60a0813104d2021400d828d0512055c0ae80a7053d033e02780ce80eb01d407e40ab861602aa0b7c359062100461b28010825f04bc0084127824e00420b6c333002105ae198801082d30c040084167861200420b2c34d002105861a7801082b30ce40084155867e00420a6c33b0021052620580108287103c0084141861a004209ec3a1019d030e1e783a3018500d603a8034827706c40d6806282730f5c05d4137838a14f2080c1b903de076a032c0790ae1004600880150a4e019427a409180ba03d432781028023004404880150a4e150c27a85810b4e07bc02e80f907ae01ac08580290aed004600a852707920efc00885810b8e169a048c5430b5a13d400a852703e206e409b81e703c6040405c80910c9d04de02e84f4826b013c1e64133844a012a008c1bd037e0042098c0fb013a006a055c075015504b60f881b9047d04ae1d084d28083019c0e183cc80430084020408f8042023a023c021008d01de01080768037008400d4125804205ba091c021024904860108130806f008401b40958042025208ec02108ed046e0108680822f00841ad40cb8042032a088c02104ad043601082a0821300842f941078042096a082c0210535040e010822c8203008416340ff80420a42031c02100c503f618182f681130f6c00a849507a600760108088800b11e422580210002127c00a849507b2033412d829b054209642508195000a002c24e8303003902260ca835c800b022400240fb82220012034c069000903e610f800481eb088400240f38c920012078c1390009006e00d80048133026400240ef82560012054c0a9000900ee01d8004806700cc00240ed8ba60012049c093000903ae0e9800481cb05dc00240d98d12001206bc215000900de01b8004809b013400240d18c9a0012065c4290009031624880048187164400240bb83220012058c39b0009026e29b8004810f1954002408587660012040c169000901fe0b2800480f305b4002407584f20012039c3af000901b61d6800480cf0dc4002405d82d60012029c387000901461b78004809f0da4002403587160012014c635000900862478499006a12a4005c1970009002601e8180800b001400a852a800b151c2d081cd009e00240f681b9000a076c06884f8800b0024002809b042616d40148597004202342614005804200a4004800b000a0844059402980520c0c2c24029805202bc04e8493059a0f640dc81d900a2179c2d7836d0b1e0f3415a83190722105a028c0bb0b5d00a6166800904220f640f681b9095a076c17782ed041e00a4157805100a603140a485ae80a707942eb822d049e094413e8281050601d2010c087001212b40dc81ed0c7e08b409680c101ca01142c24009839a013c2b180210b2e000426181f10b6e00242d481b9095a13e40b380b104ce010c0298059812e1992029c5630042165c00084c303e206e42db84f9040602c4061849302c6193a010c0090b5206e425684f90b0a00842d740098ac60d640dc85b700a600241e983dd00ce07c410e805909f202c4101805d008601b404b80b9026e083403580dd01d601cc03c82d50616020413e80ef063a0bfa03cc27f05160c42036c1b90162010c1e9820303e2030c24981db0bee030406c827f010a161202cc3d306b213e40f881b9014e076c25680b100da05bc035814b00ba0f3402c812306ad019e1ee83d30986000408e859709f2086c28981a9019500e61a48225007100262b185b50012130c000859700aa005c26b40098012135c27c80a103e206e403c806703b5002627c80d109f203cc2d781b90162010c02e81f107ae080c0b884930c760024268405389f2014c2cb801709ae0f642b181b903de035c2da807f03b6029c02a84c280ff07bc00b83d902ae05440a5815509260b4411180ff0cc601fc0a1820681af158c0298597002e135c08c83d904360f6c2a880cb819601ac2d740cb83de06e42568083014e025426181630489014e2b181b9039a12b400084c303e213e40658053040603440ed8171092617dc06c80c104fe04842c240d182ae16ba065c35907ce104203cc0a100f2052c0aa84928187080c0a5849280f307dc05c81c500f202c205dc2690b0902ae16a80bb05f5027e118804a811f09ac131843a81170054292401f878e0dcc00f4071865e0fa4241808b083a0b82035c1b903de1182034c39b02b204f4030c205033a061a004c16300110156011808f06560474328848308d20152011c44d0b92194200bc0ad03720f6403881db0cfa005c01182f105a201040b784f6808305740554023837201c433e80ad07b2076c00b8023029e0ddc12382d101d9008e05681b907b201c40ed80290432087433e80170422008c0208161048e059c035816f01860bb40318303061e) (ReplayFast.packedGroup 6 0x7e1348004803b0f54002401b800a146427080930a71004615e8010801f025c03680ca800b01142a284f7007e00140238560800b1514120800501be000c27b40058b3e00ac260800100360f6400782cd000a019404f80550b620f741e6801f0b05001600d83d9000a192c2c14005859a003c01584c100020f6400e8083000a00bc0b480550b620f74043402f859a045417c80b501a610d42278640805713dc00d80a707b207f409282ed061e160a00dc02b003605342d88321003a06a41cf858309ee068c087806e8057006c0b58159023e0f642608001013a167c16680510799006e007811909ee006c260800100aa16c419a8341023e15141ee832107b200bc1e6839307e600aa00dc4f700061512007c4f70482003c06f801b0a8a049c02d81ef00ba191c2cf400f8482006c06284f703fa15140078033017a02e4056804300b603cc0f0817c806707f40f28037015600cc1c680ac801f07f40ed82030296121c05c8137006e05d4019800e803b13dc00e854503aa0f640dc81ef020200140b1810b00ed00762a28039048202ac06f84f7003a07fa01cc24101be012c2cf401b8142006c06f403381b603940d0401f859a0c0c058801f0119000601981b900021512015c0cb007200aa000c0cd006606f40df80f5000201f41df83c901a903160dc8544815f129c135862f0b05017e0e481c70929014e02780bb01d601b404b8053015e09ea01ac05f006902be032802a80c703140578062801b003424d409d813a025c08f40e787ae013c0bd40ad877e03fc056806281cb04a426740e38422133a050c0a1099d00ae200802a81af101401540cb880600aa064c143005501b6036802a818b08d401540af846600aa056c239005502ae11d802a813f0d4c015407380e600aa04ec3e30055025e1f0802a80430ef4010404d8006013204ac1fd02fd007e1dd801e81170f64045404987ae012202cc1fd00b10246027856c811b019c08b402f878600ba035c3d700d5022e08284e8811305940154079829200aa019c015006501960b0802a808b0054294403b86da053c2fc403187b20b3c1ef817a805b01fc0a24023820e059c090401b815a133a00bc4eb002e1394011807909e2138400d80b109e6031423980650055006e0dc81ed07860b34016803b012a006c27b402d83720114065402380f213c4279830309d5005e00b807909e213ac07e84f6802f005c01884fb0046015401684b309c204cc279403189ee01e427884eb010a030c02781d9027a00c200bc02b00f213c4267801709c101e60458001096613cc03c84cf014213840dc81f101c6044a03cc08b011a13cc00084b3005613840dc81f101c618dc08980790146025c044408d89f60cbc04584f3085e120423180010966138416e81b903e2038c0e7408b89ca084c10884fb099e0234272802b09e612cc04f84e080bf09b406b4035861600d2015c05f0055002e005805d009e0394315808a80bf024427e4049837a0322022c05f00890016053809d015e00141214035809200d4055810880b3028c01e80e6801f07c402c400d801e003207cc5330a7e000425c40df81be165204dc09b03aa13da006c00d000e03d6002848881bf037c2b0401d82760072078c18b02bd01de03b801c81df03c400e40eb83160ea2070c18b031103661d2801c81a3083c00e40b38d0e0542023c0470b0501a61e880688137056c00e408f897e12cc33084c081170b34168806704f603440a940338a5e022c03a85190a46000428f84b7006614a203ac52f0116146428f807504ba0c0c1a9809b01b20314290808f092a0ab417580b280f701ec0e540df80021302026c17700ba0132010c3c705a200841bd404583f6029c02280ee81630f6413580af05dd024e0ab808480df029c0fe8138803b0074280406187ba02c201fc1b901e9007601f850909ba0074023c05d00c100fe00e84dd00ba14440f9809303c5007600a801d0a1100be16682d107b206e40f7811b03b6029c23a8094803b140c27f801d0a1a00bc26e83d9007e0754080403f83de12d4057809d000a00d423a402f89fe0c3c01784dc803b13fc0a085090a2e00fc023807900de115c04b801d0a2101be0dc812f09b9011e0a084dd04c2144201fc14103e2145c0bc806f047200fc11b822302ba011c06e81e101be06dc26e406f828206e40f881e5017214441eb812d00de137206fc1d509b902c61e7813480d30cd426a406183e608bc081811d0cb100761ed83d3043606e40f881db025a053c00e80b9009e079401b817b0262018416882d7018201a40588149001a030c0b74069818217f4034800d018605bc0aa40c187460e84006403783e206e40704003806e000c18580c1002a03e428f4003806e07dc0a380eb006e03040fb81df0006037a0a3c05d0c6d03ae01b80c101d503e60dc80f8825f0f4c101412787b2040201bc59f006e15fa083c12f024e018a01bc049006d019e1688106806b019c03f80348273012418780e6820b02740578104826306fc0e040ef8246039a048c09102ae16ca048c54b03de03bc26280910002166c1ec8241020202bc04e8005028e16ca048c5670a9607bc04885b281df16cc1eb80b702ae1624130804f00fe171c23c40b787ae07f409840b3851e0aac146407d80fa02da01bc037017203ba03ec4f10b2a013c1eb813902ae)) (q (ReplayFast.packedGroup 4 0x71408680a5015d005627580150036000400f830f00aa01ac036806901e10056024801a80270204032400d8006000600a8000801700dc01f80128003009400d808f009e002c0068037007e0002006c0250076006a005c3dd001600d2000c00d059e00c403080010a3500ee1ee800b09be00861ee8021012100d610984de804b006c00a8025007613ac1ee801d009e010c019805b00a200fc02282cf088600d201dc51f004b00740278055004a021401d803300ce02a403081bf008d009602a807d003e015c16782cb00c2009409f805f00f50126046807d010e13aa00dc015003500d602481108037006c01a8074809b07bc0264035806a007403e80550076021404d80670122022c1c880ea806b007401a804d002d00d60f78016800b00d4002409181ce0012029c053000900ee01d80048017002c002404980920012046c0d90009021e0778004809b0134002408581220012041c0c100090186030800480fb033c00240218042001203bc0b7000901be04a800480db04ac002400980120012035c0c3000901960768004809f013c002405b8176001202ac085000900a6014800480a30264002404b80d60012023c0fb000901161378004808718ac002403f8742001201cc37f000900de1d180048067055c002402f87ae0012015c3cf0009) (q (ReplayFast.packedGroup 3 0x13c0de802c8003006400b8019005e0014000804f0066002c0098039056200340fe806f00ee01fc0888085004e0022006c001000a006407c800b005e013c0198039056203240fc80d100a6031c00680ea8013008c0598008801b018c0074005801a138400080f9000a1502006c0190426006400b8019005e000402781f90066002c0068039073a097c071853f0a9201c425c4005800a14e2009c073002500360178001009e01bc03b8033010201fc01c81230222016404280a3001200f40b7811d017e0372005c02f0066016a000c025001a005400d8001003a06e401083dd001500061ee8001003a0b3c19a804100c2) (ReplayFast.packedGroup 2 0x8005000600040028007002d000e0018016800f06e4017805d009a012c0f780290af1001607b80018032005c00280010032084c1ee802b009e021c019800b00a200dc01f8079002608340708009001a0444042800702da022406b85c301d20042006c3dd0056110c04140098066)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2366294 : (runProg 5 (evenMask 217) (s2366294,get4 s2366294 0) p2366294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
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
  intro h28 h44 h52 h56 h58 h60 h64 h94 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have good : Claims4 f s2366294 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1447,(R Z3258 u123 123),(R (R u1 Z18 1) u5 5)⟩,⟨Z436,Z1845,Z3876,Z436⟩,⟨(R u94 Z694 94),Z2250,(R Z4000 u27 27),(R u94 Z694 94)⟩,⟨(R Z1022 u116 116),Z2592,(R Z4107 u36 36),(R Z1022 u116 116)⟩⟩,⟨⟨(R u65 Z65 65),(R u94 Z1547 94),Z3351,(R u65 Z65 65)⟩,⟨Z478,(R u101 Z1898 101),Z3920,Z478⟩,⟨Z785,Z2329,Z4024,Z785⟩,⟨(R u71 Z1172 71),Z2784,(R (R Z4142 u43 43) u51 51),(R u71 Z1172 71)⟩⟩,⟨⟨Z183,Z1606,Z3566,Z183⟩,⟨Z529,(R u101 (R u71 Z1999 71) 101),(R Z3954 u50 50),Z529⟩,⟨(R u65 Z847 65),Z2372,(R (R Z4042 u27 27) u43 43),(R u65 Z847 65)⟩,⟨(R u121 Z1274 121),(R u121 Z2939 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1735 u36 36) u50 50),Z3708,(R u71 Z327 71)⟩,⟨Z595,(R (R Z2143 u44 44) u58 58),(R (R Z3982 u20 20) u27 27),Z595⟩,⟨Z913,Z2482,(R Z4073 u50 50),Z913⟩,⟨Z1384,(R u121 Z3142 121),Z1384,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u94 Z1531 94),(R Z3263 u123 123),(R u65 Z26 65)⟩,⟨Z452,(R Z1865 u116 116),Z3896,Z452⟩,⟨(R u71 Z742 71),Z2256,(R Z4005 u36 36),(R u71 Z742 71)⟩,⟨(R Z1073 u69 69),(R (R Z2642 u116 116) u123 123),(R (R Z4113 u36 36) u63 63),(R Z1073 u69 69)⟩⟩,⟨⟨(R u65 Z71 65),Z1556,Z3382,(R u65 Z71 65)⟩,⟨Z483,(R u37 Z1912 37),(R Z3928 u50 50),Z483⟩,⟨Z795,Z2342,(R Z4028 u50 50),Z795⟩,⟨(R u56 Z1197 56),(R Z2803 u120 120),(R Z4148 u51 51),(R u56 Z1197 56)⟩⟩,⟨⟨Z187,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3610,Z187⟩,⟨Z540,Z2055,Z3961,Z540⟩,⟨Z891,Z2382,(R Z4048 u27 27),Z891⟩,⟨(R u121 Z1280 121),(R u121 Z2943 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z363 71),Z1752,Z3762,(R u71 Z363 71)⟩,⟨Z599,Z2164,(R Z3986 u20 20),Z599⟩,⟨Z950,(R u121 Z2516 121),(R Z4080 u36 36),Z950⟩,⟨(R Z1392 u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u94 Z1538 94),(R (R Z3316 u120 120) u124 124),(R (R u65 Z34 65) u69 69)⟩,⟨Z456,(R Z1870 u116 116),Z3901,Z456⟩,⟨Z764,(R Z2270 u124 124),(R Z4011 u50 50),Z764⟩,⟨(R Z1102 u30 30),(R u101 Z2734 101),(R Z4131 u63 63),(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1586,Z3422,(R u71 (R u65 Z125 65) 71)⟩,⟨Z487,(R u101 Z1937 101),(R Z3938 u63 63),Z487⟩,⟨Z805,Z2356,(R Z4034 u27 27),Z805⟩,⟨Z1220,(R Z2855 u120 120),(R Z4156 u50 50),Z1220⟩⟩,⟨⟨(R Z298 u69 69),(R u94 Z1635 94),Z3617,(R Z298 u69 69)⟩,⟨Z551,(R u121 Z2100 121),Z3970,Z551⟩,⟨Z901,Z2418,(R Z4059 u50 50),Z901⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R u121 Z2978 121),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),Z1758,Z3829,(R u71 Z368 71)⟩,⟨(R Z651 u69 69),Z2168,(R Z3990 u20 20),(R Z651 u69 69)⟩,⟨Z964,(R u121 Z2529 121),(R Z4092 u50 50),Z964⟩,⟨Z1423,Z3198,Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u94 Z1543 94),Z3331,(R u1 Z41 1)⟩,⟨Z470,(R u37 (R Z1888 u5 5) 37),(R Z3906 u27 27),Z470⟩,⟨Z774,(R u101 Z2310 101),(R Z4017 u27 27),Z774⟩,⟨(R u7 Z1137 7),(R u101 Z2745 101),Z4138,(R u7 Z1137 7)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1597,Z3452,(R (R Z164 u20 20) u36 36)⟩,⟨Z522,(R u37 (R u7 Z1973 7) 37),(R Z3943 u27 27),Z522⟩,⟨(R u1 Z817 1),Z2366,(R (R Z4038 u27 27) u36 36),(R u1 Z817 1)⟩,⟨(R u121 Z1265 121),(R u121 Z2931 121),(R Z4167 u63 63),(R u121 Z1265 121)⟩⟩,⟨⟨(R u7 Z316 7),(R u101 (R u65 Z1698 65) 101),Z3632,(R u7 Z316 7)⟩,⟨Z576,Z2117,Z3978,Z576⟩,⟨Z906,Z2435,(R Z4067 u36 36),Z906⟩,⟨(R u94 Z1331 94),(R u121 Z2982 121),(R u94 Z1331 94),(R u94 Z1331 94)⟩⟩,⟨⟨(R u65 Z415 65),Z1799,Z3868,(R u65 Z415 65)⟩,⟨(R u94 Z681 94),(R Z2219 u123 123),(R (R Z3994 u20 20) u51 51),(R u94 Z681 94)⟩,⟨(R Z1018 u116 116),(R Z2588 u116 116),(R Z4102 u63 63),(R Z1018 u116 116)⟩,⟨Z1431,Z3251,Z1431,Z1431⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z3259 u123 123),(R u65 Z19 65)⟩,⟨Z440,Z1848,Z3878,Z440⟩,⟨Z700,Z2251,Z4002,Z700⟩,⟨Z1028,(R Z2593 u116 116),(R (R Z4108 u36 36) u50 50),Z1028⟩⟩,⟨⟨(R u65 Z68 65),(R u94 Z1550 94),Z3359,(R u65 Z68 65)⟩,⟨Z480,(R u101 Z1901 101),Z3922,Z480⟩,⟨Z788,Z2335,Z4025,Z788⟩,⟨(R u71 Z1174 71),Z2796,(R Z4145 u43 43),(R u71 Z1174 71)⟩⟩,⟨⟨Z184,Z1614,Z3568,Z184⟩,⟨Z531,(R u101 (R u71 Z2000 71) 101),(R Z3955 u51 51),Z531⟩,⟨(R u65 Z856 65),Z2373,(R Z4043 u27 27),(R u65 Z856 65)⟩,⟨(R u121 Z1276 121),(R u121 Z2940 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1749,Z3710,(R u71 (R Z333 u69 69) 71)⟩,⟨Z596,Z2145,(R Z3983 u20 20),Z596⟩,⟨Z945,Z2484,(R Z4074 u51 51),Z945⟩,⟨(R Z1389 u123 123),(R u121 Z3143 121),(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 Z1532 94),Z3293,(R u65 Z31 65)⟩,⟨Z453,(R Z1867 u116 116),Z3898,Z453⟩,⟨(R u71 Z748 71),Z2258,Z4006,(R u71 Z748 71)⟩,⟨Z1076,(R (R Z2644 u116 116) u123 123),(R Z4122 u51 51),Z1076⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1579 u27 27) u63 63),Z3384,(R u7 (R u1 Z89 1) 7)⟩,⟨Z484,(R u101 Z1932 101),(R Z3929 u51 51),Z484⟩,⟨Z799,Z2345,(R Z4029 u51 51),Z799⟩,⟨(R u56 Z1202 56),Z2806,Z4151,(R u56 Z1202 56)⟩⟩,⟨⟨Z188,(R (R Z1631 u28 28) u64 64),Z3613,Z188⟩,⟨Z541,(R Z2060 u120 120),(R Z3963 u27 27),Z541⟩,⟨Z892,Z2409,(R (R Z4049 u27 27) u63 63),Z892⟩,⟨Z1282,(R u121 Z2944 121),Z1282,Z1282⟩⟩,⟨⟨(R u71 Z365 71),Z1753,Z3763,(R u71 Z365 71)⟩,⟨Z626,Z2165,(R (R Z3987 u20 20) u36 36),Z626⟩,⟨Z952,(R u121 Z2519 121),Z4086,Z952⟩,⟨(R Z1393 u123 123),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨Z35,(R u94 Z1539 94),Z3318,Z35⟩,⟨Z459,(R u37 Z1873 37),Z3902,Z459⟩,⟨Z768,(R Z2274 u124 124),(R Z4012 u51 51),Z768⟩,⟨(R u94 Z1117 94),(R u101 Z2738 101),(R Z4132 u43 43),(R u94 Z1117 94)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1588,Z3433,(R u71 (R u65 Z126 65) 71)⟩,⟨Z488,(R u101 Z1938 101),(R Z3940 u20 20),Z488⟩,⟨Z807,Z2358,(R Z4035 u27 27),Z807⟩,⟨Z1225,(R Z2856 u120 120),(R (R Z4157 u50 50) u63 63),Z1225⟩⟩,⟨⟨(R u7 Z304 7),Z1657,Z3618,(R u7 Z304 7)⟩,⟨(R (R Z569 u28 28) u44 44),(R u121 Z2102 121),(R Z3972 u43 43),(R (R Z569 u28 28) u44 44)⟩,⟨Z903,Z2420,(R Z4060 u51 51),Z903⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2979 121),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),Z1760,Z3830,(R u71 Z369 71)⟩,⟨Z652,Z2169,(R (R Z3991 u20 20) u43 43),Z652⟩,⟨Z997,(R u121 Z2532 121),(R Z4093 u51 51),Z997⟩,⟨Z1425,(R u94 Z3200 94),Z1425,Z1425⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u94 Z1544 94),Z3333,(R u1 Z45 1)⟩,⟨Z472,(R u101 Z1890 101),Z3910,Z472⟩,⟨Z775,(R u101 Z2316 101),Z4019,Z775⟩,⟨(R u71 Z1163 71),Z2748,(R Z4139 u63 63),(R u71 Z1163 71)⟩⟩,⟨⟨Z180,Z1598,Z3531,Z180⟩,⟨Z523,(R u37 (R u7 Z1974 7) 37),Z3947,Z523⟩,⟨(R u65 Z840 65),Z2367,(R Z4039 u27 27),(R u65 Z840 65)⟩,⟨(R u121 Z1268 121),(R u121 Z2932 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u65 Z1703 65) 101),Z3641,(R u7 (R Z317 u5 5) 7)⟩,⟨Z579,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3979 u63 63),Z579⟩,⟨Z908,(R (R Z2458 u44 44) u64 64),Z4069,Z908⟩,⟨Z1338,(R u121 Z3132 121),Z1338,Z1338⟩⟩,⟨⟨(R u65 Z421 65),Z1813,Z3873,(R u65 Z421 65)⟩,⟨(R u94 Z686 94),(R Z2220 u123 123),(R Z3997 u20 20),(R u94 Z686 94)⟩,⟨(R Z1019 u116 116),(R Z2589 u116 116),(R Z4103 u36 36),(R Z1019 u116 116)⟩,⟨Z1432,Z3252,Z1432,Z1432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u94 Z1475 94),(R Z3260 u123 123),(R u65 Z22 65)⟩,⟨Z444,Z1855,Z3879,Z444⟩,⟨(R u7 Z722 7),Z2253,Z4003,(R u7 Z722 7)⟩,⟨Z1032,Z2632,(R (R Z4109 u36 36) u51 51),Z1032⟩⟩,⟨⟨(R u65 Z69 65),Z1553,Z3372,(R u65 Z69 65)⟩,⟨Z481,(R u101 (R Z1904 u69 69) 101),(R Z3924 u43 43),Z481⟩,⟨Z790,Z2340,(R Z4026 u43 43),Z790⟩,⟨(R u71 Z1175 71),Z2797,(R (R Z4146 u43 43) u63 63),(R u71 Z1175 71)⟩⟩,⟨⟨Z185,(R (R Z1627 u28 28) u30 30),Z3569,Z185⟩,⟨Z535,Z2011,(R Z3959 u63 63),Z535⟩,⟨Z859,Z2374,(R (R Z4044 u27 27) u50 50),Z859⟩,⟨(R u121 Z1277 121),(R u121 Z2941 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z335 7),Z1750,Z3713,(R u7 Z335 7)⟩,⟨Z597,Z2148,(R Z3984 u20 20),Z597⟩,⟨Z947,Z2485,Z4077,Z947⟩,⟨(R Z1390 u123 123),(R u121 Z3144 121),(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u94 Z1533 94),Z3294,(R u65 Z32 65)⟩,⟨Z454,(R Z1868 u116 116),(R Z3899 u20 20),Z454⟩,⟨(R u71 Z749 71),Z2260,Z4008,(R u71 Z749 71)⟩,⟨(R Z1098 u30 30),(R (R Z2645 u116 116) u123 123),(R Z4123 u51 51),(R Z1098 u30 30)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1584,Z3386,(R u7 (R u1 Z99 1) 7)⟩,⟨Z485,(R u101 Z1933 101),(R Z3930 u51 51),Z485⟩,⟨Z801,Z2346,Z4032,Z801⟩,⟨Z1209,Z2843,(R Z4152 u63 63),Z1209⟩⟩,⟨⟨Z189,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3615,Z189⟩,⟨Z546,(R u121 Z2093 121),Z3967,Z546⟩,⟨Z894,Z2411,(R Z4053 u36 36),Z894⟩,⟨Z1288,(R (R u121 Z2945 121) u123 123),Z1288,Z1288⟩⟩,⟨⟨(R u71 Z366 71),Z1754,Z3823,(R u71 Z366 71)⟩,⟨Z632,Z2166,(R Z3988 u20 20),Z632⟩,⟨Z958,(R u121 Z2523 121),(R Z4088 u43 43),Z958⟩,⟨Z1421,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u94 Z1541 94),Z3319,(R u1 Z38 1)⟩,⟨Z460,(R u37 Z1879 37),Z3904,Z460⟩,⟨Z770,Z2276,Z4015,Z770⟩,⟨(R u94 Z1120 94),(R u101 Z2740 101),(R Z4134 u50 50),(R u94 Z1120 94)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1589,Z3434,(R u71 (R u65 Z127 65) 71)⟩,⟨Z493,(R u101 Z1939 101),Z3941,Z493⟩,⟨Z809,Z2361,(R Z4036 u27 27),Z809⟩,⟨(R Z1231 u120 120),(R u56 (R u52 Z2878 52) 56),(R Z4160 u51 51),(R Z1231 u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R u37 (R u1 Z1666 1) 37),Z3619,(R u7 Z306 7)⟩,⟨(R (R Z571 u28 28) u44 44),(R u121 Z2106 121),(R Z3974 u50 50),(R (R Z571 u28 28) u44 44)⟩,⟨Z904,Z2427,Z4063,Z904⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2980 121),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z386,Z1761,Z3861,Z386⟩,⟨(R Z673 u30 30),Z2205,(R Z3992 u20 20),(R Z673 u30 30)⟩,⟨Z999,Z2537,(R Z4094 u51 51),Z999⟩,⟨Z1426,Z3205,Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u94 Z1545 94),Z3337,(R u65 Z63 65)⟩,⟨Z476,(R u101 Z1891 101),Z3914,Z476⟩,⟨Z777,(R u101 Z2317 101),Z4021,Z777⟩,⟨(R u71 Z1169 71),Z2753,(R Z4140 u43 43),(R u71 Z1169 71)⟩⟩,⟨⟨Z181,Z1600,Z3534,Z181⟩,⟨Z525,(R u101 (R u71 Z1988 71) 101),(R Z3948 u36 36),Z525⟩,⟨(R u65 Z843 65),Z2368,(R Z4040 u27 27),(R u65 Z843 65)⟩,⟨(R u121 Z1270 121),(R u121 Z2933 121),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u65 Z1704 65) 101),Z3661,(R u71 Z320 71)⟩,⟨Z593,(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z3980 u20 20),Z593⟩,⟨Z910,(R (R Z2460 u44 44) u64 64),Z4070,Z910⟩,⟨Z1373,(R u121 Z3136 121),Z1373,Z1373⟩⟩,⟨⟨(R u65 Z422 65),Z1814,Z3874,(R u65 Z422 65)⟩,⟨(R u94 Z688 94),(R Z2221 u123 123),(R (R Z3998 u20 20) u63 63),(R u94 Z688 94)⟩,⟨(R Z1020 u116 116),(R Z2590 u116 116),(R Z4105 u36 36),(R Z1020 u116 116)⟩,⟨Z1434,Z3253,Z1434,Z1434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1499,(R Z3262 u123 123),(R u65 Z23 65)⟩,⟨Z450,Z1859,Z3881,Z450⟩,⟨(R u71 Z739 71),Z2254,Z4004,(R u71 Z739 71)⟩,⟨(R Z1070 u69 69),(R (R Z2641 u116 116) u123 123),(R Z4112 u36 36),(R Z1070 u69 69)⟩⟩,⟨⟨(R u65 Z70 65),Z1555,Z3373,(R u65 Z70 65)⟩,⟨Z482,(R u37 Z1910 37),Z3926,Z482⟩,⟨Z791,Z2341,Z4027,Z791⟩,⟨Z1182,Z2798,(R Z4147 u50 50),Z1182⟩⟩,⟨⟨Z186,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3589,Z186⟩,⟨Z538,Z2050,(R Z3960 u20 20),Z538⟩,⟨Z864,Z2380,(R (R Z4045 u27 27) u51 51),Z864⟩,⟨(R u121 Z1279 121),(R u121 Z2942 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z340 7),Z1751,Z3759,(R u7 Z340 7)⟩,⟨Z598,Z2154,(R Z3985 u20 20),Z598⟩,⟨Z948,Z2486,(R Z4078 u63 63),Z948⟩,⟨(R Z1391 u123 123),Z3158,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u94 Z1537 94),Z3300,(R u65 Z33 65)⟩,⟨Z455,(R Z1869 u116 116),(R Z3900 u20 20),Z455⟩,⟨Z758,Z2264,(R Z4009 u43 43),Z758⟩,⟨(R Z1100 u30 30),(R u101 Z2729 101),Z4129,(R Z1100 u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1585,Z3390,(R u71 (R u65 Z115 65) 71)⟩,⟨Z486,(R u101 Z1936 101),Z3936,Z486⟩,⟨Z802,Z2348,(R Z4033 u63 63),Z802⟩,⟨Z1213,Z2850,(R (R Z4153 u50 50) u51 51),Z1213⟩⟩,⟨⟨(R Z269 u5 5),(R u94 Z1634 94),Z3616,(R Z269 u5 5)⟩,⟨Z548,(R u121 Z2096 121),(R Z3968 u36 36),Z548⟩,⟨Z899,Z2414,(R Z4057 u43 43),Z899⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u121 Z2977 121),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z367 71),Z1755,Z3827,(R u71 Z367 71)⟩,⟨(R Z649 u69 69),Z2167,(R Z3989 u20 20),(R Z649 u69 69)⟩,⟨Z961,(R u121 Z2525 121),Z4090,Z961⟩,⟨Z1422,(R (R (R Z3184 u30 30) u58 58) u64 64),Z1422,Z1422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u94 Z1542 94),Z3328,(R u1 Z39 1)⟩,⟨Z469,(R u37 Z1880 37),(R Z3905 u27 27),Z469⟩,⟨Z771,(R u101 Z2304 101),(R Z4016 u63 63),Z771⟩,⟨(R u7 Z1132 7),(R u101 Z2742 101),(R Z4135 u51 51),(R u7 Z1132 7)⟩⟩,⟨⟨Z141,Z1592,Z3437,Z141⟩,⟨(R (R Z519 u27 27) u43 43),(R u37 (R u7 Z1962 7) 37),Z3942,(R (R Z519 u27 27) u43 43)⟩,⟨Z810,Z2362,(R Z4037 u27 27),Z810⟩,⟨(R Z1232 u120 120),(R (R u56 Z2883 56) u64 64),(R (R Z4161 u51 51) u63 63),(R Z1232 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R u101 (R u65 Z1692 65) 101),Z3620,(R u7 Z315 7)⟩,⟨(R (R Z572 u28 28) u44 44),(R u121 Z2109 121),(R Z3975 u51 51),(R (R Z572 u28 28) u44 44)⟩,⟨Z905,Z2430,Z4066,Z905⟩,⟨(R u94 Z1325 94),(R u121 Z2981 121),(R u94 Z1325 94),(R u94 Z1325 94)⟩⟩,⟨⟨(R u1 Z398 1),Z1763,Z3866,(R u1 Z398 1)⟩,⟨(R Z675 u30 30),(R Z2217 u123 123),(R (R Z3993 u20 20) u50 50),(R Z675 u30 30)⟩,⟨Z1017,Z2577,Z4100,Z1017⟩,⟨Z1428,Z3240,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u94 Z1546 94),Z3339,(R u65 Z64 65)⟩,⟨Z477,(R u101 Z1892 101),(R Z3916 u36 36),Z477⟩,⟨Z778,Z2325,(R Z4022 u36 36),Z778⟩,⟨(R u71 Z1171 71),(R u56 Z2768 56),(R (R Z4141 u43 43) u50 50),(R u71 Z1171 71)⟩⟩,⟨⟨Z182,Z1603,Z3564,Z182⟩,⟨Z526,(R u101 (R u71 Z1997 71) 101),(R Z3952 u43 43),Z526⟩,⟨(R u65 Z845 65),Z2369,(R Z4041 u27 27),(R u65 Z845 65)⟩,⟨(R u121 Z1271 121),(R u121 Z2934 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1712,Z3663,(R u71 Z321 71)⟩,⟨Z594,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3981 u20 20),Z594⟩,⟨Z911,(R (R Z2461 u44 44) u64 64),(R Z4071 u43 43),Z911⟩,⟨Z1378,(R u121 Z3137 121),Z1378,Z1378⟩⟩,⟨⟨(R u65 Z424 65),Z1817,Z3875,(R u65 Z424 65)⟩,⟨(R u94 Z690 94),(R Z2222 u123 123),Z3999,(R u94 Z690 94)⟩,⟨(R Z1021 u116 116),(R Z2591 u116 116),(R (R Z4106 u36 36) u43 43),(R Z1021 u116 116)⟩,⟨Z1437,Z3257,Z1437,Z1437⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2366294 ok2366294)
