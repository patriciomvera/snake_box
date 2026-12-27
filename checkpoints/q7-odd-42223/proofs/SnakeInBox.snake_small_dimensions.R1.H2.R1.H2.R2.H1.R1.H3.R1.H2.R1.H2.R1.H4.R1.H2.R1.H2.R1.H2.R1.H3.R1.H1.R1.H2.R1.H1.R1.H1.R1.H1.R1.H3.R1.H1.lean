import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2296182 : Store4 := (node (node (node (node (node (lf 155653) (lf 1135011022429847708) (lf 62129453998121) (lf 3162479)) (node (lf 46732801122309) (lf 6241755205) (lf 9445818463007429755056) (lf 10201382936)) (node (lf 123156108083344) (lf 48934106603593) (lf 3195139) (lf 12080414772)) (node (lf 132503030849709) (lf 123709890863261) (lf 3522875) (lf 1695846))) (node (node (lf 92919001391241) (lf 55531042054213) (lf 68727060930661) (lf 3449251)) (node (lf 5972959257) (lf 909391) (lf 140754200363224) (lf 123155772080156)) (node (lf 22542605918217) (lf 136903762043081) (lf 3178765) (lf 131953878499386)) (node (lf 3557072917) (lf 105785658223678075989245982) (lf 3457353) (lf 139652204838996))) (node (node (lf 647199) (lf 44535120453701) (lf 62129856929895) (lf 3539327)) (node (lf 14631010459) (lf 123709085524113) (lf 1711436585126035516) (lf 117659019165736)) (node (lf 90673421238059478307651620) (lf 6241869907) (lf 3326235) (lf 17046683712)) (node (lf 1548349) (lf 12986944728738600452128) (lf 3539285) (lf 2031716))) (node (node (lf 11879456905) (lf 8560226109437932765320) (lf 62129722499121) (lf 16912449543)) (node (lf 35736342749213) (lf 120960776315076) (lf 140754603065566) (lf 123156845821996)) (node (lf 1450033) (lf 68725987057741) (lf 3440941) (lf 123158724870216)) (node (lf 68723839311901) (lf 1603340847750348836) (lf 3514795) (lf 68723839311901)))) (node (node (node (lf 4630618117) (lf 2089135) (lf 136904835670185) (lf 3375473)) (node (lf 117110136316053) (lf 6241755149) (lf 1007699) (lf 139648178307096)) (node (lf 55528088969221) (lf 48934106505241) (lf 3293443) (lf 138550545711156)) (node (lf 132503030833297) (lf 139103053717661) (lf 3440961) (lf 2031823))) (node (node (lf 109961364504713) (lf 97926090784102505085681668) (lf 68727060930605) (lf 3391869)) (node (lf 14563942553) (lf 1958095) (lf 8389615707) (lf 16644276252)) (node (lf 15570698409) (lf 136904298930389) (lf 3211535) (lf 548928)) (node (lf 12617949332) (lf 140202699612375) (lf 3244363) (lf 131955757547606))) (node (node (lf 1695889) (lf 57729796874309) (lf 69826572574767) (lf 12080021511)) (node (lf 51129237020685) (lf 6107603027) (lf 140754468831452) (lf 131952670539816)) (node (lf 129754184654988) (lf 14832853147) (lf 3522845) (lf 14362001475)) (node (lf 68723839311931) (lf 141302345490653) (lf 3473751) (lf 2031718))) (node (node (lf 7674638256168252833928) (lf 647245) (lf 13577312605488510795824) (lf 94568200896536)) (node (lf 53328528777241) (lf 1761367) (lf 141304358969585) (lf 16644407340)) (node (lf 35737416605737) (lf 51132995575837) (lf 3309873) (lf 16644636744)) (node (lf 103916399665325) (lf 13208400242012188368934) (lf 3424613) (lf 103916399665325)))) (node (node (node (lf 319495) (lf 4362477601) (lf 7315742763) (lf 3482023)) (node (lf 116560313385109) (lf 15906480325) (lf 8523800679) (lf 102265050841116)) (node (lf 55528894275589) (lf 53332287234073) (lf 3449251) (lf 109963645616186)) (node (lf 1080961229026328720) (lf 53332690034775) (lf 3547567) (lf 17047347326))) (node (node (lf 42334217805837) (lf 14228750533) (lf 139104396091597) (lf 3506557)) (node (lf 17044376608787) (lf 62128917192781) (lf 8523833403) (lf 98967321215016)) (node (lf 127555161366664) (lf 136903762026649) (lf 3326223) (lf 14227767360)) (node (lf 4362510361) (lf 1843297) (lf 3178833) (lf 15033204832))) (node (node (lf 3288473613) (lf 99135754527523827993837576) (lf 110620845065368920025317422) (lf 1695751)) (node (lf 121506572230805) (lf 1744981) (lf 139104060407996) (lf 98967589650476)) (node (lf 3288719403) (lf 53332555817045) (lf 3309861) (lf 16107044931)) (node (lf 33539064438813) (lf 9445746397716005126304) (lf 3162463) (lf 138554572243056))) (node (node (lf 46731190509587) (lf 1695949) (lf 132507192107217) (lf 10201096216)) (node (lf 53330676293657) (lf 103367511432038939215151174) (lf 141304224751841) (lf 12080119860)) (node (lf 62126769446957) (lf 139103322218715) (lf 3506485) (lf 14228774996)) (node (lf 139100906021037) (lf 57731273498697) (lf 3359079) (lf 139100906021037)))) (node (node (node (lf 40133852274697) (lf 680003) (lf 62129722712165) (lf 3391859)) (node (lf 1253401) (lf 1695823) (lf 140754200363224) (lf 10469629980)) (node (lf 1324083581899038726) (lf 119311441764505) (lf 3383707) (lf 117660227125306)) (node (lf 1482805) (lf 53332690001951) (lf 3342663) (lf 14227914836))) (node (node (lf 112711552966797) (lf 98531217821735768159698950) (lf 138554573168844) (lf 3408255)) (node (lf 10404368998033204142098) (lf 62128917192721) (lf 1711436586065690716) (lf 109962437656616)) (node (lf 1417261) (lf 136903761928345) (lf 3522841) (lf 835648)) (node (lf 1531963) (lf 53332555800657) (lf 3391829) (lf 138553498501216))) (node (node (lf 5436219409) (lf 128106595147973) (lf 131957436039342) (lf 819207)) (node (lf 6375596059) (lf 12544182333624451366932) (lf 1720444884832141406) (lf 11543371820)) (node (lf 7449468971) (lf 68725718605853) (lf 3309863) (lf 13422420040)) (node (lf 35738221977629) (lf 1603340847951945796) (lf 3408225) (lf 139654889193596))) (node (node (lf 46730922074117) (lf 5436448837) (lf 9445818464107210014928) (lf 116558433779736)) (node (lf 123705863938201) (lf 14967054551) (lf 1157564759124345056) (lf 13893009460)) (node (lf 62126769446929) (lf 123709890928845) (lf 3309881) (lf 15034081376)) (node (lf 139100905971869) (lf 57731273269289) (lf 3506535) (lf 139100905971869))))) (node (node (node (node (lf 1161964988953313284) (lf 1532079) (lf 136905372803273) (lf 3211631)) (node (lf 83418980732527781374738436) (lf 7315497029) (lf 1007735) (lf 131951596797976)) (node (lf 29140078370853) (lf 48934106603545) (lf 3227907) (lf 12080431156)) (node (lf 132503030849705) (lf 139103322218653) (lf 3350935) (lf 16107044943))) (node (node (lf 110511187435657) (lf 55530236715013) (lf 62129722662989) (lf 3187075)) (node (lf 10330573015638421438472) (lf 1712335) (lf 140754200363224) (lf 10469802012)) (node (lf 3288670247) (lf 119311441666201) (lf 3244301) (lf 16644522042)) (node (lf 11363464594523139899412) (lf 123710025195735) (lf 3490121) (lf 123159664394326))) (node (node (lf 647215) (lf 48933166964805) (lf 69826572574827) (lf 10200743943)) (node (lf 14631256219) (lf 132505178546321) (lf 141304224653533) (lf 123156577386536)) (node (lf 90673421238059478307602444) (lf 6241869851) (lf 3375389) (lf 13422362691)) (node (lf 35738222026805) (lf 12986944728738332016672) (lf 3359063) (lf 16912449636))) (node (node (lf 11879587985) (lf 8560262138234951729288) (lf 13577312605488510992464) (lf 17046683655)) (node (lf 53328528793625) (lf 990910679573102740) (lf 141304359002361) (lf 11543543852)) (node (lf 35737416622125) (lf 53332555702301) (lf 3522861) (lf 13422592072)) (node (lf 68723570810925) (lf 13134568226422339960868) (lf 3539297) (lf 68723570810925)))) (node (node (node (lf 4630683653) (lf 17047175342) (lf 136355549880520) (lf 3408241)) (node (lf 117110136348821) (lf 14027432133) (lf 1007667) (lf 92369446043676)) (node (lf 29140078338053) (lf 53332287332425) (lf 3326211) (lf 139650057355316)) (node (lf 132503030800529) (lf 139103053652125) (lf 3473729) (lf 16912449615))) (node (node (lf 1155085) (lf 117111747322053) (lf 68726792429645) (lf 3416479)) (node (lf 14563877001) (lf 1712209) (lf 8389615675) (lf 138548935098396)) (node (lf 127555161366664) (lf 123709622493337) (lf 3244303) (lf 13422362688)) (node (lf 1482900) (lf 1008928926708973774) (lf 3260747) (lf 16644751446))) (node (node (lf 1695919) (lf 44535120437257) (lf 69826438324327) (lf 12482723847)) (node (lf 85837127663781805736280084) (lf 5704933395) (lf 140754468831420) (lf 16644374568)) (node (lf 1062952877965025420) (lf 14967070875) (lf 3522847) (lf 15033172035)) (node (lf 33539064504365) (lf 9445746397716005191888) (lf 3490135) (lf 16912449638))) (node (node (lf 5570256915) (lf 745551) (lf 13577312605488242360368) (lf 98966247473176)) (node (lf 35736342732817) (lf 48934106587207) (lf 141304358969569) (lf 138550008840236)) (node (lf 26941055115281) (lf 68725718556701) (lf 3375413) (lf 138551887888456)) (node (lf 103916399665309) (lf 13208400238713586106406) (lf 3457381) (lf 103916399665309)))) (node (node (node (lf 581639) (lf 1441187618913386528) (lf 7449960491) (lf 3506545)) (node (lf 116560313417877) (lf 13758931085) (lf 8523800663) (lf 10469507100)) (node (lf 10773132750418941878276) (lf 123709622509781) (lf 3482023) (lf 12482895930)) (node (lf 1080961228892078224) (lf 69825498701915) (lf 3178821) (lf 117661971955796))) (node (node (lf 9887797112474236461060) (lf 1630279) (lf 139104396091565) (lf 3539325)) (node (lf 32437673631771) (lf 62128917192777) (lf 8255266875) (lf 102265856147496)) (node (lf 32438747504683) (lf 136904298930377) (lf 3227925) (lf 14362001472)) (node (lf 3557105689) (lf 53332690051153) (lf 3211601) (lf 15033221216))) (node (node (lf 5435957261) (lf 99135754527527676485877768) (lf 110621361578709332567638062) (lf 14227767303)) (node (lf 121508719730837) (lf 46734814781461) (lf 2089087) (lf 102266124582956)) (node (lf 3288719399) (lf 68725987057755) (lf 3211559) (lf 2031683)) (node (lf 68723570860077) (lf 9445746397715736690848) (lf 3211615) (lf 139654083887216))) (node (node (lf 46732801122323) (lf 1794253) (lf 132507192074449) (lf 109961363914776)) (node (lf 53330676293649) (lf 12618104422856315822162) (lf 141304224686305) (lf 12080144436)) (node (lf 62125695672337) (lf 123709890977949) (lf 3522869) (lf 14362001487)) (node (lf 139100906021021) (lf 57731273498665) (lf 3408231) (lf 139100906021021)))) (node (node (node (lf 40134926082057) (lf 1613893) (lf 68727060930667) (lf 3424627)) (node (lf 2214797333) (lf 663631) (lf 17181909224) (lf 13892812828)) (node (lf 1384489) (lf 123709622509769) (lf 3178761) (lf 123157785346106)) (node (lf 3557187621) (lf 69825498701855) (lf 3375433) (lf 131955623329876))) (node (node (lf 253969) (lf 13826064583) (lf 131957301805228) (lf 3441023)) (node (lf 10404369013426501148690) (lf 101553310987325458780586000) (lf 1711436586065690684) (lf 11274936360)) (node (lf 59926403964941) (lf 9150593986187843240136) (lf 3195163) (lf 16107044928)) (node (lf 11585104750433446281258) (lf 53332287299617) (lf 3424597) (lf 139653010145376))) (node (node (lf 9731940489) (lf 128107668906181) (lf 1974385) (lf 835591)) (node (lf 1288081172622204954) (lf 12544200348022960848916) (lf 1720444884832075870) (lf 13892943916)) (node (lf 7449468967) (lf 53332555767885) (lf 3326247) (lf 13893173320)) (node (lf 68723839311925) (lf 1603340847951945764) (lf 3440993) (lf 68723839311925))) (node (node (lf 46732801155093) (lf 6241787981) (lf 8892402629997261095088) (lf 117657945423896)) (node (lf 123705863938193) (lf 122060287959238) (lf 1157564758855909600) (lf 116560312827956)) (node (lf 91880723694654925561987088) (lf 139103322218709) (lf 3326265) (lf 819279)) (node (lf 139100905906333) (lf 62129454227529) (lf 3539303) (lf 139100905906333))))) (node (node (node (node (lf 2483101701) (lf 2089147) (lf 136905372803241) (lf 3285391)) (node (lf 99516339658901) (lf 5167947789) (lf 974931) (lf 16644243480)) (node (lf 55528357437477) (lf 53332287348809) (lf 3252619) (lf 131953475846196)) (node (lf 97318390276241) (lf 139103053717709) (lf 3375425) (lf 16107823216))) (node (node (lf 110512261177481) (lf 55531042086981) (lf 62129722662957) (lf 3219847)) (node (lf 10268876937) (lf 1695943) (lf 8523849851) (lf 10469818396)) (node (lf 3288670245) (lf 136903762043033) (lf 3326221) (lf 138550948364346)) (node (lf 12617949332) (lf 140202833862875) (lf 3162443) (lf 14362116182))) (node (node (lf 9961593105864873607174) (lf 57729259987013) (lf 69826572574823) (lf 10469212167)) (node (lf 1286173) (lf 132506252353681) (lf 141304224522429) (lf 11275108392)) (node (lf 130304812916909) (lf 6376087579) (lf 3391773) (lf 1695811)) (node (lf 35738222026797) (lf 12986944727638820388896) (lf 3408215) (lf 17046683748))) (node (node (lf 14027071633) (lf 8560262142083443769480) (lf 13577312605488510992432) (lf 85772107743256)) (node (lf 53330676293663) (lf 120960776315028) (lf 141304359002353) (lf 11543560236)) (node (lf 62125695688749) (lf 68725987057693) (lf 3178801) (lf 13422608456)) (node (lf 68723570810909) (lf 65428391780423) (lf 3375461) (lf 68723570810909)))) (node (node (node (lf 4630814725) (lf 4362575921) (lf 136355549880488) (lf 3441009)) (node (lf 98966516727957) (lf 15906513101) (lf 679987) (lf 94568469331996)) (node (lf 55528894341157) (lf 53332287332377) (lf 3350935) (lf 12482773050)) (node (lf 797232803100295312) (lf 9298167940976811278492) (lf 3506497) (lf 16913129596))) (node (node (lf 24740957921293) (lf 13691846853) (lf 68726792429613) (lf 3441021)) (node (lf 119307280490633) (lf 53331750395977) (lf 8523833451) (lf 139648446742556)) (node (lf 15570641032) (lf 136903762026697) (lf 3260687) (lf 647232)) (node (lf 12617949332) (lf 1144037465621479630) (lf 3293515) (lf 138552827412566))) (node (node (lf 13825851536) (lf 99135754527527676485877828) (lf 69826438324271) (lf 524295)) (node (lf 85837127663781805736230924) (lf 6107619411) (lf 140754468700348) (lf 138549740404776)) (node (lf 129754989961356) (lf 122060556427418) (lf 3211553) (lf 819267)) (node (lf 33539064504349) (lf 8302034753247350751392) (lf 3539287) (lf 17046683750))) (node (node (lf 1220629) (lf 876623) (lf 13577312604388730732592) (lf 102264782405656)) (node (lf 53328528777233) (lf 52232775721031) (lf 141304358904033) (lf 139649520484396)) (node (lf 62125695672361) (lf 105180088500219139439820828) (lf 3424565) (lf 139651399532616)) (node (lf 139100906021045) (lf 1908841) (lf 3506533) (lf 139100906021045)))) (node (node (node (lf 1122313) (lf 565315) (lf 13355992209000642732074) (lf 3539313)) (node (lf 1761433) (lf 15906611405) (lf 7986798679) (lf 10469531676)) (node (lf 10773348923201055662084) (lf 119311441764553) (lf 3514795) (lf 13893058618)) (node (lf 3959857203) (lf 53332690034719) (lf 3227973) (lf 123159530176596))) (node (node (lf 9887797121270329483268) (lf 56630687899719) (lf 132507057627309) (lf 3359103)) (node (lf 32437539397651) (lf 53331750363153) (lf 8255135803) (lf 11274813480)) (node (lf 58827831877675) (lf 123709622395033) (lf 3408153) (lf 15033172032)) (node (lf 4362412057) (lf 53332690051105) (lf 3342673) (lf 131956428636256))) (node (node (lf 5435957257) (lf 99135754527527676485861384) (lf 110621361574202983892762670) (lf 14362001415)) (node (lf 8117288054694580748428) (lf 12544200349672429731908) (lf 14093884496544902529118) (lf 11543248940)) (node (lf 7449485359) (lf 53332555816989) (lf 3227943) (lf 16912449603)) (node (lf 68723570860061) (lf 9445746396616225063072) (lf 3318163) (lf 16913465468))) (node (node (lf 29139004497941) (lf 1794255) (lf 132507192074417) (lf 10201194520)) (node (lf 87046200935750735069642768) (lf 12618104419557713788998) (lf 141303956250849) (lf 109963242962996)) (node (lf 35737416572945) (lf 139103053766869) (lf 3211577) (lf 14362992726)) (node (lf 103915996946589) (lf 62129454243913) (lf 3424615) (lf 103915996946589)))) (node (node (node (lf 79790579942186610048679940) (lf 46734412161093) (lf 68726792478821) (lf 3539315)) (node (lf 1677893641) (lf 647239) (lf 17181909208) (lf 116558702215196)) (node (lf 26940786663461) (lf 136904298930391) (lf 3227913) (lf 12483067962)) (node (lf 29140480991253) (lf 69825364451415) (lf 3408201) (lf 16644735060))) (node (node (lf 647185) (lf 14362984647) (lf 138554371571884) (lf 3473791)) (node (lf 120409073885339) (lf 101553901283135817486237712) (lf 1711436586065559612) (lf 13892911144)) (node (lf 26941055082509) (lf 8265118743802991411352) (lf 3244315) (lf 2031680)) (node (lf 11585104750433446281242) (lf 12986944728738600517712) (lf 3473749) (lf 835684))) (node (node (lf 11879456909) (lf 128106595131529) (lf 62129856946257) (lf 16107044871)) (node (lf 1318945) (lf 12544200349672429617172) (lf 1720444884563640414) (lf 116559775957036)) (node (lf 1450159) (lf 68725987057749) (lf 3195179) (lf 116561655005256)) (node (lf 35738221912093) (lf 13134568226422339960868) (lf 3473761) (lf 35738221912093))) (node (node (lf 46731190509573) (lf 7315529805) (lf 9445818464107209818288) (lf 123155503644696)) (node (lf 123705863905425) (lf 1777753) (lf 3162371) (lf 117659824472116)) (node (lf 91882494582086001678942224) (lf 123709890928797) (lf 3359035) (lf 1695844)) (node (lf 851282596235411612) (lf 62129454227497) (lf 3359083) (lf 851282596235411612))))) (node (node (node (node (lf 1409392645) (lf 17114292399) (lf 132506789159081) (lf 3309935)) (node (lf 117108525703317) (lf 7315628109) (lf 974899) (lf 138548666662936)) (node (lf 55528894308389) (lf 53332287348761) (lf 3285391) (lf 16644472884)) (node (lf 132503030833321) (lf 121510330736797) (lf 3408193) (lf 2031695))) (node (node (lf 110512261243017) (lf 55531042021381) (lf 68727060930637) (lf 3375485)) (node (lf 14563877013) (lf 1827023) (lf 8389615723) (lf 131951865233436)) (node (lf 11812544648) (lf 123709622493385) (lf 3162383) (lf 139650460008506)) (node (lf 1540277) (lf 140202833862871) (lf 3195211) (lf 14362132566))) (node (node (lf 1433745) (lf 44535120453641) (lf 62129856897071) (lf 11274616839)) (node (lf 51129237069845) (lf 5839167571) (lf 139104127525053) (lf 11275124776)) (node (lf 103365905588364) (lf 14967087323) (lf 3440925) (lf 14227767363)) (node (lf 35738222026781) (lf 123710025212121) (lf 3424599) (lf 16107044966))) (node (node (lf 14027202705) (lf 8560262142083443753096) (lf 111225344864161882050265136) (lf 92369177608216)) (node (lf 35736342732825) (lf 118761551593620) (lf 141304359002337) (lf 131952938975276)) (node (lf 62126769446959) (lf 68725718556749) (lf 3211569) (lf 131954818023496)) (node (lf 68723570745373) (lf 13208400242012188368966) (lf 3391845) (lf 68723570745373)))) (node (node (node (lf 73735) (lf 4362575905) (lf 131957033337000) (lf 3457393)) (node (lf 116558702772373) (lf 14832738501) (lf 1666398940255895602) (lf 98966515908636)) (node (lf 55528357404677) (lf 48933972287513) (lf 3416479) (lf 12482797626)) (node (lf 1080961229026328744) (lf 1826911) (lf 3522881) (lf 17046683727))) (node (node (lf 24740957888517) (lf 14228717765) (lf 59930162339885) (lf 3473789)) (node (lf 972865490711117960) (lf 62127843418185) (lf 8523833435) (lf 94569274638376)) (node (lf 127555161366664) (lf 119311307448473) (lf 3293455) (lf 1695808)) (node (lf 4362510377) (lf 1144037465621446862) (lf 3342667) (lf 139652339056726))) (node (node (lf 1187857) (lf 99135754491495030974873608) (lf 69826438291503) (lf 13422362631)) (node (lf 86322065875085) (lf 5839151123) (lf 1153060608667254972) (lf 139649252048936)) (node (lf 1433647) (lf 1810525) (lf 3178789) (lf 835651)) (node (lf 68723570860085) (lf 9445746397716005191840) (lf 3277149) (lf 16644964464))) (node (node (lf 46730922074131) (lf 12175328519692063703106) (lf 132507192107241) (lf 10201071640)) (node (lf 53330676293661) (lf 65427317907527) (lf 141304224751857) (lf 102266661453876)) (node (lf 35737416605713) (lf 123709890978005) (lf 3473717) (lf 14227767375)) (node (lf 103916399599773) (lf 62129454243941) (lf 3539301) (lf 103916399599773)))) (node (node (node (lf 40133852209157) (lf 581699) (lf 1941613) (lf 3359091)) (node (lf 1753240) (lf 15906480269) (lf 141303956185305) (lf 109961632350236)) (node (lf 56628003282983) (lf 136903762043093) (lf 3547567) (lf 116560715481146)) (node (lf 3959840787) (lf 69825498701911) (lf 3211591) (lf 14227898452))) (node (node (lf 95118293082253) (lf 98530627489893313900199942) (lf 139104127393965) (lf 3383707)) (node (lf 50031738724379) (lf 62127843385361) (lf 2072701) (lf 11274838056)) (node (lf 1342130966160048171) (lf 136904298930329) (lf 3424537) (lf 819264)) (node (lf 171527303921688) (lf 53332690018385) (lf 3375445) (lf 16644833376))) (node (node (lf 5436088337) (lf 114912455614661) (lf 140203907735727) (lf 15033171975)) (node (lf 8117414157133615890572) (lf 12544200349672429731860) (lf 1720444884832141422) (lf 109962706092076)) (node (lf 3154468903) (lf 68725718605909) (lf 3260711) (lf 17046683715)) (node (lf 35738221977645) (lf 59930162274341) (lf 3375457) (lf 17047683198))) (node (node (lf 46731190542357) (lf 14631420108) (lf 141303419347177) (lf 13892780056)) (node (lf 88521223381137) (lf 12618104422856315822150) (lf 1157564759124410592) (lf 12080242740)) (node (lf 62126769446953) (lf 139103053766813) (lf 3277113) (lf 15033172047)) (node (lf 139100905971885) (lf 62129454243881) (lf 3457383) (lf 139100905971885)))) (node (node (node (lf 79791760605864921497911300) (lf 55530505183301) (lf 59930565189677) (lf 3252619)) (node (lf 2214797321) (lf 778319) (lf 16712007896) (lf 117658213859356)) (node (lf 2751782949) (lf 123709622509721) (lf 3326217) (lf 12483084346)) (node (lf 4094074917) (lf 69825364418591) (lf 3424585) (lf 138552693194836))) (node (node (lf 385031) (lf 1646665) (lf 1957999) (lf 3506559)) (node (lf 12483526811) (lf 132506252353737) (lf 14020088513050138345532) (lf 116559507521576)) (node (lf 59926403915789) (lf 1794139) (lf 3277083) (lf 16912449600)) (node (lf 12617998490) (lf 12986944728738600517664) (lf 3490133) (lf 16107044964))) (node (node (lf 10805715081) (lf 7969930299079227113608) (lf 62129856716849) (lf 2031623)) (node (lf 18144022470681) (lf 121510599237781) (lf 17249067231) (lf 117659287601196)) (node (lf 1958063) (lf 53332555767837) (lf 3309867) (lf 117661166649416)) (node (lf 68723839311917) (lf 1603338648727093284) (lf 3490145) (lf 68723839311917))) (node (node (lf 46732801187861) (lf 5436448781) (lf 9445818464106941382832) (lf 10201366552)) (node (lf 123156108116120) (lf 53332287348821) (lf 3187075) (lf 123157382692916)) (node (lf 97318524526761) (lf 139103322218701) (lf 3391803) (lf 835663)) (node (lf 1135011022429913260) (lf 57731139051561) (lf 3457387) (lf 1135011022429913260))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8e15883630789 0x1f6e1bb838b04ed 0x1c7438b822105a9 0x3ec02647dd8e22) (w 0x1f860f7814a8fbf 0x159629386230ac9 0x15b23f1c4ab0975 0xdec26447e58a22)) (q (w 0x140c30f85a88fcf 0x6b23f4c00304de 0xdfc13b47eb80da 0x18ac2dc47ed86e2) (w 0x7f610281fc8fdf 0x1fc61ba838504ed 0x126a2c7c5170b1d 0x17aa3f9c76907da))) (q (q (w 0x1fde2b787f58c22 0x141428147f987b6 0x148c282c0030a07 0x3340658035016a) (w 0x3bc3fec04f0ff7 0x1cac388804d0272 0x1d0c327820503fa 0x89c34b81c10eb6)) (q (w 0x17ac1ed83df0506 0x15bc28885130a8e 0x1bd403f81070ada 0x81438841fd8d2e) (w 0x1fc0fe81a3032a 0x41c34b87610eba 0xd3c3ed87ed0fe2 0x13243b186b90382)))) (q (q (q (w 0x126c23784050996 0x115c3ad86f50ed2 0x1a20fec7f309c2 0xac33980ab0152) (w 0x14442a380cd036a 0xbf424682d70b76 0x140431285288507 0x2d40598003008a)) (q (w 0x144e06680cb005e 0xb1c33980950ebd 0x14442dd82d7036a 0x193c08b85130a8e) (w 0x6ea2b6c7590e86 0xb5c1ed813b0912 0x16dc2f2857f019a 0x17cc28c850f0a86))) (q (q (w 0x6d4339413b8be2 0xfa424a875f064a 0xbf4141856d0276 0x126c24e847308ea) (w 0x1da4082804f087e 0x101424d413b81de 0x4ec35c87690507 0x11d603681aa8277)) (q (w 0x1d741a787650276 0x1c440fb86d70fe2 0x1fb43b0872b03da 0x1d8c3ad87db0d2e) (w 0x132c3ad8457009a 0x15b631b85f08a87 0x1fac09d457f8bca 0x1d6c1028711009a))))) (q (q (q (q (w 0x1cac3b1876508ae 0x150c21984c70dae 0x1d843ed8697069e 0x1d6c3f8875d0fda) (w 0x1b5c0ee872a8277 0x4ec0e084cb0866 0x4ee3ad87db0d2e 0x9dc2a1c0bf0699)) (q (w 0x133421881f903da 0x1d6c0fe813b0992 0x49a09dc7f309c2 0x1fae0c581fd8042) (w 0xf423f6c0890355 0xcc424e47f1858a 0x1d8407e87f08fff 0xd3c3ff875d06ba))) (q (q (w 0x6d414186b89003 0x2004402c6731007 0x201e31586289003 0x6d435c48098b0e) (w 0x203631585869017 0x203e07e833707a5 0x18b228ac5150b7d 0x203c40248118fca)) (q (w 0x1d7a402c72b058a 0x125424e880f864a 0x101435c812307d2 0x205604281aa9027) (w 0x84c37a80ef0d2e 0x200c3398813035e 0x161c24d84050d72 0x18a428c850f0be2)))) (q (q (q (w 0x20143b084bd0c4e 0x12ac0e487691002 0x8143958711009a 0x1d943ad8457087e) (w 0x4ee09d876b09c2 0x14c222bc365077d 0x1664286c0450a1a 0x14c60f581ac8a33)) (q (w 0x146a400c08b0359 0x11400f85270c46 0x200e30b848e803f 0x189a402c36b0979) (w 0x12f430b88138c6e 0x1fcc09d4817891e 0x15ce28b85728277 0x132a3f9c6370b09))) (q (q (w 0x206e0e08819882e 0x18ec40ec6210b8d 0xefa410c2f3103f 0x11142324823872e) (w 0x209e2f883e8904b 0x20a62fa86210c75 0x84a415c6370c69 0x3bc1df482d81de)) (q (w 0x18842fa482f86be 0x18d63f986348beb 0x13543f9c82b0c11 0x201c305483188ca) (w 0x20d631585d89067 0x20de1df86298c52 0x177a41cc331093d 0x20ee2c685df8bc2)))))) (q (q (q (q (q (w 0xb9241ec3890999 0x86c173483f86fa 0x14a431285a69083 0x25a421c04504de) (w 0x211e24e8845862e 0x25a424c6370c11 0xc5c24e484b85d2 0x213e41585d6909b)) (q (w 0x155a428c6350425 0xc8c3d545578c0a 0x13ac3ce43238672 0x17a2429c7950f42) (w 0xf742b085e98c42 0xcbc3ce45618286 0x13c425148558672 0x216615f826490af))) (q (q (w 0x128a42dc2c7091d 0x18942ae44a38672 0x203640685e68abb 0xf1441ac8350b71) (w 0x14ee312853a90bb 0x33242fc2c705b1 0x176a430c1e506ca 0xa2c11845118a22)) (q (w 0x127a145c26504c6 0x10cc26548638672 0x219e204849e90cb 0x10b42b048698672) (w 0x21ae31585e68ac3 0x11b41f1886d8c16 0x152628b854890df 0x21c615182a504c9)))) (q (q (q (w 0x18c2439c15d0099 0x18442de48758bc2 0xcb424f48778bd6 0x21ee308862e90f3) (w 0x12f243ec4890979 0x10b425d487f8956 0x7dc0d34881894a 0x221619b88569107)) (q (w 0x1322443c8830cd1 0x8c4444c291051e 0x4c60c381309117 0x1202446c1c1034d) (w 0x1322447c1870866 0x1512448c417069e 0x220c35745458c56 0x75c0ed86ea9127))) (q (q (w 0x225e0ed8686912b 0x17c244cc4e30931 0xd741e248499092 0x2276203812e9137) (w 0xf5244fc82b0c4d 0xb921eac2bf066a 0xd0c1e048a18712 0x5740934343868a)) (q (w 0x22960fc81a69147 0x1332453c08b0355 0xe0c26648a983f2 0x22b620484a29157) (w 0x132457c0850351 0xe5c26c48b182fe 0x22d604388a09167 0xb6245bc4070259))))) (q (q (q (q (w 0x6a22dcc50f0b72 0x71439248b983f2 0x22f627184cc9177 0x9dc45fc0bd037d) (w 0x230e20b84c89183 0x9ba462c2030099 0x21b423648c78b4e 0x232e0d3866a9193)) (q (w 0x22e2466c44508c5 0x18842dd48b9810a 0x84a467c62d0b77 0x41c3e048d19012) (w 0x122c26c48d38e0e 0x12c40dd48d5890e 0x137424184da91af 0x94402a824c89b7))) (q (q (w 0x137616382f280ab 0x46246cc34b0759 0x129425d48db8242 0x5e415c846c91bb) (w 0x11141cb84da91bf 0x13fc2d2826e91c3 0x238e218827689ff 0x15f2472c1830099)) (q (w 0xe8c17d48139026 0xe8e1d183ca91cf 0x170a474c3490181 0x188c29045c38c6e) (w 0xae413780330b4a 0x179c1ed45a58562 0x136444f84bc8bcf 0x124c252839706ba)))) (q (q (q (w 0x23b61f683d891d7 0x141e13785070b55 0xcdc24e45ab8b9e 0x23be192849c8b9f) (w 0x217a478c22105b9 0xc2c47848f38442 0x23d621283da91e3 0x1fc47bc35f11e1)) (q (w 0x23ee192849e91f3 0x23f611083fb07c5 0x216c2db86370c2d 0x185e163849505b2) (w 0x9ba42dc85d11e1 0x21dc16c45a98b52 0x240615983c491ff 0xa0a481c4f10f75))) (q (q (w 0x143c2f3490589de 0x179e2c782128a1f 0x1142d886230a4d 0x242619c849c920f) (w 0x68a485c0390299 0x2240d447f78fee 0x243e11a83e6921b 0x1d02294c5290089)) (q (w 0x145c29c49118362 0x14de31085368a2f 0x17aa29cc4210975 0x10fc23e45eb90f6) (w 0x3a41e2487b87ce 0x24562f583d89227 0x159402249178976 0x246611a83ea8acb))))))) (q (q (q (q (q (q (w 0x12ec48dc83308d9 0x247e18e849c923b 0x12fc490c8cf05ad 0x24960fa81a69247) (w 0xb5a493c22107b1 0xccc25049298912 0xd7416b492b8806 0x24be22087e8925b)) (q (w 0xce4204802704c5 0x24c643b83d884c7 0xb1c180822105b2 0x24d62f583da9267) (w 0xa249bc015024d 0x7243f1425d84ba 0x24ee0e7887e9273 0x24b449ec8cf0979))) (q (q (w 0x250615a8252927f 0x127a4a1c3750699 0x100c27c494587da 0x252624f8947893a) (w 0x12f22d7c5af04dd 0x2536255894b86ca 0x171a4a7c56d0c4d 0x171e1df85118a22)) (q (w 0x93417885c30b35 0x254e1fa823512a3 0xce4204802704cd 0x147630f851c92ab) (w 0xa2cac61f0b29 0x35a27ec62309fa 0x13624abc03701ee 0x18b425c4959894a)))) (q (q (q (w 0xb341c882f092b7 0x6540e781a292bb 0x258608687b092bf 0x1efa4b1c2b308d9) (w 0xbd24b2c42d0852 0x21d42604967858e 0x43433f45bf8b7e 0x25a604a873290eb)) (q (w 0x135a4b5c2090099 0x2543d3496d888a 0x25c61a382fa92df 0xb524b9c0950f51) (w 0xb5a122c2f5048a 0xb4c1ef4975858e 0x209e31b882685a7 0x1c6c39383970e31))) (q (q (w 0x14b6302852c92ef 0x12f2302c4ff0b25 0xa8c1e94979894a 0x904178497b854e) (w 0xb4c16a4241877a 0xe7c1ce884292fb 0x1f8601b87e092ff 0x23140f78037028d)) (q (w 0x260e21087369303 0x4a24c2c1070f7d 0x17c41f34987880e 0x248425e45f18c6e) (w 0x262e1c782fa9313 0x1894301498d89aa 0x114613784510b4e 0x14f21e6c2c10799))))) (q (q (q (q (w 0x20405c80030a06 0x6240c0804c8a07 0x62631b88028303 0x15f229ec06310e5) (w 0x16442c0457d8c6e 0xa2d3c1bd0b03 0x14b402245018a02 0x200e08386a28a5b)) (q (w 0xfa2439c9290979 0x2543d7498f888a 0x236615388d89323 0xeba068c0d111d1) (w 0xa9c1d543af854e 0xeb615383ac8757 0x24aa22cc2a908b1 0xa6c15d492b89ea))) (q (q (w 0x8de00982368577 0x7211cc0130471 0x854114401d801e 0xe8614f83a08453) (w 0xaf222ac2a108a9 0xa8422942bd8536 0x466008811888a7 0x7a46dc00f11b5)) (q (w 0xa84228400f801e 0x114614d85a4803f 0x9022d2c49512a5 0x7442894241860a) (w 0x142e28580028a27 0x112001c5090005 0x149c02245098a56 0x11629780448a4f)))) (q (q (q (w 0x9ba06dc54b01b5 0x17fc20a426f8b5a 0x10562fe84148a57 0x123a297c619091d) (w 0x1874247454b8c36 0x105631b8414891f 0x17da2d0c6110b41 0x184430745ad8c22)) (q (w 0x14ae308852a8bef 0x172a2d1c5e10b45 0x18ac29745cb8bc2 0x167e310859e8a5f) (w 0x158a2a5c6210a95 0x164406d45638b22 0x164631185d081b7 0x149a2e8c6230c01))) (q (q (w 0x189428045278c46 0x178631288c68a03 0x1552299c61f0a65 0x175400145558c3e) (w 0x1162ea80448007 0x147a137c5d504dd 0x160c292451f8b06 0x15062c185408a4b)) (q (w 0x15ea2adc5830ab5 0x160c285457b8b06 0x8de10b82368a17 0x8da11cc2170471) (w 0xa7411c4237853a 0x8ee152823a8473 0x45211ec2a50479 0x14142a785a90856)))))) (q (q (q (q (q (w 0xe5c4ac411589fa 0x160e401868a8a9f 0x1b221a4c349037d 0x49a2eac6c50842) (w 0x17fe01085fd830a 0x22c2300c203009a 0x106c421460f830a 0x3bc065461182ce)) (q (w 0x5c4236461986ca 0x187608288f48c37 0x8e614e85190471 0x1cda30fc16d08d9) (w 0x4141ed4621884a 0x189627887348c47 0x11b2315c82b09ad 0x157c09b4637882e))) (q (q (w 0xac4421455f8006 0x22c619084989007 0x1332463c42511f9 0x138c3a048f583ee) (w 0x264e16582d692a7 0x5ae0b5802d0285 0x26561c9839b1085 0x18ea4cbc433099d)) (q (w 0xd6c4ca49998b3e 0x267611083de9337 0x25b24cfc59f0c19 0x124c459496d8922) (w 0x20ac4b686809167 0x268e21288869343 0x18f42fb84650cfe 0x1a2422283f712da)))) (q (q (q (w 0x1a04337868302ee 0x1a2425884ef09c6 0x19a24d2c66d09c6 0x105c21284cf03ee) (w 0x269e0828886899f 0x26a60b688f50cd1 0x26ae30985df0789 0x19a433281691059)) (q (w 0x13340e081f703f2 0x17bc2c7866f0cd6 0x19fc11089a707be 0xc74190867d0ce6) (w 0x19ac24d83ed093a 0x7e44168664935b 0x17bc2c784cd0382 0x26a426789a707b6))) (q (q (w 0xcf420186830cfe 0x126c1f6849d0762 0xe3c15583d0899f 0x170c2d182f1049a) (w 0x269c1ef85e50bda 0x19fc24a82350442 0x19f419986730d02 0xfb424e82fd099e)) (q (w 0x19bc33d82c70936 0x133e33589a5135a 0x25b24d2c1af0cdd 0xd6c2d746358c6a) (w 0xacc43749a786a2 0xbc2437c16d084a 0x133a4d4c4d5103e 0x12c44b644cf934a))))) (q (q (q (q (w 0x26b625888b2934b 0xb5a4d7c1b5099d 0x26c6186807706be 0x11aa4d9c5df0c25) (w 0xeb417d49b59356 0x26e64368464936f 0x26ee082842507b6 0x69c0fb86d502da)) (q (w 0x1ce422283f70e6e 0x26f64d786f112a6 0x1cea4dfc1b50e19 0x133c27789bd036a) (w 0x3c407386a0937b 0x270e37c82769383 0x28a4e2c8c308d9 0xacc1e285e30a2e))) (q (q (w 0x1cac074835f0036 0xbf418e83210e6a 0x21dc1ed49c780ee 0x1cdc08289b11393) (w 0xb1c1f687350c42 0x23fc47e49cb8e66 0x188439b81050442 0xb1c4e583330e56)) (q (w 0x127417e849b0e66 0x1a4c03b88f50daa 0x7e434989c703f2 0x26bc267849d099a) (w 0x23fe08289c88c43 0x26f44d786210de1 0x16f43fa83de8c43 0xd7c4788221138f)))) (q (q (q (w 0xc7419087350e56 0x272e435859c9393 0x6c110825107be 0x100c399872b046a) (w 0x1cdc39c81051392 0x1cec36a869300ee 0xbf41f684cd03f2 0x26bc47a849d0936)) (q (w 0x21ac1ef48f5899e 0x272627f85b0935f 0x1bc24e6c3f307b5 0x188447a89cf836a) (w 0x1332310c4cf137a 0x116c20748f583f6 0x1cd418e8732937b 0x274e397827693a3))) (q (q (w 0xcc09a84ff0a41 0x18824eac1430282 0x1cc2267c4cf0366 0x18141144621836a) (w 0x133c31086788c0b 0x18863f98464899f 0x1a123f9c445134a 0x124c3d549d7836a)) (q (w 0xfdc222883093b3 0x276e4eb873c9063 0x2776221841908c9 0x277e164835105ad) (w 0x13524f0c41907b5 0x276a4f1c4450922 0xccc24e44cf899e 0x279621286ea93b7)))))))) (q (q (q (q (q (q (q (w 0x216a4f3c1b50e7d 0xacc4da485b8566 0x6aa4dac0e906be 0x279c34349e9811e) (w 0x88436244cf899e 0x4441ef49eb85b2 0x27be46183d893db 0x27c633381b10d69)) (q (w 0x26b41cb84931041 0x53c08c49f3858e 0x8dc2cc855b0416 0x18f42d683e707d2) (w 0xfbc4d284450922 0x1b3c11f86c70d8a 0xe6c11c414f8d66 0x9341e1817902ce))) (q (q (w 0x16842ec89a50426 0x16f43f7882b0b1e 0xfec16c85b70b82 0x8e22ccc2b30442) (w 0x9340ac80d90032 0x6f426c84d704aa 0x15f4415859f11ae 0x123425885850b12)) (q (w 0x5c44494239890a 0x3c432382390426 0xfec11082b3061a 0x59c208899a8473) (w 0x23c41ec83c302f2 0x21ac2ef821311ae 0x18fc2c785810fde 0x8e44d286410c72)))) (q (q (q (w 0x191c35d822107f6 0xacc18680f10d6e 0x7e43454239891a 0x104603680770352) (w 0x191c36282390b31 0xc344f9888d0822 0x1b0c27186cf01e2 0x53c35c86b509e2)) (q (w 0x1b0c367830d13e6 0x53e35984f109c6 0x26c411cc5e70b81 0x7e4357868b02e2) (w 0xb1c07884cd03ee 0xc8419986c10d86 0x27122ccc88d093a 0x1a2c0b8835f1356))) (q (q (w 0x13340fb81f90d5e 0x1afc33380f10566 0x224e35c82fd07da 0x1abc0b8823913d5) (w 0x1b0416384cd03ee 0x1ae444986c3063a 0x199c35f84110b32 0x223424e82fd0936)) (q (w 0x1a2c07389f10d62 0x199c0a786b51152 0x53e4f886b10d7e 0x1b0418e835f0d85) (w 0xbf416c82dd058e 0x16f43fa89ee8b33 0x69c0fc868b0b32 0x100c35c86c50442))))) (q (q (q (q (w 0x13bc24d849d07da 0x1ac4208814f0d92 0x53e35f866713e2 0x104631e85ad07cd) (w 0x1b2a2ccc6bd04ed 0x53e26786cd029e 0x224e258844909ad 0x13524cdc2190311)) (q (w 0xb624d5c2a1053e 0xf124e2c219042a 0xa7c1e149eb84f2 0x9e416e49ef8536) (w 0xa8423549f384f6 0x7040d649f58536 0x27e60fc869293ef 0x1a024fdc351077d))) (q (q (w 0x41c1ed49fd934a 0x28064fc81a893ff 0x9da501c38f09c1 0x281621984370f0a) (w 0x281e4e984310e75 0x9da504c77104ed 0x241c15d4a0b8f1a 0xb2c03782d8920f)) (q (w 0x10641eb85af0a16 0x170c17a4a0d8846 0x284622083e6941f 0x1dec3a686591085) (w 0x285621087969427 0x285e14d82a108c5 0xef250cc5b10575 0x12e250dc29b053e)))) (q (q (q (w 0x94a50ec367084e 0x16ac1b64a1f8036 0x1a840fa86e086db 0x19743a888428b57) (w 0x113622684d69443 0x288e0e481cf0de1 0x19fa512c4210e01 0x4241ef4a278842)) (q (w 0x108438e4a29844e 0x191434a88429457 0x12ac0ea88048d2b 0x289651284b8945b) (w 0xb52517c2cb05b1 0xb72518c62d0b76 0x12f2519c62d0b76 0xc344964a35900e))) (q (q (w 0x119408e83e8946f 0x18b251cc4450922 0xacc25c82550b3e 0x37c0654a3b86ba) (w 0xc0c4ba40df8166 0xd7451984b8947b 0xc0c42f4a3f861a 0xd5c51884bc90bf)) (q (w 0xffc1ec4a418592 0xc7424c4a438442 0x291e2168622948b 0x1dc1b58a331459) (w 0x16bc084850a9467 0x10ac20e82cb05a6 0x23c45218a4105aa 0x17a42dd822107fe)))))) (q (q (q (q (q (w 0xc2c1ae84bd0c5a 0x12ec419846285a7 0x124c1cb84d48a17 0x1fd431784ba9487) (w 0x292e523842d1493 0x1bba526c43f07cd 0x293e0e081db034e 0x294638e84210981)) (q (w 0x2374529c83308c9 0x17dc51c83da94ab 0x18b4317856d0bd2 0x1c7c21084b90c4e) (w 0x28e625283ed0e3a 0x295e421839909b9 0x296616682cf0fd1 0xb8252dc41f0c45))) (q (q (w 0x279c3664a5d845a 0x146628c823694bf 0x165a497c92f07cd 0x8de49782370a02) (w 0xfa41f381170a31 0x1dac2048a5e8a33 0x3a4186807710b6 0x165e3e187b906be)) (q (w 0x1f44497c40514bd 0x69c38445978b2e 0x298610d825e94bf 0x298e0e081d914bd) (w 0x210a532c1e9034d 0xda420c81bd0166 0x59c0bc848d0682 0x84c16c82dd07b2)))) (q (q (q (w 0x163c2c087ef10d6 0x269425886410c72 0x19845318a650e4a 0xf621a0c78b0eaa) (w 0x1bac21281711372 0x11140d887090682 0x13ac39f87d901ce 0x1f442cb807707da)) (q (w 0x8843e5830f125e 0x1b34204876b0f86 0x1174126434193ce 0x16f42b685a107ce) (w 0x8d4499885f0b6e 0xda6110830f092a 0xd041b4891f0f59 0x10243b587cb0f86))) (q (q (w 0x24bc3e889e70d9a 0xd061f680770b2e 0xf8a0c5c18b11c9 0x8841ff88f110ee) (w 0x270c0d7859888bb 0x2396275891e8b2f 0x1b52497c31705f5 0x74c34989c3924a)) (q (w 0x279e38681d51446 0x288e44681c30e11 0x10a410988090975 0x2484516480982e2) (w 0x162a490c07706d6 0x162e109846d0bee 0x1bba527c1c9149d 0x18b2531c1db0392))))) (q (q (q (q (w 0xcbc1734a678a96 0x293652684e094d3 0x22241164a6b8ada 0xb94147822c9113) (w 0x29b62d085dc851f 0x1272537c4e30939 0x29ce0d48a71898a 0x26ce1e289b308d9)) (q (w 0x4b419680610051 0x23a53ac49f0252 0x3bc4d94a77914a 0x26ce1af82b30616) (w 0x1f7253cc3290939 0xb1c16887110602 0x29f6278849a94f7 0x1acc1b484050e41))) (q (q (w 0x1a4403b81b50e3e 0x1c641f6871d0706 0x132438884f1123e 0x127419b83330cda) (w 0x29fe3868a7d09e2 0x13c453f87e70e2d 0x2a062788a7894ff 0xf64541ca0f0bc9)) (q (w 0x8d424a82c70442 0x21dc16a4a858602 0x1c42544c3d9150f 0x1c7438f8a8513b6) (w 0x247c38c8a810e2e 0x29fc20b84f107da 0x116242bc8571517 0xfc45424a8d82be)))) (q (q (q (w 0xccc388871d150b 0x1c6453f841710ae 0x1c7c2788a8b148a 0x1c5c194849890af) (w 0x215e2788a8b10ae 0x1aca522c4f10939 0x2a1438f4a7f8366 0x2a3e1bb82769517)) (q (w 0x29ea548c7ef0b89 0x41c1ef4a938fde 0x2a5e2f48926952b 0x18ec17884891485) (w 0xf9c2fc85f50b96 0x2a6e21f84e09533 0xfaa54ec7ef0fb9 0x16b41ef82510242))) (q (q (w 0x17142e4886b0b42 0x29fe2028a7e8243 0xf9a54fc23f081d 0xcb424e48499092) (w 0x6d43ff866c9543 0x41447e8aa38e2e 0x11b4305886b0e3a 0x24243364aa58566)) (q (w 0x1c42553c70d036a 0x215c38d8aa7154a 0x1bba552c70d02ee 0xd3c5494aa79106) (w 0x1a4423688f50c16 0x1c4438c89b30566 0x1ffc19c83250e2e 0x1b4c4df866d093a))))))) (q (q (q (q (q (q (w 0x5dc42b871b154a 0x1fbc16b48f58e1a 0x1b4c212871c9527 0x6bc37784cb03ee) (w 0x23d638688f5082e 0x23d647a83fd0e39 0x11aa552c42508c9 0x126a554c2b30802)) (q (w 0x23d43598aab8812 0x2ab6424846a91eb 0xeaa557c1b10e19 0x132424e8347064a) (w 0x10fc222872709c2 0x243a558c71f10ae 0x12741928719092a 0x11ac304856d0e3e))) (q (q (w 0x1c5c493871c9567 0x11b430587ff10d6 0xfd45598ab1082e 0xacc557866d0e3e) (w 0x215c38d88f50e22 0xe3c27089769563 0xb1c5568951087e 0x1c641108495046a)) (q (w 0xacc3ff83250e2e 0x1c441fa88570e36 0x1c7424e82fd11ea 0x206c2364ab38e3e) (w 0x17742c785f70426 0x13841c783c30bc6 0xacc21f84450e4e 0x23d4388871f07ea)))) (q (q (q (w 0x19b4078849d05fa 0x1c3442b871b1566 0x2ad654684e09037 0x7e42654ab78e4e) (w 0x26d44938691082e 0x134c4bb884d0e2e 0x177c1e1838f156e 0x11ac305861310d6)) (q (w 0x2acc33680f11036 0x116c24e82fd0e3a 0x215c38d82b30e1a 0x2ac4377871f07ea) (w 0x2ada40dc8f50e22 0x215c38d838f072e 0x2abc5534ab188b6 0x1c3440d81710da6))) (q (q (w 0xb1c55885a49037 0xc9438b87190442 0x1c7440d866d0ffe 0xacc24e871f05fa) (w 0x215c38d88f50e22 0x4861f881209037 0x15b41a785b714f5 0x10fc23783e70992)) (q (w 0xbc41c7897709c2 0x125411a82c70242 0xa0c19286b30e32 0x206c390849b093a) (w 0x215c38d830b047e 0x23d638e822107e2 0x1c7c47a87ff0e2d 0x2a9e20184a291eb))))) (q (q (q (q (w 0x206c39088f50e22 0x273608389cc91eb 0x1aca458c4031161 0x19b4557c1b50506) (w 0x1c3440d872111ea 0x23d60fb84ca9037 0x19b2401c2b91005 0x24bc04a8717061a)) (q (w 0xc4404a866c9563 0x238411a84109567 0x1c9c222871b0e32 0x540b08126956f) (w 0x168c2fb825508d6 0x210a55cc63f0c7a 0x21b41ec4abb895e 0xacc211821f119a))) (q (q (w 0x136c2568994957b 0xb8255fc44512da 0x25438c4ac1869e 0x2b16536824c9587) (w 0x9341f3856d0b35 0x2b26110871c958f 0x2aea565c2c705e1 0x20d416a4abb895a)) (q (w 0x208641084da906b 0x1c644bb8717058e 0x111442b8321065a 0x1c7c24884ef0e42) (w 0xbf440d84e30e4e 0x6d409486b2959b 0x82c192815d0cda 0x1c9c248870d156e)))) (q (q (q (w 0x127c566871107ea 0x13bc39084e310ae 0x2ada566c71f1036 0x1b4a55bc7270922) (w 0x6bc37788831376 0x1024359871d02ee 0x1c9c38f84450e1a 0x206c277872109c6)) (q (w 0xf0a4ddcacd07da 0x1c5c2ef892f071e 0x1a4423589b50c26 0x69c36981f902e2) (w 0x3c40d886ef1106 0x111455980950cda 0x1c6c159823b0e4e 0xfb44dd8711156e))) (q (q (w 0x13bc390871f159a 0x215c386881b09c6 0x200c25684d69037 0xacc1e1480388be) (w 0x222644482e090af 0x26ee266847709a1 0xd741638a9d0b39 0x2a7640d87250e2e)) (q (w 0x2ade22284a509ad 0xecc1dc848905e5 0x18b452784c10976 0x13021dcc46d092a) (w 0x1a44077836511a2 0x1bbc0d38a4f03ea 0x291c1ed86d3020e 0x17a42e183b8959b)))))) (q (q (q (q (q (w 0xee60bb8acd0bca 0x13ac393844514a9 0x5dc1f68a4f13b6 0x2b4610d83d8959f) (w 0x2ac2569c7ff0fb9 0xb8424f825909be 0xc4438c87170e22 0x1c6c27c8307061a)) (q (w 0x2ac61a782fd1036 0x1244222898d0e31 0x1c4411d871f0612 0x1c9425282fd0812) (w 0x100c24f498d9036 0x1c6c188871115ab 0x263256bc2fd09ea 0x237424f86271056))) (q (q (w 0x13ac0da87270d66 0x206c392870d1562 0x2ac656b872105fa 0x1c9c4c68a390d65) (w 0x20ac56b872109d6 0x1c9455884c10c4e 0x26fc359498d9036 0x1c6c18887110812)) (q (w 0x28ac17e849f131a 0x2b5c390881b0e4a 0x26fe527870c931b 0x263640d8725131a) (w 0x130431685e91599 0x1c74359842102ee 0xd7418587110812 0xfb440d8725149e)))) (q (q (q (w 0x129c25486049473 0x12ec2608281001a 0x21ac40383d907b6 0x1c7c21083b90c16) (w 0x1c44204871d0d66 0x28e404a8719060a 0x1c3c389849f07da 0x293c4c6866d05fa)) (q (w 0xa0640d87250e1a 0x1c743598421159d 0x206c39284090e3e 0x124c222890e8c0b) (w 0x15b41f6871f1473 0x1c9452788dd0c4e 0x13ac3938a2b1036 0x1814388881b0e4a))) (q (q (w 0x1c6c17e8605893e 0x19b4561870d0502 0xfbc4c74281931a 0x263e22283e6931b) (w 0x1c62558c3ef0922 0x100c38883051566 0x1c8427a871b093e 0x1a42140c2fd0502)) (q (w 0xd941728ab3810e 0x170c17b4acd869e 0x125425e8acf8c4e 0x1c5c5668235094a) (w 0x1c7452784a505a6 0x1c9c4bb87110d66 0x13a420184050e1a 0x1c94325870f0e26))))) (q (q (q (q (w 0x127c38d82811036 0x20cc1dc4ad78e32 0x1c7435984210976 0x206c392870d0812) (w 0x283c3134ad987da 0xd7416384bd15b7 0x3bc55982e695bb 0x177c12683c50436)) (q (w 0x12f431686310b3e 0x1c3456e8717159a 0x2b6438882b3046a 0x1c6c140881b0e4a) (w 0x1c8424a849f07da 0x206c51587249567 0x2b3656d84c09457 0x111c286804f12d5))) (q (q (w 0x86c2d28ac70732 0x16bc348808705c6 0x2b341a7836106ca 0x192c38787131456) (w 0xa0440d87250e2a 0x1c9c24a849f07da 0xbc2566c2350566 0x2b241264ad98a22)) (q (w 0x8d45668717153a 0xfb4140823f0566 0x24943484a9d893e 0x41c36983650dde) (w 0x201c1ed8a470982 0x10841dc860b10d6 0x1c44204871d0d66 0x129c254870d153a)))) (q (q (q (w 0x1c945598489094a 0x127c1f6871b1036 0x1c9456b89bf0e42 0x25438f87191036) (w 0x177c12082d4953b 0x18b431885c30b76 0x129424984bd0c4e 0x1c6c1ae872712ee)) (q (w 0x94a120c719058e 0x29ea4bbc3f5046a 0x2ab2559c35d0b76 0x2ab61fa8235088e) (w 0x1c84559862d14a1 0xa04527824109d2 0xc9438c83390e22 0x2a74198871706ba))) (q (q (w 0x1c3440d87250e36 0x28e44a788dc94a3 0xcdc302494f8842 0x294438684f50e42) (w 0x227c46e46059586 0x1c7c38e896d0842 0x206c3928a4f094a 0x226c2ef85ec94a3)) (q (w 0x2a7621082b3124e 0xf64260821b1581 0x215c2ec886b100e 0x2a7438b82fb071e) (w 0x1c4411d871d0842 0xfb440d87250812 0x2acc0da86b29567 0x1c9c275871b01e2))))))))) (q (q (q (q (q (q (q (q (w 0x19b4140849714a2 0x206c3928a4f0c0a 0x294418e849e94a3 0x2b0e31484c09567) (w 0x1c5c159835d1136 0x127c19083170e22 0x1084559871b01e2 0x293c302866d0502)) (q (w 0x1c74528881b0e4a 0x2ace190886694a3 0x2b2621083fb1239 0x1c32549ca930bb1) (w 0x28ea528c71914a2 0x8841fd8a3f013a 0xc8456a4a3b8842 0x2b3652887210e32))) (q (q (w 0x276125809d05b9 0x27604e84750145 0x145c2dd85df078a 0x12f4319862d0c62) (w 0x127c18b871706ba 0x6d437786b3080a 0x129456687110362 0x1c6c3938a4f01e2)) (q (w 0x1c8427a84e90e1a 0x206c392871914a2 0xa06302866d0502 0xa02406c80d0425) (w 0x2332140c6051096 0x12f2302c2b307ea 0x20dc25e46298c52 0xb1c03d892c906f)))) (q (q (q (w 0xb1c1ae893e94a3 0x11242218842927f 0x2b5625384ba959b 0x18460b386111086) (w 0x21e256ac41b15a9 0x8d44d44ad78812 0xb341ce8493088a 0x2b76199849e95b7)) (q (w 0x126a56fc2810939 0xc7438d4ae18502 0x217c16e871906ba 0x217e17e881b0e4a) (w 0x295a53fca7f15c1 0xfac215841d02b6 0x249c4ae805507ce 0x8841f88495046a))) (q (q (w 0x15b42d087f50e3e 0x1f742db85bd0b86 0x1c6c163835d0e3a 0xc9419b87110e32) (w 0x1c4c53f866d0672 0x206c392864b0e1e 0x192e56f82fd05a2 0xb441ae89310fb9)) (q (w 0x8841fd823f0842 0x108454587188e1f 0x192c390881b0e4a 0x1c3c2448a3e8e27) (w 0xc74336871b00f6 0xbf41108713064a 0x192c390842115be 0x1302389c81b0e4a))))) (q (q (q (q (w 0xd742dd862d137e 0x1c64336871b14a2 0x1c4419083390666 0x206c39284210e26) (w 0x192c3908adf05fa 0x1c4e48d84c08c97 0x19b2325c64b0e39 0x1c5c14087ff0362)) (q (w 0x27fa325c70d0c96 0xd3c17247dd8842 0x24c63ff88469237 0x11d442f49bf8502) (w 0x17b428a8221093a 0xfb44df8717124e 0x1c7440d87250842 0xa0424d84090e22))) (q (q (w 0x29ea42fc64b0dde 0xcdc38c871b06ba 0x145442f866d064a 0x26fc38b89270bda) (w 0x1024388871d0842 0xfb424e881b0e4a 0x1c4a42fc2810936 0x1c3c38e49bf82da)) (q (w 0x1c4438c871b058e 0xce419283370e2e 0xbf440d87250ffe 0x126a387c281093a) (w 0x1c8442f8281153e 0x17dc1dc870c93ff 0x6ac0368a3d0b7a 0x1c7438f871906ba)))) (q (q (q (w 0xcb4190871b0e2e 0x28ac4ff87110666 0x217c359870f0cda 0x127440d87250e42) (w 0x192c377849b07da 0xa0455783b98502 0x1c3e1c78a4c8c97 0x16dc17887218ada)) (q (w 0xd7456981210482 0x1c6c1638235092a 0x19b419283370e32 0xbf41f682210c96) (w 0x1c4414186b3093a 0x1c7424d871f0806 0x1c9452782810772 0xa0c3598aa31036))) (q (q (w 0x90638682810772 0x210a140c5ad0b79 0xef21dcc3990722 0x201c2e2464b95b2) (w 0x206e11089508e4b 0x17cc42fc7ef05a9 0xa1c1a985a892a3 0x12f2143c4bd0976)) (q (w 0x28ae1a989ff8952 0xa0a51fc4eb0b9d 0x1c9425e4a4d89d2 0x932392c4a912ba) (w 0x126a4e5c3d91396 0x20ac4b64a5189d2 0x25b4222862094af 0x20fe045883e94f7)))))) (q (q (q (q (q (w 0x29fe31c886b07b1 0xefa310c62109ad 0xbda545c4d9109e 0x11c0144aa3846a) (w 0xd7443e8a36955f 0x237243ec8070fde 0xfbc53d4ad38bd6 0x2b7e204823a95b3)) (q (w 0x127a570c31705c9 0x21ac5234ae3862e 0x14042a9811895cb 0x2ba608383e295cf) (w 0xfa2447c4f3111d 0x1c8a0a9c15502a6 0x164c11447238482 0xd644ff44fd89fa))) (q (q (w 0x164e15983bc86b3 0xd561aa8393077d 0xf5c50682c905b1 0x129c20e84ba87af) (w 0x28360fa880093ff 0x6f2575c9290971 0x1e2447141d183a2 0xc141cb8a9891c7)) (q (w 0x136254cc2350926 0xabc15b882b12fe 0x112425d8ac90c4e 0x10841fd86210886) (w 0xef2157c4a50926 0x1a6c13b4835906a 0x11ac4d7860a95db 0x252a577c22107f6)))) (q (q (q (w 0x76439f494b894a 0xd9441b4af183ca 0x1fc03a867895e7 0x4a4030812c80eb) (w 0x2bd61b58a3c80c3 0x1f9428a862d10e5 0x6bc39547e58ae2 0x6cc3374af78d72)) (q (w 0x27c64f88af9835e 0x18ae46e862b0c4d 0x129457dc491088a 0x2bfe04a89f095fb) (w 0x1352580c89f12b1 0xfbc22288cd076e 0x18bc2fb86271056 0x2e425981bc89ab))) (q (q (w 0x14b6296853f1086 0x15b41f4c3ef07d1 0xa9c2704b038c4e 0x6c43974b058552) (w 0x6c437e4b078df2 0x6c439f4b098e66 0x26c3f78a3c9617 0xd744598a8b0c72)) (q (w 0x28f624984a5072e 0x2c360e0806d127d 0x1c12587c9110e15 0x2632588c73b0362) (w 0x2a4c1df4b138922 0x2c561f783da9527 0x138c24d4b178842 0x2c6e0d887309633))))) (q (q (q (q (w 0x1cea3f2c7e50345 0x13a439d4b1d89ea 0x13bc39f4b1f8e82 0x2b4c58b4b218e76) (w 0x18b45754ad38842 0x2c5c2f685e90a2a 0x5c43714aeb8842 0x5c43724b238e6e)) (q (w 0x5c436e4b258e72 0x11144104b278e62 0x1bb2410c495072e 0x1cfa594c6eb09c6) (w 0x2cae594817112a6 0x1b7a410c2c71041 0x1e6a596c73302e2 0x1f4a597c79f09de))) (q (q (w 0x25a598c7d109c6 0x2c340d34b339566 0x2c3625282ff0356 0x1ed259ac1df1101) (w 0x90259bc7b909de 0x2cee2558b39840a 0x90459ec8511359 0x84a59fc1c103da)) (q (w 0x270425887b30c6a 0x18d60f681f90482 0x1dc1b585bf05ad 0x2d0649286dc8b7f) (w 0x1cfa52ac42114a9 0x9025a1c7411632 0x108456c4b458956 0xd7c5494ad9894a)))) (q (q (q (w 0x233c4964b4781de 0x67c0d084c11693 0x289c2604b4b86ba 0x124422784d6969b) (w 0x20ce41984b8969f 0x2d4638081b10e6d 0x1ce256ec40915b9 0x2d563818b538362)) (q (w 0x237258dcb1b0df5 0xc1c51e4b578852 0x1bfc0d88734947b 0x201c59d8a2496b3) (w 0x2c6c1ae889b0bb2 0x1c141598097062e 0x6c407886f50e12 0x2d6427484e31666))) (q (q (w 0x289624f82fd09d6 0x2a761fa8a9d0e6d 0xd743f788f10e6d 0x95411087369677) (w 0x16741fa8a9d013e 0x2c7c159807b1676 0x127c17e84d31686 0x2d6418b8b1b0e72)) (q (w 0x2a76378849f09d6 0x2cee2108a49162d 0x2ccc3958a9d012d 0x6c437a4a25944a) (w 0x11d44784a9d8e56 0x6425adc5bb1687 0x7d40c8c12900c2 0x69c10484e913d2))))))) (q (q (q (q (q (q (w 0xf125aec49f108a 0x3a41b28ac39586 0x226c43e85d896bf 0x2d745124b6181e2) (w 0x2d7626f82fa944b 0x25a585cb0b0e11 0x2ccc11d849716ba 0xb9a512ca2516c7)) (q (w 0x17ac260428f851e 0x86c1a783d916cb 0x12ea5b3c2e705ca 0x211424f4b45968a) (w 0xe3c497867a96d3 0x2d8e5b18b6896d7 0x84431885df1135 0x226e1ae87130982))) (q (q (w 0xacc34083f5144e 0x19ac0ed84e90d06 0x2ccc339830b0cde 0x138c3438b630cf2) (w 0x2d8e2758a250cfa 0x226e159830b1135 0x2b0e1b280ef1585 0x177c17d838f0781)) (q (w 0x130418286310cf6 0x19941b280ef1586 0x226c33c8b670116 0x19a25b6c4210566) (w 0x2dbe52781df14ca 0xfec5b7823b16d9 0x2b225b6cb330ce6 0x19a412081710956)))) (q (q (q (w 0x22c0d281f503d6 0x2db417e8ac30cca 0xfec210889b0cf2 0x2dbc59986730566) (w 0x1a0c33e8b630cfe 0x13ac51286870cde 0x2a0a512c4e309d2 0x2d944934b63846a)) (q (w 0x170c4b34b6d86ba 0x10fc501885696df 0x183423684630422 0x212642484629407) (w 0x2d7a54bc3fb152d 0xda25afc3110566 0x1fdc58a4b7180ee 0x162a3fbc425021a))) (q (q (w 0x17b22c5c0f10566 0x7ec36a4b738b96 0x1bc434981a3021a 0xbe424e4b758382) (w 0x2ddc22c84e096ef 0x248a22cc0970412 0x248e163836b00ee 0x2d160e081eb1689)) (q (w 0x11625bbc91f012d 0x19da22cca4d144a 0xa40964a25960e 0x87c11187e8960f) (w 0xa1e4ff828696f3 0x4a248cc3f11231 0x144417b4b7b830e 0x2df615a83c28a23))))) (q (q (q (q (w 0x1a245bfc4910d01 0xad407983c49703 0x2c1e0308b06856b 0x10525c1c4051666) (w 0x6c43474415826a 0xfc41f54b858d26 0x2e260f681a6970f 0x21745c5c07711ed)) (q (w 0x2a6242ec0e906be 0x28ea5c6c3f5088a 0x297251dc311094a 0x24bc4db8273068e) (w 0x2e3e18b823b136f 0x2e4608684251629 0x2a7604c8b331539 0x1ac25c9c09913e1))) (q (q (w 0x2a7654e8b93139e 0x2e5637e8b8d0e05 0x13424e7c1b3139d 0xf145c2834f03e6) (w 0x184c3f785df1362 0x105c49346138c16 0x11ac305861310d6 0x1224256899502ce)) (q (w 0x1344b684db009e 0x3c44d282410406 0x2af43848ab90de2 0x2e3c37d8a3b0442) (w 0xc4411f83b109a6 0x192437986f70566 0x273c3588b950df2 0x1c043818445153a)))) (q (q (q (w 0x184c1fa87028c27 0x26404b4613953a 0x67c4358b16939f 0x1084466850b0c16) (w 0x23320cfc445094a 0x10945c88a3b90da 0xa7400b83d6957b 0x2b1c12a83df0026)) (q (w 0xfec03d8221138a 0x124441385b6938b 0x209e54e83f5088a 0x168c39889c5124d) (w 0x17cc2fc8b8f10d6 0xec426983e90e66 0x12440d882b30622 0x8fc5c683f5088a))) (q (q (w 0x184c41381b10e6e 0xf5c54b4827953a 0x182c30681110fde 0xf5e03d846b15de) (w 0x21ac2cf89c5152d 0x2716305860d0fde 0x2bbe478834f09a1 0x16f42d0893704a9)) (q (w 0x2714466841715de 0x2e140fd83d702c2 0x1cc403d822110ba 0x2af439f86d5171e) (w 0x1cb45a88733033e 0x8fc1d884d30e52 0x184c0d882b30622 0x2e341fa84450922)))))) (q (q (q (q (q (w 0x2d544138011153a 0xf5e1a788f0833f 0x67e309819f1725 0x88416c46138e0e) (w 0x24de0d8873c904f 0x1eaa4e2c19f0c26 0xc143428a9d812a 0xfc41ed4aef8622)) (q (w 0x1d8c5c687a4970b 0x1bd45c686fc972b 0x2e663c88276972f 0x1332111c22313d9) (w 0x13d425049ed83da 0x17ac25f4b9b880a 0xacc1fa824c973b 0x2e864a984cc973f))) (q (q (w 0xf7a42fc85f0b39 0x2e9616c8ba38342 0xf7a5d3c5e507bd 0xb1c1f882211506) (w 0xb62541c301046a 0x8841f582818502 0x2ea616382350602 0xb52432c4ef10c9)) (q (w 0xb2c11b4bab869e 0x1e2413b42378592 0x2ebe38a8276975b 0x288a5d8cb1d0e69) (w 0x293c4f34a238392 0x249e1f8892693cf 0x290230cc1e10c31 0xfbc51c4a418952)))) (q (q (q (w 0x25360ea894c9473 0x288234ac6990d29 0xfd41b446998f06 0x86610c8a5886d3) (w 0x13f2510c4af15b5 0xfdc3ee44fd842a 0x24fe17f893e8fbb 0x217252cc1e11585)) (q (w 0xfbc5b8485d861e 0x2b6e24a85f09587 0x26a24cac29f1329 0xa7c4bf49a98926) (w 0x20c6248883092ff 0xee2556c4951559 0xa8456643b9853e 0x2db61f88b6c959b))) (q (q (w 0x2de25b0c30d16c1 0x12545414b71842a 0x21be200886e9507 0x2dd24dac30f1369) (w 0x5e43084b7593f2 0x2de610a87e88c23 0x63e0c780470325 0x21ba0c9c1df1011)) (q (w 0x124426a4809820a 0x208617f882089ab 0xd32401c29b1005 0xcdc5cd434d817a) (w 0x2ece21a8a0a90df 0x21e202fc05f0255 0x214298412b8806 0xb1c1808988976b))))) (q (q (q (q (w 0xc145454bb786d6 0x2ee61b280ef072e 0x12fa5ddc3610981 0x434255895f1022) (w 0x181a25fc1e3085a 0x8844044607808a 0x204622289b89013 0x22fa037c06f1325)) (q (w 0x2e3436748bf83de 0x13b43e74bbd8d92 0x1cd25dfc7d70f6e 0x13325e0c74109d6) (w 0x138c5e1c4cb052a 0x8ac1c382e0978b 0xf8e21083e2978f 0x2f263df83ff0ecd))) (q (q (w 0x2f241fe84010ec5 0x8b4148890a8803 0xe1c13b490b83de 0xe1e45f890b05c2) (w 0x1b1436483ef0d8d 0xfcc1fe87c69217 0x1ef41fb87be9793 0x2b4a485c90b1792)) (q (w 0x2f1c13b4bc983b6 0x1b1a5e3c8bf070e 0x1b0c35c86c1177a 0x1ea421087a4977b) (w 0x2f360ed858a9797 0x13445e7c43704ed 0x2f4645f81ef0712 0x1cac3a08b8d0e71)))) (q (q (q (w 0x9da5e9c7350e76 0x1cca01cc8bf0072 0x1ea43af86fd179a 0x2f363d187ad0cf6) (w 0xaba5e3c317178d 0x1bfc3da87a303b6 0x1d843dd87b90f62 0x2f5632b874b0eee)) (q (w 0x27c438586130cd5 0x2f5e25288b28c27 0x1c125ecc1b50d11 0x2f4c5ea89f10c26) (w 0x105c102890b179a 0x5845e38bd1141a 0x6040ae804d030a 0x2f5c3e846139302))) (q (q (w 0x184c0a649818fa6 0x1ed2309c1ef0072 0x51a5e3c6c302ee 0x2f360f780390302) (w 0x2f4638281770d61 0x184e3098331070d 0xe1e3098329070d 0x1b1a309c23d04bd)) (q (w 0x1b1436486cf15b2 0x1b1c5e486b497ab 0x1b1436686c90d9e 0x2c5c39b4bc98d62) (w 0x29ec31c817710d6 0x1c2a5edc4a512da 0x2f6c5eec741035e 0x1c0c0d7873897b7)))))))) (q (q (q (q (q (q (q (w 0x1cea5edcbdb17bf 0x2f6e5ed8705035e 0x1f043e784210fa9 0x1b244c2870497c3) (w 0x2f8e3078146930b 0x1b325f2c44514a9 0x13fc50c4be797c6 0x7bc01c814c9433)) (q (w 0x5345e78bb297d3 0x278c119898a97d7 0x8ce2b6882b1562 0x1f2c10288250fb1) (w 0x41c1ed85e90c1a 0x1f440f78a5f07fa 0x105c5f381610f86 0x22fc01c8be9179e))) (q (q (w 0x7bc01c814703de 0xe445f81ef17d6 0x262e24986fc904b 0xf8a52fc1db11d5) (w 0x2f3e1fe8109044e 0x2f9e3de81070e05 0x6bc3808ad90e15 0x24943824be997ce)) (q (w 0x41c3784beb835e 0x22fc13b4bed8e6e 0x2fbe21087bc917f 0x2f560b0818117a9) (w 0x242c25b8bdb1791 0x2f545f48bec97b7 0x7bc4c2814702c2 0x2f560d78700930b)))) (q (q (q (w 0x1cea5f4cbeb0842 0x1cdc39c874115b2 0x105c0a5816117d2 0x7bc4c28bc917b6) (w 0x81441281a7096e 0x26160f7803917c6 0x26140c084350295 0xe60f78039117e)) (q (w 0x2afa0a5c8111629 0xfbc4dc41818562 0x7ac0d348119722 0x1f642228810917f) (w 0x1cfc2128171040a 0xe437587cb0f86 0x261645f87090f1a 0x1eea408c4251021))) (q (q (w 0x1db4278846d0566 0x6445cc84091786 0x18340df80bd08b6 0x5c45c884250bd2) (w 0x80c102870b0dda 0x26141f781f3117e 0x2f1421d84ca817b 0x116c05e87cd09c6)) (q (w 0x138205ec98503e6 0xaa4153879109c6 0x2f1454784cc9373 0x2a3e4dc81f309c6) (w 0x26e401c80bd0f8a 0x7cc46040bd930a 0x1ef45ca87b09183 0x2e665c686d6972b))))) (q (q (q (q (w 0x1b7a596c171165a 0x2e5c59688111732 0x5c44084b2d888a 0x2cb437f86e11733) (w 0xacc4644b2d888a 0x43447e88c987f6 0x2c943cc87b30eca 0x1bd247ec6e50e06)) (q (w 0x1b5a5e2c6fb124e 0x2f1440886dd124e 0xfbc232860b10d6 0x1b8415988cc978b) (w 0x1b5c49385e90c1a 0x11145e28171164e 0x17a47ec8fd07de 0x24406b81010a7a))) (q (q (w 0x19fa02fc40912aa 0xfd42c582fb064a 0x1ec43b18b9503ae 0x1b8c59187010f7a) (w 0x17e02f823b11fa 0xb8424b833114e9 0xa340df88d900be 0x134420b82970522)) (q (w 0x22fc5e1838b09e2 0x230401c84d303e6 0x40627888aa80bf 0x2545598497160d) (w 0x2b5c3b8428d85f6 0xa5e5c688210eb6 0xa94153828d0eea 0x7cc0808779099a)))) (q (q (q (w 0x249c1598a3a851b 0x1df41f684090eb6 0xe2426187710936 0x17c3c08779051a) (w 0x17e0f98101082e 0x3c4186807b10b5 0x25455986770eb6 0x1dc43be88210eea)) (q (w 0x230437c87810ef2 0x13441a783890716 0x7cc08088bf00be 0x2f64c280bd00bf) (w 0x17940b2882b0301 0xfbc5c88811157a 0x1114462804f0e6e 0x1ce40f981010e6a))) (q (q (w 0x1cb432680390daa 0x40645f86f10e52 0x1cbc0808a8f0e81 0x1e2205ec985017a) (w 0x13bc3c441018506 0x69c37c41018202 0x34606881a88303 0x1e12146c4e51609)) (q (w 0x406138843d0202 0x1af2261c02710e1 0x7a40df41018202 0x216e58287908a7b) (w 0x12945d782050f21 0x21c613a82710956 0x1e240c384050251 0x4063c286bd0202)))))) (q (q (q (q (q (w 0x24bc38a89ad0ee9 0x249c37c877103d2 0x100c3c0875b139a 0x19da455c2a5054e) (w 0x26b43ba81b511f6 0x1cbc2cb81e90e2a 0x18b441585e91156 0x9d413888dd0c4e)) (q (w 0x84a455c1c10236 0x25fc06e817582ea 0x24bc194877512f6 0xf642258771043e) (w 0x2d3c4ac84d7124e 0x18b4415858f0bd2 0x1cbc46e86270c66 0x100c3c0875b0922))) (q (q (w 0x1de427a847f07da 0xa9c15484a51156 0x1d1432882a50546 0x13a458248ab8382) (w 0x51445588c18f22 0x51613a8bb3082e 0x1cbc455c1db11b9 0x23044e685e90c5a)) (q (w 0x5143c084170302 0x1e1413a8a051766 0x13bc24d41458202 0x2306138843d0303) (w 0x9d413885970e5d 0x3440df48d98236 0x236410581ed1376 0x51421e88c1051a)))) (q (q (q (w 0x4043c2804b04e2 0xdec1e540d18efa 0x34606887888203 0x6a20a2c08b0a61) (w 0x2ed4576428d83da 0xe5c1078a8a887b 0x1dd41ae88eb0926 0x20e417e83250ee2)) (q (w 0x12940da8677093e 0x23ac41c87708a63 0x230447d87749183 0x61c5c186db03be) (w 0x1e3423d85310d7a 0x1e4427a877909de 0xa8c068847909d2 0x61e3c487850552))) (q (q (w 0x1de223cc1df1495 0x1ffc2e7877105a6 0x1df43a286510532 0x2bb223dc8710f12) (w 0x69c3ba81f51772 0x1de41698771125e 0xa9c138847b09ea 0x1944152829904ea)) (q (w 0x1af43be87850e8a 0x21c43c084910f12 0x279c0f0843c88f7 0x21c423c86db08f6) (w 0x1df4201875b07da 0x165c35e81b50cee 0x1e143c48187080a 0x63221ec27504e2))))) (q (q (q (q (w 0xaa4277847d11ea 0x1e1402580490546 0x1dc2024c78901a2 0x1ffc3bc89e705a6) (w 0x1e442748a3f040a 0x1243c68871087a 0x165c3ad81b50cee 0x61c20284030d7a)) (q (w 0x194414c827504e2 0x1df43c487850e8a 0x2e343c040498e5e 0x34641087808097) (w 0x1dc2025c04b0091 0x12c3ad832d01a2 0x12e42d849d0092 0xc9433b81b50e5d))) (q (q (w 0x12e24e804b0eea 0xb54068c8cf0971 0x1de20c3c2210842 0x122025c04b13b6) (w 0x12c08d849b137a 0x34e06981aa8097 0x7d42c7882d15d9 0x292c25d86db0c66)) (q (w 0x1de410287150956 0x10845f2879109d6 0x5dc025827504e2 0xfdc0d381c10e5e) (w 0x6363be80490f02 0x3bc14cc8511349 0x2bb43bc87910e2a 0x7e427884e303da)))) (q (q (q (w 0x7043c0818d0f1a 0x9c43978177034e 0x2364025804904ea 0x6360fd84d08097) (w 0x1e22154c4210ef9 0x10a425d404b8096 0x11ee0fa88ae887b 0x1e0223ec4271775)) (q (w 0x2b643be453192da 0x201c15484ba8b2f 0x1e4425280490c72 0x129402485310553) (w 0x2692298c2050f22 0x1c5402487910552 0x21c1c642a98a62 0xcc42758b6705c2))) (q (q (w 0xf643b8821b0ffe 0x18b40c485e9058e 0x10841f784bb0c4e 0x2543ba84950efa) (w 0x9d41388a250f12 0x6542558049096e 0xaa437c85310e2a 0xe3611a82f08553)) (q (w 0x25a154c2a90f01 0xa9c49785318112 0x226c3ad4651854a 0x28fc4aa87710ef2) (w 0x86c0d584590ca2 0xfbc4d283d90f22 0x12c35e82a30f02 0x17a4313882b0552))))))) (q (q (q (q (q (q (w 0x21c421084bb0c5a 0x19463be87890092 0x5c410285970f21 0x19445d78a650db6) (w 0x124154827504e2 0x12c35e42758f02 0x14f4067814c8097 0x1be436d869b035a)) (q (w 0x76c0ef81e10e2a 0x12dc21c81c10392 0x33e024845b04e2 0xe00185510225) (w 0x2bf2067c0cf04e9 0x15fc49341138842 0x33c397414d9472 0x6b617e82d4819f))) (q (q (w 0x2e7a138c08705c9 0x26e43c64275846a 0x108c4ca42a9819e 0x10e60bc81670832) (w 0x2e4229ec3371489 0x7cc265455190d6 0x2ae434d89a50e2a 0x12c3be822110ba)) (q (w 0xaa422280cf0f1a 0xa9c4978771061a 0x12415983f5054a 0x1e040258ab30eb6) (w 0x15fe33b891f0ef2 0x5c44da88a50d35 0xfd40cf88830db6 0x2acc3ad8781088a)))) (q (q (q (w 0xaa4024872f0096 0xa94153892f0ee2 0x15fc27887790cee 0x67e067878d0eea) (w 0x182c43589270ef9 0x111420b82b308c6 0x247a2bfc04907ea 0x15fc3bc859789e2)) (q (w 0x67c3c08ab30eb6 0xaa4067878d0096 0xa9c3ba892f0ee2 0x21b4231419f854a) (w 0x2540cf42a5924e 0xce4261419f8eea 0x122261c04b0812 0x67c154804b052e))) (q (q (w 0xb1c4a842978f02 0x1dc455882210602 0xd3c1bd82350efa 0x130c1e5875b0f02) (w 0x12415182a7066e 0x33c3c684f10552 0xe0c45486f88553 0x2b0c1b4869b00f6)) (q (w 0x124204877d0eb6 0x33c3c684f10096 0x1e32024c2a90cee 0x1de402480cf14fa) (w 0x1263c0819f052e 0x1243b883290201 0xa9c14b877909e2 0x1e24067878d0546))))) (q (q (q (q (w 0x1f2420287c68093 0xdd41c28aec8097 0x17442d840cf8712 0xefc13d83c28203) (w 0x1e9c5708798833f 0xa5e27a849c84f7 0x1f543dc831d0f59 0x17602e80d68547)) (q (w 0x35e1bf83711759 0x124439c42a7899a 0x130e24887c88553 0x15fe3638ad70ec9) (w 0x1f1a2e8c49116a5 0x108428546519706 0x76c39c467787f6 0xdd41c28bac8d37))) (q (q (w 0x1b6e10d82e28d7b 0x1be602480390d59 0x2bc435581db0d25 0x279c0e1873e8e2b) (w 0x78c36a472f8e46 0x1f623a2c8950e7e 0x61a3adc6ed03c6 0x61e242848306ba)) (q (w 0xe23b8c69b0f95 0x1243ef40398092 0x136024804c8eeb 0x25aa3bcc0491189) (w 0x12413b477d8092 0x1806024860084ef 0x62a307c0490c1d 0x124412418b8092)))) (q (q (q (w 0xe1e02483868f03 0x1f6a3c2c0491799 0x10dc11640498092 0x7ec1c484d105c2) (w 0x1ebc24a87cc8f13 0x1e461a783c08f1b 0x9da3edc4950f95 0x125437247df870a)) (q (w 0x1f6c3d648258dbe 0x1e8c24a87b28fb7 0x1e9424a87bc90b7 0x230624a87a290e3) (w 0x231636384950d81 0x1f1c467c4950f51 0x23ee1ba888891b3 0x23f61ff83f30ec9))) (q (q (w 0x23f435c83f10d8d 0x1d9424a875e91fb 0x1a7c24a86a492ab 0x1ccc24a873892d7) (w 0xe161c289d292f7 0x1e4a4c2c21b0c25 0x26e63cc89b5892a 0x26ee3d084e30f3d)) (q (w 0x276e27184eb0f71 0x240e4ed89030fb1 0x26422c85d11221 0x26422c45d19726) (w 0x16661bb859893b7 0x70c502c2050e45 0x13341bb8a08944b 0x1ec449387b29477)))))) (q (q (q (q (q (w 0x1db420486ce94eb 0x2a3e241853894fb 0x2ae63d584950f91 0x1aca561c3751759) (w 0x35c1e54ae18386 0xde41b78bac95e3 0x13345e18ac286df 0x1c340e6869286f3)) (q (w 0x1cc40ed879e9587 0x7640e18690960b 0x174449b4ac39586 0x10dc1c584d08ba3) (w 0x124424987a68717 0x255c3bc44378f1a 0x1bb439380870712 0x7640eb81c30d5a))) (q (q (w 0x272a3c6c1c10e82 0x25421b4937884a 0x2d4e2e88b8112af 0x25e244bc8970cdd) (w 0xe43a24b819462 0x18b25d7c7151727 0x6bc3634bb3952e 0x2eee0d786ce9773)) (q (w 0x1214110830b05a9 0x2aa60bb8aa8978b 0x2ba529ca530975 0x8c0264bc981ee) (w 0x8e0118bc8979b 0x2f263c983050eb9 0x2f2417f830b0ebd 0x132410886369793)))) (q (q (q (w 0x2f14177834f10ae 0x14542ef860d049a 0xacc2f685e90b46 0xc2c0c342ef8442) (w 0x19ec24a8680830f 0x23140d7897a8c6f 0x9c1454aff95fe 0x26e40c3895517b7)) (q (w 0x236442d823d1072 0x16442904be390e2 0xd0c01a83050742 0x218452c83c101b2) (w 0x25ac108861906ca 0x26e4173806d010e 0x43415982211592 0x255410d800d043e))) (q (q (w 0x10241ec83db11be 0x17dc2ef8be307da 0x18bc31885490bd2 0x2a3c21086330c5a) (w 0x18dc269848310e2 0x13a446c885b0ba2 0x25ec27187db03b6 0x26e40c388708687)) (q (w 0xd0c19c833112aa 0x13a427188d90fb6 0x61e42d85d10c6e 0x76c1ae893d1789) (w 0x22441ec43438906 0x15bc28a87f505aa 0x25aa290c4850ae2 0x269c0fd890101de))))) (q (w 0x105c20c851f0996 0xf6400e8217053a 0x1fd42ed8255049a 0x16f42dd88250b42) (w 0x68c16c810d0222 0x8842e88485090e 0x121e15983430fb6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163423802844818829279664062468),(7,193140408490553001469529890820),(14,9740061028098951421956),(15,277332120402588647808542720046),(17,7969898749689559416977),(28,12550774941),(34,14942214005766452543494),(36,16980353181),(37,128104446951526),(38,1425552),(42,99135754527523827993837585),(46,66497856851801424912351377),(47,626472922410516907989666766913),(48,15570641041),(55,12544200349672429264915),(58,954846687443263509),(78,56497869343710049828299108753103650841),(94,9187320814756944642161),(103,139103053717532),(104,1535796200598241372),(105,121508719927453),(107,139104865755357),(109,1950110317845667866),(111,703177749821822150881258446868),(128,3006801),(137,4686036006804967432252),(138,1393944955634238029669111417719568725748793348),(140,161631296618535),(144,6957158679035360798895278043725865),(149,136905372639433),(152,1085495065156329608),(157,9445881516150320857160),(162,117110539198621),(165,314470926117855854012699901988),(166,314470926117851349312621682761),(167,66498742336053757865033852),(169,13208400238713585934383),(181,742796666782169733297973993489),(186,11806208974137992675345),(192,139104932995304),(195,636378258401173366591011610677),(196,1860053724232826930),(197,16174686377),(198,1139540462862180509),(199,131953275011240),(200,1080991465596092585),(201,4612235519708696518688),(207,12986944728738331992096),(214,12544763301824874299460),(232,94905178111042244170719258),(254,96768365895825),(268,32039744327098153717252100),(273,13134550210372683866117),(276,11953868503918762827780),(281,1022603762376655272967687430245),(283,267898183950914175001258628602374615798462124728041476),(284,1535763211088166944),(285,1638599),(286,1753287),(288,16711630906),(290,56831393131255982103293796948678164553),(302,1049447025274388617),(305,9187383881097264046233),(311,14942340130748496445506),(312,990910679572783257),(314,812122821726079750340384202820),(315,1786060),(317,9187469421996084478036),(320,13245158608425414328340),(321,140754200436905),(323,8032775075259351700320075597234236),(325,8560262144282467025032),(326,139100771754132),(327,118761551626388),(331,136905372737752),(332,314470925933212749247818367008),(337,1135026411431264342),(338,2292184664666116057855129167724617),(339,1153060609472602300),(340,8523800640),(343,172884213875433254147497424774968098816006),(346,106389051208817216156344337),(349,12396644407632368042000),(350,12396716465226405969936),(361,170161456236168507727740851050985552158726),(375,32612610122716713164778667320231637704823257243713),(401,119310501748822),(416,76171514163677233965932569),(417,309520979091157802730056589365),(420,121510733250747),(422,999920078253678749),(426,106390158035981287140098077),(428,1711436583984922653),(433,106389641527145573267013661),(436,279805582444985181619504750612),(438,2150173130585465956269840052797468),(439,136354543149269),(444,1153060609472503996),(450,1139532216391082048),(451,9187437925391700172957),(453,1139523418284466333),(454,846786653983331405525146026057),(464,12913288357382577635358),(465,77379554481081765521449168),(469,123160269373654),(470,139653010940122),(471,139653010940118),(476,2150175607069896720337866078683142),(486,68010268698602296885641361),(490,77380144799410671112683673),(491,102766848583040953855057940),(497,107599010140684363212816420),(500,108203214796077944535818278),(512,131954817966121),(520,14130737445697665949766),(522,124826092376219787238793261),(539,17047404663),(540,21103786615272209641360240988515606534),(542,14020088513050473627693),(550,14093884496544902504495),(552,2292174757820739162940198795452420),(553,13503584177088541573166),(554,13503584176538450182190),(555,106390084249006641569333277),(556,140204444033176),(558,2190750330402161762012256058769428),(570,1482773),(572,37783433336941037786341417),(573,99517413433497),(574,14020088508101597700156),(579,126716707729992176844112212651420450322075564038491696999287652368),(583,1945622117152866354),(593,1153058409375408281),(607,37782658519623655907237908),(609,16644038775),(615,66498742336049359281422377),(618,7727912532637671866965966688362585),(621,210015244632158),(622,12618104422856315822165),(638,25390246441303524050518020),(639,14352044320389790793794),(640,1769950938648330244),(641,14955539120820718521864715124718321670),(642,1787965337157812228),(643,14794766178158820032578),(644,14610172612439680614406),(645,309521886228302930912586891324),(646,15089787958356128956422),(647,1878060425221546020),(648,13023932792477925957702),(649,3166831055063687135480226230583240020671463430),(650,3514709),(651,3547417),(652,3991994022093162792972664185696610467493052422),(654,3252489),(656,6267898469297429159845179662442564),(658,3350797),(659,14351918195407746891782),(660,14462598659850004201478),(661,15680281962288046235690),(662,234970917046957106232271222619914253447454433600471046),(663,1878068122742308914),(664,117662039842965),(665,3252501),(667,3449113),(668,14020088513050473963580),(669,3219739),(670,139104932864153),(672,3350811),(673,999920078253670556),(674,3416349),(676,3547421),(677,1896082521251790898),(679,14093884498194169864279),(680,15385093520863286173741),(682,3252519),(683,3285287),(685,3350823),(686,3219755),(687,262463237301822896465588043780),(688,2535558722512516134796365530431500),(689,3547437),(690,11252865191024542220294),(694,3383655),(697,3547445),(701,3350841),(702,3383611),(703,1121513412049305640),(704,3547451),(705,756690502862282780),(709,2292179711696774707174586754400281),(711,3547457),(713,106389641527148872808988745),(714,3252549),(715,139104932864215),(716,9335047908976143605800),(719,3449161),(720,3481929),(721,3514697),(722,2292167329273735326001680028868676),(723,15975429839976319565850),(724,14610298737421724516418),(725,8264992624863697272860),(726,3481959),(727,15053020595190753755202),(732,15384980920975722315796),(733,3449173),(735,309517654065484471737709207577),(737,3383639),(739,12654903335411828588576),(741,3514711),(743,140754200305817),(744,7986389017),(746,1080956277935153192),(751,3514721),(752,14499618272979467206722),(755,1950094376806252576),(756,3449189),(757,3121509),(760,15237542090120239046726),(762,3449191),(763,3481969),(766,95119098388616),(767,95119098454161),(768,102815948415129),(770,111225861386506744732852297),(771,13540261456164526620678),(775,11879686313),(776,4237311747681449916591401668566320081977720838),(777,7969957324525483360392),(779,302088502672506680650905305108),(781,111225344855152482161532973),(782,13134590744420476624937),(783,111225344855152482161369129),(784,314473646569925404647941275696),(785,13134568226422339772457),(786,1157564209166024768),(788,1589839396126556220),(789,38388007008286936792924220),(794,2821383226073794787679294275092709440508788761),(795,117657945694232),(805,2393564522011669832017055712936006),(808,1121489226149265510),(827,309521886228302927062685524028),(842,386269332112014665571836854288),(844,594245072691046850945888796688),(845,68726322339893),(862,139104865722581),(877,990910679572709445),(892,1144017121300168732),(903,886442448789158572624372817990),(905,309519165960714326864380264496),(906,138548934582325),(912,1022615853110550402863276482630),(913,1523770),(914,2535593383625575889178553089572924),(919,138550947848245),(930,138550008324149),(941,9372080991117005791285),(952,138545310703669),(954,123706736386205),(956,1532048),(958,2089104),(960,102815948316796),(962,132503701921949),(964,9335025395927956693149),(966,76776124557381091352617013),(968,12987503176741796053024),(1005,138552827412599),(1006,107599010140683813456879657),(1007,139103053758677),(1008,8707705472689861009553),(1009,1711436585125773371),(1010,2535529008023191561223478373023764),(1011,1153060608667295957),(1012,262470492037476332790507159556),(1013,132502493798545),(1014,14295670937),(1015,3416405),(1016,77380144799411771899379857),(1017,38387564223371075928940592),(1018,3481957),(1019,279805582444863566835836362772),(1020,1391671665465532452),(1021,25942680000359466098801101315672540797323817566212),(1022,25943270991886960299946082854607022845970935234564),(1023,140754200207513),(1024,117110606307485),(1025,4259615215970149947073054789440379508761018374),(1026,14020088513048594579485),(1027,3416445),(1028,34155881083312061513310249),(1029,900812289283203097),(1030,1607820805126094880),(1031,9187455939787927240776),(1032,34156213151735780800331821),(1033,3121467),(1034,12147990681),(1035,37783433399986485908176946),(1036,140754468438125),(1037,160630559199384287956843076351652633583686),(1038,3449175),(1039,3137879),(1040,4685981958111478079573),(1041,106390158035981836896362528),(1042,117659287871532),(1043,102762421305909871135760404),(1044,3137895),(1045,3383679),(1046,11806353092076122800157),(1047,106389051217824416216391709),(1048,314473646385435442063478226985),(1049,1661896990164615260),(1050,240188780772721990180549558340),(1051,309521885637935054162676383776),(1052,136904768659609),(1053,2892097),(1054,1153060607123488925),(1055,1013428677709832349),(1056,118761551200325),(1057,2150158270771006118235229424582662),(1058,136903762026648),(1059,140754200207512),(1060,292188005484524000307753648198),(1061,1245271),(1062,140754200223957),(1063,3137889),(1064,1724914395437727776),(1065,1157541660923265108),(1066,119310501748820),(1067,106389641527148872540430368),(1068,72846340934460285912662152),(1069,123159664582752),(1070,30528955996469640005132313),(1071,12138371980050819596356),(1072,703187724824866011978448142348),(1073,136904768561305),(1074,1139547611097170093),(1075,136903694819497),(1076,136902687924377),(1077,3416421),(1078,3023205),(1079,1121528813467279513),(1080,14362271844),(1081,940937193163656650380506791956),(1082,684576283438653464),(1083,2924885),(1084,136904768659657),(1085,59488145704991953373622685142317064262),(1086,126035128817739415976878100),(1087,1711436584052031547),(1088,14020097521898190503981),(1089,16980025517),(1090,1139547610493493401),(1091,1139510221727957016),(1092,9445872497405791477960),(1093,140754468634821),(1094,1482813),(1095,76473450466227645872185513),(1096,140754467790941),(1097,14093884494345543311407),(1098,1135001668459929653),(1099,1134990673075150872),(1100,1148557009912398040),(1101,2535581007550171788193750915227708),(1102,1085478022927425672),(1103,3137917),(1104,1139529467276009620),(1105,11745435784),(1106,16980025501),(1107,14295670941),(1108,1153060607593193629),(1109,14020097521898660306997),(1110,1153058407294771353),(1111,103366241001625),(1112,1153058409979502793),(1113,1720444884831969367),(1114,1139529467276009625),(1115,132504641413256),(1116,139100368904345),(1117,9297996750854388424749),(1118,1148557009912299708),(1119,12550840477),(1120,1008923972261961824),(1121,140754468700269),(1122,117659019436072),(1123,107598567364772951415431204),(1124,107900798851210603804565552),(1125,103364293984280),(1126,111225861386506744800010320),(1127,1080981566299963495),(1128,1715907196182986784),(1129,136351521775653),(1130,210015244501043),(1131,11585127268431583133738),(1132,131955757604976),(1133,1324083581831913481),(1134,1711437685778645052),(1135,111225344855152483302383633),(1136,14093884491596093464663),(1137,1139547061341757658),(1138,140204444491991),(1139,1013430327178879174),(1140,14832337051),(1141,4686035998007800537148),(1142,1603409567697117252),(1143,140754200223897),(1144,102762421346446116274118676),(1145,102762421305910970848714772),(1146,1153060608666935469),(1147,102762421346442267177754644),(1148,102762421346442267177951261),(1149,9445872496856035664072),(1150,109962437927013),(1151,12581165904211053223977),(1152,106389641527147773028802592),(1153,1157562001888608352),(1154,139104932995241),(1155,1947311891813782304172406491709446),(1156,140754200109209),(1157,16107503721),(1158,117110606307481),(1159,108203214782563847118708809),(1160,139646432878617),(1161,106389051208817216625811481),(1162,1715930838636208196),(1163,37783433354957087979372604),(1164,108203214751036999385817126),(1165,118761551200349),(1166,309521886228293921512698118192),(1167,140754200305879),(1168,37782178872765186853543961),(1169,2535603290470288584192343247396889),(1170,12148121757),(1171,13134568225872584286281),(1172,12544339963460102823956),(1173,136905372737737),(1174,102763306790159455309414420),(1175,1121518367436087494),(1176,17181909205),(1177,32644834507273716128882708),(1178,1715930838636208164),(1179,2292169807269434049557685017804845),(1180,1711436585125814331),(1181,1711436584052023349),(1183,37783433305408145155653652),(1184,812120101421584147896101642248),(1185,1139532766214004890),(1186,16711876713),(1187,76776087826066517561901257),(1188,9372081033454781399241),(1189,14020097521897922068509),(1190,1711436584387567645),(1191,2576175538829575279716924261998652),(1192,13245176624473392693316),(1193,1157564209166270528),(1194,117661166919752),(1195,17046904951),(1196,1720444885033467998),(1197,1891580571160510556),(1198,103367511445551387431854150),(1199,11363757331797655191572),(1200,1008859096646262821),(1201,111225344855152483302449200),(1202,131949784834093),(1203,12618104419557713813574),(1204,10268360768),(1206,1720444884832100455),(1207,10268491862),(1208,995415928669397190),(1209,131951663906902),(1210,12544200349672563974164),(1211,812122821726039217393512292360),(1212,1711437685778513980),(1213,14362271808),(1214,59157542089216054855065195877165727765),(1215,2576128491667288936085706539925510),(1216,115461787854225585646346327),(1217,68727060930624),(1218,7969957324525482868805),(1219,132504641470633),(1220,309521885453440587979123294228),(1221,963869284827586612),(1222,108203546859990918712041510),(1223,108203546859990918779166790),(1224,139648245416022),(1225,12544200349672429223955),(1226,2576128492272046993798200480104454),(1227,9445872508950931800237),(1228,3137865),(1229,1860053724232704050),(1230,13134550210373489336356),(1231,3023177),(1232,15237695221854626521112),(1233,76471236496589251240828952),(1234,1720444884228038715),(1235,123314344747336099095494722),(1236,314473646274691918979631038534),(1237,1720444884832141391),(1238,1720444883154165819),(1239,1878058225996693540),(1240,12544222866021097381913),(1241,2292179711696774761222180664901661),(1242,963886876476629076),(1243,628948803854358431068067528902),(1244,117661972226132),(1245,9482747966750614061140),(1246,128106527785073),(1247,2535581007550171765673003126726697),(1248,1008892082800304153),(1249,99516338929708),(1250,810717759499149337),(1251,1535784654316535844),(1252,12433582936723997425730),(1253,267426484283590783378655854660),(1254,13134568225872584024105),(1255,1753113),(1256,1121515610670022720),(1257,14631403584),(1258,224496517633718386492145986908729745885438107503951876),(1259,136349642924073),(1260,136353804181623),(1261,140204444033049),(1262,111225861386506195044180016),(1263,12544222869320035377172),(1264,13134590746069945851940),(1265,14093884496544566927454),(1266,9297933700462826856549),(1267,12483272765),(1268,116560380526744),(1269,106389051208817216424812576),(1270,1153060607593242805),(1271,1585320401054588960),(1272,11275534389),(1273,12544182333624384331796),(1274,1657386792259280944),(1275,12147916861),(1276,1139514621720789020),(1277,106389051217826065685323808),(1278,14093997089284029898776),(1279,1711436585059000380),(1280,1139510221459685404),(1281,4683635651804523700452390090568554318188322881),(1282,2089018),(1283,1139541012483276864),(1284,119860996178004),(1285,138553096503420),(1286,117110136479901),(1287,15237542078024470118470),(1288,108203214796076295335501894),(1289,32040223973968166032490512),(1290,954831848063475796),(1291,1657386792527921231),(1292,2150173129678439523142843855552528),(1293,1585320401323098191),(1294,14020088513050473832525),(1295,812120101089506725772310945817),(1296,38387564200845929960104009),(1297,138542827675707),(1298,140192095117365),(1299,684615870421245976),(1300,13134550210373489074181),(1301,1711436584387829820),(1302,1711436583582261277),(1303,12544182333623511449619),(1304,14056833363716612964420),(1305,37782178872757490272149529),(1306,1878069772278267964),(1307,102763306790157805840179220),(1308,108203546837467422882717769),(1309,77380587462712848020643924),(1310,4686035998007800537113),(1311,140204444491929),(1312,4612095894377695051836),(1313,14093884496544365551703),(1314,139104932864216),(1315,13134644787616005070889),(1316,1607853794636169276),(1317,37783433336941037450797097),(1318,140204444623017),(1319,102262970523709),(1320,140204444623080),(1321,309521886228302930912586727472),(1322,314474553079809160784839671856),(1323,1860056473280585831),(1324,37782916796574630708518941),(1325,13134563722822712401961),(1326,990910679573168328),(1327,38388006895679902000357429),(1328,7969930299079226622021),(1329,837768495126552637),(1330,12550840493),(1331,1715938536156971058),(1332,959377234703098004),(1333,1022615853111018784921171583046),(1334,2892105),(1335,140204713124056),(1336,1139547609755222205),(1337,9335174019114780237972),(1338,13135090646177802788937),(1339,1139527266105229461),(1340,140754200305877),(1341,38387896287284599928447024),(1342,9372067513853228417064),(1343,1724938037890949188),(1344,139104932864213),(1345,3800484190580992712740),(1346,3984960646214058680393),(1347,13171389648178554486852),(1348,267426484283608802176017252420),(1349,314473646569853338256736452640),(1350,1966319),(1352,2810197),(1353,240188780772721990180549165076),(1354,13134550210372348321833),(1355,15532667476201741918281),(1356,38387453524891685003911241),(1357,140754602934383),(1358,16644251734),(1359,131957033074761),(1360,140754200207561),(1361,103367511472574634463518793),(1362,111225344864159682825420845),(1363,1153058409979388057),(1364,111225344864155832655814697),(1365,140754200109225),(1366,34155954825249611298766895),(1367,109962908074121),(1368,13208440776058035019846),(1369,136903627710633),(1370,140754603081950),(1371,14093884498194169995367),(1372,16644751479),(1373,2576170576490284032236265043787782),(1374,314470925970277396722475245613),(1375,519972560441794387891579454375607220174854),(1376,118761551593565),(1377,102265050865717),(1378,106691540900119108827791428),(1379,2393596711475411629306548742307908),(1380,309521886228262383120697229360),(1381,103367511432038939215175750),(1382,2576145827663652890332513010057222),(1383,14056950460605660848198),(1384,1603389776487841893),(1385,38388006967746293205008420),(1386,1711436585461702716),(1387,136903493492905),(1388,4686036006804967432240),(1389,15237506058024617959494),(1390,136904298799273),(1391,136904835653801),(1392,6862945435895573422120),(1393,136904768676053),(1394,15385147564608570368041),(1395,19948973304261589440970756),(1396,107598382910851808959569961),(1397,2535581006038903810694674125193236),(1398,119860458913820),(1399,136345952133193),(1400,77380587624853981760258256),(1401,309521885637935051961773850653),(1402,102763306745121806009704468),(1403,109962437656629),(1404,10200981545),(1405,38388007008284187879596092),(1406,4686036006805302992956),(1407,11275264053),(1408,1715941285406097502),(1409,115154538258862062290378790),(1410,1135023659967553589),(1411,127556771979416),(1412,117659824472089),(1413,138550545711129),(1414,6678293380561520746581),(1415,139650057355289),(1416,131953475846169),(1417,13208440776058035019814),(1418,13134590746619634556964),(1419,13134644792563942072356),(1420,140204713124072),(1421,116560312827929),(1422,1157562008532287552),(1423,1157562001888510016),(1424,1157562001754292288),(1425,94565584109617),(1426,94565584126001),(1427,954857686586523697),(1428,9482747944760381505580),(1429,77682671163477045294276657),(1430,37222724812863249621064071310218141761),(1431,9482747966750479745108),(1432,9482747982143776850032),(1433,136902687924376),(1434,14020097521898190544941),(1435,9482747973347549511776),(1436,17114800186),(1437,37783433377474536360345636),(1438,314466089639638480372413890592),(1439,42041886154685317175639658748159852576),(1440,954862637341638700),(1441,102765372843515057560789065),(1442,114857140193218324866244716),(1443,240188780625134525141582323732),(1444,115154796441209404350152724),(1445,309517654397539377514107281445),(1446,114853561236600261303566360),(1447,1720444884832018479),(1448,12080414745),(1449,17046626357),(1450,12080431129),(1451,14020097521898995810349),(1452,123157382692889),(1453,127246120690711298348589129),(1454,1157565306464035014),(1455,309519165960682791220285775897),(1456,309514329408777539721235734548),(1457,107900983296126195266633801),(1458,1607853793696514108),(1459,534854477731978012912031408188),(1460,136904768659608),(1461,75263491475782361873563672),(1462,309517654618958859791048974396),(1463,15237542078024470143046),(1464,262473817026211141840734928902),(1465,2924887),(1466,762647535731209033245463379988),(1467,140754200305816),(1468,262470492037476334439774601220),(1469,132506721820841),(1470,106389051217824415410814993),(1471,83571407511576),(1472,314474552304946820050600886332),(1473,136905372278936),(1474,13134568225872584187940),(1475,108203214751036998446268454),(1476,16980074677),(1477,102762421346442267177754649),(1478,4685981958111478079561),(1479,9372067508911399936200),(1480,13134590743870720876589),(1481,1135009920971153461),(1482,8265105225301822939236),(1483,529898789746523374932995088436),(1484,34156213151735781605679149),(1485,1121528813467664553),(1486,13171538285659498971196),(1487,812122821726079750339444654148),(1488,9335174018563144925248),(1489,13134550210372348321813),(1490,7221379649562506678158902690349109),(1491,1855540227859841060),(1492,2393581855892634958362446972370964),(1493,12544781314024360525892),(1494,16644784332),(1495,138551014957109),(1496,1157562000948854848),(1497,14056927950304977789001),(1498,102816485187737),(1499,309521885268959629844599250964),(1500,92365822369845),(1501,1144006672785088565),(1502,76775644991608310876930088),(1503,1157561452132696160),(1504,1157562001888378944),(1505,140754468577468),(1506,102763085447249917576388681),(1507,8855446054062535483441),(1508,963886881912397913),(1509,1080981566702592086),(1510,110512596787337),(1511,107599010140682712871411717),(1512,8855247895676850700337),(1513,9372026976513745936448),(1514,98962757918761),(1515,1720444885033295959),(1516,1143997876692066345),(1517,70125667485961969869332633),(1518,139650057355305),(1519,12080431145),(1520,138555110064237),(1523,98962891939877),(1527,68727060930662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296182,get4 s2296182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179a28fc37704ed 0x121c2e080f302f2 0x1f6c290848505b2 0x118a243c2210686) (w 0xb541f2834f1186 0x145430687a7049a 0x17b42f482ef0b46 0x289424381a107be)) (q (w 0x29341f688d90566 0x8841a187db1632 0x21c44dc8bc912aa 0x216c0c387ff115a) (w 0x18dc4bd811b090a 0x88448b41878ba2 0x255421081db05df 0x21c43ed83ed1372))) (q (q (w 0x12843ff88ad11b2 0xcdc275886f14de 0x120c4bd8637030e 0x25422c41878ba2) (w 0x61e5a98aff030e 0x174434280951572 0xacc4e54187830e 0xf962cc868a8687)) (q (w 0x1ed2243c1f10995 0x1382290c4e909d6 0x12443e5456f8752 0x124c3d445718fb2) (w 0x1fc5a345918fa6 0x17460fd84ca8b33 0x18660c3898b0e15 0x1b023edc9d90fad)))) (q (q (q (w 0x1d7a42dc733036a 0x1e4a438c76d0926 0x2282461c7a10926 0xd3447148a18116) (w 0x20f427d84d1075e 0xb1c2cc434d8712 0x20f6383879d075f 0x13246cc4a515e5)) (q (w 0x23ac35f4917809e 0xe5c1d7493d8d82 0x25ae3d286a312ab 0x262e3af89550d2d) (w 0x1eb43cf89550d55 0x236607788d89373 0x27662dd85db1201 0x1e4c3d682d30f49))) (q (q (w 0x1dcc3a486c10ebe 0x2cd43cb4a258caa 0x172c26e879f0dba 0x26b431c863f100e) (w 0x28962588a25072e 0x1f143ec84ab05a5 0x1e3c367876d0f42 0x2a3e51286630eae)) (q (w 0xe5c4d6881f09b9 0x2bfe159883495e7 0x2d4e1b281e1106d 0x27da5f1c0ef094a) (w 0x7841694be5810a 0x5a459e4be9894a 0x7dc0f686e90e46 0x2b843584b3d8382))))) (q (q (q (q (w 0x298c397870895c3 0x2fb607283be97d7 0x21ac3f7897d11e1 0x76c36648f18442) (w 0x77c368497d8d62 0x2a5244ac8950e12 0x2b2a54ac22110d6 0x3ac2844bf1872e)) (q (w 0x3b45be4bf381c2 0x1de4053805c81db 0x177c480405d8152 0xd7c03f89748153) (w 0x2df649e86cc92eb 0x1a5a5a9c0ef16a5 0x1cda5fac6a5046a 0xcc43c94bf7952a))) (q (q (w 0xd3419d4bf98f56 0x2194353434d83e6 0xce434f898b171a 0x1aa4352868d064a) (w 0xbf40e081d903ae 0x1fbc4358ba497f7 0x1b142e283ed0442 0x8d427782f10936)) (q (w 0x1ae435f8397058e 0xce419886c1177a 0x1b2c36786c7064a 0x23aa5d2c2fd035e) (w 0x2df25fec7cb0ee2 0xc9449e4b7d92fa 0x6bc365897d0d9a 0x76c46c493d85a2)))) (q (q (q (w 0x210c15683bc91b3 0x18c407280f30bbe 0xe5c4bc88370e4a 0xcc435f4725894a) (w 0x2eec49e81af0d96 0x884090493d974a 0xbc437d87010243 0x1bec1cb82c7046a)) (q (w 0xcc45d2c6fd0dea 0x1c0c35883250672 0xbf449e87070e16 0x2eee5e1851e927b) (w 0x1bfc5ffc1af0d85 0x2fdc2e2493d927a 0xb1c11a83f905e2 0x1ccc3958731072e))) (q (q (w 0x1ce419283390662 0x1cf43a086b50e6a 0x24f617e893d0de2 0x23ac0f08be50d51) (w 0xd7c2e38bf097cb 0x1a822e3c23501de 0x7240f0871b176a 0x30063f6879497ef)) (q (w 0x300e1108a8707bd 0x24f4602c0a70355 0x301e3f68730927b 0xcea604c7ed0f41) (w 0x265219dc2d1012a 0x302e26b8b4f0896 0x22da606c18b025d 0x23843e74c0f804e)))))) (q (q (q (q (q (w 0x137440e863b181e 0xcec3e48323072e 0x141219dc93d05fa 0x5f406381a30216) (w 0x16a42b480db0162 0x12b4227826f1086 0x136446a84db0426 0x67c2b9858f03b2)) (q (w 0x175c1aa80ed077e 0x8d417b85cd0b86 0x2c60778397171a 0x2c206dc3f10f81) (w 0xe5c17b881d0c76 0x25643ea40b1846a 0x1c8c05886a9069a 0xbdc40e863b135a))) (q (q (w 0x1da45fc8235072e 0x1f243ce88550632 0x1c1c3c387530cbe 0x24f408d82fd0676) (w 0x49a076cc050e7a 0x3b43db410b8316 0x1e9459687a881db 0xcee5ca87be833f)) (q (w 0x8d431f85cb17e1 0x25ac3cb434d935a 0x70c34743558e02 0x2554352496b838e) (w 0x255638187990f4e 0x1a725cacb970e09 0x2e5e0ec871517f6 0x27661af89d911f1)))) (q (q (q (w 0x2fe43af869f0f52 0x2fee19c832505fa 0x30463ae8b8d0f35 0x1bec34783970b8d) (w 0x1eb22e3c6fd0dea 0xa9420b84210ba2 0x67c3d482b3088a 0xfb424b84050f4a)) (q (w 0x6140cf45d18ebe 0x4bc0ae818b009a 0xc945fc85d102bb 0x20622e8c0ab0672) (w 0x1d9c11083d903e6 0x125c202833b1302 0xab434c481987da 0x84c1a780e50c96))) (q (q (w 0x7cc11a81d700ba 0x1c144c087670dce 0x4bc0b0818b030a 0x12b4257844f1032) (w 0xc9445988e109b6 0x163c16380ab0672 0x13c2e2886b0b9a 0x26b43918203009a)) (q (w 0xe5c26e881d0c76 0x1014606405d85fa 0x1d745c6879b1033 0xce449e85d100ba) (w 0x17605580ed0662 0x12c266834f0b25 0x1f1a2e8c2fd092e 0x7cc2e8818100be))))) (q (q (q (q (w 0x175c31d89ad0e46 0xe5c17985c3103a 0x1d943d382c717fa 0xbf402e87030f32) (w 0xcc419c8325127a 0x2fec1aa405d81da 0x3bc19882fd080a 0xc940ae83250d3e)) (q (w 0x1a9a02fc0ab0672 0xb1c4c58599171a 0x101460881f3872e 0x7cc0c089b88b33) (w 0x2c434e41f391d6 0x1d743b786530e8e 0x2e5c02f859903e6 0xc9408d82fd0b8e))) (q (q (w 0x1744aa83310672 0xcc4192893d05fa 0x20645e9405d81da 0x24f4055805d0e66) (w 0x30140768339064a 0x1ec451c87b480bb 0xfd44c7405f880a 0x17c097818b0f6a)) (q (w 0x2ac4b385c90b5a 0x8d4198879505fa 0xc943d183390ec2 0x17cc11085b8825f) (w 0x7ce163805f0f62 0xb1c11082811471 0x17409787b28503 0x49a02ec93d01da)))) (q (q (q (w 0x1743eb40ed8c1e 0x1f4c1108b9e825f 0x4b42dcc4050f8a 0x2ac4b385c90b42) (w 0x8d419887a105fa 0x1ebc09783390eda 0x1743dd87cd012a 0x11142f8405d927a)) (q (w 0x4be1c989fa8157 0x1a3a2e3c83d0d51 0x7842e8c8950072 0x6361c4818c8be3) (w 0x2cf21c4c1af0d95 0x6a435487ab01de 0x1b2c38388b9012a 0x297c3d543898712))) (q (q (w 0x1eaa41ec79d0faa 0x1c1c3ce87d517ca 0xe261c48095107a 0x1b2c49ec1af0e0d) (w 0x26065a386a892ab 0xbfc16389551172 0x2543d5879d072e 0x26024c5c38900da)) (q (w 0xe5c17f82c7010a 0x25441e87ab0e0e 0xe24036898b0f3a 0x20f61f98a468713) (w 0x24f24c0c1ab1279 0xe2436589810112 0x1bf21c4c7b70e7a 0xe1249ec6ef135a))))))) (q (q (q (q (q (q (w 0x2e34373438586ea 0x1bf24c0c6df0dae 0x2084353498b9042 0x1c1404a898a931f) (w 0x13bc0d787030df6 0x262e1c4805d093a 0x1b1c04a88210d81 0x127427786c90d7e)) (q (w 0x262e1c4805d1316 0x1c0a4dcc1071505 0x2545e481af174a 0x1741c4898b128e) (w 0x27ee1618264928f 0x1741c48947093d 0x251e4c5809516fa 0x1de24c5c40f1071))) (q (q (w 0x6fa59ec0870046 0x119420b84d111d2 0x704470863d0bee 0x11145e886fd07da) (w 0x2e5459e88390e0a 0x23a63ff84ef0e06 0x84a470c82b11c1 0x23a44708b7d8b0a)) (q (w 0x1bf459e868f01de 0x1c0c5ca870517a2 0x20b2474c7ff09de 0x1b440c6868f12d6) (w 0x20c42c78417084a 0x90449e84b10c82 0x1c141cb870111d2 0x6bc38186fd17a2)))) (q (q (q (w 0x251c04a87ff09de 0x1342474c05d0712 0x1e4620b84610f22 0x23341ec82ab1309) (w 0x80c1098bcd0f22 0x7645c886af03e2 0x175c2f2860901de 0x2cf4470868b0b0a)) (q (w 0x1b041cb86c907da 0x17404a8bbd0d8a 0xe2441c87ff09de 0x4444f047918d8e) (w 0x154c2ae8501026e 0xb3c1f481570232 0x14bc2d681bb1722 0x18e431e858110d6))) (q (q (w 0x12c40ca89ad0c82 0x1b143c8824115c2 0x20e41f686c7088a 0x1b0435886470d6e) (w 0x13bc47486c9012a 0x4de1c489470ffe 0xe1c5f5891b0e49 0x1b445a9868f010e)) (q (w 0x8d423c844b089e 0x12941cb83051532 0x1c2437e87010dea 0x1c0c32486f30dee) (w 0x25441c83ed035e 0x1a2c1a7827082af 0x2364225844f0e4a 0xe5c1828a99046a))))) (q (q (q (q (w 0x25f436086c70d72 0x1adc32386b10d9a 0x4ac04a81570d76 0x20e41f6813709f2) (w 0xe2402e89470ffe 0x2544108732826f 0x12dc59081578e72 0xe2402e8731093a)) (q (w 0x2f4c4b44387826e 0x7c41c284d0889f 0x2c545c884170daa 0x1ad408388e10bca) (w 0x2b0c0d144d18e72 0x86c173818d00da 0x2e441ef84170daa 0x18e42b9886b162a))) (q (q (w 0x12c40ca89e30c82 0x1cdc08384d10e1a 0x2c8437886b50e72 0x127c1f6849d096e) (w 0xe1c04a8733072e 0x63609b805d0712 0x1ccc4758baf13cd 0x1cfc39886f1012a)) (q (w 0x292a1c3c137031a 0x134639f86d50e8a 0x1a4c38a8b011295 0x1ccc1cb86f10f0a) (w 0x20a2a9c73f012a 0x88c14382cf0a66 0x21ac403852f12be 0x153c32086390ae6)))) (q (q (q (w 0xb442528099018a 0x2b3c4a64083832a 0x1c3439780830d26 0xc1411a84d10aa6) (w 0x41c04a8733072e 0x4ac39c87370e56 0x1ffc41c84f907da 0x63439f84a5070e)) (q (w 0x1cb439486b50de2 0x2142041c389026e 0x26940bb80ef038e 0x4de3d387a90d3e) (w 0x63634e8bf517e1 0x1a9209bc1370d81 0x20ba143c69d131e 0x5dc597438785fe))) (q (q (w 0x71c10983870d7e 0x163c2ef828701de 0xe5c45986410c7e 0x9042588095026e) (w 0x13bc45c84b71712 0xe2402e8083093a 0x2c840ab8730826f 0x127425b87ed026e)) (q (w 0x4de1c4805d0106 0x7040fa8a250481 0x55e5e488af176a 0x1d243d28be90d3d) (w 0x1e4c36087730caa 0x632268c7ad0ebe 0x1a8c34b8bf50242 0x636345869d0d4a)))))) (q (q (q (q (q (w 0xd7c1c38b5b0bb5 0x2f8c3cf87c30ed6 0x55c2688397031a 0x2c3439941579792) (w 0x12740ab8b210e62 0x116c20180950fda 0x127c24e813709f2 0x20e1c4805d0106)) (q (w 0x4de39a81af0dfd 0x1e8a0abc0830d86 0x11143b08095121e 0x45c293418d8f66) (w 0xaec3d885b107d2 0x38413e818d047e 0x17dc109846b01d6 0x190431e858f0b5a))) (q (q (w 0x1ecc22289a514f6 0x5dc1f686570eee 0x2e2438d81c70962 0x2cdc0ab88b90d42) (w 0x17425b849d093e 0x20c39a86c30712 0x300423a8bb6831b 0x1b845fb847b0d42)) (q (w 0x2543d887a308f2 0x127c4a483ed0ec2 0x6343dc84a502ae 0xe2404186c30e6a) (w 0x2604372408380ba 0x6365ca870282af 0x1da43ce834d0e45 0x1aa457780b0869b)))) (q (q (q (w 0x1d4c32f87c90ed2 0x1f821c4c11b0f0e 0x62c374804d0866 0x2a0c10187cf021a) (w 0x1eac3ce834d171a 0x1c1c5e487c90ed2 0x1f0402e8095116a 0xe243d5434d8106)) (q (w 0x20c04a8707069a 0xe2660787ce869b 0x1f243d5879d1042 0xd3402e8095116a) (w 0xbfc2e343e98106 0x10ce3d583970f3a 0x1ba2268c40713f5 0x23842f285fd1722))) (q (q (w 0x80c02684d10f9e 0x14a408885008a67 0x31c0a880590346 0x235c16783c30166) (w 0x14bc2ef8213037a 0x18fc2c785730b02 0x26b454586410c72 0x14cc39184b1032a)) (q (w 0xe5c32f87530f0e 0xde2063c1d901de 0x17945c886e903e2 0x134427d87cf11c2) (w 0x1f3a0a8c203009a 0xbac0b08ab1113a 0x163c29785ad0426 0x26b432086390c7a))))) (q (q (q (q (w 0x54439184b1032a 0x1aa407781d9018e 0x10cc11e87c90f56 0xd3401383e9012a) (w 0x1c1c02e80830f82 0xbdc11a875c818f 0xbae2228b9882a3 0x1cf21a6c8d50345)) (q (w 0x303c3b440c7818e 0x22ac17b8be1046a 0x18e431f88070b96 0x1341018723135a) (w 0xde63ea839701ee 0x8d417b881f17ad 0xde405780270ed2 0x297c3ce8087072e))) (q (q (w 0x135445543798faa 0x303c3e08be10f9e 0x12941bc83050ed2 0x101c13243798faa) (w 0xf0401387cf0556 0x20ac2ef876913c6 0x23643138631060a 0x1aa4077894b06ca)) (q (w 0x8f43d5839706f2 0x76c25287c9012a 0x20c02e87070faa 0x1ec2063c73d018e) (w 0x31c3db42658442 0x574202819e818f 0x5420aec7a701da 0x3b40cf415189ba)))) (q (q (q (w 0x172c0a8419f8f4e 0x26b4579863f0f32 0x20640cf8379872e 0xd321e0c2030482) (w 0x18ec19d81d7021a 0x207440c81570ae6 0x1b40a880ed0b9a 0x2f43e34151872e)) (q (w 0x1e6452f88190416 0x3dc057815d02a2 0x31c04a83c1009a 0x31c433805d0106) (w 0x13e205ec05d0106 0x1ffc41c8405116a 0x20c06380bd02a3 0x219c5e440bd80ba))) (q (q (w 0x25406380bd02a2 0x4a205ec05d0106 0x9520a8c4050306 0x88415989a51332) (w 0x1e9c3c9875f0f52 0x127c19d83ed06f2 0x134101824102a2 0x1740418095018e)) (q (w 0x9c043828e82bb 0x60c5e4815c8307 0x2f400a8021004e 0x2f6041805d012a) (w 0x1a920c1cadf093d 0xe5c2cc8799075e 0xde607789d8869b 0x1a7c3c9875f0f52)))))))) (q (q (q (q (q (q (q (w 0x206424f834d075f 0x17405e809506aa 0xa2a1a6c083018e 0x8f41a683c18812) (w 0x20c063805d012a 0x1d443c180b0869b 0x2c635387670cba 0x2c41f4c0ed1659)) (q (w 0x2c942f340b18236 0x7641e180ed0bc6 0x12c35282b301de 0x67c1cb80b10afe) (w 0x2b5c04a84050676 0x31c08d834d1072 0x2f22058c0bd0106 0xd3604a823d0782))) (q (q (w 0x2b5c41c8405033d 0x1d941f48766833f 0x101419d819f060a 0xd3441c8ad7012a) (w 0x20c063805d0162 0x166457987988163 0x544120849f075e 0x2f241aa804d0406)) (q (w 0x9c04a8021017a 0x17406380830162 0x2f4052828e817b 0x20c02e80b1004e) (w 0x219c40c818c8163 0x20c063805d012a 0x10140c640bd8162 0x54641c8ad7012a)))) (q (q (q (w 0x9c37a830b02b9 0x1bec05e80150042 0x31c04180b102a2 0x2f620281308163) (w 0x2a0c24f81a103e5 0x1e8c3d887b30602 0x219c3b04151812a 0x1c6a0a8c79502a2)) (q (w 0x17d431d89a50c02 0x1d843da805f165a 0x54441c8ad7080a 0x1e8c37f87b10f66) (w 0x20c06380b1012a 0x2dbc2cd40b180ba 0xfc4180822104a2 0x2f436a4151846a))) (q (q (w 0x113c3958a83021a 0x1ccc39887370e72 0x113a0aec867012a 0x63641c8ad7080a) (w 0x1cac04a81510e65 0x1cc40ae8015004e 0x1ce43788737031a 0x20c02e80c70162)) (q (w 0x31e5c687ce8163 0x31c3ae88210ecd 0x1a9445c87ca818f 0xacc41a835f06ba) (w 0x1d943e382c70442 0x1eac1cb80c70f32 0x2c45e4810b0676 0x31e3db8083012a))))) (q (q (q (q (w 0x1f3a0aec4070515 0x1eac3e4879d1042 0x25411e815d0f6e 0x1fb4063805d0106) (w 0x2940d540c78162 0xa92063c0c70162 0x1ea422282b3084a 0x5763d387930ebe)) (q (w 0x20842ed8b5b0ecd 0x6361cb835f070e 0x6343ae8b8d165d 0xd7c1108afe831b) (w 0x1e643b2804b058e 0x5741cb8287031a 0x10141f68bc902ae 0x17cc4358a7482af))) (q (q (w 0x1b8459b805f084a 0x1ecc3ca87610f46 0x12dc44188b902ae 0x25422784f90676) (w 0x219c24f849d080a 0x20c05887ed018e 0xecc126405f80ba 0x2c611a89668107)) (q (w 0x1f12063c05f0fad 0x55e11a89670242 0x1f120aec2ab0c25 0x6bc3a0418d87e6) (w 0x67e02f870b0d9e 0x1c9c4f38bc9151d 0x2ed423d87d91292 0x1d040cf88b9012a)))) (q (q (q (w 0x17c063805d0f76 0x1ebc0ab87cc83e7 0x17c3d086cf012a 0x109447f82d682af) (w 0x220c3e987c50dda 0x55c3b689490806 0x1f340c681ab00da 0x1ab41af849f0d9e)) (q (w 0x7cc04a87af058e 0x17406387bb033e 0x1ebc17f805f0f42 0x17c3dd87a1012a) (w 0x269c2ad88da82af 0x1064223891905aa 0x272c563856d0fde 0x16e4159859b0b3a))) (q (q (w 0x1bb405e849f0fa6 0x8d45418221021a 0x1e3c3ab815107e2 0x1eec17f87cd0f8a) (w 0x31c04a87af058e 0x17c3d0805d02ae 0x63453e849e831b 0x17c06381570236)) (q (w 0x5444c8418d80ba 0x63400a80270eda 0x1e840ab87cd0f8a 0x24dc376415180be) (w 0x1ebc44182b3046a 0x88404a84f90fa6 0x12741f684050616 0x1c2c433849f0eda)))))) (q (q (q (q (q (w 0x55c3e287cd02a2 0x1eec02e87a1018e 0x1fb40cf415180be 0x2b5c147415782a2) (w 0x5440ab80c7031b 0x20345c8419f80ba 0x29407686ed1656 0x22d435680ef033e)) (q (w 0x1f4c27c84b70f1a 0x20e420287c50f9a 0x1fb438580c70ffe 0x1eec3a0815102ae) (w 0x1b5a02ec05d00be 0x25fa063c6e30442 0x2a1c5744151844a 0x132c2668417069e))) (q (q (w 0x1f241fc876882af 0x904036828c833f 0x1f7a0f9c4b1168e 0x15a40be425186ea) (w 0xa1e02c80451006 0x2a2c31c820f1469 0x2402107c4a512b2 0x7ec4cb433b8616)) (q (w 0xd560398992869b 0xebe5668abb09ad 0xfec110885f0499 0x2a2c24481f28783) (w 0x1b4a0f9c35f01de 0x6fa1f4c6eb0392 0xc142c940c18182 0x232446341bf872e)))) (q (q (q (w 0x136a219c42502e2 0x28ba227c2a1053e 0x20ec10944d180e6 0xa1a26ac1711202) (w 0x2fb2143c3c502aa 0xacc30d44fb8736 0x1882297c3fb084a 0x1c1a299c171084a)) (q (w 0xf822a7c6a9115e 0x154e31683e18bd2 0x29722adc40509f1 0xeb4139c27306ea) (w 0xdd60c18ab3125e 0x156e571855b1099 0x1ab22aec36b0d41 0x15a60f089f7010a))) (q (q (w 0x1a122bfc4b70f01 0x19f22c0c05d0362 0x2c6c33c45938362 0x16e624581a28b33) (w 0x171e33984330cfd 0x1a0c2e388750cd1 0x16044f88b831666 0x25b22e3c05d0cd2)) (q (w 0x176441587ef1252 0xd7c340833b0bae 0xc2c332807501de 0x173611089ae80eb) (w 0x140d089df0fd1 0x108c2e684d10832 0x8841fd8a9704aa 0x18ec3f785a30cfe))))) (q (q (q (q (w 0x19b44fe86390c7e 0x190c33886750afe 0x2ccc33982b30616 0x1744f88b830d06) (w 0x2ccc341867300ea 0x1742e389f11706 0xe6c56640758b02 0x5f62b2817c89a3)) (q (w 0x1b0a03ac1b100e9 0x1d42c945658506 0x66402e859900ba 0x25e44d0862680eb) (w 0x1a1c44b84a506ba 0x17403a81b10cfa 0x1a0c5c189f080eb 0x160403a81b100ba))) (q (q (w 0x1d60cc805d0b32 0x134626b84d109b1 0x2c442bfcb830e79 0x19bc0cc89c513e2) (w 0x17403a87350b03 0x1c545c9872e80eb 0xab460586808b27 0x19b22ccc673056a)) (q (w 0x16641e245c79712 0x7cc41585df0642 0xbf42c2858d0cf6 0x5a45398213167e) (w 0x19a426780ef06be 0x7e40fb80ff0cca 0x19c425b81a90382 0x904258867d0c86)))) (q (q (q (w 0x1354334428d851a 0x7dc077835f0616 0x1a0c33286730382 0x2e0c4528b33034a) (w 0xa3633e828d0cce 0x166602e80751195 0x19cc2e6c8f70cfd 0x19ec2c383210fde)) (q (w 0x13141cb8213093a 0x133c07781f302d2 0x7b407f86650cd2 0x16640e081f903ee) (w 0xa34036867d096e 0x17434280750cd6 0x5dc4d1814a83e7 0xfb4341867f0d02))) (q (q (w 0xbf424e849f09de 0x1d4335868503e6 0x1fbc2e641f380ba 0x3bc1af833b0bb2) (w 0x2ccc34186650ce6 0x7cc3338b83114a 0x19f4342828d00da 0x7ce03a805d0cd6)) (q (w 0x1d4383428d836a 0x24144e28704898b 0x7cc14686b1098a 0x11320f9c0750dfe) (w 0x16c42f08527095a 0xf82146c2bd0b66 0x7ca13cc27904fa 0x1fbc49443e1834e))))))) (q (q (q (q (q (q (w 0xe6c27d8a8b0bb2 0xb400780a2889b 0x14dc44980cd005e 0x161c2c4882b0a8a) (w 0x5c426a82130b0a 0xc34078835f089a 0x1744f4400f838e 0xb60f983e103f2)) (q (w 0x256a0f9c0390cd1 0x12e213cc42b04f2 0xaf420e82210aa6 0x4bc1e282791086) (w 0x14342da835d094a 0x9e644f84b8825f 0xf8639180390d51 0x177c26b82870425))) (q (q (w 0x18cc318882b0b1e 0xa1e0e489790c4e 0x1ba2262c05d0d09 0xa1c39144fb94ca) (w 0x2a2c1c9839b09f6 0x197c3ea84a506ba 0x3c40da87870ea6 0x1f02143c4c5061a)) (q (w 0x84c0b1816f025e 0x18cc318858f0bbe 0x2a2c0c989790736 0x1f54252835d03be) (w 0x3c43c387530cbe 0x1c1c14384c5061a 0x1ac2097c02d00ea 0x27140da87051706)))) (q (q (q (w 0x143602e82878cd6 0x19940ef81f3149d 0x9e426b41f383c2 0x11fc240843f082e) (w 0xe43714279894a 0xc844a4447f8d46 0x154e36086b90a6f 0x154c5998b830ecd)) (q (w 0xf1422f809d0aa7 0x16ec2ef84d70426 0x18c4415858f0a2e 0x12f431386330c5a) (w 0x3c41868a3d111a 0x143402e809d836a 0xb440978075005a 0x145e1ae84a509a6))) (q (q (w 0x19c432182d30cfd 0x12940f986730cea 0x844564867e8b13 0x2e0c34189010566) (w 0x19cc18585890cce 0x19ec31885370bbe 0x145c0f988eb097a 0xb402e84a506ba)) (q (w 0x145e26982d1025e 0x1aac21989250dd5 0x13e424d83410f86 0x2ccc5c1876b0fa2) (w 0x143434381b50d9a 0x145c02e812f00ea 0xb626982d1005a 0x3bc066813d0425))))) (q (q (q (q (w 0x7a40f586690cca 0x163c0d581a700da 0x7cc4bc86330a92 0x104c00f412f86ba) (w 0x235c2688c0b02b2 0x24b416e848d043a 0xad431685bb0afa 0xe4c18586310bbe)) (q (w 0x189c41584a509ae 0x90423a835d12f2 0x19cc185820f025e 0x7cc475867b0a6e) (w 0x134c02e86430ce2 0x2741ae84b7005a 0x129425b84d300ba 0x134c262401f86ba))) (q (q (w 0x302c025409d803e 0x58402c87cf04f2 0x27cc26b821308be 0x18e42dd83c50556) (w 0x21f431685870bb2 0x6ac446806d12f2 0x197c3a980f1094a 0xc3410781b50d96)) (q (w 0x7c27b809d06ba 0x143200fc4d3096e 0x7c26982d100ea 0xb4403a801f0e0e) (w 0x2e0c366401f89a6 0x1c8a02cc687036a 0x126a04ec7d51712 0x1aac1a0805909f2)))) (q (q (q (w 0x2e240d3868703d6 0x4be00f84d300ba 0x220c33481050cfd 0x134c02e81b50d0e) (w 0x221a09ec01f005a 0x3bc1af830b09aa 0x19943398683038e 0x199c4528b331706)) (q (w 0x7c269805d0d0e 0x4be09e812f0482 0x11140fa89e50549 0x1f0c3e582b30d56) (w 0x126c3b583ed0682 0x1b343e884f91666 0x23a107c4d300b2 0xb440d381ab03f2))) (q (q (w 0x17409781a7041e 0x4be09e801f09a6 0x83e269805d0d0a 0x14042a385bb00dd) (w 0x58c0b785290a26 0xc4029828c843b 0x177c0668b8b078a 0x163441585450fde)) (q (w 0x87410985850b0e 0xe4c00787c1021e 0x1aa41af844d1516 0x1ba403681c103f2) (w 0x12c444181ab034e 0x2743a9865f0f0e 0x3e18680f10faa 0x3a04ec8830dd1)))))) (q (q (q (q (q (w 0xb4097820f027a 0xa1c383400f803e 0x1d402e800f003f 0x99a007c4d305a2) (w 0x19f2016c3210806 0x134c007805d036a 0x1d40d386fe821f 0x4be00784d305a2)) (q (w 0x1ee412082651465 0x1b842d581f703d2 0x17a453a413d861e 0x1ed421488dd0c5a) (w 0x83c31a87b8841f 0x1d843da813d02e2 0x19f43db8b331706 0x43c09786c30382))) (q (q (w 0x17416880750dfe 0x1e9a007c00f09a6 0x188a087c7a915fa 0x7ac345412f87e6) (w 0x10940a5413d8d66 0x2f2c087420f820a 0x10b42f58b84821f 0x1da437487c11102)) (q (w 0xfbc52a421d8f92 0xfc45d44265888a 0xa1e300872284f3 0x684140428d92aa) (w 0x19fa15ac3011506 0x259a1c9c17715b2 0xbf433f82350242 0x247c24e86730cf6)))) (q (q (q (w 0x1a0a226c4f51256 0x1a04007844d0726 0xccc4de849a898b 0x134600784f1148a) (w 0x199c268844d0d05 0x13143438681001e 0xd5c25e444d8cce 0x106c40385e1098b)) (q (w 0x25b457e8639084e 0x19c40f984d1894a 0x10940a644f78cea 0x247c334867b0cfe) (w 0x13dc34384f11106 0x1a0c33985750d02 0x46c5c18b33036e 0x5360078199089a))) (q (q (w 0x2e0c3418a2715f9 0x11364f881db0d02 0xa0405581a1174d 0x19fc1f682350442) (w 0x126c17e86810cf6 0x1a1c2788a45123e 0x2ccc3418673089a 0x53433589f11706)) (q (w 0x62c094414d801e 0x534342444d880e 0x10841068afc829b 0x1c45bc44f795b2) (w 0x16ec16a8989044a 0x14061b584bd0c5a 0x84c21580eb12fd 0xfac08f812307b6))))) (q (q (q (q (w 0xb1c1ce850105da 0x15b43a887830cba 0x2d3c4ac86330b1e 0x112c31685e91452) (w 0x12f4313882b09ae 0x11ec35381e106d6 0xfb427b84790dce 0x173c27a8337093e)) (q (w 0x1b244b984a5001e 0x3c2e784f509ee 0xaec25789c88247 0x27744b680eb0846) (w 0x18ec109846508d6 0x15b42fa858f0c12 0x241a280c4450bf6 0x84c23580e101d6))) (q (q (w 0x190431e858f0bee 0x25fc101891681c3 0x3844d284db0482 0x45c0a584190846) (w 0x1114280898d023e 0x2543d640e182ee 0x69c0e080e1022f 0x83c375847b0d56)) (q (w 0x1e2c3e886cd02ee 0x8fc09186610eaa 0x13d452283b1081e 0xcdc24f83ed0b9e) (w 0xc041c640e1801e 0x15ec2d74123858e 0x1adc35d81b706ae 0x8340bb84bd15aa)))) (q (q (q (w 0x2a7c24f4501943a 0x3c2e784f5066e 0x85e10b83e68a1b 0x84c1ab80571431) (w 0x143410b888d097a 0x29ec4fa846b0836 0x16b42fb8a1d0a02 0x18e431e858f100e)) (q (w 0xec4222896d0c82 0xcdc24f83ed0332 0x106e252814d001e 0x2543d483010161) (w 0x2c62e784f50b86 0x173c27a841b0f7d 0x1f0c0a680e1001e 0x53419b8a4501c2))) (q (q (w 0x1dec26840e1801e 0x178220dc4f70e9a 0x290416a89ff06ce 0x88418085b70c4e) (w 0x1d443df87670162 0x43c163841b0f06 0x3c2e784f5111a 0xc0423a82808163)) (q (w 0x1f443e187ad0ed6 0x219c0db85750162 0x13d4070811b012a 0x3c19b85cf148a) (w 0x29ea058c199029a 0x3862528afd041a 0x2d5a087c1e11009 0x11ec371420d83be))))))))) (q (q (q (q (q (q (q (q (w 0x43c10684f70d46 0x12944b68639100e 0x1aa423d86e8841b 0x1eaa140c10f166a) (w 0x84c075809512fe 0xf641ed8225024a 0x5d2092c65f0ea6 0x10ac4bf40eb81d6)) (q (w 0x1d4c0f0812501d6 0x11ec35441258cbe 0x1ba404a87ab024a 0x2d3c22586cb107a) (w 0x163c2f4895909ae 0x189c319862d1056 0x1f042528281094a 0x4941f986ca824b))) (q (q (w 0x4960a680b10f82 0x254137839d0f55 0x135c493844b0856 0x18b441585e912b2) (w 0x1e1c3a984a50c4e 0x1ba40fa854e82eb 0x5d40878b350d52 0x5343e081b70af2)) (q (w 0x46c25280b10332 0xe243b44175824a 0xa06203885884df 0x9ba1c4c0950479) (w 0x534106812502ea 0x2a0c54e41258162 0x1ba436587c1020a 0x2c40a687d51106)))) (q (q (q (w 0x20ac5a74175824a 0x23cc13c85b70232 0x1f040d5830100da 0x1c8c25880950f56) (w 0x15dc0d3855703da 0x6640a687d5036e 0x5d408d81250162 0x6de2798af082eb)) (q (w 0x1334265837111c5 0x13cc258872303da 0x37406b83d4841b 0x1364320858f0426) (w 0xafc0db838f041a 0xfcc10787cf09e6 0x1aa40ee83350f82 0x1ba436581691172))) (q (q (w 0x1fca06bc7691106 0x1f041f68723084a 0x5c411e828b03da 0x9bc04a8027034e) (w 0x220c19a86e901ae 0xb4400787d50ed2 0x534058812502ea 0x35e0f08bb68163)) (q (w 0x8842108a4907c5 0x5d627a840e824b 0x1b404280d70d49 0x6de44f810e81af) (w 0x1f2c25280d70355 0x25419b8a450f4e 0xb6a06bc00f0f92 0x16ec4ac80eb02a2))))) (q (q (q (q (w 0x18cc316882b0b1e 0x7841b5810f0c4e 0x129403680850d4a 0x6ac163874f0cb6) (w 0x108431084430892 0x24ac1f687c702ee 0x1e9c3b28337093e 0x3c36387c90f7a)) (q (w 0x53405880d7094a 0x1f2a075c14d012a 0x3ac00787c90a7a 0x219a075c14d0162) (w 0x3c3e48765066e 0x53405880d701d6 0x127c0ba849c8163 0x3ae0cd861681af))) (q (q (w 0x2554007833701ad 0x546058814d047e 0x5d638481af0d99 0x1bd427b892b0e09) (w 0x13dc364420d8e02 0x6bc57b86c51256 0x5d40a88955041a 0x3c0a68337148a)) (q (w 0x1c0a0a8c0b112aa 0x54605881511772 0xc0454181a101d5 0x13dc11087050f52) (w 0x15c07a40eb894a 0x43c308821308d6 0x16143048627073e 0x2ac4d484270a9a)))) (q (q (q (w 0xfd40708a2109a2 0xb1c1808235088a 0x1dec3d287bf03b6 0x3ac38086590e9a) (w 0x5340a8886f0762 0x15e25280b1001e 0x1f1c2108bb31155 0x21bc02b87030f7a)) (q (w 0x2c4007814d02a2 0x1f4415a87ac80af 0x15c38487c30f96 0xcdc4378a45012a) (w 0x544058814d001e 0x2ae11a8b6e80af 0x3861108ba311e5 0x1f02075c41112d9))) (q (q (w 0x2ac2db85e501c2 0x36c3e440ab8e0e 0xc0405880aa81b7 0x1f2406d80950f56) (w 0x2f6a02bc14d00ae 0x1d92055c3370812 0x1d8c3b3876b09ee 0x25411e80ab01b7)) (q (w 0x2ae19b886f148a 0x1f0414084f70f9d 0xcd43e48095047a 0xbac37440e1804e) (w 0x1f0414087cf01da 0x1f243838095047a 0x1da4013800f066a 0x3c16880570156)))))) (q (q (q (q (q (w 0x15e0a880b1029a 0x259a055c1711549 0x17a449340b18b96 0x3d659a842d0c5a) (w 0x2bf2064c0c905a9 0x1b1c44686c90baa 0x43c27a8b76821f 0x6d436681b50132)) (q (w 0x53621082ee821f 0x24944d281b70d45 0x10a43718a650482 0x22340a687bd15fa) (w 0x12c42994151894a 0x22fc49282410dd6 0x1f0c1a084450d56 0x127c1f681510f96))) (q (q (w 0x15c00789cf063a 0x90451986a682a3 0x8843738a65124a 0x1f1c3e887bf01ea) (w 0xfec09241b7861e 0x2e0c0a881b6824b 0x3c02b810f0132 0x43c5c18b3301b6)) (q (w 0x36e02b8099001e 0x8d44798a0f0b6d 0x36c2788b7682a3 0x36e02b8099001e) (w 0x2e0c58884f70e01 0x6c404c81b50d62 0x6de02b80db16aa 0x8d451c80b10bf1)))) (q (q (q (w 0x247c5848b5516a2 0xc3c0db8b0b09e2 0x2e0c5998b110dea 0x26400780db0d62) (w 0x3e02b81b50362 0x2c61fd888d0299 0x1f543e084f70f91 0x28cc35440db801e)) (q (w 0x69c53281f50e46 0xc3c11080f50dd2 0x3c0d887070f82 0x3c3e487d500ae) (w 0x6d422686ca81eb 0x36c3e78769029b 0x36e07a8057001e 0x29da07ac1c70531))) (q (q (w 0x36c0d5809905a2 0x15c00781b10e0e 0x1a0c1c98680801f 0x6de01c871481b7) (w 0x1aba0e3c3f7041d 0x8541ec420d924a 0x85627a85ce841f 0x9be1d882a3052d)) (q (w 0xa062658bc30875 0xa5e4b688291471 0x18aa14cc5550231 0xa8e2228421094a) (w 0xad615181db0be1 0xf62177c30111e5 0xe4e110834187f6 0x5421eac4f50505))))) (q (q (q (q (w 0x25b20a8c475058e 0x5fc026441194fe 0x1ba4441870682ff 0x109e149822c8837) (w 0x48a21dc4951231 0x7ec1c54123892a 0x9e624a82788717 0x2fc214ac29507c9)) (q (w 0x13cc15343e58926 0x110e1f78abc854f 0xa921bac31706e9 0xfbc0a542a587ea) (w 0x11361fa894e8297 0xeba268c3ff1529 0x121411b43af889e 0xf9617f83e4846f))) (q (q (w 0x300a227c2ff12e9 0xc2c47844d987e2 0x71e0b681c689ef 0x1c1a11bc2c7046d) (w 0xf62280c6a91172 0x3a286c2250846 0x134c4ab451396fe 0xcea289c513001e)) (q (w 0xd7c07782131076 0x14a60da85128a2f 0x2acc3b280b10f79 0x134c2b884370d8e) (w 0x14a400784910906 0x14ce00784910f92 0x1c0a2a2c4210725 0x3c0c384910a66)))) (q (q (q (w 0x15362cb84368a67 0x1b943b281dd09a9 0x220c559830d06be 0x270436387b30d4a) (w 0x12442a68437114a 0x14cc28984d3001e 0x130c00744d58a52 0x1ac226ac4d50987)) (q (w 0x1c0a294c1b50362 0x165c383454d8922 0x27140d8861916b2 0x14cc28984d3001e) (w 0x1534007453389aa 0x155e21583d88a9f 0xfaa1b9c3731759 0x1882009c0130022))) (q (q (w 0x111424884a50852 0x15d627a8a788ae3 0x20ac4ac88b316d5 0x124425284bd0c4e) (w 0x8ec2ba867d06ca 0x36e0f980db0256 0x15de0b483f70ae1 0x19cc1fc84790cfd)) (q (w 0x19a42bb86830256 0x36c332880103ea 0x129428986790d0a 0x5dc56c879681b7) (w 0x36c0d580890f36 0xfcc23c45778a26 0x15e63f6879c88f3 0x36c02e8577042a))))))) (q (q (q (q (q (q (w 0x36e28984d30922 0x1fb43cc45778d02 0x15dc06d85130af7 0x19ec5c6867281b7) (w 0x171a2bbc317065a 0x228433280ef01ea 0x2a0433e81770aee 0x1a0c27788468aef)) (q (w 0x1a1434386810aee 0x15de28980db0cf2 0x17429e87ed0f3d 0x15ee2bd84d30922) (w 0x15e42bb80db0a26 0x1a0206dc5130aee 0x19fc2bbc6830226 0x7cc422849f080a))) (q (q (w 0x2e3433d41f38cce 0x1a0c33e83750d02 0x1a1c4828a810b0b 0x199c56b867303e6) (w 0x144c26986790d0a 0x44c3cb41f381b6 0x124402e886f0f36 0x1fb426986bf0f32)) (q (w 0x144c0f980db111a 0x15e40f985130af6 0x219206dc51303e6 0x6bc33541f383ee) (w 0x108449a88aa8af3 0x211433c457b87fa 0x16263358187001e 0x199c24f84050aed)))) (q (q (q (w 0x19ac0ed85890af2 0x10142c245778cfe 0x219c24f8a450ce6 0x16242bb868709a6) (w 0x3c33c85790cce 0x15de06d866b030e 0xc9419b861900b9 0x36c28986fa8b0b)) (q (w 0x15ec10a879a8a27 0x14f43cf86bf020e 0x61c00784d300ba 0x21bc089879a8b13) (w 0x2c143cf87990b12 0x3c269805d0a7a 0x61c0078797030e 0x1c0a289c5770a26))) (q (q (w 0x8545e8870515b2 0xa8c15a8a62842b 0x21bc38187050922 0x1ffa10ac4b7042a) (w 0x85438482b589e2 0x1c04269854d00ba 0xa8c0d786c8842b 0x153610a81db030e)) (q (w 0x15342c4c4f50ffd 0x8540c384d300ba 0x153606d85770a26 0x854083857b0f8d) (w 0x93c17682548af7 0x14741f18111003a 0x5e41d78509043e 0xe7c1ce844908be))))) (q (q (q (q (w 0x61c4ac84d7055e 0x1b1a127c4a503b6 0x1742a685890af6 0x144c10a818709a6) (w 0x1b1212ac0db0aee 0x85412a82af835e 0x95606d85770a26 0x13c34c821f0aad)) (q (w 0x112c1cf839d0ef2 0x17a41f38b4f12b2 0x189c316856d1056 0x1b9a176c235094a) (w 0xa8c17688810c02 0x2b9a176c18703b6 0x10ec5a782cf0446 0x15b441581890bd2))) (q (q (w 0x6540c386270c5a 0x10ec5a78118873f 0x1b6a1d7c56d1056 0x15ac4af83df00da) (w 0x169c24743e38bca 0xf8c08a8219016a 0x15541d785e50446 0x6540c383590b52)) (q (w 0x22ac21589ff1102 0x12941cf8979069e 0x109c06a411583b6 0x21c19f82e30186) (w 0x454353836d01f2 0x25e44ff842b069e 0xbb4391839f1156 0x127c3b387a907da)))) (q (q (q (w 0xec41688add012a 0x19743a88783094a 0x21bc08d81db0546 0x16140c384d300ba) (w 0xfb412740c389a6 0x25424f87650f4e 0x46c06d858515ba 0x20ac3a7877f0cb6)) (q (w 0x18b42f4859f0c4e 0x21bc3e384211156 0x15dc0c384d300ba 0x144c10a82550186) (w 0x16a2061c0db0aee 0x8d407540f98532 0x127c3b187a507da 0x11142528add012a))) (q (q (w 0x134c02e886f0f7e 0x95406187bd030e 0x144c10a84d30b0a 0x5d2061c0db0aee) (w 0x134c02e87ff09e2 0x15dc2898215030e 0xa1a075c0c301b6 0x17d4375863b134a)) (q (w 0x1f2c3e88a3905d6 0x25429e876b0f5a 0x134c02e886f15ba 0x144c10a80eb030e) (w 0x3ae06180db0aee 0x17406182b50f85 0x144c10a818709a6 0x30e07580db0aee)))))) (q (q (q (q (q (w 0x1c1c0c380570f39 0x255202bc0c301b6 0x872075c0db0186 0x1f540ed81b9051a) (w 0x36c06186850e0e 0x1f241f8839e82eb 0x1d4c54e81750e46 0x129406d87070cbe)) (q (w 0x1f0408d87690faa 0x5d6061868501d6 0x2543d581150519 0x220437487c907e2) (w 0x1e1c32f875302ea 0x134c02e80570656 0x1c1c0ed8685030e 0x46c3b487d501b6))) (q (q (w 0x5d606187c101d6 0x1741be832b04e1 0x1aa410ac707030e 0x15c269868502ea) (w 0x1720bac0db0186 0x1c1c0c384d301c2 0x3ac0ba87d501b6 0x2222070c0c30d0a)) (q (w 0x1ba20bac37b09e6 0x8763e482eb0c02 0x93e37482eb0f91 0x36c383821d0d09) (w 0x87606187c101d6 0x1c8c25882970f91 0x2543d58769043a 0x87606187c10d0a)))) (q (q (q (w 0x1740bac32b02e9 0x1f3a12ac707030e 0x36c2698255043a 0x38402b80c30d0a) (w 0x1c1c076824e81c3 0x30c342802701b6 0x22dc3e7824f8f82 0x1a1407580e1004e)) (q (w 0x93c36540e18186 0x30c06d821d11a6 0x1804342421d81c2 0x3843e0810d0dd2) (w 0x522127c0db0e0e 0x956213822d0522 0x93e061824f01d5 0x1eac35483f10229))) (q (q (w 0x1d4c04a82150f92 0x15c19587870cbe 0x1c1c0c384d300ba 0x1da43ea868501b6) (w 0x30c3e080eb0236 0x4c2075c24f0e46 0x1b2c3748027080e 0x1a143e088d3021a)) (q (w 0x1c1c10e87cf01c2 0x3ae07580c301b6 0xafc3748407111d 0x234c0ba810d0d96) (w 0x8743e780eb0f82 0x61c02e805701c2 0x36c06187070d0a 0x14cc2c8405789a6))))) (q (q (q (q (w 0x1afa06dc4d31186 0x3ae00780e1836a 0x1f1c08ac53301c1 0x15a098c0eb0922) (w 0x247c21b417581d6 0x4c4269817509ea 0xa8c3cc413180ae 0x3c3cf879b111a)) (q (w 0x85600786fb0f2e 0x127c3cc85330095 0x124406d831d043b 0x4c41ea8131042a) (w 0x93e07080568263 0xc3c110835d1701 0x1b1435c86c3111a 0x1f2c02b8485036a))) (q (q (w 0x5d4294824f0922 0x2e0a0bac13100ae 0x5d410a80570132 0x2e041108552842b) (w 0x134c44687b306ba 0x1244242811b0132 0x1ef429982fd0926 0x1e6424887cb0922)) (q (w 0x15c10a8491043a 0x1bea098c1750262 0x15a098c1310a9e 0x4c609881758362) (w 0x85618883090f45 0x15a10ec317136d 0x273c02b424f836a 0x35e08d80d6850f)))) (q (q (q (w 0xa1c2698b8f062e 0x20fc353428d8262 0x95437342a38e0a 0x201c109888102c2) (w 0x256432086390b1e 0x21342ba83c905c2 0xe3c18b84d3043a 0xa8a15ac23b125e)) (q (w 0x87415a857501ce 0x134c24881130476 0x86c48a42a3862e 0xf2421082e111ba) (w 0x24bc42687c707da 0x1b1c11d83d5093e 0x134c1518b8f062e 0xa340988057050e))) (q (q (w 0xf0c5368252851b 0x78444685d08547 0xa3614681c90e46 0xad63718b230ae1) (w 0x972175c5c30719 0x3b4532820b008e 0x24bc1e482e1056a 0xfb456f87bd0f7e)) (q (w 0x156c571884d0aea 0xa1c18b824f0d8a 0x264269828d0e02 0x1baa12ec13100ae) (w 0x84c05581610292 0x190431e858f0bee 0x109c11684db0522 0x11141c783c905c2)))))))) (q (q (q (q (q (w 0x1b3456f87cb125e 0x1aac073888d01ae 0x9bc41f83ed0fa2 0x134c5c7849f109a) (w 0xa1c18b82e90f86 0x4c402b825d0e12 0x4c614186c681af 0x35e02b81b101ad)) (q (w 0x1f1a087c10f0a51 0x8b6299800f0922 0x1d7a12ec18700e9 0x8543b08215060e) (w 0x35c0da86ca842b 0x87c07c426f80ae 0x2d3c21d844b07b2 0x135c1ce87c907e2))) (q (q (w 0x15b441585e912b2 0x10b459a86270c5a 0x1eac3ed8a650dd2 0x1da43c3875309a6) (w 0x46c06b87d5094a 0x17a456882e081f3 0x2c1c316836f07da 0x2994374842d166a)) (q (w 0x3e4261879d0626 0x35c3ea80570132 0x3e40ba870681f3 0x3e613780d70f82) (w 0x3b20bac0d70985 0xa36100820b155e 0x25c0d38313107e 0x1e740d8870709a6)))) (q (q (q (w 0x26407c826f02ea 0x302a07cc0d700ae 0x20ac15687c90922 0x2d4c216862714b2) (w 0x13c35486e91296 0x1340e081eb03d2 0x6c41018707034e 0xc44252865f0ea6)) (q (w 0x1f543e0876900ae 0x3e606b80f90f6e 0x69c0d5808b0519 0x26426981b10e0e) (w 0x130c3ce80d700ae 0x35e13780d701f2 0x3e61ab82c91311 0x5d64b68b4f02f9))) (q (q (w 0x1c120bec2830f35 0x9be37d8533120a 0x9bc0c3859700e9 0x2e24294407589a6) (w 0x36c007879a84df 0x21c4007875c81b7 0x10dc075428d89a6 0x1b1a075ca8109a6)) (q (w 0x26b431f85cb1546 0x1b043618493072e 0x202c0758215036a 0x35c02b826f0e46) (w 0x1d74299876681d7 0x3c24886c6842b 0xa462078ae284df 0x1afc14884ef1099))))) (q (q (q (q (w 0x93c06b80eb04de 0x12c414b817c81d7 0x1e5c3cc8b890e46 0xa3421b800f0f26) (w 0x35c26984f1123e 0x10e4235417d81d6 0x177c2fb88570c0a 0x11144b6863f0c7a)) (q (w 0xc443cc83fb0566 0x1d1c3ca879b01e2 0x12c411687970ca6 0x241410a8b890e46) (w 0x3ac06b805702fa 0x3c58d805682fb 0x1d40be84d30c32 0x1d607580d702fa))) (q (q (w 0x2d620bec2df0999 0x7e04c81b1003e 0x1d4143859706e9 0x1d606b84d301d6) (w 0x3d2075c1b10e0d 0xa4085421582e2 0x2c1c105840b008e 0x26426981b50d96)) (q (w 0x35c0f6807500ae 0x15c03a80eb034e 0x264599810e80eb 0xccc522807500ae) (w 0x44c3cc40d780ea 0x43e1f784108217 0x2522116c4a50a71 0x15c08a828d865a)))) (q (q (w 0x45626980d700ea 0x14cc3cf810b0f2d 0x45420481c110f2 0x23ac361410b80ea) (w 0x6d42a980590d7e 0x8fc02b809909a6 0x42c06b81c100ea 0x134c06b84f900b3)) (w 0x22b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,163423802844818829279664062468),(7,69826907906113),(9,1612353544764841991),(14,9740061028098951421956),(15,1008905281100849177),(17,7969898749689559416977),(22,75264524570042476713771144),(28,12550774941),(34,14942214005766452543494),(36,16980353181),(37,128104446951526),(38,1425552),(42,99135754527523827993837585),(43,8523358232),(44,623997044324388179779414646849),(46,139653010366582),(47,1144037460923113590),(48,15570641041),(55,12544200349672429264915),(58,13422813249),(65,6652887870845875684063788497682500),(78,139104865394732),(84,129661463554729384641896480),(85,111225344864159682825560109),(88,54708505573081681268219977),(94,1121528809977618568),(96,119859385426076),(97,136897721016344),(99,900814489178906668),(100,841825826218405933858657837069),(103,139103053717532),(104,1535796200598241372),(105,121508719927453),(107,136904298192961),(109,8855401042257598349377),(111,703177749821822150881258446868),(112,954855485616955417),(117,136351521972249),(118,11611218056),(122,314470925933212748697324224541),(124,37783433278387097147244564),(128,3006801),(133,9298280513369201844289),(135,38387896287284599861321796),(137,4686036006804967432252),(138,636377351706754598679639744577),(139,138548733771862),(140,161631296618535),(144,6957158679035360798901875314835497),(145,12618036868861838139465),(146,309521886228262385869476298788),(149,136905372639433),(151,13134568225872583958569),(152,1153058409978576936),(155,123157382692905),(157,9445881516150320857160),(158,6973684503757633945628),(162,117110539198621),(165,38387564223370526038818852),(166,1117025212228444185),(167,66498742336053757865033852),(168,448169961333470482205019643977),(169,13208400238713585934383),(171,348491184375758212094285534785086683521065),(174,7969957320676856627281),(181,742796666782169733297973993489),(186,519972560624336068580976789735885947142150),(190,9445872495756322504853),(191,97318390276240),(192,139104932995304),(193,136903694803113),(195,974901),(196,1860053724232826930),(197,16174686377),(198,1121515068766625940),(199,131953275011240),(200,1080991465596092585),(201,4612235519708696518688),(207,136352864477225),(214,12544763301824874299460),(219,1135009922044895285),(223,106390158108042179981795401),(227,4685981958111746170921),(232,94905178111042244170719258),(249,1139547611097112749),(254,96768365895825),(262,815243902067245096),(263,1603340847951945795),(266,314470925933212748697122897949),(267,13208400242012188368963),(268,32039744327098153717252100),(270,76775977033002188277350598),(273,13134550210372683866117),(276,11953868503918762827780),(278,14020097521898996146236),(281,1022603762376655272967687430245),(283,3991987215448883050388356253235813164773326852),(284,1535763211088166944),(285,1638599),(286,1753287),(288,16711630906),(290,56831393131255982103293796948678164553),(295,8523358249),(296,16980353237),(298,109964384665773),(302,1144037464882536501),(305,9187383881097264046233),(306,38388006967746293205008432),(311,756674562091393064),(312,990910679572783257),(313,1139531116745236680),(314,812122821726079750340384202820),(315,1786060),(316,31133566489239492302782484),(317,9187469421996084478036),(320,1153060608935428268),(321,140754200436905),(323,14362337345),(325,8560262144282467025032),(326,9372081033454781374665),(327,118761551626388),(330,9335119975916029411356),(332,218256145448999),(337,2109610787560398836092710112460808),(338,279807698323495990643430916169),(339,1139547061341659324),(340,8523800640),(343,92365688152117),(349,12396644407632368042000),(350,12396716465226405969936),(361,170161456236168507727740851050985552158726),(373,1022574139561855404560821665865),(375,12544240881519320178708),(401,119310501748822),(413,106389641527147772827476000),(416,13134590746619500109892),(417,2292179711696922389226212744020036),(420,121510733250747),(422,9445872508950931677341),(426,12544200349672429494291),(433,106389641527145573267013661),(436,279805582444985181619504750612),(441,1117016417478738077),(444,2292162378420272540179404249538589),(450,139103053717568),(451,106389051217823866460577821),(452,1630361),(453,139101979648157),(457,13134590746619500208201),(464,12913288357382577635358),(465,77379554481081765521449168),(469,123160269373654),(470,139653010940122),(476,2150175607069896720337866078683142),(480,2292162376909115265666066590277702),(486,68010268698602296885641361),(491,102766848583040953855057940),(496,136351052152860),(498,12618144956902162473030),(500,9297996777242667491372),(512,131954817966121),(522,124826092376219787238793261),(525,139104864337964),(537,279804977834492407918379769892),(541,13208332683068834390054),(542,14020088513050473627693),(545,38387564200851426981093421),(550,314474553079777633937241219132),(551,12544222867120810532893),(552,2292174757820739162940198795452420),(553,13503584177088541573166),(554,13503584176538450182190),(555,106390084249006641569333277),(556,140204444033176),(558,2190750330402161762012256058769428),(570,1482773),(572,37783433332437438158970921),(573,99517413433497),(574,14020088508101597700156),(575,102811048443932),(579,1153060608666984621),(593,1153058409375408281),(607,37782658519623655907237908),(609,136347965366337),(610,14020088513048997437500),(615,66498742336049359281422377),(616,15385039467770274029609),(618,815221359126421569),(620,255046176864330879080394727460),(621,210015244632158),(622,12618104422856315822165),(635,1032473428561996332260836057124),(637,136351992684588),(638,25390246441303524050518020),(639,14352044320389790793794),(640,1139547055434661916),(641,14955539120820718521864715124718321670),(642,1787965337157812228),(643,14794766178158820032578),(644,14610172612439680614406),(645,309521886228302930912586891324),(646,13134590744420476952653),(647,1878060425221546020),(648,13023932792477925957702),(650,3514709),(651,279803768465896887926265348125),(652,3991994022093162792972664185696610467493052422),(655,139103053643933),(656,1157565308677783648),(658,3350797),(659,14351918195407746891782),(660,98967321321497),(661,15680281962288046235690),(662,234970917046957106232271222619914253447454433600471046),(663,111225344823623436009480237),(664,117662039842965),(667,9372081033454781391049),(668,14020088513050473963580),(669,3219739),(670,139104932864153),(672,3350811),(673,999920078253670556),(674,13134644792563807723593),(676,3547421),(677,1896082521251790898),(680,15385093520863286173741),(682,3252519),(686,8264843975289668870229),(687,262463237301822896465588043780),(688,2535558722512516134796365530431500),(689,3547437),(690,9445854494552689999912),(692,76773467956003656060903485),(694,3383655),(695,1153061708313092311),(697,3547445),(700,810731500172812312),(702,3383611),(703,132502493790272),(704,684616968858763317),(705,756690502862282780),(706,1144051209113862297),(708,1121528813467639961),(709,2292179711696774707174586754400281),(711,3547457),(713,16911933493),(714,3252549),(719,3449161),(720,3481929),(721,3514697),(722,2292167329273735326001680028868676),(724,14610298737421724516418),(725,8264992624863697272860),(726,3481959),(727,15053020595190753755202),(732,11363748325148156264468),(733,3449173),(735,309517654065484471737709207577),(737,3383639),(741,3514711),(743,140754200305817),(746,1080956277935153192),(751,3514721),(752,14499618272979467206722),(756,3449189),(757,3121509),(762,3449191),(763,3481969),(767,95119098454161),(768,102815948415129),(770,111225861386506744732852297),(771,13540261456164526620678),(775,11879686313),(782,13134590744420476624937),(783,111225344855152482161369129),(786,1157564209166024768),(788,1589839396126556220),(795,117657945694232),(805,2393564522011669832017055712936006),(808,1121489226149265510),(827,309521886228302927062685524028),(842,386269332112014665571836854288),(845,68726322339893),(862,139104865722581),(892,1144017121300168732),(903,886442448789158572624372817990),(905,309519165960714326864380264496),(906,138548934582325),(912,1022615853110550402863276482630),(913,1523770),(930,138550008324149),(941,9372080991117005791285),(952,138545310703669),(954,123706736386205),(958,2089104),(964,9335025395927956693149),(1006,107599010140683813456879657),(1007,139103053758677),(1009,1711436585125773371),(1010,2535529008023191561223478373023764),(1011,1153060608667295957),(1012,262470492037476332790507159556),(1013,132502493798545),(1014,14295670937),(1015,3416405),(1016,77380144799411771899379857),(1018,3481957),(1019,279805582444863566835836362772),(1020,1391671665465532452),(1021,25942680000359466098801101315672540797323817566212),(1022,25943270991886960299946082854607022845970935234564),(1023,140754200207513),(1027,3416445),(1028,34155881083312061513310249),(1030,1607820805126094880),(1031,9187455939787927240776),(1032,34156213151735780800331821),(1033,3121467),(1034,12147990681),(1035,37783433399986485908176946),(1036,136905372278920),(1037,160630559199384287956843076351652633583686),(1041,106390158035981836896362528),(1042,117659287871532),(1043,102762421305909871135760404),(1045,3383679),(1046,11806353092076122800157),(1047,106389051217824416216391709),(1048,314473646385435442063478226985),(1049,1661896990164615260),(1050,240188780772721990180549558340),(1051,309521885637935054162676383776),(1052,136904768659609),(1054,13134644787066249257001),(1055,1013428677709832349),(1056,118761551200325),(1057,2150158270771006118235229424582662),(1059,140754200207512),(1060,292188005484524000307753648198),(1061,1245271),(1062,140754200223957),(1063,3137889),(1065,1157541660923265108),(1066,119310501748820),(1067,106389641527148872540430368),(1069,117659019165721),(1070,30528955996469640005132313),(1072,703187724824866011978448142348),(1073,136904768561305),(1074,1139547611097170093),(1075,136903694819497),(1076,136902687924377),(1077,3416421),(1078,3023205),(1081,940937193163656650380506791956),(1083,2924885),(1085,59488145704991953373622685142317064262),(1086,126035128817739415976878100),(1087,1711436584052031547),(1088,14020097521898190503981),(1089,16980025517),(1090,1139547610493493401),(1092,9445872497405791477960),(1093,140754468634821),(1094,1482813),(1096,140754467790941),(1098,1135006073687121981),(1100,1148557009912398040),(1101,2535581007550171788193750915227708),(1105,11745435784),(1106,16980025501),(1107,14295670941),(1108,1153060607593193629),(1110,1153058407294771353),(1111,103366241001625),(1112,1153058409979502793),(1114,1139529467276009625),(1116,139100368904345),(1117,9297996750854388424749),(1118,1148557009912299708),(1119,12550840477),(1120,1008923972261961824),(1122,117659019436072),(1123,107598567364772951415431204),(1125,103364293984280),(1126,111225861386506744800010320),(1127,1080981566299963495),(1128,1715907196182986784),(1134,1711437685778645052),(1135,111225344855152483302383633),(1136,15237582624166085664855),(1137,1139547061341757658),(1138,140204444491991),(1139,1013430327178879174),(1141,4686035998007800537148),(1142,1603409567697117252),(1143,140754200223897),(1146,1153060608666935469),(1147,102762421346442267177754644),(1148,102762421346442267177951261),(1149,9445872496856035664072),(1150,109962437927013),(1152,106389641527147773028802592),(1153,1157562001888608352),(1154,139104932995241),(1156,140754200109209),(1157,16107503721),(1158,117110606307481),(1160,139646432878617),(1161,106389051208817216625811481),(1162,1715930838636208196),(1165,118761551200349),(1166,309521886228293921512698118192),(1167,140754200305879),(1168,37782178872765186853543961),(1169,2535603290470288584192343247396889),(1170,12148121757),(1171,13134568225872584286281),(1172,12544339963460102823956),(1173,136905372737737),(1175,1121518367436087494),(1176,17181909205),(1177,32644834507273716128882708),(1180,1711436585125814331),(1181,1711436584052023349),(1183,37783433305408145155653652),(1184,812120101421584147896101642248),(1185,1139532766214004890),(1186,16711876713),(1189,14020097521897922068509),(1190,1711436584387567645),(1192,13245176624473392693316),(1193,1157564209166270528),(1198,103367511445551387431854150),(1199,11363757331797655191572),(1200,1008859096646262821),(1201,111225344855152483302449200),(1202,131949784834093),(1203,12618104419557713813574),(1204,10268360768),(1206,1720444884832100455),(1207,10268491862),(1208,995415928669397190),(1211,812122821726039217393512292360),(1212,1711437685778513980),(1213,14362271808),(1214,9297969753445880012840),(1217,68727060930624),(1219,132504641470633),(1220,309521885453440587979123294228),(1221,9187559529729337131161),(1226,2576128492272046993798200480104454),(1229,1860053724232704050),(1230,13134550210373489336356),(1231,3023177),(1237,1720444884832141391),(1240,12544222866021097381913),(1241,2292179711696774761222180664901661),(1242,963886876476629076),(1244,31133566489239492302905385),(1245,9482747966750614061140),(1247,2535581007550171765673003126726697),(1248,1008892082800304153),(1249,99516338929708),(1250,810717759499149337),(1251,1535784654316535844),(1253,267426484283590783378655854660),(1254,13134568225872584024105),(1255,1753113),(1256,1121515610670022720),(1257,14631403584),(1258,224496517633718386492145986908729745885438107503951876),(1259,136349642924073),(1261,140204444033049),(1267,12483272765),(1268,116560380526744),(1269,106389051208817216424812576),(1270,1153060607593242805),(1271,1585320401054588960),(1272,11275534389),(1273,12544182333624384331796),(1274,1657386792259280944),(1276,1139514621720789020),(1280,1139510221459685404),(1281,4683635651804523700452390090568554318188322881),(1282,2089018),(1283,1139541012483276864),(1284,119860996178004),(1285,138553096503420),(1286,117110136479901),(1288,108203214796076295335501894),(1289,32040223973968166032490512),(1290,954831848063475796),(1291,1657386792527921231),(1293,1585320401323098191),(1295,812120101089506725772310945817),(1297,138542827675707),(1300,13134550210373489074181),(1301,1711436584387829820),(1302,1711436583582261277),(1304,14056833363716612964420),(1307,102763306790157805840179220),(1308,108203546837467422882717769),(1309,77380587462712848020643924),(1311,140204444491929),(1312,4612095894377695051836),(1313,14093884496544365551703),(1315,13134644787616005070889),(1318,140204444623017),(1320,140204444623080),(1321,309521886228302930912586727472),(1323,1860056473280585831),(1324,37782916796574630708518941),(1325,13134563722822712401961),(1328,7969930299079226622021),(1330,12550840493),(1331,1715938536156971058),(1332,959377234703098004),(1333,1022615853111018784921171583046),(1335,140204713124056),(1336,1139547609755222205),(1338,13135090646177802788937),(1340,140754200305877),(1342,9372067513853228417064),(1345,3800484190580992712740),(1346,3984960646214058680393),(1348,267426484283608802176017252420),(1350,1966319),(1352,2810197),(1353,240188780772721990180549165076),(1355,15532667476201741918281),(1357,140754602934383),(1358,16644251734),(1359,131957033074761),(1360,140754200207561),(1362,111225344864159682825420845),(1363,1153058409979388057),(1364,111225344864155832655814697),(1365,140754200109225),(1366,34155954825249611298766895),(1369,136903627710633),(1370,140754603081950),(1371,14093884498194169995367),(1372,16644751479),(1375,519972560441794387891579454375607220174854),(1376,118761551593565),(1378,106691540900119108827791428),(1379,2393596711475411629306548742307908),(1380,309521886228262383120697229360),(1381,103367511432038939215175750),(1385,38388006967746293205008420),(1387,136903493492905),(1389,15237506058024617959494),(1391,136904835653801),(1393,136904768676053),(1394,15385147564608570368041),(1397,2535581006038903810694674125193236),(1398,119860458913820),(1402,102763306745121806009704468),(1404,10200981545),(1405,38388007008284187879596092),(1406,4686036006805302992956),(1409,115154538258862062290378790),(1410,1135023659967553589),(1411,127556771979416),(1415,139650057355289),(1417,13208440776058035019814),(1418,13134590746619634556964),(1419,13134644792563942072356),(1420,140204713124072),(1422,1157562008532287552),(1423,1157562001888510016),(1424,1157562001754292288),(1425,94565584109617),(1427,954857686586523697),(1428,9482747944760381505580),(1432,9482747982143776850032),(1433,136902687924376),(1436,17114800186),(1437,37783433377474536360345636),(1439,42041886154685317175639658748159852576),(1440,954862637341638700),(1441,102765372843515057560789065),(1442,114857140193218324866244716),(1444,115154796441209404350152724),(1445,309517654397539377514107281445),(1446,114853561236600261303566360),(1448,12080414745),(1449,37783433305411993647718429),(1450,12080431129),(1452,123157382692889),(1453,127246120690711298348589129),(1454,1157565306464035014),(1455,309519165960682791220285775897),(1456,309514329408777539721235734548),(1457,107900983296126195266633801),(1458,1607853793696514108),(1459,534854477731978012912031408188),(1460,136904768659608),(1462,309517654618958859791048974396),(1464,262473817026211141840734928902),(1465,2924887),(1466,762647535731209033245463379988),(1467,140754200305816),(1468,262470492037476334439774601220),(1469,132506721820841),(1470,1855518784631472160),(1473,136905372278936),(1474,13134568225872584187940),(1475,108203214751036998446268454),(1476,16980074677),(1478,4685981958111478079561),(1479,9372067508911399936200),(1480,13134590743870720876589),(1485,1121528813467664553),(1486,13171538285659498971196),(1488,9335174018563144925248),(1493,12544781314024360525892),(1494,16644784332),(1496,1157562000948854848),(1498,102816485187737),(1501,1153060607660359837),(1503,1157561452132696160),(1504,1157562001888378944),(1505,140754468577468),(1506,102763085447249917576388681),(1507,8855446054062535483441),(1508,963886881912397913),(1510,110512596787337),(1511,107599010140682712871411717),(1512,8855247895676850700337),(1514,98962757918761),(1516,1143997876692066345),(1518,139650057355305),(1519,12080431145),(1523,98962891939877),(1527,68727060930662),(1529,119686534126683053747314694),(1535,1008898681950707765),(1536,1008905832601747540),(1537,257522056942901639630192975908),(1538,14564106393),(1539,99516070658112),(1540,1144013821423108180),(1543,132504641413273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4190805901b5 0xa3408a849d0216 0x2ccc06b807509a6 0x16603a80570132) (w 0x36e127826f0d7d 0x2cfc085c1710d91 0x7dc078812b0d5e 0x6d4294885b0d86)) (q (w 0x16406b807500ae 0x15c04c8b3301b6 0x6d436140db80ea 0x1b2410a86c6822b) (w 0x100c0da86af0d16 0x1d406d8321093e 0x15c0fc89c103ee 0x1640f6872301ae))) (q (q (w 0x35c00f805680b3 0x36c190886700b2 0x15c29481a700ea 0x35e27788b080b3) (w 0x1d402c8ab3050d 0x164261879c80b3 0x1f3c0b0898681b7 0x39c10ac1930426)) (q (w 0x1d425281450d52 0x18cc2c781b50d96 0x36c0d381c11102 0x80402c87d500ae) (w 0xc9c41f81a70272 0x2dea127c0db00ea 0x1f2408987cf080e 0x1b2c0e0824f0dd2)))) (q (q (q (w 0x1d402b81b5034e 0x1aa2089c0590faa 0x44c3e0424f907e 0x16402b80eb00b2) (w 0x1b2c2c782148227 0x77c44081b50c66 0x1edc07884a500ea 0x1643ea80570226)) (q (w 0x1440ba87c8842b 0x1524066821301be 0x18cc036882b0b1e 0x25340d583650c4e) (w 0x29940fa87230d52 0x1e1c32f81b5034e 0x1edc07887d5094a 0x16437480570226))) (q (q (w 0x7841f04051842a 0x85437480510392 0x1f0400f80590faa 0x14602b80590226) (w 0x13cc47184c70745 0x2760b8809c81bf 0x7b439180f50f91 0x16404e81a701eb)) (q (w 0x3ac028805701ce 0xa1a089c05900ae 0xafc15387e701be 0xc9c08987cf09e6) (w 0x16402880db00ea 0x15c07380f481bf 0x1643e78051013a 0x53402b409d834e))))) (q (q (q (q (w 0x2eb207ac05900ea 0x44e35e82e10456 0x2720a6c3071045 0x15c06f801f01ea) (w 0x36c193824f013b 0x15c075807500b2 0x7e400f407580b2 0x1d40d3805700a2)) (q (w 0x7c02c809d0d52 0x9da00fc07500ae 0x4141ef40578862 0x1d608c843a80b3) (w 0xfa404ec1df1175 0x26ac252878a81bf 0x5d625484c481eb 0x1bb437484590d5d))) (q (q (w 0x1ab422c86a8842b 0x4f60dc81eb027a 0x8ae3a486551085 0x93e3ba83810fe1) (w 0x231436381510d89 0x1ae2137c6c10d72 0x100c362862d16b6 0x1b241ae8a51097a)) (q (w 0xb1c49042878d86 0x1202146c68b0d82 0x8aa148c18b080a 0x2a44091422b8ee6) (w 0x1164294429785de 0xd7c06542a78132 0x1aac1c087b8856b 0x7e45dd88a8857f)))) (q (q (q (w 0xb7e15c83c48593 0xbb63ea84590d99 0x622193c2a70e0d 0x13941a643578966) (w 0xd6618687b6869b 0x1dd43f8824f06e5 0x100c137424f89da 0x100c528436d94a2)) (q (w 0xdce1fb861c86df 0x132130c02504c1 0x82404b83a7049e 0x9243b4424f8d52) (w 0xf4c1a7831b05ba 0x294c23482ab07a2 0x18bc2fb862d0b76 0x1dd41d38a9b0976))) (q (q (w 0x5c4050809b012e 0x93c3e781930852 0x82439182150956 0x1aa40d381eb03ea) (w 0x6d400f80990e0e 0xccc137409b8362 0xa9c24e891f05fa 0x6d404c809b08b2)) (q (w 0x6f406c852c8137 0x3e44c489f3091a 0x18b42dd86270afa 0x58c23a84ab097a) (w 0x84c03783c502de 0x18c42c785bb0bbe 0x20dc25e86330c5a 0x1c8c10a84ab0143)))))) (q (q (q (q (q (w 0x3c41ae81eb03ea 0x1e1c3a987b7034e 0x3ac1ac86a90cbe 0x26c0da801f0132) (w 0x12ac0c9828681d7 0x83410280f10e46 0x1164153868b0d86 0x6d404c809b01d6)) (q (w 0x1c1c45286a88137 0xa9c164868a81d7 0x26c17680eb08b2 0x26e0d881b50132) (w 0x18b42f483930f81 0x3e639184ab0976 0x134069831b0799 0x8243ba81a7074e))) (q (q (w 0x10a407c8769012e 0x85404d83b1177e 0x69c0f5801f03ea 0x3ac17687070d52) (w 0x34e04c81b50362 0x1edc078835d0141 0x85425580d306b2 0xbb40f581f50e46)) (q (w 0x1e1c3a980eb034e 0x26438386a90cbe 0x2860d881b5003e 0x3c439184ab0325) (w 0x1b0c10682050d92 0xa9c27482ed0d16 0x284271845909d6 0x26e04c81b50136)))) (q (q (q (w 0x314168809913d1 0x28604d81b10e0e 0xbb2069c07715e9 0x69c10a81f7129a) (w 0x3341ef83d9027e 0x16f431685470fea 0x1c8c47b822116b6 0x81435c83ed0d8a)) (q (w 0xd7c27488b114a2 0x3ae22c88e50d86 0x2bac16580050005 0x5c423086c50b7e) (w 0x161c29a82130146 0x1dc0738b6110fa 0xd7c18686b70c8e 0x2ad417c8a6e800b))) (q (q (w 0x1b1c00282ed09c6 0x1b2447286c30362 0x39c03b82a701d6 0x11640da801f0136) (w 0x103a002c0a10132 0x13ac24e849b0666 0x6d4360830306da 0x3ae04c8459054e)) (q (w 0x1b04181828d1671 0x6d404d80c5000a 0x3e6050809908b2 0x8141d58347029d) (w 0x3e417684e3156a 0xdb416880eb01fe 0xa9c00286c10606 0x11640da809b018a))))) (q (q (q (q (w 0x24ca002c0a10132 0xc9a04dc42107f6 0x100c19e40a18362 0x69a075c49b093a) (w 0x12ac2df8727027a 0x2c3c05884210912 0x2ccc3b6830f0fa6 0x2640da86cf1706)) (q (w 0x1f14002801f0fae 0x2c600f80050fb2 0x1ebc3dd8903123d 0x1f1421283691366) (w 0x5c403b87cd07ea 0x220c45286ed0d5a 0x1f4c3b680b1096e 0x1b3c3eb8b831666))) (q (q (w 0x26400281b5161e 0x13dc2ec4005803e 0x7040d380a08163 0x69c58740f9800a) (w 0x7c00281c101f2 0x3e62758a78800b 0xaf209ec10d1709 0x10845af413f848e)) (q (w 0x1840bf8128829f 0x58e1d4894280c3 0x1c8a0b7c3651201 0xe2c51d417f8956) (w 0x5f40d2419383f6 0x5f627181f714de 0x696150860708a5 0x1cfc36a81d30e19)))) (q (q (q (w 0x5a408540df81be 0x1b5408286b48217 0x10b43f142158e6e 0x1cdc39f86d50e1a) (w 0xd7c058833a848f 0x1b52058c3fb01de 0x61c3784249803e 0x21dc177424f80ba)) (q (w 0xa1e18b82e084df 0x16e2146cb8d0e65 0x17a153cb3b0ff2 0x61c57c873d0b12) (w 0x29ba02fc4d30de2 0x2d427e42bd8662 0x1e8400286888593 0x15fc4f842ed803e))) (q (q (w 0xc6e0a286648607 0xc9e3f7880710e5 0x1ce448582370e75 0x92c3958ab3005a) (w 0x1cb439480a3002a 0x14d42f980770c9a 0x17641b583c50556 0x86c39980e9061a)) (q (w 0x26c406989f30e7a 0x2419385d9078a 0x12f43198549019a 0xdac16e80e91252) (w 0x4fa00ac077061a 0xd405182f50852 0x174c05d83a10002 0x178429285410b66))))))) (q (q (q (q (q (q (w 0x120c24484a70b5e 0x12f406c805304fe 0x28b44a581750982 0x152431682b5019a) (w 0x115c00a85c10b76 0x171429a85d9078a 0x1dc3968729064e 0x6074830d06d6)) (q (w 0x56253841d0971 0x10a4016c1e70981 0x28e5da869280a7 0x1b5425b81e701be) (w 0xd94051870c8177 0x28e25d84c10956 0x1c340ea847b0d25 0x28c05dc0bb14ca))) (q (q (w 0x1d0451f87348147 0x28e05d88dd0146 0xfb44bc84211229 0xdac24e849f163a) (w 0x1d0429e873f0176 0x1cdc1108a3f066e 0x1cca06cc0850d26 0xc9439c897b02a2)) (q (w 0x252c2108b1f093a 0x4fe18580bb0146 0xf9c02a815b0771 0x8d414b841f085e) (w 0x1ce44bd8279124e 0x29bc1f683250e66 0x193439487411632 0x5d636a830b0442)))) (q (q (q (w 0x5d426982a900b9 0x18b409f873f1106 0x16ec2b685a10fea 0x1cd447b85b70b7a) (w 0x1b4042869301b2 0x36639581ab0e6e 0x1d04248853d00b9 0x36439c833914de)) (q (w 0x8b408e8b02827f 0x12445698265088a 0x28fc49587410e76 0x17208ec0bb0e72) (w 0x25a20bac7410922 0x12ac0d5806d127e 0x291c36a8a650e1a 0x1084051862d0bd2))) (q (q (w 0x1cd40ba836f0e76 0x4fc39f80bb023a 0x21a435a873907e6 0x28e603873701b2) (w 0x2c7a05dc9150971 0x91a06ccbb111d6 0x47639d84ef01be 0x16ec3958b430e6d)) (q (w 0x474399862d0a6e 0x2ec458e835d01b2 0x7fc06f8b2109d2 0x1cc206cc73b09de) (w 0x8040ff80d9114e 0x2da206cc73b09de 0x69c37840df880a 0x37e04c80de823b))))) (q (q (q (q (w 0x37c08ec25d0239 0x2c7408e40df89d2 0x47658f873b09d2 0x1ad408e81a700bd) (w 0x1cec58f8b1d01be 0x28c127405f81b2 0x17a45c2873881b3 0x10b4440810d0c5a)) (q (w 0x1b54590872b0e6e 0x1cec58f84ef0e8a 0x22042f5883c81bf 0x219c35a87390e6e) (w 0x1b5459080df065a 0x2c7c12e84ef0e8a 0x1bc458e873b09d2 0x4fe0f5869281bf))) (q (q (w 0x2c84398811d0002 0x364337805f1762 0x37c58e873b09d2 0x5d65c78732823b) (w 0x220431885df029a 0x3a406c866f0e6e 0x514095869306ca 0x2c7c5d88b21023a)) (q (w 0x364337805f0daa 0x37c58e873b09d2 0x1bc202fc0df111a 0x13bc4f3888d036e) (w 0x476202849e81bf 0x2c7c06c85811761 0x1bc439d8b1d09d2 0x5d20a2c05f124a)))) (q (q (q (w 0x1cac1888837072e 0x3a41b284a50256 0x51434980010e62 0x2ec458f805f01be) (w 0x13a406c866f1642 0x1d0202fcb1d0e76 0x10b422e40d984ba 0x1ad439b82150e56)) (q (w 0x1b541ae84050806 0x1ccc541873881bf 0x41c0d9866f11de 0x17c39d8b9b0d6a) (w 0x53602f8b76828b 0x17c3ff81450e61 0x53405186f1066e 0xf5c26641458e6e))) (q (q (w 0x1cfc2f689f90a2a 0x249410a80df07be 0x1cec05180ea81bf 0xcc404b40eb80be) (w 0x5d602f884d029b 0xbba0dbc05f0939 0x1bc43998107138e 0x79e11080a3064a)) (q (w 0x1bc404780c501bd 0xfb435a81e70606 0x1cc4110849b0506 0x1cd439b81b702ea) (w 0x1b402f873b028a 0x100c02f849a81bf 0x37e06f872b0e76 0x100c190805f0931)))))) (q (q (q (q (q (w 0x11644f841458e76 0x6cc477866e82eb 0x1bc20dbc6b50de2 0x1284196830301d6) (w 0x1cec201892b0946 0xbc42ce808281d7 0x88409084d109b2 0xcdc3988735058e)) (q (w 0x61c17e83f90662 0x1ccc04b8235020e 0x1ce435a86f1036e 0x37c0d540838e6e) (w 0x20e24e872b0106 0xa0c041814501d5 0x138c06c40838e76 0x17c04140d989e2))) (q (q (w 0x16040ba874080bf 0x50c14283dc8107 0xcc443340df885e 0x51659087fe81d7) (w 0x6de41e842d1739 0x8c2029c36500a5 0xea402e41e78526 0x7ae0c382fb11ce)) (q (w 0xd020ffc05f0e79 0x116436342158842 0x1b1c20488630463 0x13a424c42478f9a) (w 0x22f402e424b8806 0x204c25d424f89e2 0x14340425d837a 0x99604580850f32)))) (q (q (q (w 0x1df20fec1fd0ef9 0x1b1a13cc1fd030a 0x23444a6427f97ce 0x81438f429381de) (w 0x69c0e082930553 0x1f2c0d582650d4a 0x7c3e687c909c6 0x12c02c86c684cb)) (q (w 0x16ec3fa85db0676 0x1ef411082d50b7a 0x1b9458c83ed05fa 0x3bc19c876503ee) (w 0xb1c45c86a506be 0x1f3453783250f4e 0x1ce40028681003e 0x18b42f482148097))) (q (q (w 0x16611084210982 0x21a452687650f8e 0x1272149c7bd06ba 0xacc3b2833904ca) (w 0x5dc21083fd0e26 0xa4c36387bd06ba 0x7c3e680050d02 0x12ac15442658382)) (q (w 0x1f1c1b7876505a6 0x1ef414986c704ca 0x14340804b0f96 0x7043bf874f0cb6) (w 0x12e39c801f0f9a 0x1b1c3f681b50d01 0x7c39c42658e72 0x53c32842938f9a))))) (q (q (q (q (w 0x1d943f686810f7a 0x7043e5826515ae 0x211a132c8a70d4a 0x1f34154c4e3057a) (w 0x99415ac739003e 0x994025879884cb 0x1a0400287388097 0x1ce426a87c684cb)) (q (w 0xbc627584f50f9a 0x1ecc17885cf04c9 0x3e414942658096 0x12c3d982650f32) (w 0x103a025c7c9034e 0xc8424e40f98672 0x9be13788c684cb 0x10f2178c8ef0f4d))) (q (q (w 0x1394264430383a6 0xd6611087bc8683 0x12c38181af0261 0x1f2400f87cd09d2) (w 0xc6618c82e48263 0x1332098c1310e71 0x1720f8c1f1049e 0x12c3818187040a)) (q (w 0x8c43e6436d8762 0x1f24118c9c50366 0x4c43e3804b0e06 0xdb61b683758d02) (w 0x1f1c02582310e05 0x1f22118c6810262 0x296439c42b5856a 0x108411880870d4a)))) (q (q (q (w 0xacc3de82b50f96 0xad63e481310f8e 0x8c40d780eb0d8d 0x1d9439c804b0e06) (w 0x8c2075c7c9056a 0xc1c3e487a7012a 0x1f243ff80eb0d02 0xe06271805c856b)) (q (w 0x1d9456b827f12bd 0x25bc31983050ae6 0x1a941c087cb129a 0x12c3818187010e) (w 0xdb438f806d0762 0x8c415a80eb0f92 0x10a44df40eb8f92 0xad649f896e84ff))) (q (q (w 0x12243f28bef1695 0x4c43e382b50916 0xe043e5835d00da 0x12c38181870762) (w 0x1c0a1b6c7650616 0xdb41c6c04b0d36 0x61c1d883810f96 0x68a1b6c04b0e06)) (q (w 0xe4e025870317ce 0xad2049c04b0125 0x18cc2b981a30916 0x1b9421481030982) (w 0x4c43e380930072 0xe343cc835d00da 0x61c1d883810f96 0x24e363804b0e06)))))))) (q (q (q (q (q (q (q (w 0x24ec31985730725 0x1b1c049871f032a 0x1f2c1c6835d00da 0x1c0c0c383b10702) (w 0xa2a049c7990096 0x9c5598103847a 0xdb419c80930812 0x24e07587990462)) (q (w 0x4c43e3809b0f79 0xad6049849a8517 0x1fd4264841711d9 0x88403682ef0b7a) (w 0x3ac3cc82b50f7a 0x1f2c04988ad0eca 0x3ac3cc806d0516 0xbc404988ad0eca))) (q (q (w 0x12c5ef40938126 0x24e04986c70517 0x3ac049804b0121 0x843be40918f92) (w 0x3ae077816e8127 0x5be0c3889900b9 0x244186830704f5 0x244172427b8f92)) (q (w 0x25bc34042b585fa 0xad43cc82ff04f6 0x2a5c123876484f7 0x10841ae84c10c5a) (w 0x29bc3de87cb0ee2 0x61c1d8805d0f92 0x6bc00f81310f8e 0x91e02587030e72)))) (q (q (q (w 0x18b42e185bb0489 0xb1c44d84c10c4e 0x61c0ed8bef06ba 0x1c0c13d81310f8e) (w 0x176c50142458096 0xfb420b87bd152e 0x9ec1c08b190992 0x1ce40c383b100ba)) (q (w 0x1d94159804b0e06 0x1f1c3e482470672 0x91439c427b8262 0xce43b283250f4e) (w 0x9ec3e587c9048e 0x91e1ae887e848b 0xb9213dc35905a9 0x24412287990662))) (q (q (w 0x2463e482310f92 0x2a2118c3810939 0x130438986310422 0x2441a787390ee2) (w 0xacc02587030f96 0x1e9c18281310f8e 0x127c2048765012a 0x1b1c3de8421128a)) (q (w 0x61c11887cb0516 0x1f1c1d8804b0e06 0x12ac40b40a98262 0xd3c102871f032a) (w 0x1e6419287a7058e 0x17404880a90662 0x1c0c3b881870762 0x9ea118c4b70096))))) (q (q (q (q (w 0x9161638091069e 0x8441c78a9b08d5 0x1f3439c833b077a 0x16ec2fb85db037e) (w 0x126c1f682450b7a 0xacc11887cb0702 0xc943cc87650f4e 0x2a417e83310672)) (q (w 0xec40258703030e 0x2441a781310f8e 0x2d52048c3750f92 0xa4a025c6810096) (w 0x2a604887b309d6 0x173a098c4ab0605 0x2443d987c90152 0x17ac29c404b8096))) (q (q (w 0xc2c1ae8a888123 0x122405d40a98442 0xfec11084210152 0xb0c13040a986ba) (w 0x28543cd40bb880e 0x30601c80c0837f 0x249a00cc0191281 0x8d424a896716e6)) (q (w 0x15142f5822c8423 0x6cc59986c28463 0x116436142458cfa 0x1ffc130c67d0366) (w 0x17ca13dc7bb1206 0x7c39a428b8aa2 0x7340d1427b84f6 0x73613087ba8347)))) (q (q (q (w 0x1e8c5c882c716c5 0x12c3da876105fa 0x29344568a6f11de 0x1ee43d881af0d86) (w 0x19f40c3800f0f76 0x9ec3ca8735000a 0xe2c28f88bc84c3 0x16da149c6e103f6)) (q (w 0x8d417782970e42 0x1d843d883ed0f46 0x22b458c88ef0096 0xa4c350807f17fe) (w 0x143dd867d04c2 0x1ee40c38735001e 0x240a130c27b0f2a 0x1e541308625001e))) (q (q (w 0x3e0c387b904f6 0x1eda130c2050e35 0x4bc025400f801e 0x1bfc44187b884f7) (w 0x4144634293801e 0xe3c17585e4852f 0x12c4608ab514ea 0xbf419c82c70ec2)) (q (w 0x19f4477849d0f46 0x240c3dd8795000a 0x10943db8735003e 0x1ec43da82930dc2) (w 0x45622c81148527 0x1eec14987ff0cfa 0x1edc39a801f1206 0x1442387948527)))))) (q (q (q (q (q (w 0x1cd400f89030132 0x11bc27042b58f6e 0x2b2c1a7838f0682 0x8d416384d90242) (w 0x1e5417e87611182 0x2a9c58c804b0f46 0x19f447782bd093a 0x1b0c3708105056a)) (q (w 0x1ec4149890503e6 0x1ee43dd800f0dfe 0x1edc39a801f1206 0xa4e00f87ba801f) (w 0x45604c81150e69 0x1eec00f8bb10939 0x70457d42b5822a 0x3c21084a5034e))) (q (q (w 0x1ec408a87bb056a 0xc5c4e741158096 0x3440694115822a 0x1439a40d186d6) (w 0xa4a069c1150f2a 0x157208acbb10a42 0x5443d84293968a 0x23043ff87950602)) (q (w 0x2a9c47787610f46 0x34c33e87b5022a 0x70414984c082a3 0x2dc0654293801e) (w 0xad628287e917e6 0xad40cb80b504b9 0xdac03682410956 0x110422381ab03d2)))) (q (q (q (w 0x119411286e10b56 0x17dc5e783d9107a 0x18b431785490bd2 0x1cd45e382930c66) (w 0x70432b874b0eee 0x10841fb845b0236 0x30043d88151001e 0x249a0a8c0d30cfa)) (q (w 0x10843b0819796ca 0x19f400787b110d2 0xdac0e0879501a6 0x1e5400780850d42) (w 0x54436181ab0112 0xa0a069c0d30cfa 0x1b0c06987b5022a 0x34e0d3804b02a2))) (q (q (w 0x1f8a0a8c1970095 0x6cc2b24197839e 0x1edc22d81150cfa 0xad609e804a8527) (w 0x434007842907b5 0x23740e642c387f6 0x78c16185e90c5a 0x9143b0800f0852)) (q (w 0xa4c3da87b70f62 0x2b4c02541cd8dc2 0x1b84086800f03c6 0x2cec2558260848b) (w 0x9143dd800f0096 0x3c37081e3021a 0x2d8c5c242458f62 0x10b418082c70096))))) (q (q (q (q (w 0x1ec43ca87a30ec2 0x1ffc4778961154e 0x1b8412287b5022a 0x1edc0e6800f030e) (w 0x1bfc06987b6822b 0x21dc10a4115822a 0x16a40ad8298839b 0xfd45088b8707ce)) (q (w 0x79411887b0848b 0x8c600780d30dfe 0x1ec410e844d0f45 0x1eec0f282310f2a) (w 0x1bfc3b0823b0f6a 0x2ccc5c184590096 0x3e00787b701a6 0x1bfc0c3827900b9))) (q (q (w 0x3c3db80d3043b 0x11ec10e400f822a 0x3e00786a1022a 0x3c33e80d316b1) (w 0x34c09b400f8f6e 0x3e00786c30f6e 0x232069c30912ed 0x43c025408d818a)) (q (w 0x61c02e8082821f 0x1caa041c00f0e7a 0x24443444115851a 0x20c00f818700ba) (w 0xab41b083c480bb 0x4de593879a8107 0x87614e82a107cd 0x872118c4e300b9)))) (q (q (q (w 0xfe4129859b0ada 0x98614e829b0036 0xa3613087ff0ce9 0x2b1a149c7df1111) (w 0xa7414d83f10442 0xab63bd82998542 0x102419c888502dd 0x1e3c00f872c82df)) (q (w 0xb963c384eb0587 0x1dec175c4211091 0xa6c1f684050f06 0x192a178c2a1053a) (w 0x1dcc007835d058e 0xcc419283370ede 0xa7c14e829b05fa 0x2f2414c876e8607))) (q (q (w 0xfbc42442998eb2 0x1cb2184c7830842 0x3a1acc6750362 0x8c415e88ef0532) (w 0x1dec0c3853d02de 0x1e1c00f878f06b2 0x8c639681af0d76 0xc0c24e84e90611)) (q (w 0x7c3c782310f16 0x1e1c3bd83590e5a 0xa8414e829b030e 0xa66181849e8463) (w 0x1cb2181c2310095 0x3c43964309800a 0x170c2eb80f193de 0x1721acc2e5001e))))))) (q (q (q (q (q (q (w 0x17658c849b09e2 0x3a1b0c2c71035 0x176c07843338666 0x3c6172800f0b3e) (w 0x3a172c17713e9 0x13c4007436d89d6 0xca6194800e86eb 0x3a18ec31d001d)) (q (w 0x13cc007438189ce 0xcde19b800e8717 0x3a1bdc37b001d 0x13d4007432b8656) (w 0xe4e1e3800e871b 0x3a1c1c383001d 0xdf400740fb81f6 0xdfe1bf800e86fb))) (q (q (w 0x3a1cec3c9001d 0xe94007439f874e 0xb06160800e8747 0x3a162c2c5001d) (w 0xc7c0074335866a 0xc4e189800e863f 0x3a1b8c371001d 0xf2c00740fd81fa)) (q (w 0xe9e1e7800e874b 0x3a1d4c3d1001d 0xec41d5400f87a6 0xeb61d883ac8757) (w 0xcf207fc3b101fd 0xec427c433d8762 0x661888018875f 0x972178c2f10095)))) (q (q (q (w 0xdc413b425d8956 0xec21e1c37f0763 0x12721d8c4cd1786 0xca424e43c585fa) (w 0xa7414d8360878f 0xc243b74361853e 0xcdc19483c98cea 0xb0c1c08787093a)) (q (w 0xf3619b849c8797 0x10401e83ef1425 0x9b413582690086 0x6043c143cf8096) (w 0xf3e3c383ed079e 0xa7c14e82ff1595 0x6060c0878687a3 0x1d6435d83050519))) (q (q (w 0x1dbc0c08403080a 0x8742fc85cb07a2 0xf2c0258773092a 0x6063c384ef079e) (w 0xa363c38b190585 0x1e0c35d82e50e59 0x8742b686090302 0x12c1e78773092a)) (q (w 0x1b64297872c8587 0x1d645c6878f02fa 0x1e1c11886f70812 0x182414681810f06) (w 0x172c1e8876f0ada 0xf3c3bd821d0bf2 0x1dcc02584950796 0xbf450f417d8586))))) (q (q (q (q (w 0x23bc53787590cea 0x5f414e829b04ca 0x35c3c1418189c6 0xfe41fb87870eb2) (w 0xf2206bc17d0096 0x5f427788ef109a 0x267c0c0421d8f0e 0x7c0bb878f08d6)) (q (w 0x8743c182a10536 0x1aec39680d70f0e 0x276c477867481af 0x1e1c00f878f09c6) (w 0x35e39680d702fa 0xe920bec31d0939 0xbaa032c3a700ca 0x1e2c150829d0536))) (q (q (w 0xfbc025418181ae 0x8c61e38786843b 0xdb439680510f1d 0x8c4028c0d70f0e) (w 0xa3624a804a8463 0x219c35d81b50e59 0x142a161c787065a 0x1e0c21081810906)) (q (w 0x1dec41c812b07da 0x19d4486804b0382 0x1e2c150829b0586 0x1e1c18186f701ae) (w 0xa8414d86768257 0xb0e24180d70f16 0x13a424a884d0455 0x1e0c02584910f1e)))) (q (q (q (w 0x10c020803d0586 0x1e1c136826b04d2 0x1cb2115c12b0eb2 0xa7c453869516a6) (w 0x9a40218041007a 0x35c3c5826d04d6 0x120c18186f70462 0xf41158a128587)) (q (w 0x9ac13480430082 0xc44161422b84da 0x8ac0e0890d0cea 0x1d6418186f70462) (w 0x3c4426422b8256 0x1e1c14e829b04a6 0x284a078c12b0eb2 0xf400d80f107fe))) (q (q (w 0x9ac13480430082 0x6e095875904da 0x6c35d82f1093d 0x8ac06b878b0cea) (w 0x286a00dc787062e 0xfb41a7821b158a 0x22441c831905ce 0x8c414e829b0036)) (q (w 0x4ac3ac83030dee 0xa3a00dc787062e 0x6c18886750112 0xc0c37b8231062e) (w 0x6e09587590f0e 0x3c618187ed0ded 0xbc435d82610095 0x8ac3c380d70f16)))))) (q (q (q (q (q (w 0x1d6400d8773060a 0x3c433a82310256 0x126c1ac82f684a7 0x1e1c078867504a6) (w 0x1d6400d8773060a 0xa7411582310256 0xab4025401b853e 0xd82078c01b0ede)) (q (w 0x4ae00d876f051a 0x1e0c3bd84950301 0x126c1f684030096 0x285a115c2650ee6) (w 0x60421084831066 0x100c02587830ef6 0x8ac028835d07da 0x6c3b780d70f16))) (q (q (w 0x218c18486748303 0x6060c0801b0ede 0x1e2c18482990ce9 0x8ae00d876f01ae) (w 0x1fbc1158bc51425 0xd741858a1b0bb2 0x10401e849b00a2 0x9b413582690086)) (q (w 0x35c3c5801b0ede 0x284a115c1810eb2 0xd7418588350442 0x10401e829f0536) (w 0x9b413582690086 0x35c3c5801b0ede 0x8c624281810eb2 0xc743b9812b1425)))) (q (q (q (w 0x8c4028849d078a 0x9a40218041007a 0x6043ac826d04d6 0x1d6201ec22b07da) (w 0xf1401e818101e2 0x1cb455487828083 0x17dc07a878f09d2 0x1aec2eb85dd1056)) (q (w 0xd7418582f11436 0x8ac01e804100a2 0x1e2c15081810eb2 0x6e00d876f01ae) (w 0x1e1a012c025024d 0x1436a401b8036 0xf604289250cd2 0x149a020c01b0a11))) (q (q (w 0x6c02240438036 0x14600d85ae808b 0x141a06bc01b0bc1 0x6c27f40f18036) (w 0x4ae00d89d481eb 0x210a0c0c01b16f1 0x6c169422b8036 0x94e00d85188463)) (q (w 0x2afa10cc01b0431 0x6c5b842618036 0x8de00d823684d3 0x912135c01b0fd1) (w 0x1414020401b8036 0x5c16783990083 0x172c4bb82f505ee 0x5e11a82b30b46))))) (q (q (q (q (w 0x36c3ce88530799 0x10b45b6804a81b7 0x9161c684ef0fb2 0x26cc481836b02a1) (w 0x1f4c0b883fb084a 0x1ab20a8c1dd048a 0x1f146048151102a 0x6dc02541518eda)) (q (w 0x9161b88a08836f 0x12a136c1f90d39 0x64c34e428d92da 0x2c140eb81d90dba) (w 0x1e8458284e30e62 0x28220c9c731003e 0xdfc1224299886a 0xa6e00f87a0848b))) (q (q (w 0xa7e398829d840a 0x13841c78b530745 0x11bc17e801f0f42 0x126c24e87310d3a) (w 0x12ac14c879d124a 0x19e214cc29f0e2e 0x215420482a181c2 0xbf43ce80eb0eba)) (q (w 0x19e44ed80e081d7 0x1a7407580db01c3 0x1e74492849b093a 0x1e6c25d86310bbe) (w 0x1c5c0e484ab0532 0x12a075c29b053e 0x3ac398429994ae 0x3ac441879e81d7)))) (q (q (q (w 0x1a741598a5881d7 0x1e6c23d80db0eba 0x1e7452684590812 0xa6e3cf801f0f42) (w 0x1e5c21d811f1709 0x18b4025856d0bd2 0x1a741b284c10c4e 0x215449287930eba)) (q (w 0x6d433c88ef01b6 0xbf40e4829b0d7e 0x23d424d849d0f3e 0x3ac14f87170e62) (w 0xe7c17d40eb8f3a 0x23d40df879e823f 0x189a0dfc0eb082e 0x8d44a6838f14d6))) (q (q (w 0x36c3c989b516a6 0x1cc400f87a111de 0x19e206dc79f0956 0xbf43ae80db036a) (w 0x1a741f684030096 0x1afc492849b093a 0x7c3d088f5149a 0xa7c38b80eb082e)) (q (w 0x36e3ce81bf0e62 0x2de05a80b704d5 0x7140b8882d04d9 0xa0406d86dd0e2e) (w 0x163c40381310f3e 0x1d7429786150c16 0x1b7424e833710aa 0x1c5c3ce879b01b6))))))))) (q (q (q (q (q (q (q (q (w 0x1e840708797053a 0x36e398879d003e 0x38620483330941 0x7c3d08a4d0541) (w 0x127206dc0db0e62 0x1e7406d80eb980a 0x6fe3f5877c81b7 0x132136c1d30fc5)) (q (w 0x6bc39840fb81f6 0xa761bd88888537 0xfbc11a84250685 0x1ebc17e83370fa6) (w 0x23bc24e82830096 0x21a43b6822102a2 0x1d043e287ed0f42 0x127c05681aa853f))) (q (q (w 0x1643e980bd080a 0x7dc35687d906d6 0x70414f86ed08f6 0x1f14434876d034e) (w 0x132202cc7ed0f42 0xe2412f40ad8716 0xb61af802c817b 0x1f5a14fc2c114c1)) (q (w 0x2a453e405980b2 0xab621684c08543 0x12ac3768a650e4d 0x18b4109853902e2) (w 0x8542f785e90b1e 0xebc1ce82e10436 0xc5c17d84050fa6 0x8ec3b68b07109a)))) (q (q (q (w 0x7043eb8ad7012e 0x1ab407384b7034e 0x143d081ab0116 0x1f143a080590d12) (w 0x10942c5890281cf 0x1db442683fb02e2 0x241456b80970fa6 0x1e840d381c10fae)) (q (w 0x1643448741000a 0x39c3ec88830dda 0x6d436740598f8a 0x1c9a161c059042b) (w 0x73c0f2875b0df2 0x6bc4a942d3896e 0xb0c0a8868885cb 0x254c11f81f70dda))) (q (q (w 0x1c2a175c2e50e16 0xb9617282eb034e 0xbae4b883ad05f5 0xbc616382350781) (w 0xbaa17bc10d0865 0xbb402c85850306 0xbae17286cf12a6 0x1eba181c30b06f1)) (q (w 0x93c1a782eb05e2 0x12c18186ad03f6 0xbb418582f70dda 0x1f4c15989530f42) (w 0x164385818709de 0x172127c2e50d9e 0x21ac15a42eb892e 0x1c2c29784250c16))))) (q (q (q (q (w 0x7ac1d642b580b2 0xc260b38aac83d7 0x146a188c56d0035 0x93400e821f01ea) (w 0x167c4ae8a110446 0x176c2e1856d10d6 0xa8c42b85d70bb2 0xacc1fd803b0732)) (q (w 0xee11a8305030e 0x1142ac856d00e9 0x88c00e40458cc6 0x1142cd85e512ee) (w 0xfec33180430a36 0x1b3c02c870b0566 0x87c00d401d860a 0x108c00d4043830e))) (q (q (w 0x15b44ae80431396 0x740bc8b7d0b86 0xfec3ab8b0f0076 0x1c2c0ec80ef030e) (w 0x8d418286cf00b2 0x1a2200dc2b30612 0x6c3d780950362 0x1bb43c486ad0096)) (q (w 0x1c2c12782eb056a 0x1f4c17286cf00b2 0x240c11f895309de 0x1fb4332401b8fb2) (w 0x1f440fc8704803b 0x9c19780ae8077 0x10e0f6870c804f 0x19b2022c13f0e19)))) (q (q (q (w 0x13203ac6790636 0xc4c08f40f581fa 0x4fe0e587f6823f 0xeaa0bcc36b064d) (w 0xd9426041cb868e 0x1e5c34e879f0842 0x203c3b442238f36 0xfc44ce424f8646)) (q (w 0x68e0ca81a28547 0x4b209fc195027d 0x7c3d742b58816 0x8409642e58e66) (w 0x1272096c2e50efa 0x1e4a175c33706da 0x4f449386fd0fda 0x183429782ea827b))) (q (q (w 0x1b7c212813d0bd2 0x1e9417287330bfe 0x8f4131875f0096 0x4b43d584050f52) (w 0x14bc4368b90825b 0xb94096877c827b 0xc6613c82e4825b 0x1084255809107b1)) (q (w 0x96c117409187de 0x1eb453782bd1632 0x1e9440c87a90122 0x81438c87ab0436) (w 0x12c172812d0126 0x1c640e286de8127 0xb9439982050632 0x91a049c0950126)))))) (q (q (q (q (q (w 0x27ac135412d9462 0x2c03883910bbe 0x4b449f8b530c62 0xbfc16380ef048e) (w 0xc241dc400b86be 0x8442d284190846 0xbfc16382210096 0x1c2a096c2b30126)) (q (w 0x40a117c01f0efa 0x4b437a83390812 0x192437982e90e02 0x2064382804f0126) (w 0x7c385877d0042 0xb9a081c7070df6 0x296410d868f010e 0xaf438484211396))) (q (q (w 0x1c1418282350566 0x1c041f686f50e16 0x20e456b801f023a 0x40c049804b0662) (w 0x7c38541038e0e 0x4b6010822e823b 0x4b609688a30099 0x109458a886d0155)) (q (w 0x1c2c1b687fe845f 0x96e081801f0e0e 0x1c2c081836d0e0d 0x1b404d42e7803e) (w 0x38405787090dea 0x1c2c383833714de 0x3f401082e7003e 0x1c0412d86fb025a)))) (q (q (q (w 0x21ea04dc0930206 0x8442e484170b5a 0xc041f8823505ea 0x1a40f380bb0dea) (w 0x62c162823d092a 0xba404d87050096 0x24c37d82c70e02 0x3f401082e704b6)) (q (w 0x1ab204dc103025a 0x1304391836b176a 0xe1a05dc56904da 0x2ec01889030772) (w 0x177c316814302d6 0x17a422084470ac6 0x109411785ef0bda 0x1d5c3318373020a))) (q (q (w 0x2472018c17707e6 0x1084255821b02ba 0x7a43ec87230122 0x1ab401886ed1106) (w 0x6ac0e08085014a 0x1f1402583f3034e 0x1f4c0bb8339093a 0x1e843d788630806)) (q (w 0xc604a86cf0fda 0x17a41c685450fa5 0x28b4255862d0462 0x69c35681e90e46) (w 0x6c376856908f6 0x1db43ab866302a2 0x1e8401880eb0f8a 0x1f5a018c6cf0fda))))) (q (q (q (q (w 0x1b2c39e801f04f2 0x17643f7844e8177 0x4b622d82b48207 0x7c3eb877d0042) (w 0x4fc04d41518e7a 0x9c3e087ed00da 0x18c391804b02a2 0x1ba43ce8127040a)) (q (w 0x7c3eb877d0042 0x6b401140278e7a 0x4ac35482250512 0x1b4040807f096a) (w 0x1d4c0ca813f0312 0x17b428a85e5009e 0x2e442f785630286 0x1f5a011c425021a))) (q (q (w 0x18e39e801f040a 0x14541c082ff05b1 0xf643ea85ed1116 0x29c12f821b0122) (w 0x7f403381ab00da 0xfbc09680230e0e 0x1df40108171084a 0xb1c168801f0fae)) (q (w 0x18c39181c5004e 0x8f455c86e90e7a 0x12c3e0809305d2 0x1f5a011c0bb0d96) (w 0x1f3c39e801f037e 0x642011c6cb0046 0x116c104823f0816 0x1cf400f87d70d96)))) (q (q (q (w 0x1f3a013c6cb0c1e 0x9e36580270316 0x2fc18a81630225 0x80410288a7012e) (w 0x229c0d382050c1e 0x6c43eb879d0e0e 0x1da439e801f000a 0x8c34286cb004e)) (q (w 0x9c012804c804f 0x1cf400f87d70412 0x238c1a040258d96 0x18e0b1840b0d7a) (w 0x11dc237856f1759 0x4a42058149086a 0x18c100812700b6 0x1340948097017e))) (q (q (w 0x69c1048205004a 0x1f5c3ce8707114e 0x1cf400f80050362 0x9c01186850d96) (w 0x9612486ec8047 0x276c376402789d2 0x272a02dc6e9003e 0x1bac1e080639122)) (q (w 0x2a411a82c70566 0x1b9c36f82fd066e 0x31c52688ef093a 0x1b5c1f887ff0dba) (w 0x19e02586e3115a 0x1284040c36d0049 0x1b5a05dc6e9066e 0x1b9c36e80a910d2))))))) (q (q (q (q (q (q (w 0x1bb403384e91072 0x1b8c37480bb003e 0x9205dc6d50dd6 0x9637480bb1632) (w 0x2ee0e0890d1129 0x29641828b5d0dbd 0x2fe36a80870d1a 0x1b74089c42116cd)) (q (w 0x1b7405d80bf0152 0x1b5415984210152 0xdb459484e3092e 0x1b8c12486ed00ce) (w 0x101420486e70dae 0x1ba401283ed15be 0x1abc0d786d4804b 0x19e04486d1004a))) (q (q (w 0x2ca2013c0270dd1 0x44a05fc6e90492 0x9c37380670662 0x2fc25b86d50176) (w 0x19a437186e907da 0x1ffc33486e91072 0x1b42033c6690dd2 0xf3433440bb835e)) (q (w 0x48437141138dd2 0x1b7c11a882507ca 0xecc4a841278dae 0x138421f8ac707ce) (w 0x4860908123071e 0x49c37686e3018e 0xfb417e8825046a 0x127419c86d70936)))) (q (q (q (w 0x31e47786df058e 0x12a093c0ef0675 0x943578113018e 0x19c36e86690dd2) (w 0x13040368b48818f 0x10841ae888d0356 0xb1c17f80bb0227 0x19a437180950dbe)) (q (w 0x9435780670dba 0x31c05f80270dce 0x31c04086d50cd2 0x6d435740258dd2) (w 0x189a012c02500b6 0x9436a40278532 0xfac0ad8118804b 0x8cc313405b87ce))) (q (q (w 0x79c13340678a72 0x2ee07982de8103 0x244a05fc34b0755 0xe5406b40c786ca) (w 0x265422981a50c06 0x4c5c383e702b6 0x1d603a866a81e7 0x4661108225046d)) (q (w 0xfbc110806305e1 0x121c0124063846a 0x142094c417084a 0x2f3405e40518a4a) (w 0x19ac10d82ab0412 0x12ac0da8091123a 0xfdc5e886ef13ce 0x1c1421088670d62))))) (q (q (q (q (w 0x138c38486f50496 0x1bc400f870b093a 0x1bc400f870b040a 0x1bc205ec04b0e02) (w 0x4ae274811d823a 0xb1c11081cd05a9 0xbac08e412d8602 0x1bc404d840e8293)) (q (w 0x8fc24e849f0256 0xda4025409b817a 0x54605086f08257 0xffc11a84950241) (w 0x1bf402582c70442 0xcc419286f50df6 0x26c0a482fd0672 0xa0c35841218e02))) (q (q (w 0x196032877c8293 0xc9437d80050cd5 0x13c3be415b862e 0x486274812082bb) (w 0x52409080a10cd5 0x1272090c6f109d2 0x144442b414989d2 0x15b4387812282c7)) (q (w 0x62e24a82350b86 0x64638480a90e01 0x1bea0d2c1210e0a 0x54433581a50ffe) (w 0x1bd419c80bc834b 0x1bec0318700817b 0xcdc37e82b3034a 0x1bc417e815b0662)))) (q (q (q (w 0x1c140a8866b017a 0x544335809b0242 0x138c0c8415b8096 0x19ac05e815b06da) (w 0x2f6090870502a2 0x26a090c6290779 0x19ac05e86fb0662 0x2f608e809b82a2)) (q (w 0x126208ec35d0971 0x95c1d24151863a 0xb841cf838105f6 0xe0c576419186f6) (w 0xdfc15f41a59416 0x28c33741a5834a 0x42414287fc835b 0x2cec06683d90efa))) (q (q (w 0x15240d5804b00da 0x12e431685e90c66 0x75421083fd0956 0x4e4506869301d2) (w 0x28c33787290c9a 0x17c1a7845b075e 0x3020dfc7370e7e 0x1cda060c1e90692)) (q (w 0x17c0ea81cd829e 0x1a4a0f3cad70e56 0x6fc35a81e7124a 0x28c33780c10482) (w 0x1fb422c41bf8e7e 0xc05a80ca83cf 0x24459d8549001a 0x72429c804b0c66)))))) (q (q (q (q (q (w 0x1b436280ef0956 0x66409c834f0356 0x191c35b80c10482 0x13a4364868b0d9a) (w 0x4e410681bf03ce 0x243fd400383ce 0x1fb40368643019a 0x740e480ef0356)) (q (w 0x15242f4820f07b2 0x18cc31682b10572 0x10841fe85390e26 0x12ac0e48177069e) (w 0x243f6867e8013 0x243f686868013 0x1fb434140098482 0x30409c84e90012))) (q (q (w 0x6d44538003037e 0xb0a001c1bf0006 0x2b7c5714009803e 0x19ec0028792801b) (w 0x2d6002867e803b 0x1cda001c0030049 0x6fe3e280c1803e 0x1f4c0f3c01f00bd)) (q (w 0x6a602281a8841b 0xae41cb839b04a5 0x8461fb84450566 0x118a119c0bd0e0d) (w 0x2d320aac46d02aa 0x906337836503c2 0x199c124c1770425 0x19bc00f868908b2)))) (q (q (q (w 0x78412086330b1e 0x1a0a120c66f01de 0x7c34482410292 0x212c33d41498cde) (w 0x199c4eb8149062e 0xacc2108a588293 0x94e44180248483 0xd0201cc0390049)) (q (w 0x6bc33342578786 0x19bc0f980bd0506 0x52433241f38d0a 0x52633783c7114e) (w 0x19e404b82310639 0x27c4335849d0292 0x19c43438a230956 0x19bc102866d0c86))) (q (q (w 0x1020a4c67f0cce 0xb7409980b300fa 0x122416581bb03a2 0x13642be8515091a) (w 0xa8c17e85e50bda 0x199433c849d0442 0x4141a7804904a2 0x7cc0128341038a)) (q (w 0xa4433f86670292 0x81433686430ce2 0x11cc337877d009e 0x9dc1d184e08083) (w 0xe2c1a0843108de 0x11c427040498786 0x10c413b83a30716 0x249c0c585e4809f))))) (q (q (q (q (w 0x19ec33c83f100fb 0xccc0a883290ce6 0x12402783a50d0a 0x9dc1d1804b082e) (w 0xe2c33f80ad0862 0x7c33740498786 0x124056c689009f 0x7c0ba86888093)) (q (w 0xdd40be40b38cde 0x19ec03e804a8267 0x19fc1fd84250266 0x19bc00f83750d12) (w 0x29ba024c0490d06 0x1a2402486730666 0x19e2024c66f003e 0x1261ba8049078e))) (q (q (w 0x1a240fb83c31179 0x124012866f003e 0x124059866a8093 0x3b401240498d0a) (w 0x4ce212861e8167 0x1a220a4c16d1549 0x13e027868508b2 0x19ac0a8c1f70049)) (q (w 0x182c43581af06e6 0x7460fb8578838b 0xac42e183b905e5 0x1794223844111be) (w 0xdcc0a484250266 0x19c40e281d1004a 0x199c1fb80490c86 0x19e41638637009e)))) (q (q (q (w 0x232a0a4c66f0cf6 0xcb40a4866f035e 0x13c333840f0642 0x127417e849b0d06) (w 0xcf2027c67f0d0a 0x11bc0204149829a 0x19cc0a482f909c2 0x1a2424d849d0806)) (q (w 0x13c3428049003e 0x138c05640418cde 0x13c020804a809f 0x36c37d40418d0a) (w 0x2b604986b4809f 0x920a6c0410d0d 0x4442af4147828e 0x7461458b12838b))) (q (q (w 0x140a0f9ca650049 0x16dc5d5407380e6 0x88420b818b0992 0x1ea43df82c700fa) (w 0xfb417e879b0ece 0xaf402588ad11de 0x1f44598849b14de 0x8344ed8683003e)) (q (w 0x62c2db41f78e76 0x8841ae818b85aa 0xfb417e8337058e 0x12743b387a90f7e) (w 0x12c45688ef0936 0x7dc10689db0d06 0x5413e80f284a3 0x48c02a824d124e)))))))) (q (q (q (q (q (q (w 0x15b42d087f50c5a 0x16dc2de85bb0b86 0xd7411083f105aa 0x5611a82ff058e) (w 0x7dc3a887670f7e 0x9441b687a9119e 0x1a0c4348095041a 0x156025820d13b6)) (q (w 0x1543cd8331051d 0x8344ed868310d2 0x3b425f802481e7 0x1b410280a50e46) (w 0x3cc04386a706ca 0xdb43df87ed0e0a 0x1a0c02a879b0ffe 0x1560fb820d13b6))) (q (q (w 0x8343e740ed8f9e 0x1a0c002873a81e7 0x3cc3cd82eb049b 0x234401640f38f9e) (w 0x1f44076810b12ca 0xb639d86a701de 0x1b4112815d0ff5 0x18cc2a481ab07b2)) (q (w 0x197402583f31452 0x17a407686c90ea2 0x5761ae894d0c5a 0x1d4432e800b0f51) (w 0x57420e80950956 0xb401281e90e46 0x14341888d0f7e 0x1a9c07787d1034e)))) (q (q (q (w 0x20543cd80f30e76 0x1e6c39d80050d06 0x92005c7cf041a 0x7bc012402d83ea) (w 0x5760c2802481e7 0x8020c2c1e90049 0x7ec01241e98272 0xde01b802483df)) (q (w 0x2c8a0fac6010049 0x4e40c741fb8272 0x8064328024831f 0x92128c1391129) (w 0xd34012425584aa 0x186030802484b7 0x920f8c1f10049 0x4e409b40258c1e))) (q (q (w 0x4e609c8280826f 0x97e3e784d30419 0xd7c3df81051805 0x2c641f682fd0d4e) (w 0xb1c24e83390ece 0x1b243e788ef0f52 0xec457426781da 0x99c129403b8332)) (q (w 0x2cc43e887d30076 0xee12687cf04be 0x25a126c2ed0e61 0xca402581bf00ce) (w 0x12941c6820d049a 0x189c252829880cf 0x279c3498067145a 0x1d04051873f1386))))) (q (q (q (q (w 0x6e41c6820d06ea 0xb4401882ec80cf 0xdd400f87d901ce 0x2245ec41b980ce) (w 0x39c36781b90f42 0x6ac033801f0fb2 0x7cc391406786ea 0xec2033c06701cf)) (q (w 0xcdc17641b982a2 0x342106c3c7093a 0x1a4c39980db0842 0x12744e1831d0652) (w 0x6b40dc873f094a 0x19c106874100be 0x248c3494067837e 0x1cda068c0050e66))) (q (q (w 0x8840c540b5816a 0x12c33f818b858e 0xccc1f6867b0ce6 0x127424d82fd063a) (w 0x14343866506d6 0xb40a8836d01b6 0x19c1b683cd034e 0xc744c180d08373)) (q (w 0x12ac02f81c105fa 0x61439181510e7e 0xdb406d81a7005a 0x12740dc81ad00ce) (w 0xdb41e3806706da 0x14c40d5406780ce 0x24bc12c823a81a3 0xc5c143849f09be)))) (q (q (q (w 0x19c271800301a2 0x2434440039262 0x7c00180590062 0xf6414282c88007) (w 0x15242f480cd0196 0x2cec319862d0212 0x12c39b84210a72 0x193402f82d1047e)) (q (w 0x19a004c06d0956 0x54439f81c1039a 0xb434981ad00be 0x1ad2068c003034e) (w 0x127c1f684090012 0x3a40c287230382 0xb43498365035a 0x1cac0a8873f00ce))) (q (q (w 0xcb400181a701a2 0x6ac00180d10e56 0x1cfc00086928007 0x260e08151005a) (w 0x1e5a016c2270231 0x7c01840b5816a 0x34607787fa8063 0x8dc08983bb0425)) (q (w 0x18cc2c786270ada 0x24fc127849f07da 0x14e405481ab00da 0x24411380670956) (w 0x42644681f30e46 0x1c4c084882d0c89 0x83c319858f010a 0x127c1f6850d0842)))))) (q (q (q (w 0xd74054893f049e 0x6ac03685e900ce 0x12ac44685390c5a 0x1a2a084c1f30e46) (w 0x4240bb864701a2 0x237c0258091044e 0x127c1f6820f0a1a 0xd7449f80a9049e)) (q (w 0x6ac042806d00ce 0x17a431985490842 0x14e431785f70c5a 0x7cc39184ab111a) (w 0x1afc077824881a3 0x18cc2c780d10d3a 0x21400180670a72 0x1c8c255888d0356))) (q (w 0x3bc46840d183e6 0x1a8c12381770213 0x1c8c06887970d8a 0x6ac042806703e6) (w 0x68c003111a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,37782510914148618087931929),(1,136903493328940),(2,5704785945),(4,57128423135041808756998169),(5,1135039061721260144),(6,1121514519011057833),(7,9445732883617782431840),(9,1612353544764841991),(10,20771581035802243777691469258829668418),(11,39187828548726293427423201759848740359991501914118),(12,99135754568056224639819793),(13,77682855977694953697222729),(14,963886878691082305),(15,1040449),(17,2031656),(18,11879653420),(19,209465488916593),(22,59485244981182859689042600359226785798),(24,9372067485268745330753),(27,86321394720812),(28,12550643756),(29,8855252375090376745045),(30,815237854216757292),(32,16979787800),(33,1139514621720789050),(34,851279839670779932),(36,139098422247448),(37,102),(38,1425552),(39,140751716122676),(40,1211526579919355970),(41,14020088508101597437981),(42,136905305170032),(43,139104396091610),(44,139650124816510),(45,108209708072506589899702312),(46,139104932921397),(47,16711024704),(48,15570640940),(49,42540427594552614250528770902995894345),(50,9445881505704826306656),(51,136901345148972),(55,12544200349672429264915),(57,1825627334084560366438563857997830),(58,5608188532665729908760),(62,5192928240599697688759306981908553),(64,70125667485965818361127048),(65,106390084249003342296588320),(70,98966248267805),(72,37783101291044111588491323),(73,11342651478),(77,140204444123188),(78,1135009365041324077),(80,140199812669465),(81,136901345615936),(84,4612194980717128228937),(85,111225344864159682825560109),(86,84118411411496),(88,279804977834492407918379696157),(89,11342512172),(90,14228324452),(91,262466260354309242285340016644),(93,106389641527147773028737041),(94,16711581748),(95,122609909063777),(96,1040484),(97,136897721016344),(99,106390084249003342497554457),(100,841825826218405933858657837069),(103,139103053717532),(104,616548849656252067106376917036),(105,812122821726034709945124069384),(107,1769972933713297474),(108,9482766001495859527733),(109,140751716917332),(111,7221280614359363798183568682098724),(112,1153058407294771296),(115,12147179564),(117,140754199945369),(118,16107511920),(120,1806001730732261442),(121,103916399468588),(122,95668317397088),(124,9187559540725594259609),(125,95668317429856),(126,88520954880096),(127,88521156264033),(128,3006801),(129,13023838213037258874909),(132,14056855869068688097309),(133,1080956273908129837),(135,4686022496006420865092),(138,64684910619031426663456832),(139,138548733771862),(142,14020088513050138386517),(143,1148536116775272544),(144,309521885637935054162676547644),(145,12618036868861838139465),(146,309521886228262385869476298788),(147,871543943390394555002683662365),(148,9445872479256936554597),(149,34155881038276065239441428),(150,37783101282031965806698569),(151,13134568225872583958569),(152,1711436585461309485),(153,111225344837136434384445481),(155,1080980464439009325),(156,1153060608935428141),(157,9445881516150320857160),(158,279805582445030211018172047405),(159,34155954888288459867660308),(162,9187437899548948561984),(163,103365905317932),(164,9187455947487663292513),(165,38387564223370526038818852),(166,10201563160),(167,309519165702428374188352053273),(168,139100905971756),(169,13208400238713585934383),(170,13577312604388730732591),(171,348491184375758212094285534785086683521065),(173,1153061709050970164),(174,97318121644076),(177,2393604136999695115873118600085536),(181,742796666782169733297973993489),(183,9335174008116509614133),(186,140204443893813),(188,126035128777207019330576404),(190,140754200223840),(191,12483272827),(192,32039854976032446888329220),(193,136903694803113),(195,974901),(196,1860053724232826930),(197,42540468137088900846750788797713784905),(198,1121515068766625940),(199,131953274978349),(200,77078356025829638228484192),(201,1121512861085442101),(203,1711436585125765173),(207,136352864477225),(209,11363460090922572947476),(210,995415372738592796),(212,815232900709957660),(214,136901344886808),(219,37783433323425290766360617),(223,2080868),(226,17614319630944209284766989151209930758),(227,4685981958111746170921),(229,122610379309153),(232,38387564200851425169088550),(243,16711147632),(244,1135011022429716525),(245,628940945541378517849575530549),(247,139100905775148),(248,76473745560068735284199468),(249,12550840364),(250,102815679848492),(251,1121528259953000560),(253,62129118257197),(254,140199545086105),(255,917568),(256,1139547611097169964),(263,1603340847951945795),(264,59485528969582654300809245979098554374),(266,1144006672785088537),(267,13208400242012188368963),(268,3911101602428839051268),(270,7584161893),(273,940910601038916734831345434684),(276,11953868503918762827780),(277,262470491963644309505084358662),(278,14020097521898996146236),(279,279807698175922038052412039204),(280,20771662138204163540961468759979401222),(281,1474612),(284,1535763211088166944),(285,1638599),(286,1753287),(288,309519165702428382435561971741),(290,1139532215987470420),(291,14020088499304699232315),(292,11806425149670160670752),(293,1148554810352140489),(295,119307279974472),(296,1135006066506440749),(297,16980025388),(298,109964384665644),(299,1148557009375559776),(301,9408979020803512442924),(302,4612172440176452583450),(304,63473212944554978990662307416054562822),(305,9187383881097264046233),(306,140754200223945),(308,32040260867454665727557638),(309,32039854976030797620887556),(310,1711436585125765165),(311,279804977465557526442846486548),(312,990910679572783257),(313,1139531116745236680),(314,812122821726079750340384202820),(315,1786060),(317,1603340847750160425),(319,309519165813086324480763338793),(321,140754200436905),(326,210015244730481),(329,9445872496306279850184),(330,9335119975916029411356),(331,107598567364772951415431209),(333,116553870123049),(334,9445872495206566789216),(335,65289410742100056613847109),(336,42208039763080532313131486668594520104),(338,279807698323495990643430916169),(339,20771479613851007510316186828466847764),(340,140204713124053),(342,14020088501504192249901),(343,92365688152117),(349,12396644407632368042000),(350,1148557009912242329),(352,114912455172192),(353,1144013819610669081),(354,132505178087520),(361,1143983582973763637),(370,17047404630),(373,140204443902048),(374,139652205051969),(375,12544240881519320178708),(376,2292167331389503088786219503059017),(379,279804977834492407918379835437),(385,279804977834492407918379835421),(388,34155954825249611298906159),(392,562166078558495500540049430390451768672296),(393,119311441764448),(398,136903762042976),(399,119311441272928),(403,126035128795223068785475604),(404,136903762026592),(405,119311307055200),(409,136903761928288),(410,119310501748832),(411,136903761535072),(413,106389641527147772827476000),(416,1148557009375559900),(426,12544200349672429494291),(427,15237542088469494849586),(433,106389641527145573267013661),(438,141304358969440),(439,140204444623049),(440,139103053766752),(441,13134590743870720811049),(442,141304224751712),(446,121510330343520),(447,139103053652064),(448,141304359002208),(450,139103053717568),(453,141304224686176),(454,141303956250720),(457,122610379333728),(463,140202699579488),(464,12913288357382577635358),(465,140202699612256),(468,9445732885816805687392),(470,139652943790177),(471,1157564759124344929),(476,2150175607069896720337866078683142),(481,16980353120),(483,140754200207456),(486,140754199715936),(512,131954817966121),(522,124826092376219787238793261),(525,139104864337964),(545,38387564200851426981093421),(551,12544222867120810532893),(552,2292174757820739162940198795452420),(554,13503584176538450182190),(572,37783433332437438158970921),(574,14020088508101597700156),(575,102811048443932),(615,66498742336049359281422377),(621,210015244632158),(622,12618104422856315822165),(637,136351992684588),(640,1139547055434661916),(645,309521886228302930912586891324),(647,1878060425221546020),(650,3514709),(651,279803768465896887926265348125),(661,15680281962288046235690),(663,111225344823623436009480237),(669,3219739),(673,999920078253670556),(676,3547421),(677,1896082521251790898),(682,3252519),(688,2535558722512516134796365530431500),(689,3547437),(694,3383655),(697,3547445),(702,3383611),(705,756690502862282780),(706,1144051209113862297),(711,3547457),(713,16911933493),(714,3252549),(719,3449161),(733,3449173),(737,3383639),(746,1080956277935153192),(751,3514721),(756,3449189),(762,3449191),(763,3481969),(770,111225861386506744732852297),(805,2393564522011669832017055712936006),(905,309519165960714326864380264496),(906,138548934582325),(913,1523770),(958,2089104),(1006,107599010140683813456879657),(1014,14295670937),(1015,3416405),(1018,3481957),(1021,25942680000359466098801101315672540797323817566212),(1023,140754200207513),(1027,3416445),(1028,34155881083312061513310249),(1030,1607820805126094880),(1032,34156213151735780800331821),(1034,12147990681),(1035,37783433399986485908176946),(1043,102762421305909871135760404),(1045,3383679),(1046,11806353092076122800157),(1047,106389051217824416216391709),(1048,314473646385435442063478226985),(1052,136904768659609),(1054,13134644787066249257001),(1056,118761551200325),(1059,140754200207512),(1060,292188005484524000307753648198),(1061,1245271),(1062,140754200223957),(1063,3137889),(1070,30528955996469640005132313),(1072,703187724824866011978448142348),(1075,136903694819497),(1076,136902687924377),(1077,3416421),(1087,1711436584052031547),(1094,1482813),(1106,16980025501),(1107,14295670941),(1114,1139529467276009625),(1119,12550840477),(1126,111225861386506744800010320),(1135,111225344855152483302383633),(1136,15237582624166085664855),(1141,4686035998007800537148),(1143,140754200223897),(1147,102762421346442267177754644),(1148,102762421346442267177951261),(1149,9445872496856035664072),(1150,109962437927013),(1152,106389641527147773028802592),(1154,139104932995241),(1156,140754200109209),(1157,16107503721),(1158,117110606307481),(1165,118761551200349),(1166,309521886228293921512698118192),(1171,13134568225872584286281),(1175,1121518367436087494),(1180,1711436585125814331),(1183,37783433305408145155653652),(1193,1157564209166270528),(1198,103367511445551387431854150),(1201,111225344855152483302449200),(1202,131949784834093),(1206,1720444884832100455),(1213,14362271808),(1214,9297969753445880012840),(1217,68727060930624),(1220,309521885453440587979123294228),(1221,9187559529729337131161),(1229,1860053724232704050),(1241,2292179711696774761222180664901661),(1244,31133566489239492302905385),(1245,9482747966750614061140),(1253,267426484283590783378655854660),(1254,13134568225872584024105),(1256,1121515610670022720),(1257,14631403584),(1259,136349642924073),(1261,140204444033049),(1267,12483272765),(1270,1153060607593242805),(1272,11275534389),(1280,1139510221459685404),(1282,2089018),(1283,1139541012483276864),(1288,108203214796076295335501894),(1301,1711436584387829820),(1302,1711436583582261277),(1307,102763306790157805840179220),(1308,108203546837467422882717769),(1312,4612095894377695051836),(1313,14093884496544365551703),(1318,140204444623017),(1320,140204444623080),(1323,1860056473280585831),(1325,13134563722822712401961),(1331,1715938536156971058),(1332,959377234703098004),(1335,140204713124056),(1336,1139547609755222205),(1342,9372067513853228417064),(1345,3800484190580992712740),(1346,3984960646214058680393),(1348,267426484283608802176017252420),(1350,1966319),(1353,240188780772721990180549165076),(1358,16644251734),(1359,131957033074761),(1360,140754200207561),(1363,1153058409979388057),(1365,140754200109225),(1369,136903627710633),(1371,14093884498194169995367),(1376,118761551593565),(1380,309521886228262383120697229360),(1387,136903493492905),(1389,15237506058024617959494),(1394,15385147564608570368041),(1406,4686036006805302992956),(1415,139650057355289),(1418,13134590746619634556964),(1419,13134644792563942072356),(1420,140204713124072),(1423,1157562001888510016),(1433,136902687924376),(1436,17114800186),(1437,37783433377474536360345636),(1440,954862637341638700),(1445,309517654397539377514107281445),(1448,12080414745),(1453,127246120690711298348589129),(1455,309519165960682791220285775897),(1458,1607853793696514108),(1459,534854477731978012912031408188),(1466,762647535731209033245463379988),(1473,136905372278936),(1476,16980074677),(1478,4685981958111478079561),(1480,13134590743870720876589),(1488,9335174018563144925248),(1496,1157562000948854848),(1504,1157562001888378944),(1505,140754468577468),(1508,963886881912397913),(1510,110512596787337),(1514,98962757918761),(1518,139650057355305),(1543,132504641413273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17643af81270d3d 0x44e1ae8327127e 0xc427480d10015 0x34604c8003035a) (w 0xbfc163823905ad 0x3bc1af806d022e 0xc4274800b02ee 0x1b340d381c1035a)) (q (w 0x19c068879f0d56 0x6ac04280990006 0x138c01881ac81a3 0x7f2068c09901a2) (w 0x16408bc77d02ba 0x26406881ad003e 0x1cc400481a681a3 0x260018067035a))) (q (q (w 0xc0028b41011d 0xf404741198356 0xc00481190cf2 0x2622004c0d10356) (w 0xb1c44681f302fe 0x23bc24e869f05fa 0x140d5806d0cca 0x2406d806706ba)) (q (w 0x12ac07340d18006 0x23bc19c811301cf 0x1b40f0849d05fa 0x36c03380d10356) (w 0xf404780030012 0xc00480db0356 0x36c002814c8227 0x44e08980030012)))) (q (q (q (w 0x6ac08980a70939 0xd7c0c541138012 0x1f643d6876b0f86 0xc06d80670d56) (w 0x2400f849b07da 0x18b45ad87a48233 0x1c8c2558a2d127e 0xd740d5806d03e6)) (q (w 0xc00480db00ce 0x5624a8014829b 0xe3c0a6813b0ed9 0x7840bc85d9105e) (w 0x2c025811901a2 0x127419c825305fa 0x6ac036806711de 0x7c001800901b6))) (q (q (w 0x19cc073823081a3 0x36c033836f0cfe 0x199c33886430006 0x1a1c0f080090506) (w 0x344341866505da 0x140d5803d0226 0x19e001800901b6 0x1a0c03381510401)) (q (w 0xf4002811301a2 0xc00480db0356 0xf4051808e80cf 0x2406d80670356) (w 0x1c416b40038006 0x3b436440098596 0x19e199824a807b 0x1c600283c701b5))))) (q (q (q (q (w 0xf3422d805f0ce6 0x1c4024408f89d2 0x13a41e6845b00be 0x17c038868681a3) (w 0x34427483cd08b6 0x1403e867a80e3 0xfb418e80db085a 0x294424e83c7016a)) (q (w 0xf3404780710096 0x116c02f84e90006 0x26c19b817480e3 0x1c6274849d00e2) (w 0x1f633980050eb9 0x1a2033c06700e1 0x143cf40718102 0x5d404d40818d0e))) (q (q (w 0x2d2068c003011f 0x23ec14940e7885a 0x3b61b784e9062e 0x19c07681490939) (w 0x13a076c4e906de 0x10407680050362 0x3b622d805f09d2 0xc45381e9034d)) (q (w 0x23e10280ed011e 0x76c0ef800302b5 0x17a441e80b48227 0x199c02580d10c5a) (w 0x23c0408b83000a 0x46622d805f01da 0x34408c80e70981 0x23c040811306ba)))) (q (q (q (w 0x116c02f806701da 0x36c05040e789d2 0x13a404780e70cf2 0x1afa047c45b00be) (w 0x13c22d805f035e 0x1ffc274828309d2 0x205a050c08f09d2 0x36e0c384ab06ba)) (q (w 0x116c02f8a4d055d 0x23c27488ee81cf 0x3b404986c081db 0x116c02f808f035e) (w 0x70c0ca80da8227 0x26e452686cc81b7 0x39c06d876b0096 0x19c0508113058e))) (q (q (w 0x2ce41b7845b00be 0x116c0d7805e8227 0x43412d85828233 0x62c541834f06be) (w 0x23f427480ed0d82 0x1ae418580e70096 0x44c526836f0232 0x23a033c0a100ce)) (q (w 0x13a4033815b01d6 0x116c018805e80cf 0x1f12047c11b00ce 0x23bc3d740a19372) (w 0x1ffc3d040e780ce 0x19c22d805f003e 0x116c0d78b1e81db 0x3b4050876c8227)))))) (q (q (q (q (q (w 0x19c0898aa701ce 0x28404780bc8143 0x1db2047c45b03ce 0x1f643d08015181e) (w 0x101404989051072 0x6fc00f87570d9e 0x23c033845b00be 0x23e16380da802b)) (q (w 0xc200ac0150095 0x1b3a050c01f00b2 0x126c202804b1372 0x39c3b680bd01da) (w 0x17c0df801f0142 0xe34553806708b6 0xc05e4015802a 0x2e0a050c1cf03a6))) (q (q (w 0x543448215002a 0x116c02f8067003e 0x19e1fd86b8802b 0x1ab44ed82eb0cc9) (w 0x1a7a073c693003e 0x1aac27188ef00c6 0x1a9c15980a90616 0x21a434b40ed802a)) (q (w 0x276c332869d01da 0x1a4c073801f0d5a 0x2b0438940ed8d46 0x10841f781fd02c2) (w 0x1a5c10d82b30d56 0x58412a8ac08227 0x18b430684c112c6 0x4f408983d90bd2)))) (q (q (q (w 0x108419883ef0e2a 0x276c33282bd0d56 0x2b5c34b86a30d5a 0x1a9c349801f01da) (w 0x26a073c0e7002a 0x199407680e70fda 0x1a4c00f86ad13b6 0x6bc345409b8096)) (q (w 0x2d92073c6930136 0x1a42076c7dd06ba 0x71c356826d040a 0x12c58b85e90c5a) (w 0x10a404d868b020a 0x1a9c07380bd0006 0x7c34940e7802a 0x39e07386a28227))) (q (q (w 0x1aac58c809b153d 0x1a4a04dc01501ce 0xcb4332869d000a 0x29bc04d86970672) (w 0x1ab204dc0e70d56 0x69204dc09b0226 0x8ea073c4b706e2 0x44e08f83130322)) (q (w 0x1aa208cc1df0559 0x75443f409b8136 0x4ee1618740823f 0x4ec34480310145) (w 0x2f74018c0590fae 0x4ee182827480b3 0x2c3a0a4c0150045 0x1084153414d8062))))) (q (q (q (q (w 0x7d4367415187de 0x8d4508415b80b2 0xb34167876d04d2 0x86c2b6818904c6) (w 0x24e425580910c4e 0x4340cd815b0e4e 0xb4c0c3866302a2 0x10843a080310e16)) (q (w 0xfbc04982e9047a 0x1f140258015007a 0x8620adc0590d9e 0x87c2b681891422) (w 0x24e425580910c4e 0x57611a83ef0842 0x3d405780210099 0x1840ae8a7c8043))) (q (q (w 0x61c3318111033a 0xc438582d30d9e 0x2cec0868015007a 0x8410187270956) (w 0x1f14025815b00da 0x1a2419b80930e82 0x1b3c00a803d029a 0x1c2c3ec82d300b2)) (q (w 0xe404d40218062 0x8601087d680c3 0x1a22057c3750799 0x576018815b961e) (w 0x840ae80af0fad 0x5342c286888043 0x1f14011801b093a 0x12dc02c80310eda)))) (q (q (q (w 0x6c0b787d68037 0xc438580590d9e 0x1e8456b87d6829b 0x6c3678741000a) (w 0x6e02c814d0d12 0x541d787ff02b5 0x8401880590046 0xa843e240318036)) (q (w 0x5401e83af0936 0x1e8400d87d90042 0x6e3eb80590062 0x24ba010c0870135) (w 0x844235400d801a 0x189c317856d0bee 0xc61fb84450922 0x127425b8015075d))) (q (q (w 0x1e6c5d887fe80b3 0x8b2043c01f002a 0x12dc38a8737004e 0x7c05186f1094a) (w 0xdf413840278036 0x1640438731004e 0x1cc2013c01b003e 0x6c00f80270662)) (q (w 0x1660d680bc804f 0xa72043c01f0132 0x320a6c33106ea 0x5345c6873303d6) (w 0x12c0b781830e56 0xcc4043873f0d6a 0xf4013801b003e 0x6c00f8731002a))))))) (q (q (q (q (q (q (w 0x6c00f8730810f 0x68c0368a68829b 0x22d41ef809b0436 0x190431c857310d6) (w 0x7c20adc4b11486 0x71c0ad870d070a 0x2543ff873306ea 0x61c198873f0e56)) (q (w 0x5408d890b020e 0x7c0138087029a 0x7c0a284450036 0x12c0a680270036) (w 0x544c54027837e 0x8fc0a680870236 0x1fb405e4027804e 0x20c2013c14d004e))) (q (q (w 0x1294214811d0062 0x7c051403182da 0x6c252828c810f 0x164c11686271056) (w 0x6c0df8087017a 0x21e00d801f0e7e 0x3640a2c8ef0e65 0x67416b414d85a2)) (q (w 0x1334094834f162a 0x26c0ca81ef0e46 0xb1c17f844f0a96 0x1fbc4358b91029a) (w 0x3644b686390c76 0x16424882d1003e 0x98202cc01f0132 0xac42b6882b042e)))) (q (q (q (w 0x1794008816502e6 0x2e440e888110886 0x4622283ef0922 0x233415c82b104c1) (w 0x1834009821702a6 0x17942f4856d1056 0xfbc2488b150296 0x23842db414b888a)) (q (w 0x2a24112826b06aa 0x4c0a5811105fe 0x12441f78445042e 0xd3c24488ef05ca) (w 0x4a4248801103e2 0x2f425684af01b2 0x16425887230146 0x7c01382d1010e))) (q (q (w 0xd52009c1bf0036 0xfc13584db076e 0xae406b856702f6 0xf644668465044a) (w 0x21ac304863b041e 0x17cc2b685f50fde 0x52c08381110026 0x4a400881f1069e)) (q (w 0x1c8c05180bd01b2 0x16425684b1095e 0x21c01382d1003e 0x11140df83ef0922) (w 0x12c04380af0036 0x6c00f80150e76 0x4e49f8a9c8023 0x6c33384e31211))))) (q (q (q (q (w 0x1afc35a801f000a 0xfe1ae84c0804f 0x199c27185170799 0x1ae4002810b0036) (w 0x9c35a801f0136 0xc16881c103f2 0x9e3658015007a 0xf421481090981)) (q (w 0xc08581c10d9a 0x16636586b5002a 0x164043c8150135 0xd7435a80050cce) (w 0x199a013c0270d9a 0x7c002801b05d6 0x9e01386b50d96 0x1afc453820503d1))) (q (q (w 0x7c00d8003004e 0x16625b86cb0d6a 0x6c02c82a90d99 0x1afc36586b5003e) (w 0x1660d38027804e 0xf2045c08b0135 0x7c39e40af802a 0x7fc054872a81af)) (q (w 0x2c5c362410783b6 0x8a084c03d0d9a 0x6bc00f801b02ea 0xdc41bf89d28217) (w 0x1e7408980968253 0x9141d44113802a 0xe2c089832b01fa 0xf0c1d441138efa)))) (q (q (q (w 0x44c002804901fa 0x281a07ec77d0716 0x4a422d84c90a86 0xea407d82050716) (w 0x1df402380fd0252 0xb143be40fb8716 0xe4c1a040fb81f6 0x3ec1d1805701f6)) (q (w 0xe8c1b8806481f7 0x10c407d838b04ee 0x4d4135406584ae 0x19406b801a81f7) (w 0x20439f4065802a 0x3f61bb809a8103 0x44e2008015033d 0x4a094c41f0829))) (q (q (w 0x12ac044879d00da 0x6ac44684fb0e46 0x4e0cc841b0faa 0xbbc16d829f0ed1) (w 0x8f405280a7058e 0x1e7403680950f56 0x1df431685bb0112 0xdac06b801b145a)) (q (w 0x21404d80890f3a 0x1f5427d87230356 0x1f0400981990836 0x113c47c824e8027) (w 0x2d443487c08113 0x29c12486c4814f 0xd943df83270b0e 0x29e39b80ef0f2e)))))) (q (q (q (q (q (w 0x12ea06bc39f0035 0x6544cd414b94ce 0x6a0a6c1870956 0x3443ce4153840a) (w 0x26600f801b0132 0x19e414d81170d7d 0x2f400f801b0132 0x127204cc79d0006)) (q (w 0x34619c801f1376 0x182a08bc8a50135 0x14bc1fd815b8a1e 0x5d400d415d884a) (w 0xbac0b0c79d003e 0x59600f879d0036 0x14c0b6c00708a1 0x110406881511456))) (q (q (w 0x4f4408846d0eba 0x18340a1816502c2 0x17bc2f485630c5a 0x1d1c0c9810d1722) (w 0xfbc04c8425026e 0x1e7400a879b0096 0x12ac50240d18f2e 0x6c025879708f2)) (q (w 0x7c068804f1376 0x19e20b0c0990f3a 0x58435f89db10d2 0x5863ce801f0036) (w 0x12ac11188bf0e45 0xacc3058ac9100e 0x77c0b0875d0a5e 0x13c4dd84e306da)))) (q (q (q (w 0x1e6c09b80d10df6 0x1e5c04c879d002a 0x26a027c01f0036 0x81c00d409981e6) (w 0x33401780b681a3 0x75c01c402f8196 0x6a01cc1d90136 0xe439140f38702)) (q (w 0x543a840398386 0xc1448041378ea6 0x1a1400a868282c3 0x197c00a865c82cb) (w 0xd7c081812682e7 0x48c1da82128207 0x182430a85c30b1e 0xd3c264841712c6))) (q (q (w 0x30c00d84e30072 0x1cc49f40c38362 0x2e429d85d30742 0xd5407281bd068a) (w 0xacc185833b077a 0x15f41ae84ab032a 0x18b42dd8627029a 0xe412386310bbe)) (q (w 0x396027873080e7 0x7da02ac01500a9 0xc0094123802a 0x53615e8010824f) (w 0x242008c2eb0021 0xff409940918392 0x4a625981288267 0xbc2000c0050001))))) (q (q (q (q (w 0xfbc11741758602 0x5e608681c482ef 0x6a0bdc4e30035 0x137c00d417f89ca) (w 0x616104801a8307 0x6a0c4c36d0035 0x134c1d6401b89c2 0x646269820a8317)) (q (w 0x26a042c0850135 0x3dc04d419383f2 0xde01b809a81ef 0x26a0cdc1ef0135) (w 0x31407f409b81aa 0x31606281e881ab 0x1c3200bc307002d 0x109454240ff82a6))) (q (q (w 0x67e207849e833b 0xdd439f84a514ad 0x249c15285e50566 0xc24e8737084a) (w 0x27420d2c05f088a 0x15b43068a390c0a 0x109449385e50bd2 0x69439b81b980be)) (q (w 0x5f20d2c72b0006 0x280439f417d9782 0x1b402f817d0152 0x2e820dfc1ad00ee) (w 0x12341a7873f16ea 0x209c16e88f70152 0x15cc28a81bf02fa 0x6742f785ed0e66)))) (q (q (q (w 0x1cdc2128221124e 0x1cac187800300be 0x6a0cec1a5035a 0x2f0424e41a5951a) (w 0x1cda0dfc19d0666 0x6fc001805f038e 0x6fc43386b4837f 0x133a0dfc19d0666)) (q (w 0x64c0f680d514e2 0x219c35a80310e7e 0x28c168864d0642 0x6fc02f819d0006) (w 0x213c5214031834e 0xd7c07484b1077e 0x23ac39f81930086 0x7040188733072e))) (q (q (w 0xc3402f8445034e 0x2a4a018c1ad037e 0x3a41af82c7061a 0x10e0d68077037e) (w 0x10c03bc38f0349 0xc400a89530326 0x4d4220852a8087 0x89439b40d58302)) (q (w 0x16ec1ae830d05aa 0xb1c214803f0c5a 0xe4426e40e98e66 0xb5403c80e901aa) (w 0x16ec2558a3700de 0x18b431780450b86 0xd7401f80010c4e 0x1934021873f0852)))))))) (q (q (q (q (q (q (q (w 0x6fc186800300be 0xb1c4bd81c1035a 0x9940ce40018e66 0x17a409787368087) (w 0x1cfc214803f0c5a 0x219c35a804312a6 0x17c0e080010642 0xc40df819d0006)) (q (w 0x2cca000c04b034e 0x540d2403190d2 0xb4400086f101b2 0x1cfc06c849d05f2) (w 0xb4402f817d0152 0x1cac39b80010de2 0x129408740438062 0x116110873f0842))) (q (q (w 0x217420b819b0995 0x6e418e82b3054a 0x364025849d088a 0xb4402f8043008a) (w 0x1bc4018872b0e6e 0x4ac39940438002 0x1bc402f807b0086 0x1cdc018872b0002)) (q (w 0x11605480108087 0x4402582b300c5 0xc04022873f01b2 0x17c021866f015a) (w 0x46c00086f105a2 0xc6018872b0e6e 0x1ad400081b30de1 0x4433740438062)))) (q (q (q (w 0x12940a940458086 0x55c163814480c7 0x884185873f01b2 0xff4168872b020e) (w 0x1ad400086f100be 0x114021866f0062 0x18c4f3406f8382 0x1272031c421023a)) (q (w 0x18b4031873f01b2 0x437882d10bd2 0x1bc19c804500be 0x132a031c0430cde) (w 0x1f7420b873f01b2 0x7040258063139a 0x437882d100be 0x172031c0310d6a))) (q (q (w 0x5406c849d01f2 0xc400086f105a2 0x3b2021c0430cde 0x17c021873f0842) (w 0xc435a80010de2 0x1cdc0258063008a 0x46c0a689f08003 0x62a018c00101ca)) (q (w 0x2e34399800d04e6 0x39402f88670e56 0x1ad44a9800d8002 0x211a018c49d0062) (w 0x40728953029a 0x1ccc5c683c68087 0x39402f804b109a 0x1caa022c0430002))))) (q (q (q (q (w 0x407280451542 0x219c0e386b4808b 0x4072832d0006 0x12c39b804300be) (w 0x340cf40638e56 0x12c5c68733062e 0x1141ba8063047e 0x4072805f002a)) (q (w 0xdd41e3400d8086 0x1bc2022c00101ca 0x114025800d0062 0xcb418b8114801b) (w 0x10c0258045001a 0x3600080e500be 0xee411583530241 0x3fc25580a108fa))) (q (q (w 0x1ca42fc86311422 0xacc006873f05fa 0x2e3411a83f512f6 0x1ccc02f832d0e56) (w 0x40728329062e 0x5e00b80318c9a 0x10e071839902c5 0x2b6c304898302a9)) (q (w 0x54c4f34045888e 0x18e2ce880708fa 0x27c01885df0105 0x19bc17e801901a6) (w 0xacc006873f0662 0x8d402f83f50652 0xc5c399832d0e56 0x1cfa018c00101ca)))) (q (q (q (w 0x1cac5c6800d00c6 0xc5c399805f065a 0x18e00080e50652 0xbf403180430061) (w 0x17c19483310cde 0xcb4395823512f6 0x407283170e66 0x193400c80168063)) (q (w 0x8d402183f50e52 0x1ccc198866f12f6 0xca4196872b062e 0x17c17e800101ca) (w 0x279c05c81bc802f 0x3c40a9853f0e1a 0x31c2468489059e 0x176c17a895d1422))) (q (q (w 0x167c2be85c30ada 0xacc39480170b36 0x8d40218b8d07ea 0x19bc006873f12f6) (w 0x1cac18b87330662 0x40728329065a 0x114018805f05fa 0xc5c39983f5046a)) (q (w 0x1cac159800d0e7e 0x40728329065a 0x6a200bc04b00be 0x2f0409880530116) (w 0x71c2f4862d093a 0x17c0258737107a 0x3439f800101ca 0x5f200cc003002e)))))) (q (q (q (q (q (w 0x22c04b814f15fa 0x69c0d587370382 0x1ad402588670e56 0xc0d684290032) (w 0x4072805f0146 0x6600b800d0e7e 0x60c0c88099028d 0xa44978047006e)) (q (w 0x2cc052808d012e 0x127400c8025804a 0x43400b800101ca 0x1cfc02f806d02a2) (w 0x8ec00c86f1001a 0x1cfc21083ef16ce 0x4072805f001a 0x1bc40068593002e))) (q (q (w 0x5c00a819f0032 0x18b40cb80fe8003 0x1bc435a89cd0bd2 0x3439f84210032) (w 0x17944158ab700be 0x1bc40c386b5139a 0x3439f84210032 0x5c000886700be)) (q (w 0x3622281528003 0x1cf402580010e6d 0x5e06b801a8003 0x1f3c3e083fb0ed1) (w 0x2f0c07e82768033 0x22c05a4029899a 0xc3e04031810a 0xc601881aa806f)))) (q (q (q (w 0x10e19481890939 0x42022c1530e39 0x5c401881dd105a 0x1f0401b80150f7e) (w 0x1d8a023c2e9012e 0x12741af833b0672 0x1f0c0a6817b009e 0x212c00880ef00a6)) (q (w 0x161c2c688070bbe 0x7c0188037008e 0x11e3e080150f7e 0x1d8c0da8ab30d89) (w 0x6243e1896516be 0x19fc05a884d02f6 0x543df801f03ba 0x11c3d280950f82))) (q (q (w 0xc639b8031006e 0x1f04014c17b0051 0xde0cd8737003e 0x1c040d880110cfd) (w 0x11e3e087370062 0x1e9202fc03117a9 0x5bc47787630206 0x6c433f805f0d8a)) (q (w 0x7c0bd80310e02 0x17e00a87bf0e6e 0x11c02f87ff0f2d 0x6c433f87c102f6) (w 0x1cdc00f80310e02 0x1dc3254037806e 0xb1c15982350186 0x1e945e4804f0ec6))))) (q (q (q (q (w 0x1b1402583ed0812 0x6bc02e88ef029a 0x540bd87bf02e2 0x6c433f81870f82) (w 0x1cdc00f80310e02 0x13201bc047006e 0x1d8a02ec0f701a2 0x11fc38e807310d2)) (q (w 0xdc3e18659009e 0x6c433f801f008e 0x1c040d786c500aa 0x13e39b80310f82) (w 0x13c01083310319 0x19fc0d786c50f82 0xc438087370362 0x17e0c487fe809f))) (q (q (w 0x1c0436281af0e6d 0x12ac0a540638062 0xb1c0a9871d032a 0x17c00a879712ca) (w 0x2d4433f87c10126 0x1f0c02781e3030e 0x18c0188701006e 0x12ac022405f8182)) (q (w 0xacc02583f5123a 0x17c38081e30ec6 0xdc3e1801512ca 0xc43e0805503f6) (w 0x1f04434804f00c6 0x18c0188b510cfe 0x47c38e40458182 0x5842ec880702a6)))) (q (q (q (w 0x1f0c1b287630126 0x11402380ef006e 0x6c433f806300aa 0x13e01887010e6e) (w 0x1fc05382ff0125 0x540278ad70f2e 0xdc3e1804503ca 0x6c433f8063008e)) (q (w 0x1f0401887010e6e 0x19c01e40318182 0x133201bc0310226 0x3cc07380458326) (w 0x11e11980110faa 0x275a024c0490d0d 0x8cc093804f8006 0xca02fc001035e))) (q (q (w 0x158400384a700a2 0x88413782b7024a 0x6bc0438232800f 0xd9c00340338002) (w 0x88409681331482 0x2b94339801d0c16 0x19e417e8333063a 0x6241e3849d07fa)) (q (w 0xcc4eb81650ce2 0x6d4018810503be 0x1e000805f02d2 0x6d400380470091) (w 0x27c2003c001035e 0x7602c82330022 0x8ca003c0070d96 0x11e0008033835e))))))) (q (q (q (q (q (q (w 0xb1c13783010191 0xaac00740518442 0x10fc0af846701ea 0x1eac06b831f002e) (w 0x1454306814300a2 0x17bc2f685e90ac6 0x3e2128105052e 0x134160840d00e1)) (q (w 0x440c280f5179a 0x115200bc065066a 0xdcc0ac82bb0202 0x50406f8a5b052e) (w 0x18b42b185e902d6 0x182c05581190c66 0x4141b58ae504fe 0x10941fe81dd02d2))) (q (q (w 0x3c00b876880a3 0x63c02887d501e6 0x394018845b07fa 0x4400981dd02d2) (w 0x3e0008007008e 0x54c39184ab036d 0x4403287d50026 0x4403287d506d6)) (q (w 0x4c0ee800f0f9e 0x1c01880470022 0x19aa007c0e50002 0x1240d78051009e) (w 0x140078165000a 0x4003803101ca 0x6bc3f68232800f 0x275a007c0070002)))) (q (q (q (w 0x4003800f0086 0x2432007c01d000f 0x3c3654013804e 0x22c0d54007800e) (w 0x69c0a980c4801f 0x46c0088022802f 0x760a987228023 0x1f402582210122)) (q (w 0x46c011816501c2 0x39400880050092 0x4608d8022800b 0x1c00080050312) (w 0x10c01140058062 0x1600280070236 0x1e00181270d09 0x46431685e904f5))) (q (q (w 0xc4002842d06ba 0x9e000805f01ca 0x6140268bcd00d1 0x54c04e81430056) (w 0x158c30681330556 0x12c1b985ef0bd2 0x63c21288090ed6 0x2043ea80150016)) (q (w 0x17c0b48105004e 0xc407280050066 0x42402540438002 0x122027c0150093) (w 0x1b0417f82c71696 0xfc31685e9012a 0x16405e85d512fa 0x1b343338023002a))))) (q (q (q (q (w 0x39400280010086 0x54c04e82128087 0x12c1b985ef0b1e 0x9c3ea80150016) (w 0x4019800702d2 0x2e02180dd0062 0x25402e844f0d81 0x24401680da804f)) (q (w 0x1c8a016c0311216 0x16ec025802d004e 0xfc313862d0ada 0x8c00a80af0baa) (w 0x1adc002823312fa 0x199c02c86cd0c8e 0x394021800b0d6a 0x9e31680528017))) (q (q (w 0xb602387ed0015 0x12ac2f4802700e9 0x10b40258479025e 0x664168800702ca) (w 0x140188047005a 0x1a1a013c0010016 0x2d9a013c027005a 0x25f4018883907da)) (q (w 0x1b3400a85d50002 0x1b2c33383310042 0x1fea016c00b004e 0x68404880cd050a) (w 0xc4027804b0222 0x3bc35886470d6e 0x18b42f486330a92 0x18bc2fb83ed11be)))) (q (q (q (w 0x2bc4be83650982 0x43436680150baa 0x20e40a98723009e 0xd94260862d0bd2) (w 0x1b2c00a85d5005a 0x1b34333800b0062 0x1ac4000897d000a 0x9c3338013004e)) (q (w 0x6d4000400b8016 0x1ac2013c00b0027 0x1ad4016c1b100b2 0x1f3a005c00b004e) (w 0x11a013c17b02fe 0x64c09c4033800e 0x1404342404388b6 0x664019804302f6))) (q (q (w 0x392021c00b008e 0x3f406780570076 0x12dc01380450996 0x11c00280430326) (w 0x20341b940438016 0x77407781690096 0xcc01880010086 0x37c0174045800a)) (q (w 0x4a42a485630fea 0xb5c2db85c10b7a 0x2e2421f806d0e46 0x72c1f9801b0356) (w 0xd7c01881050096 0x1eac163800505fe 0x2407d402f802a 0x89c2b185150282)))))) (q (q (q (q (q (w 0x2a242f785ed044a 0xcfc02583f3025e 0x1324391841700ae 0xbfc163802f13da) (w 0xd7c01881050f56 0xec04a8015000a 0x3bc0b484b701ca 0x402181dd000a)) (q (w 0x2c0138173026e 0x1140b280470066 0x11c02281650fda 0xa5426640098026) (w 0x1ae2009c19b0996 0x16405e83031212 0x4e0bd8013015e 0xc4009814d01c9))) (q (q (w 0x1ad4002800b0cce 0x14ba009c0090d96 0x242435c803702b6 0x5ec009810d084a) (w 0x5402c80bd015e 0x2c00280310d96 0xb400486670d6a 0x1f2004c0090d6a)) (q (w 0x23c049400b9666 0x18439180230016 0x2a400382330236 0x24c005401381ca) (w 0x16ec009844f0046 0x394054803f0c5a 0x8cc01c84210236 0x845b34013800e)))) (q (q (q (w 0x8c19880390842 0x90c12040158236 0x16542aa822900b6 0x218414280350a46) (w 0xf6446f81110342 0x15242f485f7162e 0x18cc316862f0ada 0xd9407784c10c4e)) (q (w 0x61c210804b002a 0x5608d82d10072 0x2cec0a5806b02f1 0x9740dd84130096) (w 0x2b2431381670afa 0x65425589390a16 0x19c401c81870842 0x19cc00e82b30c86))) (q (q (w 0x4c0118ad7002a 0xc4004811b000a 0x87400080070466 0x15400840138062) (w 0xd940f084c0802b 0x2400980148043 0x9e434876a8027 0x166a016c8410275)) (q (w 0x4ec1a8835b0622 0x884159823502ea 0xc40258027030e 0x1543aa811b000a) (w 0x1c3ea80bd0126 0x39400480130d0e 0xef405d83b8805f 0x1104171834f0067))))) (q (q (q (q (w 0x272c424821b043e 0xc2411a830507de 0x246c01940358566 0xc1401a84190846) (w 0xb2019c2b30612 0xb601985db0b3e 0x24c174823d0049 0xcc43ff876b005a)) (q (w 0x24c017804b15ae 0x1c02a80bd030e 0x2400280310faa 0x1a1c3aa86610002) (w 0xc01140078026 0x240d8811b0466 0xa2003c001000e 0x1c00480110336))) (q (q (w 0xd5c08880b68027 0x68c0658363032a 0x15cc2a485db0e46 0x16dc2e085bb02a6) (w 0x224163864f0e86 0x24c1af807f0606 0x53424e80e505fa 0x61c0bd80ef02de)) (q (w 0x8c00180bd0072 0x2f40d880410236 0x4c08d80230006 0x1c00480050062) (w 0x48c00840038002 0x240038003096e 0xb1c06d80268007 0xbdc0a987230126)))) (q (q (q (w 0x4072810b0062 0x1400182330046 0x11b2003c0090236 0x1834254814302da) (w 0x110459d81510ac6 0x1dac3a185ef0bd2 0x4f41f78b9102ee 0x5c4212804b10d2)) (q (w 0x2b5c3394011821a 0x8c003801102ba 0x94411981b1021a 0x2408d80050062) (w 0x21c003c0010006 0x204054800a8023 0x8c008800f01ca 0x46c0028031000e))) (q (q (w 0x8a003c0010012 0x2408d800700aa 0x3dc036809a800f 0x72c026813f0056) (w 0x6143918143017e 0x10fc00685630036 0x23bc5c888110bde 0x1c011817b0096)) (q (w 0x1094119810d0072 0xf40b880050062 0x400180090236 0x3e0a680228017) (w 0x2408d81490015 0x1c11981b10082 0x1e00381170002 0x4fc0bb800d0e21))))))))) (q (q (q (w 0x8c02a816f0162 0x8cc03f810d0236 0x3c072400b8096 0x2e08d800b001b) (w 0x1fc025813f0039 0x2400380150466 0x82007c0030062 0x4f43b585e90c5a)) (q (w 0x8c0258ad71722 0x54212800f01ca 0x46c00280310016 0x8cc00380030012) (w 0x22005c2330216 0x21a4011400f802a 0x1da2008c0090236 0x4e22d80191366))) (q (q (w 0x14009817b01d5 0xc4212800b000e 0x44001800f02e2 0x36004811b001a) (w 0x46c011817b1555 0xfec4d9400f8012 0x211a008c2d100fa 0x44072802302f6)) (q (w 0x542128171001e 0x2408d8031001a 0x5c0038003000a 0x400580070006) (w 0xc00f80008007 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  intro h28 h58 h60 h64 h81 h91 h96 h105 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u95 := (R (R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92) u123 123)
  have u75 := (R (R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u11 := (R u75 Z493 75)
  have u79 := (R u95 (R u75 (R u71 Z748 71) 75) 95)
  have good : Claims4 f s2296182 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1550 u96 96),Z2666,Z3818⟩,⟨Z460,(R u37 Z1910 37),Z2911,(R Z3955 u115 115)⟩,⟨(R (R Z809 u79 79) u96 96),Z2225,Z3319,(R Z4028 u114 114)⟩,⟨Z1212,Z2370,Z3596,(R Z4123 u115 115)⟩⟩,⟨⟨Z184,Z1726,Z2764,Z3861⟩,⟨(R u28 Z565 28),(R u37 (R u7 Z1974 7) 37),(R (R Z3103 u92 92) u123 123),Z3973⟩,⟨Z973,Z2257,Z3372,Z4061⟩,⟨(R u28 Z1302 28),Z2408,Z3656,Z4139⟩⟩,⟨⟨(R u7 Z315 7),Z1819,Z2807,Z3886⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z2055,(R (R Z3184 u58 58) u64 64),Z3991⟩,⟨Z1098,(R u37 Z2281 37),Z3449,(R Z4078 u96 96)⟩,⟨Z1500,(R Z2459 u64 64),Z3715,(R (R Z4155 u60 60) u114 114)⟩⟩,⟨⟨(R u71 Z366 71),Z1867,Z2875,Z3935⟩,⟨Z761,(R (R Z2164 u105 105) u122 122),(R (R Z3258 u123 123) u125 125),Z4010⟩,⟨Z1182,Z2343,Z3530,Z4107⟩,⟨Z1516,(R (R Z2566 u49 49) u58 58),Z3763,Z1516⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u95 (R u91 Z1597 91) 95),Z2693,Z3826⟩,⟨Z482,(R u37 Z1914 37),(R u57 Z2924 57),Z3959⟩,⟨Z880,Z2232,Z3325,Z4032⟩,⟨Z1224,Z2374,Z3616,(R Z4127 u60 60)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1734,Z2768,Z3874⟩,⟨(R u75 Z579 75),(R u101 (R u71 Z2000 71) 101),(R u57 Z3111 57),(R Z3977 u60 60)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u92 92),Z2261,Z3384,(R Z4065 u96 96)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2420,Z3665,Z4143⟩⟩,⟨⟨(R u71 Z322 71),Z1830,Z2815,Z3903⟩,⟨Z670,(R u57 Z2070 57),(R (R Z3205 u122 122) u125 125),Z3995⟩,⟨(R (R Z1125 u82 82) u85 85),(R u101 Z2311 101),Z3458,Z4087⟩,⟨Z1504,Z2464,Z3721,(R (R Z4159 u60 60) u115 115)⟩⟩,⟨⟨Z386,(R u37 Z1873 37),(R Z2883 u64 64),Z3941⟩,⟨Z771,Z2170,Z3295,(R Z4014 u60 60)⟩,⟨Z1193,Z2347,Z3550,(R Z4111 u60 60)⟩,⟨Z1531,(R Z2616 u49 49),Z3778,Z1531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u28 Z1623 28),(R u37 Z2710 37),Z3830⟩,⟨(R (R Z490 u66 66) u73 73),(R u101 Z1937 101),(R u57 Z3010 57),Z3964⟩,⟨Z884,Z2241,Z3333,Z4053⟩,⟨(R Z1232 u96 96),Z2383,Z3620,Z4131⟩⟩,⟨⟨Z267,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2793,Z3878⟩,⟨Z600,Z2025,(R u57 Z3118 57),Z3981⟩,⟨(R (R Z1022 u82 82) u92 92),Z2265,Z3390,(R Z4070 u96 96)⟩,⟨(R u28 Z1406 28),Z2435,Z3689,(R Z4147 u114 114)⟩⟩,⟨⟨(R u7 Z337 7),Z1842,Z2829,Z3918⟩,⟨Z685,Z2117,(R (R Z3209 u122 122) u125 125),Z3999⟩,⟨(R u7 Z1132 7),Z2330,Z3495,Z4095⟩,⟨Z1508,Z2485,Z3750,Z4163⟩⟩,⟨⟨Z447,(R u101 Z1889 101),Z2888,Z3946⟩,⟨Z777,Z2191,Z3302,(R Z4019 u96 96)⟩,⟨Z1197,Z2358,Z3569,Z4115⟩,⟨Z1535,Z2650,Z3784,Z1535⟩⟩⟩,⟨⟨⟨Z159,(R u37 (R u1 Z1677 1) 37),Z2754,Z3835⟩,⟨Z546,Z1958,(R (R Z3099 u122 122) u123 123),Z3969⟩,⟨(R (R Z938 u17 17) u27 27),Z2253,Z3341,Z4057⟩,⟨Z1288,Z2389,Z3651,(R Z4135 u115 115)⟩⟩,⟨⟨Z293,Z1791,(R (R Z2800 u114 114) u117 117),Z3882⟩,⟨(R Z621 u5 5),Z2031,(R (R Z3179 u58 58) u64 64),Z3987⟩,⟨Z1076,Z2269,Z3439,(R (R Z4074 u96 96) u115 115)⟩,⟨Z1447,Z2446,Z3708,Z4151⟩⟩,⟨⟨(R u7 Z344 7),Z1847,(R (R Z2855 u115 115) u117 117),(R Z3927 u114 114)⟩,⟨(R u7 Z720 7),(R Z2141 u58 58),(R (R Z3234 u31 31) u64 64),Z4006⟩,⟨(R u7 Z1145 7),Z2339,Z3505,Z4103⟩,⟨Z1512,(R (R Z2562 u49 49) u58 58),Z3759,Z4167⟩⟩,⟨⟨Z455,(R u37 Z1906 37),Z2906,Z3951⟩,⟨Z797,(R u75 Z2203 75),(R Z3314 u96 96),Z4024⟩,⟨Z1202,Z2366,Z3586,Z4119⟩,⟨Z1545,Z2657,Z3791,Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u95 (R u91 Z1590 91) 95),Z2690,Z3820⟩,⟨Z462,(R u37 Z1911 37),(R u57 Z2919 57),Z3956⟩,⟨Z875,Z2227,Z3321,(R Z4029 u115 115)⟩,⟨Z1215,Z2371,Z3613,Z4124⟩⟩,⟨⟨Z185,Z1728,Z2765,Z3866⟩,⟨(R Z568 u11 11),(R u101 (R u71 Z1988 71) 101),(R (R Z3104 u92 92) u122 122),(R Z3974 u114 114)⟩,⟨(R u28 Z975 28),Z2258,Z3375,(R Z4062 u60 60)⟩,⟨(R Z1313 u58 58),Z2409,Z3658,Z4140⟩⟩,⟨⟨(R u7 Z316 7),Z1820,Z2808,Z3895⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z2056,Z3198,Z3992⟩,⟨Z1102,(R u37 Z2285 37),Z3451,Z4079⟩,⟨Z1501,(R Z2460 u64 64),Z3716,(R Z4156 u114 114)⟩⟩,⟨⟨(R u71 Z368 71),Z1868,(R Z2880 u64 64),Z3937⟩,⟨Z765,(R Z2165 u105 105),Z3291,(R Z4011 u114 114)⟩,⟨Z1184,Z2344,Z3534,(R Z4108 u114 114)⟩,⟨Z1518,(R Z2567 u58 58),Z3764,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u95 (R Z1603 u79 79) 95) u96 96),(R (R Z2694 u114 114) u115 115),Z3827⟩,⟨Z485,(R u101 Z1932 101),(R u57 Z2925 57),Z3960⟩,⟨Z881,Z2234,Z3327,Z4033⟩,⟨Z1227,Z2375,Z3617,Z4128⟩⟩,⟨⟨Z247,Z1749,Z2770,Z3875⟩,⟨(R u75 Z581 75),Z2011,(R u57 Z3112 57),Z3978⟩,⟨(R (R Z1019 u82 82) u83 83),Z2262,Z3385,(R Z4067 u96 96)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R Z2430 u79 79),Z3666,(R Z4144 u60 60)⟩⟩,⟨⟨(R u71 Z332 71),Z1831,Z2817,Z3907⟩,⟨Z675,(R u57 Z2074 57),(R (R Z3206 u122 122) u125 125),(R Z3996 u60 60)⟩,⟨(R Z1126 u85 85),(R u101 Z2317 101),Z3467,Z4089⟩,⟨Z1505,Z2482,Z3722,(R Z4160 u115 115)⟩⟩,⟨⟨(R u1 Z405 1),(R u37 Z1879 37),(R Z2884 u64 64),Z3942⟩,⟨Z772,Z2172,Z3296,Z4015⟩,⟨Z1194,Z2348,Z3563,Z4112⟩,⟨Z1532,(R Z2618 u49 49),Z3780,Z1532⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1630 u31 31) u64 64),(R u37 Z2716 37),Z3831⟩,⟨(R (R Z491 u66 66) u73 73),(R u101 Z1938 101),(R u57 Z3011 57),(R Z3965 u96 96)⟩,⟨(R Z885 u17 17),Z2250,Z3335,Z4054⟩,⟨(R Z1234 u96 96),Z2385,Z3632,Z4132⟩⟩,⟨⟨(R Z269 u5 5),Z1765,Z2794,Z3879⟩,⟨Z602,Z2028,(R u57 Z3123 57),Z3983⟩,⟨Z1025,Z2266,Z3415,(R Z4071 u96 96)⟩,⟨(R u28 Z1408 28),Z2437,Z3690,(R Z4148 u115 115)⟩⟩,⟨⟨(R u7 Z338 7),Z1843,Z2830,Z3921⟩,⟨Z697,Z2126,Z3211,Z4001⟩,⟨(R u7 Z1135 7),Z2332,Z3500,(R Z4097 u60 60)⟩,⟨Z1509,Z2486,Z3752,Z4164⟩⟩,⟨⟨Z450,(R u101 Z1891 101),Z2891,Z3948⟩,⟨Z778,(R Z2193 u11 11),Z3304,Z4020⟩,⟨Z1198,Z2359,Z3570,Z4116⟩,⟨Z1536,Z2651,Z3786,Z1536⟩⟩⟩,⟨⟨⟨Z161,Z1712,Z2755,Z3837⟩,⟨(R u28 Z558 28),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3970⟩,⟨Z970,Z2254,Z3351,Z4058⟩,⟨(R u28 Z1290 28),Z2392,Z3652,Z4136⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z2802 u114 114) u117 117),Z3883⟩,⟨(R Z625 u5 5),Z2033,(R (R Z3180 u58 58) u64 64),Z3988⟩,⟨Z1086,Z2270,Z3443,(R Z4075 u96 96)⟩,⟨(R Z1469 u31 31),Z2453,Z3710,Z4152⟩⟩,⟨⟨(R u71 Z361 71),Z1858,Z2859,(R Z3929 u115 115)⟩,⟨(R (R Z728 u11 11) u31 31),(R Z2142 u58 58),(R (R Z3235 u31 31) u64 64),Z4007⟩,⟨(R u7 Z1148 7),Z2340,Z3506,Z4104⟩,⟨Z1513,(R (R Z2563 u49 49) u58 58),Z3760,Z1513⟩⟩,⟨⟨Z456,(R u37 Z1907 37),Z2908,Z3952⟩,⟨Z799,(R (R Z2217 u105 105) u123 123),(R Z3315 u96 96),Z4025⟩,⟨Z1203,Z2367,Z3587,(R Z4120 u114 114)⟩,⟨Z1546,Z2659,Z3792,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u95 (R u91 Z1592 91) 95),Z2691,Z3823⟩,⟨Z478,(R u37 Z1912 37),(R u57 Z2921 57),(R Z3957 u60 60)⟩,⟨Z877,Z2228,Z3322,Z4030⟩,⟨Z1220,Z2372,Z3614,Z4125⟩⟩,⟨⟨Z186,Z1729,Z2766,Z3868⟩,⟨(R u75 Z574 75),(R u101 (R u71 Z1997 71) 101),(R u57 Z3106 57),(R Z3975 u115 115)⟩,⟨(R u28 Z981 28),Z2259,Z3380,Z4063⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z2411,Z3661,(R Z4141 u114 114)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1821,Z2811,Z3897⟩,⟨Z652,Z2057,Z3200,(R Z3993 u114 114)⟩,⟨Z1117,(R u37 Z2291 37),Z3452,Z4082⟩,⟨Z1502,(R Z2461 u64 64),Z3718,(R Z4157 u114 114)⟩⟩,⟨⟨(R u71 Z369 71),Z1869,(R Z2881 u64 64),Z3939⟩,⟨Z768,(R (R Z2166 u105 105) u122 122),Z3292,(R Z4012 u115 115)⟩,⟨Z1186,Z2345,Z3545,(R Z4109 u115 115)⟩,⟨Z1519,Z2611,Z3775,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u28 Z1617 28),(R (R Z2695 u114 114) u115 115),Z3828⟩,⟨(R (R Z487 u66 66) u73 73),(R u101 Z1934 101),(R u57 Z2928 57),Z3961⟩,⟨Z882,Z2236,Z3328,(R Z4050 u96 96)⟩,⟨(R Z1229 u96 96),Z2379,Z3618,Z4129⟩⟩,⟨⟨Z261,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2771,Z3876⟩,⟨Z587,Z2022,(R u57 Z3116 57),Z3979⟩,⟨(R (R (R Z1020 u82 82) u83 83) u92 92),Z2263,Z3386,(R Z4068 u96 96)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R Z2432 u79 79),Z3668,Z4145⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1839,Z2821,(R Z3909 u96 96)⟩,⟨Z678,(R u57 Z2076 57),(R (R Z3207 u122 122) u125 125),Z3997⟩,⟨(R (R Z1127 u82 82) u85 85),(R (R Z2325 u105 105) u125 125),Z3470,(R Z4091 u114 114)⟩,⟨Z1506,Z2483,Z3724,(R Z4161 u115 115)⟩⟩,⟨⟨Z440,(R u37 Z1880 37),(R Z2885 u64 64),Z3944⟩,⟨Z773,Z2175,Z3298,Z4016⟩,⟨Z1195,Z2351,Z3566,Z4113⟩,⟨Z1533,Z2647,Z3782,Z1533⟩⟩⟩,⟨⟨⟨Z141,(R u37 (R u1 Z1666 1) 37),(R Z2722 u49 49),Z3832⟩,⟨(R u91 (R u75 Z529 75) 91),(R u101 Z1939 101),(R u57 Z3013 57),Z3966⟩,⟨(R Z887 u17 17),Z2251,Z3337,Z4055⟩,⟨(R u57 Z1242 57),Z2386,Z3635,Z4133⟩⟩,⟨⟨(R Z270 u5 5),Z1773,Z2795,Z3880⟩,⟨Z605,Z2029,(R u57 Z3124 57),(R Z3984 u96 96)⟩,⟨Z1032,Z2267,Z3433,(R Z4072 u96 96)⟩,⟨(R u28 Z1411 28),Z2439,Z3696,Z4149⟩⟩,⟨⟨(R u7 Z341 7),Z1844,Z2832,Z3923⟩,⟨Z700,(R Z2138 u58 58),(R Z3232 u64 64),(R Z4002 u96 96)⟩,⟨(R u7 Z1139 7),Z2333,Z3501,Z4099⟩,⟨Z1510,Z2487,Z3756,(R Z4165 u60 60)⟩⟩,⟨⟨Z452,(R u101 Z1895 101),Z2892,Z3949⟩,⟨Z780,(R Z2194 u11 11),Z3307,Z4022⟩,⟨Z1199,Z2361,Z3582,Z4117⟩,⟨Z1543,Z2653,Z3787,Z1543⟩⟩⟩,⟨⟨⟨Z162,Z1723,Z2758,Z3841⟩,⟨(R u28 Z560 28),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3971⟩,⟨Z971,Z2255,Z3353,(R Z4059 u114 114)⟩,⟨Z1296,Z2394,Z3653,(R Z4137 u60 60)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z2804 u114 114) u117 117),Z3884⟩,⟨Z635,Z2034,(R (R Z3181 u58 58) u64 64),Z3989⟩,⟨Z1088,Z2271,Z3445,(R (R Z4076 u60 60) u96 96)⟩,⟨(R Z1470 u31 31),(R Z2456 u64 64),Z3712,(R (R Z4153 u114 114) u115 115)⟩⟩,⟨⟨(R u71 Z363 71),Z1860,Z2862,Z3931⟩,⟨Z758,(R Z2143 u58 58),(R (R Z3236 u31 31) u64 64),Z4008⟩,⟨(R u95 (R u71 Z1163 71) 95),Z2341,Z3519,Z4105⟩,⟨Z1514,(R Z2564 u49 49),Z3761,Z1514⟩⟩,⟨⟨Z458,(R u37 Z1908 37),Z2909,Z3953⟩,⟨Z802,Z2223,Z3317,Z4026⟩,⟨Z1205,Z2368,Z3589,(R Z4121 u114 114)⟩,⟨(R Z1547 u96 96),Z2660,Z3801,(R Z1547 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u95 Z1594 95),Z2692,Z3824⟩,⟨Z479,(R u37 Z1913 37),(R u57 Z2922 57),Z3958⟩,⟨Z879,Z2230,Z3324,(R Z4031 u60 60)⟩,⟨Z1221,Z2373,Z3615,(R Z4126 u60 60)⟩⟩,⟨⟨Z187,Z1732,Z2767,Z3873⟩,⟨(R u75 Z576 75),(R u101 (R u71 Z1999 71) 101),(R u57 Z3110 57),Z3976⟩,⟨(R (R (R Z1017 u82 82) u83 83) u92 92),Z2260,Z3382,Z4064⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),Z2414,Z3663,(R Z4142 u115 115)⟩⟩,⟨⟨(R u71 Z321 71),Z1825,Z2813,Z3899⟩,⟨Z659,(R u57 Z2067 57),Z3204,(R Z3994 u115 115)⟩,⟨(R (R Z1123 u82 82) u85 85),(R u101 Z2304 101),Z3454,Z4085⟩,⟨Z1503,Z2462,Z3719,(R Z4158 u115 115)⟩⟩,⟨⟨(R u71 Z370 71),Z1870,Z2882,Z3940⟩,⟨Z770,(R (R Z2167 u105 105) u122 122),Z3293,Z4013⟩,⟨Z1191,Z2346,Z3546,Z4110⟩,⟨Z1520,(R Z2615 u49 49),Z3776,Z1520⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u28 Z1618 28),(R (R Z2696 u114 114) u115 115),Z3829⟩,⟨(R (R Z488 u66 66) u73 73),(R u101 Z1936 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3962⟩,⟨Z883,Z2238,Z3331,Z4051⟩,⟨(R Z1230 u96 96),Z2382,Z3619,Z4130⟩⟩,⟨⟨Z264,(R (R (R Z1762 u66 66) u97 97) u114 114),Z2772,Z3877⟩,⟨(R Z598 u92 92),Z2023,(R u57 Z3117 57),Z3980⟩,⟨(R (R Z1021 u83 83) u92 92),Z2264,Z3388,(R Z4069 u96 96)⟩,⟨(R u28 Z1405 28),(R Z2433 u79 79),Z3670,Z4146⟩⟩,⟨⟨Z334,Z1841,Z2824,Z3915⟩,⟨Z683,(R u57 Z2080 57),(R Z3208 u125 125),Z3998⟩,⟨Z1129,Z2329,Z3488,(R Z4093 u115 115)⟩,⟨Z1507,Z2484,Z3746,(R Z4162 u60 60)⟩⟩,⟨⟨Z444,(R u37 (R Z1888 u5 5) 37),Z2886,(R Z3945 u96 96)⟩,⟨Z774,Z2187,Z3301,Z4018⟩,⟨Z1196,Z2356,Z3568,Z4114⟩,⟨Z1534,Z2648,Z3783,Z1534⟩⟩⟩,⟨⟨⟨Z156,(R u37 (R u1 Z1672 1) 37),Z2753,Z3833⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79),(R u101 Z1941 101),Z3095,Z3968⟩,⟨Z924,Z2252,Z3339,Z4056⟩,⟨(R u57 Z1254 57),Z2388,Z3644,(R Z4134 u114 114)⟩⟩,⟨⟨Z287,Z1787,Z2799,Z3881⟩,⟨Z609,Z2030,Z3158,Z3985⟩,⟨(R (R Z1046 u5 5) u17 17),Z2268,Z3434,(R (R Z4073 u96 96) u114 114)⟩,⟨(R (R u28 (R Z1418 u27 27) 28) u60 60),Z2440,Z3707,(R Z4150 u60 60)⟩⟩,⟨⟨(R u7 Z343 7),Z1845,Z2841,Z3925⟩,⟨Z704,(R Z2140 u58 58),(R (R Z3233 u31 31) u64 64),Z4005⟩,⟨(R u7 Z1141 7),Z2335,Z3503,Z4101⟩,⟨Z1511,Z2560,Z3758,(R Z4166 u60 60)⟩⟩,⟨⟨Z453,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2896,Z3950⟩,⟨Z795,(R Z2195 u11 11),(R Z3313 u96 96),Z4023⟩,⟨Z1200,Z2365,Z3585,Z4118⟩,⟨Z1544,Z2654,Z3789,Z1544⟩⟩⟩,⟨⟨⟨Z164,Z1724,Z2760,Z3854⟩,⟨(R u28 Z563 28),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3972⟩,⟨(R u28 Z972 28),Z2256,Z3359,(R Z4060 u115 115)⟩,⟨(R u28 Z1299 28),Z2401,Z3654,Z4138⟩⟩,⟨⟨(R u7 Z312 7),Z1818,Z2806,Z3885⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z2054,(R Z3183 u58 58),Z3990⟩,⟨Z1095,Z2276,Z3446,(R Z4077 u96 96)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),(R Z2458 u64 64),Z3713,(R Z4154 u114 114)⟩⟩,⟨⟨(R u71 Z365 71),Z1866,Z2869,(R Z3933 u60 60)⟩,⟨Z759,Z2156,(R u95 Z3247 95),Z4009⟩,⟨(R u95 (R u71 Z1175 71) 95),Z2342,Z3524,Z4106⟩,⟨Z1515,(R (R Z2565 u49 49) u58 58),Z3762,Z1515⟩⟩,⟨⟨Z459,(R u37 Z1909 37),Z2910,(R Z3954 u114 114)⟩,⟨(R (R Z807 u79 79) u96 96),Z2224,Z3318,Z4027⟩,⟨Z1209,Z2369,Z3591,(R Z4122 u115 115)⟩,⟨(R Z1548 u96 96),Z2663,Z3806,(R Z1548 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
