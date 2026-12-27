import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478316 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1900760) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 3473789) (lf 123705863954589) (lf 123705863954589)) (lf 11511025036863824265240) (lf 53332287332377)) (node (node (lf 11678236816) (lf 17249050817) (lf 11678236816) (lf 11678236816)) (node (lf 125906229436549) (lf 102266661453876) (lf 125906229436549) (lf 125906229436549)) (lf 1564735) (lf 139103322218653)) (node (node (lf 117110136316053) (lf 3309863) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816082649251) (lf 139654889193596) (lf 102816082649251) (lf 102816082649251)) (lf 46734412128261) (lf 15772475619)) (node (node (lf 120407060603027) (lf 3342673) (lf 120407060603027) (lf 120407060603027)) (lf 864788446912544912) (lf 184724396580880) (lf 9224444023324234498218))) (node (node (node (lf 78582687194285503361908741) (lf 16980598971) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 8265006124671624741008) (lf 116558433779736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9224227824150619963546) (lf 1843417)) (node (node (lf 14026940553) (lf 3522821) (lf 14026940553) (lf 14026940553)) (node (lf 127005875314855) (lf 126456051843126) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672799) (lf 69825498701855)) (node (node (lf 10256777031044749778962) (lf 3309873) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 130303739125925) (lf 15503909063) (lf 1044961022799544484)) (node (node (lf 103914386186389) (lf 3211615) (lf 103914386186389) (lf 103914386186389)) (lf 12550856883) (lf 14698569875) (lf 130307497500845))) (node (node (node (lf 84122371432581) (lf 141304224653501) (lf 84122371432581) (lf 84122371432581)) (node (lf 8338730055520019054755) (lf 123155772080156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311925) (lf 14967070875)) (node (node (lf 14161207443) (lf 3326223) (lf 14161207443) (lf 14161207443)) (node (lf 57728185999399) (lf 125357211287616) (lf 57728185999399) (lf 57728185999399)) (lf 140200551866527) (lf 1144037465621446814)) (node (node (lf 13745439023113) (lf 3391803) (lf 13745439023113) (lf 13745439023113)) (lf 7449468971) (lf 1044953874766004360) (lf 1044962122311188646)) (node (node (lf 4228112411) (lf 3539301) (lf 4228112411) (lf 4228112411)) (lf 103366241173668) (lf 121510330785989) (lf 139654017663206))) (node (node (node (lf 9887797121270329483268) (lf 115457101795695841518534718) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 55528894275589) (lf 1376296) (lf 55528894275589) (lf 55528894275589)) (lf 103916399599773) (lf 51132995575837)) (node (node (lf 29139004465157) (lf 3277083) (lf 29139004465157) (lf 29139004465157)) (node (lf 1044931881915957412) (lf 138552827412566) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 11806208975238779568176) (lf 141302345375905)) (node (node (lf 119307817394325) (lf 3195205) (lf 119307817394325) (lf 119307817394325)) (lf 35737416622121) (lf 7315628109) (lf 1925227)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (lf 93696104730988573316399126) (lf 103367511432038939215151126) (lf 2056403)))) (node (node (node (node (lf 1335443) (lf 8523849851) (lf 1335443) (lf 1335443)) (node (lf 106113677893785) (lf 3383707) (lf 106113677893785) (lf 106113677893785)) (lf 94905178124558541550665770) (lf 119311441764505)) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (lf 69823350956091) (lf 139103053652125)) (node (node (lf 117110136283269) (lf 3457321) (lf 117110136283269) (lf 117110136283269)) (lf 26941055131661) (lf 14295867589) (lf 1876069)) (node (node (lf 981871590655615122) (lf 3424597) (lf 981871590655615122) (lf 981871590655615122)) (lf 3959857203) (lf 15101206673) (lf 68726792478765))) (node (node (node (lf 10000375941) (lf 16846250171) (lf 10000375941) (lf 10000375941)) (node (lf 2886000675) (lf 126454038577176) (lf 2886000675) (lf 2886000675)) (lf 35738222026805) (lf 6376104027)) (node (node (lf 7674638256168252833928) (lf 3211529) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 127005875364007) (lf 105565599039546) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405487) (lf 12913288357932669026334)) (node (node (lf 118207768879251) (lf 3424565) (lf 118207768879251) (lf 118207768879251)) (lf 130303739076749) (lf 13356277897) (lf 108203214782563847118798886)) (node (node (lf 121508719730837) (lf 3375457) (lf 121508719730837) (lf 121508719730837)) (lf 12550824083) (lf 48933972369477) (lf 1067481769849749676))) (node (node (node (lf 92919001391241) (lf 1153060609606779068) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528088969251) (lf 138548935098396) (lf 55528088969251) (lf 55528088969251)) (lf 33538661785629) (lf 1810525)) (node (node (lf 1220629) (lf 3211543) (lf 1220629) (lf 1220629)) (node (lf 57727112224777) (lf 139650862661696) (lf 57727112224777) (lf 57727112224777)) (lf 9371810785588751483038) (lf 53332690018337)) (node (node (lf 31337759301641) (lf 3162431) (lf 31337759301641) (lf 31337759301641)) (lf 11879702695) (lf 1794253) (lf 57731273498665)) (node (node (lf 6375858207) (lf 3506535) (lf 6375858207) (lf 6375858207)) (lf 103366241058964) (lf 119311307415701) (lf 1007735))) (node (node (node (lf 95118293082253) (lf 1153061709118554334) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517413499043) (lf 100067101294636) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138589) (lf 105181121531399715726917660)) (node (node (lf 83417800140907063963435012) (lf 3440925) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1400875) (lf 1835104) (lf 1400875) (lf 1400875)) (lf 11806208974138999439392) (lf 9445746397715736690848)) (node (node (lf 972861642219094152) (lf 3227975) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737416572945) (lf 14832771277) (lf 7449960547)) (node (node (lf 53330676293663) (lf 3359091) (lf 53330676293663) (lf 53330676293663)) (lf 104465886920854) (lf 122610110881991) (lf 1728691)))) (node (node (node (node (lf 1409359877) (lf 8523833451) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454621) (lf 3539327) (lf 123708011454621) (lf 123708011454621)) (lf 94905178124557991190806554) (lf 14564384921)) (node (node (lf 3288604689) (lf 3285391) (lf 3288604689) (lf 3288604689)) (node (lf 56628540153895) (lf 138550545711156) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956079) (lf 9298167940976811278492)) (node (node (lf 7822230220957683957892) (lf 3309867) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 90671650296583557193433100) (lf 15369543813) (lf 13134568226422340206660)) (node (node (lf 51129505521677) (lf 3408215) (lf 51129505521677) (lf 51129505521677)) (lf 3691405347) (lf 6107603027) (lf 68726792233005))) (node (node (node (lf 13221666949) (lf 68726792364093) (lf 13221666949) (lf 13221666949)) (node (lf 11208532131) (lf 92369446043676) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 8255135771)) (node (node (lf 1812127763) (lf 3195149) (lf 1812127763) (lf 1812127763)) (node (lf 1035927981531652258) (lf 125356808634426) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115691372703) (lf 140202833862875)) (node (node (lf 100615985488019) (lf 3359031) (lf 100615985488019) (lf 100615985488019)) (lf 8707709976289488486540) (lf 14564237449) (lf 128108608643239)) (node (node (lf 8117414157133615939724) (lf 3514795) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 93089501971846011145191444) (lf 51133264076821) (lf 69826438324327))) (node (node (node (lf 756688309946753156) (lf 69827243663455) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 24741763391493) (lf 100066832859176) (lf 24741763391493) (lf 24741763391493)) (lf 95509714816837451367415836) (lf 51133398294557)) (node (node (lf 46731190509587) (lf 3375385) (lf 46731190509587) (lf 46731190509587)) (node (lf 89464347790445215167578120) (lf 126458065109076) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356260921) (lf 12986944728738600452128)) (node (node (lf 84628054144109948558278664) (lf 3375425) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12819226795) (lf 1679437) (lf 15638257893)) (node (node (lf 12819112095) (lf 3342697) (lf 12819112095) (lf 12819112095)) (lf 30239992635415) (lf 972894631594852500) (lf 1007715))) (node (node (node (lf 112711552966797) (lf 1148555359906676926) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119098552453) (lf 117659287601196) (lf 95119098552453) (lf 95119098552453)) (lf 139101174472861) (lf 139103053766869)) (node (node (lf 99516339626131) (lf 3178785) (lf 99516339626131) (lf 99516339626131)) (node (lf 58827831877675) (lf 1867876) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728417) (lf 7181475939)) (node (node (lf 32437673631771) (lf 3195211) (lf 32437673631771) (lf 32437673631771)) (lf 97318524526761) (lf 15906611405) (lf 16040960235)) (node (node (lf 53330676293661) (lf 3252619) (lf 53330676293661) (lf 53330676293661)) (lf 31339772813337) (lf 999917878962176150) (lf 8523800631)))) (node (node (node (node (lf 4630618117) (lf 8255135803) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454609) (lf 98966247473176) (lf 123708011454609) (lf 123708011454609)) (lf 138001528610987) (lf 123709622493337)) (node (node (lf 10805715085) (lf 3449251) (lf 10805715085) (lf 10805715085)) (node (lf 96218610196643) (lf 116560447045686) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705591) (lf 53332690034775)) (node (node (lf 30238650343447) (lf 3457325) (lf 30238650343447) (lf 30238650343447)) (lf 90673421238059478307602444) (lf 1026937276964839556) (lf 13134568226422339960868)) (node (node (lf 88521223397525) (lf 3211609) (lf 88521223397525) (lf 88521223397525)) (lf 12282405043) (lf 14698586323) (lf 130307900350637))) (node (node (node (lf 22541666164741) (lf 14020088513050138345532) (lf 22541666164741) (lf 22541666164741)) (node (lf 11476983971) (lf 102265050841116) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 16846135515)) (node (node (lf 10403094675) (lf 3211535) (lf 10403094675) (lf 10403094675)) (node (lf 22542605918217) (lf 139650460008506) (lf 22542605918217) (lf 22542605918217)) (lf 105015911309487) (lf 140202699612319)) (node (node (lf 963857191877664914) (lf 3506487) (lf 963857191877664914) (lf 963857191877664914)) (lf 3288719399) (lf 972891882010476680) (lf 131407143526567)) (node (node (lf 2214846491) (lf 3391845) (lf 2214846491) (lf 2214846491)) (lf 11363464594523139899412) (lf 12544200349672429731860) (lf 1648386740300103726))) (node (node (node (lf 24740957888517) (lf 14093884496544902529086) (lf 24740957888517) (lf 24740957888517)) (node (lf 55528088969221) (lf 117659019165736) (lf 55528088969221) (lf 55528088969221)) (lf 139101174472891) (lf 53332555767837)) (node (node (lf 46731190542357) (lf 3490073) (lf 46731190542357) (lf 46731190542357)) (node (lf 92919941079177) (lf 123159664394326) (lf 92919941079177) (lf 92919941079177)) (lf 35738356162593) (lf 141302345490653)) (node (node (lf 84628054252200188107194376) (lf 3506497) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16040583343) (lf 5436448781) (lf 1908965)) (node (node (lf 14966579355) (lf 3309933) (lf 14966579355) (lf 14966579355)) (lf 93696104730989123407855654) (lf 52232775721031) (lf 811059))) (node (node (node (lf 148437157003280) (lf 17249067233) (lf 148437157003280) (lf 148437157003280)) (node (lf 125905424130181) (lf 1409068) (lf 125905424130181) (lf 125905424130181)) (lf 139100905906333) (lf 139103322218709)) (node (node (lf 99516339658901) (lf 3506467) (lf 99516339658901) (lf 99516339658901)) (node (lf 10994736881380318601250) (lf 138553901154406) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1153027620231053472) (lf 13060772241828668530722)) (node (node (lf 10404368998033204142098) (lf 3342667) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 97318390276241) (lf 1712209) (lf 16040943843)) (node (node (lf 53330676293649) (lf 3375485) (lf 53330676293649) (lf 53330676293649)) (lf 35737953542185) (lf 1777753) (lf 17248887001))))) (node (node (node (node (node (lf 141839281831940) (lf 17181769944) (lf 141839281831940) (lf 141839281831940)) (node (lf 106113677910169) (lf 3506557) (lf 106113677910169) (lf 106113677910169)) (lf 1531963) (lf 1549291054346977364)) (node (node (lf 1187857) (lf 17248821441) (lf 1187857) (lf 1187857)) (node (lf 8412490009117514285188) (lf 105565196386356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244535) (lf 139103053717709)) (node (node (lf 99516339626117) (lf 3375401) (lf 99516339626117) (lf 99516339626117)) (lf 129205167022243) (lf 55531042021381) (lf 15504007331)) (node (node (lf 120409073885339) (lf 3277139) (lf 120409073885339) (lf 120409073885339)) (lf 864788446912512144) (lf 15101206733) (lf 1941613))) (node (node (node (lf 10000343173) (lf 17114816747) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671490523280) (lf 117657945423896) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9224218816401005428890) (lf 15101272217)) (node (node (lf 11879587985) (lf 3547567) (lf 11879587985) (lf 11879587985)) (node (lf 100617059360931) (lf 1490998) (lf 100617059360931) (lf 100617059360931)) (lf 96111964126363120197550110) (lf 69825364451415)) (node (node (lf 10256777044239291965458) (lf 3326257) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 130303739125901) (lf 15436792007) (lf 1062975421309026468)) (node (node (lf 121506572230805) (lf 3277151) (lf 121506572230805) (lf 121506572230805)) (lf 12282388643) (lf 981902380739747986) (lf 139104127393965))) (node (node (node (lf 92918464454789) (lf 141304224522429) (lf 92918464454789) (lf 92918464454789)) (node (lf 1351717) (lf 125354795368476) (lf 1351717) (lf 1351717)) (lf 35738221912093) (lf 14698569883)) (node (node (lf 12013756563) (lf 3457297) (lf 12013756563) (lf 12013756563)) (node (lf 57727112241161) (lf 126456722931776) (lf 57727112241161) (lf 57727112241161)) (lf 140200551833775) (lf 1144036915530088606)) (node (node (lf 31337759301653) (lf 3440955) (lf 31337759301653) (lf 31337759301653)) (lf 4228243495) (lf 745549) (lf 1071984270166769830)) (node (node (lf 6375596059) (lf 3359079) (lf 6375596059) (lf 6375596059)) (lf 103366241173652) (lf 121510330785941) (lf 131407344877742))) (node (node (node (lf 9887797121271134814221) (lf 141304358887647) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 95119098552483) (lf 138549740404776) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 68725718556701)) (node (node (lf 46731190509573) (lf 3326235) (lf 46731190509573) (lf 46731190509573)) (node (lf 1044928033423917192) (lf 139652339056726) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 11806208975238779568160) (lf 9445746397716005191888)) (node (node (lf 720660063086346376) (lf 3227973) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737416605737) (lf 7315496973) (lf 7449976939)) (node (node (lf 35736342749213) (lf 3309935) (lf 35736342749213) (lf 35736342749213)) (lf 104465887019174) (lf 103367511405016791359471638) (lf 2056371)))) (node (node (node (node (lf 10872832132) (lf 8389615723) (lf 10872832132) (lf 10872832132)) (node (lf 123705863938201) (lf 3408255) (lf 123705863938201) (lf 123705863938201)) (lf 94905178124558541550665754) (lf 15101272279)) (node (node (lf 2214731785) (lf 3195139) (lf 2214731785) (lf 2214731785)) (node (lf 30239321546787) (lf 125356405981236) (lf 30239321546787) (lf 30239321546787)) (lf 35738356211759) (lf 9298167940976811344076)) (node (node (lf 6641530511650192507012) (lf 3522857) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 26941055082509) (lf 15369609413) (lf 59930162520133)) (node (node (lf 981886983952621714) (lf 3490133) (lf 981886983952621714) (lf 981886983952621714)) (lf 3557187619) (lf 123159329734800) (lf 68726792429645))) (node (node (node (lf 11074117765) (lf 16846119099) (lf 11074117765) (lf 11074117765)) (node (lf 6644097059) (lf 1245208) (lf 6644097059) (lf 6644097059)) (lf 35738222026797) (lf 6241869851)) (node (node (lf 1204243) (lf 3227913) (lf 1204243) (lf 1204243)) (node (lf 819750800968704162) (lf 116560715481146) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691405471) (lf 12913288357932668993566)) (node (node (lf 100615985504407) (lf 3473717) (lf 100615985504407) (lf 100615985504407)) (lf 6936768500368374268044) (lf 15638077639) (lf 108203214755541699262988326)) (node (node (lf 6936696433977169445004) (lf 3408225) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1482805) (lf 51132995625029) (lf 1135037413930401964))) (node (node (node (lf 10268844169) (lf 1139548160517701820) (lf 10268844169) (lf 10268844169)) (node (lf 29140078338083) (lf 139648446742556) (lf 29140078338083) (lf 29140078338083)) (lf 68723570810925) (lf 53332555817045)) (node (node (lf 29138736029715) (lf 3227927) (lf 29138736029715) (lf 29138736029715)) (node (lf 57727649128457) (lf 117661971955796) (lf 57727649128457) (lf 57727649128457)) (lf 9371810785588483047582) (lf 12986944728738600517712)) (node (node (lf 48929945346057) (lf 3277119) (lf 48929945346057) (lf 48929945346057)) (lf 12819243183) (lf 1925325) (lf 197919140266084)) (node (node (lf 86441664369572614550798358) (lf 3539303) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1499191) (lf 121510330671253) (lf 974947))) (node (node (node (lf 112710479126669) (lf 1153061709118554302) (lf 112710479126669) (lf 112710479126669)) (node (lf 125905692565667) (lf 102266124582956) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472885) (lf 123709890978005)) (node (node (lf 86321931657363) (lf 3490077) (lf 86321931657363) (lf 86321931657363)) (node (lf 32438747504683) (lf 138553498501216) (lf 32438747504683) (lf 32438747504683)) (lf 141300197744829) (lf 9445746396616225063072)) (node (node (lf 972865490711134344) (lf 3293511) (lf 972865490711134344) (lf 972865490711134344)) (lf 11215841098488869093392) (lf 15906513101) (lf 7449960491)) (node (node (lf 35736342732825) (lf 3391859) (lf 35736342732825) (lf 35736342732825)) (lf 855784546461073558) (lf 122610110881943) (lf 137454121795762)))) (node (node (node (node (lf 2483101701) (lf 8523833435) (lf 2483101701) (lf 2483101701)) (node (lf 106113677861009) (lf 85772107743256) (lf 106113677861009) (lf 106113677861009)) (lf 103916399583387) (lf 14564384921)) (node (node (lf 5436088337) (lf 3293443) (lf 5436088337) (lf 5436088337)) (node (lf 56628540137507) (lf 139650057355316) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956063) (lf 9298154428528259072156)) (node (node (lf 1237015) (lf 3326251) (lf 1237015) (lf 1237015)) (lf 90673421238059478307651620) (lf 125908377247941) (lf 13134568226422340206628)) (node (node (lf 85837127663781805736280084) (lf 3424599) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3691405331) (lf 5704933395) (lf 13429720636300764741676))) (node (node (node (lf 13221798021) (lf 1711436586065690716) (lf 13221798021) (lf 13221798021)) (node (lf 11476967587) (lf 94568469331996) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 104576584825608357357961242)) (node (node (lf 5570256915) (lf 3244301) (lf 5570256915) (lf 5570256915)) (node (lf 1384489) (lf 126456320278586) (lf 1384489) (lf 1384489)) (lf 140200686117047) (lf 140202833862871)) (node (node (lf 118209782145171) (lf 3408183) (lf 118209782145171) (lf 118209782145171)) (lf 8707709974640019669132) (lf 15637979273) (lf 131407277777095)) (node (node (lf 8117414155484147122316) (lf 3539297) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11363464596172608782372) (lf 48933972254741) (lf 69826438324271))) (node (node (node (lf 1155085) (lf 69827243663423) (lf 1155085) (lf 1155085)) (node (lf 55528357437477) (lf 102265856147496) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187765) (lf 68725718605853)) (node (node (lf 46732801122323) (lf 3408153) (lf 46732801122323) (lf 46732801122323)) (node (lf 89464347826474012186542088) (lf 1736788) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356260897) (lf 12986944728738332016672)) (node (node (lf 84628054252200188107210772) (lf 3408193) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16040452267) (lf 5436448837) (lf 1908967)) (node (node (lf 14966595743) (lf 3359083) (lf 14966595743) (lf 14966595743)) (lf 34638307581975) (lf 990909030104334484) (lf 1007699))) (node (node (node (lf 918820095555379332) (lf 17249067261) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125905692598437) (lf 123156845821996) (lf 125905692598437) (lf 125905692598437)) (lf 103915996946589) (lf 121510733455517)) (node (node (lf 117108525670547) (lf 3359011) (lf 117108525670547) (lf 117108525670547)) (node (lf 58827831861283) (lf 138553766936676) (lf 58827831861283) (lf 58827831861283)) (lf 869299194305052832) (lf 6778806307)) (node (node (lf 32437539397651) (lf 3244363) (lf 32437539397651) (lf 32437539397651)) (lf 106114751783085) (lf 14832738445) (lf 15906726115)) (node (node (lf 35736342700049) (lf 3449251) (lf 35736342700049) (lf 35736342700049)) (lf 35737953558569) (lf 972895731106496662) (lf 7986798679)))) (node (node (node (node (lf 2483200005) (lf 17114833147) (lf 2483200005) (lf 2483200005)) (node (lf 7084274890716363292816) (lf 100065759117336) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7010609527555859234970) (lf 1777877)) (node (node (lf 11879456909) (lf 3457285) (lf 11879456909) (lf 11879456909)) (node (lf 100616656707747) (lf 117659958689846) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705583) (lf 69825498701915)) (node (node (lf 47830836387863) (lf 3522861) (lf 47830836387863) (lf 47830836387863)) (lf 97318390292645) (lf 1630279) (lf 130307766132901)) (node (node (lf 88521223397517) (lf 3359067) (lf 88521223397517) (lf 88521223397517)) (lf 12550840499) (lf 14295916691) (lf 139104127639725))) (node (node (node (lf 22541666230281) (lf 1711436585126035516) (lf 22541666230281) (lf 22541666230281)) (node (lf 12013854883) (lf 105563585773596) (lf 12013854883) (lf 12013854883)) (lf 68723570860061) (lf 14832853147)) (node (node (lf 14161191059) (lf 3244303) (lf 14161191059) (lf 14161191059)) (node (lf 57727112241189) (lf 116561118134336) (lf 57727112241189) (lf 57727112241189)) (lf 105015911309471) (lf 140202699579551)) (node (node (lf 963870386419851410) (lf 3522871) (lf 963870386419851410) (lf 963870386419851410)) (lf 4228259887) (lf 1044949476048404616) (lf 127008828350631)) (node (node (lf 4228128799) (lf 3424613) (lf 4228128799) (lf 4228128799)) (lf 11363464596172608667668) (lf 12544182333624451366932) (lf 1648386740300070958))) (node (node (node (lf 42334217674757) (lf 14093884496544902398014) (lf 42334217674757) (lf 42334217674757)) (node (lf 29140078338053) (lf 123156577386536) (lf 29140078338053) (lf 29140078338053)) (lf 103916399665325) (lf 68725987057741)) (node (node (lf 29138736029701) (lf 3522841) (lf 29138736029701) (lf 29138736029701)) (node (lf 128104447402149) (lf 125358687682646) (lf 128104447402149) (lf 128104447402149)) (lf 35738222010417) (lf 123710025212065)) (node (node (lf 88520954929301) (lf 3522881) (lf 88520954929301) (lf 88520954929301)) (lf 8781505959783715651750) (lf 6241755205) (lf 15638241449)) (node (node (lf 12819095703) (lf 3211631) (lf 12819095703) (lf 12819095703)) (lf 93696104730989123407855638) (lf 52232775720983) (lf 679987))) (node (node (node (lf 1302673) (lf 17249067201) (lf 1302673) (lf 1302673)) (node (lf 99517413499013) (lf 138550008840236) (lf 99517413499013) (lf 99517413499013)) (lf 7084401006900703232156) (lf 123709890928797)) (node (node (lf 117108525703317) (lf 3522851) (lf 117108525703317) (lf 117108525703317)) (node (lf 102816082665643) (lf 139653412798566) (lf 102816082665643) (lf 102816082665643)) (lf 1153027620096835744) (lf 15504023779)) (node (node (lf 10404369013426501148690) (lf 3490125) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106114751766673) (lf 53331750395921) (lf 16846282987)) (node (node (lf 87046200935750735069642768) (lf 3391869) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35737953542169) (lf 53332287348821) (lf 17181769944))))) (node (node (node (node (node (lf 1204357) (lf 17181769944) (lf 1204357) (lf 1204357)) (node (lf 123705863954585) (lf 3539325) (lf 123705863954585) (lf 123705863954585)) (lf 34638576050203) (lf 14564384981)) (node (node (lf 1140957193) (lf 1157564759124213952) (lf 1140957193) (lf 1140957193)) (node (lf 8412526037914533249156) (lf 116560312827956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244527) (lf 121510330736797)) (node (node (lf 117108525670533) (lf 3408169) (lf 117108525670533) (lf 117108525670533)) (lf 1053937981860438178) (lf 1459212463857246212) (lf 15772442787)) (node (node (lf 120409073901723) (lf 3375445) (lf 120409073901723) (lf 120409073901723)) (lf 1466419) (lf 14027432081) (lf 68726792478821))) (node (node (node (lf 11074084997) (lf 17114816731) (lf 11074084997) (lf 11074084997)) (node (lf 1335331) (lf 123155503644696) (lf 1335331) (lf 1335331)) (lf 9224227823600260169882) (lf 15101272217)) (node (node (lf 14027071633) (lf 3383707) (lf 14027071633) (lf 14027071633)) (node (lf 127005338427555) (lf 138550679928886) (lf 127005338427555) (lf 127005338427555)) (lf 96114251522628260181950494) (lf 69825364418591)) (node (node (lf 87421443301523) (lf 3375413) (lf 87421443301523) (lf 87421443301523)) (lf 97318390243469) (lf 14564253893) (lf 1062977070777794724)) (node (node (lf 103914654638229) (lf 3318163) (lf 103914654638229) (lf 103914654638229)) (lf 12282388627) (lf 1744981) (lf 1135037413930598604))) (node (node (node (lf 10268778629) (lf 1153060609606910172) (lf 10268778629) (lf 10268778629)) (node (lf 24741763391523) (lf 126454307012636) (lf 24741763391523) (lf 24741763391523)) (lf 68723839311917) (lf 16846119067)) (node (node (lf 14161240211) (lf 3358995) (lf 14161240211) (lf 14161240211)) (node (lf 31339370061861) (lf 1572928) (lf 31339370061861) (lf 31339370061861)) (lf 140200551833759) (lf 1843297)) (node (node (lf 18143619768329) (lf 3277117) (lf 18143619768329) (lf 18143619768329)) (lf 7449468967) (lf 876635) (lf 1071983720075411622)) (node (node (lf 4228112407) (lf 3424615) (lf 4228112407) (lf 4228112407)) (lf 99517749035156) (lf 117112149942421) (lf 139654017663150))) (node (node (node (lf 86321394720901) (lf 141304358887615) (lf 86321394720901) (lf 86321394720901)) (node (lf 99517145063587) (lf 139649252048936) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021021) (lf 68725718491165)) (node (node (lf 46732801187861) (lf 3375389) (lf 46732801187861) (lf 46732801187861)) (node (lf 1044931881915957384) (lf 125359358771296) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 11806208975238779502624) (lf 8302034753247350751392)) (node (node (lf 7969714099905612644488) (lf 3342661) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 26941055115281) (lf 100344827939109294114897932) (lf 7315742819)) (node (node (lf 35736342749209) (lf 3342703) (lf 35736342749209) (lf 35736342749209)) (lf 104465887019158) (lf 122610110882003) (lf 1859795)))) (node (node (node (node (lf 1089541) (lf 8389615707) (lf 1089541) (lf 1089541)) (node (lf 106113677893777) (lf 3441023) (lf 106113677893777) (lf 106113677893777)) (lf 94905178124558541550600218) (lf 15101272279)) (node (node (lf 3288473609) (lf 3227907) (lf 3288473609) (lf 3288473609)) (node (lf 56627600613411) (lf 126455917625396) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211743) (lf 8265136760400524181660)) (node (node (lf 7822122132367603810436) (lf 3195179) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 59927477755949) (lf 15369674949) (lf 59930430971973)) (node (node (lf 1286173) (lf 3539285) (lf 1286173) (lf 1286173)) (lf 3557187603) (lf 1728595) (lf 68726792429613))) (node (node (node (lf 13221601413) (lf 2072701) (lf 13221601413) (lf 13221601413)) (node (lf 6644129827) (lf 138548666662936) (lf 6644129827) (lf 6644129827)) (lf 35738222026781) (lf 6376087579)) (node (node (lf 1543675923) (lf 3326217) (lf 1543675923) (lf 1543675923)) (node (lf 1035923583082487970) (lf 117660227125306) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 140200686117051) (lf 12913288357382577635358)) (node (node (lf 118208171548823) (lf 3506485) (lf 118208171548823) (lf 118208171548823)) (lf 8707709976289488486564) (lf 14564253833) (lf 108203214782563297027211302)) (node (node (lf 8117288054694580748428) (lf 3440993) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 33538661834789) (lf 51132995624981) (lf 1135037413527748780))) (node (node (node (lf 11342585993) (lf 1153060608667254972) (lf 11342585993) (lf 11342585993)) (node (lf 55528894275619) (lf 94569274638376) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 68725987057755)) (node (node (lf 46730922074131) (lf 3277079) (lf 46730922074131) (lf 46730922074131)) (node (lf 89462576903014139050622984) (lf 123159530176596) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371806279240076607646) (lf 106389051217826615441096736)) (node (node (lf 31338296188949) (lf 3326271) (lf 31338296188949) (lf 31338296188949)) (lf 16040468655) (lf 1925339) (lf 197919140249640)) (node (node (lf 10805829787) (lf 3178857) (lf 10805829787) (lf 10805829787)) (lf 34638441930775) (lf 990910679573217476) (lf 974931))) (node (node (node (lf 95118293049477) (lf 1153061709118423230) (lf 95118293049477) (lf 95118293049477)) (node (lf 125906229436579) (lf 105564659515436) (lf 125906229436579) (lf 125906229436579)) (lf 106115557073053) (lf 139103322218715)) (node (node (lf 99516071190675) (lf 3522845) (lf 99516071190675) (lf 99516071190675)) (node (lf 58827026571307) (lf 139653010145376) (lf 58827026571307) (lf 58827026571307)) (lf 141300197744817) (lf 1859683)) (node (node (lf 972865490711117960) (lf 3342663) (lf 972865490711117960) (lf 972865490711117960)) (lf 11215908654132681310224) (lf 14832738501) (lf 7181459499)) (node (node (lf 53328528777241) (lf 3424627) (lf 53328528777241) (lf 53328528777241)) (lf 35737953558581) (lf 119311441649815) (lf 8523800679)))) (node (node (node (node (lf 4630585349) (lf 8523833403) (lf 4630585349) (lf 4630585349)) (node (lf 123705863905425) (lf 92369177608216) (lf 123705863905425) (lf 123705863905425)) (lf 105015911276715) (lf 15101272277)) (node (node (lf 5436219409) (lf 3326211) (lf 5436219409) (lf 5436219409)) (node (lf 56628540203047) (lf 102266795671606) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 9298167940976408625308)) (node (node (lf 30238247673875) (lf 3375405) (lf 30238247673875) (lf 30238247673875)) (lf 90673421238059478307651596) (lf 117111747289221) (lf 13134550210374361710628)) (node (node (lf 85837127663781805736280076) (lf 3490135) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 3959840803) (lf 12470404365078758055954) (lf 13429788191944845393964))) (node (node (node (lf 7231862348606289805445) (lf 1711436586065690684) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12013838499) (lf 98966515908636) (lf 12013838499) (lf 12013838499)) (lf 68723570860085) (lf 14967087323)) (node (node (lf 82814444134824463330082835) (lf 3326221) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26940786663461) (lf 1523770) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117039) (lf 140202833862815)) (node (node (lf 118209782210711) (lf 3424567) (lf 118209782210711) (lf 118209782210711)) (lf 8707709976289488437388) (lf 15638077577) (lf 131407277777063)) (node (node (lf 8117414157133615890572) (lf 3228003) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11363464596172608782356) (lf 51132995510293) (lf 69826438291503))) (node (node (node (lf 24740152582149) (lf 69826975096895) (lf 24740152582149) (lf 24740152582149)) (node (lf 29139809902597) (lf 105564391079976) (lf 29139809902597) (lf 29139809902597)) (lf 106115557187757) (lf 53332555767885)) (node (node (lf 15944596496389) (lf 3424537) (lf 15944596496389) (lf 15944596496389)) (node (lf 89464347826477860678582280) (lf 138552693194836) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356228145) (lf 12986944727638820388896)) (node (node (lf 84628054252196339615170568) (lf 3440961) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12819226791) (lf 6241787981) (lf 15638257833)) (node (node (lf 10671579287) (lf 3457387) (lf 10671579287) (lf 10671579287)) (lf 65425170161687) (lf 990910679573102740) (lf 1007667))) (node (node (node (lf 253969) (lf 141304359002337) (lf 253969) (lf 253969)) (node (lf 99517145063557) (lf 125355869110316) (lf 99517145063557) (lf 99517145063557)) (lf 139100905971885) (lf 139103053766813)) (node (node (lf 117110136283283) (lf 3391779) (lf 117110136283283) (lf 117110136283283)) (node (lf 10994736874783114616866) (lf 139653278580836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1153027620231151792) (lf 6913024035)) (node (node (lf 50031738724379) (lf 3260747) (lf 50031738724379) (lf 50031738724379)) (lf 106114751783081) (lf 15906480269) (lf 16846266603)) (node (node (lf 53328528744465) (lf 3187075) (lf 53328528744465) (lf 53328528744465)) (lf 35737953558553) (lf 999917878962077846) (lf 7986798647)))) (node (node (node (node (lf 4630683653) (lf 16980599019) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624773784) (lf 102264782405656) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 9224227824150620029098) (lf 14564368537)) (node (node (lf 10805715081) (lf 3482023) (lf 10805715081) (lf 10805715081)) (node (lf 127004935774371) (lf 123157516910646) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705567) (lf 69825498701911)) (node (node (lf 47832447000599) (lf 3178801) (lf 47832447000599) (lf 47832447000599)) (lf 97318390292621) (lf 21878194247) (lf 1062977070778040516)) (node (node (lf 121506840682651) (lf 3490139) (lf 121506840682651) (lf 121506840682651)) (lf 12148170915) (lf 14698602707) (lf 139104127590605))) (node (node (node (lf 1188963496839159812) (lf 141304224768221) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15235080355) (lf 116558702215196) (lf 15235080355) (lf 15235080355)) (lf 35738221977645) (lf 14967070931)) (node (node (lf 10403111059) (lf 3260687) (lf 10403111059) (lf 10403111059)) (node (lf 31339370061863) (lf 117660629778496) (lf 31339370061863) (lf 31339370061863)) (lf 140200551866551) (lf 1008928926708973726)) (node (node (lf 1253401) (lf 3227961) (lf 1253401) (lf 1253401)) (lf 7449485359) (lf 1044953874094915720) (lf 1071984270166999238)) (node (node (lf 6375612447) (lf 3457381) (lf 6375612447) (lf 6375612447)) (lf 103915996995749) (lf 12544200348022960848916) (lf 140203773485287))) (node (node (node (lf 42334217805837) (lf 14093884496544365527102) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894341157) (lf 125355600674856) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 68725987057693)) (node (node (lf 46730922074117) (lf 3195163) (lf 46730922074117) (lf 46730922074117)) (node (lf 128104984289447) (lf 126458199326806) (lf 128104984289447) (lf 128104984289447)) (lf 35737953509409) (lf 123709890961569)) (node (node (lf 84122774184073) (lf 3547567) (lf 84122774184073) (lf 84122774184073)) (lf 1450033) (lf 7315497029) (lf 15638241449)) (node (node (lf 14966579351) (lf 3244399) (lf 14966579351) (lf 14966579351)) (lf 93696104703966975552176150) (lf 52232641372183) (lf 13651140118577370775602))) (node (node (node (lf 1433745) (lf 141304358772929) (lf 1433745) (lf 1433745)) (node (lf 125906229502117) (lf 139649520484396) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 139103322218701)) (node (node (lf 99516071190661) (lf 3162407) (lf 99516071190661) (lf 99516071190661)) (node (lf 102815948431523) (lf 2064508) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 15772459235)) (node (node (lf 102815008792731) (lf 3178833) (lf 102815008792731) (lf 102815008792731)) (lf 106114751733905) (lf 184724396580940) (lf 16040943787)) (node (node (lf 88521357631641) (lf 3416479) (lf 88521357631641) (lf 88521357631641)) (lf 31339638497305) (lf 48934106603545) (lf 2097384))))) (node (node (node (node (node (lf 1335429) (lf 2056315) (lf 1335429) (lf 1335429)) (node (lf 88521223381137) (lf 3359103) (lf 88521223381137) (lf 88521223381137)) (lf 94902964506261946789871642) (lf 14564384981)) (node (node (lf 3288473613) (lf 3162371) (lf 3288473613) (lf 3288473613)) (node (lf 8412526040113556504708) (lf 117659824472116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244511) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 3424553) (lf 117110136348821) (lf 117110136348821)) (lf 1417261) (lf 1459221259950268420) (lf 1053968771944571042)) (node (node (lf 120409073868947) (lf 3391829) (lf 120409073868947) (lf 120409073868947)) (lf 3691421747) (lf 123709085556881) (lf 59930565189677))) (node (node (node (lf 13221568645) (lf 17114816699) (lf 13221568645) (lf 13221568645)) (node (lf 2617548835) (lf 125354526933016) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 1777817)) (node (node (lf 14027202705) (lf 3178761) (lf 14027202705) (lf 14027202705)) (node (lf 127005875298467) (lf 139650191573046) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405495) (lf 12913153249393756520478)) (node (node (lf 100615582834835) (lf 3391797) (lf 100615582834835) (lf 100615582834835)) (lf 130304007577741) (lf 15637995717) (lf 1892455)) (node (node (lf 121506840682645) (lf 3342687) (lf 121506840682645) (lf 121506840682645)) (lf 12550824099) (lf 51133264076883) (lf 1135037413930598572))) (node (node (node (lf 11342520453) (lf 1153060609606910140) (lf 11342520453) (lf 11342520453)) (node (lf 29139809902627) (lf 1277980) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311901) (lf 9224371956933029675162)) (node (node (lf 7748434236364146507923) (lf 3195157) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26940786647049) (lf 138551351017536) (lf 26940786647049) (lf 26940786647049)) (lf 7084410014100092207262) (lf 53332690051105)) (node (node (lf 31338296188951) (lf 3326269) (lf 31338296188951) (lf 31338296188951)) (lf 7449600047) (lf 181426532859980) (lf 1908841)) (node (node (lf 6375596055) (lf 3457383) (lf 6375596055) (lf 6375596055)) (lf 846776247694688404) (lf 121510599237781) (lf 139654017630382))) (node (node (node (lf 95117487743109) (lf 141304358756543) (lf 95117487743109) (lf 95117487743109)) (node (lf 125905424130211) (lf 98967589650476) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138605) (lf 105180088500219139439820828)) (node (node (lf 46732801122309) (lf 3391773) (lf 46732801122309) (lf 46732801122309)) (node (lf 1044931881915941000) (lf 126458870415456) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 11806208975238511067168) (lf 9445746397716005191840)) (node (node (lf 972865490711134356) (lf 3211591) (lf 972865490711134356) (lf 972865490711134356)) (lf 35737416605713) (lf 14027432133) (lf 7315742763)) (node (node (lf 53328528793625) (lf 3482023) (lf 53328528793625) (lf 53328528793625)) (lf 100617260679318) (lf 119311441748119) (lf 1859763)))) (node (node (node (node (lf 872488965) (lf 8389615675) (lf 872488965) (lf 872488965)) (node (lf 123705863938193) (lf 3506559) (lf 123705863938193) (lf 123705863938193)) (lf 94905178115550791936065562) (lf 1777879)) (node (node (lf 5435957257) (lf 3252619) (lf 5435957257) (lf 5435957257)) (node (lf 30239724216359) (lf 1474612) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956087) (lf 9298167940976811344028)) (node (node (lf 7822230218758660702340) (lf 3260715) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 59926672416781) (lf 14295801989) (lf 59930162274341)) (node (node (lf 51129505521691) (lf 3359063) (lf 51129505521691) (lf 51129505521691)) (lf 3959873587) (lf 5839167571) (lf 59930162339885))) (node (node (node (lf 11074183301) (lf 68727732019261) (lf 11074183301) (lf 11074183301)) (node (lf 87650737709102135901454371) (lf 139648178307096) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311931) (lf 6107586587)) (node (node (lf 1812111379) (lf 3178765) (lf 1812111379) (lf 1812111379)) (node (lf 1035927981531660455) (lf 123157785346106) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115691372719) (lf 123710025195735)) (node (node (lf 118209782161559) (lf 3522869) (lf 118209782161559) (lf 118209782161559)) (lf 8707655931444491223180) (lf 15637995657) (lf 131407277777123)) (node (node (lf 8117414157133615939732) (lf 3490145) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33538661720085) (lf 46734814781461) (lf 1957999))) (node (node (node (lf 11342651529) (lf 2089087) (lf 11342651529) (lf 11342651529)) (node (lf 29140078370853) (lf 98967321215016) (lf 29140078370853) (lf 29140078370853)) (lf 68723570745373) (lf 68725718605909)) (node (node (lf 29139004465171) (lf 3326231) (lf 29139004465171) (lf 29139004465171)) (node (lf 89464347826477860678582308) (lf 125358553464916) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1581121) (lf 12986944728738600517664)) (node (node (lf 84626873552489231146975240) (lf 3350935) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11745452199) (lf 15705260236) (lf 15638257893)) (node (node (lf 10805829783) (lf 3211625) (lf 10805829783) (lf 10805829783)) (lf 34638307680279) (lf 990910679573217428) (lf 974899))) (node (node (node (lf 112710479093893) (lf 1153061708313116862) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517413531813) (lf 116559775957036) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472877) (lf 123709890977949)) (node (node (lf 117108257235091) (lf 3522847) (lf 117108257235091) (lf 117108257235091)) (node (lf 32438613270563) (lf 126459138850916) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744801) (lf 6913040483)) (node (node (lf 1269787) (lf 3162443) (lf 1269787) (lf 1269787)) (lf 11215908654132547092496) (lf 15906480325) (lf 109412288176133265261609002)) (node (node (lf 35736342732817) (lf 3539315) (lf 35736342732817) (lf 35736342732817)) (lf 31339772813353) (lf 999917878962176198) (lf 8523800663)))) (node (node (node (node (lf 2483134469) (lf 8255266875) (lf 2483134469) (lf 2483134469)) (node (lf 123708011454617) (lf 94568200896536) (lf 123708011454617) (lf 123708011454617)) (lf 105015911211163) (lf 15101272277)) (node (node (lf 82209907429036952849055752) (lf 3350935) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 10847144907794660253730) (lf 105565330604086) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 34638576148511) (lf 1826911)) (node (node (lf 47830433718291) (lf 3391789) (lf 47830433718291) (lf 47830433718291)) (lf 90673421238057828838834188) (lf 125908377182341) (lf 13134568224772871192612)) (node (node (lf 85837127663781805736230924) (lf 3539287) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 3959840787) (lf 14430150867) (lf 139104127639781))) (node (node (node (lf 1122313) (lf 1711436586065559612) (lf 1122313) (lf 1122313)) (node (lf 15235063971) (lf 100066027552796) (lf 15235063971) (lf 15235063971)) (lf 33539064438813) (lf 14832853203)) (node (node (lf 10134659219) (lf 3162383) (lf 10134659219) (lf 10134659219)) (node (lf 31338833174565) (lf 138550948364346) (lf 31338833174565) (lf 31338833174565)) (lf 140200686117023) (lf 140202699612375)) (node (node (lf 819742003801809042) (lf 3473719) (lf 819742003801809042) (lf 819742003801809042)) (lf 1433647) (lf 1044953874766020804) (lf 128108608413863)) (node (node (lf 1302559) (lf 3375461) (lf 1302559) (lf 1302559)) (lf 11363446580124630417428) (lf 12544200349672429731908) (lf 1648378493627318318))) (node (node (node (lf 24740957921293) (lf 14093884496544902529118) (lf 24740957921293) (lf 24740957921293)) (node (lf 55528894308389) (lf 116559507521576) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 68725987057749)) (node (node (lf 29139004497941) (lf 3473689) (lf 29139004497941) (lf 29139004497941)) (node (lf 89464347826477860678565896) (lf 139652204838996) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356228129) (lf 123710025212121)) (node (node (lf 84628054252200188107210760) (lf 3473729) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16040452263) (lf 7315529805) (lf 15638257833)) (node (node (lf 12819095707) (lf 3195245) (lf 12819095707) (lf 12819095707)) (lf 93694038668630720082395158) (lf 1761367) (lf 811091))) (node (node (node (lf 385041) (lf 141304359002305) (lf 385041) (lf 385041)) (node (lf 125906229469349) (lf 126455380754476) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971869) (lf 123709890928845)) (node (node (lf 86321931657349) (lf 3424547) (lf 86321931657349) (lf 86321931657349)) (node (lf 10994736881380318609451) (lf 1884262) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1153027620231151776) (lf 7181459491)) (node (node (lf 10404224882845128286226) (lf 3293515) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106114751766697) (lf 8707854109071898083468) (lf 15906726059)) (node (node (lf 53330676293657) (lf 3219847) (lf 53330676293657) (lf 53330676293657)) (lf 31339772715033) (lf 999917328870719638) (lf 7986667575)))) (node (node (node (node (lf 4630814725) (lf 16980599003) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624773776) (lf 105563317338136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9224227824150620029082) (lf 14564368537)) (node (node (lf 11879456905) (lf 3514795) (lf 11879456905) (lf 11879456905)) (node (lf 100617059377319) (lf 125356540198966) (lf 100617059377319) (lf 100617059377319)) (lf 69823216672815) (lf 53332690001951)) (node (node (lf 47832447049751) (lf 3211569) (lf 47832447049751) (lf 47832447049751)) (lf 130304007577771) (lf 21878325319) (lf 1062977070778040484)) (node (node (lf 86322065875085) (lf 3277149) (lf 86322065875085) (lf 86322065875085)) (lf 12148170899) (lf 14430134419) (lf 139104127590573))) (node (node (node (lf 1188972292932182020) (lf 139105067180253) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 15235113123) (lf 117658213859356) (lf 15235113123) (lf 15235113123)) (lf 35738221977629) (lf 16846151899)) (node (node (lf 12013723795) (lf 3293455) (lf 12013723795) (lf 12013723795)) (node (lf 26940786663433) (lf 123158187999296) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866543) (lf 1144037465621479582)) (node (node (lf 18143619768341) (lf 3359035) (lf 18143619768341) (lf 18143619768341)) (lf 4228243499) (lf 1044953874766020744) (lf 1071984270166999206)) (node (node (lf 2080595991) (lf 3506533) (lf 2080595991) (lf 2080595991)) (lf 103915996881045) (lf 12544200349672429617172) (lf 140203773452463))) (node (node (node (lf 9887797112474236461060) (lf 14093884494345342271550) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 55528357404677) (lf 126455112319016) (lf 55528357404677) (lf 55528357404677)) (lf 139100906021045) (lf 68725718556749)) (node (node (lf 46732801155093) (lf 3244315) (lf 46732801155093) (lf 46732801155093)) (node (lf 792726454291169416) (lf 1753174) (lf 792726454291169416) (lf 792726454291169416)) (lf 96716463925156082222497824) (lf 141302345474257)) (node (node (lf 119307280507029) (lf 3178821) (lf 119307280507029) (lf 119307280507029)) (lf 35737416622125) (lf 5167947789) (lf 1908905)) (node (node (lf 14966841503) (lf 3260783) (lf 14966841503) (lf 14966841503)) (lf 93696104730989123407757334) (lf 103367511432038939215151174) (lf 2056419))) (node (node (node (lf 1433759) (lf 17249050849) (lf 1433759) (lf 1433759)) (node (lf 125905692565637) (lf 100067638165556) (lf 125905692565637) (lf 125905692565637)) (lf 9298023808193998979228) (lf 123709890863261)) (node (node (lf 117108257235077) (lf 3211559) (lf 117108257235077) (lf 117108257235077)) (node (lf 129205167038635) (lf 2080894) (lf 129205167038635) (lf 129205167038635)) (lf 55531042086981) (lf 15369789603)) (node (node (lf 102814874558611) (lf 3211601) (lf 102814874558611) (lf 102814874558611)) (lf 797232803100295312) (lf 184723389906960) (lf 15772442795)) (node (node (lf 106113677910173) (lf 3441021) (lf 106113677910173) (lf 106113677910173)) (lf 35737953443865) (lf 53332287348761) (lf 2097368))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0e1f683f51431 0x1fdc08e85ff0bc5 0x83c1008080960b 0x118420b83308403) (w 0x2c1e4fe8926882f 0x20d2584c1830845 0x22644944b0b901e 0x1a4e2a68692961b)) (q (w 0x2112587c46b108d 0x27c44b94b118cf2 0x2c4e0018547111a 0x254c58ac9fd130d) (w 0x256e451895a962f 0x26f258cc3870769 0x2c764958b1b93ce 0x223c4464b1f8e26))) (q (q (w 0x22cc447c003111b 0x65c0c9806102e6 0x222c4fb88b89167 0x5c4590c00300f2) (w 0x64c02c8b2382e6 0x27cc4aa4b25832e 0x140048282964f 0x2cae50489309653)) (q (w 0x137c1ec8b2d92a2 0x1fd41f983630522 0x270e50489c2965f 0xa443898729136e) (w 0x2cc63fa86ef04a6 0x1ffa2d0c5a10fd5 0x27f44fd4b338c3e 0x20dc59bc953166b)))) (q (q (q (w 0x254a59dc4e31673 0x2cdc2714b3d93fa 0x2cee0fb8b3a967f 0x262a5a0c3890769) (w 0x2c344ff4b43913e 0x2d1e12b83b2968b 0xac25a4c0c90785 0x9741d942b18472)) (q (w 0xeca5a6c44b1697 0x225c4604b4f849e 0x1a419a48c180f2 0x2d4e08383c696a3) (w 0xfc45b89f5114d 0x90c38f4b5580f2 0x2d664f487dc96af 0x20da5adc2150101))) (q (q (w 0x166c2e74b5d8cc6 0x2d0c4964b5f81de 0x27a450489f896c3 0x234a4f4c7dd106e) (w 0x2d964938b6393fa 0x24ba5b3c5970bdd 0x28244a8492f9146 0x2dae2cc87ea96d3)) (q (w 0x2db650689f31325 0x1d0c38083590f89 0xe6415083e30e82 0x24d64f9893496df) (w 0x1a743674b71941a 0x22944c785e096e7 0x2f409b48a58d3a 0x20843f54b7583aa))))) (q (q (q (q (w 0x2de61cc83e496ef 0x281a5bdc3ff09cd 0x7c43674b7d9412 0x228c49d4b7f8cb2) (w 0x2e0628b85d29277 0x281a4e2c9f31389 0x2da642c8a0796d2 0x2e0e1cf80f50785)) (q (w 0x26aa5c2c5970be5 0x1b3c4fd8b8793fa 0x2e2630f880093f7 0x25644d7c9b1135d) (w 0x2cdc2744b8b8d9e 0x2e3e3a787fc971b 0x21225c8c81b108d 0x19ec2e74b938d0e))) (q (q (w 0x2e5e27e85d0972b 0xf8c1f381db0271 0x2e6e2a686909733 0x22e45cec9f712e1) (w 0x23425cfc0790a8e 0x54c498c9311412 0x2e8e30387fe9743 0x240a5d2c1d90311)) (q (w 0x2df44d44ba79656 0x2eae2418b2e9753 0x1fea5d6ca0709c9 0x2da42704baf8e9e) (w 0x2ec6313880496d3 0x2ece566887915ad 0x2ed654188811521 0x243e47089e1121d)))) (q (q (q (w 0x26ea5dbc7591009 0x220440249bb93e6 0x2eee43f88049773 0x239a402c75f1009) (w 0xe6c1e04b3d967a 0x24364fb890c977b 0x20025dfcb0712a5 0x1e7c4234bc18eb2)) (q (w 0x29e41bb8ac49787 0xe7c07683c2978b 0x2e1e5c38986978f 0x20025e4c46b0785) (w 0x27f448b4bcb8bf2 0x23764fb88dc922f 0x198c41c4bcd9192 0x189c5e04bcf889a))) (q (q (w 0x2f4e2c785ba97a3 0x26b25eac6271001 0x159c28c4bd79132 0x20025ecc53f0a7a) (w 0x2f763138bdb8ebe 0xf025efc39d0781 0x27f44dc4be184ca 0x2f8e1ba80809373)) (q (w 0x280448cc9e71231 0x23b645188ec97cb 0x24aa5f3c98d032e 0x7440404be9913a) (w 0x280a5f6c34b17d7 0x12bc1f44bef9362 0x12ac0404bf1853e 0x2fd658e871497e7)))))) (q (q (q (q (q (w 0x12cc4354bf7876e 0xa6c1d183e697f3 0x2ff6286872097f7 0x20025ffc8810ff9) (w 0x300e3af8c018c36 0x20d2602c9e71401 0x20da5f2c31917ca 0x30262de8c078fa6)) (q (w 0x20d2605c80f106d 0x17ca606c8090f1a 0x209c2124c0f8a42 0x304e40d88449823) (w 0xf025ddc6251775 0x15b44224c1588ea 0x13141f24c178ade 0x306e5df83ba9833))) (q (q (w 0x27f44734c1d89d2 0x307e1348c1491cf 0x308623a8269078d 0x13a2611c8810ffd) (w 0xd440404c25977e 0xea41d3800a984f 0x30ae5b083b89853 0x30b621e844114f5)) (q (w 0x3072617c2fd0659 0x11045164c318882 0x30d643987fa9867 0x20261bcb610b75) (w 0x129c1f24c39853e 0x12d425b80809877 0x30fe5be89f8987b 0x310621e842914d5)))) (q (q (q (w 0x2002621c5830dd5 0x311e3af8c458c42 0x312630e80fb02c9 0xf92625c75f1761) (w 0x11944244c4d897a 0xdc61b88080989f 0x107c21181d1184d 0x216a628c1cd184f)) (q (w 0x12a45f94c538d3a 0x151c44b897897e7 0x165c2e74897919e 0x108a62ac0fb0d0e) (w 0x1acc4364c5785fa 0x20262dc87518b3 0xf0a62ec4bf0982 0x11145394c5f8732))) (q (q (w 0x12ec0404c6195d6 0x3196439884898c7 0x1072475c89f11d5 0x116c20f4c678972) (w 0x31ae4b8854698d3 0x2e42636c5210bed 0x1e0c18c4c6f90ee 0x31ce286871c98e3)) (q (w 0x107a633c2fb18cd 0x20463ac17d0976 0x1f5441b4c7798ce 0x1fc424c83da98f3) (w 0x27fc4c58c0898f7 0x24a44968899113e 0x26264f98988913f 0x20dc2de8c0993fe))))) (q (q (q (q (w 0x227c1dc87d50fb6 0x31f659b84e4913f 0x31fe1ab834d05c9 0xeca44fc657113d) (w 0x1f5438a8b1d963a 0x1f5442d4c818fa2 0x20542044c838f9e 0x217c3e4885c990b)) (q (w 0x217e2c785e090bb 0x321e0ec86410d7d 0x3226046808b09cd 0x87610e807b0445) (w 0x148460787e50e81 0x322e4f989fe8447 0x222a646c8091069 0x1bbc3894c8f93ee))) (q (q (w 0xe2421483b29923 0x22244b785469927 0x25bc4fa895e9113 0xd34040496f8a0e) (w 0x3fc2e84c958146 0x32663bd87ea992f 0x138264dcb2b13f1 0x16742f74c9d891e)) (q (w 0x1d4439046af8d5e 0x212264fc6fb0a1a 0x28c0404ca188d6 0xb8a652c1d31947) (w 0x27844a54ca784f2 0x32a603c84a5117a 0x622655c4531779 0x32be05c8cad8c76)))) (q (q (q (w 0x32c62b887770a9d 0x107a659c44b0765 0x263a65ac3a1094e 0x37c1dd498f9412) (w 0x7dc5c68834996f 0x32ee0ea81889973 0x32f620e841b1056 0x1fac21285991975)) (q (w 0x1f543e78b689977 0x1d2414882ce96d3 0x33063e88834997f 0x30fc41b4cc38e26) (w 0x202434e865710b6 0x2cdc2704c3f8fde 0x33164078483106a 0x331e3fa829107b1))) (q (q (w 0x1d02664c7530445 0x332e37d85210ea2 0x2d6a666c12f07cd 0xe245a74205840a) (w 0x118c17f833296b7 0x2d6e2188b5a999f 0x26f441c87d10e25 0x24ac44c889d13fe)) (q (w 0x2c9c46a48999252 0x12040a984df19a3 0x334e1f383e30226 0x236266ac5110e41) (w 0x7540c54cd79362 0x142430285cc99b3 0x12541ec4cdb8fc2 0x1c419a4cdd851e))))))) (q (q (q (q (q (q (w 0x151c448897499bf 0x13824bac99f1123 0x94416b4ce18856 0x339614d83e299c7) (w 0xf92673c0df0b75 0x18943ff4ce9825e 0x33b63108bb699d7 0x1ff2677c6130ffd)) (q (w 0x21fc6754cf18eb6 0x33d631387fe99e7 0x16ea67bc60f0ffd 0x2bfa67cc7150fae) (w 0x2f466c4cfb9036 0x18040fb815299b3 0x1b1e363815299fb 0x241267fc12f0be5))) (q (q (w 0x2d8c4c34d019372 0x34160f584e29a07 0x34124b9c9730a8d 0x4cc1f34d05885a) (w 0x2c9e59389069a0f 0xf92684c87f15d9 0xf1a685c1130902 0x27cc4834d0d84fa)) (q (w 0x343e59382d6920f 0x1c72688c0b70785 0x1f7c3ce850b0eb2 0x34561188b989a27) (w 0x22da68bc2a107c5 0x15fc03c897d13ea 0x346e43f87fe9a33 0x1ffa44ec89d1211)))) (q (q (q (w 0x1c41994d1d8c42 0x34863a987fa9a3f 0x348e4aa8935198d 0x562692c1070785) (w 0x186c2e64d2796ca 0x22e645c80789a53 0x1ffa695c95309c5 0x228c46d4d2d8c2e)) (q (w 0x23564f988d49147 0xf0246ccbef11b1 0x220c3ff48db88ce 0x30144de4d2f8c2e) (w 0x202602c833137b 0x1c82698c37b06e6 0x1fdc1ed4d338eb6 0x18343ff4d35823a))) (q (q (w 0x34e660485b89a6f 0x2fa44844d3b9072 0x2fa63ed85b89213 0x249c4c38d3d876e) (w 0x261e1fd83ba924f 0xeda5a0c4351681 0x350612b8d3f870e 0x2c82662c42f1989)) (q (w 0x16e26a1c119022a 0x18844014d458fa6 0x35265968d349a8f 0xfd4241838f09be) (w 0x353632b85b89a97 0x189c3af804f0a79 0x354622e83c09a9f 0x20e46a9c9bd0e25))))) (q (q (q (q (w 0xf226aac7d50fb2 0x26b436a4d5788d2 0xf143f485d09ab3 0x35762178b0a9ab7) (w 0x357e2e887e9078d 0x32d26b0c4351815 0x302441b4d639052 0xd545f54c099a9a)) (q (w 0x173a5f5c3e707ca 0xe1c1ee4d658d0e 0xe2421483b49acf 0x5645b283b49ad3) (w 0x32fc68087129ad7 0x13a2680c6ef0e92 0x249a6b6c15719a2 0x37c32b815916c6))) (q (q (w 0x22143ff49278c02 0xe6c22d83c696c7 0x180406f8d6a9adf 0x35ce59684e29ae3) (w 0x25e42a34d759a6a 0x35de32e883692f3 0x2d842dc4d79901e 0x17c26bec3b51af7)) (q (w 0xddc27a4d7f8c0e 0x2b8c3fb8aa69b03 0x2bec3fa8aa69b07 0x17d42ce86be9b0b) (w 0x18dc6584d878be6 0x32c63f08849108e 0x264e3678bd71325 0x2f5e08e81ed0bc2)))) (q (q (q (w 0xf62455c9f11155 0x27c44b14d898672 0x27d4443800292c7 0x362e404885a910f) (w 0xee26c6c9ff1065 0xb926c7c389086a 0xbf41204d91809a 0x98c17e832a9b27)) (q (w 0x365e3be83049b2b 0x366608986970be1 0x24a64948c8b106d 0xed2645c1130be1) (w 0x1f346be4d9b9252 0x11c6534d9d8f9e 0x1a542a4868e994f 0x1a563c68af08d1f))) (q (q (w 0x16e26cfc58f0bc5 0x1f4c2db4da18f9a 0x20ea6d2c8371b47 0x1a4a4c5c98b17de) (w 0x12405446938a96 0x369e097816a97df 0x36a626184c50101 0x1dec1f182a10f85)) (q (w 0x1dee437886d0fc6 0x2d3a5f1c37d17c5 0x93c52e4dab870e 0x12bc0404a5d84ba) (w 0x18d42f74dad8962 0x22944fc46378c6e 0x24a64048928914b 0x30e26d7c12f02cd)))))) (q (q (q (q (q (w 0x30e61f283e30256 0x17c26d8c58f0b71 0x16bc38a4db38252 0x24241674db58fae) (w 0xdc0b44909876e 0x3ac09281669b6f 0x36e603481aa824b 0x36ee31c863b083d)) (q (w 0x1a2a6dec387198d 0x95c53a4dbf8ae2 0x10843f1841a9b83 0x10864f088bc8837) (w 0x17d245ec96f0a8d 0xa241ec496f8a42 0x371640488369b87 0x366e22680e51b35))) (q (q (w 0x13326e3c7bd10d5 0x23c26e4c07d00f6 0x23c603c88b713ea 0x372e35286a3173d) (w 0x21aa6e6c189083d 0x2bc26e7c8290ee2 0x95c5134dd184ae 0xbfc20e4dd3942a)) (q (w 0x375e1d08dd59052 0xe846eac4611ba9 0x376e69c88369bb3 0x15ce2b885730661) (w 0x21b25f4cbe90769 0x21b26eec6390c6a 0x4d41f24ddf8fc6 0x37864ff8836826b)))) (q (q (q (w 0x1edc4b889f713b5 0x223446f49718a8e 0x1072446c1790006 0xbf420e4de39052) (w 0x379e0698b209bcb 0x2025acca0916b1 0x4cc1f24de986f2 0x37b63ec87129bd7)) (q (w 0x24fa5f6c0a317d9 0x222c001493f9412 0x151c5ce89a09117 0xe2c12a888e973b) (w 0x209c4384def871a 0x366e3318d9a9be3 0x323e0018c8f1191 0x2334210c42100f1))) (q (q (w 0x163c08e85e09be7 0x37de290873c9beb 0x21f643e86b30dcd 0x1ca26fccd45106d) (w 0x16240404dfb8dde 0x32be0d18cae9bfb 0xac26cbc3531b2d 0xe7460f42b1869e)) (q (w 0x37c625e8df0983f 0x308263dc38f18f5 0xe846334c21873a 0x333e3cd8cce98cf) (w 0x492664c60f1991 0xe841f2412583fa 0x37d62fe8df483fb 0x2eaa598c7491661))))) (q (q (q (q (w 0xe8463b4bab8856 0x2c9621b8b2498ef 0x1f126ffc87315fd 0x380e4328e018ee2) (w 0xa44ac8950005 0x226c01040039126 0x8645080209127 0x1e244dc8bb00f1)) (q (w 0x22fc03c48a1916e 0x25e461809680f3 0x72a05ac8c50169 0x23d411741cb91de) (w 0x22ee47b822e916f 0x8ba45fc8f3045d 0x23ec11748c391f2 0x151e4bb8546845f))) (q (q (w 0x16522b2c97b0ac9 0x267431945959306 0x18ce4cd8632918b 0x1dba37cc9b50df1) (w 0x274c3b748ef93aa 0x23ce4f587dc8edf 0x1f7247ac9ed0fb9 0x282405a47dd93de)) (q (w 0x22fe50488be816b 0x1dba319ca090c65 0x279c4e3476f9412 0x224e4f3889291ef) (w 0x23ba04bc9e7012d 0x26c44ca48ef93ce 0x15964d8856491f3 0x2502462c9b11189)))) (q (q (q (w 0x27f445b48fb93fa 0x23ce4fe88f2916f 0x23d245dc9f31175 0x257448d48f593e6) (w 0x242e4ae890a9237 0x72a010c95d0041 0x257411741cb92ba 0x23f64fa88fc845f)) (q (w 0x22824a0c9f51291 0x27dc45848a193ea 0x231e4fb88c69163 0x275a4a4c9f712c1) (w 0x27dc445495d93ee 0x25864fb8c6a9117 0x232a4b4c9f112d1 0x27c449e48cb93e2))) (q (q (w 0x1be64f886f8927b 0x25aa4bbc9e113bd 0x2694001496b934a 0x1e64d280788007) (w 0x22b22a3c9a50a8d 0x253c45a48ad929e 0x233e4a788ce916b 0x244a471c94f11c5)) (q (w 0x253c4914913929e 0x251e4a789469247 0x22524a6c94f1299 0xd647014895929e) (w 0x25ee3fb8df4929f 0x31da4c1c38f1755 0x61c005499588c2 0x266c1d484229337)))))))) (q (q (q (q (q (q (q (w 0xf624cec82b0016 0xe1c1ed49a5870e 0x28c412b8a429363 0x271e3f485d2936b) (w 0x108a4e9c7e10ba1 0x20ac4ce89d5874e 0x5f420d499d8c76 0x2d624ebcbf30102)) (q (w 0xdec4eb49df8de6 0x2a24f0c45506e6 0x209c20e49e78086 0x27b61d084bd13d7) (w 0x27be0be84bb0835 0x27c6415899b083d 0x27ce2b8856f0ba5 0x27d61c5838d111d))) (q (q (w 0x27de19183210069 0x27f61d084bd1821 0x24ca504c82b0c8d 0x26c41da8bab960e) (w 0x16240544c11870e 0xbf46f1854e98d7 0xcc3d2833498ef 0xddc2794df58a2e)) (q (w 0x34c409581fc9c07 0x3816253845509e6 0x1b921b8c37906e1 0x1e02703c6eb10ce) (w 0x2d42704c7bd0e02 0x1f842e74e0b88c2 0x1184034832a9c1b 0x75405e813a9c1f)))) (q (q (q (w 0x19740f881929c23 0x38563de873c9c27 0xbac1ec87c90811 0xf6270bc38f051e) (w 0xa2456b8e198fe2 0x14843fd874110e6 0x2b4456587030ea6 0x25445978d4b1656)) (q (w 0x120c68281eb06c6 0x2c1ce8bc91576 0x28841fb838f021a 0x2b5a70dca3d086e) (w 0x1fec089887318f6 0x2b2c2cf8753181e 0x2cbc6a58b2b15a2 0x34140f5836312a2))) (q (q (w 0x10dc1fb838f0906 0x387e38d82829c3b 0x2ee444083c1109a 0xe7c70e8abb08d6) (w 0x295c5108e1b0012 0x33225dcca6f147a 0xf6470dc1130512 0x2b5c70ec7f118f6)) (q (w 0x183c5654e2190e6 0x10dc0f583631a96 0x389603d837e9c47 0x13ec40d834b099a) (w 0x2204266c84909ee 0x388c55d8e2788d6 0x2a6451e8a6f1772 0x2a145108a5715aa))))) (q (q (q (q (w 0x1f2c45b4bb99556 0x91417783d9116f 0x19844bc4e298516 0x18c43e988170b72) (w 0x350c17584070812 0x45406c838f112a 0x10b42218a6a880f 0xf643e588ba8c63)) (q (w 0x350c145824505de 0x24fc595838f1c2e 0xec01c815312a2 0x13a44aa88d502b2) (w 0x38ae0f580d906c6 0x1fc43a98dff0ff5 0x7ac59783d91566 0xbb43c383129c5b))) (q (q (w 0x1944283897304a6 0x1f6c2dc85bb0cc2 0x221c147895f1c5a 0xd8c06c8d43111e) (w 0xa2c71642ed822a 0x2cac71582ed0722 0x254c58a891712a2 0x54c0ac803b0072)) (q (w 0xd8c274895511aa 0x38a2176c0d903d6 0xbb455b8407071e 0x2c544a8893f1656) (w 0xec01c815312a6 0x13a44aa88d502b2 0xbb60f580d906c6 0x9143fd8747059d)))) (q (q (q (w 0x2adc55c8d4310e6 0x120c247848b07a6 0xec01c890705da 0x255446a815302b2) (w 0x3640f5836309d2 0x1cf4700871e85db 0x2f6411882a510e6 0x1fec3f2859f0016)) (q (w 0x1d4c60785211992 0x29c453b80370226 0x34d4663815902a6 0x25444aa8b2b11aa) (w 0x29ac1c784831a0a 0x3640f582ed14f6 0x292a328ca611456 0x1d4c3fd88731c3a))) (q (q (w 0x34d46638a3f148a 0x120c27089511656 0x28c45248363071e 0x19445198a391426) (w 0x28cc2158a388ca3 0xfd450a46318c62 0x94c577466187e6 0x1d1c3a9875905ae)) (q (w 0x88c3f88dc29573 0x21cc56c8ae715da 0x52c55c87fb10fe 0x1e0c389414b8226) (w 0xec591840a8447 0x53c3e4828b0072 0x3640a583db07ae 0x17f470b838f0c02)))))) (q (q (q (q (q (w 0x21e470e8b008297 0x2be43a987fb1647 0x17f40a58ae115d6 0x120c4c1838f0c02) (w 0x23544a8893f1656 0x7ac2748955120e 0x94c65f414b86c6 0x2edc3a98ab11566)) (q (w 0x2adc557887f0ff6 0x13a44aa89070296 0x28ac1b181eb0c02 0x1fec3a98a769307) (w 0x2cac43f8ab3998e 0x3414300895114e6 0x29ac50b838f0906 0x29844c1c98314f6))) (q (q (w 0x1d4c5224dc38cc2 0x21fc59587fb198e 0x18042708a4112a2 0x29241b1838f0906) (w 0x28cc51c8a131462 0x18c433086511b86 0x101a328cbb91546 0x3562203cd43092a)) (q (w 0x23e42f14d5991aa 0xa4455c4dc39272 0x340255cc74705aa 0xa2c6a14e0184a6) (w 0x24fc1ec8e171c53 0xec01c838f1656 0x38be4408ac49c5b 0x38ce3ff8e3195fa)))) (q (q (q (w 0x2c9271ac2eb1641 0x38de0cb828b00ae 0x24fc47383d91c2e 0xe3c46888d31656) (w 0x220443f8abe9c73 0x19463288e329c77 0x223246fc8df02f1 0x102c42d82ef0c5a)) (q (w 0xe3c3f88815190a 0x91417788b69c67 0x120c2038e2d0516 0xec08e8aad071e) (w 0x23540ac81530072 0x254c4aa893f162a 0x3640f584e912a2 0x352a45bc36307ee))) (q (q (w 0x28e45208a3f03ee 0x17e4310860f116e 0x133245bc3630c62 0x2af454384cd88d6) (w 0x2afc2668a88955b 0x120434b886c9c7b 0x2a0271fcd3512f6 0x39065548ab71c4e)) (q (w 0x133651a84cd1475 0x33ec564848110d9 0x54c34b869d1c72 0x2afc32c81ed17ae) (w 0x163c3fb80d907ee 0x21b45494e43823a 0x212469a846b0902 0x1a744688cfb1656))))) (q (q (q (q (w 0x7b45eb81530d2e 0x1fdc06c8e3d0cb2 0x2f5a71ec11d0b1e 0x38f47214e458d3a) (w 0x1334310860f155a 0x39041c783f70bf2 0x125471b83dc955b 0x234c71c8b2b11ce)) (q (w 0x1fdc08e815311a2 0x2bac570865903da 0x292406c86210c1e 0x39041c783f70bf2) (w 0x2af42c78e44892b 0x1964564860f0fe2 0x220471d88731476 0x12562fc8495155a))) (q (q (w 0x28ec52488810999 0x12567208495086e 0x1252266c28f1c51 0x19445158bb9116e) (w 0x2ab632c8db0892b 0x18843078a9d1536 0x7ac2748953162a 0x3642fc83ff06c6)) (q (w 0x389c54b4e29886e 0x286c54a8a371c52 0x2ee424a8a7f154a 0x47467e44958ca2) (w 0x25545398a7111aa 0x120c68286210c1e 0xfdc51980d914d6 0x38a47138a6c9c53)))) (q (q (q (w 0x29ec5338a1714d2 0x12563288bb9092a 0x2cac69a860f14b1 0x19842418d0512a2) (w 0x29525dcca15071e 0x28c45318bb91c4e 0x12545278a5314a2 0x1e8c2a744958ca2)) (q (w 0x2ee640e881f0ca3 0x388471bc849109a 0x34d46638acb15a2 0x11d468289511656) (w 0x2b5451e838f0906 0x38865558a851442 0x38e657684cd1c31 0x19642668da107b1))) (q (q (w 0x54c01c803b1c72 0x2bb271cc0d902b2 0x180456c8ae71c3a 0x2c5443f88731c72) (w 0x2cac69a8cc712a6 0x255446a838f12a2 0x38760f584831a0a 0x303c27e858d0b75)) (q (w 0x54c01b81130a7a 0x2baa71ec52102b2 0x2c8e71e86011646 0x38745708af90ea6) (w 0x235469a8cc70ffe 0x254c4aa8b2b162a 0x3640f58d0512a2 0x291c241838f0cc2))))))) (q (q (q (q (q (q (w 0x390e29085389c83 0x38845158e411569 0x188471c4e218cc2 0x39062fc88491036) (w 0x11d4722c60f150d 0x2c5446a8d351c82 0x25444a989551656 0x120c1c781eb1a0a)) (q (w 0x391e23a8e369c83 0x38e2720ce41146a 0x25545958b1511aa 0x7ac682895112a6) (w 0x291c724c483071e 0x17e4720887f10e6 0x183c5704e41956a 0x2cac726cd351c97))) (q (q (w 0xe3c24184e312a2 0x292455b842d03d6 0x38845158ad31c82 0x13341ec4e218cc2) (w 0x1fc41c783f718f6 0xf2c24a4e418932 0x33861b18ce0892b 0x138420588fb12a5)) (q (w 0xc62727c3630856 0x254c0d8891700a6 0x10ac72784e102de 0x338453c4e5186c6) (w 0x23844bb87b69ca7 0x321431682f102f2 0x20540c6842b1c9e 0x29c46648a769cab)))) (q (q (q (w 0xa241478e551caf 0x216c08981150232 0x205463d83d910b2 0xe3c6638d350fe2) (w 0x321c2fa4e598906 0x38f406481af16ea 0x7dc30085210ea6 0x2b5c5718aed15f6)) (q (w 0x235469a8cc71cb2 0x2cac49f8b7d162a 0x394c4a8895312aa 0x11dc1e5838f0906) (w 0x2a1c70d8a8c9cb7 0x352c5978c7b07b2 0x10ac0fb87f11656 0x2a24549895106c6))) (q (q (w 0x120c72d8e5314ce 0x21fc4398ab5071e 0x482597c6610ffe 0x2c46a5c179179a) (w 0x393c0e3869d0d36 0x1fc440a8c7b10b6 0x2cbc5154e5b945e 0x216472a885a965f)) (q (w 0x33844a8893f16fa 0x39743078a709cbb 0xf6408a8119051e 0xe3c69a8cc718f6) (w 0x394a72ec7f10906 0x33ec72e8b2b12a2 0x39762418849100e 0x216c08a81191ca9))))) (q (q (q (q (w 0x1fc440a8c7b10b2 0x10ac70b838f198e 0x183c5714e558906 0x2df469a8e591cbf) (w 0x394c4a88b2b127e 0x120c1c78e5d10e6 0x2cac69a8e449cb3 0x11dc5338ce112a2)) (q (w 0xe3c59786611cb2 0x9447194b2f8906 0x31ec72880b1037e 0x201c67d87831c9e) (w 0xe3c0c68849109a 0x2df449f8b2b0856 0x9462418ce112a2 0x21fc4398e5b1449))) (q (q (w 0x25445958b7d04a2 0x285c50c8ce108ee 0x19841c78483165e 0x94624a8ab5031a) (w 0x18c43fd8e2d1571 0x25444aa890706c6 0x388a24ac48319c2 0x4647198495116e)) (q (w 0x18c43f88c7b022a 0x25445be893f1656 0x2b7a24ac48319c2 0x2ae63738aff0d66) (w 0x291457386011c55 0x1fec55c875315a2 0x2cac6638d350c62 0x120c1c78ce112a2)))) (q (q (q (w 0x388c51e4495892a 0x2aca24ac495116e 0x341471489511656 0xe3c24a8a3314de) (w 0x343308a2b0906 0x3324568449584a2 0xa247198e1d1596 0xf6408981150232)) (q (w 0x24fc31887f118f6 0x2cac6638d3516fa 0x120c1c78e5312a2 0x292c70e8ad69567) (w 0x260a559c8731566 0x28cc5378e491c52 0x21cc43f86311566 0x3433084951456))) (q (q (w 0x260c176449584a2 0x29ac5558a1d116e 0x198431884951472 0x212472a8cfa892b) (w 0x25445be893f1656 0x2a1a318c48319c2 0x34d4318847719ee 0xe3c67089511656)) (q (w 0x3952318c6610906 0x25445be893f1656 0x17d24c1c48319c2 0x2dd464385211cbe) (w 0x2bec23b8103035e 0x21cc4c18a9315c6 0x34d4663863110fe 0xf2c67089511656)))))) (q (q (q (q (q (w 0x18c6241838f0cc2 0x40c0da802b0791 0x18c4533802b88ee 0x18c40158a188c63) (w 0x18c40158a808c63 0x3884015c251092a 0xc48882f484a3 0x146c2fa40038ed6)) (q (w 0x18c63a9873e892b 0x34d456c8cc915cd 0xa2463d8113198e 0xe3c24187f107b2) (w 0x2ace07883c29307 0x2cbe0058ab9873e 0x332623c8a8f183e 0x1b40da8103151d))) (q (q (w 0x6d270ec4791992 0x388e0368e218206 0x942714c7e50e79 0x2a015c02b1c3a) (w 0xf0c0618251873a 0x9a41e04e1d835e 0x2c716c39d1c57 0x11cc70e80f11c8b)) (q (w 0x2c8a70ec4731c46 0x2b8457c87530c1e 0x2c5446a8d35198e 0x25444a989551656) (w 0x29240f580d91a0a 0xe3c51686611c3a 0x38763ff8b238906 0x205442d869d1c95)))) (q (q (q (w 0x392649a8a0d0fe2 0x6042a787610f71 0x147c00586f50e52 0x278c4b68071044a) (w 0x226c0d781b5111e 0xafc16580791182 0x1a7c06480cd01ba 0x25ec5828cfd02ae)) (q (w 0x392c3fb858f023a 0x139c1b483611c92 0x120c5168ad503ee 0x335c49b88f70bf2) (w 0x2cac4a8893911f2 0x1e44f187b68303 0x10441a0876b160b 0x2baa724c81510b2))) (q (q (w 0x393423981810c42 0xe3c51686611c3a 0x11cc7118ad50906 0x387630787fa8303) (w 0x2b8457c8e238ea6 0x2cac69a8cc71c97 0x6045248d0512a2 0x28b456a86611646)) (q (w 0x39020c0c483071e 0x38a2591ce3300ea 0x38a62fa85f310c6 0xa2401b8ccb17b1) (w 0x38a408983d702ae 0x33406e8b231602 0x2b543a985211c7a 0x34d46638af915c2))))) (q (q (q (q (w 0x2b540fb8601071e 0x2c545be893f0856 0x2cac4aa88d512a6 0x38ce2418ce112a2) (w 0x5e435388e3134d 0x216c08a81190c5a 0x1fc440a8c7b1c9e 0x38cc57588791602)) (q (w 0x25445958d3516fa 0x38ce241838f19c2 0x2c8e63d81151645 0xdc037858b0a7d) (w 0x4dc0ab81ad00f6 0x1484714811316ea 0x2bac0fb86010ea6 0x40c5918b0110f2))) (q (q (w 0x34847198005001a 0x24fc2158ad50796 0x2b844aa88d516fa 0x2cac69a8cc715f2) (w 0x120c1c78ce112a2 0x2b84307818d145a 0x33844a88b2b1a6a 0x1be5168483071e)) (q (w 0x292445b814b05d9 0x60453d842b00de 0x2b545168ab71522 0x2bb2015c6610056) (w 0x254c27181f71306 0xed44928b071656 0x120c214838701be 0x5e448782f480df)))) (q (q (q (w 0x21cc0378ad28297 0x28ac23c8e3710fe 0x3414523406f8cc2 0x120c58389530303) (w 0xbb606f83b4835b 0xbb451e80d70769 0x1984515806f035a 0x2d3a037c429070e)) (q (w 0x33840d6c953160e 0x394a45bc429142e 0x243e2418b0712a6 0x243c1768b4f14dd) (w 0x10a4241806f116e 0x1be55a83870cc2 0x2bf2330c60d1005 0x38da015c02b00de))) (q (q (w 0x15d42a7406f88de 0x207c205816f0362 0x21344248807103a 0x205c20448b788e2) (w 0x2304592897905de 0x5c40ba805700ba 0x249449f8193032e 0x153a487c92d11d6)) (q (w 0x2c8e3d189838f36 0x153a592ce2f1c8d 0x2ee44244e29903e 0x2a0c5da806e9773) (w 0x389c5474b25964a 0x2c965928ac50796 0x2ed644088731591 0x2af2719c5930b71))))))))) (q (q (q (q (q (q (q (q (w 0x1e742a74e4d8c1e 0x29d440e881f1c9f 0x109c12b884d1092 0x37c1768b5b076e) (w 0xfdc0f68e389ca3 0x1a9c0bc86010d8a 0x25dc31689a311c2 0x321420582f10f6e)) (q (w 0x34d440a884f0862 0x46408a838f198e 0x1fc44d2828f18f6 0x44c1448e5707ee) (w 0x31ec4d2885b10b2 0x335c5a18d35198e 0x24b4595893f16fa 0xe3c0378e51124a))) (q (q (w 0x1a9e40a87f107ee 0xec445b80d71479 0x29bc2188b0711f6 0x386c56843b180de) (w 0x331c63d89a51596 0x93c1d889331a6a 0x1fc4353806f14de 0x38f2037c3f7071e)) (q (w 0x18040f6860f0ea6 0x331c53b8d3514e2 0x183443e43b187ee 0x29c451983b114e6) (w 0xec61fb8d3514fa 0x37c0f68659121d 0x21f457f46a785da 0x2b6243ecae915be)))) (q (q (q (w 0xc6245bc6210c1e 0x21f2487c36500ae 0x291c353887d916e 0x2d0c69a83b11c2e) (w 0x24b4595893f19ae 0xe3c06f82ed124a 0x11c4237842707ee 0x1bc5698cfb1092)) (q (w 0x3932037ce2f158a 0x21b43ff869712f6 0x196436743b19592 0x3164539860103da) (w 0x21b434b897b14e2 0x2d2353ca7d1466 0x54a45bc593022a 0x163c08e85b90322))) (q (q (w 0x11c452341918bfa 0x10143eb88be92ef 0xe401d83d3080e 0x35c40a981930b72) (w 0x37c30081ed0cb2 0x23ac66b8925127e 0xe3c176892d1686 0xb4a202c24f07ee)) (q (w 0x1bd445f44078072 0xafc18c4e1785de 0x4740c883dd02aa 0x21f41fb87f70bfa) (w 0x1a9c1278977080a 0x24641d8846f08e2 0x263c66b8b43135e 0x2494496892b1656))))) (q (q (q (q (w 0xfdc1c780df05da 0x1e0c42484270902 0x12645da8cfb108a 0x28ac592806f15a6) (w 0xec6a1402b8056 0x1be1fb815902a6 0x64601d81f502b1 0xec634d86a1173d)) (q (w 0x238417a81790821 0x101603c84211222 0x2ad2353cbab076d 0x183c400402b8056) (w 0x2c9611b87ea90fb 0x16e270dc60f176d 0x1caa363c97b0d8e 0x38f61488e398dde))) (q (q (w 0x263c66b8b430d8d 0x163c3008925125a 0x1d2471c46c7823a 0x147a71cc7f50522) (w 0x2bf2726c89b12d2 0x1d4c400402b8056 0x314a72bc60f1cab 0x2468a4c538fde)) (q (w 0x3456017871b0506 0x7e412382551bcd 0x192c32a89789bcf 0x396e3ac87fc9cb3) (w 0x1f1272ec4fd0e29 0x398639e874106ae 0x21f2731c3990781 0x1c0864e658eb2)))) (q (q (q (w 0x1d3c38f4e678012 0x20546294e698df6 0x39b61aa82ac9cd7 0x180406c86590b71) (w 0x39c6078800a9cdf 0x2342739c2310559 0x39de2f08e75931e 0x39e62c7860119fa)) (q (w 0x39ba593cb27059d 0x1b3a73dc953162a 0x33245234e7d935e 0x33261ff8d051ca6) (w 0x1ec43da855d0761 0x216467c87130322 0x2c544dc88d510b6 0x25444a9895516fa))) (q (q (w 0x90c064802f1992 0xe641ff8e630786 0x18042448815151e 0x1bbc3f6874915d2) (w 0x334e1448cd299f3 0x94c06c8907059e 0x29e4523895506c6 0x109c23a847709c6)) (q (w 0x2bdc578874919f2 0xe641ff8e571cca 0x2ba430081f7151e 0x33e65628aff0912) (w 0x394c664827b1829 0x2b7c6298a1112b6 0xe6440a848919f2 0x2a3c57f8ae907fe)))))) (q (q (q (q (q (w 0x21cc55a8aa3158a 0xac515888110fe 0x7dc0f58a409993 0x394e05b813899f3) (w 0x39fe1f183e703b6 0x1c4a740c7710f85 0x12246294e8384a6 0x1e5c2a74e85902a)) (q (w 0x34541e14e878f3a 0xe6471b884d1cc6 0x391c7134d158ffa 0x6c2713ca7f152e) (w 0x8c408683e719b2 0x1ea414185750012 0x207440f871b005e 0x21344248e630786))) (q (q (w 0x345238dc7fd0732 0x39ec2744cd999ee 0x2b7c52383630b1e 0xffc67c8ae914f2) (w 0x109c23a84770c42 0x2a8c3ff8cf719b2 0x391c38d4cd99456 0x1c6c2358ac48e37)) (q (w 0x25f238dccd91c4e 0x1c4a66cc57f1112 0x2a3a68ac6ef0e92 0x1c6e0158cc90e36) (w 0x332624884931135 0x29ac713c24f1839 0x23dc4954e479882 0x3a265df84e29cf7)))) (q (q (q (w 0x12246b4842903ee 0x2bfc55a8ac515d2 0xff4440887f10e6 0x10a46124e8b81be) (w 0x1f7c5ab4c259ad2 0x1e7c2138845183a 0x2d5e6128e471c6e 0x339c00c855f00bd)) (q (w 0x2aba747c8b11d1b 0x109c60e4aaf9a8e 0x391c5588e3704ae 0x163c7464ab1984a) (w 0x1fec4588adf0bf2 0x22e462c824f0632 0x1e7c5748aff14f2 0x121467d88450f06))) (q (q (w 0x254c27084810912 0x24ac5838b431232 0xff46b48429125a 0x7cc0f58ab501be) (w 0xff45ab81f703ca 0x12240c04b5781be 0x2134422847919f6 0x2c1c4a98ab50f3e)) (q (w 0x1f7c38f8243196e 0x1e7c4268845084e 0xff45ab836314f2 0x2d5e23c8a468303) (w 0x3a3a6a3c24f1b81 0x2b6445c83190b1e 0x17e4310860f14e6 0x1e0c5ab8d470ff6))))) (q (q (q (q (w 0x121467d8849108a 0x24644a984e10912 0x24b44958b071686 0x37c1fe8d690852) (w 0x7940f981eb155e 0x37c1fe8ab103ee 0x2ee2557ce8b0302 0x2d5c4264ab196ae)) (q (w 0x32da5dcc1eb1562 0x26d451c84891d12 0x2114213847919f6 0x39ba4dacab1109a) (w 0x183c5748adf0b1e 0x24b45a187fb0c42 0x2ad406f83fd1ad2 0x6041fe8bb9136a))) (q (q (w 0x211437982229563 0x45c67d88b91116 0x3a1401c82cb0236 0x29c40fb8d7119fa) (w 0x2c6c310860f14e6 0x24ac3fd8b7d19ae 0xe246b48925125a 0x31045358d4714ea)) (q (w 0xda41b183611562 0x37c1fe8181155e 0x1d4c57b41819d16 0x2c6c38986ef155f) (w 0x2bc46b482571256 0x37c1fe8783156a 0x12247444ab18e8e 0x33ec55a8dc19ad2)))) (q (q (q (w 0x26d421f8ab1108a 0x37c1fe87591772 0x2bc46488af6936b 0x33ec42287830ea6) (w 0x32dc49587471636 0x2ad2558c3fd1a8e 0x254c2708ab10912 0x1d646a38cb7160e)) (q (w 0x29e2558cc4107fa 0x6044da8ab106c6 0x12c469841819d16 0x2a8c4dac4fb09ee) (w 0x1f72558cac508de 0x21144038cfb0fde 0x2b7c2c787830e16 0x1ffc38a87130c1e))) (q (q (w 0x1d4c5788af70dde 0x24ac4978b1b0eb2 0x1d1c1fe83891ca2 0xedc3ed8ce69773) (w 0x27044df892f1686 0x2ee455a49bf8e2a 0x2ee41278a789773 0x3a2c0c08ab10ffa)) (q (w 0xae0158a2b0e36 0x34120c0c4771091 0x2efc1d9471b8912 0xae0158ad29563) (w 0x2ee603f807b0705 0x310628587510e39 0x216a648c4fd0aed 0x192c2dc449d893a))))))) (q (q (q (q (q (q (w 0x1c0874e478b22 0x3a2e24084f29ca3 0x3442746c6211a41 0xf8c1f38b9909d6) (w 0xbc7384d118732 0x3a461e18e8f8462 0x3a4e13d82691ce1 0x398c1e18a7b1492)) (q (w 0xe64213842b085a 0x3a5e3108e549d2b 0x3702015c02b15f9 0x3a6606f8dc18852) (w 0x1fc408e869d1cf1 0x3a7613d83c89d37 0x24c467e4e9f8206 0x1ebc39f4ea198f6))) (q (q (w 0xae0158a609d47 0x9243798db516b1 0x2054350849c9d4b 0x3a961ca8ea4893b) (w 0x16e42dd855b0a0d 0x22e44af888b0b26 0x323c0914ea79142 0x192c34d8632991f)) (q (w 0x1a7409146338b22 0x3aae06f8d689d53 0x3ab62c886290b71 0x3abe0f281c702a5) (w 0x1382758c79f1095 0x138a759c361090a 0x56275ac1e5090e 0x331c7244eb799ae)))) (q (q (q (w 0x3aee2a986d49d73 0x3af6448899f0cd1 0x156e2dc855b0b75 0x277c2834ebf92c2) (w 0x222444a895f072a 0x1e7c57849df92f2 0x11d423b8a328f3f 0x15542a985be9d83)) (q (w 0x3b1632586ce9d87 0x3382763c33d10b1 0x40c0054ec98912 0xb52766c0f11d97) (w 0x3af216ac2cf0026 0x337c2a74ecf8ab6 0x7c42714ed184d2 0x56276ac42d1da7))) (q (q (w 0x1c4a76bc03b03e6 0x127c45c4ed98492 0xe241764edb8942 0x393e7278af09dbb) (w 0x223a76fc1f709c5 0x3342dd4ee1872e 0x12cc1f14ee38b26 0x125c1ed4ee58732)) (q (w 0x20642ad8978892f 0x1c8a773c7d3102e 0x1bfc00547238dfe 0x3bae0f9889a9dd3) (w 0x13361ec84cd07b5 0x3bb6122828b059d 0x3bb4447803919c5 0x3bb611883e299c7))))) (q (q (q (q (w 0x1b9a777c59d0fd5 0x1bcc76c460b8c16 0x3bc61cf800a9db3 0x102a779cecd1481) (w 0x12cc1f24ef5837e 0x199e4ba86669def 0x25d627981351a61 0x3be60f3811902ad)) (q (w 0x291c77dc47314f1 0xda40f984e89dfb 0x3c063d988589dff 0x1e4e3c9854713b1) (w 0x2a0a4eccee10811 0x222a770c42f086a 0x9f446d4f03848e 0xe7c1ce8eca91b7))) (q (q (w 0x1cfa782c3c10792 0x22e2783c703054e 0x12442704f09921a 0x1acc3054f0b86c2) (w 0x25cc379888e8c17 0xe3c08c84969e1b 0x33761c78cdc892f 0x2d720dcc1b90815)) (q (w 0x23ca787c80f0876 0x28f2788c3970b26 0x276c3db4f138cba 0x121c0dc84e29e2b) (w 0x13ec1bd8c3c8373 0x1bc47414f1789ee 0x2d461bd8b509e33 0x1b542db85530afd)))) (q (q (q (w 0x291278dc1f70cae 0xd8c65c4f1d9ce2 0x27fc4c485b69973 0x27fc4c485be9e3f) (w 0x2cee32b8b3a9e43 0xf0a791c6011a99 0xe647318e939d26 0x3c9e1fe8edc9e4b)) (q (w 0x1ff2794c7531519 0x2dc469a4f2b90f6 0x3cb624c838f1cd6 0x35342f0813f0d9d) (w 0x195c2c787ef0d3a 0x3cbe2fe8db0827f 0xf12792c4731e49 0x3c844194f318732))) (q (q (w 0xf1a790c6010cae 0x33b2799c47301e2 0x17f45e94f3590f2 0x3cde7658a3697a7) (w 0x3c7652281031e39 0x9b479ccb2f1465 0x2a4a79dc27d0502 0x26bc2dc813f01be)) (q (w 0x27fc501898f1312 0x17f432b883313f2 0x23e449c4f3d8b1e 0x3d063ac8c449e7f) (w 0x182a78bc4671e2d 0x238c4bc460b90f2 0x1024205876702f2 0x3d1620580b11e87)))))) (q (q (q (q (q (w 0xaaa7a3cd0302a9 0x1d0439e8f4986ae 0x3d3623483c29e97 0x3cbc7378a4b0192) (w 0x195c300858f027e 0x27fc4c489f9131e 0x3a0a7a7ca03135e 0x2d146b04f518f1a)) (q (w 0x3c9e21a8f271ea7 0x37437884ff13bd 0x1a645ac85b7019a 0x163c4bd8f2f0fee) (w 0x3d561c7898f0c02 0x215a7abc3f71e59 0x20d27acc7ef0d3a 0x1e347adcb1b1402))) (q (q (w 0x9a45974f5d9ea2 0x28e47afcf0504f6 0x11142238a8114d6 0x26b27b0c4270882) (w 0x11a451c4f6391aa 0x2e365c6883a9ecb 0x264e300899312f5 0x1c847b3c7e50ba1)) (q (w 0xe4c4454f698a1a 0x45c5904f6b8722 0xe641f34f6d8236 0x3c663c38f189edf) (w 0x3dc601c80d502b1 0x1b9c37586b51bf9 0x2fe05f813a9bfb 0x26bc0a98d990d9d)))) (q (q (q (w 0x95c4df4f7399ae 0x14744b48972937f 0x18445888b89eeb 0x3dde0c981970382) (w 0x1f5c7bccc37076d 0xff412b89bf0fb2 0x30ee1d08c3a937f 0xf027bdc02f0219)) (q (w 0x3df6137839b08b6 0x3dfe1c3848f07b5 0x25ea7c0c2390609 0x107a79fcd351e7e) (w 0x37927c1c3a902fe 0x547bc4de5874e 0x9841db4f798026 0xedc00f8ce69f0b))) (q (q (w 0x5644698b07162a 0x3e027c3c0db1ef2 0x259c28e4f81869e 0x163c2c9872b1116) (w 0xd5c4354f898f9a 0x181c5b34f8b86aa 0x28ec7928a6c96cf 0x2aa421d8ee10872)) (q (w 0x3a542148a909f1b 0x138c5df8edc9d2b 0x2cdc41a4edd87f6 0x198c69c8f0e9f1f) (w 0xfec6b84d3981b2 0x81c0884d7183ee 0x3d827c8c16b02d2 0x7a42714f61885e))))) (q (q (q (q (w 0x6227cac48d1f27 0x3e5e212841d08ae 0x17427ccc5170015 0x186c2e84f9b8a1a) (w 0x343e68784e89f3b 0x356c1cf839d1f31 0x21cc3ff4d5b878a 0xf0c42187fe9f33)) (q (w 0x186c3ff4f9f8732 0x3e8e30d85d49f43 0x21aa7d2ce6d16f1 0x21cc3fe4fa790e6) (w 0x3eae59684e69f53 0x34a27d6c56d0e49 0x7b40a94d298a1a 0x3ec640d87ea9f5f))) (q (q (w 0x3ece2f08e7502a5 0x24927dac87f1a39 0x340c0a94fb796b2 0x26fa7dcc1eb0b72) (w 0x37c60849bf81be 0x3ef65a189389f77 0x35027dfc8f91259 0x26427e0c0df0d8e)) (q (w 0x16e42ef8fc3962a 0x24c40aa4fc58b1e 0x11ac62f4fc787ba 0x8341be84fa9f93) (w 0x3f3625a87c29f97 0x308a7e7c6271845 0x7dc5bd4fd18c36 0x3f4e58a85b896f7)))) (q (q (q (w 0x3482535ce3714d5 0xe1c5a34e378c36 0x3f5e5df83b49fab 0x3f660f880e509d2) (w 0x3f6e283889512c9 0xbb27eec7550ff9 0x3f7e1c380df0d8e 0x3d2a7f0c75f0ff9)) (q (w 0x1f4c6294fe38462 0x95c68a4fe58bc2 0x3f9e3eb87169a2b 0x17fc69a87db0bc1) (w 0x143c64b45e1823a 0x3fa628785cc992f 0x5a27f5c6710b9d 0x9e07f85d1004e))) (q (q (w 0xf0a7f6c7010fd5 0x204c5cf4fef81f2 0x3fce2cb85cc9fe3 0x3fc27fac58f0bbd) (w 0x11dc1e14ff19022 0x2284457805e9fef 0x3fee30785229ff3 0x30527fecb870d9d)) (q (w 0x77c09a4fff84de 0x17d42f98d870fd2 0x23e45068fe49b0f 0x3b7a47cc939126a) (w 0x2dc09b4fd79fae 0x3f962f985ef03ba 0x13d25d0cba11361 0x111427050019a62)))))))) (q (q (q (q (q (q (q (w 0x4016025816aa007 0x398a6efcddf07c9 0x21ec3ff500788ce 0x1a7434f8ca8a013) (w 0x3f061fb8fc0a017 0x109c38989bd1075 0xe6479883c30486 0x40413e8d5aa01b)) (q (w 0xd540ef84c89ab7 0xf92807c5f107ce 0x33fc2fa87e910ce 0x2c1c1d94cff825e) (w 0x2f6a808c9530faa 0x3f4c4d550138c1e 0x40567b98a029fa7 0x405e43283590991))) (q (q (w 0x173a80cc7550e85 0x1f9c1f1501b8c36 0x407e5be8d8aa03b 0x35324fdc9fb106d) (w 0x3022810c58f01be 0xed2604c58f0cae 0x2e7a6f7c3bb1bde 0x3d32811c4910926)) (q (w 0x32047ad4f4d8732 0x3d6e1fc82570e32 0x35ea812c78512e5 0x31e441b82ed0fa6) (w 0x26245f44d7b81be 0x35ec50289ff125e 0x35640ac4d7b81be 0x7fc6d690009ab3)))) (q (q (q (w 0x74c6ef5027841a 0x37b41d94ddf839e 0x27d406583b49bdb 0x40a645c889b1116) (w 0xecc815c0db13e9 0x21ec599502d930e 0xda40fc84e8a05f 0x1d3e3a78800a063)) (q (w 0x3e5424581f9173d 0xeca819c4e109d2 0x25ca81ac3d9056a 0x20dc41a85610c9a) (w 0x40e64068836a06f 0x1d6c400503b8c9a 0x40fe07d85d4a07b 0x24bc49d903509c1))) (q (q (w 0x40d61c383f312b6 0x15843d886290f25 0x21646c58fd5169e 0x28445838835106e) (w 0x269481a8933140a 0x20241f983870882 0x4106148848f0fe2 0x2e7a821cf6b07b9)) (q (w 0x37444550458c9e 0x21e44015047819a 0x2e560838b94a093 0x7742e786350d7d) (w 0x181c5b38b851fca 0x2ea4367504b8b2e 0xd541554ba990b6 0x41263109048a09b))))) (q (q (q (q (w 0x413e30086570d9d 0x1b642e7505183ee 0x76c43650539fca 0x17d43f0859f026e) (w 0x17ca2fac6b30bde 0xf7439581130a36 0x20ca82acb2b1386 0x77409b50579012)) (q (w 0x416e15c8154a0b3 0x2c86147828b1641 0x4176326865b12c1 0x1ffa82fc8831005) (w 0x39dc0ab506190f2 0x3b7a73bc1e70d3e 0x1d8c3335063940e 0x362c42c86290ac2))) (q (q (w 0x2cd45068c8d106e 0x3044499893501ae 0x1fc4404811d1a6a 0x21e47f04629870e) (w 0x195c6038f229823 0x3232603cb35162a 0x3f743e15065937a 0x3294436886f1046)) (q (w 0xdd443d8c3d09ee 0x195c6bd486f86fa 0x419e4d186ac987b 0x7dc27450699122) (w 0x202c3c48834a0d7 0x165c30385cea0db 0x41c63af82e6a0df 0x5040a28e890769)))) (q (q (q (w 0xa443ec87288283 0x22c3694145998e 0x3f344344e89811e 0x32527e6c6351bba) (w 0x12cc27b84f51bbe 0x332c7a48df69bbf 0x7fc0404ccb8df6 0xb6616c853a9e93)) (q (w 0x1c6229dc20d1e91 0x9344474f4984ae 0xecc3ec8714a0e7 0x41de06783b4a0eb) (w 0x41e619e83390e51 0x1b3c04a81c91135 0xeea83dc33b0daa 0x173406484fd17ea))) (q (q (w 0x4ac0b54bf58b9e 0x221c4af8504a0fb 0x199481248878aba 0x31e444788350ca6) (w 0x33c07087d50716 0x33e22683bb0766 0x3032329c6532071 0x18245c246659aa6)) (q (w 0x4ac1f44609825e 0xdd46d68081204b 0x1bc4786503986fa 0x202c3c288349e1b) (w 0xe3406583b6a0ff 0x11cc5a9508184ae 0x420e6a2883296a7 0x2f7a82dd05b07b9)))))) (q (q (q (q (q (w 0x2094777508584da 0xd441aa82409ddf 0x4226415854ea10f 0x2002845c1cd1945) (w 0xe6c634508d8eaa 0x117c74b888498d3 0x2dc1e18fdd0992 0xf8c1f381db0696)) (q (w 0x11f2847c3990542 0x202848c873097a 0xb940ed84b9009a 0x9bc1e19091211e) (w 0x34441f180b71e62 0xf9c7ee81270266 0x405c3aa82a10732 0x423c172852d2032))) (q (q (w 0xf0c688826f2122 0x2dc09981271e62 0x76c3aa88011fba 0xa841cc83e307ce) (w 0x1d545ea8b989a23 0x2dba847c2a10732 0x423c2f6901910ca 0xe641f383e31a22)) (q (w 0x1d544008fdd0542 0xd6402180808bdb 0xf9c1f1800b03b6 0x40643a087e70e06) (w 0x1f125b7c2a10eaa 0x1f9c38083e310ca 0x9c403d83809a23 0xe84276800b202e)))) (q (q (q (w 0xe9468350178746 0x344464c87c49a0f 0xd6443283e70182 0x138a64cc3a507c6) (w 0x20246bb508f87f6 0x113421f8ac6a123 0x425632e89faa127 0x1a7422390979012)) (q (w 0x32647ee509983e2 0xd2c6f4509b8542 0x1bec17182e5050e 0x426c80c873f0a5a) (w 0xe941f383e303b6 0x200415080050012 0x2e62143c5ed0eaa 0x1d5439f87e70c4e))) (q (q (w 0xa846884de98542 0x405c5cc4d119fba 0x14b431382e305ca 0xa841ac8d110e82) (w 0x1d544008de91fba 0x39406b8a209a23 0x2b545568ae0a02f 0x2c345a189ff1af2)) (q (w 0x10cc80b83b9125a 0x3f12556cae9151e 0x1fbc34e80df0cae 0x28f451a8a4b1492) (w 0x2ab451f8a131482 0x1ec1c0888110f6 0x31fc09c824304e2 0x300c74b82e305ca))))) (q (q (q (q (w 0x2ad428d852d0c4e 0xe8c1d087410016 0xf8c1f487e7070a 0x395c1438de91a22) (w 0x3f7440085f90bda 0x3b72143c2a10eaa 0x198c79743818852 0x2ab62c485408bdb)) (q (w 0x2c345a189ff1bf1 0xfbc54b4c7f925a 0xfb45284d1187f2 0x287a6f4cd1114aa) (w 0x285276ec3f907fa 0x295676e8a5507f6 0x3b760b3802302d5 0xf9a7e2c0fb20dd))) (q (q (w 0x20da7eec3a3054e 0xe3c2178cc71936 0x1ac4412886c9937 0x3ec30e85d48d63) (w 0x426e0ea8138a033 0x2e7c0bc88170815 0xb9a84ec42111c2 0x42863af909f809a)) (q (w 0x428e3af804f05cd 0x29fa852c5f917b5 0x300c54c50a79606 0x42ae09883e4a153) (w 0x42b654183f1143d 0x288451285fb1445 0x18042fe8ad8a15f 0x2b342ff8acaa163)))) (q (q (q (w 0xf82857d0af2162 0x2b7a1f0c38f0932 0x417c57490b38bfe 0x20ca82fcac50bf2) (w 0x19645eb50b59e9e 0x42e659a8c0ca16f 0x2a3a85dc1ed13f5 0x20285ecaa307e2)) (q (w 0x4c400550aba156 0x2a85fc29b1832 0xa6c85f90c1874a 0x429e1fd90a6a17f) (w 0x429e85390ad152d 0x429c14f90bf0101 0x42fe11d8ef0a15b 0x2ad2861c6211109))) (q (q (w 0x114c52590c59a72 0x36b485550c788d2 0x2a6c1f88a86a157 0x2c1d290aaa193) (w 0x2a94855c29b053e 0x2a92865ca9107e2 0x196405b8bd716f2 0x11a42758a49021a)) (q (w 0x220c57583c1078a 0x1a7485f8ad50b1e 0x220c5708aeb0fde 0x300c86587fd2026) (w 0x314a275c75f17fe 0x47424c83e116e2 0xfec54343e18fde 0x430c3fe4bd7957a))))))) (q (q (q (q (q (q (w 0x19645d450c39002 0x196440a8ba8a197 0x3c422f8a47156a 0xa6c7988e630016) (w 0x1fbc34e8a8f1546 0x135426e83fb07ea 0x2b1456f8ad315d2 0x39c452450cd9102)) (q (w 0x2a9432c829b1e62 0x1fbc34e8c3f1752 0xa6c7798f30a19f 0x433c5758a9d1a72) (w 0x3c4a868c8150b1e 0x1a745d4800b01e2 0x2b3456a829b1e62 0x1fbc40a90d11532))) (q (q (w 0x1a7432e8ba89e27 0x1fbc5668ad5147a 0xa7c6318b78a1a3 0x4342869ca9d18c7) (w 0x318c55250cfa19e 0x2dc86990cf1012 0xf041e2845d021a 0x318e7898ab50736)) (q (w 0x1ec4043855f173d 0x21640cb85bf067a 0x28fc5be88ed1312 0x27fc34d86a10fda) (w 0x32407889f9140a 0x20dc4fd800b15ba 0x195c14d82a11e62 0x2b2c56c8a9b1012)))) (q (q (q (w 0x2a22631cc6315c2 0x2f5c5488a85187e 0x13741fd83f518c6 0x30fe26784d509b6) (w 0x3cba275c4eb158d 0x2ea4505814d162a 0x202434e865718a6 0x42ac5514c638fde)) (q (w 0x430c54783f11e27 0x3022855c75f109e 0xf14867c4270192 0x42fe55e90bf0782) (w 0x2ad456f83e11e25 0x2ba485590bf1956 0x30fc56984eb1012 0xb8414490a1219a))) (q (q (w 0x404c60190a5008e 0xd7417388010c42 0x2bfa1f0c75f0ffa 0x4c404044eb90f6) (w 0xa7c6d48b790016 0xfd48568aa30536 0xf842758ac515fe 0x11c17090a10ffa)) (q (w 0xf863af835d05ce 0x28aa61fd0131445 0x2c0c50d43e187c2 0x217c1e68c529607) (w 0x1fbc34e898f16fa 0x3c4e7e986ce879b 0x22e47e9c6a110b5 0x2aca852c7f11db6))))) (q (q (q (q (w 0x39bc5248ab388d2 0x99413a8b150016 0x25ec5638a911322 0x163c34e83f507e2) (w 0x2b8456a8aeb154a 0x39c41e150ab9602 0x99413a8477215b 0x202469d50bfa14e)) (q (w 0xc345384d3b889e 0x20241e688371066 0x26244ff89850cae 0x197422789fa879b) (w 0x29bc404869d03da 0x29be56b8acb147a 0x2aea866c4a709e9 0x24bc6c750d187f6))) (q (q (w 0xe6c85650d3956a 0x429c132827508ba 0x2a641f88a84a15b 0x20dc7788f4ea1ab) (w 0x203c69c8f390872 0x29f286bc6570b1e 0x302441d88090d2a 0x3c452550d98cae)) (q (w 0x436e53e800b089e 0x436486d83cd1545 0xf0c7a780c91e46 0x21ec86b8ab50736) (w 0x3c451d43cd8b1e 0x29b41cf844f0786 0xc1286bc4db0016 0x436e3bf90d986a2)))) (q (q (q (w 0x2ec20f84230fd6 0x203c0058ab50172 0xf0c0648c09100e 0xf361e690d71de2) (w 0x3bcc57686631a75 0x2afc1e1887b0192 0x2b941fa839f0f1a 0xf3454e8a730016)) (q (w 0x431a1e6cadf0b1e 0x109c43d8f4f1b8a 0x2a8a69dc6570b1e 0x262c73750c787ea) (w 0x2b045368a3b0f1a 0x203c55a845d218e 0x2ad286bc657084e 0x2b0451d8f55215a))) (q (q (w 0x3644c490c7152e 0x20dc60489f913fe 0x9dc32b8d3b21ae 0x163c1de842704de) (w 0x114c8628a409a77 0x2a741fa8abf08d2 0xf3456f858f1a76 0x9bc13b827504ca)) (q (w 0x34ee71d8aea879b 0xe7c85f90b71475 0x2a5c005869d0fde 0x9d41328881176a) (w 0x21ec8554bb58b1e 0x9940058ac7073e 0x2ed455e4e3b84ea 0x169469d8e3b1102)))))) (q (q (q (q (q (w 0x188430783cd218e 0xf847f08a2b0bf2 0x2a1e6c75f1002 0x25e25dac5cf01ea) (w 0x2acc5374d3b8f16 0x2aec566839f10f6 0x17e430d860f0016 0x220c8614a6f9002)) (q (w 0x29be4168a6f10f2 0x2ace55d888115a9 0x1d7c5158a6f1806 0x9bc13a82651fc2) (w 0x42a2537c3cd07c2 0x28ac1e68a6f07ea 0x13cc1ad853a879b 0x28ac1e690bc94df))) (q (q (w 0x2f5e8098bd6879b 0x1a748108b87209d 0x2ba4300901315be 0x217a5c3cc0315a6) (w 0x1a748108e3b9f86 0x13cc5624f558c02 0x362c41b8481084e 0x26144c48b7d13fe)) (q (w 0x248c4bc4fc39012 0xcf43d8836d1247 0x33621b6c7ed10ae 0x26bc41986cb0f0a) (w 0xdb45058a0f166a 0x3f0c72385bf09fe 0x1fb432b880906ba 0x248e491836e86db)))) (q (q (q (w 0xee4419844b0f0a 0x2844505892f166a 0x42a663f83b89f87 0x1ec442c833b0945) (w 0x247c48e89611282 0x42a421a844b06de 0x16fc3ed84ff1f86 0x180440480df1e46)) (q (w 0x248a1b7c7ed0cae 0x20cc3c687850f16 0x1a6c1b7898913fe 0x7840f3809106da) (w 0xf2c12182b3170e 0x195c300880901be 0x300c1fd8ad315d2 0xdbe4418ac486db))) (q (q (w 0xf8c251c3a32181 0x940268ac51b5a 0x24763af82a105ca 0x318c7aa83a51a15) (w 0x9e41338adf0016 0x1fb41b68af11cca 0x18041ae891d15ee 0xfec569836f15d2)) (q (w 0x2b1213ccc03151e 0x9e4718436d89d6 0x9e654783fb06da 0x14b43a18c9916dd) (w 0x1d7c40082a105ca 0x24763ed90a88a5b 0x247e22b853b09e5 0x3f84515827907c1))))) (q (q (q (w 0x14b457b4279879a 0x248e3d787428a5b 0x415a4a0c56f0a31 0x2bf432b878d1e9e) (w 0xe645698a79110a 0x1d7c400862115d2 0x2dbe4278c0304de 0x2c5442f81431e5d)) (q (w 0x1b3c4d489ab131e 0x291c0788ff6970f 0x2c26e8b870cb2 0x2dbc4168e3115a6) (w 0x9d413287ef0d3a 0x188457485f90732 0x2dbe601875f1002 0x3c6a64ccdff15f9))) (q (q (w 0x26244d788a112fa 0x2e1c4ff8a030d3e 0xd7c1b387f31076 0x14b42c786570f1a) (w 0x137464c8ad314f2 0x2ba45b7836d09b6 0x17e41378c0306ba 0x2bc43af88010c42)) (w 0x9e48098adf04ee 0xf845158fe1079a 0x4f3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,33549388792942766262992900),(16,130868728892618215167950853),(19,7969952822022146015365),(21,66498742336053757865033852),(55,46524764840704485379734106967715774468),(60,222654191878160),(75,128451320029296518781566984),(90,124824616366432827151122451),(95,963870387829194903),(103,940927521757140248149421752349),(146,972864941223780499),(154,968378385771675807),(159,58492969240458362000006767995570003993),(160,1318510146938183532984621634609161),(162,59489240650539215899052608955766726697),(165,17614096474918247351157474233877225490),(192,9445872513898734067869),(200,693275741697817789794676277265),(214,97018510885593555963060265),(220,6491148536387841599699946125541407),(229,130869688240410236721250326),(254,104466155495574),(256,123706736386205),(258,123706736386201),(270,1008911880453062808),(273,13135149190774271000612),(279,130869835760325128897200163),(296,99517815996548),(316,92918933561393),(323,127005875314844),(344,126456052408487),(362,89464347826477860678582277),(364,70125372275003645008076965),(374,93090424327065744601137177),(438,17248010304),(439,17248821312),(440,97318390276254),(448,25692072022796068251238425),(472,38387305919409498479771664),(514,234973840362461255965449623938842395960839134672732176),(515,732891937394475107832152924165),(523,584365431650461100515561529484),(525,855787295844155546),(528,220455168622608),(586,999917878961684551),(587,93696104717478324525588505),(590,14093884494344469569567),(593,12282388612),(614,51509978314520212834361358888537817092),(629,17248559230),(669,106114550341789),(675,222658218901580),(685,12544182333624451440660),(690,129661279064764051601522700),(697,8154384221869138354346),(714,14757800630218742456338),(720,1126024166354862227),(752,56830784658965454775324308222159282201),(758,102763306745121806009704468),(762,633902377437122862257838407832),(772,968391031162069145),(773,1148541614803312800),(788,172884213530597627657034317846544015335449),(792,130857387704486),(793,124826276897697671475273754),(795,995415928669397190),(808,1139541013557887149),(809,1711436583984922653),(816,140753059455191),(818,2576175537318417996189787459264548),(819,32040076413534074370097180),(839,1135030266232471708),(841,1135036313546424476),(842,125352715067437),(851,11474127044566887727124),(855,1013430327178879174),(856,1153061707440677054),(867,765076263939606970228950638612),(892,14647192232167689969698),(909,96718751334931471333040153),(913,1062975419295498403),(935,15504023768),(951,124826092376219787239112746),(957,77380661294717442215755945),(969,4021867644610805334060),(975,139104127131748),(1006,15938536383717355175986),(1026,17181638825),(1070,1720444884026638398),(1071,103367511432038939215175702),(1079,1148524020469473449),(1086,1900759),(1091,4021768548372814381060),(1092,213862125879372),(1093,216056316706820),(1094,27202085455049552476389380),(1095,218255339962372),(1096,220459195646028),(1097,128450877253388956818538501),(1098,224852409729028),(1099,153388986351692),(1100,765084727195193116863389728804),(1101,217706389553168),(1102,3481897),(1103,309514329408723493776458547220),(1104,213858098855952),(1105,3547417),(1106,943348697684101032893089464342),(1109,3252489),(1110,3350793),(1112,3219725),(1113,3166831054731258442075770483596567635896172548),(1114,3350797),(1115,1022564164152757960321387364371),(1116,215507366297616),(1117,127243058301481241373081635),(1118,3911160153072286081028),(1119,124825206662251983023669283),(1120,224853215133712),(1121,129358678485806842428817443),(1122,129661795582611912733114394),(1123,3219733),(1125,3252503),(1127,3350807),(1130,3449113),(1132,3121433),(1133,1031430429688086701),(1134,3219739),(1135,14610226646838981910546),(1137,3350811),(1139,3416349),(1141,3514653),(1142,3547421),(1143,128452869835063674763231274),(1144,158882517467152),(1145,15385134061506068627506),(1146,15532708014095745040434),(1147,3481959),(1148,6308143859172538758806029157777430),(1149,3416379),(1150,3186983),(1155,3449129),(1156,2109509264084285687177835008262164),(1157,3547433),(1158,3219755),(1159,742796666782169733297973993489),(1161,3350827),(1163,3416365),(1164,3481901),(1165,3547437),(1166,2535529008023191664810118294568980),(1167,7121298999197237100701),(1169,1044962120431878255),(1171,2535541386515820107624435880763400),(1172,1391682112235208764),(1175,3547445),(1176,2547993),(1178,3449143),(1181,3547447),(1182,3252537),(1183,3383611),(1184,1067478470241067140),(1187,3350845),(1188,3219781),(1190,3350847),(1191,141303285129407),(1197,3547457),(1198,3219821),(1200,216061149134924),(1201,3252549),(1204,3252551),(1205,3318087),(1207,1040453574210543766),(1208,4095654622005155168302),(1209,217710416576588),(1210,532372554574119449421138993312),(1211,139101174472732),(1212,224307486343244),(1213,12617996332616766644249),(1217,1139541012484030637),(1219,93089686457301145810575380),(1220,3449173),(1221,1535796199658586172),(1223,3383639),(1225,240188780772717486579109855257),(1226,9224214310602019152016),(1229,986391133604241540),(1230,8154447272264659714180),(1234,93696104730989123407880230),(1239,3514721),(1240,93696104730989123407880214),(1242,9445602263833748283552),(1244,3416421),(1245,3449189),(1246,3121509),(1247,257522056795314166893839196185),(1249,3383655),(1250,3449191),(1251,990909029164671124),(1257,1130522268021588116),(1258,9224218816400468500634),(1259,58337607614446371710673040),(1260,8052894075868909541879441277599748),(1263,562166743273912865331638794847758214905860),(1264,7121285482900595490973),(1267,62870636635070970534658181),(1268,309521886412716319656584380466),(1269,9408695264887715545258),(1270,1148521271623344298),(1271,6936818045461833441437),(1272,66195699233428503174332548),(1273,1067470223769706644),(1274,218256615301124),(1275,71636086715060426458071173),(1277,309521885637935054162676383776),(1278,1148520721598988442),(1283,3137857),(1284,8191345281055680061594),(1322,864783497632882741),(1326,1026913077574344741),(1333,77380587498732848811556908),(1335,589317796381246938217671082141),(1366,8560302678877800636552),(1367,1908838),(1368,11843079942089057124388),(1369,1157541660788949056),(1372,103366241001619),(1409,6715425574330449731608),(1410,4095654622002202001424),(1411,3416373),(1412,75565944246598154432364701),(1413,1711436585125773371),(1414,3449141),(1415,9445872513899807908021),(1416,9445872513899808170197),(1417,3911115109376611991556),(1418,3416405),(1419,2793793),(1420,11363464596172743024660),(1421,3481957),(1422,13171245515396144840740),(1423,11400574283493642354724),(1424,16624242828372074685399044),(1425,139104127500461),(1426,1126015367510270115),(1427,97020134199069293020495908),(1428,1026915284316102803),(1429,3383607),(1430,2629943),(1431,846776246620889220),(1432,33249445000048514215288873),(1433,17181614233),(1434,3416445),(1435,3121473),(1436,1445724208050700348),(1437,2535603287145631800695834573996057),(1438,2629917),(1439,14056711752231344865312),(1440,11363757331797856657428),(1441,3514709),(1442,3121461),(1443,93091014622876103306788905),(1444,103366241173525),(1445,93091014622876103306788909),(1446,93091900251239226087456813),(1447,93089501971846011145265193),(1448,71333744647247421903184017),(1449,7859128224800969097373),(1450,1697280615260121800708),(1451,139100905906204),(1452,15237560108916392214578),(1453,11363460092572981370921),(1454,14020088513048594579485),(1455,990910679572750483),(1456,2793781),(1457,1144052858851360960),(1458,2531609),(1459,122060220833990),(1460,314470017836881977874928001072),(1461,1126024166355148978),(1462,3137879),(1464,3137847),(1465,106390158035981836896362528),(1466,100065961246871),(1467,1139534964633067698),(1468,104465887043734),(1469,96717644530288697490612249),(1470,3383679),(1471,106389051217824416216391709),(1472,8449599694789078581381),(1473,117110606307475),(1474,972895731307823254),(1475,19608080564319599263883722048095387673),(1476,15571001497),(1477,11843246596168608317472),(1478,309517654212968340239942025248),(1479,17181761765),(1480,1153061709319864508),(1481,9445872513898264363165),(1482,8302007727800892956829),(1483,972894631594459205),(1484,7896030720147173081234),(1485,9298217482222181122204),(1486,192971404951628),(1487,3911115109377417396240),(1488,19607897943394122334570776875350802452),(1489,17181630677),(1490,1004422574141300882),(1491,2548009),(1492,2576168112700238546999185020272672),(1493,2548021),(1494,14130498728526183006240),(1495,140752992379096),(1496,17181769881),(1497,1157541660923265108),(1498,66498890031626628634001540),(1499,17181745368),(1500,105564995911839),(1501,139103792013465),(1502,103366643851428),(1503,2629941),(1504,1876184),(1505,9445872513899338105005),(1506,97318120980524),(1507,103366240968851),(1508,1139516820744978580),(1509,1900633),(1510,2318615),(1511,114852565098906732856778781),(1512,1876121),(1513,12544177830023884120084),(1514,1900697),(1515,7084360465151898886169),(1516,70126110225840184721735812),(1517,1769641),(1518,1384601),(1519,103366241058979),(1520,846776247694729379),(1521,106114751733918),(1522,309521886043610277204814233612),(1523,103064320593290271475793932),(1524,6896781864114308599323804630949908),(1525,824256599149428880),(1526,12819243169),(1527,62870636635070971071570060),(1528,869295345141883030),(1529,106115691405456),(1530,299484376366985252406441711015806212939812),(1531,2109620692288900960889202582781972),(1532,9445881521099196866743),(1533,100616656674966),(1534,1044961022799683748),(1535,16980443329),(1536,1900757),(1537,1745065),(1538,1607853794636169308),(1539,126035128817739415976878100),(1540,309521885637908029815931764756),(1541,1711436584052031547),(1542,14020097521898190503981),(1543,1040450275608510614),(1544,17114603689),(1545,1153061709319864540),(1546,1139510223473844388),(1547,1153060609606656197),(1548,1148518522240098454),(1549,11843079942089057009684),(1550,160950341060667708600922406932),(1551,139100369035427),(1552,1139510223138218132),(1553,16980312257),(1554,19647221536769141228437524),(1555,75564800543957035869487248),(1556,12550824068),(1557,12580949703387970306068),(1558,1135001668459929653),(1559,71333560175304735051776163),(1560,309504656932187859875285696532),(1561,9297843596031196307480),(1562,140204712984792),(1563,11400484201054459166740),(1564,7010587004609315938448),(1565,106115422937238),(1566,309514329519480519412582621209),(1567,92918933798936),(1568,1062976521022226637),(1569,9445746396616225038496),(1570,1900769),(1571,1843369),(1572,7859033637662579933320),(1573,17181253785),(1574,1148520721599053974),(1575,9445872513898734117021),(1576,75564800543957035869528208),(1577,14093884496543493054526),(1578,9335025397028340605081),(1579,75564800543957036674867354),(1580,9445881521098324631742),(1581,9408979025751650787518),(1582,140200551866512),(1583,103366375415956),(1584,9298167914030587977789),(1585,2576175533993281633381657048719385),(1586,1148557009979408572),(1587,9224218816401341014189),(1588,9224227823600461521050),(1589,8301827554674377588872),(1590,1040453574143393942),(1591,1148557009039663292),(1592,90678180498030495371919372),(1593,1062977070778040533),(1594,75564800543959785789448349),(1595,539803519355835673499787436195),(1596,1711436584052031539),(1597,11437553315291949621270),(1598,14056711752231344799776),(1599,93394131665628081068408852),(1600,304564685462062108636824903716),(1601,1720444882952634419),(1602,94905362591999278646181930),(1603,139653010940059),(1604,11806208975238510813193),(1605,999917878962176023),(1606,1711437685778645052),(1607,25993897523213369436422148),(1608,8707854109071897624645),(1609,11363487115820214427684),(1610,131403519107230),(1611,972894631594500229),(1612,17248010364),(1613,20771662143154411802909165180265357353),(1614,96718751334932021089067056),(1615,127008962683044),(1616,9445872513898734166197),(1617,97318457319582),(1618,122607426191521),(1619,1044961018974093445),(1620,38083487868852574695440400),(1621,106115422920868),(1622,995382389537726610),(1623,121506639339669),(1624,1153060606989271211),(1625,93091900048575593386975268),(1626,9224241334949502181530),(1627,93090424327065744601022489),(1628,20771662155535323353028477366464487449),(1629,41542959220268933917647492475379703954),(1630,470474041341850409802881228946),(1631,732891636823294734149783724068),(1632,1711436585126092860),(1633,940942028867007175288410308644),(1634,37782916652443498103365680),(1635,93695551328666912121307177),(1636,1783495275789672464),(1637,70126220964853070328823970),(1638,968374537145335961),(1639,9335110950025413558412),(1640,2629913),(1641,249116269694046165095769964840158396358676),(1642,1044961022799282309),(1643,3514649),(1644,477431043960963088),(1645,1130524467179200717),(1646,93696104717478324525719593),(1647,71334187369106840803901597),(1648,96716463925155532466659369),(1649,65968943141577586249488661372184240146),(1650,855784546461098147),(1651,102761941677051505598177305),(1652,968378385771675801),(1653,17181712537),(1654,17181745377),(1655,17181630617),(1656,17181745321),(1657,16980385945),(1658,2097305),(1659,2097367),(1660,1008892082800304153),(1661,16980598910),(1662,693275741587177865995402526740),(1663,77682892722613246647263385),(1664,267426182051991750787713015844),(1665,2793753),(1666,96716463925155532466528281),(1667,118209782268051),(1668,1157564759190519904),(1670,8449455562006669402260),(1671,2109531549120834369277268628602888),(1672,864791187838902313),(1673,139105067114701),(1674,13134568225872584024105),(1675,1040435979809603753),(1676,364833354346119184),(1677,16980386008),(1678,2097377),(1679,71334187369105191335133341),(1680,17181761752),(1681,97020097332607142351749161),(1682,959370086871089309),(1683,93392766444406249623814152),(1684,125908847075538),(1685,15347983837391013478432),(1686,17181712597),(1687,15101239489),(1688,106114751766686),(1689,1031448572636504228),(1690,93694961032856553415655449),(1691,17181712599),(1692,37782178872765186853543961),(1693,15053106174030913511514),(1694,6896781864114308599321605406228500),(1695,11363446581224343371796),(1696,93091014604861155041419284),(1697,16624427273292065200537604),(1698,12544339963460102823956),(1699,1026915276597567525),(1700,97019507036796783646097433),(1701,222855200083420924066255790098),(1702,102763306790159455309414420),(1703,108864805871769),(1704,842272648067317917),(1705,14056905430107817787428),(1706,309517654655852345188011106340),(1707,869294244891959444),(1708,1967621539120760303886273182072840),(1709,8449581680388623147161),(1710,1711436585125814331),(1711,65289853454974268908798100),(1712,1711436584052023349),(1713,8670839012738215633050),(1714,9335025395928627650708),(1715,93696104703966975753502742),(1716,11363487115820214427668),(1717,1785000614852978297614542898888712),(1718,1785012995462407642489164067422216),(1719,842272647731773588),(1720,240186059693377558900690329608),(1721,11474167581912007639072),(1722,1764730586463366491866564160389145),(1723,14020088513049399885853),(1724,14020088499303021502493),(1725,309512818362206001126114238489),(1726,1866199586675567109017255218135060),(1727,999917329072144534),(1728,9445602264933595455657),(1729,1144031965311123575),(1730,1144040761404145783),(1731,76775054659769704774033558),(1732,767558489956262898957153607727),(1733,14093884498194169839678),(1734,1891580571160510556),(1735,11363757331797655191572),(1736,1044931881915957393),(1737,68311208692245968312369315),(1738,56826413396899792099238028),(1739,131403183644834),(1740,972895731105652759),(1741,37783433251347905049411613),(1742,294657537890781437827324747796),(1743,103367511405016791560798230),(1744,12544321949061593341972),(1745,12544339963460102824004),(1746,940937193163656650380506857532),(1747,7969961814378463568008),(1748,140200551833744),(1749,93089501971847110858219561),(1750,106115691372688),(1751,7969961814378463568020),(1752,12544200349672563974164),(1753,8191327264458147045523),(1754,107598235323379625314517013),(1755,972861642219094025),(1756,56825896815999337094086801),(1757,8154447273364238590130),(1758,93695551328666912121331753),(1759,9298226489421435977940),(1760,38385793115237226436100116),(1761,93998336303003415255498774),(1762,1711437685778513980),(1763,9445881521098995851454),(1764,1144019321196298385),(1765,38387305910397901178519568),(1766,5071142200200959281524266887250066),(1767,9445881513952169935035),(1768,125347882672165),(1769,8412471985915394564120),(1770,8670825501388973645981),(1771,8670825501939333521581),(1772,8670825501389309190301),(1773,309521885453440587979123294228),(1774,1153061707172241598),(1775,9445881515048862974135),(1776,1891580571160379452),(1777,8670825501939333480618),(1778,9224227824150619988131),(1779,16118613614656640422439148404890386453),(1780,864791195288018997),(1781,968378385771675795),(1782,7221300422609028972433430093930532),(1783,119997251061348118198296596),(1784,1148548761762881719),(1785,153384959328272),(1786,41875428478496223708585407790711931013),(1787,1071984270166999255),(1788,940937193163656650380506791956),(1789,108203214782563847118823462),(1790,77380661308244735986876576),(1791,17249050750),(1792,267426182051991750787713048617),(1793,7121298999746791547040),(1794,7121285486199130292377),(1795,77077323026176458423263392),(1796,9408965507256858501290),(1797,71333523232275341860118673),(1798,1130524467246309524),(1799,56523776100114064710279313),(1800,117659959255191),(1801,703187724824920070567139426324),(1802,9408897951063156211910),(1803,1022569604466520189188582965283),(1804,93696436772382450179784742),(1805,17181745367),(1806,17181769943),(1807,71637451769616633211142276),(1808,66497856869815823421767813),(1809,17181761751),(1810,797232803100295327),(1811,1318505193968989868863704763990036),(1812,139105067155660),(1813,846776247694762147),(1814,103366241132707),(1815,17249050688),(1816,17247993920),(1817,12544200349672429223955),(1818,146090526637718666236546646020),(1819,17181761749),(1820,13208332683067693391913),(1821,103065279977135281921499158),(1822,886400735277397602011667947561),(1823,465557790725608767023908500180846883782681),(1824,767561209928672056132652630020),(1825,8523368657784785109128),(1826,846776247358996612),(1827,12544222869320035377172),(1828,520003631430186734462977430347086695710736),(1829,1153060051394281558),(1830,459406197741830160),(1831,1139541013557887076),(1832,7822230224806176006290),(1833,963857191877664917),(1834,1892568),(1835,1892567),(1836,1837526928593756245),(1837,2097381),(1838,13134969046789176180772),(1839,139652540383318),(1840,9371999959316109738182),(1841,103366375415972),(1842,1876183),(1843,954852741670437013),(1844,129757876101284),(1845,14093884482798926413883),(1846,1035932928931324066),(1847,12544222866021097381913),(1848,815240603533222020),(1849,1035923583082487973),(1850,2810137),(1851,19608080549462807413684070300912893960),(1852,19608080564318087995829644182501376020),(1853,2941237),(1854,15827743316089871466528),(1855,7896030720147173081237),(1856,131407546204334),(1857,107598382910851810972770345),(1858,14093884482798926438459),(1859,139104127590618),(1860,12986944728738331500553),(1861,869298093987987519),(1862,17181761761),(1863,815243352849227925),(1864,6936791021115088871581),(1865,6936791021115491524765),(1866,9297983240055506313275),(1867,1892577),(1868,314462462050495873444479238169),(1869,2576106206328656323490112312909844),(1870,846776247359012997),(1871,846776247359086725),(1872,21103462037286547594430476937372811284),(1873,1044962122310926447),(1874,562205623273948927328412147479558953918485),(1875,56494218279722428050601527701877686276),(1876,688333048816540419273290604562),(1877,93090424349585392206782489),(1878,12544213862120780636180),(1879,693275137234948523123475161108),(1880,9335178527112722612397),(1881,96716463916148333211934761),(1882,96716463916148333211803673),(1883,129660541032845124864999432),(1884,285875021662148324145732258631086437145684776518369296),(1885,106389051208817216424812576),(1886,37480611550193828399513628),(1887,973123633484091255527666499604),(1888,1139514621720625180),(1889,12544182333624384331796),(1890,106389051217826065685323808),(1891,115457101795695838296940591),(1892,96718751334931471333171241),(1893,815240603533222034),(1894,99516675235989),(1895,462804624196584107091685449404726368239636),(1896,4787228088293573738037510095003805),(1897,96717644530288698296041501),(1898,96717644530288698228932637),(1899,693273020766173429488393814033),(1900,13134568226422339739683),(1901,1765480877145907216),(1902,972865490711134341),(1903,96717644530288698296041497),(1904,864790092890742843),(1905,12544182333623511490579),(1906,1148524020133961894),(1907,123322977940653436698058772),(1908,125909316288644),(1909,14610114065644726239257),(1910,855784546461065379),(1911,1148542164492017842),(1912,99517816127620),(1913,8264956585624875040796),(1914,777463219196383572383053897751),(1915,1148524020133937302),(1916,693275741697817797491660365832),(1917,103915996815404),(1918,103915995889692),(1919,96716463916146682937679889),(1920,115457101795695841316945967),(1921,14499379555258429751300),(1922,103366241058973),(1923,1071984270166646947),(1924,164380075606032),(1925,96718751334932021089001513),(1926,3726688208735562776580),(1927,1711436583582261277),(1928,126035018231857714397929491),(1929,240188780772721990180549165076),(1930,1765472083938951214),(1931,9445881489759290106016),(1932,13134563722822712401961),(1934,8486317514509389709340),(1935,14056833363716612964420),(1936,309521886043776930733535469588),(1937,102763306790157805840179220),(1938,100617462063261),(1939,37782326446705131743682585),(1940,128105185067060),(1941,17114661057),(1942,38386973832960382882734105),(1943,12544200349122673451028),(1944,100617461989524),(1945,6678523090535292575891),(1946,17114636513),(1947,55012803243485373355442204),(1948,56826192017950459277180956),(1949,8449455562005795930140),(1950,5152177735525100379534804260659225),(1951,232759024658453856363122933785),(1952,1876193),(1953,3501383072076922298810711849723603158101622802),(1954,3501383072076922298810711849723603158101622807),(1955,103064173001319434529439752),(1956,107598382910851808959569961),(1957,70126220951332925597876386),(1958,869295345544437908),(1960,107599010100150317097525289),(1961,1391681010508718133),(1963,38386973832960382815510553),(1964,14093884496544365551703),(1965,2535568626940742303696545309433897),(1966,309521885896220999688657412137),(1967,103366241132701),(1968,102262970523709),(1969,2892057),(1970,7121294495048188510236),(1971,1022435876964696212),(1972,8560320693277451124884),(1973,216057726263300),(1974,26295833830209098598187012),(1975,100617462005910),(1976,693273020434064477219677478917),(1977,583960435153454624953173952919534204821524),(1978,477431044296507463),(1979,3166831054731319291781066349023288816226664452),(1980,1785062519713071088108513899126789),(1981,7822162666963474751634),(1982,102816485318825),(1983,767561212105432901075004203030),(1984,128654404575399),(1985,9224227824150619857043),(1986,93091014604860055328292869),(1987,1785062519713071088108514704564229),(1988,7261360160768925170637043908493316),(1989,1153061709118038183),(1990,7084387494448861806653),(1991,1445724208050831420),(1992,4381525415372725074774249677324420),(1993,96717644530288698296041503),(1994,96717644530287598515970079),(1995,5071142201107727433211534411808914),(1996,17114833112),(1997,1031443076219551892),(1998,117112082825364),(1999,9335047915574220202132),(2000,2097365),(2001,120960574849172),(2002,69519986951416057980797078),(2003,1148557009979556030),(2004,17114833128),(2005,11474167581911739138080),(2006,8707908163813372436644),(2007,693275741697817783197606526996),(2008,1148557008368713906),(2009,19608019702233996458672799008914849812),(2010,2072801),(2011,11400637341584805478450),(2012,15287907014046245941536782288240689172),(2013,2393534801778139690219925116493846),(2014,2793783),(2015,2810165),(2016,250093207596888775321025060889),(2018,990910129816969369),(2019,19607897928538539447156311339269521416),(2020,1139516820879220884),(2021,9445602263832808628369),(2022,633902378359541138984489672897),(2023,16980123801),(2024,16980287681),(2025,115457101795695840645857311),(2026,93091014622876103441031209),(2027,1967554682499883196104937161564180),(2028,1967604201008148976026905007751197),(2029,3689691126249023488004),(2030,127005875265686),(2031,240186664894157130813262962713),(2032,2097321),(2033,574474002033319326497803395237),(2034,65289927305006456155340949),(2035,13134568224771864559652),(2036,990910679573217413),(2037,9335038908376978964628),(2038,1126029114962755762),(2039,846776247694631065),(2040,4686026979260921790480),(2041,990910679707459780),(2042,103367511432038939215175750),(2043,1139510223473713300),(2044,22971287808256118655918084),(2045,15436816583),(2046,12581116359116990382112),(2047,1139510223473844393),(2048,9445602264933595455646),(2049,96718677547956825762431021),(2050,972865490711134353),(2051,869295345544568996),(2052,17114529985),(2053,240189082819596848264777154576),(2054,3712129136497344493447508459798620),(2055,42207370399023160308160747108633559190),(2056,11843363671064806072356),(2057,1761449),(2058,518626220704634439968206028292634708221972),(2059,954846687443263509),(2060,990909029164490905),(2061,120960574963860),(2062,124807321936038),(2063,15237582630764162039870),(2064,841837009224986258994436153369),(2065,38387305887873854989656080),(2066,855784545655709849),(2067,77378373745326065938866333),(2068,51176494920960784571348086944098811908),(2069,1787958192546979861),(2070,983017480879049241066123591705),(2071,140202028310681),(2072,96717644530287598515855377),(2073,53171270007002193249720189475449397296),(2074,1072091739731173935371474346025),(2075,119697676230361338300080188),(2076,7121267468501817540761),(2077,1711436584387829820),(2078,15369699497),(2079,8117540287062857719961),(2080,38388006922689403123310633),(2081,973114566983012863045458378756),(2082,309517049787042101860742971408),(2083,1769961385082691605),(2084,17114661089),(2085,76775054655265005635027096),(2086,860287595661549730),(2087,106390084249006641368006681),(2088,106390084249006641368277017),(2089,42706013458937791491478316401236033688),(2090,4605397923188855354481224257171939338926571558),(2092,1004402782663532690),(2093,3456996641631095966555654758990648349246537748),(2094,1769983380147675229),(2095,1044952767267340313),(2096,17114603736),(2097,115758226189219107797663769),(2098,1607854894349123644),(2099,14757962764753532796958),(2100,38085074455495893823619102),(2101,96717644530287598515912729),(2102,1711436585058664493),(2103,120960709206164),(2104,96768365985928),(2105,14647169687227289714692),(2106,7221300421399992323735570958688292),(2107,93089501971846011145134099),(2108,108203214755541699262816303),(2109,980554900165229994935591510048),(2110,7969817686545936883848),(2111,1711436585059000380),(2112,93091014604860054724354067),(2113,940937193163728710173769506836),(2114,125906699329699),(2115,8338788606713825362083),(2116,138004414431419),(2117,97318457319579),(2118,15503917225),(2119,96716463925156082021040153),(2120,14020097521897922068509),(2121,1135012663307706397),(2122,309521885637935051961773850653),(2123,314474552489441284033251377181),(2124,38388006895680451890389021),(2125,963855542610223250),(2126,3501339510450322988990719994783458211827695632),(2127,1044931881915941009),(2128,96768365985937),(2129,96768365985945),(2130,970660447901533819813868453904),(2131,7084369478402896764953),(2132,2535529008023191561223478373023764),(2135,1008923978503487577),(2136,1008923970248548377),(2137,117654254460953),(2138,2832457368278046086533887611384311168992190489),(2140,15385156583352697323565),(2141,2535603287145963963700644935868441),(2142,100067638190105),(2145,139654890062016),(2147,100059920670745),(2148,7896026217641687851033),(2149,21103969179240354176999307638296805405),(2150,9445602263834016800944),(2151,467986371948889899762774106197),(2152,7822284224564619026457),(2153,15975718106086196412436),(2154,7822239241346715426841),(2156,1053947327709274274),(2157,1022422130317680802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478316,get4 s2478316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b7a1e6d0131535 0x195c5c343e1a026 0x433c73144db8bfe 0x303226ec5fb1e62) (w 0x7dc26d452d888a 0x20b4622888496df 0x342e42784cf0ebe 0xf0c738c2751ce1)) (q (w 0x2ad414d845d1cc6 0xe64240848907c6 0x13f416c8e629e37 0x2ad41f38bd308ba) (w 0x44c0a1851b0af2 0x217c2ef86d31d0a 0x26344cb89b31422 0x7dc34e87ef0ebe))) (q (q (w 0x39c20a1c3990b1e 0x109c73183c304ca 0x3c6c0a1895b09ca 0x1fbc5c386591492) (w 0x2a941cc81f70d3a 0x432a0a1c27907ea 0x2ad452388150912 0x2e1a16cc45f08ee)) (q (w 0x2c0788a470cb2 0x398c1e1826504ea 0x50c551839905b2 0x1fbc2fc861b15a6) (w 0x2ba40fb83e10d3a 0x342c3af83f5188a 0x50e515875f1002 0x37427f869f1ff1)))) (q (q (q (w 0x413c36a833f0112 0xc4c7918e6f0b6e 0x26244d784e50632 0x27fc501895b1236) (w 0x1e34222883b140a 0x426c6cb89fc8113 0x2de41f180b70536 0x1a5c25e8df11efa)) (q (w 0x1f244078b6f156a 0xb661cc84dd1e62 0x9bc578808914f1 0x195c16c824304ee) (w 0x42bc56981f70b1e 0x21e45518c0315d2 0x32645158aff07ea 0xf8480982790286))) (q (q (w 0x50e32b90b48113 0x11a432490bb148d 0x2e0c2cd85cf084e 0x50c569861b01ea) (w 0x2bc453c839f0f1a 0x9d413b826f0016 0x2ba434e880904ca 0x213c718882d110a)) (q (w 0x404c82f836f06da 0x126455141438ebe 0x300c5698c6309ba 0x417c0a18cab156a) (w 0x404c3af8a2b110a 0x2024416884f07c2 0xdbc574836d1c62 0x38ec6a640898112))))) (q (q (q (q (w 0x163c26d814d028e 0x51e6018ad28287 0x1ff20a6c6491091 0x3cda044c75f0112) (w 0x2ae41e083c304ca 0x9d41e44279946e 0xe740058f3705b3 0x28dc23b8ab904f2)) (q (w 0xe6c22f841e84f3 0x3c452144db9042 0x12245d644dd8016 0x109c22f8ab51d0a) (w 0x2dbe6238aec8d3f 0x2e1e06c86631bb5 0x364331898b0b71 0x2eb622e83c29317))) (q (q (w 0xf0401782651e71 0x31161cd8f7d0786 0x50a631cbff1549 0x40c16c41438d3a) (w 0x2f861ce8be085b3 0x342e55c82d90016 0x38ee13282750015 0x3d820a1c7ef0285)) (q (w 0x3bc2738c427177a 0xf241e1826504ea 0x7c432c8f129de3 0x3c6e2b5858a9e27) (w 0x1fb424887b510b1 0x7546b183049e9f 0xddc1be808113ae 0xf8c14f829b123e)))) (q (q (q (w 0xe84253845707ca 0x247e6238ae88537 0x358e06f86572151 0x10d406f8c0915bd) (w 0x43445424f55951e 0x415e05e909a9f87 0x2bf282fc14315bd 0x2b4a84dc75f17fe)) (q (w 0x300c515909b20be 0x1f6c6b1505f923e 0x42842268b870486 0x2a3c14d8081148e) (w 0xe8425383e3053e 0xdf40404b87a136 0x2e1c56950a1853e 0x22482f81352142))) (q (q (w 0xf8c601891f1456 0x2f2c55a83a1094e 0xe246b14b878ebe 0x404c7aa4bcb8c02) (w 0x2e1c84d81470c02 0x2e1e48f8a2b0112 0x2f5e300814317ad 0x2f5c54783fb1c61)) (q (w 0x247648e8dda97af 0x2e1c6018bd71f85 0x224515891f1fc2 0x50e2ff8142970f) (w 0x1d7c0a18bff1521 0x2f5c6018a8497af 0x429c48f90132192 0x2f5e5158089170e)))))) (q (q (q (q (q (w 0x300c86a814318c5 0xfc41e683f10ebe 0x247c5c390a717ae 0x1ff21e6ca2b0112) (w 0xfec48fc75f1c62 0xf3651583cd1012 0xf34044c089151d 0xbce179876e879b)) (q (w 0xfec1e6836d1fc1 0x174a044c0891456 0x33921e6c59b016e 0x3c41e2476f8746) (w 0x2cd46d24b87873e 0x77c35e4bd7962a 0x112c12e83b898c7 0x211c23b868c99cb))) (q (q (w 0x152c2a68771108a 0x21b443483590f86 0x12d429d4d639036 0x13726d2c4fb09ea) (w 0x287a7aaca430206 0x40da581d0a71606 0x5fc0d94fc3a0fe 0x4cc2fb505f88c2)) (q (w 0x42e450545f78b3e 0xfc41fe8a50a137 0x29fc1fb8a4ea143 0xdd429d50a7a142) (w 0x429a1bac4f509ee 0x11bc6c050a98112 0x42ae09e80889b03 0x42b623886891099)))) (q (q (q (w 0x32d485ad05707c9 0x2a85bc4590742 0x12e41f150b9816e 0x42da85dc3a1053e) (w 0x329a85bc4a71042 0x1a6c7ba4ca78eba 0xe841f14f758d3a 0xdf484f50bf894e)) (q (w 0x27c486c842286fb 0xea400480050a9a 0x1a7479f4187830e 0x77c31e86be93e3) (w 0x10940ea8f96a13f 0x1b8c10786929f2f 0x83e3e185890dd2 0x35ea349c95509cd))) (q (q (w 0x34d2860c6570882 0x18048604fbd9f7a 0x12409d816aa183 0x2d1441d413b80f6) (w 0x43263c1883aa18b 0x2a865c283078d 0x33440a950cf84d2 0x43564de8838a1a3)) (q (w 0x326e40784831935 0x3c0a6b9cd731349 0x3c0e1da83b301c2 0x3ebe08e85ff1f5d) (w 0x221a86bc79b108d 0x420438a871301b6 0x24cc58389b91a82 0xa141c3822507ba))))) (q (q (q (q (w 0xfdc57a82431526 0xbfc211428594ca 0x2e5e0648b96a1b3 0xf1286ec9b70e29) (w 0x26da86fc0fd04ea 0x18d436150e196b2 0x3ee63318fb8a1c7 0x34d4872c93b0fb9)) (q (w 0x37c35383dca1cf 0x8e415646a7870e 0x31ae0348c6aa1d3 0x2a875c1f91135) (w 0x6d40d7806d02fe 0x20a484450ed88c2 0x38563808e14a113 0x29e2704c8231c11))) (q (q (w 0xdbc574479f8f3e 0x314603d8c50a1df 0x3a52878cb2314f1 0x11b45a84e95885e) (w 0x310637d8c4096a3 0x3cca319c8130c65 0x3d847c64f33873e 0x61e41581869f1b)) (q (w 0x22da709c4471c25 0xe5470b48b78726 0x3b5e1ff8ed69c2f 0x34da77fc3ff1dfd) (w 0xfbc6a04d3790f2 0x408630090209a83 0x35e2665c7511995 0xff48404d798876)))) (q (q (q (w 0x31de1d38c76a103 0x3a6a4ebc45713ad 0xacc0154e9b87ea 0x3a661fd8e98a1e7) (w 0x302287ac87b1e2d 0xfc43534c098bf6 0x3a861fa8ea08d4f 0x3de2768c4731da1)) (q (w 0x1fd40a24f7981ce 0x17863fb85e0828b 0x409a5d0c3f11741 0x15347e6502788da) (w 0x326e1f98c9a9f9b 0x4fa016c02d1be9 0x10fc7ec413f8bf6 0x5060a481409beb))) (q (q (w 0x13320a4c3fb1fad 0xfdc67144cd87ee 0x3e263eb8f8899c7 0x1eb27ebc3f720b5) (w 0x34623d3c7a70a96 0x1b3c36580930aa6 0x314c1a3885f038a 0x26242db8a03135e)) (q (w 0x163c3f7869d13fe 0x2df47ac85fb131e 0x195c404883713f2 0x208c412854e8127) (w 0x22de06688b68f5b 0x3f5268cc3fb1d55 0xfc47ef4eab87de 0x3eee1f88fba9fab))))))) (q (q (q (q (q (q (w 0xb27e6c8251f99 0x11047ad402d8a2a 0x3ee606c8fb89eb7 0x3d9a107c07d041d) (w 0x31ce639850d0c3a 0x282238ec7e50e39 0x1ddc2124f678306 0x17ec6be4fd99052)) (q (w 0x3f7e32c80e50b1e 0x3a8a82dc1830365 0x39ec3954ea38512 0x1bbc3fa82911a82) (w 0x3dfe3f88f7e9cf7 0x39ea87bc93b1381 0x98c6c94e7b8e92 0x331a6c9c3a70e06))) (q (q (w 0x24ec50690f99906 0x1d2439589cb138a 0x271637787f10522 0x120c43688271569) (w 0x9ec00550fb8902 0xf6a87fc26921fb 0x23c40fd49319262 0x954123888e83f7)) (q (w 0x2eb607c8bac91e3 0x44063c5865b1075 0x2542816c4412059 0x2a7a881cedf203e) (w 0x48a882caf5091e 0xb5a883c421119a 0x167c6d9470d8e1a 0x83403281b49b67)))) (q (q (q (w 0x378e3bb8de2a213 0x442e4158183083d 0x34f24eac82913a9 0x2cd4841510d962a) (w 0x1f9c3c05083962a 0x444603c89e2a21f 0x444e0fa803b02ad 0x215e42d834710ad)) (q (w 0x2f9288ac06d0669 0x33925f2c78d04a6 0xc0c4ea51178712 0x446e3f3841ca233) (w 0x3cda793c6571e4d 0x44761e483c1073a 0x212288fc60f0b45 0x106a890c68119f6))) (q (q (w 0x220442451238952 0x27ae25689eaa24b 0x16e2719c0cd1c65 0x30a462b512781be) (w 0x315e23081831056 0x27d2894cb650775 0x1a0c2a740e181c2 0x2e6a896c6712257)) (q (w 0xe6c1e14b9b8a96 0x2cd463c83b4a25f 0x126470c5131960e 0x2a9c43c8a9ca267) (w 0x2b2443c8abea26b 0x44de3e48834957f 0x212289cc87914f9 0x206c89dc8470ae2))))) (q (q (q (q (w 0x2efc755513d90e6 0x307289fc3f309c2 0x275a8a0c0d703d6 0x8c411c82a51c1e) (w 0x142434285cc854b 0x17340d185d093af 0x45164f084caa287 0x43de1c390f7198d)) (q (w 0x2a9457c83ef0e32 0x2bda38cca9115e6 0x298457891478e92 0x45161a59144a293) (w 0x2a7c57790411581 0x11043144a8b9516 0x1c1441487ea8c53 0x315c1d389d70a9e))) (q (q (w 0x1e842a7514b800e 0x2d4e1348b52a29b 0x12e41188e0f0101 0xe9c00489ef1732) (w 0x212a707c2fd08c2 0x118441086871646 0x440a8a7c00718ae 0x28ac547869d0882)) (q (w 0x1e02881c7f315fe 0x132c84383590652 0x275441481d7132a 0x153c5f98c5d0e0a) (w 0x11841d3807100d2 0xca617e800718ae 0x45328a8c3871a69 0x181c8a5514d8f32)))) (q (q (q (w 0x202462951538b2e 0x20404f816ca2ab 0x455e0eb8bed0696 0x2ccc4f684a71109) (w 0xe1c6aa8a9ea2b3 0x20ec502892f0766 0x4534199515b8882 0x17040da515d84d6)) (q (w 0x148c29c85c18b8a 0x27c0538c010ea6 0x421c5f685c58102 0x108c0eb91530656) (w 0xbf43f0841d0652 0x186c8a587e5074e 0x1d4c291515f88c2 0x171229cc5410a72))) (q (q (w 0x150630d8bed0696 0x1716295873f0a45 0x458657b90411545 0x458457e5163951e) (w 0x18a450a516595fe 0x45945318a6514a2 0x40641b78b03151e 0x2b7c362867b0dce)) (q (w 0x317478d89950d86 0x120430d85a517e6 0x2a346a08aa08c53 0x345457846e795de) (w 0x6d406486e7151e 0x26e459a88330c92 0x314c5088a0b125e 0x1b9e56f8ae91012)))))) (q (q (q (q (q (w 0xa44377811d0509 0x2b8c5178afb0fee 0x2bf2142caa715ea 0x1b9e53082850dce) (w 0x11043f990351381 0x2b145788aa31a2a 0x2bf457b8a8f15be 0x1b9c2568c5d94c2)) (q (w 0x12042d28e111892 0x2b148818af69893 0x383a881cafd15d2 0x18a46358c4922b2) (w 0x171429e87450e8e 0x14e42b5854f0ee2 0x315c8ae8b53229e 0x8c43f28c03000e))) (q (q (w 0x1504198878322be 0x17048a9842303ae 0xbf43f0841d0652 0x118430d914b074e) (w 0x2a3c8b08ac48b8b 0x456457e8c4995fe 0x18a2635c4812206 0x19ec37246298142)) (q (w 0x31ae6358adea207 0x129c5f9804b0dcd 0x1e0c24085a518d6 0x18a436191032292) (w 0x150419885c10b8a 0xca48ae8c0322be 0x118420e842303ae 0x454c8a587e105fa)))) (q (q (q (w 0x315c1d38b53229e 0x286a373c61b000e 0x429c0258a1907de 0x1ffc44284a717e6) (w 0x18a436191030dce 0x150419885c10b8a 0x108c0eb83291806 0x1f8417e8461083a)) (q (w 0x2d4c8a791532296 0x186c0038c57074e 0x31722e0cc0314c2 0x453c2e084ad097a) (w 0x315c8ae848116a6 0xcc43c18c03000e 0x454c21181d70a82 0x452c3f0841d0652))) (q (q (w 0xbf41d384610c36 0x38dc4a7873e8b83 0x3d6c54745c58ea6 0x298438c82851516) (w 0x2214105836f1c1e 0x1e0c12184810b4a 0x1c62b915d2292 0x6740cc85d509fa)) (q (w 0xcc42e285c109de 0x454c21181d70a82 0xca4601915f0462 0x452c3f0841d0fca) (w 0x453c17e84610c36 0x2bc2142c3a716a6 0x1c645478ac51eb6 0x13bc14284bd14c2))))) (q (q (q (q (w 0x1e0c1218481229e 0x1c62b915d2292 0x175427e8b531806 0x17142e0819d0332) (w 0x454c0eb85410662 0x10748af82310652 0x452c3f084230fca 0x11841d382fd0c36)) (q (w 0x2e4a0cec61b0ffe 0x1a142bb42859042 0x29846e88a8e86df 0x17061b88d948a83) (w 0x31da14ec29d1b25 0x315c23080710652 0x2ce42704329800e 0x2a3c57f84411012))) (q (q (w 0x32fc5d38dbc8b8b 0x1b9e3078e428c53 0x1f1c38cc7eb0b46 0x153c3c0884710ca) (w 0x457400486890a32 0x8dc0ce800718ae 0xd2c1c180a7013e 0xccc13183a7083a)) (q (w 0xca419889e11042 0x2084425846105fa 0xd343e24a8b88c2 0x2d4e6cc885a869b) (w 0x178a545ca8b15f9 0x6c22f1c58f023a 0x2c8c57e4b938ae2 0x2a2e0038c571516)))) (q (q (q (w 0x44fa2f1c5fd0bc5 0x2a8c57f8441091e 0x29fa62eca8f158a 0x2a0e6888a8307e6) (w 0x153c63b8e092289 0x1184198800718ae 0x44fa635c2fd0652 0x1104413841d0902)) (q (w 0x2a3c5628aa318ba 0xd741348a8b074e 0xca4230833113c2 0x1d4c7834c5d85fa) (w 0x13845b48ab09a23 0x1ebc1a68dd70902 0x2bfc22083f91a22 0x27b41ae8a8f158a))) (q (q (w 0x1fbc543434d85fa 0x27841a68c5c96d3 0x9a41218a8b0662 0xd3623082fd0652) (w 0x317685f87532185 0x1ba688c6211c0d 0x3cf48418a9b11a6 0x2d940a9406f8cae)) (q (w 0x37c1f7811d1a82 0x2b3454e8a2515b2 0x2d968578ae514b6 0x37c493803900dd) (w 0x1be51583fd15a6 0x295c50a8f3d14b1 0x42bc5478b6500de 0x24bc4c48d3c80df)))))))) (q (q (q (q (q (q (q (w 0x18044198a0513fe 0x1ba5b2c0df0cae 0x201c373905707d6 0xcdc2548de50836) (w 0x14ec1068f1b00a2 0x8940f082110412 0xa941d389eb1516 0x67419889410f06)) (q (w 0xcac134824322ba 0xbf44f0829d0652 0x1be230800718ae 0x13ec279894f0c61) (w 0x278419882a50e06 0x1bc17e84610652 0xa9615383e280df 0x27b4545882d18b9))) (q (q (w 0x18c623082fd054e 0x2cac59a913707b1 0xa24270895112a6 0x1b9e195824106ba) (w 0x2b124a7c29d14c1 0xd341994c5d80de 0xd3619482fd08c2 0x2c3458d89ff1985)) (q (w 0x16d454c4cc39256 0x3d6c6618eab0776 0x2bfa6c9c44122b6 0x323432b8ae92092) (w 0x3aac58689ff1076 0x364c3a38ad31546 0x3174220834d0f06 0x18c414e8de9129e)))) (q (q (q (w 0x45740ce8a8b00de 0xbf40038c570652 0x209c6f2434d88c2 0x2bc262ec481220a) (w 0xbf4194915d069a 0xd36230800718ae 0x11041c38c5d0dcd 0xccc5608a9f0f06)) (q (w 0x253c1a6824304ae 0xca48ae83a71bd2 0x11840038c5705fa 0x1bc14e87031516) (w 0xd241c1429d8c62 0xf5a1a6c32b0482 0x254a1ebc3df0f9e 0xf7e5bd86012106))) (q (q (w 0x14640048719055d 0x421c8ae8829033a 0x31dc19580a7013e 0x133c121834d0482) (w 0x1c144ea817d0b82 0xca40038c570a9e 0x3c941d3846105fa 0x5f42e0915d0a82)) (q (w 0xbf4194854f13aa 0x1b9e230800718ae 0xfcc5478f251545 0x29c38c494f87f2) (w 0xd3484382af013e 0x9a4792832b0482 0x67428c83a70012 0x133c63b88290e0a))))) (q (q (q (q (w 0x27540be85c122ba 0xbf40038c570a9e 0x323228cc4610652 0x26ec57f871993fe) (w 0x2bdc6c98d1513da 0x2a3c14e84412292 0x2bc43c1819d0a32 0x253c3738a8b22ba)) (q (w 0x27540be85c114c2 0x153c230832905fa 0x43da28cc00718ae 0x1bbc547871307de) (w 0x2bdc551824304d2 0x1bc253832b2292 0x2bc45628a6113c2 0x170463b848122ba))) (q (q (w 0xca417e89d502fa 0x315c2a7878308c2 0x2982037c519000e 0x5f419485198b82) (w 0x1c62b854f13aa 0x31aa373c2fd08c2 0x153c4ea817d0c62 0xbf4230800718ae)) (q (w 0x2e9c65f463180de 0x2bc43148a8e93ab 0x18a65418af71546 0x1b9c31887c713da) (w 0x9a41ae89e10696 0xccc19887810486 0x1c14414848100de 0xca48ae854f18ee)))) (q (q (q (w 0x11840038c5705fa 0xabe1a482ae80df 0x2ba21efc65707bd 0x3248a283df1a22) (w 0x2b4c5628bb91456 0x1e0c2b8856b036a 0xd7424082b308c2 0x9a431443df97da)) (q (w 0xf7c19986298486 0x315c17e832922ba 0x2a2c0ce8461000e 0xf7e1ae848100de) (w 0xbf4194915d0c51 0x1204230800718ae 0x1504680462986ba 0x2bdc55180f9129e))) (q (q (w 0x15c40da8af1158a 0xf7c31483330f06 0xca48ae835d17da 0x11840038c5705fa) (w 0x2a3a1efc2b300de 0x2bc45628a831b26 0x1e0c12182692292 0xca48ae83310656)) (q (w 0x11840038c5705fa 0x18a61598a8b033a 0x209c12082691891 0xabc1ef8de50fbe) (w 0x11841d382b30c52 0x1462157ca8b05fa 0xbf4194841b02fa 0x29821efc2af08c2)))))) (q (q (q (q (q (w 0x2efc58c45199b2a 0x18c61578a608c53 0x1704199817d1725 0x14645f6863104c6) (w 0xbf419482af07be 0x29ba131c06f08c2 0xca44f0832b0462 0x43a157c2fd08c2)) (q (w 0x83405481b50096 0x9a43e082af17e6 0xcc419585730ad6 0x2413189e113d6) (w 0x1c17e8329074e 0x1bc2a5819d08c2 0xabe25382ae84c7 0x2a3c68a844120c9))) (q (q (w 0x2b145788af715fe 0x39c4fa43df94c2 0x254c58383b30776 0x1104327897309c2) (w 0x2b4c54785c50f0a 0xd74562894f15e2 0x29841ef87830662 0x398a1efc4610a82)) (q (w 0x1f0415783df04d2 0x6740038c5722ba 0x1bc2a8854b1516 0x98c4f785c113da) (w 0xf7e230832905fa 0x2a3c51590c115d1 0x3bb4195451995a6 0x98c1ef8481074e)))) (q (q (q (w 0x171623082fd0652 0x18c656780df144d 0x18c438a85b515a5 0x2cd41d988370fb2) (w 0x13a44a98b071372 0x2b1454784411862 0x16d40f081b48b6b 0x16d60038009021e)) (q (w 0xb5c41b808b2089 0x330c44e89ff0f0a 0x3241dd892b161a 0x2ba2318c1e1036a) (w 0x223c59a820b1f86 0x440698953036a 0x30c42748d0f0192 0x124c22085b50c62))) (q (q (w 0x2bfc547894f0922 0x2b141128af115a6 0x461ae914914c2 0x7f4097815f0a71) (w 0x27c05181b5021e 0xd344a085710ad6 0xe9c00482430666 0xf7c2408de50fbe)) (q (w 0x6742a587c1055e 0x27bc2e0806f0b8a 0xca48ae826313da 0xbf4230800718ae) (w 0x15c4776833282bf 0x6741d3815f0022 0x315c8ae85c10aa2 0x12046f28807000e))))) (q (q (q (q (w 0x1f0415785c507be 0xca403789ef0a96 0x118417e826313da 0x7140a940119516) (w 0xe9c715801080df 0xe9c715401188c2 0x4414e8a8f08c2 0x98e3a98df682bf)) (q (w 0x11148018b371819 0x111432b8b8c853b 0xe1c1f683b2855f 0xd368098ae08653) (w 0x115c7e58bf306e9 0xf7e2f287fe86eb 0x21222dac8731fc1 0x153a2e0c87f0d02))) (q (q (w 0x18c634485c58cea 0x1b9e12b8b1d1a29 0xf723e3c6490dc5 0x36aa3efc393022a) (w 0x123c70c494187de 0x2e7a4a7c3ed070e 0xfbc6de49ef86ce 0x2b062208c8c94df)) (q (w 0x2e4e12b83ef05a5 0x2e9e7318f7b18bd 0xe3c8994bed88d6 0x312601483349863) (w 0xf5a62bc2712229 0x7e44604c5d8522 0x31de1b1906a98d7 0x343e01e88ab1135)))) (q (q (q (w 0x2eb2688c45f0785 0x10fc7694bad8736 0x36562418ed49b27 0x3d726d5c24f0775) (w 0x1d4c3fe4dd1888a 0x38263a982ac9c0f 0x39ca379c6f3117d 0x166c0054e0f8ea6)) (q (w 0x38ae13682811c33 0x5b2721c6251781 0x3bb607b8ed3808a 0x317a783c75321d1) (w 0x3841dd4f1b81f2 0x217e34e885e81c3 0x3c6a79ec8cf1cb1 0x1b40d94f5b88e6))) (q (q (w 0x3f2e11383dc9ef7 0x3eea298c53105cd 0x4c5aa5065823a 0x430e23b8f1aa10f) (w 0x129c5ff82dd09e9 0x211a16ec459217e 0x23e287bc88108b2 0x1d545c448f98d3a)) (q (w 0x440e21484e29713 0x440a88ac3a107cd 0x19cc2a751038912 0x44de410884aa267) (w 0x155636785550da5 0x13a28a2c687148d 0x1d4c6004ab19562 0x453e4708178a297))))))) (q (q (q (q (q (q (w 0x2e7a8a9c5971a51 0x395c56f5159a0fe 0x457655787faa2b7 0x1fb457b87ef22b5) (w 0x2c343248de0a2b7 0x5e45e68122a2bf 0x2d841db4bcd8162 0x45963078adea2c3)) (q (w 0xf928b3c59d1ecd 0x13f45fb44ef89de 0x1f3c83785cd0192 0x2fde30385970f96) (w 0x21f2494c9290765 0x119414251698eaa 0x195c3008dda850b 0x8c2ea516b81be))) (q (q (w 0x199e3c58666a2db 0x45be06f83fb19f9 0x28ca8b8cdd70a9d 0x1704336854f0f36) (w 0x45ce424913b108e 0x28ea8bacdbb0a9d 0x424e8498a490882 0x45de08285150ba9)) (q (w 0x2ad47c68429158d 0x2b1c2258a6c9f1b 0x321c2f84c2d985a 0x6d431d818aa2f3) (w 0x19d44c1517b8356 0x2a5c3fb8abca2fb 0x2a5c3fa8ac2a2ff 0x10a47708ac6952f)))) (q (q (q (w 0x206c4138ee1956a 0x2c7c1d951818756 0x35de3e48d76963f 0x1c76286871d1a51) (w 0x4f41d5851915f9 0x2b1c8b58aba9a53 0x456c3e687c9157e 0x416682c85ee958f)) (q (w 0x297652e8d471499 0x2a6a6a3c7f315f1 0x351c570516b8fe6 0x2a8c3fa8af69a8f) (w 0x2a8c3fb8adea307 0x2a843fb8adca30b 0x45ae3fa916aa30f 0x462656d87f315dd))) (q (q (w 0x462e57387f315b1 0x297e52f87f314b1 0x2b7a8c6c6b30bdd 0x464657b918f8fe6) (w 0x2fde1d9915f17ed 0x1f3c57885412322 0x2fda8afc3ab0f92 0x2fde3e487cf04ae)) (q (w 0x291651f87f31489 0x17528c9c7670f25 0x1fcc56151958c92 0x45ac8c34ac3957a) (w 0x1e0c6098d46a2d7 0x1f2c8c482570e26 0x183c310918aa30f 0x2b443f98acaa32f))))) (q (q (q (q (w 0x466e8ad8c98a333 0x3cac1fe8d291575 0x456c6008ad714ae 0x2bfa8cec82d0d8a) (w 0x11041b6519fa2b6 0x1b148af8d28a343 0x29548d0836d105a 0x1d643a9919f10f6)) (q (w 0x4f48cd919d0e8e 0x46846ed4d29a2b6 0x37c300919b0cae 0x456c3e687c91a52) (w 0x21cc43c8aea9a53 0x2b948d08bf6a2bf 0x21e452a8a5b2316 0x1d4c8cd919f10f6))) (q (q (w 0x2ecc60087470eb2 0x2c025d9d15b027a 0x2afa684d15f1a12 0x21ec43c8a550a32) (w 0x2ecc2d28d0915fe 0x456c09e83ab1a52 0x34a643c8ae89767 0x300c5d9515f95fe)) (q (w 0x2bec8b48ae2a317 0x45a655387f50fee 0x466c1d5918b0a31 0x21e45d9813d0112) (w 0x1e0c705518ba33e 0x20cc4ca827106e2 0x107c4ff800b02fa 0xe8425e815f1f06)))) (q (q (q (w 0x3e348c0898914da 0x3534213844b2126 0x2b1c06f86010cae 0x462c55f8c031576) (w 0x1f343e4919f10f6 0x466c4168bb322b6 0x21f443d917e94db 0x29b45d9875522d2)) (q (w 0x36123aad15b2316 0x462c3aa8a9710f6 0x381c3aad15b14da 0x2a5e3aa8e5a94db) (w 0x2afe57d87f31cbd 0x2b1e3aa87ff22b6 0x2c6c2dc8649230d 0xedc496892b1686))) (q (q (w 0x462406f90c104ae 0x183c30d919914be 0x1ff43a387cd0f9e 0xfec3aa87ff0bf2) (w 0x1d7c5368a97158e 0x465a54bc7550ffa 0x2a5c3ff8ac794da 0x1d547d04a978eaa)) (q (w 0x16e412b916095f7 0x46648c48a5f01be 0x183c3e6c7cd0f9e 0x212432487ff0bf2) (w 0x2ece3aa915b19f6 0x1ff457d8e5b0ebe 0x3616213875514da 0x297a72dc75f14c9)))))) (q (q (q (q (q (w 0xff472fc0890c1e 0x1ffc09e8d8522d3 0x1f326c2ca6d0eaa 0x46646a386570ebe) (w 0x17e43fe860f0eb2 0x361453687550ffe 0x1ffc09e916915f6 0x26d23e6ca6d0eaa)) (q (w 0x2afc3ff4afba04e 0x2afe3aa915b14da 0x2a5c3ff860f1585 0x291254bc75514da) (w 0x36745d9865908e2 0x1ff48cc875901be 0x186c54b87cd0bf2 0x183c3aa87ff14da))) (q (q (w 0xab2522c7550ffe 0xf941f483a31f16 0x297c259886d0bd6 0x2a5c52283fd2142) (w 0x456c67d8a6d0ffe 0x1ff43af8abf0eaa 0x195c6ce4a458eaa 0x183c8cc8d4701be)) (q (w 0x1d543ff85f90c36 0x1f3652287cd14da 0x1f341fe8e5f0ffd 0x2b1c3aa813d14da) (w 0x41223aac7550ffe 0x377c5fc47cd8ea6 0x83e1078080948b 0x295252fc60d2319)))) (q (q (q (w 0xe843f54a6d8112 0x143c2ea4a97904e 0x2b0e1538b98957f 0x3132563ccc30765) (w 0x1a148bb4bb38742 0x3136287800a97f3 0x304a6a3c6ff0fd5 0x144c2a74d858f3a)) (q (w 0x36762bf86ca8a27 0x191a6c2c67d1b09 0x18144eb4ddf8b3a 0x19d442449d78b2e) (w 0x409e232841e9cbf 0x428625e83a107d5 0x32a28adc1bf1799 0x206c52251698392))) (q (q (w 0xeac7704a4590ee 0x1ef438087449dc3 0x206c43a88688e8b 0x1fbc72b8a228f7b) (w 0x33328bbc755145e 0x182401387370946 0x189c72a46098b2e 0x2bfa8bbd1770e6f)) (q (w 0x45de8bb8af70fda 0x28aa619cc33143d 0x182443e517f8eaa 0x146c4914609825e) (w 0x189c84649238512 0x1fc43f78a9aa30f 0x2f548bf4d839b06 0x462e103816ca313))))) (q (q (q (q (w 0x462a8c6c04b0101 0x1040b6404b8096 0x46228c5c0f70083 0x1fcc51451898ea6) (w 0x189c7cc47f39446 0x378632b8de0a32f 0x1d5451586131f31 0x39948c85199a322)) (q (w 0x2c346f08a20a337 0x374c3a483b317ee 0x28a45168c33144e 0x1f3c50a8a55144a) (w 0x87a512c7550f92 0x3dc35d821f80fa 0xe8c25185f1055a 0x12041f283e90fd2))) (q (q (w 0xed4586895509c6 0x5a40b580c903c2 0x20043ff8cff0a5e 0x2ecc7c686130f9e) (w 0x46448cd8a25025e 0xfe45304a25a332 0xdb43ff4a25944a 0x46445128a1f0c26)) (q (w 0x45dc42787552312 0x1f368bb87cd143f 0x1d543e68ceb0fe5 0x34dc8bb8a1f10f2) (w 0x45fa3e6d177143e 0x2f743f94a1fa30e 0x287e8098a1f0eaa 0x1f32512c75f1c39)))) (q (q (q (w 0xa9c3a047cd943e 0x2956343903e943f 0x29625fbc81b1f4d 0x446a619ca510fee) (w 0xaac7a5834f06aa 0x30b477084411516 0xaae21391812126 0x3bbc390850b0a9d)) (q (w 0x1bec665823b0462 0x8ee3a985211c2a 0x30b63a986131005 0x192432b8fc515a5) (w 0x27fc6bb8837148e 0x32642a083b3161a 0x213c1d587c90f9e 0x30b4694823b185a))) (q (q (w 0x1d4c61a8de90556 0x4614290917f0c26 0x17ba11dd1770f9a 0x1d0c61687e510c6) (w 0x14843a986130e82 0xaac11d8ac48557 0x45dc3e6917f230a 0x29ca11dc7cd2306)) (q (w 0x45f452642ab9306 0x19d459147439462 0x218e23188468f9f 0x8ec8c4901322d5) (w 0x647bb423b8f9a 0x1fbc57047cd8abe 0x1fbc56c4c2d9602 0x1fbc56f4c3595da))))))))) (q (q (q (q (q (q (q (q (w 0x30ea67fc4eb1997 0x395c67f4d77825e 0x40146d64cff8476 0x2bda277c3e509de) (w 0x33fc2758dd38fda 0x1fc4552423b8476 0x33dc3f94cff9602 0x8ec67a87551c0e)) (q (w 0x84c10180808477 0x1fce2b6868a8eab 0x20d26f0c8271f05 0x40e41724d539aa6) (w 0x208c6e342e58542 0x30660958c189b8f 0x3c4a70ec46f1785 0x329c2514ee181ca))) (q (q (w 0x5fc0634ca78542 0x8ec5b48a929ddf 0x2af41ff8a589527 0x3d4084800a957b) (w 0x2b0e0048ac281eb 0x2da656b87ef1595 0x31a50fc703143d 0xe942cf813322f2)) (q (w 0x2cec42a89fa818f 0x7dc3e486010cae 0x3bd677a8f4490ab 0x43aa7a2c43f0775) (w 0x3c2c271849d11e2 0x2c344a88a0b0766 0x102c4a1893f11f6 0x20541c484290912)))) (q (q (q (w 0x1f6c6ed494387f2 0x3e3607288091b36 0x2b1a713c3631c4d 0xfe46e8878d0fb2) (w 0x16647b34fa78882 0x3b545038e849ecf 0x3f165df8c92940f 0x401652c809314ad)) (q (w 0x1b3a81cc821108d 0x379c6b4503f83d2 0x2b847428ab69bcf 0x33241b084e6a127) (w 0x3841d950eb9136 0x3fd634e8ff481c3 0x25827c9c4931f25 0x446e36785550c96))) (q (q (w 0x382480c96b1201 0x7bc44d40e191e2 0xda4664496b83c6 0x19640728db0a2ef) (w 0x45e634e8ae09b63 0x45f607680fd0015 0x28ca8bfc45f18be 0x1384271836303e2)) (q (w 0x460e1b184e8a303 0x217e570885f15a9 0x42560f884472129 0xfac20e834f0559) (w 0x10f41b184e0a30f 0x45ec0eb81aaa313 0x462421f8a32a2f7 0x46662218a34a323))))) (q (q (q (q (w 0x46068c0919114ce 0xfae1f582390839 0x36e60bf8db90101 0x1554369836919b1) (w 0xfac8c3455589ce 0x122404884e0a30f 0x440c75981b903f6 0x464640a83890852)) (q (w 0x1384271836903f5 0x466e17f878083f7 0xf8c8cec34f21d1 0x2d3a8cfc3a1083a) (w 0x254c5be8b071906 0x46861b184e112a2 0x2fa28d1c61f1595 0x467a5f4cb07162a))) (q (q (w 0x208443151a588c6 0x445473683e490c7 0x1f5460451a78742 0x324a8d4c0e51fbe) (w 0x198c7c651ab9f6e 0x39b67368f6e9f1b 0x3dbe23e8127234d 0x21463e888510e51)) (q (w 0x21647a787b10761 0x2a1c21f8a3ea35b 0x74410f84c8a35f 0x13267e29102843f) (w 0x3b127e2c43d2305 0x379c6494ec58d36 0x24bc8818f0b1f26 0x10a47428a1112b6)))) (q (q (q (w 0x1b2636484e29bcf 0x27d47a786a11135 0xeec00b87d51906 0x239c5838197076a) (w 0x25444a9808316fa 0x12ec25c84e30102 0x3e4e21f81f10902 0x226a881c3a1230d)) (q (w 0x254369518386d2 0x1afc0e98164a30f 0x173c2e886350a52 0x2e142cb81658be2) (w 0x38344254529825e 0x2faa5c2c68708f2 0x4bc0b48167013a 0x5a402284a2a363))) (q (q (w 0xf028d9c12f2362 0x46347c891b588be 0xa8c11884bb0102 0x44541f28009000e) (w 0x12ee1d0812f234e 0x3e4637787491ea1 0x4454005823d16ed 0x46de1d0812f0b2e)) (q (w 0xf928dccec914e1 0x4bc2cb84a3201e 0x46ee32e9130a01f 0x25ac271917709d1) (w 0xe3483b496b9e16 0x10fc4b580e181c2 0x427e84f841ea0ef 0x2a065408e85150d)))))) (q (q (q (q (q (w 0x45de0978fdd0015 0x10f41278c1b2311 0x24bc83b51bd87f2 0x190c2d1507792b6) (w 0x47063f58423237f 0x1c381823322ee 0x117c41083c10012 0x45f28bbc39922fe)) (q (w 0x4bc7eed1b11fba 0x57c00551c38732 0x361e0978d86a38b 0x5ac0f08dc1151d) (w 0x361c55a80c90a5e 0x200409784bb2366 0x12e40258080a367 0x12e2328c75233e))) (q (q (w 0x29e225cc3a11042 0x3ac8de8c75a38a 0x120425c80c901ee 0x2a3c4108465233e) (w 0x2b4c6f38ade8973 0x29c26f3cab5151e 0x19647138f93234a 0x2b2c8d781f101ca)) (q (w 0x291a7c9c821147e 0x1a742fd858f1dc2 0x12e45478f9315a6 0x12e68d98af71bce) (w 0x12e46f3c3f9151d 0x298431388010ea6 0x403a25cc62716c6 0x14a401380ef236e)))) (q (q (q (w 0x2e12013c12f0b2e 0x3ec025452981f6 0x291a025c3a11042 0x320c1d94b85887e) (w 0x25444a98b7d160e 0x2c9c7e24f9389c6 0xa242318a7906c6 0x3e4c24083e3233e)) (q (w 0xfe42a08a4703e2 0x20845c2869d0742 0x1d643a38adf0096 0x1504649404b97aa) (w 0x2b7c7358a11125e 0x1d640258ab50912 0x1d4c5478bd507f2 0x12e45ea8627004e))) (q (q (w 0x12e5918528804f 0x2982294c7012335 0x12e45998885004e 0x189c71787fe804f) (w 0x2d8a013c0270973 0x9e0138b278c4e 0x4702717c8851665 0x2473182370466)) (q (w 0x45fc22f88210976 0x5aa25dc39922ee 0x361c5bc852f043e 0x2dfa297c801025e) (w 0x291c5698d878bf6 0x1a746298a0f135e 0x2054244852f15be 0x9c86184bb156a))))) (q (q (q (q (w 0x14cc0b644bb8c4e 0x2c11883e3043e 0x17542e780330b36 0x4047cf8d11078a) (w 0x87e86183991002 0x20b410f84bb1c61 0x221431380270ffe 0x2c7a013c6270ffe)) (q (w 0x2ba225dc7d50fa2 0xfe483b4027804e 0x2c7e1c491aa8a5f 0x14f26b2c0fb1ac9) (w 0x9a7cfc50d0eba 0x5a2013c62717b6 0x2a807c0ed024e 0x4041e290df04ca))) (q (q (w 0x2fae5f5816684cb 0x403c1325077824e 0xeea132c399009e 0x9c57f500f84ba) (w 0x437e4078b1e804f 0x43a272dce5b1001 0x417445c517785f6 0x3bbe2cf8eeea0bb)) (q (w 0xb56210836905a9 0x45fe24784891529 0x43e65958b7d21f1 0x6ac01a863b0fe5) (w 0x1c523f9c06d036a 0x2448c3519b8a06 0x461e21e91a08123 0x232446682d51115)))) (q (q (q (w 0xe4c0e387b50242 0x43e462e81450722 0x2cac2478291198e 0xe6c5bb41459386) (w 0x3f8e7f1874085ab 0x16da8d0c3632005 0x3fc472c86cb0aa6 0x132a365c1f91182)) (q (w 0x6b48c444cb83a2 0x4a477741ad887a 0x46261cd8d109ddf 0x40d2777c3a91ddd) (w 0x256c8d051a58852 0x110481a51ab940a 0x46ce1b1829ca35f 0x2162289c5130ba5))) (q (q (w 0x2cfc6e24da39b46 0x31ae0f48c6aa36f 0x46228dbc447236d 0x20547898ab50192) (w 0xd8c22184e09e27 0xda40f784e6a37b 0x2cb65968c30a383 0x471e1cd917d1a21)) (q (w 0x1ed42aa81e90d95 0x21743e988111026 0x3ac777455590b6 0x3bbe04786d48d97) (w 0x427a7bdc0f71ef5 0x25bc6078c870fd2 0x1d8c27f8f74990f 0x1c5439587290aaa))))))) (q (q (q (q (q (q (w 0x26bc4a88a0d1a2a 0x24d458a89b911ee 0x24cc49b89391656 0xa443a48dbd0dde) (w 0x16cc38a4555891e 0x24cc58389b91a82 0x16ce3a48dbd0dde 0xf6a394c27b078d)) (q (w 0x322e1c287e91916 0x14f27bac2592335 0x138a84fcbd90066 0x10fc07286298c52) (w 0x30be1348c2ea337 0xdae03c892106d5 0xa446fd4921812a 0x125624a872a9bf7))) (q (q (w 0x3b4a8e4c5931af9 0x3b4e07b86cf03c2 0xbfc19086311095 0x2a8a8e5c82108ca) (w 0x461c53c51cd804e 0x153a8e7c3f3091e 0x1a24036827f199e 0x20842328eb10cea)) (q (w 0x47460af800b199f 0x60c2a751d3a39e 0x212c7bd87a30f36 0x20842328ed30c92) (w 0x3dee72b8af69da7 0xfcc2a08af10aaa 0x475636591d30756 0x150457885b31ef5)))) (q (q (q (w 0xeac36591d323aa 0x153a2d9c3f3091e 0x474e1d4817f21b2 0x333c34486750016) (w 0x20848e7815f1d62 0x19d48e94ccf88ca 0x6bc03885c4a3ab 0xbfc17d84cb0356)) (q (w 0xea40bf8f830846 0x132e410846501d6 0x26947fa892310b9 0x2cac4c78b7d0ea6) (w 0x3b4c2aa89a915ee 0x15045788adf0016 0x123c8e7815f0996 0x2b7a2aac3ab07e6))) (q (q (w 0x16cc66785550bf6 0x2a3a2aac627004e 0x47342aa85b3975a 0x248e07c81668aab) (w 0x333e23b847914cd 0x5a41ce80250015 0x3e41e48ab90786 0x44c8d28ccf151e)) (q (w 0x256c49d8ec918f6 0x2ad440a885b1422 0xfcc24786270aaa 0x474453c4169a39a) (w 0x21446da88f28aab 0x2c1c4dc88f71a82 0x1d243778933126e 0x95c1c382911b7a))))) (q (q (q (q (w 0x57c3f28f4a90a3 0x1d4c2908a790bde 0x1554578885115ee 0xe1c0d686970d96) (w 0x9c56f83f3091e 0x52a365c69d0c4e 0x3c2c06982470ed6 0x35a4194840b0812)) (q (w 0x2cac58388fb12a2 0x123c1c381ad1266 0x52e214881507e6 0x1be463582570991) (w 0x1da43db89dd13ca 0x164c6a589428df3 0x331c14586f90fba 0x52c63d8c3119ba))) (q (q (w 0x20548d28a1110b2 0x4f41c386cb156a 0x1a6c8e683f3091e 0x52e0b4869d0d42) (w 0x3e47fb45b38b66 0x1be66458a8f0d97 0x2c3b4c27b14f1 0x3e47f783c9073a)) (q (w 0x25447648ccf151e 0x123c6d986f91656 0x16cc55a8adf07e6 0x5a434b869d0296) (w 0x52e56991cd0c4e 0x216a0b4c3a90b41 0x168640a8c3116e2 0x3a720a5c14b164d)))) (q (q (q (w 0x52c52345b381fa 0x1be6119800a8297 0x10741e080ed01fa 0x20841cd845f1a22) (w 0x250e0eb818890a3 0x1fac20e84230b3a 0x471c1e082370466 0x2776410839b08be)) (q (w 0x37d47c982b51ae5 0x123c0f88387087e 0x307c8be42b587e6 0x46f41cd8a791a22) (w 0x16844a88a8f156a 0xfcc247829121f2 0x31ae72a8af6964f 0xad656982b5164e))) (q (q (w 0x277455a8b2d1da9 0xa445478adf1b66 0x1a5c1f9848f031a 0x7c48cd8c6b0d3a) (w 0x2b4c15a83f3091e 0x189c0a591cd16c6 0xad602280348297 0x27762c785930241)) (q (w 0x3c4a0a5c14b14c1 0x19640f88ba90fa6 0x52e0a58ac4964f 0x2ada596c45f1569) (w 0x46da645d1a11d92 0x2302667c1f10cba 0x1edc4b889e50af6 0x7c422384e292e3)))))) (q (q (q (q (q (w 0x3240b285f29a97 0x2c1c7bf8b190226 0x138c4a889531656 0x123c2cb81f1087e) (w 0x52c5518c55148e 0x31720b2c0270c4e 0x315659590f91b32 0x9420b2c165151d)) (q (w 0xf245c183c30066 0x1ffc83785d11086 0x592128c5970202 0x189c01382511506) (w 0x132c62641658296 0x29e2265ca55033a 0xe1c24784cb035a 0x90c64f8a5c8997))) (q (q (w 0x1a7487c8f9314ee 0x29c40f8843f12a2 0x6b41d58a332302 0x108a0d6c387091e) (w 0x44aa4a1c41d1286 0x19444254a558b32 0x166c4a182ff14aa 0x118c41087e90b32)) (q (w 0x153c2948adc8ca3 0x14a408f89708a53 0x1b4440888130f5e 0x232208fc85b10ba) (w 0x1a8434e81211e06 0x14a44c1811e8a53 0x173c32486710d06 0x2c6405680c90ca2)))) (q (q (q (w 0x28445958b071efe 0x254c14782911366 0x364c6b9903512a2 0x6b452381f1087e) (w 0x20841c3848f027a 0x3a1456f411f8996 0x10a424790351422 0x9c8e6811f156a)) (q (w 0x47e0b2814b0c4e 0x6b654781012311 0x2cac34e89512371 0xe3c1488cc70b42) (w 0x3b240258a668997 0x1b2c5408a1112b6 0x2ad46b287e90b32 0x14a639b8adc8097))) (q (q (w 0x2844519895b1d91 0x132c2948e85140e 0xf245c190fc8997 0x14a608084751842) (w 0x14a451a4651950e 0x12c2658651140e 0x6b455a917f1546 0x52c3138027023e)) (q (w 0xfcc551404b82ca 0x2984013804b023f 0x2fe417f854e804f 0x16642cd800b083a) (w 0x67423087e90fc2 0x189c0138b628097 0xcc8ca8832804f 0x455c20b832b0f06))))) (q (q (q (q (w 0x1b42a782ff0846 0x166c025800b17f2 0x3ec3f487e10b32 0x52a0b2c19d08c2) (w 0x2d4c4d8414b9c5e 0x12e20cecb2b16fa 0x2d1458c4027804e 0x12e663c8cc6835b)) (q (w 0xf22013c0270295 0x9c574414ba1fa 0x11dc55c911c804f 0x110c27144cb946e) (w 0x2f6c013452983e2 0x746d146518c4e 0x231c21080e9068a 0x2b409088c9119a))) (q (q (w 0x23341a2842081d3 0x16e43e989dd10b2 0x39c7c240e981d2 0x139c04a86d48243) (w 0x34c8e441f983f2 0x4845b085be8d07 0x2482365c0e70a06 0x1b4627386d5067a)) (q (w 0x482463c6a1207d 0x23360738503186e 0x3a61ec80e907b5 0x28fa490c227052d) (w 0x3f9c2db4971a026 0x16da4eec9bb1312 0x1f6c7b58d4d003a 0x7e419e80e91172)))) (q (q (q (w 0x28144ad8b2b193a 0x20244fc8b7d10b2 0x231c4ff8989091e 0x195c6e28a03135e) (w 0x256c3648d8a81d3 0x1b264fc8a0516fa 0x28d6213912f1ec1 0x303252ac5991fd5)) (q (w 0xf1252ecb4d168a 0x460a53bc39f01da 0x256c49784e901c2 0x27564ea8cc681c3) (w 0x1742328c65115fd 0x2a062868d5f1c56 0x144a5a9c361173d 0x144e3f0882b1052))) (q (q (w 0x2d365a6878d2189 0x1c9438f85111dd1 0x3f48674b618eb2 0x116c5e383c30782) (w 0x48c8b74bf98736 0x303649788a32102 0x48c4968cd722dd 0x30344c68e331a7a)) (q (w 0x1b3c875869d1196 0x180406f81f7118e 0x25264a48506981b 0xfc03a8ea91d11) (w 0x140c44588a91192 0x1f6c1c5838d19ce 0x233c754885c9193 0x20447f88e59067a)))))))) (q (q (q (q (q (q (q (w 0xcf46f9485d8caa 0x217462988590246 0x89c19c8d4290bb 0x1b4442c41218242) (w 0x1a0e1c68682919f 0x41ec34e88cb0246 0x222c454803e9843 0x320c350885c986f)) (q (w 0x327e15f836a993b 0x256c49d8d8909cd 0x123c3d988591422 0x1ec414b4d3d9022) (w 0x2cac5be83d910b2 0x32240ac4d5f9022 0x231c3e988ce9acb 0x233e0fb83fb224e))) (q (q (w 0x212a6b4cb072219 0x41c26c4c6890f46 0x19445154d99813a 0x36ce21e8a789b47) (w 0x1a5c591916715bd 0x1f54641913718a6 0x2c1c6b483b70c92 0x15548ea8eb09b7b)) (q (w 0x6c22aac8211b12 0x2c8c33a81831b32 0x26540348379066a 0x13fc2df4d999042) (w 0x37d64b98e591be7 0x350c44788951a7a 0x36645518ba1022a 0xeb42a0824d04c2)))) (q (q (q (w 0x2c546de8e470486 0x180406f83fb0756 0x10f46d9855515e2 0x34f60fb8e99156a) (w 0xfec1db90811939 0xec442d4c9d81be 0x2c6c38987d10de2 0x44dc3c18c9d1256)) (q (w 0xb2c60686490caa 0x7dc1fd84e706c2 0x36641908422981b 0x192489b8b230306) (w 0x18044d58953119e 0x2ad44108a610742 0x1b42467c1f71d32 0x320c42c86a110ba))) (q (q (w 0x24bc1db87d5071a 0x2bc460688cf131a 0x139c74c8ab50aaa 0x234c0ac8cfd12a6) (w 0x18044d583fb01be 0x1502368c3cb03ee 0x1b4442ec2431b32 0x3a6455a85550756)) (q (w 0xce464f46d183ee 0x2a8c1c3811907b2 0x139c67e81590da2 0x34f44a9893311a6) (w 0x10f430080df07f6 0x7e2368c1f71b66 0x23546af89ad1cb2 0x1804644815911a2))))) (q (q (q (q (w 0x37d2467c07703ee 0x23fc46789511abe 0x45444788951116 0x9846cc8aa31742) (w 0xeb42a08257049a 0x2c546de8e470486 0x180406f83fb0756 0x10f46d9855515e2)) (q (w 0x1dc0fb8e99156a 0x234c6b243ad8da2 0xfec36883ad12a6 0xeb60fb860101be) (w 0x232489b82cb0445 0x35a41db86490fb2 0x26e458a860101be 0x2bc41d583cb10ba))) (q (q (w 0x48469f42238aaa 0x88c551838707b2 0x139c67e81591912 0x24bc451893b135e) (w 0x28445058a0f12b6 0x36cc2aa8af1075a 0x2ad430080df07f6 0x10f46d181f71d32)) (q (w 0x323a090c43f148e 0x32dc67e86a1003e 0x2354629885b19ce 0xe345be8b07162a) (w 0x1f543ed83870716 0x5244a8895312aa 0x180406f83fb211e 0x109c090414983ee)))) (q (q (q (w 0x45c2090cda30292 0x36241d090270306 0x5265518a791042 0x2ad421f843d148e) (w 0x12046d181f71d32 0x393a111c121091e 0x212c8138de30306 0x32dc324838504ba)) (q (w 0x37c5838be905da 0x7f455143ad9042 0xeb44698cfd0226 0x180406f83fb0292) (w 0x7f632c8a468293 0x13a467e8c210d9d 0x2fa44a988d31356 0x88c0a483ad83fa))) (q (q (w 0x2ad430080df07f6 0x12046d181f71d32 0x5260908493091e 0x52421384650759) (w 0x2ad4090848f0926 0x37c30081f71d32 0x19a2090cda307f6 0x2ba20a4c55b0c56)) (q (w 0x164c0bc41218242 0x2efc4c342238b22 0xfec1b1824f09be 0x4860908ad2875b) (w 0x25ca2aac03902b1 0x430457e46698f66 0x4860908da307f6 0x15843b1864f12c1)))))) (q (q (q (q (q (w 0x2b046e281e51172 0x21648478f0b1dfe 0x2c345be895513fe 0x110440483fb124a) (w 0x1ece33191b68da3 0x1e4a090c12115d1 0x27ba42ec257049e 0x48456948c9a0da)) (q (w 0x233e4108c4e8243 0x15fc01f88ad1301 0x1b540ac808f1d86 0x48456248ff8c02) (w 0x8601c80208243 0x23041d889811b39 0x7d4777892693df 0x180432b8d691356))) (q (q (w 0x386c511492781be 0x281c61f4a0f9086 0x2f847664c0d9426 0xbc0054c2188ee) (w 0x2dc647c231189f 0x117c68883c1193b 0x2ad41cc8b7907c6 0x11dc6108ef0993f)) (q (w 0x34464108ab49843 0x341a69ec0891429 0x2a3a683c0b71f4a 0x19d48b34d5f8242) (w 0x23fe00a88fe9acb 0x258445088111e01 0x36262bf897f12fa 0x155e2a9855713b9)))) (q (q (q (w 0x15fc408911b12fd 0x25e2369c6d310b6 0x20444098451128e 0x3b1c1b54813902a) (w 0xe647ff48139026 0x21244108a6a928f 0x13a459e819293bb 0x3c7fc4a6b8886)) (q (w 0x36667b584cc967b 0x367653491cb146d 0x36ce5518d9914c1 0x36226dec39b1691) (w 0x2d246c4c6011d86 0x180436a8ec50736 0x1d8c2d787169beb 0x204437888590fba))) (q (q (w 0x223c4e789730e96 0xa4414583d1208e 0x33406e82d7059a 0x23c5a4815887a3) (w 0x26bc46386d51bea 0x25645be8b1511aa 0x139c4a8895312aa 0x16be1cd81f70c02)) (q (w 0x254c5be8b151b11 0x180436a8ec512a2 0x1cec2fb8ade9023 0x2ec88a91a705aa) (w 0x6340868009016e 0xd84210894508a2 0x2984228c403105a 0x1a5c34e88111dbe))))) (q (q (q (q (w 0x36f40fb86010d9e 0x17de62f8e63005e 0x1a5c228833d16a9 0x545d48c5310b2) (w 0x3b7c0ac85bf1a8a 0x2df44ad88a3162a 0x17dc4d489b31356 0xbc6de81f70c02)) (q (w 0x3e02228cc5f1cc6 0x445421182d50efe 0x2c05b80b90176 0xbc2288be11ffe) (w 0xe6c4108c5f1cc6 0x9f453c44518b5e 0x845958db28bef 0x154c2ac8985131a))) (q (q (w 0x22e44c0857f1d86 0x8630083611182 0x22e44558d99007d 0x5442c833d1136) (w 0x1b540108a608aa7 0x154a010c1f70c02 0x2c540ac85bf1a8a 0x26ac5958b7d1146)) (q (w 0x2a8c01089a91366 0xb52010c1f70c02 0x2ec26d842321b6 0xf04017800b0172) (w 0xf0c0108be11efa 0x36f41cd882108a2 0x2c546a240218b5e 0x231c5d489ab08a3)))) (q (q (q (w 0x3d8c0ac45538d42 0x2540468d588ab3 0x16bc6de85530042 0x22e2010c1f70c02) (w 0x2a8c61883451b66 0x32406e8ef118be 0x2df44d788591022 0x1a844a889591656)) (q (w 0x16be30088151752 0x1e7c2fb832d14f1 0x1474395874915e2 0x392420886f505d2) (w 0x24d447d88f7141a 0x2c844478933126e 0x1a7435088151b66 0x23840bc8969071e))) (q (q (w 0xd8487584211172 0xd7438d86a10d36 0x29840fb84e71546 0x16bc40a8ba90823) (w 0x317c06680dd156a 0x3bc430081f70192 0x3c452345f78192 0x231e017873b8016)) (q (w 0x231c4a2c26914f1 0x1c6c463ce6318be 0x3ae24b4c1f70b5e 0x2344595893f16fa) (w 0x5e4208803902b2 0x2a8c1c78ea1022a 0x238438d869b0c02 0x7dc27383610842))))))) (q (q (q (q (w 0x180440a8ba90d42 0x30c2208c1f70b5e 0xcf419c885916e2 0x25a42088a5106d6) (w 0x139c40a8ba90d42 0x842fb8ab50b5e 0x3ce219ec60103ee 0x2f847318947005e)) (q (w 0xb6459744119de2 0x1a7419e8be112e2 0x1c6c30088151752 0x8455a81f70b5e) (w 0x15ec1e88aa285b3 0x241c4d781570daa 0x256c5be89b911aa 0x25444a9895512b2))) (q (q (w 0x298401d836909ce 0x7dc0648c5f1de2 0x3bbc0ac433d8c02 0x25544ac88d5135e) (w 0x32242ac81f887a3 0x1a6c16c833d07a2 0x8455a88151752 0x2c8a010c1f70c02)) (q (w 0x7f453c83211612 0x212c1e381f99042 0x192455a88210736 0x390478690e485b3) (w 0xe3c40a884b0f3e 0x15663f183c2867b 0xb645518a61067a 0x37432586550c92)))) (q (q (w 0x3bc462f85ad019a 0x368c6af80210192 0x3b3216cc6510242 0x28c4526833d82be) (w 0xf1c7998eca8af7 0x7f453c81f902be 0x2ad4410839b1096 0x31b457b41f98c92)) (q (w 0x216442d87b10d2e 0x16ac38b45af902a 0x16bc50589b911e6 0x192c32a8b9f0de2) (w 0x5ab902a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,33549388792942766262992900),(8,1035930730243580061),(16,104088810367681598873442229809407275768743021108633220822939762713),(19,76775054551657472173531254),(21,66498742336053757865033852),(22,623992509819479402248645484677),(32,7969714099905478402181),(37,65289853522529363233710237),(55,693273020692386448246155976724),(60,222654191878160),(68,11342643257),(72,12986944728738331762705),(73,4686035998007800537148),(75,128451320029296518781566984),(90,124824616366432827151122451),(95,963870387829194903),(99,76775054659769703767113875),(103,940927521757140248149421752349),(112,71945783777052540610778411443555647517),(116,95044101763222289927249409654172933008377522539429912),(122,117110136389781),(143,100059920670761),(144,76775054641742657115570229),(146,972864941223780499),(154,968378385771675807),(157,534854781218009700555769921681),(159,7140255034235639892578951104208921),(160,160950945671151469603959529481),(161,38388006895679902000291865),(162,562195654165357925853738783099136476782616),(163,1384532),(164,473729549459023703516738106775474431811604),(165,6936791018365974118546),(166,1153060609606516829),(175,102815948365981),(178,63142711327684127196160569390425677946),(180,1126024166354935955),(192,9445872513898734067869),(195,986391685037916307),(200,693275741697817789794676277265),(206,562182363670514572359568564909331389538357),(214,14056689230934337560596),(220,6491148536387841599699946125541407),(229,130869688240410236721250326),(252,626454486070082561649876090924),(253,435577381713260799161777844651863451074584),(254,85768417288277),(256,123706736386205),(258,123706736386201),(263,42540407624142288468943024263680868510),(270,1008911880453062808),(271,5152358504695218541333063121936537),(273,10404346509172259651611),(279,130869835760325128897200163),(285,974901),(296,9335025397028340801689),(305,130857387704535),(306,7969952807180618244249),(316,9334872255946358702108),(322,1153060607123480733),(323,127005875314844),(333,869297544702009501),(334,314474552636884617939814580269),(338,1040435979809603747),(341,76473302856242410617045036),(343,2535568624824531810044838058237984),(344,126456052408487),(346,7231862351355605778565),(362,1139534964633067701),(364,104502245617083665708381500248164139874679610237047613128186175504),(366,9445872482560438100137),(370,70126220802705890684903560),(374,93090424327065744601137177),(377,1022575348745992497062811754531),(404,11363487116369903132708),(414,842272647731716245),(422,138549807513686),(437,1807988108998335512592),(438,17248010304),(439,71334482607099957166186636),(440,97318390276254),(442,1153027620029669533),(446,1044941227764777105),(448,25692072022796068251238425),(470,1318510146938072816486435025788948),(472,38387305919409498479771664),(486,990909029164441747),(488,6510893670948348300173014988914705),(491,11437260579666835849238),(495,140752455393491),(496,1384534),(501,619027450555939877797731000470),(514,234973840362461255965449623938842395960839134672732176),(515,732891937394475107832152924165),(520,76471494890655259044446236),(523,584365431650461100515561529484),(525,855787295844155546),(528,220455168622608),(552,15385138550811373772820),(586,59487456041162078251922751362305900582),(587,93696104717478324525588505),(590,14093884494344469569567),(593,12282388612),(604,63144617656276779036442570165806620713),(605,304565894498710806495960145956),(612,38385793115237226436132896),(613,9334872255946023157788),(614,6287839149721668752245907385352196),(621,1139515171880214682),(622,68915450169053607925415964),(629,17248559230),(631,77681453772975112344248470),(649,9261296970277437530260),(652,67707668128637990832971832),(660,96717644530288698027515933),(662,14020097521898190544941),(663,15975452360722832760861),(664,8560266639634079228068),(668,972895181216448648),(669,106114550341789),(672,125356406538277),(675,222658218901580),(681,172883050476396106069464443605377454694420),(682,693273020434064477219409002501),(683,1042376041849832733916170657828),(684,138001327235220),(685,12544182333624451440660),(690,129661279064764051601522700),(697,8154384221869138354346),(701,56523960545025250742829084),(714,14757800630218742456338),(720,314472436758432362858675626022),(725,88456416406522642371290910381374758599560759535884648974595112976),(729,846776247359053957),(730,17114833065),(736,1139548159779242141),(738,1139539363417915549),(752,6937351636593147726148268479406105),(753,103367511400512091415044121),(758,102763306745121806009704468),(762,633902377437122862257838407832),(772,8523368657785120546969),(773,1148541614803312800),(788,160950945671164983153499832340),(792,139103926198429),(793,15237582615369187237914),(795,995415928669397190),(808,1144037463540572278),(809,1711436583984922653),(816,140753059455191),(818,2576175537318417996189787459264548),(819,2535571103425283910380594437718044),(820,14610393324559576694831),(833,27808540860932401333182483),(839,1135030266232471708),(841,15495557789980421390368),(842,125352715067437),(847,5131917625767301738456255799099424),(851,292179540974397115527594188822),(855,1013430327178879174),(856,1153061707440677054),(867,765076263939606970228950638612),(868,63307059474796958921280559236977754168),(869,250091696476507745731731668997),(872,51344007512732715622316349884496945177),(873,4259921471595861698997429626115585677732347920),(883,267426182052009765736313929769),(889,124825317342716425280978979),(892,94019318333572),(902,6003863144137381506567843132768264),(908,1891581670873464892),(909,96718751334931471333040153),(910,1062977070777991381),(913,1062975419295498403),(916,6936791021115491385477),(923,1892505),(925,815240602996211740),(929,626469296887594293143093444636),(930,1148547113099509926),(935,15504023768),(938,106114550341785),(948,99516876365868),(951,104465886945443),(957,77380661294717442215755945),(969,4021867644610805334060),(975,139104126533676),(979,138554371768492),(982,17114816716),(985,314474552046588807581108797469),(990,1148557009174143198),(995,9445746397715736690781),(998,3166831053568244795469264960232457638481362957),(999,1139541012685103261),(1006,15938536383717355175986),(1007,93696104703966974746763283),(1017,343041848540524302536541294800240064397445),(1026,17181638825),(1032,32156615463767278841891387964462366525086800969744),(1033,285857938287780458610871674196840261934695756010323984),(1064,1139515171880214681),(1066,2576175540642705673637249776287769),(1067,14093884496544902397999),(1070,32947139699608022897991717),(1071,56829608516927688356198425491109773334),(1073,1153060608666984621),(1079,1148524020469473449),(1086,1900759),(1091,4021768548372814381060),(1092,213862125879372),(1093,216056316706820),(1094,27202085455049552476389380),(1095,218255339962372),(1096,220459195646028),(1097,128450877253388956818538501),(1098,224852409729028),(1099,153388986351692),(1100,765084727195193116863389728804),(1101,217706389553168),(1102,3481897),(1103,309514329408723493776458547220),(1104,213858098855952),(1105,3547417),(1106,943348697684101032893089464342),(1109,3252489),(1110,3350793),(1112,3219725),(1113,3166831054731258442075770483596567635896172548),(1114,3350797),(1115,15237393441090730926099),(1116,215507366297616),(1117,127243058301481241373081635),(1118,3911160153072286081028),(1119,124825206662251983023669283),(1120,224853215133712),(1121,129358678485806842428817443),(1122,129661795582611912733114394),(1123,846777347406659612),(1124,63140865323836139482021928706895093790),(1125,3252503),(1126,250090487439994155861417541637),(1127,1153060607593242781),(1130,3449113),(1132,3121433),(1133,1031430429688086701),(1134,3219739),(1135,14610226646838981910546),(1137,3350811),(1139,3416349),(1141,3514653),(1142,3547421),(1143,128452869835063674763231274),(1144,1787958191875989522),(1145,15385134061506068627506),(1146,15532708014095745040434),(1147,3481959),(1148,770037092184147794407211909142),(1149,3416379),(1150,3186983),(1151,32156827529095984113507252774471893138140490268681),(1152,2679079),(1155,3449129),(1156,2109509264084285687177835008262164),(1157,3547433),(1158,3219755),(1159,742796666782169733297973993489),(1161,3350827),(1163,3416365),(1164,3481901),(1165,3547437),(1166,2535603285634585296712882928779284),(1167,11342413888),(1168,10847144907794660253733),(1169,7969808679346547925142),(1171,309514329408669446731498463249),(1172,314474552304820703316169605156),(1175,3547445),(1176,84931392538783061891235862),(1178,3449143),(1181,3547447),(1182,3252537),(1183,3383611),(1184,11363464595622852927529),(1185,619035913036677177452637946002),(1186,99516876611628),(1188,1769969634238832644),(1190,3350847),(1191,11437553318590417379366),(1197,3547457),(1198,3219821),(1200,216061149134924),(1201,3252549),(1205,980545229865356109741195337757),(1207,1040453574210543766),(1208,92919202234396),(1209,217710416576588),(1210,532372554574119449421138993312),(1211,139101174472732),(1212,224307486343244),(1213,12617996332616766644249),(1217,1139541012484030637),(1219,93089686457301145810575380),(1220,3449173),(1221,309517654065484471737709207577),(1223,3383639),(1225,240188780772717486579109855257),(1226,9224214310602019152016),(1229,986391133604241540),(1230,8154447272264659714180),(1234,93696104730989123407880230),(1239,3514721),(1240,93696104730989123407880214),(1242,9445602263833748283552),(1244,3416421),(1245,3449189),(1246,3121509),(1247,257522056795314166893839196185),(1249,3383655),(1250,2576121065840700180619236724891689),(1251,990909029164671124),(1257,1130522268021588116),(1258,2089338271804474187570574700912676),(1259,118211795853469),(1260,8052894075868909541879441277599748),(1262,9445872497403911159852),(1263,562166743273912865331638794847758214905860),(1264,7121285482900595490973),(1267,62870636635070970534658181),(1268,309521886412716319656584380466),(1269,9408708775686597656746),(1270,1148521271623344298),(1271,58488607943028570344134893103644655632),(1272,2576106206328656309979313431003161),(1273,1067470223769706644),(1274,218256615301124),(1275,71636086715060426458071173),(1277,309521885637935054162676383776),(1278,1148520721598988442),(1283,314466089639638481471925583901),(1284,8191345281055680061594),(1287,76473007694810485973762072),(1295,1044962120432017571),(1298,17181630633),(1306,815232904803655741),(1314,1148557006153941175),(1322,1139531116745236628),(1326,314474552636862096642941534253),(1327,1148541614467727558),(1333,1866142632667793343154345931390996),(1334,105563317280821),(1335,11437445230550093045801),(1339,99516809420947),(1344,8449581680389092974740),(1345,864791196093325353),(1349,842268249014116476),(1353,139652339499127),(1355,1148542163887808695),(1366,8560302678877800636552),(1367,1908838),(1368,160950341060667709701239373856),(1369,1157541660788949056),(1372,103366241001619),(1374,7896071247040891789337),(1375,990910679572709509),(1376,14020097521898660306997),(1377,8523359632991330787480),(1379,2535568626940742267662800018358308),(1405,9445602263833748283549),(1409,864791196094103609),(1410,4095654622002202001424),(1411,3416373),(1413,1711436585125773371),(1414,3449141),(1415,9445872513899807908021),(1416,9445872513899808170197),(1417,3911115109376611991556),(1418,3416405),(1419,2793793),(1420,11363464596172743024660),(1421,3481957),(1422,13171245515396144840740),(1423,2474746155116483280819359127609380),(1424,16624242828372074685399044),(1425,139104127500461),(1426,1126015367510270115),(1427,344395831683552561579512554845981077127197),(1428,1026915284316102803),(1429,3383607),(1430,139100905971770),(1431,846776246620889220),(1432,33249445000048514215288873),(1433,17181614233),(1434,3416445),(1435,3121473),(1436,1445724208050700348),(1437,2535603287145631800695834573996057),(1438,22971287808256118655918089),(1439,14056711752231344865312),(1440,11363757331797856657428),(1441,3514709),(1442,3121461),(1443,93091014622876103306788905),(1445,93091014622876103306788909),(1446,309515538592761494441524871213),(1447,93089501971846011145265193),(1448,8707732492637753811089),(1449,262470491963639807555462742032),(1450,1697280615260121800708),(1451,139100905906204),(1452,15237560108916392214578),(1453,11363460092572981370921),(1454,14020088513048594579485),(1455,990910679572750483),(1456,129757741351058),(1457,1144052858851360960),(1458,2535603290470620616562527376277529),(1459,122060220833990),(1460,1144031967324332116),(1461,1126024166355148978),(1462,3137879),(1463,139649319157856),(1465,106390158035981836896362528),(1466,100065961246871),(1467,1139534964633067698),(1468,104465887043734),(1469,96717644530288697490612249),(1470,3383679),(1471,106389051217824416216391709),(1472,8449599694789078581381),(1473,117110606307475),(1474,85766269542453),(1475,99516809453715),(1476,127007888580761),(1477,11843246596168608317472),(1478,309517654212968340239942025248),(1479,17181761765),(1480,1153061709319864508),(1481,732891939054745133107468615688),(1482,8302007727800892956829),(1483,972894631593811989),(1484,7896030720147173081234),(1485,1135036313747824796),(1486,192971404951628),(1487,3911115109377417396240),(1488,2393542229418190921537392270819348),(1489,17181630677),(1490,1004422574141300882),(1491,64080005239605309132177554),(1492,2576168112700238546999185020272672),(1493,2548021),(1494,102816485187737),(1495,140752992379096),(1496,17181769881),(1497,140200283398294),(1498,66498890031626628634001540),(1499,17181745368),(1500,105564995911839),(1501,139103792013465),(1502,103366643851428),(1503,2629941),(1504,1876184),(1505,9445872513899338105005),(1506,97318120980524),(1507,103366240968851),(1508,1139516820744978580),(1509,309514329408687464429683769369),(1510,27204004024520708905459735),(1511,114852565098906732856778781),(1512,1876121),(1513,12544177830023884120084),(1514,1900697),(1515,126035128795223068785541180),(1516,70126110225840184721735812),(1517,1769641),(1518,1384601),(1519,103366241058979),(1520,103366241099939),(1521,106114751733918),(1522,309521885785355860172880551948),(1523,103064320593290271475793932),(1524,1032469801304868081667202785300),(1525,65288746569245809509040272),(1526,626461740068109465145184551058),(1527,62870636635070971071570060),(1528,869295345141883030),(1529,106115691405456),(1530,299484376366985252406441711015806212939812),(1531,140204713033918),(1532,102816485318809),(1533,100616656674966),(1534,1044961022799683748),(1535,16980443329),(1536,1900757),(1537,1745065),(1538,1607853794636169308),(1539,126035128817739415976878100),(1540,37783433305408145155653652),(1541,1711436584052031547),(1542,28083105843226676392168546329506021400),(1543,1040450275608510614),(1544,17114603689),(1545,1153061709319864540),(1546,1139510223473844388),(1547,1153060609606656197),(1548,1148518522240098457),(1549,11843079942089057009684),(1550,160950341060667708600922406932),(1551,139100369035427),(1552,139100369002653),(1553,16980312257),(1554,19647221536769141228437524),(1555,75564800543957035869487248),(1556,12550824068),(1557,12580949703387970306068),(1558,1144052858179518583),(1559,71333560175307484032245923),(1560,11437553315291949621286),(1561,963870387090677800),(1562,1144037465016688736),(1563,1475892658180773191684),(1564,7010587004609315938448),(1565,106115422937238),(1566,309514329519480519412582621209),(1567,92918933798936),(1568,129757876101325),(1569,9445746396616225038496),(1570,6936818044362253762588),(1571,1843369),(1572,71333560125763489279156357),(1573,17181253785),(1574,117111210131602),(1575,90720582148242),(1576,9224218816401005355167),(1577,14093884496543493054526),(1578,68625776815248360883650797904010338345),(1579,71333560125763489614766213),(1580,9445881521098324631742),(1581,9408979025751650787518),(1582,93695551328666912121233430),(1583,103366375415956),(1584,9298167914030587977789),(1585,1008928926708973759),(1586,1148557009979408572),(1587,9224218816401341014189),(1588,9224227823600461521050),(1589,1769574),(1591,1148557009039663292),(1592,90678180498030495371919372),(1593,8707908163812835139732),(1594,842259451780038700),(1595,792310943992116007042155880473),(1596,1711436584052031539),(1597,11437553315291949621270),(1598,14056711752231344799776),(1599,93394131665628081068408852),(1600,304564685462062108636824903716),(1601,1720444882952634419),(1602,94905362591999278646181930),(1603,5152351079170898174805637737177238),(1605,6490995051168070745164712818090025),(1606,1711437685778645052),(1607,91820295102610),(1608,8707854109071897624645),(1609,11363487115820214427684),(1610,131403519107230),(1611,972894631594500229),(1612,17248010364),(1613,37782732306603249683062825),(1614,91820295118997),(1615,1139515171611779130),(1616,9445872513898734166197),(1617,97318457319582),(1618,122607426191521),(1619,1040457420286353577),(1620,38083487868852574695440400),(1621,106115422920868),(1622,995382389537726610),(1623,121506639339669),(1624,1153060606989271211),(1625,93091900048575593386975268),(1626,9224241334949502181530),(1627,93090424327065744601022489),(1628,20771662155535323353028477366464487449),(1629,41542959220268933917647492475379703954),(1630,470474041341850409802881228946),(1631,732891636823294734149783724068),(1632,1711436585126092860),(1633,93394131737694472273100836),(1634,37782916652443498103365680),(1635,93695551328666912121307177),(1636,1783495275789672464),(1637,14362337399),(1638,968374537145335961),(1639,38388006895667805828874269),(1640,2629913),(1641,249116269694046165095769964840158396358676),(1642,1044961022799282309),(1643,3514649),(1644,477431043960963088),(1645,1130524467179200717),(1646,93696104717478324525719593),(1647,71334187369106840803901597),(1648,96716463925155532466659369),(1649,8052849504587070771455789512204306),(1650,93091900251237576618647572),(1651,102761941677051505598177305),(1652,968378385771675801),(1653,17181712537),(1654,17181745377),(1655,17181630617),(1656,17181745321),(1657,16980385945),(1658,2097305),(1659,2097367),(1660,1008892082800304153),(1661,16980598910),(1662,693275741587177865995402526740),(1663,1144052856032034935),(1664,267426182051991750787713015844),(1665,2793753),(1666,96716463925155532466528281),(1667,569517404586402787651837141139),(1668,141295700901984),(1669,103366241099933),(1670,8449455562006669402260),(1671,1697235575965313212420),(1672,16980598842),(1673,139105067114701),(1674,13134568225872584024105),(1675,1040435979809603753),(1676,11363577191111498047513),(1677,16980386008),(1678,2097377),(1679,71334187369105191335133341),(1680,17181761752),(1681,97020097332607142351749161),(1682,959370086871089309),(1683,93392766444406249623814152),(1684,17249067104),(1685,15347983837391013478432),(1686,17181712597),(1687,15101239489),(1688,106114751766686),(1689,1031448572636504228),(1690,93694961032856553415655449),(1691,17114603735),(1692,37782178872765186853543961),(1693,15053106174030913511514),(1694,83566709243928),(1695,11363446581224343371796),(1696,11363649243207575085076),(1697,16624427273292065200537604),(1698,12544339963460102823956),(1699,1126025815018324131),(1700,97019507036796783646097433),(1701,96718677692073663508447261),(1702,102763306790159455309414420),(1703,108864805871769),(1704,842272648067317917),(1705,309521886043808464729033637924),(1706,309517654655852345188011106340),(1707,869294244891959444),(1709,8449581680388623147161),(1710,1711436585125814331),(1711,76775054641742660672413814),(1712,1711436584052023349),(1713,633902378470203585729769668789),(1714,9335052420825262547101),(1715,93696104703966975753502742),(1716,1032469801304868079467978063892),(1717,1785000614852978297614542898888712),(1718,1785012995462407642489164067422216),(1719,842272647731773588),(1720,240186059693377558900690329608),(1721,2393485284176568275008929151631392),(1722,1764730586463366491866564160389145),(1723,968380035307593881),(1724,1711436584387567645),(1725,309512818362206001126114238489),(1726,1866199586675567109017255218135060),(1727,999917329072144534),(1728,9445872482560639344809),(1729,139652339515511),(1730,9445881522747860590797),(1731,106389051217823866460577821),(1733,14093884498194169839678),(1734,1891580571160510556),(1735,11363757331797655191572),(1736,1044931881915957393),(1737,96717644530288698027581469),(1738,96717644530287048760156189),(1739,131403183644834),(1740,7971754532725062734998929022255108),(1741,37783433251347905049411613),(1742,626454183875854452092765044764),(1743,103367511405016791560798230),(1744,12544321949061593341972),(1745,1144037463540285464),(1746,9445881489759759892637),(1747,7969961814378463568008),(1748,140200551833744),(1749,93089501971846010809688084),(1750,106115691372688),(1751,7969961814378463568020),(1752,102762273731958381172138013),(1754,107598235323379625314517013),(1755,972861642219094025),(1756,3813556047655863219273580453986451),(1757,8154447273364238590130),(1759,9298226489421435977940),(1760,38385793115237226436100116),(1761,93998336303003415255498774),(1762,1711437685778513980),(1763,1153061708111863998),(1764,1144019321196298385),(1765,38387305910397901178519568),(1766,5071142200200959281524266887250066),(1767,9445881513952169935035),(1768,309521885896220999688992956457),(1769,15436079223),(1770,8670825501388973645981),(1771,8670825501939333521581),(1772,8670825501389309190301),(1773,309521885453440587979123294228),(1774,1153061707172241598),(1775,9224371956933029716122),(1776,9408695264887715373203),(1777,8744815141316982169778),(1778,9224227824150619988131),(1779,98960409042985),(1780,864791195288018997),(1781,968378385771675795),(1782,7221300422609028972433430093930532),(1783,119997251061348118198296596),(1784,1148548761762881719),(1785,102762421323925919114043412),(1787,1071984270166999255),(1788,940937193163656650380506791956),(1789,886400735498763035597401940009),(1790,77380661308244735986876576),(1791,17249050750),(1792,267426182051991750787713048617),(1793,7121298999746791547040),(1794,7121285486199130292377),(1795,2097383),(1796,1049434381964599458),(1797,71333523232275341860118673),(1798,1130524467246309524),(1799,1049434381964599461),(1800,117659959255191),(1801,85838345315541998721253396),(1802,1148547113166889158),(1803,124825391170226766032961571),(1804,117112149655684),(1805,17181745367),(1806,9445872513899338145965),(1807,71637451769616633211142276),(1808,66497856869815823421767813),(1809,17181761751),(1810,797232803100295327),(1811,160950341060667706951990509588),(1812,139105067155660),(1814,103366241132707),(1816,17247993920),(1817,12544200349672429264915),(1818,146090526637718666236546646020),(1819,17181761749),(1820,13208332683067693391913),(1821,99517145063570),(1822,886400735277397602011667947561),(1823,465557790725608767023908500180846883782681),(1824,767561209928672056132652630020),(1825,15369773209),(1826,846776247358996612),(1827,12544222869320035377172),(1828,520003631430186734462977430347086695710736),(1829,1153060051394281558),(1830,459406197741830160),(1831,1139541013557887076),(1832,7822230224806176006290),(1833,963857191877664917),(1834,1892568),(1835,1892567),(1836,1837526928593756245),(1837,139652473274408),(1838,13134969046789176180772),(1839,9445872513898667016349),(1840,9371999959316109738182),(1841,103366375415972),(1842,1876183),(1843,954852741670437013),(1844,129757876101284),(1845,14093884482798926413883),(1846,69520282108335583481053334),(1847,12544222866021097381913),(1848,815241700896677949),(1849,1035923583082487973),(1850,2810137),(1851,19608080549462807413684070300912893960),(1852,19608080564318087995829644182501376020),(1853,31133566412661804620914708),(1854,15827743316089871466528),(1855,7896030720147173081237),(1856,131407546204334),(1857,107598382910851810972770345),(1858,14093884482798926438459),(1859,139104127590618),(1860,12986944728738331500553),(1861,869298093987987519),(1862,17181761761),(1863,815243352849227925),(1864,6936791021115088871581),(1865,6936791021115491524765),(1866,1135007715773882427),(1867,1892577),(1869,314466089639728555113471746068),(1871,846776247359086725),(1872,2576106205723455516897699810164756),(1873,1044962122310475815),(1874,562205623273948927328412147479558953918485),(1875,56494218279722428050601527701877686276),(1877,11363649245956488470569),(1878,12544213862120780636180),(1879,693275137234948523123475161108),(1881,96716463916148333211934761),(1882,96716463916148333211803673),(1883,129660541032845124864999432),(1885,106389051208817216424812576),(1886,37480611550193828399513628),(1887,973123633484091255527666499604),(1888,1139514621720625180),(1889,12544182333624384331796),(1890,106390158035981287140532256),(1892,96718751334931471333171241),(1893,815240603533222034),(1894,99516675235989),(1895,462804624196584107091685449404726368239636),(1896,584378428746742609997659922589),(1899,84628054292737532555853841),(1900,13134568226422339739683),(1901,1765480877145907216),(1902,972865490711134341),(1903,96717644530288698296041497),(1904,240188780625134525141582520349),(1905,12544182333623511490579),(1906,1148524020133961894),(1907,123322977940653436698058772),(1909,14610114065644726239257),(1910,972865490979594373),(1912,103366241099924),(1913,8264956585624875040796),(1914,427414925790639929054041973843213276119063),(1915,1148524020133937302),(1916,693275741697817797491660365832),(1917,103915996815404),(1918,103915995889692),(1919,11806208974137992618001),(1922,103366241058973),(1923,1049434382165934247),(1924,164380075606032),(1925,96718751334932021089001513),(1927,1711436583582261277),(1928,126035018231857714397929491),(1930,1765472083938951214),(1931,9445881489759290106016),(1932,13134563722822712401961),(1933,846777347407585433),(1934,8486317514509389709340),(1935,14056833363716612964420),(1936,309521886043776930733535469588),(1937,102763306790157805840179220),(1938,100617462063261),(1939,37782510914145868839198745),(1940,128105185067060),(1941,17114661057),(1942,38386973832960382882734105),(1943,12544200349122673451028),(1944,100617461989524),(1946,17114636513),(1947,55012803243485373355442204),(1948,56826192017950459277180956),(1949,8449455562005795930140),(1950,1256562576662962261),(1951,232759024658453856363122933785),(1952,1876193),(1953,3501383072076922298810711849723603158101622802),(1954,93089686439286747301126164),(1955,103064173001319434529439752),(1956,107598382910851808959569961),(1957,70126220951332925597876386),(1958,869295345544437908),(1959,14093884496543895527471),(1960,107599010100150317097525289),(1961,1391681010508718133),(1962,8412530538214551486492),(1963,38386973832960382815510553),(1964,14093884496544365551703),(1965,824258249222234265),(1966,309521885896220999688657412137),(1967,103366241132701),(1968,102262970523709),(1969,2892057),(1970,7121294495048188510236),(1971,8191345281055881388189),(1972,8560320693277451124884),(1973,216057726263300),(1974,26295833830209098598187012),(1975,343042845055875428053100867910438671818899),(1976,693273020434064477219677478917),(1977,583960435153454624953173952919534204821524),(1978,107598235323386772274356229),(1979,3166831054731319291781066349023288816226664452),(1980,217903139613411998060121235461),(1981,1761382),(1982,102816485318825),(1984,128654404575399),(1985,9224227824150619857043),(1987,1785062519713071088108514704564229),(1988,886396504000054387971092398084),(1989,1153061709118038183),(1990,314474552157359342916402061341),(1991,1445724208050831420),(1992,13134644787066249257001),(1993,2576098772038480030582613546926112),(1994,96717644530287598515970079),(1995,5071142201107727433211534411751570),(1996,17114833112),(1997,1031443076219551892),(1998,117112082825364),(1999,8449581680389763965064),(2000,2097365),(2001,120960574849172),(2003,2535603289261842280826845526302756),(2004,17114833128),(2005,11474167581911739138080),(2006,8707908163813372436644),(2007,693275741660924309344107044884),(2008,1148557008368713906),(2009,19608019702233996458672799008914849812),(2010,2072801),(2011,11400637341584805478450),(2012,2535519103596072255525511036608534),(2013,292179541232683067103909191702),(2014,103064136134869929519628313),(2015,2810165),(2016,250093207596888775321025060889),(2017,119697676230361337964535868),(2018,96716463898130635429322784),(2019,19607897928538539447156311339269521416),(2020,1139516820879220884),(2021,767558489734897463723360018454),(2022,9445881510102939951297),(2023,16980123801),(2024,16980287681),(2025,115457101795695840645857311),(2026,29319661241962540315353113),(2027,421996660355358394052522362193109764456468),(2028,8744815141316914987162),(2029,3689691126249023488004),(2030,571993588077029086923494465686),(2031,240186664894157130813128720413),(2032,2097321),(2033,70126220951332925597876389),(2034,65289927305006456155340949),(2036,990910679573217413),(2038,1126029114962755762),(2039,846776247694631065),(2040,4686026979260921790480),(2041,990910679707459780),(2044,22971287808256118655918084),(2045,15436816583),(2046,12581116359116990382112),(2048,9445602264933595455646),(2049,96718677547956825762431021),(2050,529902416081260367648156778536),(2051,869295345544568996),(2052,17114529985),(2053,240189082819596848264777154576),(2054,3712129136497344493447508459798620),(2055,93091014622876103306747924),(2056,11843363671064806072356),(2057,1761449),(2058,518626220704634439968206028292634708221972),(2059,954846687443263509),(2060,990909029164490905),(2061,120960574963860),(2062,124807321936038),(2063,15237582630764162039870),(2064,102763306790158905553362969),(2065,38387305887873854989656080),(2066,855784545655709849),(2068,51176494920960784571348086944098811908),(2069,1787958192546979861),(2070,983017483092681047909406638105),(2071,140202028310681),(2072,96717644530287598515855377),(2073,53171270007002193249720189475449397296),(2075,119697676230361338300080188),(2076,1153060608666992827),(2077,1711436584387829820),(2078,15369699497),(2080,38388006922689403123310633),(2081,973114566983012863045458378756),(2082,309517049787042101860742971408),(2083,1769961385082691605),(2084,17114661089),(2085,76775054655265005635027096),(2086,860287595661549730),(2087,106390084249006641368006681),(2088,106390084249006641368277017),(2089,42706013458937791491478316401236033688),(2090,4605397923188855354481224257171939338926571558),(2091,117658147291287),(2092,534855084482612888824553070738),(2093,66499000599488434212601996),(2094,37782843009601082367393808),(2095,66497819940297229112336524),(2096,17114603736),(2097,115758226189219107797663769),(2098,292180146544152111757304176665),(2099,14757962764753532796958),(2100,38085074455495893823619102),(2101,96717644530287598515912729),(2102,1711436585058664493),(2103,120960709206164),(2105,14647169687227289714692),(2106,7221300421399992323735570958688292),(2107,65288746569245809374814352),(2108,108203214755541699262816303),(2110,7969817686545936883848),(2111,1711436585059000380),(2112,11363649242107258019859),(2113,126035128867282862048190484),(2114,125906699329699),(2115,1697280619109352079369),(2116,16845996219),(2117,97318457319579),(2118,15503917225),(2119,96716463925156082021040153),(2120,14020097521897922068509),(2121,945862360236710454566627057729),(2122,37783433305411993647718429),(2123,314474552489441284033251377181),(2124,38388006895680451890389021),(2125,14130777986340447813677),(2126,3501339510450322988990719994783458211827695632),(2127,70126110225840184721973384),(2128,1148520721598955670),(2129,96768365985945),(2130,970660447901533819813868453904),(2131,819754099502686233),(2132,819754098428944409),(2133,11341864985),(2134,9445872506201146138781),(2135,1008923978503487577),(2136,1008923970248548377),(2137,117654254460953),(2138,7896062248094149075096),(2139,9335016377732713341080),(2140,89070576509060),(2141,102816619552937),(2142,100067638190105),(2143,106115422937254),(2145,1139511323186667673),(2147,100059920670745),(2148,1711498158918041660),(2149,4624854909797813312807051877056644),(2150,9445602263834016800944),(2151,815246651384021124),(2152,97019543903250137147949076),(2153,15975718106086196412436),(2154,13171538285659498971196),(2155,9445872513899740758189),(2156,75566534542408513138040986),(2158,15200585546629831491620),(2159,2535593383927438292091200881467428),(2160,13171524772660922433586),(2161,1144036915731415198),(2163,20273120502715742820949517564985622553),(2164,1035923583283822759),(2166,66497819940299978696794260),(2167,17247764544),(2168,139104127500332),(2169,66498742336049359281422377),(2170,1148524019999678624),(2171,1139548160517480635),(2172,1022576859644949523180732997673),(2173,9445881505694423179319),(2175,99517413499026),(2176,14020088501504527933500),(2177,619039539887927506183302480022),(2178,9371972910221762240575),(2179,25993897577256564964868112),(2180,66498041368780108037496965),(2181,8080529691580627828893),(2183,9224444023324234113194),(2184,201763470950416),(2185,693275741697817789794676293649),(2186,102816619479190),(2187,93091900251240875354857492),(2188,1058449279075770522),(2189,973127260261581627911318446112),(2190,56826228951972103793852444),(2191,981904030007189650),(2192,9445872500152691040382),(2193,7121289991997915218074),(2194,1139548159443738812),(2196,10367340416192292880404),(2198,139103926198485),(2199,103366643851412),(2200,126035128795207673676472340),(2201,1053963823135424669),(2202,1157525168248848438),(2203,1139540462862303419),(2204,1157548810836099116),(2205,1153060609606656188),(2206,140204712763580),(2207,250083535267882064611465625641),(2208,160950341060667708600922382361),(2209,7969952822025031753883),(2210,139103053717532),(2211,126450884452393),(2212,126459139391593),(2213,1892565),(2214,130307497607341),(2215,14757800599428658323474),(2216,93694961032856553415680025),(2217,125908847091925),(2218,14093884498192760496190),(2220,7707625164926153807677894766608400),(2221,3320801272524366372887),(2222,17181638758),(2223,17248010336),(2224,12580931688989460824084),(2225,69519950053401768126586921),(2226,1777750),(2228,38084668482993489803853840),(2229,126458199982199),(2230,8117540287062857556101),(2231,84628386424216047893815318),(2233,77380587633861178731888668),(2234,70730314827175176548343986),(2235,8486344542155944820903),(2236,9298122853297181958239),(2237,472949921383446610264605212812),(2239,837769594772398143),(2242,14362787959),(2243,314465182133603517159004545065),(2244,139100771754132),(2245,7969714102104837202053),(2246,95668116070537),(2247,14362271847),(2248,435613604433739514979657445563001618006040),(2249,4021840617514543185963),(2251,17114833049),(2252,6641530463815530348589),(2254,126455314186407),(2255,75566350083975525657141416),(2256,96718677547956825762406441),(2257,977398777151930452),(2259,8486344547653301584022),(2260,309514329482587031265163517981),(2261,115154796297079920676675625),(2262,519972560624373214339712840870015934119952),(2263,1072093857306726644684136292393),(2264,7969961814379671527572),(2265,314474552636884617939814555689),(2266,1139513522210095268),(2267,314474552304843224613042520093),(2269,1032479775274808703494756999188),(2271,963886882651070610),(2272,96716463925153882192453649),(2273,8523368657783107264665),(2274,842268248611373188),(2281,619035913626977496358974627987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478316 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ac1b08fab19b9 0x29e456f8b230b3a 0x44c42587830f3e 0xe3c75081190ab2) (w 0x3bc45518a611e5a 0xb640fc81f718be 0x357c09080210c92 0x2b7a2d5c6511b46)) (q (w 0x16be4258b231bbe 0x20745918ed10015 0x1a5c53c85af103e 0xafc61845f790b6) (w 0x2844451893b02b2 0x231c5518f2d0bee 0x20540fb84e706ba 0x1e7e328821d14c2))) (q (q (w 0x17dc0518bb90441 0x1e7c4a88b7d1cd6 0x8740cc80f10206 0x100c41686510056) (w 0xce41b545f7902a 0x204c508893b1862 0xce60fb8edf09ce 0x46b4210914f1c91)) (q (w 0x30c442c885b068a 0x2544595893f16fa 0x3a8408c81150672 0xacc2088279071e) (w 0x7e440a85ab0bee 0x1924300882d05b2 0x8432586550cb2 0x19440908da31abe)))) (q (q (q (w 0x7342d78a7885b3 0x3cb4110855903a6 0x317c7788aa30056 0x1a4a19cc403105a) (w 0x7dc0c8836911aa 0x2f8476681fc8ab3 0xce4064855914c2 0x192416c808303f2)) (q (w 0x357c09086510042 0xf1a010cda30c02 0x7e61cd8c5f1b3a 0x7f6731802f0df1) (w 0x29a416ccde51e6d 0x136c0fc80b903fa 0x7e61cd8821083a 0x434534827b0781))) (q (q (w 0x6348c480b903fa 0xe6c26d841d03f2 0x123c2448ab51042 0x357c32880210902) (w 0x36643ea90a48043 0x46b457b41f9899a 0x204219ccc870faa 0x26bc0fb86010aa6)) (q (w 0x61c2a745ab92b2 0xa0c00587970f3a 0x398c1f3802f0462 0x54c42581130736) (w 0x25542d588d50c92 0x1804530836309ce 0x324410830703ee 0x16be5f0873a830f))))) (q (q (q (q (w 0x16bc5308559030d 0x18045518e63005e 0xce20c3d1890192 0x2b7c26686d30c1e) (w 0x5640a980390226 0x2df446a89af0caa 0x25544ac85ab1656 0x20841b184e712a2)) (q (w 0xce630081f71d36 0x17de1e0802f0b5d 0x17dc53085590671 0xe6c8c480c9030e) (w 0x33444641878c02 0x26bc762849d01ba 0x2df4205860112b2 0x2cac6188229102a))) (q (q (w 0x24fc551838f190a 0x7dc21584e312a2 0x108472c83d08453 0x4540bc88e111c6) (w 0x102c1a282f10452 0xe3c63d8c31190a 0x127449f8b2b1546 0x20544a88b7d10b2)) (q (w 0x138c4ac89af1d8a 0x5e60fb86010856 0xbc42dc8f3d0245 0x102c20687db072e) (w 0x317c0648153179a 0x39ac76281790796 0x2c5446a89af093a 0x25544ac893f16fa)))) (q (q (q (w 0x10ac271895112a6 0x18040c38ab5102a 0xf442d5417983ee 0x1964114c529030f) (w 0x7dc300817901b2 0x3cdc11983c082f3 0x136c8c480b903fa 0xce61cd8821083a)) (q (w 0x7f662f80b903f9 0x26ac0ac88ff0b7d 0x23a447388d51312 0x110c535819306c6) (w 0x5bc19c80d90cb2 0x123c2448ab509b6 0x357c01081790902 0x866d181f70c02))) (q (q (w 0x317a0bcc41104f1 0x29445188c1f1d9a 0x29420bcc179149a 0x16bc5304279a156) (w 0x9e462f8e63005e 0x2af219cc3f507fe 0x2404482ad1cae 0x12041aa8b270d3a)) (q (w 0x43405b8b7907ce 0x398c0178339031a 0xffc13c839918be 0x357c328802107ea) (w 0x8a2010cda30c02 0x196406c81f70c02 0x9e623b8a468453 0x7dc30081871a09)))))) (q (q (q (q (q (w 0x61e32c80d90912 0x298219cc0891499 0x10361ff83d18112 0x117c55a8279030e) (w 0x357c6d186510042 0x10467678d448043 0xe645f08ef30785 0x16be86884e68a53)) (q (w 0x16e66cf8e7502a9 0x1072010c02115d1 0x111459d45f783fa 0x155c6c646939012) (w 0x202436a857f0f16 0x155e46089810cae 0x1e2c3c28633173d 0x2cd4719883302ee))) (q (q (w 0x155c4d489ab162a 0x202430088b911ba 0x22452741778cae 0x46cc513455787fe) (w 0x3b34134826d142e 0x18ce1cc83c118be 0x285c59a89531915 0x109c239845d1b8a)) (q (w 0xcf450b46d3945a 0x1cee2228f61146a 0x3714364809301d1 0x195c3198a1b0e76) (w 0x284c3698ccf1426 0x195c0908a8f199e 0x3a63288021145a 0x18ce223873b1425)))) (q (q (q (w 0x117462f8e8f1cc5 0x285c22d8ba68d93 0x284c0f884e906c6 0x2814099895b0d92) (w 0x18cc0498dc51446 0x2ad41cc8b7907c6 0x120424784891436 0x28b450a865701d2)) (q (w 0x4840108a8f0ca2 0x2164447866881d3 0x7e43ea83930722 0xe4e5be8b2b099a) (w 0x7e2266c0dd0aa9 0x13320fcc36906c2 0x25444aa839311aa 0x13340fc43938c02))) (q (q (w 0x2df44ad88a316f6 0x18044d489b31656 0x2db4641455583ee 0x1a744f8897b0cd3) (w 0x29d40af84dc8da7 0x2f8479c44dd9486 0xd840bb473b9efa 0x15ec2ac85ab16f6)) (q (w 0xbc79d84dd0e76 0xe6c51a83c10192 0x109c21786a1156a 0x180459d86931752) (w 0x16940908a8f03ee 0x195c404884f099e 0x24c61f4177999e 0x5dc074c0e90c66))))) (q (q (q (q (w 0x16940908a8f0ca2 0x2a8a0bbc84f099e 0x2cdc8354693891e 0x225a39dc445106e) (w 0x1374091855d0f0a 0x391c7978cfd0b7e 0xf04064802f1e76 0x109c2228447146a)) (q (w 0x2cd47198dc51066 0x26cc4d588a3162a 0x18041cd86571012 0x1e5e85c83e489bb) (w 0xf0c01784810d26 0xe6c22d83c104d2 0x44123cec489156a 0x2d8a3cbc4810f2e))) (q (q (w 0x1f6e538879f8c1e 0x1a7442784cf0f3a 0x4cc005479da0a2 0x2944017826907ca) (w 0x3df41e083c314b2 0xfa408c39b08b6 0x48c67e815701ba 0xd8c66488ab1196)) (q (w 0x228c4c4906b1c66 0x20dc50289ff12b6 0x123c404879d088a 0x180432b81f70926) (w 0x16fa091d0510d3a 0x2c54841889d0e1a 0x1e5c0ac88d311ae 0xbc13e82690192)))) (q (q (q (w 0xe6c22d83c10786 0x20dc59b8efe8e1b 0x133c38687db088a 0x204439d87da8e1b) (w 0x48c04a808f0e1a 0x137482886d50d3a 0x8454781f70c02 0x120432b88090242)) (q (w 0x122455a8493091e 0x213c26785a502ee 0x484547865101d2 0x3a642784cf0b4a) (w 0x48e044879f14b1 0x19440bbc3ff0286 0x213c26785a50042 0x1e7c51140e981d2))) (q (q (w 0x3a4386c6330126 0x4840108a8f0ca2 0x3a642784cf0b4a 0xffc39dc08914c5) (w 0x1e7c5704797945a 0x1f6e367869d0f3b 0x18040fb884f099e 0x117474883c09027)) (q (w 0x3d8c409484b8736 0x292406c865919fa 0xf941f181131096 0x123c55b8aa50736) (w 0x1f6a409c4810912 0x1944516860103ee 0x133c2d2802101d2 0x314c88347db909e))))))) (q (q (q (q (q (q (w 0x154c67e8d450156 0xbc13480c90016 0xd841e083c314f6 0x139c213836906c6) (w 0x256c4518b151dbe 0x26cc4d5855516fa 0x18040fb87db1352 0x194451687971026)) (q (w 0x84547839b01d2 0x213c26785a50242 0x44c88a8aa48157 0xd8c5bd85af0726) (w 0x2c2ac8a8b14f6 0xf041e1802f0192 0x292422e884b1572 0x2ac32c864b0caa))) (q (q (w 0x204c30081f70736 0x3a43288a2d0f2e 0x16940108121151e 0xf02055c84f099e) (w 0x2a1c9c4731d26 0x1e7c84944e79d3e 0x33842a9c95116fa 0x2ad4409884f099e)) (q (w 0x29ec2398f5e8aab 0x2ad40c38a490aaa 0x3a43cb8a2d0156 0x16940108121151e) (w 0x2ae42784cf0ca2 0x15e404089e70015 0x4d4099805306ba 0x217c0cb84e90daa)))) (q (q (q (w 0x263c4738955135a 0x33f446888d311aa 0x87452480d90886 0xf8c3b781131096) (w 0x123c55290bb07ca 0x28b430081f70902 0x3df453d86510f2e 0x2ac5318121151e)) (q (w 0x213c26785a50042 0x1174685413581d2 0x8a432c81348887 0x3df453d84431492) (w 0x4845478797145a 0x3a40558a630ca2 0x213c26785a50042 0x10ac2a98ede8157))) (q (q (w 0x1224524839314f6 0x28b40558ab5030e 0x19440908a8f0f2e 0x133c2d2802101d2) (w 0x1b4c3ce40ab909e 0xe6c1cc917f154a 0x48454787970156 0x840748651145a)) (q (w 0x8642784cf0b4a 0x133c42786510e19 0x19440bb80ab905a 0x3a641684cf109e) (w 0x41ac67e8095220d 0x376c4a988d30b26 0x324213869d180e 0xf141e090510daa))))) (q (q (q (q (w 0x124c55a839b09ba 0x2024244848f0922 0x25630081f70cae 0x2ac04a8e711675) (w 0x2024010824301d2 0xb1c2d58b7a812b 0x2862055c6010ab2 0x194428c80e98aae)) (q (w 0x133c2d28121012a 0xc2c2744095909e 0x23544738955032e 0x44c3cb8cfd11a6) (w 0x33e45248b790cb2 0x11745168aa514f6 0x324213845f08b6 0xe6c12183c50782))) (q (q (w 0x123c2448481156a 0x5de1cd91b4826b 0x213c26786510269 0x8a209ac0950042) (w 0x117453d8a490f2e 0x5dc1e08a2d08b6 0x133c42786510736 0x4d404a80210486)) (q (w 0x289c34f8a0e8453 0x87412981f121e6 0x305423b8a171426 0x28b450d83991cc6) (w 0x16941ff82c507e6 0x90c267884f0ca2 0xb1611480950042 0xe4e267884f1b45)))) (q (q (q (w 0x192487981a50439 0x32476f85590b56 0x16947318f31084e 0x90c267884f0ca2) (w 0x180409a80950042 0x13767658a48834b 0x39040558eb71271 0x434879800d0c92)) (q (w 0x213c32885a5043a 0x156404a8021099e 0x3b2c0fb86010192 0xf241cf839d223a) (w 0x4d401082430782 0xe4c0d28ab5030e 0x237a055c229058a 0x102c08a82bb19c6))) (q (q (w 0xe3c63d8c3114f6 0x292455281f908e6 0x241c49f8b2b102a 0x25445be849d12aa) (w 0x3b1413c84271dbe 0x256446a89af099a 0x2ac2138edf12aa 0x7dc3008187034a)) (q (w 0x25401082c50726 0x2ae1148ab5026a 0x133c427865107a1 0x308460641a58156) (w 0x33f20fcca2d142a 0x2fec4aa811311aa 0x3a5406484dd1dbe 0xb165248b871e62)))))) (q (q (q (q (q (w 0xb1455286d30699 0x9e2162c18714c6 0x19440fc82c5030e 0x2ac0d284cf109e) (w 0x25409a8229156a 0x28c213cc0210486 0x398c26586d312e2 0x8412182c504f2)) (q (w 0x2ad405581f9030e 0x194404a81350452 0x3b2c0d284cf109e 0xf041e4839f073a) (w 0x86010824304f2 0x213c26785a51abd 0x8c400540218042 0x317c64e83e2812b))) (q (q (w 0x2ba2055ce6316f2 0x18b420240218042 0x216477f80b10ed6 0x125c642840b1b16) (w 0x2df44ad8c7b19ba 0x27e45028b2b127e 0xe3c217880907fe 0x2cac1458c30826b)) (q (w 0x4d61ff89f9026a 0x2df46188ea310b1 0x7cc45c41879656 0x7e62b78034834b) (w 0x285c5bc82692171 0x3c1a114c02f1436 0xf8c65e82db069e 0x3e41e08b791002)))) (q (q (q (w 0x9e65e3839b0786 0x9e4005826914d1 0xbc1148bc70c4a 0x2ad41cd83c30782) (w 0x38ec87f8a4c8453 0x12041148020858b 0x29e2114c48f0912 0x122455a834d88b6)) (q (w 0x1b2408642298452 0x317c1f180b7005e 0x1204731839b16f2 0x122450e848f1436) (w 0x3c6476c82f88727 0xc4c31088010e8e 0x3d0451382530f1a 0x22e449e890d0802))) (q (q (w 0x3240cb80571992 0x124c24884891e62 0xeac26884d509ae 0xf46331848f1436) (w 0x1016317859302f5 0x246c47683d10041 0x20dc4ff89bb140a 0xe4c22e8a130cc6)) (q (w 0x122450e85a50452 0xb421e8c4d11012 0x18844008747007a 0x2f9402b8cc91156) (w 0x840068281144e 0x198c41b8a051216 0xa0a24bc2431012 0x8415984971e82))))) (q (q (q (q (w 0xa241188d3d060e 0x286c26a848107c6 0x1174509839b091e 0x28742d282290726) (w 0xe4e1e884d10912 0x3b641898f0905f1 0x1a5457882531e32 0x27fc4dd8a051236)) (q (w 0x15c7a08663106e 0x20dc50288ed032e 0x124c24884890cc6 0x8a426884d509ae) (w 0x189440087471012 0x33221e8c0210726 0x24f4476819700ae 0xf4441b8401140a))) (q (q (w 0x3cc40648a470cc6 0xeac26884d7091e 0x5b202bc8090452 0x85661c8049042a) (w 0x122455a845d00ad 0xa0c019853880af 0x5b43708f4107a3 0x281448582d1006e)) (q (w 0x8c414482b30486 0x1894400874719d6 0x20dc3318a4685a3 0x2de41f1812f05a2) (w 0x3a0a168c399060e 0xb42200c6ef0e92 0x12040108ab508ba 0x202426884d50912)))) (q (q (q (w 0x85453042d1877e 0x28c224bc3990c4a 0x125a265ca5308ba 0x8402b83bf05a2) (w 0x15e1c982290902 0x15c55a862504f1 0x8424084890726 0x117c57e40578d26)) (q (w 0x15c2448ab51cc6 0x107405c86f884f3 0x208426d82d1805e 0x2874516918908be) (w 0x5b437083d08727 0x2c07e8281004a 0x49c400823105b6 0x18941f18ceb025e))) (q (q (w 0x9e41c9839916f2 0x122424080210732 0x8a602b8229060e 0x45fc50d88511549) (w 0x123c24080570452 0x133c5368a1880af 0x1b9213cc0570453 0xe4e2a786c30b0e)) (q (w 0x109404088291056 0xe8400582390546 0x125e3b7800a87a3 0x3dc0d081a907a1) (w 0x4bc1f18625109e 0x12041f2812b024e 0x82c2448ab50742 0x2c151918c8343)))))))) (q (q (q (q (q (q (q (w 0x6840d4c16d008a 0x133c183847f0416 0xf8c0108625105a 0x12041f2812b024e) (w 0xf462448ab50742 0x5bc17d90890849 0x160c2c481930102 0x20dc502853911da)) (q (w 0x428a26aca310cc6 0xc46f384d506e2 0x5740d0847f0222 0x135c2d284cf0192) (w 0x1894404882d09a2 0x4ac093812f0042 0x122455a83a107ca 0xad400541a18902))) (q (q (w 0x3ddc04180810546 0x14c27e80190abe 0x23b44c481970b7a 0x39441b8a0513fe) (w 0x11842c78a310cc6 0x379c5268a4f14b2 0x12441e881a1042a 0x189440484d109ae)) (q (w 0x49c09783e30042 0xe8424083e50256 0x3732029c489156a 0x2ab20d0c54d1052) (w 0xad61a790e90ea6 0xcd45f785870f49 0x40f40d08f8106f2 0x32f41a78081056a)))) (q (q (q (w 0x20b407b80290062 0x5760ae815b0c4a 0x20a441581a30725 0xa8c8cf841b0102) (w 0xf8c00582a50472 0x56c0958127025e 0x44424b83a107ca 0x189442785a502ba)) (q (w 0xf94095812707c6 0x122455a83a10902 0x82c1a78cbc8223 0x14c08881a9040a) (w 0xf941f181270256 0x8455a86250742 0x2982029c4810912 0xbc10a81119bce))) (q (q (w 0xf8c09382310016 0x84312805307ca 0x122455a83a10902 0x2f6a029c05704f2) (w 0x14c551415b8c4a 0xc46a74053891e 0x854150800b0a46 0x2a441fc8a630ede)) (q (w 0xf8c68d812f024e 0x8a4010862507ca 0x15c55a84810742 0x2eea0aec0530912) (w 0x29fc5528de90ebe 0x15c029815d1606 0x14e01084cf091e 0x2ad202bc64f106d))))) (q (q (q (q (w 0x34462f89df08b6 0x16dc6ed84ff0192 0x20dc4ff898913f2 0x7bc6e5415d8cc6) (w 0xaf438984e50f16 0x5742ec872b056e 0x256c4e1858f0d46 0x3dd47a78d8b140a)) (q (w 0x21643d889ff1376 0x198c41b89f916fa 0x29e47ad8a47088e 0x20043a386ef1ba2) (w 0x57640480210c4a 0x333409782890929 0x362c34b815d15be 0x20dc4fc89c316fa))) (q (q (w 0x3d6c52384470cc6 0x20245308dd114f2 0x200437787470732 0x346c57e80210c4a) (w 0x2a0aec0210c4a 0x49c0d4c26d0502 0x82c07c89231e62 0x3d0457842158c4a)) (q (w 0x14c515815d0042 0x57632f896080a7 0x843128bdb00a5 0x111c5ae40539456) (w 0x9e6312903c8453 0x2002152ce970041 0x463215ac7530c4a 0x8140b3816d0256)))) (q (q (q (w 0xad401042058c46 0x444515805315ee 0xc41a4820480a7 0x427c5ec90a305c6) (w 0x18943af804f1a9e 0x1694809852304f2 0xc60298a2b0042 0x8401886252119)) (q (w 0x5b2018c0531456 0xfcc53040498092 0x2a0c52740539546 0xc402941119bd2) (w 0x8213cc0890063 0xc6018827902b6 0x10320adc3ff14c1 0xc60188279827a))) (q (q (w 0x223c7c4839716b1 0x116c4b58f75156a 0x29e44e1895b1376 0x3d744fc8a0513fe) (w 0x2c3778229044a 0x20240188af1148e 0xad404a8e62856b 0x25473842b58512)) (q (w 0x25415a8af6812b 0x13fc5cf409595fa 0x21642de86a30f62 0x2df44c48c831e9e) (w 0x27fc5ac81e303de 0x8a42c791b713f2 0x291c56f86ef0cc6 0x2bdc404803115e2)))))) (q (q (q (q (q (w 0x33341f1848115fa 0x3e407e80ed012a 0x452406483991456 0x2560108f4114c2) (w 0x1bbc7ae90ff14f1 0x2bdc404842715e2 0x2bf48a48c5f1e62 0x81403e8beb024e)) (q (w 0x188404a83991456 0x3dba04aca610042 0x252076c00b042a 0x8a204ac0211e82) (w 0x78e404852f140a 0x24fc4aa91911569 0x2c4928b0d02be 0x32407b80eb0776))) (q (q (w 0x47120f7ca471456 0x163c86f8ab5008a 0x4bc56f42158dde 0x59c0b68127042a) (w 0x291c53c820b03de 0x18940f184411f4e 0x28ac5478af10a82 0x25401880210d8a)) (q (w 0x2bf457b88092292 0x390c515409594c2 0x6d204ac0950042 0x2cdc11441e38cfe) (w 0x43405b91a683df 0x398c62f802f04d2 0x3742105cf2508b6 0x452457882158dde)))) (q (q (q (w 0xade53c8f41056b 0x82e09e85a50416 0xada15ec1eb0f65 0x122415e8a471e4a) (w 0x82e404820b156a 0x124c77f9045106d 0x27fc3c2878b0922 0x2c3466186d112aa)) (q (w 0x452457885410776 0x110406f88090062 0x2bf41058f41151e 0x2bdc04a80310042) (w 0x82e46c8152812b 0x51204ac09514c1 0x241c62e8e3d0bba 0x255459589c321f2))) (q (q (w 0x7ea0a2c48f12a2 0x6f678584e3037a 0x291c53c91ab0451 0x6f20fdcbad17f2) (w 0x2cac33189511ec2 0x2ad42d08c311936 0x843628a2b03f6 0xa4424788090062)) (q (w 0xf0462783c283f7 0x4655c839b0022 0x202464681b91e85 0x23ec78889511ec2) (w 0x24cc595865f0c9e 0x30c464d838f026a 0x29e477e8011156a 0x202457882b50dde))))) (q (q (q (q (w 0x7ec15e8a470522 0x46018848f15ee 0xf0c55c9085189d 0x4d61cd845d0782) (w 0x202420491931919 0x2cd44a891a11ec2 0x2cac32f864f11f6 0x30c464d838f1266)) (q (w 0x443848135156a 0xa440fd82bd148e 0xc457b8aa3091e 0x2bf4530809522c6) (w 0x474c414854e8023 0x256337867f0063 0x1a4613882b0061 0x25482f81af00e2))) (q (q (w 0xbec1c1409582fe 0x9ec04a800a826b 0x7ee76680959ade 0x4215bcb450775) (w 0x3d5404a4011854a 0xe6c5218a7502be 0x29342bd8d6e812b 0x256c0de8d8a854b)) (q (w 0xaf64fc8a0516fa 0xe6c22e815f03f5 0x2ad4171ca4703f7 0x1114217844714f2) (w 0x27fc77f915886e3 0x150465b8b0d12aa 0x2a3c2208a6115e2 0xe0e0f28eea86f3)))) (q (q (q (w 0x7ac06c820b0451 0x20a48bb8f808417 0xe841f1919f0836 0x24ec0898c5c8727) (w 0xf4613d8d6e872f 0x226a0dec9510379 0x362c77f8f0b0d4a 0x27e45028b7d12b6)) (q (w 0x1256336854e88ff 0x125224bc681119d 0x218c4ee913b0f36 0x125653384031042) (w 0x109c21f843d22e5 0x71c58244d590fe 0x44fc42d885906d2 0x2cac4a7828f091e))) (q (q (w 0x13520e3ceab124a 0x211a26ac4291a22 0x27543c1838f165a 0x13761b182531c02) (w 0x109c24b91990929 0xb3c2fc8cd2892b 0x1ff41cc87470ffe 0x2405c90ca8aa7)) (q (w 0xe6c2118943000a 0x15564c187a90eee 0x460088fb50041 0x460088c470041) (w 0x692010c38705d9 0x125c51f41a583ca 0x3f48678a328aaf 0x317c78d8bc70782))))))) (q (q (q (q (q (q (w 0x111c22284270c66 0x1e2c41945598732 0x7ec53c45798cbe 0x10463e984108af7) (w 0x78e2a7806d03c5 0x160e7578ead173d 0x16ae0f580d902a5 0x34c2d7c38d0769)) (q (w 0x17663eb85bc81a7 0x36122eec82121ed 0x8ec4d2462390ea 0x18ce11d89b08c5f) (w 0xc2337c7590e39 0x116c617403188c2 0x1a8e30e8c968d3f 0x1a9a352c23b1f75))) (q (q (w 0x1fdc83246a78476 0x182630986088d93 0x2b0a368c5710e85 0xfe47e246d38746) (w 0x1b963a48dfa8dc3 0x281a055c3990155 0x8ec5d0470d8912 0x1d0e21a8bca8e3b)) (q (w 0x45023b5c15f21d9 0x11846dc479d887e 0x1f6e21e8e268f67 0xfaa409c44d2351) (w 0x11347c643eb8746 0x2160428b3c9097 0x1682428c44b1699 0x3b040bc45a18932)))) (q (q (q (w 0x217e08d8e7682f3 0x35ca44bc3fb2059 0x8ec58f48c78476 0x235e11d91ae9197) (w 0x461a46cc44d212d 0x10f41d648df87f2 0x23fe3fb90e6875b 0x3820cec23b0339)) (q (w 0x111446440e1887e 0x24f62fd8db09247 0x1e72372c7f50dc9 0xfe43ed479d87f6) (w 0x16863f885a08fb7 0x231a42fc5ff10bd 0x8ec86f48c787da 0x3861fc80e0928f))) (q (q (w 0x28ca491c35f1245 0x23124a7c46508c6 0x320c1ed48c58b22 0x2df459581c3037e) (w 0x25a628085be837f 0x25ae09786131fb9 0x46fa4b8c2010369 0xb448c44983818a)) (q (w 0xe6c410845f02ee 0x5de240917f09b6 0xb462408489193d 0x136e1fa89310b55) (w 0xf0c5f08133189d 0x293a498c3e50782 0x6f24d2c3ff07f6 0xa4466385a11656))))) (q (q (q (q (w 0x348c76441bd871e 0x25ac57b45a1871e 0x2a8c1cc8a2b15be 0x443f887ef0fda) (w 0x404569496b951e 0x202415982b49353 0x2fe453c49b18e4e 0x2c03e907693ab)) (q (w 0x3cc413d8269040a 0x25ac5698a790c32 0x19444d883990756 0x26a442784cf0fda) (w 0x8161d5896b1456 0x9b413e828101d9 0x26a410283c3078a 0xacc1cc83ab12d6))) (q (q (w 0x28ac3288727105a 0x3b642784cf0fda 0x20da102c7490429 0x1d243778715137a) (w 0x3a5c30d8b62842b 0x9b6416884f099e 0x28a22b0c5611e85 0xeac4b58a2104da)) (q (w 0x3a5c57b426d81da 0x468a076c0ed0c33 0x22143f787ff0c26 0x213c26780ed004e) (w 0x20b415983ab12d6 0x33cc57e40ed84da 0x1fb43f7c65104db 0x2be24d4c84f099e)))) (q (q (q (w 0x3b451589a90e6e 0x2da430991c29363 0x187c10f49df95a2 0x26c4679802713be) (w 0x25ac42784cf1352 0x28ac07682b30756 0x28846018a1481db 0x87e07683ab12d6)) (q (w 0x2b4c30f826514c1 0xeac4b5821f01da 0x87e4b58ad281db 0x23ec20542658756) (w 0xe3c0de8933031e 0x2ad42718c311936 0x2bc44ea81450522 0x452415a80531546))) (q (q (w 0x20241598a2b01da 0xb320a2c7ed0e4e 0x317412181131b6e 0xe6c5958907078a) (w 0x400c55a895112aa 0x63e14883630b42 0x2a8c0c78d5b14f1 0x3b4349814500a6)) (q (w 0x40451a82b30c3e 0x1b1430c8a2b04ca 0x213c267882d16c6 0x14e51582650c3e) (w 0x9c6c1825119fd 0x133c159805304da 0x99430f80ed109e 0x300c53040279456)))))) (q (q (q (q (q (w 0x9e132802700a7 0x3b634286730061 0x19420a2c52f1409 0x63e30986251526) (w 0x8ec0dec01115a5 0x41fc0e3863284a3 0x24945028a111656 0x123c11d8eab11ae)) (q (w 0x71e404844107da 0x29fa10fc251043d 0x1fc45498a8d0c12 0x32ea132c84f0fda) (w 0x9b63f287e10096 0x32b42a788290849 0x2fd433586770cf6 0x4ac093919d04da))) (q (q (w 0x2ad41d083e507c6 0x8ec32884810912 0x29841fc86ef0e4e 0x4702095c84f099e) (w 0x1e2c5868dcb12aa 0x41fc0678d8b1e9e 0x27045028a111a2a 0x2024220823b0a5e)) (q (w 0xaf40b2426d87f2 0x2b7c55a826d148e 0x1b142c68597128e 0x8ec42784cf0ca2) (w 0x29e41fc86ef0882 0x291a0b2c809040a 0x192433d8837028a 0x4ac0b28bf5028b)))) (q (q (q (w 0x41041028aa314f2 0x4524530854107f2 0x213c2678651031e 0x2a3c40484410476) (w 0x28ac10f86ef0e4e 0x3fc020412b804e 0x133c30c86508083 0x4ac547823b109e)) (q (w 0x4ae57880271456 0x213c2678c470ca1 0x2a3c0958a2b0476 0x133c3f7412b804e) (w 0x29ba0b2c23b109e 0x2fd20c7ceab1756 0x2a3a136c8cb0b1a 0x4ac0138a2b02ca))) (q (q (w 0x5967a086508257 0x99642784cf04ca 0x51640484410289 0x8ec42784cf02c9) (w 0x28ac10f812b04ca 0x20544654027804e 0xce019800a8257 0x32e20b2c78d0cc9)) (q (w 0x87e1ff84450f1a 0x71a132c4731e09 0x2e5452341c7a082 0x3cc00542bd951e) (w 0x3fa45da43ed9fd2 0x18263778bf48b43 0x138a1f6c3ed0b9d 0xfec0f580d71836))))) (q (q (q (q (w 0x41403689708b9f 0x1f842cd8c670016 0x1996230815f07da 0xda450286532045) (w 0x14be220879d0a5e 0x29e4523867b0cc9 0x226c49788968ccb 0x19de2968367140a)) (q (w 0x18a23cec1050369 0xfec0f580d7087e 0x1fbe4a884e28c53 0x232e5428a930021) (w 0x37ba1c9d0570725 0x235e44b88f10196 0x256c4978eff1992 0x1862478c44107f6))) (q (q (w 0x48230cc0110fda 0x7ac3f749478476 0x61a4b5cc550fdf 0x32c2b041878fe2) (w 0x2b046b081c30c5a 0x2cd42058d8b1682 0x254c49f8b7d160e 0xfec11d880912a2)) (q (w 0x15861c484890882 0xfec0f580d71b81 0x2d9c829866092e3 0x235a4d4c6170b2e) (w 0x158246bc44107f6 0xe4c1f2456192e2 0x225c1c143938742 0x19dc4ad892f09d2)))) (q (q (q (w 0xfec296825d140a 0x124624884930882 0x423a0b2c25d02c9 0xd7c33b895b03ca) (w 0x14b412e829d140a 0x199a14ec44107f6 0x371438d8d8b0c5a 0x2834205907f191a)) (q (w 0x24d447d8b3512a2 0x122440489331656 0x16446ed4493885e 0x1e244bc452d8c9e) (w 0x19de41d86678f22 0x25c61d082771aa1 0x1f6a4d8cd270775 0x24bc1dd49d581ae))) (q (q (w 0x6f666581bc93bf 0x279e61a80111599 0x281e1cc84771a49 0x2ba42a081f70991) (w 0x324a264c9a5151e 0x4845424a0f84ae 0x418c7424a13909e 0x291c5038aa2942f)) (q (w 0x2b7c574870d1e5a 0x21fc26a84948e1b 0x135611d8a8e892b 0x281e542823b1425) (w 0x4250cd0851d99 0x1ddc21144d589aa 0x3a61fd80e8943b 0x19a42f04a27827a))))))))) (q (q (q (q (q (q (q (q (w 0x4742f0c8f91a6a 0x122450b4669891e 0x186630c8ad2942f 0x28a622e845b1465) (w 0x2bda521c279004d 0x311c74b8a61056a 0x116c53c8afd1012 0x2bc48d98a60856b)) (q (w 0x290c3108bdb15fa 0x293e15a8ab50912 0x1c5412482f513b1 0x176c30142498a0a) (w 0xe47b880d5029e 0x3d3c377885b0492 0x122457b91490fda 0x24fc0f58af1102a))) (q (q (w 0x254c4dc895116fa 0x9c38d895511aa 0x257c74b8c4714c2 0x22244b989991226) (w 0x194c3c5896112f2 0x254c59a907f106a 0x2bf477e8af10e36 0xad455a8815149e)) (q (w 0x169436284271486 0x18645478f41004e 0x1e2c29740d59f6a 0xad612880d48493) (w 0x1994560907f0491 0x2a8c4788491140a 0xa743324249838e 0x71c55182490b9e)))) (q (q (q (w 0x41fc3158d3a838f 0x24fc4ff840b1582 0x3ad44928b0d1182 0x283c4948eff1e16) (w 0x2ad424483890ac2 0x2bc42a08809038e 0x18842138afd14c2 0xad406a83fb0756)) (q (w 0x19243374249804e 0xa765608dc50f06 0x23c456f88d708fd 0x5145029153125e) (w 0x92457e8a61053a 0x3541fd823b084e 0x92662382b5004e 0x291c4e080d713bd))) (q (q (w 0x2ad43c184651a2a 0x16343f0812b1622 0x2bdc33c86ef17ea 0x15045308ad315e2) (w 0xfec1d584272292 0x35411d8011004e 0x1884124887f1a42 0x1884124887f100a)) (q (w 0x356124887f19da 0x296a095c4cf16c5 0x48c3cb8a570126 0x4f442784cf07fe) (w 0x48e06a8427004e 0x213c00888551869 0x42645148ab48493 0x295c565821f142e))))) (q (q (q (q (w 0x20241248acf159a 0xa7606a8427004e 0x213c56a8c2d0021 0x2a4442a8010856b) (w 0x11fe5138a851512 0x183c15a81230539 0x213c23f812b0bf2 0x251c06a8427004e)) (q (w 0xa7606a884f099e 0x35414e861b0255 0x2efc370429d909e 0x424406b82b688ff) (w 0x4ac30d8122856f 0x28f2091c0d5109e 0x285c55a845d2132 0x2da45658acd1426))) (q (q (w 0x213c26790af0492 0x3542138027027a 0x48c14e8e650493 0x12463ac8c008247) (w 0xad2091c123053a 0x35442784cf0f3e 0x48e0918afc853b 0x2243af887d0491)) (q (w 0x3004013813d0246 0xa72124c1230ebe 0x48c3af82491802 0x92642789e68247) (w 0x2c5400880d91b41 0x254c5658a3f0c92 0x87476f8a1721e6 0x117c23b82d1156a)))) (q (q (q (w 0x48c4168427099e 0x9c1ff813d215e 0x232a14ec0d50492 0x4456542b5909e) (w 0xa7455a8d83142e 0x48c213884f08be 0x354124802707fe 0x2a4c09082b48493)) (q (w 0x924090c84f099e 0x9a124c0d514c2 0x1c3455a415b82b6 0x48c06a802708be) (w 0x2ba2124c15b0492 0x924547429d81aa 0x29e44ea8a468493 0x2b7a15ac46308ca))) (q (q (w 0x109c15a8ab5142e 0x48c530802703ee 0x56e124829d02b6 0x92642088430cdd) (w 0xb465ed861b0379 0x1fb442d415b82b6 0x3b7c4a88af716fa 0x2d9c34b8a6107fe)) (q (w 0x210c0158ff30a4e 0x109c40087ff0ea6 0x8740ad860f105a 0x354013813d08ee) (w 0x2ad440a8489099e 0x14be14e812308be 0x2982124c2491c35 0x9c0fb8a8f056a)))))) (q (q (q (q (q (w 0x173e2648ab4856b 0x35414e8027056a 0x281c12481230a5e 0x354267852f09aa) (w 0x183c5ed815b0246 0x394c5bc40d582b6 0xe6473f807f06aa 0x3a5c73f8e730247)) (q (w 0x56e731839918be 0x7ec59587ef148d 0x123c08e8a7907ae 0x2a8c57882050522) (w 0x7ee4048adf15ee 0x2bc41c784931a69 0x2ad48bf8adf1546 0x360c362802703f6))) (q (q (w 0x7ee57e8a61109e 0x142124c37115f9 0x14dc0508a810212 0x7ec3ac850d0a7a) (w 0x186c2d285230492 0x3540ad90c7037a 0x16820adc027027a 0x56a0fdc7e50e06)) (q (w 0x6f430d812b1d2e 0x9b455a415b909e 0x15040a286ef038e 0x45245308af715e2) (w 0x18840ad89a5151e 0x9264048027037a 0x28402886df22d9 0x33b4136c53d0a6e)))) (q (q (q (w 0x1eda14ec7590a1a 0x27fc4f1885920fe 0x2494586807916fa 0x283c77f8f0b1d6a) (w 0x71c55a84890ac2 0x9c4d28af10a82 0x188414e41c79012 0xad62208a8e853b)) (q (w 0x148c57e829d0492 0x56c09e81bd1d2e 0x213c0954249804e 0x56c12481210c36) (w 0x940118f688243 0x14f429b80a100a2 0x467465e40238a1a 0x12245bc83e3156a))) (q (q (w 0x1461cc80d50902 0x46cc0adc9450015 0x290c0288a6115e2 0x317c7a08b830212) (w 0x165c5ca80d51cc6 0x146090860f0c32 0x2a8c15e848f12d5 0x144530859715ee)) (q (w 0x186452183ab0c1e 0x183c72a80270242 0x2a3a028c3710242 0x1822124c05104a2) (w 0x71c5788541028a 0x2a3c8a48a610476 0x165c02889a50c1e 0x51601382490242))))) (q (q (q (q (w 0x26a450f81331899 0x38dc2908c0f04da 0x71e30785970ea6 0x39940e382b50289) (w 0x9c09e80510492 0x484307812b0242 0xe5c2f84051909e 0x271471c86971396)) (q (w 0x1bbc62a90dc8243 0x14457e412b8e92 0x516284854e80a3 0x3ed402841c78b9a) (w 0x9460048d068493 0x395c5698dd30021 0x48c7074011837a 0xe6462f88011cfe))) (q (q (w 0x5dc02841bd9cc6 0x186c3ac802282ef 0x47447c8c5c8047 0x2a8c56f8af70bfe) (w 0x431c1248ae902ee 0x35430d81bd1b06 0x9c09e8011109e 0x17fc34e866882ef)) (q (w 0x360c52d8a5914a2 0x452c0bb426d909e 0x4f40de90c704da 0x186c12480d5004e) (w 0x415c88141778022 0x2ad441083a1083e 0x9c09e84810912 0x44dc2cc8b22837b)))) (q (q (q (w 0x291c343815f07da 0x2ad47c98a79087e 0x13242a0869d11be 0x2ba40fb8adf151e) (w 0x298414ec027134a 0x4f42918023037a 0x9c0bb861b01aa 0x452c12480510022)) (q (w 0x1a4c14e41bd8022 0x9b406a85230046 0x5dc0de8249134a 0x4430d8027027a) (w 0x4430d8e5500a2 0x20f466d854e82ef 0x8dc3f5881d103e 0xe6462f80f50b2e))) (q (q (w 0x5dc30d87ff1cc6 0x6f606a80510022 0x250c21180b9018d 0x31e1d0854d0efe) (w 0x8fc0858a551285 0x31c3838009000e 0x1ea2063c3a11042 0x44dc1f6877302be)) (q (w 0x2ddc063868713ae 0x6f42e785970742 0x186c06a813d109e 0x92402881770022) (w 0x4430d8bc1004e 0x2bda028c1771cae 0x123c5788aa30242 0x165c30d8e651546))))))) (q (q (q (q (q (q (w 0x412c290851b218e 0x924008884f00a2 0x29840bb8027027a 0x2e62013c2d10023) (w 0x1782028c3991572 0x31e08e85ff0d3a 0x460089013004d 0x39fa013c5ff16e5)) (q (w 0xa4c6a140d58462 0x42e1ec83db052a 0x56a090c39919d1 0x3d120bbc27b178e) (w 0x92c65941bd81ca 0xeea124c88f13ea 0x9b612480e704b6 0xa761c48fb71681))) (q (q (w 0xc682f80710061 0x287215ec82921b1 0xbbc64242d19052 0x203402b4371872a) (w 0x29e46868af080af 0xb1415243978736 0x28a45188a651bc2 0xb3412183c8854b)) (q (w 0x157444843d787a6 0x20dc41d8bd71016 0xe5a244cb3500ae 0x45641cb448f8f16) (w 0x1326514912e8927 0x15c63c88bf1625 0x14be06484c889ab 0x3bfa2b0c2f70de5)))) (q (q (q (w 0x31122e7ced719a2 0x123c41d45db9452 0x124e02b84930cbe 0x1bcc76c878505ed) (w 0xe5c27482c70596 0x13341e983cf1a86 0x228c4dd815302b2 0x27e450289ff12b6)) (q (w 0x1e448884030926 0x150c2bf42cb8b9e 0x1b5408e84938d5a 0x234c4d5815320a2) (w 0x173c0088657180e 0x3c744e5872c8aff 0x1d8c3b38e69045e 0x3d5441a827d0f06))) (q (q (w 0x89483f880b0dee 0x35145a188c28bc3 0x2e7c32f88370fa2 0x14746a185e105ee) (w 0x24440ac84cd058e 0x15c460896d00f2 0x147439642f7823a 0x3d5413e8e691e3a)) (q (w 0x1e0c3b287630d3e 0x180e83f880b106a 0x18265cf865f1bf1 0x234c4e18b150c06) (w 0xf3c53c82f711a2 0x100c1ea83d3023a 0x25b424085db054a 0xbde1ae80571182))))) (q (q (q (q (w 0x3c7414887f50c05 0x1a7c7aa827d1cd2 0x41fc40588350f06 0x2c544bd8a790c12) (w 0x2344469898f1386 0xa941ae82f702a6 0x23044b684810bb6 0x10844d180570d52)) (q (w 0x39a43958f1c85ef 0x20d412182c90f06 0x202c2f086f71eaa 0x1474304822520fe) (w 0xf541e983cf1a86 0x54c0ac84cd14f2 0x270c58a88d512f6 0x25444a98955131e))) (q (q (w 0x15c35482f709d2 0x15fc16588c112da 0x10844d188a112fa 0x12042ed82a50b9e) (w 0xb26514852f0022 0x1074165c82715fd 0xbde1cd88bb05d2 0x1bdc296855b173d)) (q (w 0x350c17b87d10fae 0x13341e983cf058e 0x2624274815302b2 0x28144ff895b1146) (w 0xa942e78a290592 0x14bc00884810bb6 0x14bc20185cf1952 0x4424085db054a)))) (q (q (q (w 0x203432788c48593 0x14b643c8c5885ef 0x2e7c32f878b1075 0x2ba22bfc05720fe) (w 0x25457242e385c6 0xb8c53c40959452 0xb2616486010bc3 0x180e60389ab209d)) (q (w 0x14bc16481c90bc2 0x29a419e8a368593 0xb2424584c90156 0xa92164ca290902) (w 0xb241ff82a58bb6 0x3ee2164c4810022 0x3dda105c20b0fa6 0x65c046800f0ac6))) (q (q (w 0x263445188ed02b2 0x364114883b1a8a 0x157c7bb433d8cc6 0x65c2df808d001e) (w 0x228c476898902b2 0x36419e8a0513fe 0x3514114433d8cc6 0x13a44a98b15166a)) (q (w 0xcf633180d9067a 0xf4c387850309a9 0x23544c4814f0b7a 0x239447482e9116e) (w 0x123c20e839702de 0x21c22d8c69032e 0xe6c1b58a79011a 0x198c41d848101b2)))))) (q (q (q (q (q (w 0x1f4c3e88807091a 0xe5e16482291016 0x2e408682c51891 0x2932297c45b18d2) (w 0x1e0c29745bf97b6 0x8a441d8397100e 0x63424085a5027a 0x17e42df835d0cc6)) (q (w 0x396a1cbc2c9067a 0x64c0b78c69104e 0x16fc1cb8a0511da 0x198c06c84810022) (w 0xe5e164833d0bf2 0x15742b18be70b79 0x15fc3e9880b0f26 0x198c02b82291076))) (q (q (w 0x10143e685bc8ac7 0x23b44c48193032e 0x23842b18a0513fe 0x3641cb83690842) (w 0x123420182c90cc6 0x29c489c8c58872f 0x31a453e856394e6 0x64c114816f100e)) (q (w 0x176e33188e7166a 0x53c2f0c015007d 0x22ac2528075038a 0x16f444889731296) (w 0x5bc0c988e91312 0x14bc22d8c69091e 0x12042d2813d0b7e 0x15c06c818d0806)))) (q (q (q (w 0x123e331883b0f06 0x262426a855d0b79 0xafc01c82e9016a 0x107447288e9058e) (w 0x71422d8193029e 0xda46548a790382 0x1f443e9880b091e 0x8a463c883b100e)) (q (w 0x234c2fc86630736 0x254c274839706ba 0xcf430085fd0bb6 0x120416480d90806) (w 0x21c65440398022 0x23b40c981970382 0x13a41cb8039140a 0x18042fe85db12a6))) (q (q (w 0x3642408011067a 0xe620182c90cc6 0x2c546038f2f0bb5 0x21e33180d90022) (w 0x254c01c833b09d1 0xe624082c9010e 0x21e4c48f2f1021 0x31a40b7819311d2)) (q (w 0x198c06c8229100e 0xafc04389fe857f 0xe41fa83ff0672 0x4f416480d90cc6) (w 0x117452340398902 0x291c4b88aa2810f 0x2bd215fca610d2a 0x117462f42c992e2))))) (q (q (q (q (w 0xce64138aa71496 0x2a9c525878d0591 0x201c413883514ca 0x23bc3fa87ba8593) (w 0x411c7b586f711ea 0x21aa19ec0dd0b5a 0xe5e1e38ef310f2 0x5640429087062d)) (q (w 0xf5447a448f85d2 0x222c5aa86f7029e 0x296a1eac8b91ed6 0x34a462c44d59a16) (w 0x260c26a8e5b0a5f 0x16b63768a470fd6 0x2142dfc013062d 0x23d41e785db829e))) (q (q (w 0x16b447787bb0fea 0x123c2fc85a707aa 0x199c174880b067a 0x21c20f841d12f2) (w 0x195c1cd84810b4a 0x279445c865f0c9e 0x2dbc532433d9182 0x22da304c82707ab)) (q (w 0x21c19e841f02de 0x195c304839b0902 0x2804451891b067b 0x23244fc8a0513fe) (w 0xd9c008864f0cbe 0x123401c83630676 0xc5c12183c68c33 0x123c06480dd1ff2)))) (q (q (q (w 0x123e174891b1146 0x8bc1e98b5502ad 0xc5c2af85b70fae 0x8946cb83970486) (w 0x228c1838f6b1116 0x27fc4c48a051236 0x22dc20e82e91172 0x1824043841f02de)) (q (w 0x8be4fc839b0902 0x123c11780dd12d1 0x10744ff8989140a 0xe6c2408609010e) (w 0x90c1cb422f87aa 0x3fe44458317044a 0x97c38b448f9172 0x1cac4f4874d0b52))) (q (q (w 0x27e44e183d3079e 0x176c3fa89ff1376 0x1ebc3dd848f01ba 0x25e440585ad11de) (w 0x246c4518a010b4a 0xba44f289d1140a 0xbdc33389f9116e 0x269c3558a0302de)) (q (w 0x14742fc83d50902 0xf7212fc8c112da 0x21aa115c7cb0456 0x123e6cb83cf9a52) (w 0x22e4183888b044a 0x107c0b788b7083a 0xe6c2408609010e 0x15922afc3d513f2)))))))) (q (q (q (q (q (w 0x97c2af850100b6 0xbdc333822f0b02 0x269c4c0816f0d56 0x21c460841f083a) (w 0x280c1cd84810c12 0x230402b867680b7 0x2604249422f80b6 0x413c36a88c1134e)) (q (w 0x97e3008a03135e 0x2324249c7911075 0x97c02d450180ae 0x55c06e8b5480b7) (w 0x16c2fe811d1e5e 0x28144ff88a31312 0x4424686190a02 0xe41b1833b06ce))) (q (q (w 0x317c89a886a80b7 0x21c304841d1b2e 0x8cc1e4425f8736 0x21c304841d04be) (w 0x1614054425f8736 0x624040806b0332 0xe5c32083010a9e 0x16b447787af10e2)) (q (w 0x1d8440583170486 0x22a4458896100be 0x107417483d5007e 0x21c304841f0172) (w 0x16fa035c0370736 0x1074174806b001e 0xafc1cd80870c12 0x246c0a9814f0bf2)))) (q (q (q (w 0x16945028a011146 0xc1c1ea825f0192 0x3cdc1218e6280d7 0x2c4c02f8225062e) (w 0xc5a1cbc979116a 0x16ec1cb8019003e 0x20d43ea87d3016a 0x2a722afd06d0192)) (q (w 0xafc2af40ab8156 0x23444698917162a 0x1074174816f02a6 0xe6c20f80b90192) (w 0x2d448b83968abf 0xfc0a788d111a6 0x2d64bc88ad0192 0x2042c38d290dd5))) (q (q (w 0x2c18083030a9e 0x34086910b0332 0x4f441a87d5016a 0x2e4174816f0736) (w 0x169c15f906d0156 0x97c035855f0bf2 0x107465481b7038a 0x197c30483d5083e)) (q (w 0x169432486570c9e 0xc1c1cd84030902 0x1ae043833b06ba 0x1f4c3c18c910b79) (w 0x2c5459a88371076 0x2a401b814f11a6 0x67c0cc854f0b0e 0xc0c08680810306))))) (q (q (q (w 0x2e424780070602 0x6dc0e280c9195e 0x107c20e8ca904be 0x4f430483d50156) (w 0xe6c20184810b4a 0x45a482740b5810e 0xfa0cfca03135e 0x228c0ab8667115a)) (q (w 0x414430189b301ba 0x20ec28081c50392 0x2d4300819f00ae 0xc1c201801100d6) (w 0xd8c19d836706ba 0x2a9a02dc05b0072 0x2f84528406b83fa 0x1ac24782392142))) (w 0x182420f841d20ae 0x5ac0870736 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,33549388792942766262992900),(8,1040449),(16,93090424327065744735379481),(17,1031441425945133208),(19,106390158035981836828803097),(21,66498742336053757865033852),(22,623992509819479402248645484677),(24,66498963701488990584733843),(25,108312969625746),(28,31074375827121371374845593428347322393),(32,7969952794534355280005),(36,7969754636150751002769),(37,65289853522529363233710237),(40,64684468149412624390660248),(41,1744936),(43,1711436583985127484),(45,2085366061267175623088005950436306745083265049),(53,76773726336546218586390582),(55,693273020692386448246155976724),(60,222654191878160),(66,2804112281281264459785),(67,103916399665180),(68,11342643257),(72,12986944728738331762705),(73,4686035998007800537148),(74,68915671615523944908816412),(75,128451320029296518781566984),(85,8264997132317320020022),(90,291313279042481998643132427450720167723036),(95,963870387829194903),(99,314472436869225418940884639769),(103,940927521757140248149421752349),(105,11363577188362517651475),(106,64684283659445092863901845),(112,1072075721021270115724938166301),(116,810731500172943385),(118,8154420250116200046739),(122,117110136389781),(133,51509978416033109481407974467386343428),(136,864791196094234681),(143,100059920670761),(144,968378385771700377),(145,7896030721797044502677),(146,972864941223780499),(149,2408773159171670316784317480247245003873919012),(154,58035339221018021035573392),(157,534854781218009700555769921681),(159,7140255034235639892578951104208921),(160,160950945671151469603959529481),(161,38388006895679902000291865),(162,128657491927237),(163,1384532),(164,473729549459023703516738106775474431811604),(165,6936791018365974118546),(166,1153060609606516829),(173,815242252062326828),(174,14499703850169487016021),(175,102815948365981),(178,314474552747727231760135004205),(180,1126024166354935955),(187,6936791018366175485996),(188,9334867682519354245148),(192,9445872513898734067869),(195,68626101373420936270873776766623088695),(199,31133566376635756515336233),(200,693275741697817789794676277265),(206,68625776815248360883736366296930377781),(208,581889249377378466800635969682),(210,1765446791144415257),(212,125906229436562),(214,14056689230934337560596),(220,6491148536387841599699946125541407),(222,93090424349583742737874973),(223,1022576860198207726905341501467),(227,8634067138275356352722),(229,130869688240410236721250326),(241,4746640986165563224307073222344837),(247,11843372712350867529757),(252,71636418715908711663075461),(253,8523418200130002264245),(256,123706736386205),(258,37783433332437438158970921),(261,309511609325615847861299388438),(263,42540407624142288468943024263680868510),(266,2535603288959610947528625515470884),(270,1008911880453062808),(271,309521885785522502704942096409),(273,10404346509172259651611),(276,14020088513048594620445),(277,93695403727692174589190166),(279,42296248631561070527504931692464115252339021785934269379432925508056549367824),(285,974901),(292,983017483092640513862955843588),(296,69521167552051121539424403),(305,130857387704535),(306,99517413490845),(310,8052879221495981032252856479358994),(316,4362543129),(322,1153060607123480733),(323,127005875314844),(333,869297544702009501),(334,2535603293492972045578098318942228),(338,57430876329199257910575132),(341,76473302856242410617045036),(343,2535568624824531810044838058237984),(344,126456052408487),(346,98964435640381),(347,2576175533992248476084346934239257),(350,8670816494189718904986),(354,815242252061605928),(356,517270906041452984462700711305367318233116),(357,16845856894),(360,8744815140217403359386),(362,1139534964633067701),(364,340313939899394405289366137799314640388124),(366,9445872482560438100137),(369,842272647731216412),(370,70126220802705890684903560),(374,93090424327065744601137177),(377,1022575348745992497062811754531),(379,15827869416879370706970),(404,11363487116369903132708),(412,75866995078334452955791388),(414,52846984193165147254090765849676085335604716516688599804768741414006550286679195854774288),(422,103916399665196),(437,1807988108998335512592),(438,17248010304),(439,71334482607099957166186636),(440,94905362591999278646140963),(442,1153027620029669533),(444,2542529983852997549367354851815330077940629529),(446,1044941227764777105),(448,25692072022796068251238425),(449,1783461189653897241),(457,569517102613233836670638686360),(470,160950945412861018827674296340),(472,38387305919409498479771664),(486,990909029164441747),(487,1148555359906414688),(488,842272647731642501),(490,139646433230888),(491,402925562963774673818877535951988281499656),(495,140752455393491),(496,1384534),(501,75564874335441879613857942),(502,8117540287063797285021),(512,13134568225872583958569),(514,10404346509174138716187),(515,732891937394475107832152924165),(518,83567246254105),(520,56494705144215067146147939322301743124),(523,584365431650461100515561529484),(525,855787295844155546),(528,220455168622608),(545,102816485286045),(552,15385138550811373772820),(575,11400380600668360351776),(580,126045311546572743385980988),(583,77078245228247963340652640),(584,1876181),(585,14020088496555383291949),(586,9335065914029608804413),(587,1153060607928787101),(590,14093884494344469569567),(593,12282388612),(604,63144617656276779036442570165806620713),(605,304565894498710806495960145956),(612,842272646053068828),(613,6973684503757633945628),(614,693273021504043192437245681669),(618,8264988121268163969064),(621,19607898000342084483055836563415179286),(622,2854839792709289991304654722682005873475559465),(627,6936791018365974192274),(629,17248559230),(631,77681453772975112344248470),(640,63140865328790619722257582722134679582),(649,9261296970277437530260),(652,67707668128637990832971832),(660,67706782698449197528252444),(662,1148555359034204350),(663,9408965501208202035296),(664,8560266639634079228068),(668,972895181216448648),(669,106114550341789),(672,125356406538277),(675,222658218901580),(681,27040635035123883594567068922810166021522561638420),(682,344407298506353646263307657931345695670428),(683,77380587521265140666908700),(684,6752323551234089263128),(685,12544182333624451440660),(688,562195986046418829164042496053483441258531),(689,631424984909807290943185535020),(697,8154384221869138354346),(700,14020088513049668526157),(701,1013412732643549228),(703,940872212515377107931135983632),(705,31060032041904991241058489980255164786707058032656),(714,14757800630218742456338),(720,8117540287063797440674),(725,693273021504083733080027897878),(727,11363464596172608536595),(729,846776247359053957),(730,17114833065),(732,19607898005299889564447825843500253192),(736,1139548159779242141),(738,1139539363417915549),(743,26598766378489943393730577),(748,12544231877068844466196),(750,139104060186811),(752,1188988237461454857),(753,103367511400512091415044121),(758,102763306745121806009704468),(762,633902377437122862257838407832),(763,619027450555939877797932449947),(769,309514329740841448295486398484),(772,1130506319263694888),(773,1148541614803312800),(785,1148557008570163405),(788,2398355982999265452057),(791,11437260579666835972134),(792,139103926198429),(793,11437260579666835972118),(795,995415928669397190),(808,1144037463540572278),(816,140753059455191),(819,1837537374759501869),(833,27808540860932401333182483),(839,1135030266232471708),(842,125352715067437),(849,117112082473093),(850,25691961333322227715874838),(851,25691703047370651400871958),(855,1013430327178879174),(856,1153061707440677054),(867,765076263939606970228950638612),(868,26297272802366881110859801),(869,250091696476507745731731668997),(872,76473302842704113206362140),(873,1040449173949014168),(882,13208364209366676987945),(883,267426182052009765736313929769),(889,124825317342716425280978979),(892,94019318333572),(908,1891581670873464892),(910,217896187293811511616619069460),(913,1062975419295498403),(916,6936791021115491385477),(923,1892505),(925,1134990677303042088),(929,37782510914145868839157785),(930,1148547113099509926),(935,15504023768),(938,106114550341785),(948,99516876365868),(949,8117409660681015500948),(951,104465886945443),(957,77380661294717442215755945),(969,4021867644610805334060),(974,66498779238544706290942085),(979,138554371768492),(982,17114816716),(985,463042169349179571497212215443),(990,1148557009174143198),(995,9445746397715736690781),(999,1139541012685103261),(1005,2398315445104255696916),(1006,15938536383717355175986),(1007,93696104703966974746763283),(1017,343041848540524302536541294800240064397445),(1033,37782510923167361946525725),(1061,38388006855146403896139805),(1064,37782658519622006639837229),(1067,14093884496544902397999),(1070,32947139699608022897991717),(1071,292183168932578194416992460808),(1073,1153060608666984621),(1079,1148524020469473449),(1091,4021768548372814381060),(1093,216056316706820),(1094,27202085455049552476389380),(1095,218255339962372),(1096,220459195646028),(1097,128450877253388956818538501),(1098,224852409729028),(1099,119997251354087041779662873),(1100,765084727195193116863389728804),(1101,217706389553168),(1102,3481897),(1103,309514329408723493776458547220),(1104,213858098855952),(1105,3547417),(1106,943348697684101032893089464342),(1110,3350793),(1112,3219725),(1113,3166831054731258442075770483596567635896172548),(1114,3350797),(1115,15237393441090730926099),(1116,215507366297616),(1118,3911160153072286081028),(1119,124825206662251983023669283),(1120,224853215133712),(1123,19647332235249081842450464),(1126,250090487439994155861417541637),(1127,1153060607593242781),(1130,3449113),(1131,119997251354087041779703833),(1132,314474552489441284032781615133),(1133,1031430429688086701),(1134,3219739),(1137,3350811),(1139,3416349),(1141,3514653),(1142,3547421),(1143,128452869835063674763231274),(1145,15385134061506068627506),(1147,3481959),(1149,3416379),(1150,3186983),(1151,2474696634190365848155684715511833),(1152,2679079),(1155,3449129),(1156,2109509264084285687177835008262164),(1157,3547433),(1158,3219755),(1159,742796666782169733297973993489),(1163,3416365),(1164,3481901),(1165,3547437),(1166,2535603285634585296712882928779284),(1167,11342413888),(1168,10847144907794660253733),(1169,940872212109508208661860032542),(1171,309514329408669446731498463249),(1172,314474552304820703316169605156),(1175,3547445),(1176,64986773413811675177828521),(1178,3449143),(1181,3547447),(1182,12544222867120810532893),(1183,3383611),(1184,11363464595622852927529),(1185,619035913036677177452637946002),(1186,99516876611628),(1187,9371954912322101698613),(1188,1769969634238832644),(1190,3350847),(1191,1139514622123278364),(1197,3547457),(1198,3219821),(1200,216061149134924),(1201,3252549),(1207,1040453574210543766),(1209,217710416576588),(1210,532372554574119449421138993312),(1211,139101174472732),(1212,224307486343244),(1213,12617996332616766644249),(1217,117661972979867),(1219,93089686457301145810575380),(1220,3449173),(1221,309517654065484471737709207577),(1223,3383639),(1225,240188780772717486579109855257),(1226,9224214310602019152016),(1229,986391133604241540),(1230,8154447272264659714180),(1239,3514721),(1240,1785000614852978234564148115701768),(1242,9445602263833748283552),(1244,3416421),(1245,3449189),(1246,3121509),(1247,257522056795314166893839196185),(1249,3383655),(1251,990909029164671124),(1257,1130522268021588116),(1262,9445872497403911159852),(1264,7121285482900595490973),(1268,309521886412716319656584380466),(1269,9408708775686597656746),(1270,1148521271623344298),(1271,58488607943028570344134893103644655632),(1272,2576106206328656309979313431003161),(1273,1067470223769706644),(1274,218256615301124),(1275,71636086715060426458071173),(1277,309521885637935054162676383776),(1278,1148520721598988442),(1284,8191345281055680061594),(1287,93091014645395750912434217),(1292,1031427680908845205),(1295,1044962120432017571),(1298,17181630633),(1299,98960409042969),(1300,851283146057285660),(1306,815232904803655741),(1314,1148557006153941175),(1326,314474552636862096642941534253),(1327,1148541614467727558),(1335,11437445230550093045801),(1339,99516809420947),(1355,1148542163887808695),(1367,1908838),(1368,160950341060667709701239373856),(1369,1157541660788949056),(1372,103366241001619),(1375,990910679572709509),(1379,2535568626940742267662800018358308),(1405,9445602263833748283549),(1411,3416373),(1413,1711436585125773371),(1414,3449141),(1415,9445872513899807908021),(1417,3911115109376611991556),(1418,3416405),(1419,2793793),(1420,11363464596172743024660),(1421,3481957),(1422,13171245515396144840740),(1424,16624242828372074685399044),(1425,139104127500461),(1426,1126015367510270115),(1428,1026915284316102803),(1429,3383607),(1431,846776246620889220),(1432,33249445000048514215288873),(1433,17181614233),(1434,3416445),(1435,3121473),(1436,1445724208050700348),(1437,2535603287145631800695834573996057),(1439,14056711752231344865312),(1440,11363757331797856657428),(1441,3514709),(1442,3121461),(1443,93091014622876103306788905),(1445,93091014622876103306788909),(1447,93089501971846011145265193),(1448,8707732492637753811089),(1449,262470491963639807555462742032),(1450,1697280615260121800708),(1451,139100905906204),(1452,15237560108916392214578),(1453,11363460092572981370921),(1455,990910679572750483),(1456,129757741351058),(1458,2535603290470620616562527376277529),(1459,122060220833990),(1461,1126024166355148978),(1466,100065961246871),(1468,104465887043734),(1470,3383679),(1471,106389051217824416216391709),(1472,8449599694789078581381),(1473,117110606307475),(1474,85766269542453),(1475,99516809453715),(1476,127007888580761),(1477,11843246596168608317472),(1478,309517654212968340239942025248),(1479,17181761765),(1480,1153061709319864508),(1481,732891939054745133107468615688),(1483,972894631593811989),(1484,7896030720147173081234),(1485,1135036313747824796),(1486,192971404951628),(1487,3911115109377417396240),(1489,17181630677),(1490,1004422574141300882),(1493,2548021),(1494,102816485187737),(1495,140752992379096),(1496,17181769881),(1497,140200283398294),(1499,17181745368),(1500,105564995911839),(1502,103366643851428),(1505,9445872513899338105005),(1506,97318120980524),(1507,103366240968851),(1508,1139516820744978580),(1511,114852565098906732856778781),(1512,1876121),(1513,12544177830023884120084),(1514,1900697),(1515,126035128795223068785541180),(1516,70126110225840184721735812),(1518,1384601),(1519,103366241058979),(1521,106114751733918),(1524,1032469801304868081667202785300),(1526,626461740068109465145184551058),(1528,869295345141883030),(1529,106115691405456),(1531,140204713033918),(1534,1044961022799683748),(1535,16980443329),(1536,1900757),(1537,1745065),(1538,1607853794636169308),(1539,126035128817739415976878100),(1540,37783433305408145155653652),(1541,1711436584052031547),(1543,1040450275608510614),(1544,17114603689),(1545,1153061709319864540),(1547,1153060609606656197),(1548,1148518522240098457),(1550,160950341060667708600922406932),(1553,16980312257),(1554,19647221536769141228437524),(1555,75564800543957035869487248),(1556,12550824068),(1557,12580949703387970306068),(1560,11437553315291949621286),(1561,963870387090677800),(1563,1475892658180773191684),(1565,106115422937238),(1566,309514329519480519412582621209),(1568,129757876101325),(1569,9445746396616225038496),(1571,1843369),(1573,17181253785),(1575,90720582148242),(1576,9224218816401005355167),(1579,71333560125763489614766213),(1580,9445881521098324631742),(1581,9408979025751650787518),(1582,93695551328666912121233430),(1583,103366375415956),(1584,9298167914030587977789),(1585,1008928926708973759),(1586,1148557009979408572),(1589,1769574),(1591,1148557009039663292),(1592,90678180498030495371919372),(1593,8707908163812835139732),(1594,842259451780038700),(1595,792310943992116007042155880473),(1596,1711436584052031539),(1597,11437553315291949621270),(1598,14056711752231344799776),(1599,93394131665628081068408852),(1600,304564685462062108636824903716),(1602,94905362591999278646181930),(1606,1711437685778645052),(1607,91820295102610),(1609,11363487115820214427684),(1610,131403519107230),(1612,17248010364),(1613,37782732306603249683062825),(1614,91820295118997),(1616,9445872513898734166197),(1617,97318457319582),(1618,122607426191521),(1619,1040457420286353577),(1620,38083487868852574695440400),(1621,106115422920868),(1624,1153060606989271211),(1626,9224241334949502181530),(1627,93090424327065744601022489),(1630,470474041341850409802881228946),(1631,732891636823294734149783724068),(1632,1711436585126092860),(1634,37782916652443498103365680),(1640,2629913),(1642,1044961022799282309),(1643,3514649),(1644,477431043960963088),(1646,93696104717478324525719593),(1647,71334187369106840803901597),(1649,8052849504587070771455789512204306),(1650,93091900251237576618647572),(1651,102761941677051505598177305),(1655,17181630617),(1656,17181745321),(1658,2097305),(1659,2097367),(1660,1008892082800304153),(1661,16980598910),(1664,267426182051991750787713015844),(1665,2793753),(1666,96716463925155532466528281),(1668,141295700901984),(1669,103366241099933),(1670,8449455562006669402260),(1671,1697235575965313212420),(1673,139105067114701),(1674,13134568225872584024105),(1675,1040435979809603753),(1676,11363577191111498047513),(1678,2097377),(1679,71334187369105191335133341),(1682,959370086871089309),(1684,17249067104),(1685,15347983837391013478432),(1686,17181712597),(1687,15101239489),(1688,106114751766686),(1689,1031448572636504228),(1690,93694961032856553415655449),(1691,17114603735),(1692,37782178872765186853543961),(1695,11363446581224343371796),(1696,11363649243207575085076),(1697,16624427273292065200537604),(1698,12544339963460102823956),(1699,1126025815018324131),(1700,97019507036796783646097433),(1701,96718677692073663508447261),(1702,102763306790159455309414420),(1703,108864805871769),(1705,309521886043808464729033637924),(1706,309517654655852345188011106340),(1707,869294244891959444),(1710,1711436585125814331),(1712,1711436584052023349),(1713,633902378470203585729769668789),(1714,9335052420825262547101),(1715,93696104703966975753502742),(1716,1032469801304868079467978063892),(1717,1785000614852978297614542898888712),(1718,1785012995462407642489164067422216),(1719,842272647731773588),(1720,240186059693377558900690329608),(1722,1764730586463366491866564160389145),(1723,968380035307593881),(1724,1711436584387567645),(1725,309512818362206001126114238489),(1726,1866199586675567109017255218135060),(1727,999917329072144534),(1728,9445872482560639344809),(1729,139652339515511),(1731,106389051217823866460577821),(1733,14093884498194169839678),(1735,11363757331797655191572),(1736,1044931881915957393),(1737,96717644530288698027581469),(1738,96717644530287048760156189),(1739,131403183644834),(1741,37783433251347905049411613),(1743,103367511405016791560798230),(1746,9445881489759759892637),(1747,7969961814378463568008),(1748,140200551833744),(1749,93089501971846010809688084),(1750,106115691372688),(1751,7969961814378463568020),(1754,107598235323379625314517013),(1757,8154447273364238590130),(1759,9298226489421435977940),(1761,93998336303003415255498774),(1762,1711437685778513980),(1763,1153061708111863998),(1764,1144019321196298385),(1767,9445881513952169935035),(1770,8670825501388973645981),(1771,8670825501939333521581),(1772,8670825501389309190301),(1774,1153061707172241598),(1777,8744815141316982169778),(1778,9224227824150619988131),(1779,98960409042985),(1781,968378385771675795),(1782,7221300422609028972433430093930532),(1784,1148548761762881719),(1785,102762421323925919114043412),(1787,1071984270166999255),(1790,77380661308244735986876576),(1791,17249050750),(1793,7121298999746791547040),(1794,7121285486199130292377),(1795,2097383),(1796,1049434381964599458),(1797,71333523232275341860118673),(1798,1130524467246309524),(1800,117659959255191),(1801,85838345315541998721253396),(1802,1148547113166889158),(1803,124825391170226766032961571),(1804,117112149655684),(1805,17181745367),(1806,9445872513899338145965),(1807,71637451769616633211142276),(1808,66497856869815823421767813),(1809,17181761751),(1810,797232803100295327),(1812,139105067155660),(1814,103366241132707),(1816,17247993920),(1818,146090526637718666236546646020),(1819,17181761749),(1820,13208332683067693391913),(1821,99517145063570),(1823,465557790725608767023908500180846883782681),(1826,846776247358996612),(1827,12544222869320035377172),(1829,1153060051394281558),(1830,459406197741830160),(1831,1139541013557887076),(1832,7822230224806176006290),(1833,963857191877664917),(1835,1892567),(1838,13134969046789176180772),(1839,9445872513898667016349),(1840,9371999959316109738182),(1841,103366375415972),(1842,1876183),(1843,954852741670437013),(1844,129757876101284),(1846,69520282108335583481053334),(1847,12544222866021097381913),(1848,815241700896677949),(1852,19608080564318087995829644182501376020),(1853,31133566412661804620914708),(1854,15827743316089871466528),(1855,7896030720147173081237),(1856,131407546204334),(1857,107598382910851810972770345),(1859,139104127590618),(1860,12986944728738331500553),(1861,869298093987987519),(1862,17181761761),(1866,1135007715773882427),(1874,562205623273948927328412147479558953918485),(1875,56494218279722428050601527701877686276),(1877,11363649245956488470569),(1881,96716463916148333211934761),(1882,96716463916148333211803673),(1885,106389051208817216424812576),(1886,37480611550193828399513628),(1887,973123633484091255527666499604),(1889,12544182333624384331796),(1893,815240603533222034),(1894,99516675235989),(1899,84628054292737532555853841),(1900,13134568226422339739683),(1901,1765480877145907216),(1902,972865490711134341),(1903,96717644530288698296041497),(1904,240188780625134525141582520349),(1905,12544182333623511490579),(1906,1148524020133961894),(1907,123322977940653436698058772),(1910,972865490979594373),(1913,8264956585624875040796),(1914,427414925790639929054041973843213276119063),(1915,1148524020133937302),(1916,693275741697817797491660365832),(1917,103915996815404),(1918,103915995889692),(1919,11806208974137992618001),(1927,1711436583582261277),(1930,1765472083938951214),(1931,9445881489759290106016),(1932,13134563722822712401961),(1933,846777347407585433),(1935,14056833363716612964420),(1936,309521886043776930733535469588),(1937,102763306790157805840179220),(1938,100617462063261),(1939,37782510914145868839198745),(1940,128105185067060),(1941,17114661057),(1942,38386973832960382882734105),(1943,12544200349122673451028),(1944,100617461989524),(1946,17114636513),(1947,55012803243485373355442204),(1951,232759024658453856363122933785),(1955,103064173001319434529439752),(1956,107598382910851808959569961),(1957,70126220951332925597876386),(1958,869295345544437908),(1960,107599010100150317097525289),(1961,1391681010508718133),(1963,38386973832960382815510553),(1964,14093884496544365551703),(1970,7121294495048188510236),(1971,8191345281055881388189),(1973,216057726263300),(1974,26295833830209098598187012),(1976,693273020434064477219677478917),(1977,583960435153454624953173952919534204821524),(1978,107598235323386772274356229),(1979,3166831054731319291781066349023288816226664452),(1980,217903139613411998060121235461),(1981,1761382),(1982,102816485318825),(1984,128654404575399),(1985,9224227824150619857043),(1987,1785062519713071088108514704564229),(1989,1153061709118038183),(1991,1445724208050831420),(1992,13134644787066249257001),(1994,96717644530287598515970079),(1995,5071142201107727433211534411751570),(1996,17114833112),(1997,1031443076219551892),(1998,117112082825364),(1999,8449581680389763965064),(2000,2097365),(2001,120960574849172),(2004,17114833128),(2006,8707908163813372436644),(2007,693275741660924309344107044884),(2008,1148557008368713906),(2009,19608019702233996458672799008914849812),(2010,2072801),(2014,103064136134869929519628313),(2015,2810165),(2016,250093207596888775321025060889),(2017,119697676230361337964535868),(2019,19607897928538539447156311339269521416),(2020,1139516820879220884),(2021,767558489734897463723360018454),(2022,9445881510102939951297),(2023,16980123801),(2024,16980287681),(2025,115457101795695840645857311),(2026,29319661241962540315353113),(2027,421996660355358394052522362193109764456468),(2028,8744815141316914987162),(2029,3689691126249023488004),(2031,240186664894157130813128720413),(2032,2097321),(2033,70126220951332925597876389),(2034,65289927305006456155340949),(2038,1126029114962755762),(2039,846776247694631065),(2040,4686026979260921790480),(2041,990910679707459780),(2044,22971287808256118655918084),(2045,15436816583),(2046,12581116359116990382112),(2048,9445602264933595455646),(2049,96718677547956825762431021),(2050,529902416081260367648156778536),(2051,869295345544568996),(2052,17114529985),(2053,240189082819596848264777154576),(2054,3712129136497344493447508459798620),(2055,93091014622876103306747924),(2056,11843363671064806072356),(2057,1761449),(2058,518626220704634439968206028292634708221972),(2059,954846687443263509),(2060,990909029164490905),(2061,120960574963860),(2062,124807321936038),(2063,15237582630764162039870),(2064,102763306790158905553362969),(2066,855784545655709849),(2068,51176494920960784571348086944098811908),(2069,1787958192546979861),(2071,140202028310681),(2072,96717644530287598515855377),(2073,53171270007002193249720189475449397296),(2075,119697676230361338300080188),(2076,1153060608666992827),(2077,1711436584387829820),(2081,973114566983012863045458378756),(2083,1769961385082691605),(2084,17114661089),(2086,860287595661549730),(2087,106390084249006641368006681),(2088,106390084249006641368277017),(2090,4605397923188855354481224257171939338926571558),(2091,117658147291287),(2092,534855084482612888824553070738),(2093,66499000599488434212601996),(2094,37782843009601082367393808),(2096,17114603736),(2099,14757962764753532796958),(2100,38085074455495893823619102),(2101,96717644530287598515912729),(2102,1711436585058664493),(2103,120960709206164),(2105,14647169687227289714692),(2106,7221300421399992323735570958688292),(2108,108203214755541699262816303),(2110,7969817686545936883848),(2111,1711436585059000380),(2112,11363649242107258019859),(2114,125906699329699),(2116,16845996219),(2117,97318457319579),(2119,96716463925156082021040153),(2120,14020097521897922068509),(2122,37783433305411993647718429),(2125,14130777986340447813677),(2126,3501339510450322988990719994783458211827695632),(2127,70126110225840184721973384),(2128,1148520721598955670),(2129,96768365985945),(2131,819754099502686233),(2132,819754098428944409),(2134,9445872506201146138781),(2135,1008923978503487577),(2136,1008923970248548377),(2137,117654254460953),(2138,7896062248094149075096),(2139,9335016377732713341080),(2142,100067638190105),(2143,106115422937254),(2145,1139511323186667673),(2147,100059920670745),(2148,1711498158918041660),(2150,9445602263834016800944),(2153,15975718106086196412436),(2154,13171538285659498971196),(2155,9445872513899740758189),(2160,13171524772660922433586),(2161,1144036915731415198),(2167,17247764544),(2168,139104127500332),(2170,1148524019999678624),(2173,9445881505694423179319),(2176,14020088501504527933500),(2177,619039539887927506183302480022),(2179,25993897577256564964868112),(2180,66498041368780108037496965),(2181,8080529691580627828893),(2183,9224444023324234113194),(2184,201763470950416),(2185,693275741697817789794676293649),(2187,93091900251240875354857492),(2188,1058449279075770522),(2189,973127260261581627911318446112),(2191,981904030007189650),(2192,9445872500152691040382),(2193,7121289991997915218074),(2194,1139548159443738812),(2196,10367340416192292880404),(2198,139103926198485),(2199,103366643851412),(2200,126035128795207673676472340),(2201,1053963823135424669),(2202,1157525168248848438),(2204,1157548810836099116),(2205,1153060609606656188),(2206,140204712763580),(2209,7969952822025031753883),(2210,139103053717532),(2211,126450884452393),(2212,126459139391593),(2213,1892565),(2214,130307497607341),(2216,93694961032856553415680025),(2217,125908847091925),(2218,14093884498192760496190),(2220,7707625164926153807677894766608400),(2221,3320801272524366372887),(2222,17181638758),(2223,17248010336),(2224,12580931688989460824084),(2226,1777750),(2229,126458199982199),(2231,84628386424216047893815318),(2234,70730314827175176548343986),(2236,9298122853297181958239),(2237,472949921383446610264605212812),(2242,14362787959),(2245,7969714102104837202053),(2246,95668116070537),(2247,14362271847),(2251,17114833049),(2254,126455314186407),(2255,75566350083975525657141416),(2264,7969961814379671527572),(2269,1032479775274808703494756999188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478316 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c304848f0839 0x182c51f419f8736 0x2040be81cd1482 0x2354324833d0106) (w 0xf540cf8301083e 0x21c304841d060e 0xc420dbc39b0902 0x37402a85bd003e)) (q (w 0x8bc3c887d31626 0x8940db8b8d106e 0x5bc17488b7033e 0x18241ea841f083a) (w 0x2544183839b0902 0x2c5448b895712aa 0x254c59a906d00ae 0x21c01c805b09d2))) (q (q (w 0x6de246848b0022 0x195c827848920cd 0x4424681b70c02 0x2cd402b8959135e) (w 0x6de02d84e912a6 0x1ac055852f0169 0x21c1cd841f083a 0x12240e4906683fb)) (q (w 0x8be3008657209e 0x4f40db82c903fa 0xe418384810022 0x2cd402b8959135e) (w 0x6de02d84e912a6 0x268c4b0865f0911 0x12344bd86a91342 0x1204008813d016a)))) (q (q (q (w 0x17f42eb8b3500ae 0x1e3406e88bc816b 0xabc6038bd70f22 0x6dc2fe80b50cae) (w 0x15c4a8898f060e 0x13a44a98b3520da 0xf5a05ac03900b6 0x241c2e78d6d0192)) (q (w 0x6de01d84e912aa 0x15416682451129 0x15f40a7809707a6 0x25fc01d81b70b62) (w 0x25e44b08b9f116e 0x1204043841f02de 0x23544ab89510736 0x122c2748955120e))) (q (q (w 0x41b402b865f091a 0x254c59a82cb016a 0x4401c805b09d2 0x1d2c148872c80ab) (w 0x276c67187b90a3a 0x25844b98967139e 0x1e443c687c90fa2 0x22dc02a8b8d106e)) (q (w 0x241c4a889c30916 0x2d4836805712aa 0xb2c043841f02de 0x16c2748953166a) (w 0xe6c24080110072 0x223c2838ee280ab 0xc54188878d048a 0x258c45a84cd00be))))) (q (q (q (q (w 0x6de2978a9a812f 0x398c06482430aa5 0x1ac0db8c5f1a52 0x107c20e80550156) (w 0x120400882cb010e 0x13a44aa89070736 0x4411780b500b6 0x2cd402b8959135e)) (q (w 0x15602d84e912a6 0x35b44d1803b0841 0x12344bd811d0d52 0x25444c780110916) (w 0x25ca117c4e90bfa 0x129204bc979012e 0x25c4a6807700ea 0x120420e82e912f2))) (q (q (w 0x2e3203ac39b0806 0x1d203bc65f0f22 0x8bc523845d0596 0x235458a89170022) (w 0x2cd4836805712aa 0x16c03b84e912a6 0x1542fe80b50072 0x2f5c3c688bc80eb)) (q (w 0x133403a8657055e 0x235405a80550bfa 0x2cd4836805712aa 0x16c03b84e912a6) (w 0x2e7435440558072 0x16e008848d12f6 0x53c1e986f31a85 0x10142de8507007e)))) (q (q (q (w 0x259446e8f6b114e 0x230445c88a11952 0xc24185805900ba 0x26240c981970382) (w 0x28144ff88a311da 0xcec33180d913f2 0x53c2f085bc80bb 0x22b447488d51312)) (q (w 0xc3c33381c5032e 0x8a441d85010fa6 0x100c008805d00ae 0xd9c02a866301b2) (w 0x17601c83630676 0x1643e988bd0b79 0x2cd40cb80570452 0x1e343c488e7162a))) (q (q (w 0x13a403b8b8d12a6 0x198c06c803900ba 0x1dbc765405580aa 0x29945538a4b01e2) (w 0x132a02ec8270672 0x107a03ac4030112 0xe6c02e80750bee 0x1d63be8f8080bb)) (q (w 0x6243208d2910d9 0x1d421281d5017a 0xf545d983e3079e 0x63418384810736) (w 0x209c0448a6480ef 0xffc863805d00ee 0x120401c805507ea 0x2e7203bc13d0022)))))) (q (q (q (q (q (w 0x262447786ad1d86 0x28043e987d70b22 0x36441d898b13fe 0x238c33340978cc6) (w 0x384c6a68e47080a 0x28144ff88ed1312 0x2d402b9068816b 0x4404b87910f12)) (q (w 0xfa04bc60101b2 0x23b4456819700b2 0x1a644c5898d0cce 0x180c04b858f1e5e) (w 0x1b544698151011e 0x180406c8c071356 0x32a41a3833f0cc6 0xf940898151011e))) (q (q (w 0x234c4d581c90daa 0x1dc3008c070c06 0x431c02e80d90cc6 0xe402a83f507fe) (w 0x100c2408011027a 0x5c18940398736 0x22dc48d888f062a 0x20ea02ac9f9140a)) (q (w 0x15402b906d02ba 0x15c17b8a0280ef 0x89403b80978cce 0x10740cf816f05d2) (w 0x21c30483d5083e 0x268c35583070736 0x292a05ac8c10842 0x5464138a650886)))) (q (q (q (w 0x7941c180b50349 0x440f581f703e6 0x1547b58fca816b 0xc4c1c181a5002e) (w 0x2814595891b062a 0x197c5cf405593f2 0x15402b906d1076 0x27a202ac1f303ca)) (q (w 0x3748238f6b0456 0x160c0d2880d0c9e 0x228c4c4897b00b6 0x28144ff8b2b131e) (w 0x135c0fb81f313f2 0x4742fe858f0916 0x15c5cf405b8fee 0x1543c8878900b6))) (q (q (w 0x107c20e816f05d2 0x7cc0f2839b010e 0x47400881eb02a2 0x135c24580b50fee) (w 0x156240803909b2 0x1aa42a1854500b5 0x263c4bd84211346 0x7cc0f2801113f2)) (q (w 0x17a02dc48b03ee 0x5e18a8313002e 0x4f40a8805503f9 0x7dc0f584810022) (w 0x330202ac3070072 0x245448c88bf1402 0xe44122828b0626 0x5bc174809700ee))))) (q (q (q (q (w 0xe6c043841f083a 0x22e44d186ab0596 0x17e210889b1182 0xf7400b828b05f1) (w 0x20d441d87d50cbe 0x1e445cf4017a0da 0x265c49d891b002e 0x244445786a912f6)) (q (w 0x108403c88a11346 0x41b402b87f7023a 0x365c11f87ea802f 0x3e0c435841d0b46) (w 0x5a03bc8272216 0x44245805f00b6 0x7940f584030902 0x135c26c81f703e6))) (q (q (w 0xf3a00bc0550072 0x1ac0db83e300ea 0x21c20f841d0156 0x156183839b0902) (w 0x2ae47318c8f0785 0x2a9c52583e308ba 0x15402fc39b104e 0x1dc51b40558902)) (q (w 0x415c0358b79226a 0xe6c2d2841f083a 0x175c240805f060e 0x109203cc13d00aa) (w 0xf8c82b886b00ea 0x33e451b8b7910f2 0x175c03c845d1496 0xc1c00b805f00aa)))) (q (q (q (w 0xe6c2408011027a 0x5e01c81f703d6 0x3e0c02ac7290015 0xe6c2968a411de6) (w 0x1c4710405f9bca 0x153c00580798cfe 0x2b6404bd10b1f06 0x379417f805f147e)) (q (w 0xe6c514841d0ac6 0x379417f809680bf 0x17c5768a7d1496 0x17e514839b083a) (w 0x1dac0d880b91d95 0x153c0af867f00e2 0x20ac5768a7d1496 0x25e51488271052))) (q (q (w 0x1ac296905716f1 0x107420f83cb0156 0x1da035c39b1452 0xe6c5198a732272) (w 0x175c17180b59452 0x25c24085a500be 0x7840f581f7002e 0x34320a8c0110072)) (q (w 0x3e0c04a800b0206 0x29f4525857f1bca 0xe6c245805b02a2 0x17c51481f303ca) (w 0x7ac0fb8017012e 0x44240803903c2 0x29a405c82d880b7 0x107c035805b0992))))))) (q (q (q (q (q (q (w 0x4f400b8a29012e 0x7841cd84810022 0x5e01c81f703d6 0x6d201cc65f0925) (w 0x21ac08180650db2 0xa041e3405b9be2 0x1d41f140958206 0x29c453486b310e2)) (q (w 0x382a0a8c39b14e6 0x9ec6df87f3013e 0x16c005415d836a 0x42841f5808100ea) (w 0x3e0c20e8a7314d2 0x16e1cd841f02fa 0x2a7479b81e30015 0x111c008805e80eb))) (q (q (w 0x169405a405f888a 0x11142238011016b 0x1cbc824419f8bae 0x3ecc0648d0d0e0e) (w 0x1fac87d886b0d2e 0x4742fe858f10f2 0x107c2eb89830fee 0x107417f8de50b4a)) (q (w 0x67c0d2c39b0902 0x109c26884d300be 0x5720dbc481002e 0x3bcc005808100da) (w 0x67c6f282fb036e 0x111c41685a500be 0x5f47c1910b083a 0x120400b8427083e)))) (q (q (q (w 0xd4c100405f8736 0x318453886b310e2 0x2740fc8e0a82bb 0x153c110908b04f6) (w 0xbec100819f8016 0x133c0ae8de505fe 0x5f47c1910b083a 0x109c20f819b0332)) (q (w 0x111c05a415d8736 0x20b4222815d0bae 0x69626981a4816b 0x20b4222815d016a) (w 0x17c09e801109a2 0x67c00b84270902 0x2d46f282ff05f6 0x5f402f81990336))) (q (q (w 0x44267910b1f06 0x5c213841f083a 0x17e09e839b0902 0x290429681a5147d) (w 0x134421384451466 0x5c223805f0902 0x109c0a8841c80bf 0x80402d40b58736)) (q (w 0x175c82b90a1069e 0x107420f8a69016a 0x1d202dc39b084e 0xbfc17d806b0402) (w 0x4409e805b1bca 0x442c20e8445088e 0x2ac2138f830736 0x1ac51b405b884e))))) (q (q (q (q (w 0x4409e805f00b6 0x120400b8445088e 0x153c100807880b7 0xbec8858f830016) (w 0x29f45258de505fe 0x4420e805b15da 0x111c213839b0902 0x15202dc017088a)) (q (w 0xbec20d819902fe 0x29f4525820102be 0x16c413809715da 0x109c1cd84810022) (w 0x15600b8445088e 0x16e00581031469 0x109c7c1841d0602 0x1334445405f8736))) (q (q (w 0x26144c688b71146 0xa943f5858d1a9a 0x22e482386010736 0x89411f80810106) (w 0x122c246805f00b6 0x111c26984d10022 0x5bc20e8055088a 0x109c20f817d1f06)) (q (w 0x1561cd8481002e 0x3e0c005810318bd 0x17c1198e6280bf 0x111402a8a6900bf) (w 0x120400b8427083a 0x3e0c02d40558736 0x5c21380551bca 0x9ec73840558902)))) (q (q (q (w 0x12042138de50016 0x16e22384451466 0x107c02d80b91469 0x154213839b0902) (w 0x40c3944055802e 0x29f4525815f165e 0x111c2228055104e 0xe6c0088017084e)) (q (w 0x1563208ba4802f 0xab202dc3ff18ed 0x241ab873505b6 0x394c09c83e31e62) (w 0x2a8c1cc8b790ffa 0x21e4436886b0d6a 0x2a8a035c13d0a5a 0x17ac3ff40758906))) (q (q (w 0x3cc203ccb7910da 0x38ec005847d0206 0xe64530876f1262 0x3cc204bcb790266) (w 0x1dbc0058ecb04ea 0x20b426780968157 0x1af42a687c2812f 0x1ff47c581dd0e6a)) (q (w 0xf8c5bc886d10d6 0x1de438340b58732 0x1a5c3f5827710e2 0x2ac4fd80c1170e) (w 0x7dc32b8d170ede 0x2de41cc8ae914c2 0x2ae09e85a5215e 0x11f462f8c9d1cc5)))))) (q (q (q (q (q (w 0x20b426780970156 0x2ad4035880f085e 0x25e1cc83e316f2 0x291c30080890415) (w 0x11cc09e8ae914c2 0x44c09982c51cc6 0x3022060c30716f2 0x3cc45208a3f0192)) (q (w 0x10bc044826f0416 0x169409e90af101e 0x28c406c8c088267 0x2ac0998a5914b6) (w 0x203c21780970182 0x2de40898ab500d6 0x195c59c805a812f 0x203c2178ae914f2))) (q (q (w 0x291c300820a8157 0xffc0558f2515d2 0x2de408980970157 0x120c240806b00ea) (w 0x2bfa035c017156a 0x1ae03580978022 0x5c03ac0751569 0x1bcc70b8aee8183)) (q (w 0xbbc1218277072a 0x226c1b583c5111e 0x23406480cd01ba 0x228c274815702a6) (w 0xacc4fc8a0512b6 0x1ad47298f30819b 0x21e43fe877b05b6 0x195c06688368267)))) (q (q (q (w 0x2242178ae903ee 0x44c6239013215e 0x345c1f183e50512 0x121440385a5027a) (w 0x30400b8ab5090e 0x1ae03587e30902 0x2982066c8791a39 0x12045bc81130156)) (q (w 0x1ac0608017156a 0x18342fa4017819a 0x2ae6818f2e80d7 0x3eca00bc017012d) (w 0x23ca060c1bb038a 0x5468238f6b0456 0x55e2d2813d0a31 0x2a3a0aec1131765))) (q (q (w 0x7846fe4199802e 0x150419b833b183a 0x30443108f3506f2 0x35ec324864f0cbe) (w 0x1a5c2c785fd0182 0x21e4296886d15be 0xfec11d80170902 0x67e0cc844101be)) (q (w 0x2a5a037c1bb00dd 0x1df43bc89fd1306 0x297c29586e2834b 0x21e4359860d0cc2) (w 0x30920dbc7e115be 0x2e7c3c981f31246 0x27fc02b80df07f6 0x1c2c2208d19161a))))) (q (q (q (q (w 0x163c5e9829d0eca 0x8ec1fd80df036e 0x197c324892d1686 0x2c344ff8835106e) (w 0x11044138ab51a32 0x2ad42428487100e 0x6660cc819f104e 0x55a0cfcc5915bd)) (q (w 0x4f407480170332 0x5e0088aff002e 0x3a640d8827156d 0x45d20ccd11b1171) (w 0x21ac89d88490efa 0x117c1cd8873083a 0x3a457e8a8f156a 0x153a0dbc481002e))) (q (q (w 0x6ee89e88471b9e 0x2bf20e4c6b71ac9 0x21cc03c41e3802e 0x9141468e1680f3) (w 0x33ec03c8aa283f3 0x1dc42a741fd8022 0x37743464201908e 0x7f2105cc5b2276)) (q (w 0x6dc54784810906 0x11d470f41fd83c6 0x1400488450266 0x1b5c7c58c5f1e62) (w 0xf8c0ee8e530272 0x2d43ff87fd10da 0x2d61cc887316f2 0x33ec0fe8a871536)))) (q (q (q (w 0x1204008813d03c6 0x2a8a099c1b70906 0x11dc89041b7823a 0x7ac06c8fb283fb) (w 0x21b40fe8697148e 0x33ec2fe858f10ea 0x12042eb91850022 0x2c8c1cd807683fb)) (q (w 0x6044238ab50cea 0x11dc5518c990906 0x1de67d84810b4a 0x21b406c86971cf1) (w 0x1dc5748c99148e 0x4467d801703fa 0x6dc24085d7230a 0x175c240813d016a))) (q (q (w 0x80203bc01119f6 0x1b5c7cc41fda276 0x1df41a987c28453 0x21246ee81fc8457) (w 0x80211fc86b045f 0x2a3a100c873227a 0x1de09981e300ee 0x2fda099c873047d)) (q (w 0x9164398e5f0402 0x2d2105c20b1091 0x33ec863848100f2 0x5c03b83ff0e76) (w 0x1dc5138011027a 0x3f546848e3e80ef 0x24944c78b2b070e 0x304401540798042)))))))) (q (q (q (q (q (q (q (w 0x33ec62d8ade84bf 0x2ba424081e30022 0x19244678a4684df 0x1a5c1378b7f0d9e) (w 0x78c67d887310da 0x24b44d780110902 0x9be03b83fb0042 0x211213ac5f91f31)) (q (w 0x9ba114c7710452 0x155a137c1e304ea 0x11940dd427598b6 0x9d467c8ad90392) (w 0x6ee43981eb03ee 0x33ec0dd826f1545 0x1d40f180110902 0x211c6ee90f080eb))) (q (q (w 0x1d4213843d1092 0x78c67d887300ee 0x14e203ac0110902 0x26c42b58621006e) (w 0x19f460b824f1826 0x109c608854f14b2 0x316c43986b1047e 0x86c04e85388393)) (q (w 0x17e46098c430ad6 0x153c0e4867d182e 0x1ac435a8563034a 0x2fdc09e86c518b6) (w 0x8fc231846510da 0x1d40dd8ae910e6 0x169403b83fb01be 0x12040f18cfb099e)))) (q (q (q (w 0x5748b741a58022 0x291c32c8be911a6 0x119421380df07f6 0x4467d8873047e) (w 0x78c03a81a50c02 0x304a0aec48100ee 0x1544344808518e2 0x316c57441a5831a)) (q (w 0x2b620ddc01119f6 0x33ec43981bb033e 0xbc40cc419f8022 0x9740d28317011a) (w 0x304c04287831c9e 0xc1c23d818d0d12 0x121421483ab099e 0x441a0ccc551090e))) (q (q (w 0x23e34186cd011e 0x3a1c3d4819921e1 0x2ad434b88730d6e 0x2b7c2408bf70ee2) (w 0x19644248c1316ae 0x35c48b7808f0c92 0x1a5c1fd819f0c02 0x78c67d887310da)) (q (w 0x1d41e580110902 0xe2424384850852 0x246449689af19ae 0x57455a8d191256) (w 0x3fe418c407580ee 0x6660fb81ba811f 0x2b6451f868104bd 0x7840f581f70332))))) (q (q (q (q (w 0x169409e815d00ea 0x1d624081e3002e 0x5765fb88730451 0x21b434b81b71f65) (w 0x12040f18cfb10e6 0x163c11d85fd0022 0x1d403b83fb01be 0x2341b18b548333)) (q (w 0xbbc12e8fda833f 0x2140cf83150632 0x133c183847b031a 0x14e2042c4290756) (w 0x1ac42a7856b0c42 0x2ba45fb877110e6 0xdc5e98c1309fa 0x35f46b58b430c92))) (q (q (w 0x10a468c8389125a 0x44c0cc8bb3156a 0x37c11d85d71f66 0x21b434b858f07f6) (w 0x12040f18cfb10e6 0x1dc03a85fd0022 0x97448c808e806f 0x1e0c54f892b119a)) (q (w 0x188c2428d190712 0x2ad46098a690aa2 0x125c34084790a9e 0x28dc358815d0b82) (w 0x17f411d80c1153a 0x1204439886d0d2e 0x7cc0f580df0b1e 0xdc269807909b2)))) (q (q (q (w 0xfec0f18cfb00ea 0x1e6008801700ee 0x27f409c80091b2d 0x8fc82b81dd08c6) (w 0x21cc4368bf71766 0x19242da802a811f 0x23c55a83891afa 0xdc0f084d300f2)) (q (w 0xfec00b85a5027a 0x78c67d807701be 0x163c2eb80110902 0x233a00bc0750bfa) (w 0x3b8451b40378c62 0x163c423846500f3 0x37c73c811d0bfa 0x33ec43686970476))) (q (q (w 0x1e20aec3fb0022 0x2fdc0ae8771006e 0x39e408e85fd0b1e 0x1a5c11d80df002e) (w 0x78c67d887310da 0x1dc1fd80110902 0x214534403780ea 0x2f4c60984790f06)) (q (w 0x24643248655146e 0x3e1c6b58fdf1686 0xe24496892b1afa 0xdc55a84851a32) (w 0x3045fb822f084e 0x4740fb85fd0b1e 0x37c00b8e79022e 0x21cc43686970476)))))) (q (q (q (q (q (w 0x4424081e319f6 0xde03a807707f6 0x393477386f505e5 0x17f44608f6d173e) (w 0xec5ab8a4c80f3 0x304c3c1808500f2 0x192c2ef8bd31092 0x2d0c48c86490caa)) (q (w 0x3e1c6b58fdf131e 0x2494496892b1afa 0x10a42428d190712 0xdc04785b5156a) (w 0x5c0fb8e79022e 0x175c2c785fd0182 0x21b43d7869700ea 0x78c67d887317ee))) (q (q (w 0x1dc11d83fb01be 0x5e2408011027a 0x2bfa01bc2311d95 0x1ab200bc011002e) (w 0xf6c4d190510232 0x25645958489135e 0x1f24406895112a6 0x195c59d84e30faa)) (q (w 0x1d600b801103ee 0x2cec27187d51a91 0x3afa03bc01703ee 0x8b435489a1208e) (w 0x1e631681c30eda 0x20d2042c52914b5 0x1ccc10740c1967e 0x1ac26084bf10d2)))) (q (q (q (w 0x21e4330860d0d66 0x2a8a0aec8270a5a 0x342c52c419980ea 0x6640ae84d4833f) (w 0x6660cf85a5027a 0x203c59d8d3709a9 0x67c00b8199156a 0x2ba469b8ade8333)) (q (w 0x117455a880f1676 0x66600b8199034b 0x18040dbd06115d1 0x29820ccc1990bf2) (w 0x29420ddc8791fc2 0x6ec26a80771a16 0x102403c840a8377 0x23fc49988fb162a))) (q (q (w 0x4741c783db1e7e 0x30cc03cc5fd0b1e 0x2cec5748c1114a2 0x6ec22e8ab5101e) (w 0x5c00881990bae 0x301c0fb8d2a8333 0x317c69b80c9010a 0x5c0d28017033e)) (q (w 0x2ae401b8050810b 0x2ba201bce6318be 0x203c59d819f819a 0x175c01b845d156a) (w 0x5c09e8199010a 0x1e64078078806f 0x326a01bc037148d 0x388c57b852b0f8e))))) (q (q (q (q (w 0x1984359860d1546 0x2ad409e887900d6 0xdc2d2813d02ba 0x180403a408595be) (w 0x2145518ae900eb 0x3e4479a8af0810b 0x317449989b90af6 0x1e20aec11d15ee)) (q (w 0x3a340ae40798fee 0x5c0088079156a 0xdc55188790d8a 0x1dc5744037810a) (w 0x291c04280371546 0x1e609182ac806f 0x12f422e805f0839 0x2ba202fc399104e))) (q (q (w 0x17c55a880f1676 0xdc5238017019a 0x1b24550403795fa 0x1dc03a405f951a) (w 0xdc066815680eb 0x1a940a08d70806f 0x1de5758017070e 0x3ed401bc03715f9)) (q (w 0x11dc7438846810b 0x4467d81810cea 0x256434b8e7c8247 0x18043b884e310d2) (w 0x48c572854f03ee 0x11dc89d8847002e 0x33ec0c086750c92 0x98c63141238022)))) (q (q (q (w 0x1dcc57b8bf710d2 0x29e43d484dd0ee2 0x1c245518a611646 0x2a7426e8ae68283) (w 0x48c7f0814082af 0x604423913b0cea 0xdc0088cfb08ee 0x7442634123802e)) (q (w 0x21443981228283 0xf7c35e4123806e 0x7f43b988690fd6 0x8fc33a84c50a9e) (w 0x33ec0c088472276 0x21cc1cc84770022 0x48e01b80850246 0x358a0aece8715e1))) (q (q (w 0x44ec34686350ea6 0x1a5c6b141819092 0xac32486cf0ea6 0x26bc0c0845f0b6a) (w 0x16943fe84e312b2 0x87401b8cfb105a 0x33e430084cf027a 0x21cc00880171482)) (q (w 0x2a3c01b80850246 0x5c1c08ab48057 0xe1c1c48a94810b 0x60632a8df28247) (w 0x2b620ccc1f7211d 0x2a7467b81a58d92 0xbb458689550332 0x33400b88cf0246))))))) (q (q (q (q (q (q (w 0x6640d28a9c8377 0x33dc8588be912a6 0x5c06681bb0c92 0x34dc52041bb81be) (w 0x2c3451f89550332 0x6ec51b80210d92 0x6ee0158037002e 0x10420e1cd191569)) (q (w 0x3af20e4c8171032 0x1024205876d0c56 0x3cbc2ad81c916b2 0x34dc56f858f0bfa) (w 0x24fc5a18ab50712 0x5c0e18925125a 0xac06f823b105a 0x70e01b84970d8a))) (q (q (w 0x267c11181491af9 0x102c175842111c2 0x5261c481c90812 0x23a0e1c1c3148d) (w 0x2894530408f897a 0x29e457481f7075a 0x2ba20e4c0df002e 0x11e40e441e38c02)) (q (w 0x7260088cfb1092 0x7ce23284bd047d 0x102c8ad916f15d1 0x19246be8d450b22) (w 0x5c2eb81e30392 0x24fc1c483cb01be 0x24b45a18cd7124a 0x7940a441c99a32)))) (q (q (q (w 0x29cc52d8ed7075a 0x249449f80df002e 0x34644968b4319ae 0x29c41d68a588293) (w 0xd7c1b08a4c83cb 0x45c08d855b213a 0x137c04681e50b1e 0x7dc8b78d711c8e)) (q (w 0xe2406f80170292 0x2c344aa8cd7127e 0x24b45a190b1124a 0x1f3c42441179a32) (w 0x16d408b8479108e 0xac4168ab50392 0x33ec0dd81f30386 0x30da08bc0370022))) (q (q (w 0x96c1258e89075a 0x32dc0ac8697129e 0x26bc436820b01a6 0x12f40478b0711aa) (w 0x2144a9895512b2 0x290467c86010332 0x4f40dd81c3022e 0xdc67d80170b4a)) (q (w 0x21cc01580df0022 0x138a015c279006e 0x534797403783de 0x254a08bcb1508be) (w 0x198c271803708a2 0xe3c08e84da806f 0x117c0a0411b802e 0x3a0429588470dd2))))) (q (q (q (q (w 0x198462d87bd06b2 0x21e4359860d00d6 0x198439987bc8283 0x1ae43c86b300d6) (w 0x46c46981171569 0x36408e87f70b56 0x3cc208bc01119f6 0x240038231021a)) (q (w 0x2de41f384c3055a 0x3642f6411b8732 0x2a2403a8a908293 0x1dc552407594fe) (w 0x2340854077819a 0x1b2c4a9893309be 0x42e1c38be91ad6 0x1d6066807700e9))) (q (q (w 0x3a9a03bc1a51511 0xa540468197001e 0x137c4758b430526 0x24b46b583d90232) (w 0xe1c35289531266 0x3645438be90042 0x3eba007c01703d6 0x1dc00780ab8156)) (q (w 0x3e85880d9002e 0x7ac00b810b150d 0x196400780ab01b2 0x42c406c801700ee) (w 0x17e02f8adc801f 0x11d4423913b0555 0x2e2c27140ab94e6 0x53601b8afc8217)))) (q (q (q (w 0x69600b81eb01b2 0x296c055815715c9 0x2ac32c810a8157 0x358c70d86970d6e) (w 0x16940d28cfb10e6 0x4401581eb002e 0x3340f19013019a 0x358c34b810a8157)) (q (w 0x21cc67b410b90e6 0x5c01b807502af 0x2ac01580d903d6 0x2a243148a9c80eb) (w 0x2ac03a80170c02 0x45a03ac0cd0056 0x2a7456c8aeb1a12 0x138a055d0b10022))) (q (q (w 0x2a945708faf19a2 0x45c56f41a583d6 0x42c0d241179546 0xdc2d280ab0cb2) (w 0x36406680752162 0x42e00b802b03d6 0x66203bc0771539 0x29fc0ccc93d162e)) (q (w 0x17c03b800f1536 0x5c03a916b0216 0x395c007c0cd0056 0x6944398e0680bf) (w 0x7ac00b80370156 0x42c4007802b01b2 0x29fa007c0cd00be 0x2fa446a8a871f5e)))))) (q (q (q (q (q (w 0x1964271895312aa 0x17c858800f00ee 0xac06c81eb002e 0x5c271400f819a) (w 0x16347b9405f83d6 0x254c4ac8b151cde 0x180406c81eb00be 0xac0cf860f0cb2)) (q (w 0x364858814c80bf 0x3ec203ac01703d6 0x153431e80090e0e 0x46c3ac86bd0272) (w 0x16d47d48d63098a 0x1d467d8873016a 0xac0c685a5027a 0xe6402f80cd0022))) (q (q (w 0x32647034075801e 0x42c401b801100ea 0x7ac06c80cd00be 0x2a4203ac0170056) (w 0x5c5708aeb0332 0x2a3c0f5808480ef 0x1d403b8cfb011e 0x3c02f90b1006e)) (q (w 0x7ac00b813d019a 0x1034008802b01b2 0x18fc361400f827a 0x3e0078096802f) (w 0xae02182710069 0xde007844514f1 0x3c0af8ecd1469 0x3c2238a47006e)))) (q (q (q (w 0x2bf4007842f156a 0x167435b85f0806f 0xdc15a800e8087 0x47438e403795fa) (w 0x1d62da803680bf 0x21a203bc157006d 0x130403b86bd0402 0x212433a85c1048a)) (q (w 0x33ec007842710e6 0x43c203bc0370022 0x211c03b8ab50856 0x109c43988490cea) (w 0xdc0088cfb001e 0x1ae035814080ef 0x1ac34686351ac5 0x1552035c8731c46))) (q (q (w 0x212489e8f350cda 0x291a042c873108e 0x214858811700ee 0x4f409984bd00d6) (w 0x44f403a85a5099e 0x3c21388731092 0x1dc008803719f6 0x1c9c7948fa880d7)) (q (w 0x377443484bf1d02 0x1ac24a868d0c6a 0x211c424913d0b4a 0x33ec007842710e6) (w 0xde03b8011006e 0x3c55a842d148d 0x2e1401b406b80ee 0xde007807700d6))))) (q (q (q (q (w 0x1ae0d98099035d 0x1d6223842f1471 0x1cea02ec4bd00b9 0x2ad4217842b02f2) (w 0x12f4099405d80ba 0x111c55a873b01d2 0x431c513805d085a 0x4f401b83f507fe)) (q (w 0x25c00784270022 0xde1309072801f 0x34a45698d2d15d1 0xed4065824880bb) (w 0x203481b407793ea 0x3c569408592e6 0x2984055cc03011f 0x3362b887aa816b))) (q (q (w 0x3a66b08b451681 0x120c6bc8b371a95 0x45e1d28dea8217 0x45d208dc67320b5) (w 0x11846ec83ed0d0a 0x225a099c3a102be 0x1ee203bc07704b6 0x8d41f14141a222)) (q (w 0x2094323414d8462 0x5e64118fec82af 0x2c920ccc1cf0271 0xd8c53041a58f5a) (w 0x254c4dc87168377 0x1e3410f805b0fa2 0x207c0c541c384a6 0xe8420f41c99042)))) (q (q (q (w 0x7961c38d9a83c7 0x3fca0f5c8291285 0x15343d441ef8c0e 0x1d1c60041f38a92) (w 0x10241a0885883fb 0x3c51742018936 0x39fa105c01115ae 0x30f203cc39900f2)) (q (w 0xbec891420f8c02 0x378a10dc4610a76 0x116481c422397e6 0x1fac1ce85a08453) (w 0x8ac435422d8b2e 0x2a115c827083a 0x250c2a48643034a 0x2f1c7f788270846))) (q (q (w 0xe6c1e183c1005e 0xf041e1802f0df2 0x20ea0d2c39b178e 0x41346e3422f889e) (w 0x24c1b6423f8e8a 0x7b446c4245a1de 0x92e4de8f908493 0x54212dc45d1475)) (q (w 0x24ec58a8f2301ba 0x7d44cb89911172 0x264c4bd84a1093e 0x1a742c780c7023a) (w 0x37632b87f11012 0x5461838bc518ad 0x2b220e8c1d122f5 0x26b4013425f928e))))))))) (q (q (q (q (q (q (q (q (w 0x1f7449d83dc804f 0x9be06b8fae84c7 0x97a138c44b14b9 0x98a12fc87f10e6) (w 0x2eca131c6ef0522 0x1f646a94275825e 0x40a213bcac70976 0x248213cc01b075e)) (q (w 0x1c140e342818572 0x165c3f5428d8fca 0xa5609183b28527 0xa7638a86ef15ed) (w 0x216405682270005 0x126463d8c31190a 0x3192001c2010036 0x43bc69640ad9036))) (q (q (w 0xaae26782a595d2 0x29e423381770791 0x8d4351800a82ef 0xf241e18bc70fd2) (w 0x1d6463942358202 0x3e4441d8af10f06 0x197450589b9166a 0x11a457e8a4722aa)) (q (w 0x40bc57f842708d6 0x4040bb82ab15ee 0xad656f8a61046a 0x455415cce311665) (w 0x2bfc2678935141a 0xafe56f82ab205e 0x381425384f1233d 0x17543248d61156a)))) (q (q (q (w 0xa7453c84fd13a6 0x1bbc4dc8b351ea2 0x362c57885411416 0x300471887470eb2) (w 0xafc5378aa30ffe 0x2bdc3f6861f099e 0x2bfc53082ab0d3a 0xad45478adf205e)) (q (w 0x282c59a9090853b 0x2a3c15c9155089a 0xad414e80fb148e 0x40bc57f84cf15be) (w 0x128c277429d8556 0x3ec2e842ab825e 0x4ac22684fd148e 0x2a3c2a083ef031e))) (q (q (w 0x4ae578859714c2 0x19247c8878d1809 0x4ac080906f02ee 0x2bc440482ab1546) (w 0x165c7328e310d46 0x133c57b829d1746 0x40bc57f861f14c2 0x4352095cad32296)) (q (w 0x426c8aa429d8f1a 0x4ae5ee812a8557 0x32140b881731c69 0x2fca0b8c8150816) (w 0xad627d84f50426 0x17ca14ec29d1f21 0x2d6215fc59f0252 0xb1611d8389102a))))) (q (q (q (q (w 0x3f5c009808b16a9 0x5540a9806f0686 0x228c8a883dd076e 0x26144c68b2b125e) (w 0x47406f83870476 0x1abc35b86508593 0xb3611d859d0bde 0x41b401c805712e5)) (q (w 0x15e06585ae8073 0xb6634285092031 0x65216dc037112d 0x453439141958382) (w 0x118410d81b085c7 0xbbe43d886c85db 0x3e82179c06d0f39 0x39b41f242f790e6))) (q (q (w 0xbe61cc8009024e 0xf22013c989004d 0xe6c4f543038212 0x9601280a88613) (w 0x2a6406864d1065 0xc2e1b588d71135 0xeea187c389081d 0x3b40d74311a056)) (q (w 0xade22682b6862b 0xc5e1c484350765 0xc040d087c106b5 0x13cc3aa82030532) (w 0x116489241a1874e 0xdec5f942999042 0x369a180c4fb09ee 0x41746b043378c22)))) (q (q (q (w 0x302a19cc487090a 0x31fc58c433d8cae 0x49c1048cbc8683 0xe847028455233a) (w 0xd3e85f8c3b094e 0x10721a9c46f21ad 0x36ba1adc4a70742 0x2fc43aa435f8c26)) (q (w 0x4be027812f066e 0x241d38055083d 0x106c1d4805486cf 0x21b41b38d97083a) (w 0x341202ac82710d6 0x21dc65043678902 0x147c480829686d7 0xde65c78af6852f))) (q (q (w 0x2bda1c0c7270a45 0x1c0457b43838df6 0xe5639387068723 0x2bda1cbc73115ed) (w 0x1cf457b43ad8e72 0xed63a08af6875f 0x1f0a1e7c73f15ed 0x1c9c15643d38e4e)) (q (w 0xac639382b0855b 0x2bda1eac75115ed 0xa8457b43d78eae 0xf6e3818af68543) (w 0x2bda1efc7bf15ed 0xa9c57b43eb8a42 0xaa61548af6854f 0x2bda1f6cbaf15ed)))))) (q (q (q (q (q (w 0x388c57b4405981e 0x103e70a8af6881b 0x2bda208ce6915ed 0x3d2c57b442b9882) (w 0x11463a78af68887 0x2bda22ece3715ed 0x37dc57b445f9cc2 0x11963938ffa88c7)) (q (w 0x2bda23bc7271f99 0x1c9c8a44287850e 0x1216393914688f7 0x4672243c96f15ed) (w 0x2e2457b44898e4e 0xb961728af6891b 0x2bda247ca1f15ed 0x1b4c57b4493994e))) (q (q (w 0x125e7f18af6892b 0x467a24dc7272205 0x345c57b44a38e4e 0x7ee0fd8af6894b) (w 0xe4a0c3c18715ed 0x1c9c12843938e4e 0x13163938e8084a3 0x8aa0bcc17915ed)) (q (w 0x1c9c03c422b8e4e 0x131e39b8af680f3 0xbe211fc23f15ed 0x1c9c0d042f98e4e) (w 0xd3e393834e8343 0x17ba264d0590be5 0x1fe422f44cb8c0a 0xdbe28a836e88bf)))) (q (q (q (w 0x3c4766815b17bd 0x3c653c846d0206 0x1c82081c4491b55 0x2c62266c38307aa) (w 0x10dc0b844d187de 0x134e7c090be82e3 0x13564f683a11bc6 0xc7c26bc36d2199)) (q (w 0x2b1442789ed09aa 0x136605e8bb289ab 0x104c26c8f971765 0x27f2209c3a1104e) (w 0x1eac2a4841309a6 0x3f62269c45908aa 0x1354269854d0826 0x172209cac50742))) (q (q (w 0x7bc66b8adf04de 0x1eac58c856f125a 0x1dc406b90bd019a 0xdb4817886b1456) (w 0x2a8c413884f0b4a 0x115421384ad0826 0x114c5478457148e 0x1765628ab508b2)) (q (w 0x20e46a285f9176d 0x24b45868b4313fe 0x33c453044d386da 0x1e0c1b684d309a2) (w 0x198c57e87a7109e 0x291c02e8ad301ca 0x116422b8a8f15fa 0x2a8c213845508a6))))) (q (q (q (q (w 0x2ad456284ad0826 0x104e2b885c480bb 0x153a22cc57122e9 0x1346056913d1bba) (w 0x1eac2a786b92001 0x373c268882705de 0xc7c27a44d3895a 0x400226cc4ad09ab)) (q (w 0xbbc26c841b03b2 0x13da26cc827095a 0x106c0ec8da5192a 0xe9c26c80551b2e) (w 0xdb4413886b05de 0x15656284ad109e 0x1e9c6cb82330999 0x1544f5822b09aa))) (q (q (w 0x373c26884d30ade 0x209c427836d10d6 0x153a02acac5095a 0x36ec5c0422b93e6) (w 0xbbe4f9854f0f4a 0x15655a805d00a9 0x2fcc0408c5109e5 0xae4f9802b0fc2)) (q (w 0x3fc58c83f11455 0x271c015405d8192 0x15c47558a6100ba 0x134658687188057) (w 0x2ef4547844d0056 0xc8418f8323005a 0x2bc43d387a505f6 0x2bf43bb8aff0f06)))) (q (q (q (w 0x24bc02e8f9c8057 0x16642268c8d140a 0x1e845de854f151e 0x2bfc3bb87830642) (w 0x107a016c5171546 0x172269c513138e 0x2a8c57f805d89a2 0x13540848a8e89ab)) (q (w 0xd440c484d309ab 0xc14227854900fe 0xb453c80cd0f56 0x2b14551802b0a2e) (w 0x1ddc00380050f06 0x13ca015ca4715fa 0x3e040f78199063e 0x129c3bb90bf1876))) (q (q (w 0x33600280ff005b 0x3342ea861f0059 0x15bc3d2402d800a 0x116401640cd8a2e) (w 0x1ddc06683a1094e 0x323408e88a4805b 0x16342cb844b15be 0x1e9c04a85d3151e)) (q (w 0xbec5158ae914f2 0x6d429d82090422 0x442c2fc854f0aea 0x44244e385d517e6) (w 0x1ddc0668afd0f06 0x2bfc0168aa30fe2 0x15c48994095820a 0x2b14016802b012a))))))) (q (q (q (q (q (q (w 0x44b414c402b8eee 0x2b143bb802b005b 0x256698832a8057 0x2c6207fc12b1455) (w 0x3fc85e80d709a2 0x2bfc3c183ab089a 0x4ae5518afd0b4a 0xf1c0d4827b0f4d)) (q (w 0x1c002839b01ea 0x46c2b8854e800f 0x291c08280652212 0x12045f984a70256) (w 0xbba032c007151e 0x153a095c41d0fc2 0x271c4f981998c76 0x106c066812b0fd2))) (q (q (w 0x4ae2b88198819b 0x291c226878309a9 0x75461d8afd020a 0x33408280050312) (w 0x19420d8007151e 0x6660158ac5005a 0x15240c280950f55 0x334014802f0332)) (q (w 0x2b1401680650836 0x113402e40298056 0x17657f8105148e 0x271c2e886171735) (w 0x1962a681eb0fd2 0x2564e391090445 0x4554066c29315bd 0x1dcc3ba8de30902)))) (q (q (q (w 0x186c8a1418595fa 0x27e45be81850fd2 0x192433d8ae91066 0x20240028065012a) (w 0x1c547805d15fe 0x1dd41ad8aa315fa 0x252003c50f0f06 0x13da02ec687020a)) (q (w 0x7340eb8ac51c62 0x20b4287805d0312 0xa42a68005000e 0x2b7a003cac50056) (w 0x1b1435f80c71afe 0x4dc1528aff0fe2 0x2b1407f813d217a 0x120455180050b4a))) (q (q (w 0x106c3f4839b0956 0x1dd41ad80070846 0x2b1401580290a9a 0x2e0c6928942800b) (w 0x4641a28278800f 0x18bc42c83b31632 0x2cac5be892f0c66 0x1fc464689f9140a)) (q (w 0x29e422583871012 0x2c4a1822502be 0x20c5518aff0f06 0x42f45478afd0446) (w 0x120407f854d000e 0xd6c2d28c291bc6 0x1faa014c7770eea 0x1dd43b98029018a))))) (q (q (q (q (w 0x332014cc2905a2 0x2d2c4928b2b22a2 0x2204142402b870e 0x2a3c0158449148e) (w 0xae1ad8aa3000e 0xd6c01580072179 0xa40ae90f101fe 0x1dcc3bb8de30902)) (q (w 0x30a42d2854d0eea 0x266c05c822a800f 0x1c01640298016 0x2ad45628055000a) (w 0x56c18387a68057 0xb61e08b830352 0x1760af83770341 0x15bc37f82671a65))) (q (q (w 0x2c02e87ab0f4e 0x1234240845916be 0x28ac07f8a610c3e 0x169455190bd07de) (w 0x30a4003802d151e 0x153c07d89f280bb 0xff43f0882b1456 0x8e453084a3197a)) (q (w 0xf94005876f054e 0x28242a740659852 0xf3409886c10ade 0x1942cd8117017a) (w 0x42fc697845907ca 0xb4547805d094e 0x92202ec0071852 0x291c51580658d3a)))) (q (q (q (w 0x3cc0778adf0bf2 0x15bc4f981ef0b9a 0x20ac697854f15d2 0x2562cd8459083e) (w 0x291c02f81ed15d1 0x3cc56f85f90c2e 0x27cc0f785cd0192 0x17e2cd85710ade)) (q (w 0x35c58c901f1249 0xbb434b8a47089a 0x424205cc23b1412 0x2ba422680d7035a) (w 0x2e4339866b148e 0x1eac41584230646 0x3fc551805f0a9e 0x169404a8481094e))) (q (q (w 0x166c014859b15fa 0x1740038aff0012 0xa6614802d151e 0x291c02fc15f14f1) (w 0x42fa04ac44d0896 0x1204551841d0472 0x2df449791551632 0x43bc64689f9140a)) (q (w 0x32404a8ac50ffe 0x3fcc2ea87e115be 0x17457f87830b9a 0x2a3c56280290016) (w 0x2bf40028c29005a 0x2e630d856f0ae2 0x18bc4998b351919 0x9042408aa30512)))))) (q (q (q (q (q (w 0x9ac17e8de506b6 0x1e943d5882b0dfe 0x2c04a80b90a9e 0x1e0c0168a8f0052) (w 0x2bf40038c2915fe 0x16562800500ba 0x2417e815f1285 0x2ad40158004800f)) (q (w 0x2f1c005400580aa 0x80c698402981fa 0x2b7a015c301056a 0xb628d83eb0bc6) (w 0x41e45c9803b1181 0x14744e1889d12da 0x47408c89251256 0x1a9c69f8e7b1212))) (q (q (w 0xfbc1c3823b01be 0x50202ac2910dde 0x1d8c2ae8b591fe2 0x345438a8db5011a) (w 0x227458d8cbf1726 0x1bbc1d587090a82 0x8ec1ee81c5090a 0xd1c14883ef070e)) (q (w 0x2cac53789c30dca 0x234687405d94c2 0x71465f8b930676 0xe1c11d83dd14de) (w 0x211a05cc29107de 0x20bc4298afd1932 0x36d43c18b59100e 0x270c4dc86e51a2a)))) (q (q (q (w 0x29bc05c8903120a 0x1c242a0823b126e 0x121437783870756 0x2f621380e714c2) (w 0x20bc454895d0f29 0x1d8c2ae88f3007a 0x1b94186808d1266 0x2e468a87151b6a)) (q (w 0x2c6c47b8cbf1726 0x150411d80bd113a 0xfbc1c383ab0e12 0x298414884850dde) (w 0x174495403d81ce 0x298401e8eab124a 0x2c6c7ba80b8807b 0x24944958b2b113a))) (q (q (w 0x1c242a0803d1a7e 0x121437783ef0756 0x2984242805514c2 0xf61d587090a82) (w 0x3c718820f21dd 0x10d404a8ab480bb 0xd240e78ca2811b 0x104005409589ee)) (q (w 0x2e622690908083 0xee2025c04b0265 0x189c8ae40bd8866 0x13b48128be2818b) (w 0xa2474583d8819b 0x45e224900e81cf 0x1012098c23d07c5 0xfac15f41338c0a))))) (q (q (q (q (w 0x50655787fc826f 0x77c27b415d9102 0x6163ac8bfe82bf 0x6661ed8b6b000d) (w 0x365a0d0c61b18d5 0x13d443582330636 0x2ef42568309035b 0x201c4078ab508a6)) (q (w 0xc2441381ac839b 0x3caa0d6cbbd095a 0x22641dc41d58eb2 0x80e21a8b0a83d7) (w 0x34c418e817d05d9 0x13c172422393c2 0x32488b422b87ae 0x12610980488467))) (q (q (w 0xcca11cc2ad07c5 0x6ba120c2ff0f32 0xa035c06b184e 0x27e4595893f16fa) (w 0x8ec6b080e91252 0xe1c48435101e 0x7aa124c17f0629 0x2426441eb9aaa)) (q (w 0x13d213cc3eb0886 0x7fc29d8d310952 0xf42142c4550602 0x1b9c22e42938212) (w 0xae22a802a854f 0x6c2037c06f1fa5 0x28e0e480810146 0x2b120c3c499030d)))) (q (q (q (w 0xfac31b41b1812e 0x82e600820a8393 0x6c215fc62115d1 0x312168cfa917fe) (w 0xfac1da40c590f6 0xbb62b88fac85cb 0x2ba2177c61515d1 0x844574430590fe)) (q (w 0xc263068ae88423 0x2ba2186c88315d1 0x1b6c57443158c4a 0xc7e2c48ae88637) (w 0x2ba210bc21715d1 0x19b457443238dba 0x86610c8ae88677 0x2ba21a3c6eb15d1))) (q (q (w 0x1b1434743498dd2 0xd6e36286bc86a3 0x8721e3c6c50d7d 0x1b142c5421d8d8a) (w 0xf46362868a879b 0x1a42202c6c50d19 0x1b1411044438d8a 0x116636288848443)) (q (w 0x82242c6731ecd 0xfe4507402187e2 0x4de30881368947 0x9ba02dc44500b5) (w 0x21ec0d6426f87e2 0x6fe3f881be835b 0x592063c7f7018d 0x11140e141658896)))))))) (q (q (q (q (q (q (w 0x80640a82008387 0x98a22fc87b08bd 0xfc416442638fea 0x3760a180dc8593) (w 0x1520a1caaf04f1 0x57c36140558e92 0x57a13cc33b0636 0x9e4424801703a6)) (q (w 0x57e18a87fe802f 0x132a0e9c3090ffd 0xfcc085427987d6 0xc7c10c83488613) (w 0x190c32287ea8637 0x1fe03f8e248677 0xab212fc88104bd 0x344c2a744c98462))) (q (q (w 0x8b2265c81f103a 0x206c1b541fb83f6 0x9e62cb8278845b 0xf1a1b5c4691571) (w 0x60c03544d18c82 0x8645f9406b9056 0x86622a830109ea 0x134e226865d1251)) (q (w 0x2c6c4ff8cc10e2d 0x1356194892b161a 0x223226cc8271329 0xc3c20481c1015e) (w 0x6c123885d0ece 0x2241fe8a568037 0x11b457d40af9442 0xfa41d182ac89b7)))) (q (q (q (w 0x137623a8b9087d3 0x101226fc2bf0ffd 0x2c4a276c7a90a9a 0x200a277c17302ea) (w 0x14063af84f1857e 0x2aaa287c3991831 0x159c29e451388a6 0x454c1c045198a7e)) (q (w 0x34e069826c8a3b 0x7e00f801d0775 0x1402117c659045d 0xe3c6ba426d861a) (w 0x1e3441d451f8906 0x148e3ae8bfc8a43 0xf3a294c23b1acd 0x9da1e7c3d50706))) (q (q (w 0x16cc722452b84ba 0x964203452d978e 0x101e225820e84b3 0x45846a2452f87fa) (w 0x195c06f8b650faa 0xc343fd45398c02 0x1faa29dc2bf155e 0x32c420a82b1072e)) (q (w 0x27419582df05ce 0xb746c08bf30132 0x1154180882106ee 0x140c2ec8f748133) (w 0xc3410c40e381c6 0xb8415884108433 0xddc3ad8273065a 0x95406d8d3e8563))))) (q (q (q (q (w 0xb9e15090be85bb 0x5da195c78d0a55 0x58618390f502c2 0x2e0c005827b0605) (w 0x1d8c1a283b082ef 0x362c42c83d90106 0x5da181c48117e6 0x3d94554432d9c5a)) (q (w 0xd14229825a868b 0xd162898aba84b7 0x291c53c82231569 0x1fa43518c288447) (w 0xa240898528872f 0x1312089c2e5090e 0x28409a43b186b2 0x1e841b78d1f19be))) (q (q (w 0xd408d82410a9e 0x286230851700da 0xe659a80d30071 0xb7a069c93d151d) (w 0x2f8a066c0cd009e 0x1d5402790a320fa 0x312c31380cd053e 0x46e1b88170819b)) (q (w 0x427a05ec3890179 0x300c5e886270702 0x8ac027812f0ebe 0x202448e40cd819a) (w 0x4d618a81b6825f 0x2c4a0b8cf1f0679 0x34434c89af1d76 0x302484a8a03003a)))) (q (q (q (w 0x163c0f8833d02e2 0x25a00ec6590bf6 0x39461540d18a1e 0xe443c04171927a) (w 0x36b45f18d908457 0x17fc03242418962 0x13cc2538ab480cb 0x2ad216fc427086a)) (q (w 0xe3c08d436f817a 0xf6615f915c8237 0x13b220ac315176d 0x121e14c85dd0ae2) (w 0x13c20dbc2ef036d 0xc343ff42ef861a 0x4082278c2bf09db 0x126a287c6010592))) (q (q (w 0x7c443449b897a 0x41d46f6838b071a 0x99c291401f8766 0x3bfc81442678dfe) (w 0xe8e1d18d46871b 0x90615083d70481 0x13d20e7c1cf0101 0x463419b4095812a)) (q (w 0x20241818f828543 0x202c40689728607 0xece0ec84d0866f 0x4640df86a10395) (w 0x222c01b85608233 0x71445c889b121a 0x2cac1c385290c5e 0x19040ec835a806f)))))) (q (q (q (q (w 0xc5410b816c837f 0x79c25081188397 0x21ac25b835a8233 0x20540c341d990d2) (w 0x79e30d81c6830f 0xd6e5698fd11589 0x13462c985911625 0x3caa289c0d7022d)) (q (w 0x11bc53c45178e8e 0x21ec4378da48a47 0x76c1a580808a57 0x150e27b84fb1b92) (w 0x10722a2c1f11719 0x19742a24551897e 0x2cac59a84b88a8b 0x29e225cc95112a6))) (q (q (w 0x12f4025455388aa 0x3b6c59090428aab 0xeba250c7f10942 0x126464245578ee2) (w 0x124c252455d871e 0xd2429a88028927 0x28ac0b5c31502d6 0x13ec27b8d3103be)) (q (w 0x119c1808f170a86 0x74419283c8894b 0x119c716836b1d9a 0xd4425241d19a62) (w 0x13dc27d830103a2 0x3ef40a441d188ce 0x291c5308adf07ee 0x129655a838f15fa)))) (q (q (w 0x157e1e483250355 0x1294273c36b09cd 0x120418081d31546 0x38b427d837709ee) (w 0x119c4da81d115a6 0xdac765855e83a3 0x75c71681d106a2 0x119c27b84fb1a62)) (q (w 0x52a0e8c467065a 0x74e2338b831c5a 0x74e0e985c70ffd 0x38b41b581a70295) (w 0xc8c3ff414b88ce 0x7440e9814b06a2 0x297 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,314474552304816199716676476972),(2,1067470222292156474),(3,75565907353110007013286051),(7,5704785945),(8,1040449),(11,633902076238717151375579906144),(13,28683330126454147471852399410325799723575007215637),(14,170161456337580556350720331362972708651037),(15,7221300421399992395793164996616228),(16,11363577188362450542617),(17,1031441425945133208),(18,62870636617056572025176197),(19,103065612032041606598361113),(20,846776246620856469),(21,1153027620029702297),(22,103370499912672967666360345),(24,66498963701488990584733843),(25,108312969625746),(27,37726193090583167974138823245618743910828318261252),(28,1032535084664186333097143738413),(30,6198569935059070410805),(32,65289853301836486536216721),(33,1148538315999994006),(36,7969862727489610219665),(37,65289853427952121523052701),(40,64684468149412624390660248),(41,1744936),(42,255046176605927825665819967513),(43,11363464596172608577555),(45,96718677692073662367473689),(46,9482009292844143386649),(47,102815277228076),(50,38388006895679899852578841),(53,66499000599488435621961876),(55,519997982211214556927826553360643860406292),(58,837755300987019325),(59,8052879221495243162489908097294361),(60,529893651848868175432467521639),(63,97318323159199),(66,119697676230352541602906172),(67,103916399665180),(68,11342643257),(70,89618586771509),(71,14227611673),(72,12986944728738331762705),(73,4686035998007800537148),(74,9445602264933595406487),(75,2080833),(76,77380587377135108245233828),(80,38053472008014293418654931751623884933),(81,42041926796258924379879632868564156556),(84,1711436585126076507),(85,11341930521),(86,140204712886460),(87,954846689523867701),(90,4362403865),(92,14020097521897922011165),(94,11363460090922572947476),(95,963870387829194903),(96,309521886043632802900539277344),(98,140200685805670),(99,38386973832962032150175769),(102,106115154387097),(103,940927521757140248149421752349),(104,824258248282677313),(105,12544596671387574902813),(106,64684283659445092863901845),(110,38388006895679902000275481),(112,1072075721021270115724938166301),(113,7221379649562506696173298448048133),(115,51511499807237648516713533885433438258),(116,4612100382032457539604),(118,8154420250116200046739),(120,869294244422131756),(122,117110136389781),(127,106108509732888),(129,93089354384378223936118804),(133,37782510824073876493230109),(136,864791196094234681),(137,51512290915309538372503145363024568373),(139,93091014604860054992822292),(140,1072180900297924403201027858457),(141,52174774854100312709263165360219226116),(143,100059920670761),(144,968378385771700377),(145,102266795630643),(146,972864941223780499),(149,130307833176219),(151,2576175532482124349842426826096660),(152,1022421581300121763),(153,968391031967105126),(154,17114013792),(155,118207768846438),(157,534854781218009700555769921681),(159,7140255034235639892578951104208921),(160,2097254),(161,559614187684296881913526943846),(162,128657491927237),(163,1384532),(164,12544348967910376710169),(165,9445867994354376155309),(166,104465886912675),(168,71333560112250490903896128),(171,9408839397670125191322),(173,815242252062326828),(174,16980123750),(175,17181122656),(176,9408816864826030923929),(178,38388006927212796845662253),(180,1126024166354935955),(181,9445732852827765784672),(184,240186664894157129163659837469),(187,959370086871048354),(188,1148547111690059878),(192,102762421346443917250895892),(194,16980418753),(195,1022608598485762090107255849015),(199,31133566376635756515336233),(200,693275741697817789794676277265),(202,703177749932507119473033191436),(204,619034401879402659166370947174),(206,68625776815248360883736366296930377781),(207,2089056),(208,1744998),(210,1148521271623327897),(212,125906229436562),(214,1148524020469555381),(216,2080960),(219,17114505312),(220,6491148536387841599699946125541407),(221,92363339210797),(222,93090424349583742737874973),(223,122609909063777),(225,309515538777264968922904731673),(227,8634067138275356352722),(228,995415928669397094),(229,869278850655256672),(230,9445881489759289712763),(231,95668317380752),(234,17114636481),(236,633902378359559146785459413089),(241,9224227824150620070042),(242,37783433251347905183653917),(243,1053963273715228882),(245,2535568626940742411780187117355028),(247,120960709206212),(249,130307430506668),(252,15237474508084322050083),(253,75565981266202486929530982),(254,1745001),(256,945881095376874730880709836847),(257,1711436585125765173),(258,37783433332437438158970921),(261,139653547229249),(263,37782510914146418796437529),(264,106113677893728),(266,2535603288959610947528625515470884),(267,106113677860960),(268,869297544232280160),(269,7121285480700766822554),(270,864779649611399265),(271,309521885785522502704942096409),(272,7084274890716094791777),(273,8117436684470956949532),(276,1153060608667033787),(277,9224444023324234039398),(278,1148557007965921461),(279,114852565035850290759573533),(281,93092785803065894617129005),(282,117110606307481),(284,57430728741762265953615975),(285,974901),(287,633902377805976660794781483110),(288,869299743725264998),(290,9482189451674591428668),(292,527419283148955378952613036179),(293,14056981990751726837801),(296,64986515127861197367566439),(300,732891939054749630109824786437),(301,851279839670779932),(303,1157564206682734645),(305,2474709017821999043587487962570774),(306,99517413490845),(307,125908376952995),(310,12953395296),(311,84628386433217749590450201),(312,38388006913677255932002349),(314,1148536115030319257),(315,309517654655852327595556642852),(316,122060220833894),(320,10847144907794593128457),(322,1153027620029702301),(323,100616656617574),(326,8375812721243422630051),(329,959369537115234437),(330,93094151118809987694370852),(331,3763455571901743947810),(332,139102986444987),(333,869297544702009501),(334,309521885859327508242703425577),(336,7932924206095166324889),(338,14294974528),(339,5192824253636286842672247927619625),(340,100617059360870),(341,314474552637028746872188534829),(342,783718705347706983),(343,2535568624824531810044838058237984),(344,71335072835346974673051817),(346,9445602263834016743577),(347,314474552489270128004347174937),(348,117108257030208),(350,8670816494189718904986),(351,1777760),(354,15237582615918338859061),(356,103064173140964010541621273),(357,16845856894),(358,66196658585723574263423029),(360,2072808),(362,1139534964633067701),(364,117111746961561),(365,983017483092843182443794210834),(366,93089354393389821237338117),(367,58337423097458339112001589),(369,8449590678241492107427),(370,1044959372793659494),(371,869297544702009446),(374,1044961022464073892),(375,15570837600),(377,66498779238551853317988485),(379,17114833109),(380,6752323574879495544935),(385,157161253969118913780506790589034239813775684006792255814343516210),(386,17249050720),(388,37782510824073876426006557),(389,51177813299867942747797003798319407120),(390,17248559200),(391,94905178115550792137392154),(392,983017480694563784281116934169),(394,14563876960),(395,11363757331797856657444),(397,9445732883616775676000),(399,14026940512),(404,11363487116369903132708),(405,37782769240621044768088109),(406,117110606307501),(411,217711691915340),(412,7707625166437569287075267407683600),(413,124259512238235),(414,14020088499304699232315),(416,2535529008023191561225127976149012),(418,7822270767093862891578),(419,9445723876418527690848),(420,9445732883617782431840),(422,103916399665196),(423,58337570702943275892023399),(424,1135028616360591457),(425,9445872513899740799149),(429,16979230784),(431,968374535937269908),(435,96721112518172906155647001),(437,106115020071059),(438,17248010304),(439,11364032048075249000468),(440,94905362591999278646140963),(442,1153027620029669533),(444,17181745254),(446,1044941227764777105),(448,14362927207),(449,15369789542),(454,3568538470442140847826666733066568664227192836),(456,15772442726),(457,529895767727392498004322877543),(458,1053967672365301863),(459,117110539182233),(465,1126025815018365091),(470,131406874599526),(471,1071984269831225446),(472,131407545884775),(473,139652943274081),(474,1044959371652808806),(483,1144036915529629793),(486,114912656490593),(487,130857252995174),(488,9298154428528259072097),(489,131407344418919),(490,15638241382),(491,15637749862),(492,17180704864),(493,15235047526),(495,140203772993638),(496,1384534),(500,57430728746265865580888167),(501,14430036070),(502,140752858054758),(512,13134568225872583958569),(514,8154442781860312612961),(515,37782510914144219571789849),(518,17181630566),(519,1148547113166618726),(520,129757741351014),(521,1139541013557911709),(522,140752857538656),(523,584365431650461100515561529484),(525,855787295844155546),(528,220455168622608),(533,129757741686886),(545,9298154428527721807969),(552,15369699430),(556,1157564759123951713),(558,17181614182),(559,77682118004399246631510118),(561,1071984269831364710),(562,14564253799),(571,9445881505155003195495),(573,125355600715879),(575,11400380600668360351776),(578,999919528095211677),(579,626466576472409237758728700001),(580,94019519832167),(582,117109331009638),(583,1044943977483362406),(584,1876181),(585,1031428780554788966),(586,963870936511217766),(587,70126036357782601903415398),(589,631424984836087899983671640167),(590,14093884494344469569567),(592,51510160858682525777925392121121079300),(593,11363649248705535975465),(604,6510962998915241886398222254399529),(605,304565894498710806495960145956),(610,131407545745511),(611,1253478),(612,783718705347731559),(613,16980599013),(614,125907236061286),(616,3911092595229584539652),(617,314474552489270128005286756381),(618,2535568626032830440363160601272356),(619,58337607614451319915397184),(620,9408681751339114668176),(621,1153027619761266845),(622,9445881522748329992365),(623,2097248),(627,7121289988699246051485),(629,17248559230),(630,14497095776),(631,32039338390617948640468996),(632,1581152),(640,17181253728),(647,37782510923167361879416857),(649,93091014604860054992822297),(651,17114341481),(652,1044953874564694152),(654,1031445275242717287),(655,215421214094099937569714470937),(656,14020088501504192249901),(657,139101174472748),(660,11437233557519181594646),(661,1148524020469407901),(662,103366241132697),(663,37782510914142569767444505),(664,8560266639634079228068),(668,309517654397525850770360270873),(669,12952846432),(672,125356406538277),(673,633902074024950221149574529175),(674,309517654397435780977037541405),(675,222658218901580),(680,77078245219249010892988586),(681,106115557187628),(682,77076990953241989663269021),(683,8744815164409276579942),(684,6752323551234089263128),(685,12544182333624451440660),(686,11585127268431583174698),(697,8154384221869138354346),(700,14020088513049668526157),(714,14757800630218742456338),(720,8117540287063797440674),(732,19607898005299889564447825843500253192),(750,139104060186811),(791,11437260579666835972134),(792,139103926198429),(842,125352715067437),(867,765076263939606970228950638612),(872,76473302842704113206362140),(883,267426182052009765736313929769),(929,37782510914145868839157785),(948,99516876365868),(985,463042169349179571497212215443),(1005,2398315445104255696916),(1007,93696104703966974746763283),(1033,37782510923167361946525725),(1061,38388006855146403896139805),(1064,37782658519622006639837229),(1067,14093884496544902397999),(1071,292183168932578194416992460808),(1073,1153060608666984621),(1093,216056316706820),(1095,218255339962372),(1096,220459195646028),(1097,128450877253388956818538501),(1101,217706389553168),(1102,3481897),(1103,309514329408723493776458547220),(1104,213858098855952),(1105,3547417),(1112,3219725),(1113,3166831054731258442075770483596567635896172548),(1114,3350797),(1116,215507366297616),(1120,224853215133712),(1123,19647332235249081842450464),(1133,1031430429688086701),(1141,3514653),(1142,3547421),(1149,3416379),(1150,3186983),(1157,3547433),(1159,742796666782169733297973993489),(1163,3416365),(1165,3547437),(1167,11342413888),(1171,309514329408669446731498463249),(1172,314474552304820703316169605156),(1175,3547445),(1181,3547447),(1182,12544222867120810532893),(1183,3383611),(1184,11363464595622852927529),(1186,99516876611628),(1188,1769969634238832644),(1197,3547457),(1200,216061149134924),(1201,3252549),(1209,217710416576588),(1210,532372554574119449421138993312),(1211,139101174472732),(1212,224307486343244),(1213,12617996332616766644249),(1219,93089686457301145810575380),(1220,3449173),(1223,3383639),(1230,8154447272264659714180),(1239,3514721),(1242,9445602263833748283552),(1245,3449189),(1247,257522056795314166893839196185),(1251,990909029164671124),(1262,9445872497403911159852),(1264,7121285482900595490973),(1271,58488607943028570344134893103644655632),(1272,2576106206328656309979313431003161),(1274,218256615301124),(1275,71636086715060426458071173),(1277,309521885637935054162676383776),(1292,1031427680908845205),(1298,17181630633),(1306,815232904803655741),(1314,1148557006153941175),(1339,99516809420947),(1367,1908838),(1368,160950341060667709701239373856),(1369,1157541660788949056),(1372,103366241001619),(1375,990910679572709509),(1411,3416373),(1414,3449141),(1415,9445872513899807908021),(1417,3911115109376611991556),(1418,3416405),(1420,11363464596172743024660),(1421,3481957),(1422,13171245515396144840740),(1424,16624242828372074685399044),(1428,1026915284316102803),(1429,3383607),(1432,33249445000048514215288873),(1433,17181614233),(1434,3416445),(1440,11363757331797856657428),(1441,3514709),(1442,3121461),(1443,93091014622876103306788905),(1447,93089501971846011145265193),(1448,8707732492637753811089),(1449,262470491963639807555462742032),(1452,15237560108916392214578),(1453,11363460092572981370921),(1455,990910679572750483),(1456,129757741351058),(1459,122060220833990),(1461,1126024166355148978),(1466,100065961246871),(1470,3383679),(1473,117110606307475),(1478,309517654212968340239942025248),(1483,972894631593811989),(1484,7896030720147173081234),(1487,3911115109377417396240),(1489,17181630677),(1493,2548021),(1494,102816485187737),(1496,17181769881),(1500,105564995911839),(1502,103366643851428),(1505,9445872513899338105005),(1506,97318120980524),(1507,103366240968851),(1508,1139516820744978580),(1511,114852565098906732856778781),(1512,1876121),(1513,12544177830023884120084),(1514,1900697),(1516,70126110225840184721735812),(1518,1384601),(1526,626461740068109465145184551058),(1529,106115691405456),(1534,1044961022799683748),(1535,16980443329),(1537,1745065),(1540,37783433305408145155653652),(1550,160950341060667708600922406932),(1553,16980312257),(1560,11437553315291949621286),(1565,106115422937238),(1573,17181253785),(1575,90720582148242),(1576,9224218816401005355167),(1583,103366375415956),(1591,1148557009039663292),(1594,842259451780038700),(1596,1711436584052031539),(1597,11437553315291949621270),(1598,14056711752231344799776),(1600,304564685462062108636824903716),(1609,11363487115820214427684),(1612,17248010364),(1613,37782732306603249683062825),(1616,9445872513898734166197),(1618,122607426191521),(1620,38083487868852574695440400),(1621,106115422920868),(1626,9224241334949502181530),(1627,93090424327065744601022489),(1634,37782916652443498103365680),(1642,1044961022799282309),(1643,3514649),(1644,477431043960963088),(1646,93696104717478324525719593),(1650,93091900251237576618647572),(1651,102761941677051505598177305),(1655,17181630617),(1656,17181745321),(1658,2097305),(1659,2097367),(1661,16980598910),(1664,267426182051991750787713015844),(1669,103366241099933),(1682,959370086871089309),(1684,17249067104),(1688,106114751766686),(1689,1031448572636504228),(1690,93694961032856553415655449),(1692,37782178872765186853543961),(1695,11363446581224343371796),(1696,11363649243207575085076),(1701,96718677692073663508447261),(1703,108864805871769),(1707,869294244891959444),(1710,1711436585125814331),(1712,1711436584052023349),(1716,1032469801304868079467978063892),(1719,842272647731773588),(1723,968380035307593881),(1724,1711436584387567645),(1729,139652339515511),(1731,106389051217823866460577821),(1735,11363757331797655191572),(1737,96717644530288698027581469),(1738,96717644530287048760156189),(1743,103367511405016791560798230),(1746,9445881489759759892637),(1748,140200551833744),(1750,106115691372688),(1761,93998336303003415255498774),(1762,1711437685778513980),(1764,1144019321196298385),(1770,8670825501388973645981),(1771,8670825501939333521581),(1772,8670825501389309190301),(1774,1153061707172241598),(1779,98960409042985),(1791,17249050750),(1793,7121298999746791547040),(1794,7121285486199130292377),(1796,1049434381964599458),(1798,1130524467246309524),(1800,117659959255191),(1801,85838345315541998721253396),(1804,117112149655684),(1805,17181745367),(1806,9445872513899338145965),(1812,139105067155660),(1814,103366241132707),(1816,17247993920),(1820,13208332683067693391913),(1827,12544222869320035377172),(1829,1153060051394281558),(1830,459406197741830160),(1832,7822230224806176006290),(1833,963857191877664917),(1838,13134969046789176180772),(1839,9445872513898667016349),(1841,103366375415972),(1842,1876183),(1843,954852741670437013),(1855,7896030720147173081237),(1857,107598382910851810972770345),(1866,1135007715773882427),(1874,562205623273948927328412147479558953918485),(1877,11363649245956488470569),(1881,96716463916148333211934761),(1882,96716463916148333211803673),(1894,99516675235989),(1900,13134568226422339739683),(1901,1765480877145907216),(1902,972865490711134341),(1903,96717644530288698296041497),(1906,1148524020133961894),(1910,972865490979594373),(1914,427414925790639929054041973843213276119063),(1915,1148524020133937302),(1916,693275741697817797491660365832),(1917,103915996815404),(1918,103915995889692),(1919,11806208974137992618001),(1927,1711436583582261277),(1930,1765472083938951214),(1932,13134563722822712401961),(1933,846777347407585433),(1936,309521886043776930733535469588),(1939,37782510914145868839198745),(1941,17114661057),(1942,38386973832960382882734105),(1943,12544200349122673451028),(1944,100617461989524),(1955,103064173001319434529439752),(1956,107598382910851808959569961),(1958,869295345544437908),(1961,1391681010508718133),(1963,38386973832960382815510553),(1964,14093884496544365551703),(1976,693273020434064477219677478917),(1977,583960435153454624953173952919534204821524),(1979,3166831054731319291781066349023288816226664452),(1980,217903139613411998060121235461),(1981,1761382),(1982,102816485318825),(1991,1445724208050831420),(1992,13134644787066249257001),(1994,96717644530287598515970079),(1996,17114833112),(1997,1031443076219551892),(1998,117112082825364),(1999,8449581680389763965064),(2000,2097365),(2001,120960574849172),(2009,19608019702233996458672799008914849812),(2015,2810165),(2016,250093207596888775321025060889),(2017,119697676230361337964535868),(2019,19607897928538539447156311339269521416),(2020,1139516820879220884),(2023,16980123801),(2024,16980287681),(2032,2097321),(2034,65289927305006456155340949),(2046,12581116359116990382112),(2049,96718677547956825762431021),(2050,529902416081260367648156778536),(2051,869295345544568996),(2052,17114529985),(2053,240189082819596848264777154576),(2054,3712129136497344493447508459798620),(2056,11843363671064806072356),(2057,1761449),(2058,518626220704634439968206028292634708221972),(2059,954846687443263509),(2061,120960574963860),(2062,124807321936038),(2071,140202028310681),(2072,96717644530287598515855377),(2073,53171270007002193249720189475449397296),(2075,119697676230361338300080188),(2077,1711436584387829820),(2090,4605397923188855354481224257171939338926571558),(2091,117658147291287),(2101,96717644530287598515912729),(2111,1711436585059000380),(2112,11363649242107258019859),(2114,125906699329699),(2116,16845996219),(2117,97318457319579),(2120,14020097521897922068509),(2129,96768365985945),(2131,819754099502686233),(2132,819754098428944409),(2134,9445872506201146138781),(2137,117654254460953),(2138,7896062248094149075096),(2139,9335016377732713341080),(2142,100067638190105),(2145,1139511323186667673),(2148,1711498158918041660),(2153,15975718106086196412436),(2160,13171524772660922433586),(2161,1144036915731415198),(2167,17247764544),(2168,139104127500332),(2170,1148524019999678624),(2176,14020088501504527933500),(2181,8080529691580627828893),(2183,9224444023324234113194),(2185,693275741697817789794676293649),(2188,1058449279075770522),(2191,981904030007189650),(2196,10367340416192292880404),(2199,103366643851412),(2200,126035128795207673676472340),(2205,1153060609606656188),(2206,140204712763580),(2210,139103053717532),(2214,130307497607341),(2220,7707625164926153807677894766608400),(2223,17248010336),(2226,1777750),(2236,9298122853297181958239),(2245,7969714102104837202053),(2246,95668116070537),(2247,14362271847),(2251,17114833049),(2264,7969961814379671527572),(2269,1032479775274808703494756999188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478316 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119c71684e706a1 0x38b40a5830d02ee 0x2e0c005414b88ce 0x28fc0858ae082ef) (w 0x69e0fb83f50a3e 0x18e43f583950341 0x746005859b0a9a 0x744221856d1f39)) (q (w 0xefc1de800b0b36 0x9a413d817708e6 0x69c552417784fa 0x267400341d1945a) (w 0xa4c41380f505fa 0x74e1cd845b1ade 0xb8a0a5c14b1589 0x9920ebc3a3104a))) (q (q (w 0xc24551426582ee 0x326452381011e62 0x74c55a80111456 0x99402981770296) (w 0x104459a90c884d3 0x120c6ca84b912a6 0x75c07a427d885e 0x2a8c79885cb0b86)) (q (w 0x74c55a864904fa 0xa2412c888a83af 0x8941f181730e8e 0x120445c81931002) (w 0x3acc06485c701ea 0x3cc48188eb51dbe 0x256c476890b0732 0x20dc0858a051546)))) (q (q (q (w 0x10bc40781d715e2 0x7dc1ff8c99148e 0x2ad4029826504d2 0x440bb864903a6) (w 0x9cc53c40538296 0x5ce2658bc28297 0x24f2073c0e705c1 0x3bc02441779ffa)) (q (w 0x14fc1e682130276 0x1d7c6a7804f0a12 0x1fd482a40498c36 0x9bc06b9128809f) (w 0x2d6c4a08ca881df 0x7a481884e1125e 0xd8c222895b09d2 0x74e1ed800a8277))) (q (q (w 0x2b4a029c05314f1 0x7a600781d78342 0xa4426342139456 0xa4428b8ac50426) (w 0x37c2fe85b88427 0x3d4c18b4259823a 0x9a61358a7884cb 0x80c63d865b1de9)) (q (w 0x202424c84351ac2 0x249449f8b2b070e 0x134a135cb0d13fe 0x3d1c797426f870e) (w 0xaaa139c11d0bfa 0x9aa13ec4990872 0xe18b80030c9a 0x47469a85fd1b85))))) (q (q (q (q (w 0x2f54515426b8b1e 0x4456242ab8e8e 0x1d1c1058ac485c7 0x82e155813d0426) (w 0x9c4001c26f0005 0xe1c718836d15e2 0xc0614881a084e3 0xc2615f87471005)) (q (w 0xc5e08e85fd02a9 0x2b3c18b840d15b5 0xc8e06f8ad2862f 0x1c5c449878700c5) (w 0x2c8437888b10a06 0x7b408a8b9f1172 0x5540c08ef90322 0x2b4c3008e4702b2))) (q (q (w 0xc0415582c3051e 0x2c6c4968b4319ae 0xb0415d8d3f1256 0x24b466b831700c7) (w 0xaec16082911a7e 0xc2418082ab0586 0x22844e6874a822b 0x335c0aacef90322)) (q (w 0xb041478d3f125a 0xc2415582c30576 0x4541f685f90e12 0xc0415583230522) (w 0xc0419182aa822b 0x1ebc7ac8aca82b3 0xe0c1e782e51012 0x1d1c5678ad71566)))) (q (q (q (w 0x60430081548303 0x24944968b7d19ae 0xc340ac8d3f00c6 0xa441478289022a) (w 0x84c16182bb0582 0xc0410584cf0556 0x4568b2880080c7 0x7d472641558e8e)) (q (w 0x163c42f8fb30b72 0xa3c0aa811d0d3a 0xc3415582c30582 0x183c6c185f90ffa) (w 0xa443a3820b1002 0x9ca0aac2130796 0x5545808ae30cae 0x84c16182c10c1e))) (q (q (w 0xc344008bff0556 0x2b4c10587470ffa 0xd1489741558602 0x56656b8f57156a) (w 0x60655a825b225d 0x3640c08f2d09d5 0x32418684cf02b2 0xb04109830122ca)) (q (w 0x5543a387fd1002 0xaac1058063151e 0x6a401483c880c7 0xc6a014cbc7210a) (w 0xafc6114155862a 0x646120849282b3 0x29e20facdad09e9 0x35403c420b88ea)))))) (q (q (q (q (q (w 0x3561cc83c10786 0x1e8c190899d0809 0x121c2ee829904f6 0x44ec2024213977a) (w 0x2d3c53c42419942 0x2a12dc42708de 0x1a740bb408d811a 0xbec53c41778cb2)) (q (w 0x2b7c0b88ad284e7 0x308c15f8cf70c36 0x10c40088e3104ba 0x2bf42ee8ab50712) (w 0x1e0c42781b10f1a 0x211c40e8e288557 0x291a15dc471215a 0x2bf471882bb0556))) (q (q (w 0x6c400887830f1a 0xf455142ab909e 0xb0e67b8ade8583 0x132c70e42fb927a) (w 0xc2670d8ade8603 0x22040acc159127a 0x29841fe8102862f 0xc5c4c6892f19e2)) (q (w 0x35c440830114f2 0x15041fe83ba8603 0x1ff43af83ab14c2 0x97c4c6892f01ae) (w 0x3c56283010b4a 0x29841218098862f 0x2a8c85e8d411a7e 0x218c1a9812b196a)))) (q (q (q (w 0x277453c8ab51042 0xc5c21384490866 0xeac12f830115e2 0x3c56285a501ae) (w 0x134204cc98d125e 0x2f3c5ac87850f16 0x98411d880f0712 0x26244ff8985049a)) (q (w 0x86484884d68257 0x27fc0958ab508aa 0x97453c844d1312 0x34a449e83e08257) (w 0xeac06981348433 0x9d47878ab4826b 0x3e6457e813515be 0x6c4313803d1546))) (q (q (w 0x2c344ff8af1099e 0x10fc1d585410776 0x4d653083f901ca 0x2a8c8c686bb0225) (w 0xebc1da848f06ae 0x146402281d30016 0x4dc166840f0a9e 0x34a45d8411387d6)) (q (w 0x2abc0898adf01a6 0xeec4928b2b026a 0x189c07283ab0a82 0x6c453083f9087e) (w 0x2b7a069cbd1099e 0x189c7328803048a 0xc22089c44d0eb2 0x44c515814900ba))))) (q (q (q (q (w 0x38c40ac405d889a 0x2b1402e811395fa 0x28ac67880d280bb 0x8640694135801e) (w 0x3c0d88a2b026a 0x399456f40d3899e 0x105209bc245026b 0x4dc6778adf127a)) (q (w 0xff402e4137889a 0x2b7c80980d314c2 0x34c09b8a2b0292 0x1760698ac50226) (w 0x13b2069c75915e1 0x35dc1b74113862a 0x24c5028adf125e 0x38c4275844d2122))) (q (q (w 0x44c072825719ea 0x4de56280cd14c2 0x56671880b909d5 0x4dc0e9cbd115e1) (w 0x1d7c01e80c4826f 0x2bc457f86271006 0x5cc53c421997a2 0x350412d810315e2)) (q (w 0x2bf46258a6107de 0x262449789ff0172 0x2e61c380e5131a 0x1d7c0b9c03d155d) (w 0x2bc456f86131006 0x86405c805d127a 0x2f1485140b98226 0x29841218af119ca)))) (q (q (q (w 0x26241f783b900ba 0x28144ff81e5125e 0x13ac0ac844d1012 0x2a8c1c380b91c62) (w 0x2b140728113026e 0x13ac044884a80bb 0x2b1418686011c62 0xf8205cca2b001e)) (q (w 0x28ac0078e310292 0x113c7be8a788227 0x27fc7879091156a 0x2e454781131312) (w 0x38c4562830d09d6 0x342a05cca2b001e 0x54453c411388d2 0x3714419844b0f06))) (q (q (w 0x4fc1f041379012 0x280c4c78989135e 0x13ac09b89f913fe 0x2a3c1868e310cae) (w 0x4de0078ac50226 0x1fe41db824301cd 0x2814595819d125e 0x13cc240823b13f2)) (q (w 0x282c18140e7870e 0x10642bc8d691266 0x2d441988af10486 0x39c41987830562) (w 0x180485e850f15be 0x32407580bb1456 0x2a8c03487b3070e 0xb7c5f984ab0952))))))) (q (q (q (q (q (q (w 0x2ad40bf821b09e6 0x195c11d83ab086a 0x2bfc7188809061a 0x133c5e28a790a56) (w 0x4fe044820e81cf 0x4a40b34151827a 0x28ac10480eb0c26 0x4a60498adf02a2)) (q (w 0x38c42958aff01ce 0x4a2073c30d099e 0x38c418680e70896 0x3f842958aff099e) (w 0x1261c0804881cf 0x42f41a081370119 0x38c432b829b1546 0x133c22b837501ce))) (q (q (w 0x51c30080df0756 0x4a632b80e881cf 0x39c55a814701be 0x4de40f8e5e81cf) (w 0x22426780e7123d 0x39e523826d027a 0x4f407380b90a01 0x2e46784151828e)) (q (w 0x5660a3813d01ce 0x45c65b8bc50255 0x2a8c14380890dde 0x133c4c6892f0042) (w 0x6340a380df027a 0x39c226815915e2 0x5245128ade8043 0x4f407380b90042)))) (q (q (q (w 0x26417d4021828e 0x5440108afd0133 0x4f40a380e70172 0x291c05c8fe08043) (w 0x2a3c0a3813d0226 0x37455140218042 0x2f7451540b995be 0x39a010c02101cf)) (q (w 0x860108ac50156 0xaea055c92f0651 0x39e238813721e2 0x328423584770481) (w 0xd641e9411390ee 0x4ae233852c822f 0x40220a3c4f10361 0x57c5154149857e))) (q (q (w 0x34a40a48ac5001e 0x33120a4cad3028e 0xf2455a81a90d2a 0x29841f980f9175a) (w 0x14b453c81bb178e 0x326c26340f98042 0x52432b8bad156a 0x2a8c569800f1456)) (q (w 0x1a520a8c02114c2 0x29e40dd82af17a2 0x7c40858ab508b6 0x28ac0a48151148e) (w 0x2a8c1f98ad3001e 0x2ad20a8c02114c2 0x3e4523810b034a 0x298455183f302a2))))) (q (q (q (q (w 0x3c51581490042 0x120463e40f995a6 0x7c40dd814d045e 0x291c53c800b0d2a) (w 0x14b45e380fd0352 0x8462f8e631e36 0x42e0078a2b0ab2 0x243c189833f2015)) (q (w 0x246c4d78d8709ca 0x28145018adf12b6 0x11f4117840304ea 0xc1c0dd869504a6) (w 0x28ac57e802114c2 0x291c0f883cb001e 0x4820a8caf1158a 0x22cc56f80831b52))) (q (q (w 0x1c4406484ff1812 0x2814476900d1db2 0x131c3a480e30dde 0x845308989101e) (w 0x195c6bc89ff1376 0x3024752801c82b3 0x27e44078adf231e 0x1d246bc89ff1376)) (q (w 0x13ba00ec02114c2 0x3f4709800b044a 0x1e2c00e91b10192 0xbe407181590f0a) (w 0x26ec31384c70e92 0x28144ff88ed1312 0x29e422d8ab51af2 0x845308af102a2)))) (q (q (q (w 0x28ac2ac83990cae 0x7c457e810b001e 0x28ac5e88ac5148e 0x52456280f9001e) (w 0x131a00ecad315fa 0x2f4457880e3840a 0x2eb477e8ab5101e 0x3e4085801d031a)) (q (w 0x2984562800f1456 0x2bf40a48ad30042 0x298414e8aae803b 0x29e406980f98042) (w 0x3bdc04a842708ce 0x195c1cc84b31dca 0x256795887b039a 0x2b7c2c7811d04c5))) (q (q (w 0x29841fb8af10c1e 0xe3c069caaf0042 0x28ac0d680fd956a 0x3cac804816108ce) (w 0x10e40d68ab48217 0x42c53c80f9084e 0x25455181d515e2 0x7443d8f2b039a)) (q (w 0x2b4c57e81490cae 0x20cc1258aae803b 0x195c0108a610d2a 0xb0a04acaf11012) (w 0x29e40958a2b01ba 0x3e404a87fc81f3 0x131c0168a2a81f3 0x263c4dd8f91092e)))))) (q (q (q (q (q (w 0x20cc11b89f913fe 0x298418386950506 0x2bc440486570042 0x452016c7f10796) (w 0x4ac515810b81ba 0x44bc017802d14f2 0x2aba016ccab08a6 0x3f944e4851b1c72)) (q (w 0xfdc3008adf1ee6 0x2ec51581ed01ba 0x3c40ad812b148e 0xb404a87f914f2) (w 0x44bc064802f01f2 0x8453084531956 0xb61e58af10cae 0x34e46bc858d2029))) (q (q (w 0x3c43fc8a4703da 0xfdc32b80c901f2 0x2b7c300802114c2 0x29e40958a2b01ba) (w 0xe7c0ad40bb812a 0x2ec1e483c304f6 0x2ee04a8a7908ce 0x10e456f829d1ef5)) (q (w 0x28ac0958a7904fa 0xb455a80bb0216 0x202432b802114c2 0x3c4523402d95e2) (w 0x109c21c843b18be 0x1ff43078adf048a 0x2dc62740bb9002 0x114c655912f029a)))) (q (q (q (w 0x56a078c4a71876 0x9ec62f807904a2 0x119c0958e2d200e 0x2ec04a8aaf14f2) (w 0xb455180f1156a 0x4d2016c0110042 0x29e421c80798126 0x3c455a839911b6)) (q (w 0x6a46ab40bb805a 0x10ec03c40f186d6 0x11a450c80f080f3 0x28ac06e813481e3) (w 0x1e455a84530052 0x2ec55180f1148e 0x7457f81b1005a 0x765698afd0292))) (q (q (w 0x29e2014c46714f1 0x11b453c402d88c2 0x2ee1bd8a7880f3 0x11f206ec27f14f1) (w 0x105c53c40f9860e 0x45619a8a788217 0x29e2095c7a314f1 0x1c453c41358f42)) (q (w 0x5461988a7880e3 0x29e20acc32f14f1 0xc1c1bf415b8666 0x586183828282bf) (w 0x29e20cec37714f1 0xbf453c41a588f2 0x1b60368a788353 0x29e20d6c3070f51))))) (q (q (q (q (w 0xbfc53c41bb8f36 0x7561b98a78839b 0x29e20f2c31d14f1 0xc9c53c4219864a) (w 0x19e0338a788437 0x29e2034c06914f1 0x375c53c42259bb2 0x9067028a78845f)) (q (w 0x29e2125c57314f1 0x34c453c424d93c2 0x96e7018a7884a3 0x29e212fc9f714f1) (w 0x43d453c426192ea 0x9b64da8a7884c7 0x29e213dd14d14f1 0xaf453c427f8f66))) (q (q (w 0x3b60768a788507 0x29e2143c3071651 0xd3c53c429b85e6 0xaf61a98a788563) (w 0x29e2166ce2d14f1 0x92453c42df9baa 0x12e0258a788493 0x29e2003c00714f1)) (q (w 0xa4c53c41998332 0xae0158a788527 0x1fa142c28514f1 0x136453c407f860e) (w 0xbe626d8a7885e7 0x29e2050c0a114f1 0xcb453c40318062 0xbf626e8a7885f7)))) (q (q (q (w 0x29e20f9c30703e5 0x6140d842ff8aaa 0x27c41614185909e 0xb0e0108a6107ee) (w 0x12641618cf51455 0x6141098ab5071e 0x213c0d8818d08d6 0xd5470441858b4a)) (q (w 0x399c05b83e707ca 0x1ff462f8cf517da 0x6340c28aa30732 0x213c0d8846b0042) (w 0x20fc05140b78b4a 0x179c27d87eb0136 0x12c41f38051041a 0x8c411b8dad095e))) (q (q (w 0x1ffc7318ecd029a 0xaec1cc8f4d2186 0x3f2028c46b1572 0x308c3f582d5100e) (w 0x11ac1ce83c1046e 0x2ae488f884f0362 0x2a8c078846b026e 0x308c05b8a4700a2)) (q (w 0x16943fe884f0362 0xe1440a80d28137 0x26c7668bc90302 0x2a8c0788c230ffa) (w 0x4405b8a4700a2 0x57a04dc84f0362 0x13dc27d8dc90696 0x26c5158209175a)))))))) (q (q (q (q (q (q (q (w 0x2dc52380e700a2 0x440d88e3108d6 0x14657e8021109e 0x37741bc83b110d1) (w 0x211c20281f30c6a 0x29da051c0ad227a 0x326467a40b7850e 0x44c55740d380a2)) (q (w 0x3c5628f2b01ce 0xe740bc40e78b4a 0x34042f485e5047e 0x1dc412981d910d2) (w 0x4dc2098af106ba 0x39c05180f11b4a 0x8b43c18aa307ee 0x11ac6379009148a))) (q (q (w 0x34c515800f158a 0x14457f8cfb1932 0x169457e802114c2 0xce4a2803280a3) (w 0xc2051c27b0e3d 0x207415e403180d6 0x9440ef816a80d7 0x39e0cf814681a7)) (q (w 0x168470c80f5157d 0x4041e240f18c36 0x4de3f2901a81fb 0x51e51581a71545) (w 0x39fc213834d156a 0x51a0b5c0e7059a 0x74203acab500ea 0x2ad403a8a49085a)))) (q (q (q (w 0x404083816a80eb 0x14c09b80f5047a 0x55a0a3c0e710e6 0xa3435b804316ea) (w 0x2d9a021c6070fca 0x4c440088670a4e 0x51c30381ef0086 0x14c09b810101ea)) (q (w 0x10e7d080e710e6 0x44f433881bb0a9d 0x82c43982fd015a 0x4de4128b6a8263) (w 0xd3414980071c31 0x1d407341478fc2 0x208c0a240758262 0x5162cb81ef0fd6))) (q (q (w 0x51c3f54157826e 0x55c03a4147904e 0x39c0988fa100a6 0x1d60218137028e) (w 0x39c0abc65d148d 0x1fac41181e682d7 0x4c40738fa100a6 0x38620bcc043026e)) (q (w 0xd9a0c2c769128a 0x1a5c502887112b6 0xffc52389fb1af2 0x298440780e703ee) (w 0x4464c416b82d6 0x2ee40398158833f 0xf942a5813900f6 0x122443283d3098a))))) (q (q (q (q (w 0x5ac0cf40739732 0x2ad40988a2b1d2a 0x1cc0218137028e 0x2e643f080f50546) (w 0x166c0c28f310212 0x6847d0807502f2 0x42cc5154073899e 0x4dc0a280e700e6)) (q (w 0x4c47d080530086 0x3bec692404381ce 0x1cc601804280e7 0x2d7c01985d48087) (w 0x10c080861f01fa 0x39c0988fa100a6 0x39c02980f08067 0x4c47d08033073a))) (q (q (w 0xbea019cac5012e 0x3352019c0330052 0xcc00e40438eb2 0xcc440801c80a7) (w 0x25c439805280e7 0x3cba029c073158a 0x14c67a4027804e 0xcc569800f1456)) (q (w 0x33ec0894073958a 0x2bfc3fe8aaf003a 0x36940ff825080eb 0x39c57f826300ea) (w 0x14c03980290066 0x2b4c04d801c8053 0x39c01980530052 0xa60298cf51456)))) (q (q (q (w 0x2ad2019c02114c1 0x113421a8a47050a 0x1ce2068ade80a7 0x1d600483a50471) (w 0x126a02ac25700a9 0x26e1d0841f20ae 0x212073c0d72375 0x181c04d4085911e)) (q (w 0x12f4413804b005a 0x2c1c00d8c928097 0x6e06b838912a6 0x128a04dcf771b25) (w 0x2a3a078c33d168a 0x10d421c80fd8052 0x1de22280768213 0x44e7e19101066d))) (q (q (w 0x44a098c3871545 0x44e5838b3505b6 0x41ac60e89530196 0x442c2a7413783ee) (w 0x516112802d0273 0x15e58380570225 0xb1c4748b0d130d 0x7140e0814f1c26)) (q (w 0x117c2ab84108227 0x51e1c1845106f2 0x4ca0a7c4651001 0x1dc44d41338b2e) (w 0x3acc75a838c80ef 0x5666498255048e 0xc3a0b5c4450a41 0x844523417985ea)))))) (q (q (q (q (q (w 0x198c07281ea830b 0x98485a419f889a 0x6c621e835a834f 0x291a0e0c079148d) (w 0x192432e85d501f6 0x12340668048838b 0x14cc5ea4049a026 0x33607d820902da)) (q (w 0x17520abc1c502ae 0x932066c0fb019a 0x1a14279854f039a 0x291c10480cd090a) (w 0xfbc428826f0aa6 0xcc0ab8257070e 0x3ee2298234819b 0x4e2066c0cd151e))) (q (q (w 0x9bc1418a4705b2 0xe5c06683b307de 0x154c02487090a82 0x1bbc07d8a8f02ca) (w 0x2bfc01981a10e92 0x3341588aa2819b 0x2bfc07d8a8f02ca 0x1bbc01987490092)) (q (w 0x16345cb40cd8342 0xb144978d8f042a 0x27e45028a8f0a82 0x42414e8dc50052) (w 0x68437780cd156a 0x1c2401980ff0902 0x4f4024815703a6 0x20b422c8aff1012)))) (q (q (q (w 0x2ccc569404995a6 0x43bc59940498092 0xd22066c01115a6 0x33207dc34721c6) (w 0x1263138aff0092 0x2bfc0088ab319e9 0x4415c40cd8092 0x126066804915fe)) (q (w 0x108c20d81db017d 0x112c02940bf9c22 0x7456f8a8f0126 0x202029c82d0b4a) (w 0x5c1a5807f02aa 0x5e10b84f709f6 0x1fe27b854301a5 0x5a066c5471221))) (q (q (w 0x2204235805119de 0x1694014801d105a 0x4456280210092 0x14c18a401795fe) (w 0x34e0088ac50c26 0x82403d831f01f5 0x3f3c57e805301a6 0x5c547805d148e)) (q (w 0x2bfc0248011158a 0x36b40b98aa281f7 0x44562802109f2 0x1bbc870840081ff) (w 0x115c55a8389155e 0xaac0af834b09ee 0x202411d80210066 0x3ec07f8adf0b1e))))) (q (q (q (q (w 0x3f3c57e80d31006 0x2a3c02e8a470412 0x74c0088ac5002e 0x1fa09ccaff0092) (w 0x4e4015807905f2 0x82402980fb01fe 0x3f3c57e80d31006 0x5c547805d148e)) (q (w 0x44562804903a6 0x7aa015ccef15fe 0x5b41a380c90c92 0x29c15580950896) (w 0x82438480bb013e 0x2bf406988030e8e 0x2b1402e8a471f9e 0x46345ec40538022))) (q (q (w 0x2b7c31383eb1dda 0x2542258245053a 0x82401987090b4a 0x2bf487786571012) (w 0x2b1402e8a471f9e 0x1fe03d807d0022 0x424075827f1569 0xa841604095811a)) (q (w 0x2541228adf155e 0x84313918b1002 0x291c7e78afd0412 0x1f40088ac500ba) (w 0x2a3c015807f00f6 0x2bfc02481d3002e 0x17c8698a0480fb 0x324046800b1b8a)))) (q (q (q (w 0x2b1410481671dba 0x3bb4046407f8022 0x1fc0968adf0126 0x43bc32b8209024a) (w 0x1745238fcf15fa 0x1fe3138011158a 0x2ad455183ef04e1 0x94427984a91b5a)) (q (w 0x1c2403c807f0102 0x17452382090066 0x1e600890ef158a 0x1e4225829d098d) (w 0xac877865700fa 0x15047e78afd1012 0x845628017151e 0x1240e987090066))) (q (q (w 0xf6200bcaff0022 0x18147cd402b860a 0x465c57f40498b2e 0xc6076803080f3) (w 0x92203ec107148d 0x110457e407f81e6 0x29e23f8b4e812b 0x29c27487d51f1d)) (q (w 0xe658380388177 0xf8c1f282a9039d 0xbd40ba80cc81a7 0x34fa066c4090816) (w 0x37c127897b1f7e 0x298c5708a2d154a 0x19cc52340fb95aa 0x41e33a8a4681ff))))))) (q (q (q (q (q (q (w 0x394331844d2261 0x3aac5d58c308213 0x154c20e412587de 0x4962188124825b) (w 0x291a09ccb532065 0x442c5234155836a 0x40c419c84e282af 0x27fc4aa842920fe)) (q (w 0x40a0b2c4a3161a 0x1dc185410381ae 0x734115407787f6 0x5ce25e822e82cf) (w 0x291a0bac2730aa1 0x16427741b5805a 0x4e202cc193032e 0xc209cd1012076))) (q (q (w 0x37405040318752 0x25421380ac8143 0x10fc52380950c62 0x21cc4234097812e) (w 0x6ec00880ad95fe 0x109c55a8821012e 0x25604a8429087a 0x4404bc2f715fd)) (q (w 0x2bfa0cbc00f15a6 0x3c56981b7836e 0x44c05a41c58022 0x3b7c83588d303ee) (w 0xfec04a80e712a6 0x1f7c0bd8e128227 0xa44470903b11d6 0x32a42108a05125a)))) (q (q (q (w 0xd8408980e100ee 0x24cc8358edf1dfe 0x25411d80e712a6 0x7dc1fd8011016a) (w 0x4140798c7480ef 0x2b4c55a8077148e 0x7dc05a87db001e 0x147401140e18192)) (q (w 0x5940748af10c92 0x3c569813d01c2 0x3241fd80b50566 0x3860e281e903ee) (w 0x41fc3ef8eff006d 0x2cac4aa89ff0916 0x249458688c715e2 0x2c64148800d0142))) (q (q (w 0x17c0188aa30016 0x1dc523802d0096 0x25411d84cf03d2 0xacc0078ad3027a) (w 0x2bfc05a87db01c2 0x2ad40fb83fb0022 0xde7ca8138801b 0x340db404ba0fe)) (q (w 0x36008800f15a6 0x1e2459a89f5206d 0x29c05d89530faa 0x2d404a836300b6) (w 0x153a050c1f707f6 0x39e085857705be 0x120476f90110181 0x39c3c1825f083a))))) (q (q (q (q (w 0x27405280350486 0x6cc8458c510442 0x166470c806d0536 0xfec09e8095099e) (w 0xb40ba805f03ee 0x271c41380d7148e 0x2840088aff156a 0x7140078ad301c2)) (q (w 0x2b4c2e9800d01b6 0x2aa01ac0e1001e 0x20ec5028aa30a82 0x2541d5878304f6) (w 0x31e204ec0b50566 0x2ac4050c953166a 0x56c1ae824320d6 0x2c036809d02a2))) (q (q (w 0x17c07681cd02e6 0x2bfc1fd8095005a 0x153c32481f70022 0x3c56986730d0a) (w 0x16c05080a6813b 0x7dc01a8649013a 0x3406b8a47038a 0xfec05a8095156a)) (q (w 0x256c4978158801b 0xfec05a8095140a 0x35843248fa2806b 0x2b4c070800d006a) (w 0x6c5a0400d801e 0x25444a9893f160e 0x40ec40783fb016a 0x358432d8d5d012a)))) (q (q (q (w 0x12f476f8ab5006a 0x4457f80950902 0x6e57e81c507f6 0x172401885150015) (w 0xbfc016805f028a 0x27fc01b40318742 0x13544a98b0d0f0a 0x13f455180571d56)) (q (w 0x71404a8257001a 0xd61fd80b515fa 0x34007850d15a5 0x59455a403795fa) (w 0x70c01a801b0062 0x884041803715e2 0x2bfc05a800f15a6 0x3427e83fb0022))) (q (q (w 0x4f410e81f715fa 0xd200dc1c5099e 0x4dc55a836905e6 0x25412b81c302ca) (w 0xfec0088aff016a 0x7dc57e800d09fa 0x714267813d043a 0x2bc200dc01b00f6)) (q (w 0x2b4c00d80318a1a 0x6e57e800d001e 0x2bf41fd81650169 0x2b4c01881c503ee) (w 0x3657e800d001e 0x27414d807f0015 0x3455a802d00be 0x71457e800f15a6)))))) (q (q (q (q (q (w 0x2cd4042400d8036 0x32c1c587910f12 0x29c05d895301b6 0x2541b1805b0fb6) (w 0x7dc57e83fb016a 0x1dc0f4401b838a 0x291c06b865d01d2 0x2bf40e2801b001a)) (q (w 0x28ac006c19707f6 0x34ca016cbd10037 0x40bc00b40318296 0xde13a8016806b) (w 0x1a00bc0c5002d 0xff40814007874e 0x17e414816680af 0x38c203bc82b02d1))) (q (q (w 0x8401e407b848a 0x1fe225832a807b 0x28a041c3fd05b9 0xf540a3408584d2) (w 0x28604a8c1c813b 0x662051c5fd0591 0x8ec12c40a5874e 0x2ae3fb826a814f)) (q (w 0x3ba05ac5fb02ed 0x183c0a140bb87e2 0x31622385448183 0x4ea01cc44b0071) (w 0x10dc08d40cb87f2 0x38643b8afe81b7 0x2bfa073c4bd15fd 0x12b457f40e98966)))) (q (q (q (w 0x3be1ef8afe81db 0x2bfa081c4c315fd 0x12dc57f410b896a 0x46e2608afe8227) (w 0x2bfa09bc4bf15fd 0x21b457f413990d6 0x50e4348afe8277 0x1f120a2c87115fd)) (q (w 0x213c1e34147909e 0x56e0bf8a4682b3 0x291a0b2c19b148d 0x60c523416782fa) (w 0x5ce3448a4682d3 0x291a0bac685148d 0x3cc523407180e2 0x3ae0758a4681e7))) (q (q (w 0x291a0bbc469148d 0x824523417b88ae 0x5fe1038a4682fb 0x291a0c1c20d148d) (w 0x3dc5234105820a 0x65e0d18a4681ef 0x291a036c06d148d 0x7fc523406980d2)) (q (w 0x66e0d28a468333 0x291a0d1c1af148d 0x6340c441a58356 0x4360c6810c8313) (w 0x3e20d5c18d0809 0x45c09d40f9831a 0x3dc0b641178286 0x56c1414045808a))))) (q (q (q (q (w 0x10e06e80428287 0x5120acc1dd02b1 0x108a0a2c2cb01ce 0x6d40d4800702d2) (w 0x14dc02683cc800f 0x2c747a4404d8a7a 0xa64562418d84ae 0x25dc0b9884c835f)) (q (w 0xbac4458f1482e7 0x15741b8886105e2 0x126440a893f16fa 0x4cc0ac82788367) (w 0xa1c017810c8267 0x2a3a017c3c11792 0x4ea086cab50862 0x42c040415981d2))) (q (q (w 0x724099410b8226 0x2a92099c60503f6 0xe241c38ab705ce 0xd0c47e8280836f) (w 0x141c69f83dd12be 0x265c7bc892f1276 0x4740558d9f014e 0x2522053c0df0b1e)) (q (w 0x22a42c78ce70ab6 0x22c5fe803f15aa 0x34fc0a982430026 0x2c1c1c38af31f8e) (w 0x24e466b8933162a 0x1072009c11d0a52 0x9408a403f84e6 0x9603385710ad2)))) (q (q (q (w 0x36014800d151d 0x107a033c0e90271 0xfa045c1b502ce 0x22a01fc2cb026e) (w 0x532045c2cb0236 0x5b40b0918d0206 0x40c06940ab808a 0xf92069c17f0102)) (q (w 0x171c611410381ce 0x21343f18bc9005e 0x22042358029161e 0x4560f981aa805f) (w 0x7d208dc1830101 0x9b40cc818304a2 0x5d40388154826f 0x65c88c800a829b))) (q (q (w 0x27c0b180f701d6 0xad427b834b02be 0x28c797415382fa 0x3b409c415f81be) (w 0x65e65284f482c3 0x118a003c3a7000d 0x9420e2c7730ee2 0x5f427d84f70226)) (q (w 0x2a0e4c4eb0382 0x3ac00541cf8352 0x6a40f281a501ee 0x13cc12881670836) (w 0x73a0b3c17d0382 0x56c1e8824b004a 0x1a40aa81a502d2 0x4de0e08136804b))))))))) (q (q (q (q (q (q (q (q (w 0x3842038c07102a1 0x27c0b681630c26 0x6d40348025034a 0x27e27584f6804b) (w 0x33d20b1c4eb1f41 0xb2c003416989d6 0x73e8af84de82db 0x2a3a0dec2570379)) (q (w 0xfc04041d18036 0x2a9201fc1b50116 0x3e441ec408b826e 0x112c65b892b1636) (w 0x4de1fe8af104ba 0x28aa0dac05d15a5 0x103452c405d80ba 0x766200845c83a7))) (q (q (w 0x76e5518d3515bd 0x776114913b0359 0x211c89d87710359 0x3be0778138835b) (w 0x12a0efc3d705a1 0x2c344aa89ff2062 0x2bf4551804b9d56 0x2b14547809515e2)) (q (w 0x7401981cf0222 0x114003800a83cb 0x40c56f81271026 0xe8416580370c4e) (w 0xda4475809a806f 0x254c27f850306c2 0x42444f80a1125a 0x6a022c0e5037a)))) (q (q (q (w 0x195c1328ab5006e 0xcfc189401b84ae 0x254c48d80cb2006 0x1e340b58039140a) (w 0x25432b801b06c6 0x73c5788afd04ae 0x6e0f28ac515a6 0xcc00d801d151d)) (q (w 0x109409081be8037 0xe6416580e7028a 0xe600e8de6806f 0x6e0198ac50036) (w 0x12e55180950095 0x26e1b1878d055d 0x73c04d804b01f9 0x6c0f08af115a6))) (q (q (w 0x442050cafd158a 0xfa050c0a1003a 0xe8402280cb82fe 0x25412b80f1156a) (w 0x26c32b8a8f03a2 0x2bf4569801d03c2 0x2b1400d81cf15e2 0xcc56280390142)) (q (w 0x379c0258a8e8037 0x32c020803e8073 0x6545cf403f82da 0x352c1b0801500c2) (w 0x255416782d32062 0x320445a88eb113a 0x25e4496892b161a 0x1fc81d80cf106e))))) (q (q (q (q (w 0x95c13b878b0f0a 0x560f8865d012a 0x27fc49789bb003d 0x1fc01f8015140a) (w 0xf943a38289024e 0x169430f880107c6 0xe840738257012a 0x456200acaf1039e)) (q (w 0x27fc0dc90311d66 0x196c326893f12aa 0x128c1328925161a 0x5455a8389101e) (w 0x2bc4547809504ae 0xe40e88de7039e 0x2b1400d81cf15e2 0x3140438234802b))) (q (q (w 0x38a00fc3630f1a 0xa400f8ab5101e 0x6c08f81cf15e2 0x7e5158015158a) (w 0x10941d6833b0311 0xc4c20082e9006e 0x28144ff891b1376 0x21c1f1865d02d6)) (q (w 0xd8c1cc82cb01ce 0x187405540378f1a 0x3e4407820501a6 0xa405b8037156a) (w 0x317c06881cf15e2 0x90c1cc8ac5146a 0x7c00d81011e62 0xcc57e8a2b002a)))) (q (q (q (w 0x258c00c8504802b 0x196c48b83370632 0x16c0e18b8d12a6 0xd8c129878d088a) (w 0x3c578800d043e 0x2b140e783ff03ee 0x360198afd002a 0x211c424810721e1)) (q (w 0x2a8a00cc19b002b 0x1e4515401b807a 0x211c08a8848803f 0x7c0064037a276) (w 0x3c04b8ad2803f 0x3600f800d158a 0x66c42386d11091 0x36010800c801f))) (q (q (w 0x63a00fccfb0159 0x2a3c24080ed021a 0xf68a288488073 0x394201fc1690019) (w 0x429c50d40098012 0x48c08680390dce 0x1e0c03381610272 0x2bc44bb801f035a)) (q (w 0xcc1598a8f007e 0xe667d800d01c2 0x2ad432481f900b1 0x1e0c3c785dd108a) (w 0x23ac58d8f191d06 0x35c492892d1256 0x1bbc515805703da 0xe454784490e92)))))) (q (q (q (q (q (w 0x73c57880e119f6 0xe6019803f001a 0x28ac57e83fd00fd 0xcc01c87490083) (w 0xe601f8af1151e 0x20b48a2805115a5 0x3e8401b403f9942 0x11ac67d81cf007e)) (q (w 0xde006803901c2 0x13d427d81830215 0xdc7d0801c807f 0xde00684eb0072) (w 0x3401b84eb0281 0x2b4c49e8ade806f 0x24b422e840d1686 0x46a01cca2b0a26))) (q (q (w 0x67401f40458332 0x33ec0e0800f0097 0x7040258a62801f 0x13ac01b800f09d6) (w 0x724006400f801a 0x70400a404b806e 0x5667d8037001a 0x28b402a8fc11c95)) (q (w 0x5456a808b0392 0x2bc454784eb001e 0x3e01b800d039e 0x56569801b151d) (w 0x6e00680e119e9 0x212402ac635022d 0x33ec00f81bb21e2 0x6aa02cc0e10a46)))) (q (q (q (w 0x57c0e9405580aa 0x3840ef8a51142a 0x65a02dc659151e 0x3a4136815901de) (w 0x148c67d80e100c3 0x16c0ef8a5680cf 0x212202cc05900ce 0x7c09581bb00aa)) (q (w 0x3429180e119f6 0x33202ac1cf006e 0x1c4c25d84ff0de2 0x3374031828b031a) (w 0x95c11d83ef0c5e 0x103454d405b8866 0x2cac49f8b1b00b6 0x2f40b889251256))) (q (q (w 0x3b455a81230866 0x6ac31a813b0902 0x7c3c1812b1092 0x148c67d80e1039e) (w 0x2bc412b9017006e 0x154030800d00aa 0x342918cfb01c2 0x2a3c02c8ad3006e)) (q (w 0xdc006800f039e 0x13ac3fe400f8036 0x3e0078afc8037 0x13c7ce89b71cb9) (w 0x7e30d86ef0b2e 0xa400781630019 0xd40da400f806e 0x12c00684cf009f))))) (q (q (q (q (w 0x153a025ca2b151e 0x13ac01f405581fe 0xfe0e0811304a2 0x66412884eb09e9) (w 0x340e0803f013e 0x59420d403f806e 0xb2c2a981e280b3 0x2e8c56f405b956a)) (q (w 0x13ac10780bb15a6 0xff412b844d1546 0x34007803f0066 0x1860258af1039e) (w 0xeec58689ff1af1 0x3c2268af104ae 0x184074805b039e 0x24b4475819302de))) (q (q (w 0xcc12b83fd0776 0x7b4578800d006e 0x3c22681cf0cba 0x2a3c025803f01ae) (w 0x6ca006c0370052 0x140c0588b130d36 0x31ec2058f1909fe 0x2cac49f8b1b031a)) (q (w 0x249449580630516 0xa5440a8499024a 0x8ec0068ab5021a 0xfbc1e58af104ba) (w 0x54a007ca8f070e 0x1ca01bccef017e 0x1ddc01b8a2b1f82 0x20842ee81af03ba)))) (q (q (q (w 0x38c400a82ab001e 0xcc1598a8f15e2 0x445628afd12ee 0x3e56983cb001a) (w 0x6c41558e31054d 0x4457e8af10b4a 0xde1c383ef001a 0xdc00780150055)) (q (w 0xcc5788a8f0796 0x1344162400f95fa 0x1b9c492878703f2 0x2ad40868b5b0712) (w 0x2bc43778a8f001a 0x13ec0298dac806f 0x34578817d09ee 0x140c85b8036807f))) (q (q (w 0x26fc67b8aaf09fe 0x1d1c01f8a2b07fa 0x38c43ff87fd0bf2 0xcc5788a8f04ba) (w 0x445628afd12ee 0x3e0078aa3001a 0x3c7188fa115a5 0x5a007c00d0022)) (q (w 0x14bc32b8a2b053a 0x20240088ac515e2 0x72a01bc44b001a 0x5ec29a8ab50466) (w 0xc5401f8803068e 0x4dc324892f1456 0x3e4400a829d1382 0x112c4048af104ba))))))) (q (q (q (q (q (q (w 0xdc18681850b4a 0x2b145478033001e 0x28aa00ac00d0022 0xc3400a8137002e) (w 0x340088ac5006e 0x56547800f0066 0x2bc441681fd0081 0x3c00a8ad3006a)) (q (w 0x340088ac50066 0xe4015400f951e 0xff44958b1b0802 0x6d41558a2b00ae) (w 0x442d280331c62 0x3c5788a8f001a 0x2c6c0ec401595fa 0xd451580571256))) (q (q (w 0xcc7188ad30556 0x340088ac5002a 0x560078af1151e 0x24bc01a80571455) (w 0x3e440cf89c115a6 0x340088ac508f6 0xcc578878d04ba 0x13c562402b8042)) (q (w 0x2f3c22e8ad2806f 0x2c3415b89ff061a 0xdc515805707fa 0x1e3440480330056) (w 0x2a3c12e800f002a 0x345788011158a 0x2b4c4168050801f 0x2b140078035003a)))) (q (q (q (w 0x25e200ac00d0022 0x230441980a90cb6 0x1ec41b2811913fe 0x26dc4e089bb0f6a) (w 0x1e347c88b311a02 0x2bc4129800d1012 0x1f8c5e4402b87ee 0x38c4569803d00fa)) (q (w 0x2b140bb8afd00a2 0xac0998ade8073 0xf0c551827d0fc6 0x7403e8c5f0302) (w 0x2bc40bb8039105a 0x2b1401980151456 0xae007800d0022 0x335c4878f7101b5))) (q (q (w 0x24cc49c891711f6 0xfdc1c7849903b6 0xe621b80330796 0x3f2406a849501e9) (w 0x2b7c2ff80391546 0x2b4c5d18783000a 0x144718846b005e 0x2b14007802115fa)) (q (w 0xcc129800d0022 0x28ac01581ed15e2 0xa740d04015802a 0x2024227865d003a) (w 0xcc0158015105a 0x3e007800d15e2 0x52400680110549 0x51a007c00f002b))))) (q (q (q (q (w 0x118c0e282e506ae 0x9e0138ae08043 0x26ac505806f13dd 0x20244938d6911a6) (w 0x2a015c6010cae 0x5540d1806d02b6 0x1f8441581c6805f 0x3834003802e8073)) (q (w 0xf670c81e6805f 0x3c8201cc8290071 0x2024578878b09fe 0x24a201fc015001a) (w 0x3dc075808d0262 0x59c1208bf3004a 0x195c4168265156a 0xa45478257002a))) (q (q (w 0x5f45788033001e 0x342d28011158a 0x3241af8ade804b 0x24c502892f1b1e) (w 0x90455a84351ac2 0x2a3c12b80150cae 0x2bc4019800f0052 0x2a8c0068011158a)) (q (w 0xcc0be802507de 0x2a3c0068011158a 0x174515800f0052 0xa4547800d0022) (w 0xa3c3174025801e 0x129c13040419db6 0x7840208aa30742 0x2b7c4b08cd90daa)))) (q (q (q (w 0xac42b869d0d36 0x154c49989ab1416 0x2ad46b4803f0f0a 0x37c1fe89270a72) (w 0x95c0128f270c02 0x2b140148a8f0476 0x2bc440486570066 0x340088015001e)) (q (w 0x43c40b9854e804b 0x660358019103e 0x6401b80991455 0xa45478afd1c62) (w 0x4400a800f158a 0x2b4c008c025001a 0xae5158035004b 0x600080b302f1))) (q (q (w 0xbe007861b005d 0x20c84091130941 0x284449788a31276 0x17fc063811d1eb2) (w 0x54006880915e2 0x165c060403787fa 0x17c3d7803715be 0xacc09e800f0722)) (q (w 0xbc0a68054807f 0x1640a8402f801e 0x9445f9808104e6 0x1060e081990306) (w 0x153a01fc03f005d 0x20ac414822300e2 0x24a405281a90c92 0x414079808d0016)))))) (q (q (q (q (q (w 0x2ad40028041007e 0x95c55181310006 0x7042678af107fa 0x340158025001e) (w 0xfe00780fd002a 0x12043d7910f0259 0x5400680c7006e 0x3c0e6882907fa)) (q (w 0xdc00f8ade806f 0xa441c38749005e 0x133c0e080050082 0x95c01583fd0006) (w 0x3c00a800d15e2 0x186c3248038803f 0x2340058929000e 0x2ad400f810501e6))) (q (q (w 0x3400783870006 0x95c01583fd002a 0xfc07e8aa315e2 0xcc57e8025001e) (w 0xff41888b46803f 0x684012402f84ae 0xb5c2ff8090806f 0x42ca803b0d3a)) (q (w 0xe2410082c5173e 0x54007800d093a 0x224412b83fd0022 0x2df449f85471222) (w 0x227449689af124a 0x2bc44b9802f1256 0xbe02084f28003 0x455a8223094e)))) (q (q (q (w 0x7043c187851062 0x1fb437788090056 0xcc01b8749001a 0x196c326864915e2) (w 0x7c0148a8f002a 0x140174001801e 0x10d455a8223094e 0x704267800104ee)) (q (w 0xff432480370e92 0xa454782570056 0x2bc4019800f003e 0x10413083928003) (w 0x1425383a10382 0xacc09e800f0382 0x99455a84cf004a 0x454783fd04ae))) (q (q (w 0xcc01b80250052 0x7c015800f15e2 0x220400c400195fa 0x341718001001e) (w 0x347e882e28003 0x341fe82b6800b 0x2bc412b8001002a 0x3c0148a8f15fa)) (q (w 0xb8c01a8a2b0066 0x445698005001a 0x2002c7090003 0x1d64000400d8322) (w 0x463ae8000801f 0x200ac50d0001 0x1bf400040198a16 0x963928000803f))))) (q (q (q (q (w 0x2014c1350001 0x1c84000402b8a22 0xd67328000805f 0x201bcf9f0001) (w 0x8c000403996c2 0xee21580008047 0x201fc4cd0001 0xe0c00040418822)) (q (w 0x13e17680008097 0x2028cbd10001 0x99c00040538922 0x15e042800080ab) (w 0x202cc14b0001 0x124000405b81ba 0x17604e80008093 0x2016c02d0001))) (q (q (w 0x1405340318062 0x16002801280bf 0x2a3a000c0430001 0x27e2009cac5005a) (w 0x2abc0258203030e 0x2a947968ae0805b 0xfac24b80408087 0x82030c04b155e)) (q (w 0x86030804b155e 0xea00cc0190049 0x13c1e840258052 0x129c0bd81568077) (w 0x16c017404f8742 0x1dc2a7402b8056 0x1c00583a90286 0x102003c04b2112)))) (q (q (q (w 0xb400187830486 0x2b540578007156a 0xac01281a11532 0x2a001c04b155e) (w 0x14c4400400b80ae 0x12c018819d00b2 0x4a4021402d955e 0x8451580df2152)) (q (w 0xc0038ab5005a 0x12c012802b0382 0xe0098a8f155e 0xfc02e85251001) (w 0x89c14b805e800f 0x2f4c24f8655076e 0x57c05186c7000a 0x2a9457081b713e2))) (q (q (w 0x8ec02580df080e 0x20042fc82b3151e 0xd45158aaf0026 0x3ea002c1d70112) (w 0x28ac854840722f2 0xc0eb80050042 0x2abc00d8a8f0342 0x4c00b853b0026)) (q (w 0x1a001c1a1003a 0x8bc2a74005955e 0x1e0e084a7009e 0x10d43a180931445) (w 0x75c0038ab515fa 0xc342758a8f004a 0xd400b8aaf0ffa 0x4c00180050486)))))))) (q (q (q (q (q (w 0x40142978a22800f 0x75c57e844b0126 0x2a3c00b8035000e 0xc34275800d0342) (w 0x4c0018aaf0ffa 0x1e0d0801c8007 0x2bc15b40038006 0xc0d08ad51442)) (q (w 0x86226812e801b 0x28b457081ed0169 0x90c00686590042 0x5c01a8005202e) (w 0xafc54780030342 0x20042fc87fd09d6 0x4a001c007155e 0xe0d08003003a))) (q (q (w 0x37fc3fe400582ba 0x2abc001800505c6 0x1600f854e8007 0x16400880290031) (w 0x36b4022825a800f 0x164170837d053e 0x360e08011033a 0x41407980050015)) (q (w 0x7bc024817501fe 0xc00a800f0702 0x8c003804c800b 0x3c00a861b000a) (w 0x2b4c05c8a2a800b 0xe2003c005006a 0xfa2005c2190436 0x13cc0ea81a720ae)))) (q (q (q (w 0x407400040118006 0x694004810f055a 0x75403a800b0022 0xc01a81c109e6) (w 0xec26483e68003 0x18ec82b818b0186 0x2e00181a502aa 0x1f9c1d2802b021d)) (q (w 0x2472982ad07ce 0x12bc25880690016 0xd400084a71b5a 0x3c01982b3000e) (w 0x600180050382 0x26569807b15bd 0xc1c98ab5086a 0x1c3fe800d1b5a))) (q (q (w 0x133c0008183006a 0x140e08a8f001e 0x5d401e400195fa 0x15402385490a96) (w 0x186c0118037009a 0x1ff2002c00f002a 0xd41c080050012 0x2a3c00784cf0896)) (q (w 0x6c57e80030002 0x1400e4001801e 0xc0078001029e 0x6028800f05de) (w 0x2962002cc030045 0x1e5658a23027e 0x6c40980651441 0x26029800f0112))))) (q (q (q (w 0x1c00490050035 0x14c226800f006a 0xff410740078002 0x2882004cacb1446) (w 0x6c22680650126 0x14c00380350012 0x1e000800f089a 0x2a3c0a780050039)) (q (w 0xe001800f000e 0x3c01a80270035 0x2b5406c865903da 0x40018a2d00a6) (w 0x3c5ff84f100a2 0x23c5154001958a 0x2880530002 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h56 h58 h64 h92 h100 h120 h122 h123 h124
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2478316 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z788,Z3877,Z788,Z788⟩,(R Z1418 u60 60),Z2236⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u124 Z3303 124),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z910,Z4018,Z910,Z910⟩,Z1553,Z2371⟩,⟨⟨Z482,Z3505,Z482,Z482⟩,⟨Z1060,Z4167,Z1060,Z1060⟩,Z1730,(R u121 Z2525 121)⟩,⟨⟨Z632,Z3696,Z632,Z632⟩,(R Z1232 u120 120),(R (R (R Z2036 u36 36) u39 39) u56 56),Z2748⟩⟩,⟨⟨⟨Z61,(R u121 Z3138 121),Z61,Z61⟩,⟨Z809,Z3951,Z809,Z809⟩,Z1497,(R u124 (R u100 Z2266 100) 124)⟩,⟨⟨(R u71 Z367 71),Z3338,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z952,Z4045,Z952,Z952⟩,Z1572,Z2392⟩,⟨⟨(R Z515 u3 3),Z3550,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1109,(R u100 Z1799 100),(R Z2591 u122 122)⟩,⟨⟨Z684,Z3752,Z684,Z684⟩,(R u121 Z1274 121),(R u121 Z2109 121),Z2798⟩⟩,⟨⟨⟨Z178,Z3199,Z178,Z178⟩,⟨Z859,Z3973,Z859,Z859⟩,Z1513,(R u101 Z2317 101)⟩,⟨⟨(R u65 Z428 65),Z3390,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z979,Z4073,Z979,Z979⟩,Z1595,(R Z2433 u103 103)⟩,⟨⟨Z548,Z3591,Z548,Z548⟩,(R u7 Z1145 7),(R u100 Z1870 100),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z719 7),Z3783,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1336 u92 92) u122 122),Z2148,(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3237,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z884,(R (R Z3995 u56 56) u120 120),Z884,Z884⟩,Z1534,Z2347⟩,⟨⟨Z457,Z3446,Z457,Z457⟩,⟨(R Z1018 u92 92),Z4145,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R Z1628 u64 64),Z2481⟩,⟨⟨Z585,Z3633,Z585,Z585⟩,Z1187,(R u37 Z1913 37),Z2700⟩,⟨⟨Z758,Z3823,Z758,Z758⟩,Z1367,Z2193,(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3106 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z796,Z3881,Z796,Z796⟩,Z1469,Z2253⟩,⟨⟨(R u7 Z338 7),Z3318,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z917,Z4027,Z917,Z917⟩,Z1557,Z2375⟩,⟨⟨Z486,Z3512,Z486,Z486⟩,Z1079,(R u100 Z1749 100),Z2541⟩,⟨⟨(R Z647 u69 69),Z3710,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u57 Z1242 57),(R u100 Z2055 100),Z2762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z3149 121),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z823 1),Z3955,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1501,(R u37 Z2278 37)⟩,⟨⟨Z386,Z3352,Z386,Z386⟩,⟨Z961,Z4050,Z961,Z961⟩,Z1581,(R Z2406 u39 39)⟩,⟨⟨Z523,Z3566,Z523,Z523⟩,Z1121,(R u100 Z1848 100),Z2616⟩,⟨⟨Z697,Z3758,Z697,Z697⟩,(R u121 Z1280 121),Z2119,(R Z2802 u120 120)⟩⟩,⟨⟨⟨Z184,(R Z3207 u122 122),Z184,Z184⟩,⟨Z868,Z3978,Z868,Z868⟩,Z1517,Z2329⟩,⟨⟨Z440,Z3424,Z440,Z440⟩,⟨Z986,Z4078,Z986,Z986⟩,Z1603,Z2442⟩,⟨⟨Z554,Z3606,Z554,Z554⟩,(R u71 Z1161 71),(R u101 Z1891 101),Z2651⟩,⟨⟨(R u7 Z725 7),Z3791,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1340 u92 92) u122 122),Z2158,(R u57 Z2919 57)⟩⟩,⟨⟨⟨Z287,(R Z3258 u123 123),Z287,Z287⟩,⟨Z895,Z4000,Z895,Z895⟩,Z1538,Z2353⟩,⟨⟨Z461,Z3454,Z461,Z461⟩,⟨Z1023,(R (R Z4149 u56 56) u120 120),Z1023,Z1023⟩,(R Z1632 u64 64),Z2486⟩,⟨⟨(R Z596 u92 92),Z3645,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1199,(R u101 Z1933 101),(R u37 Z2712 37)⟩,⟨⟨Z768,Z3833,Z768,Z768⟩,(R (R Z1392 u92 92) u123 123),Z2201,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u57 Z3116 57),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z800,Z3886,Z800,Z800⟩,Z1473,(R u100 Z2258 100)⟩,⟨⟨(R u7 Z342 7),Z3324,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z926,Z4032,Z926,Z926⟩,Z1562,Z2379⟩,⟨⟨Z491,Z3524,Z491,Z491⟩,Z1097,(R u100 Z1754 100),(R Z2562 u58 58)⟩,⟨⟨Z667,Z3718,Z667,Z667⟩,(R u57 Z1250 57),(R u57 Z2070 57),Z2773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3178,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z840 65),Z3960,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1505,(R u37 Z2296 37)⟩,⟨⟨(R u1 Z398 1),Z3373,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z969 u67 67),Z4059,(R Z969 u67 67),(R Z969 u67 67)⟩,Z1585,Z2411⟩,⟨⟨Z531,Z3572,Z531,Z531⟩,Z1126,(R u100 Z1859 100),Z2624⟩,⟨⟨Z702,Z3763,Z702,Z702⟩,Z1309,Z2130,Z2817⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3225,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z876,Z3982,Z876,Z876⟩,Z1525,Z2336⟩,⟨⟨Z447,Z3432,Z447,Z447⟩,⟨Z993,Z4135,Z993,Z993⟩,Z1607,(R Z2459 u64 64)⟩,⟨⟨Z568,Z3614,Z568,Z568⟩,(R u71 Z1169 71),Z1905,(R u100 Z2676 100)⟩,⟨⟨(R u71 Z739 71),Z3800,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1355,(R Z2167 u122 122),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z293,(R Z3263 u123 123),Z293,Z293⟩,⟨Z902,Z4009,Z902,Z902⟩,Z1542,Z2361⟩,⟨⟨Z472,Z3469,Z472,Z472⟩,⟨Z1032,(R (R Z4154 u56 56) u120 120),Z1032,Z1032⟩,Z1648,(R u57 Z2493 57)⟩,⟨⟨Z602,Z3663,Z602,Z602⟩,Z1209,(R u101 Z1939 101),(R u101 Z2729 101)⟩,⟨⟨Z774,Z3854,Z774,Z774⟩,Z1397,(R Z2219 u123 123),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u57 Z3124 57),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z804,Z3942,Z804,Z804⟩,Z1488,Z2262⟩,⟨⟨(R u71 Z362 71),Z3333,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z944,Z4041,Z944,Z944⟩,Z1566,Z2383⟩,⟨⟨Z499,Z3531,Z499,Z499⟩,Z1102,(R Z1763 u97 97),(R Z2567 u58 58)⟩,⟨⟨Z679,Z3726,Z679,Z679⟩,(R u121 Z1265 121),(R u121 Z2096 121),Z2786⟩⟩,⟨⟨⟨Z155,(R Z3183 u58 58),Z155,Z155⟩,⟨(R u65 Z849 65),Z3964,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1509,(R u101 Z2310 101)⟩,⟨⟨(R u65 Z418 65),Z3384,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z973,Z4064,Z973,Z973⟩,Z1590,Z2424⟩,⟨⟨(R Z541 u67 67),Z3578,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u7 Z1135 7),(R u100 Z1866 100),Z2633⟩,⟨⟨(R u7 Z707 7),Z3776,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1313 u58 58),(R Z2140 u58 58),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨⟨Z264,(R Z3233 u64 64),Z264,Z264⟩,⟨Z880,Z3991,Z880,Z880⟩,Z1530,Z2342⟩,⟨⟨Z453,Z3437,Z453,Z453⟩,⟨Z999,Z4140,Z999,Z999⟩,Z1614,Z2464⟩,⟨⟨Z572,Z3618,Z572,Z572⟩,(R u71 Z1175 71),(R u37 Z1909 37),(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨(R u71 Z746 71),Z3816,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1363,Z2175,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u124 Z3296 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z906,(R (R Z4013 u56 56) u120 120),Z906,Z906⟩,Z1546,Z2367⟩,⟨⟨Z478,Z3485,Z478,Z478⟩,⟨(R Z1049 u5 5),Z4160,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R Z1657 u92 92),(R Z2511 u33 33)⟩,⟨⟨(R Z621 u5 5),Z3670,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1220,Z2011,(R u101 Z2738 101)⟩,⟨⟨Z778,Z3873,Z778,Z778⟩,Z1405,Z2223,(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u124 (R (R Z3103 u92 92) u123 123) 124),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z790,Z3878,Z790,Z790⟩,Z1447,(R (R Z2244 u36 36) u60 60)⟩,⟨⟨Z334,(R u124 Z3309 124),Z334,Z334⟩,⟨Z913,Z4019,Z913,Z913⟩,Z1554,Z2372⟩,⟨⟨Z483,Z3508,Z483,Z483⟩,Z1067,Z1732,(R u121 Z2529 121)⟩,⟨⟨Z635,Z3703,Z635,Z635⟩,(R Z1233 u120 120),(R u100 Z2048 100),Z2753⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z3142 121),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z810,Z3952,Z810,Z810⟩,Z1498,(R u100 Z2267 100)⟩,⟨⟨(R u71 Z368 71),Z3339,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z954,(R (R Z4046 u56 56) u120 120),Z954,Z954⟩,Z1574,Z2394⟩,⟨⟨(R Z519 u3 3),Z3551,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1112,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2592 u122 122)⟩,⟨⟨Z685,Z3754,Z685,Z685⟩,(R u121 Z1276 121),(R Z2112 u97 97),Z2799⟩⟩,⟨⟨⟨Z179,Z3200,Z179,Z179⟩,⟨Z864,Z3974,Z864,Z864⟩,Z1514,(R u101 Z2320 101)⟩,⟨⟨(R u65 Z430 65),Z3395,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z980,Z4074,Z980,Z980⟩,Z1597,(R Z2434 u103 103)⟩,⟨⟨Z549,Z3593,Z549,Z549⟩,(R u7 Z1146 7),(R u37 Z1875 37),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z720 7),Z3784,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1337 u92 92) u122 122),Z2150,(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3245,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z891,Z3997,Z891,Z891⟩,Z1535,Z2348⟩,⟨⟨Z458,Z3449,Z458,Z458⟩,⟨(R Z1020 u92 92),Z4146,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R Z1629 u64 64),Z2482⟩,⟨⟨(R Z593 u92 92),Z3635,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1193,(R u37 Z1915 37),(R u37 Z2703 37)⟩,⟨⟨Z761,Z3824,Z761,Z761⟩,(R (R Z1389 u92 92) u123 123),Z2194,(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 Z3110 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z797,Z3882,Z797,Z797⟩,Z1470,(R u100 Z2254 100)⟩,⟨⟨(R u7 Z339 7),Z3319,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z919,Z4028,Z919,Z919⟩,Z1558,Z2376⟩,⟨⟨Z487,Z3515,Z487,Z487⟩,Z1088,(R u100 Z1750 100),Z2547⟩,⟨⟨(R Z651 u69 69),Z3713,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u57 Z1244 57),(R (R Z2061 u103 103) u120 120),Z2770⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z3150 121),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z827 1),(R (R Z3956 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,Z1502,(R u37 Z2285 37)⟩,⟨⟨Z387,Z3353,Z387,Z387⟩,⟨(R Z964 u67 67),Z4056,(R Z964 u67 67),(R Z964 u67 67)⟩,Z1582,(R Z2407 u39 39)⟩,⟨⟨Z525,Z3568,Z525,Z525⟩,Z1123,(R u100 Z1850 100),Z2618⟩,⟨⟨Z699,Z3759,Z699,Z699⟩,Z1288,Z2122,(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z3209 u122 122),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z869,Z3979,Z869,Z869⟩,Z1518,Z2330⟩,⟨⟨Z443,Z3425,Z443,Z443⟩,⟨Z989,Z4132,Z989,Z989⟩,Z1604,(R Z2456 u64 64)⟩,⟨⟨Z555,Z3610,Z555,Z555⟩,(R u71 Z1163 71),(R u101 Z1892 101),(R (R (R Z2668 u36 36) u56 56) u60 60)⟩,⟨⟨Z728,Z3792,Z728,Z728⟩,Z1341,Z2161,(R u57 Z2920 57)⟩⟩,⟨⟨⟨Z288,(R Z3259 u123 123),Z288,Z288⟩,⟨Z897,Z4001,Z897,Z897⟩,Z1539,Z2356⟩,⟨⟨Z467,Z3456,Z467,Z467⟩,⟨Z1025,Z4151,Z1025,Z1025⟩,Z1636,Z2487⟩,⟨⟨(R Z597 u92 92),Z3649,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1205 u56 56),(R u101 Z1934 101),(R u37 Z2716 37)⟩,⟨⟨Z770,Z3835,Z770,Z770⟩,(R Z1393 u123 123),Z2203,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u57 Z3117 57),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z801,Z3939,Z801,Z801⟩,Z1481,(R u124 Z2259 124)⟩,⟨⟨(R u7 Z343 7),Z3325,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z932,Z4033,Z932,Z932⟩,Z1563,Z2380⟩,⟨⟨Z493,Z3525,Z493,Z493⟩,Z1098,Z1755,(R Z2563 u58 58)⟩,⟨⟨Z675,Z3719,Z675,Z675⟩,(R u57 Z1251 57),(R u57 Z2074 57),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3179 u58 58) u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z843 65),Z3961,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1506,Z2299⟩,⟨⟨(R u1 Z405 1),Z3375,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z970,Z4060,Z970,Z970⟩,Z1586,Z2414⟩,⟨⟨Z535,Z3574,Z535,Z535⟩,Z1127,(R u100 Z1860 100),Z2626⟩,⟨⟨Z703,Z3764,Z703,Z703⟩,(R Z1310 u58 58),Z2132,Z2821⟩⟩,⟨⟨⟨Z247,Z3226,Z247,Z247⟩,⟨Z877,Z3983,Z877,Z877⟩,Z1527,Z2339⟩,⟨⟨Z450,Z3433,Z450,Z450⟩,⟨Z994,(R (R Z4136 u56 56) u120 120),Z994,Z994⟩,Z1609,(R Z2460 u64 64)⟩,⟨⟨Z569,Z3615,Z569,Z569⟩,(R u71 Z1171 71),(R u37 Z1906 37),(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u71 Z740 71),Z3801,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1358,(R Z2168 u122 122),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R u124 Z3291 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z903,Z4010,Z903,Z903⟩,Z1543,Z2362⟩,⟨⟨Z473,Z3477,Z473,Z473⟩,⟨Z1041,Z4156,Z1041,Z1041⟩,(R Z1653 u92 92),(R u57 Z2497 57)⟩,⟨⟨Z605,Z3665,Z605,Z605⟩,Z1210,(R u101 Z1940 101),(R u101 Z2732 101)⟩,⟨⟨Z775,Z3861,Z775,Z775⟩,Z1399,(R Z2220 u123 123),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u121 Z3132 121),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z805,Z3943,Z805,Z805⟩,Z1494,(R u124 (R u100 Z2263 100) 124)⟩,⟨⟨(R u71 Z363 71),Z3334,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z945,Z4042,Z945,Z945⟩,Z1568,Z2385⟩,⟨⟨Z500,Z3534,Z500,Z500⟩,Z1103,Z1765,Z2580⟩,⟨⟨Z680,Z3733,Z680,Z680⟩,(R u121 Z1268 121),(R u121 Z2100 121),Z2788⟩⟩,⟨⟨⟨Z158,(R (R Z3184 u58 58) u64 64),Z158,Z158⟩,⟨(R u65 Z851 65),Z3965,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1510,(R u101 Z2311 101)⟩,⟨⟨(R u65 Z422 65),Z3385,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z974,Z4070,Z974,Z974⟩,Z1591,Z2427⟩,⟨⟨(R Z545 u67 67),Z3579,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u7 Z1137 7),(R u100 Z1867 100),Z2636⟩,⟨⟨(R u7 Z713 7),Z3778,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1314 u58 58),(R Z2141 u58 58),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨⟨Z266,(R Z3234 u64 64),Z266,Z266⟩,⟨Z881,Z3992,Z881,Z881⟩,Z1531,Z2343⟩,⟨⟨Z454,Z3439,Z454,Z454⟩,⟨Z1000,Z4141,Z1000,Z1000⟩,Z1617,Z2465⟩,⟨⟨Z573,Z3619,Z573,Z573⟩,Z1177,(R u37 Z1910 37),(R u124 Z2688 124)⟩,⟨⟨(R u71 Z748 71),Z3820,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1364,Z2177,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u124 Z3297 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z907,Z4015,Z907,Z907⟩,Z1547,Z2368⟩,⟨⟨Z479,Z3486,Z479,Z479⟩,⟨Z1051,Z4161,Z1051,Z1051⟩,(R Z1658 u92 92),(R u121 Z2516 121)⟩,⟨⟨(R Z625 u5 5),Z3677,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1222,Z2026,(R u101 Z2740 101)⟩,⟨⟨Z780,Z3874,Z780,Z780⟩,Z1406,Z2224,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z791,Z3879,Z791,Z791⟩,Z1461,(R u100 Z2251 100)⟩,⟨⟨(R u7 Z335 7),(R Z3314 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z914,Z4025,Z914,Z914⟩,Z1555,Z2373⟩,⟨⟨Z484,Z3509,Z484,Z484⟩,(R Z1072 u69 69),(R (R Z1734 u33 33) u36 36),(R u121 Z2532 121)⟩,⟨⟨Z641,Z3707,Z641,Z641⟩,Z1235,(R u100 Z2050 100),Z2758⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z3143 121),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z811,Z3953,Z811,Z811⟩,Z1499,(R u124 Z2268 124)⟩,⟨⟨(R u71 Z369 71),Z3341,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z956,Z4048,Z956,Z956⟩,Z1579,Z2401⟩,⟨⟨Z520,Z3563,Z520,Z520⟩,Z1114,(R u100 Z1846 100),(R Z2593 u122 122)⟩,⟨⟨Z690,Z3756,Z690,Z690⟩,(R u121 Z1277 121),Z2117,(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z3205 u122 122),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z865,Z3975,Z865,Z865⟩,Z1515,(R u101 Z2322 101)⟩,⟨⟨(R u65 Z431 65),Z3401,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z981,(R (R Z4075 u56 56) u120 120),Z981,Z981⟩,Z1598,Z2435⟩,⟨⟨Z551,Z3602,Z551,Z551⟩,(R u7 Z1148 7),(R u37 Z1885 37),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z722 7),Z3787,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1338 u92 92) u122 122),Z2152,(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨⟨Z284,Z3246,Z284,Z284⟩,⟨Z892,Z3998,Z892,Z892⟩,Z1536,Z2349⟩,⟨⟨Z459,Z3451,Z459,Z459⟩,⟨(R Z1021 u92 92),Z4147,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R Z1630 u64 64),Z2483⟩,⟨⟨Z594,Z3641,Z594,Z594⟩,Z1194,Z1931,(R u37 Z2706 37)⟩,⟨⟨Z764,Z3825,Z764,Z764⟩,(R (R Z1390 u92 92) u123 123),Z2197,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3111 57),Z35,Z35⟩,⟨Z798,Z3883,Z798,Z798⟩,Z1471,(R u124 Z2255 124)⟩,⟨⟨(R u7 Z340 7),Z3321,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z921,Z4029,Z921,Z921⟩,Z1559,Z2377⟩,⟨⟨Z488,Z3519,Z488,Z488⟩,Z1091,(R u100 Z1752 100),Z2553⟩,⟨⟨Z652,Z3715,Z652,Z652⟩,(R u57 Z1245 57),Z2064,Z2771⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3158,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z830 1),Z3958,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1503,(R u37 Z2291 37)⟩,⟨⟨(R u1 Z389 1),Z3359,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z966 u67 67),Z4057,(R Z966 u67 67),(R Z966 u67 67)⟩,Z1583,(R Z2408 u39 39)⟩,⟨⟨Z526,Z3569,Z526,Z526⟩,Z1124,(R u100 Z1853 100),Z2620⟩,⟨⟨Z700,Z3760,Z700,Z700⟩,Z1293,Z2124,(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z3210 u122 122),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z873,Z3980,Z873,Z873⟩,Z1519,Z2332⟩,⟨⟨Z444,Z3427,Z444,Z444⟩,⟨Z991,Z4133,Z991,Z991⟩,Z1605,Z2457⟩,⟨⟨Z558,Z3612,Z558,Z558⟩,(R u71 Z1165 71),(R u101 Z1901 101),(R (R (R Z2673 u36 36) u56 56) u60 60)⟩,⟨⟨(R u71 Z733 71),Z3793,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1347,(R Z2164 u122 122),(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z290,(R Z3260 u123 123),Z290,Z290⟩,⟨Z899,Z4002,Z899,Z899⟩,Z1540,Z2358⟩,⟨⟨Z469,Z3458,Z469,Z469⟩,⟨Z1027,Z4152,Z1027,Z1027⟩,Z1641,Z2488⟩,⟨⟨(R Z598 u92 92),Z3651,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1207 u56 56),(R u101 Z1936 101),(R u37 Z2719 37)⟩,⟨⟨Z771,Z3837,Z771,Z771⟩,Z1395,Z2205,(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u57 Z3118 57),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z802,Z3940,Z802,Z802⟩,Z1484,(R u100 Z2260 100)⟩,⟨⟨(R u7 Z344 7),Z3327,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z935,Z4034,Z935,Z935⟩,Z1564,Z2381⟩,⟨⟨Z496,Z3527,Z496,Z496⟩,Z1100,Z1756,(R Z2565 u58 58)⟩,⟨⟨Z676,Z3722,Z676,Z676⟩,(R u57 Z1253 57),(R Z2086 u33 33),(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z87,(R (R Z3180 u58 58) u64 64),Z87,Z87⟩,⟨(R u65 Z845 65),Z3962,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1507,(R u101 Z2304 101)⟩,⟨⟨Z410,Z3380,Z410,Z410⟩,⟨Z971,(R (R Z4061 u56 56) u120 120),Z971,Z971⟩,Z1588,Z2418⟩,⟨⟨Z538,Z3575,Z538,Z538⟩,Z1128,(R u100 Z1863 100),Z2627⟩,⟨⟨Z704,Z3769,Z704,Z704⟩,(R Z1311 u58 58),Z2135,Z2824⟩⟩,⟨⟨⟨Z259,Z3230,Z259,Z259⟩,⟨Z878,Z3984,Z878,Z878⟩,Z1528,Z2340⟩,⟨⟨Z451,Z3434,Z451,Z451⟩,⟨Z995,Z4138,Z995,Z995⟩,Z1611,(R Z2461 u64 64)⟩,⟨⟨Z570,Z3616,Z570,Z570⟩,(R u71 Z1172 71),(R u37 Z1907 37),(R u124 Z2682 124)⟩,⟨⟨(R u71 Z742 71),Z3806,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1360,(R Z2169 u122 122),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3293,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z904,Z4011,Z904,Z904⟩,Z1544,Z2365⟩,⟨⟨Z476,Z3479,Z476,Z476⟩,⟨(R Z1046 u5 5),Z4157,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R Z1654 u92 92),(R u57 Z2503 57)⟩,⟨⟨Z609,Z3666,Z609,Z609⟩,Z1213,(R u101 Z1941 101),(R u101 Z2734 101)⟩,⟨⟨Z776,Z3866,Z776,Z776⟩,Z1400,(R Z2221 u123 123),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u121 Z3136 121),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z807,Z3944,Z807,Z807⟩,Z1495,(R u100 Z2264 100)⟩,⟨⟨(R u71 Z365 71),Z3335,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z947,Z4043,Z947,Z947⟩,Z1569,Z2388⟩,⟨⟨Z503,Z3545,Z503,Z503⟩,Z1105,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R Z2588 u122 122)⟩,⟨⟨Z682,Z3739,Z682,Z682⟩,(R u121 Z1270 121),(R u121 Z2102 121),Z2796⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3187,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u65 Z853 65),Z3971,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1511,(R u101 Z2313 101)⟩,⟨⟨(R u65 Z424 65),Z3386,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z975,Z4071,Z975,Z975⟩,Z1592,(R Z2430 u103 103)⟩,⟨⟨Z546,Z3583,Z546,Z546⟩,(R u7 Z1139 7),(R u100 Z1868 100),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z714 7),Z3780,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1319,(R Z2142 u58 58),Z2843⟩⟩,⟨⟨⟨Z267,(R Z3235 u64 64),Z267,Z267⟩,⟨Z882,Z3993,Z882,Z882⟩,Z1532,Z2345⟩,⟨⟨Z455,Z3443,Z455,Z455⟩,⟨Z1003,Z4142,Z1003,Z1003⟩,Z1623,Z2474⟩,⟨⟨Z574,Z3620,Z574,Z574⟩,Z1182,(R u37 Z1911 37),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z749 71),Z3821,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1365,Z2188,(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3300,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z908,Z4016,Z908,Z908⟩,Z1550,Z2369⟩,⟨⟨Z480,Z3498,Z480,Z480⟩,⟨Z1054,(R (R Z4163 u56 56) u120 120),Z1054,Z1054⟩,Z1712,(R u121 Z2519 121)⟩,⟨⟨Z628,Z3689,Z628,Z628⟩,Z1225,(R (R (R Z2032 u36 36) u39 39) u56 56),(R u101 Z2742 101)⟩,⟨⟨Z785,Z3875,Z785,Z785⟩,Z1408,Z2227,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3105,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z795,Z3880,Z795,Z795⟩,Z1468,(R u124 Z2252 124)⟩,⟨⟨(R u7 Z337 7),Z3317,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z915,Z4026,Z915,Z915⟩,Z1556,Z2374⟩,⟨⟨Z485,Z3510,Z485,Z485⟩,Z1076,(R (R Z1735 u33 33) u36 36),(R Z2537 u97 97)⟩,⟨⟨Z644,Z3708,Z644,Z644⟩,(R u57 Z1239 57),Z2052,Z2760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z3144 121),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z814 1),Z3954,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1500,(R u124 (R u100 Z2269 100) 124)⟩,⟨⟨(R u71 Z370 71),Z3351,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z958,Z4049,Z958,Z958⟩,Z1580,(R Z2404 u39 39)⟩,⟨⟨Z522,Z3564,Z522,Z522⟩,Z1118,(R u100 Z1847 100),Z2594⟩,⟨⟨Z691,Z3757,Z691,Z691⟩,(R u121 Z1279 121),Z2118,(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z3206 u122 122),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z866,(R (R Z3976 u56 56) u120 120),Z866,Z866⟩,Z1516,Z2325⟩,⟨⟨Z436,Z3413,Z436,Z436⟩,⟨Z982,Z4077,Z982,Z982⟩,Z1600,Z2439⟩,⟨⟨Z552,Z3604,Z552,Z552⟩,(R u7 Z1149 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2647⟩,⟨⟨(R u7 Z723 7),Z3789,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1339 u122 122),Z2156,(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨⟨Z285,Z3247,Z285,Z285⟩,⟨Z894,Z3999,Z894,Z894⟩,Z1537,Z2351⟩,⟨⟨Z460,Z3452,Z460,Z460⟩,⟨(R Z1022 u92 92),Z4148,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R Z1631 u64 64),Z2484⟩,⟨⟨(R Z595 u92 92),Z3644,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1196,(R u101 Z1932 101),(R u37 Z2710 37)⟩,⟨⟨Z765,Z3830,Z765,Z765⟩,(R (R Z1391 u92 92) u123 123),Z2200,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u57 Z3112 57),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z799,Z3885,Z799,Z799⟩,Z1472,(R u124 (R u100 Z2257 100) 124)⟩,⟨⟨(R u7 Z341 7),Z3322,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z922,(R (R Z4030 u56 56) u120 120),Z922,Z922⟩,Z1560,Z2378⟩,⟨⟨Z490,Z3522,Z490,Z490⟩,Z1092,(R u100 Z1753 100),Z2560⟩,⟨⟨Z656,Z3716,Z656,Z656⟩,(R u57 Z1248 57),(R u57 Z2067 57),Z2772⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3167,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z833,Z3959,Z833,Z833⟩,Z1504,(R u37 Z2294 37)⟩,⟨⟨(R u1 Z392 1),Z3372,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z968 u67 67),Z4058,(R Z968 u67 67),(R Z968 u67 67)⟩,Z1584,Z2409⟩,⟨⟨Z529,Z3570,Z529,Z529⟩,Z1125,(R u100 Z1854 100),Z2621⟩,⟨⟨Z701,Z3762,Z701,Z701⟩,Z1305,Z2126,Z2806⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3211,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z875,Z3981,Z875,Z875⟩,Z1520,Z2335⟩,⟨⟨Z446,Z3430,Z446,Z446⟩,⟨Z992,Z4134,Z992,Z992⟩,Z1606,(R Z2458 u64 64)⟩,⟨⟨Z567,Z3613,Z567,Z567⟩,(R u71 Z1167 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u124 Z2675 124)⟩,⟨⟨(R u71 Z736 71),Z3794,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1353,(R Z2166 u122 122),(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z291,(R Z3262 u123 123),Z291,Z291⟩,⟨Z901,Z4008,Z901,Z901⟩,Z1541,Z2359⟩,⟨⟨Z470,Z3467,Z470,Z470⟩,⟨Z1028,Z4153,Z1028,Z1028⟩,Z1642,(R u57 Z2490 57)⟩,⟨⟨Z599,Z3661,Z599,Z599⟩,(R Z1208 u56 56),(R u101 Z1937 101),Z2722⟩,⟨⟨Z772,Z3841,Z772,Z772⟩,Z1396,(R Z2217 u123 123),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u57 Z3123 57),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z803,Z3941,Z803,Z803⟩,Z1487,(R u124 Z2261 124)⟩,⟨⟨Z360,Z3328,Z360,Z360⟩,⟨(R Z940 u3 3),Z4035,(R Z940 u3 3),(R Z940 u3 3)⟩,Z1565,Z2382⟩,⟨⟨Z497,Z3528,Z497,Z497⟩,Z1101,Z1758,(R Z2566 u58 58)⟩,⟨⟨Z678,Z3724,Z678,Z678⟩,(R u57 Z1254 57),(R u121 Z2093 121),Z2784⟩⟩,⟨⟨⟨Z141,(R (R Z3181 u58 58) u64 64),Z141,Z141⟩,⟨(R u65 Z847 65),Z3963,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1508,(R u101 Z2307 101)⟩,⟨⟨(R u65 Z415 65),Z3382,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z972,Z4063,Z972,Z972⟩,Z1589,Z2420⟩,⟨⟨(R Z540 u67 67),Z3577,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1129,(R u100 Z1865 100),Z2630⟩,⟨⟨Z705,Z3775,Z705,Z705⟩,(R Z1312 u58 58),(R Z2138 u58 58),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨⟨Z261,(R Z3232 u64 64),Z261,Z261⟩,⟨Z879,Z3990,Z879,Z879⟩,Z1529,Z2341⟩,⟨⟨Z452,Z3436,Z452,Z452⟩,⟨Z996,Z4139,Z996,Z996⟩,Z1612,Z2462⟩,⟨⟨Z571,Z3617,Z571,Z571⟩,(R u71 Z1174 71),(R u37 Z1908 37),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z745 71),Z3811,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1362,Z2170,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3294,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z905,Z4012,Z905,Z905⟩,Z1545,Z2366⟩,⟨⟨Z477,Z3481,Z477,Z477⟩,⟨(R Z1047 u5 5),(R (R Z4158 u56 56) u120 120),(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R Z1655 u92 92),(R u57 Z2506 57)⟩,⟨⟨(R Z620 u5 5),Z3668,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1219,Z1957,(R u101 Z2736 101)⟩,⟨⟨Z777,Z3868,Z777,Z777⟩,Z1402,(R Z2222 u123 123),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u121 Z3137 121),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z808,Z3945,Z808,Z808⟩,Z1496,(R u124 Z2265 124)⟩,⟨⟨(R u71 Z366 71),Z3337,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z948,Z4044,Z948,Z948⟩,Z1571,Z2389⟩,⟨⟨Z512,Z3546,Z512,Z512⟩,Z1106,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R Z2589 u122 122)⟩,⟨⟨Z683,Z3746,Z683,Z683⟩,(R u121 Z1271 121),(R u121 Z2106 121),Z2797⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3192,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R u65 Z856 65),Z3972,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1512,(R u101 Z2316 101)⟩,⟨⟨(R u65 Z427 65),Z3388,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z976,Z4072,Z976,Z976⟩,Z1594,(R Z2432 u103 103)⟩,⟨⟨Z547,Z3589,Z547,Z547⟩,(R u7 Z1143 7),(R u100 Z1869 100),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z716 7),Z3782,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1331,(R Z2143 u58 58),Z2850⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3236 u64 64),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z883,Z3994,Z883,Z883⟩,Z1533,Z2346⟩,⟨⟨Z456,Z3445,Z456,Z456⟩,⟨(R Z1017 u92 92),(R (R Z4143 u56 56) u120 120),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1627,Z2475⟩,⟨⟨Z576,Z3632,Z576,Z576⟩,Z1184,(R u37 Z1912 37),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u71 Z751 71),Z3822,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1366,Z2191,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R u124 Z3302 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z909,Z4017,Z909,Z909⟩,Z1552,Z2370⟩,⟨⟨Z481,Z3500,Z481,Z481⟩,⟨Z1058,(R (R Z4164 u56 56) u120 120),Z1058,Z1058⟩,Z1729,(R u121 Z2523 121)⟩,⟨⟨Z631,Z3690,Z631,Z631⟩,(R Z1231 u120 120),(R (R (R Z2034 u36 36) u39 39) u56 56),(R u101 Z2745 101)⟩,⟨⟨Z787,Z3876,Z787,Z787⟩,Z1411,Z2230,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
